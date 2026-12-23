/-
The ends of the continuation solutions of a class of index one.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberEnds
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CPT.ChainJuxtapose
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.IndexTwoBreaking
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# The ends in index one

For a family of paths that joins `J₀` to `J₁` and a class of index one,
a sequence of solutions subconverges to a chain: discs of `J₀`, one solution at bounded time,
discs of `J₁`.  As the discs of the two paths have index at least one and the solution index at
least zero, the chain is one solution, or one solution of index zero and one disc of index one on
either side.  With gluing at each such pair and charts on the line, the solutions of the class are
the interior of a compact one-manifold whose boundary points are the pairs: this is what makes the
continuation map commute with the two differentials.

## Main results

* `FloerAnalysis.Continuation.exists_isEndSystem_of_class`: the half lines, one for each pair, for
  classes with a property that is inherited by the members of a chain, such as all classes.
* `FloerAnalysis.Continuation.exists_compactification_of_class`: the compact one-manifold.
* `FloerAnalysis.Continuation.exists_compactification_of_index_one`: the ends, for classes that
  avoid the basepoints.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Continuation

open GLUB (stripPointIn apply_stripPointIn translate_stripPointIn stripCurve IsSplicedAt HasLimits
  IsEndSystem)

variable {D : PointedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes between any two points. -/
private abbrev PointCls (p q : SymmetricProductSpace D.Surface D.d) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q

/-- The classes of a given index with the property `Q`. -/
private abbrev Counted (Q : ∀ p q, PointCls (D := D) p q → Prop) {x y : D.Generator} (μ : ℤ)
    (φ : Cls x y) : Prop :=
  Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- Avoiding the basepoints, as a property of classes. -/
private abbrev WFree (p q : SymmetricProductSpace D.Surface D.d) (φ : PointCls p q) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ

/-- The discs of a class up to translation. -/
private abbrev Orbits
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
    (y : SymmetricProductSpace D.Surface D.d) φ

/-- The solutions of a class. -/
private abbrev Members
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) φ

/-- The pairs of an orbit of index one of `J` and a solution of index zero in the class `χ`. -/
private abbrev LeftPairs (Q : ∀ p q, PointCls (D := D) p q → Prop)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x v : D.Generator} (χ : Cls x v) : Type :=
  Σ (y : D.Generator) (φ : {φ : Cls x y // Counted Q 1 φ})
    (ψ : {ψ : Cls y v // Counted Q 0 ψ ∧ juxtapose φ.1 ψ = χ}), Orbits J φ.1 × Members K ψ.1

/-- The pairs of a solution of index zero and an orbit of index one of `J` in the class `χ`. -/
private abbrev RightPairs (Q : ∀ p q, PointCls (D := D) p q → Prop)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x v : D.Generator} (χ : Cls x v) : Type :=
  Σ (y : D.Generator) (φ : {φ : Cls x y // Counted Q 0 φ})
    (ψ : {ψ : Cls y v // Counted Q 1 ψ ∧ juxtapose φ.1 ψ = χ}), Members K φ.1 × Orbits J ψ.1

/-- An orbit determines its class. -/
private theorem orbit_class_eq
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x y y' : D.Generator} {φ : Cls x y} {φ' : Cls x y'}
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : O ∈ Orbits J φ) (h' : O ∈ Orbits J φ') : y = y' ∧ HEq φ φ' := by
  obtain ⟨u, ⟨-, hu, hua, -⟩, hOu⟩ := id h
  obtain ⟨u', hu', hOu'⟩ := id h'
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq
    (show IsTranslate u' u from hOu'.subset (hOu.superset (IsTranslate.refl u)))
  obtain ⟨-, hu₁, hua', -⟩ := translate_mem_moduliSpace hu' τ
  obtain rfl : y = y' := Subtype.ext
    ((hu.2.1 StripPath.topPoint rfl).symm.trans (hu₁.2.1 StripPath.topPoint rfl))
  exact ⟨rfl, heq_of_eq (hua.symm.trans hua')⟩

/-- The time `2 π⁻¹ arctan t` of a point of the strip, from `-1` to `1`, as a function on the
closed disc. -/
private theorem exists_time : ∃ (τ : C(closedBall (0 : ℂ) 1, ℝ)) (g : ℝ → ℝ),
    (∀ s t, τ (stripPointIn s t) = g t) ∧ Continuous g ∧ StrictMono g ∧
      Tendsto g atBot (𝓝 (-1)) ∧ Tendsto g atTop (𝓝 1) := by
  set g : ℝ → ℝ := fun t => 2 / Real.pi * Real.arctan t with hg
  have hgc : Continuous g := continuous_const.mul Real.continuous_arctan
  have hmono : StrictMono g := fun a b h =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)
  have htop : Tendsto g atTop (𝓝 1) := by
    have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)
    rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at h
  have hbot : Tendsto g atBot (𝓝 (-1)) := by
    have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)
    rwa [show 2 / Real.pi * (-(Real.pi / 2)) = -1 by field_simp] at h
  let γ : C(ℝ, C(unitInterval, ℝ)) :=
    ⟨fun t => ContinuousMap.const _ (g t), ContinuousMap.continuous_const'.comp hgc⟩
  obtain ⟨τ, hτ, -⟩ := StripPath.exists_stripArc_eq γ
    ((ContinuousMap.continuous_const'.tendsto (-1 : ℝ)).comp hbot)
    ((ContinuousMap.continuous_const'.tendsto (1 : ℝ)).comp htop)
  exact ⟨τ, g, fun s t => DFunLike.congr_fun (DFunLike.congr_fun hτ t) s, hgc, hmono, hbot, htop⟩

/-- The disc of a class and the class at the same ends determine each other. -/
private theorem member_class_eq
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x x' y y' : D.Generator} {φ : Cls x y} {φ' : Cls x' y'}
    {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : q ∈ Members K φ) (h' : q ∈ Members K φ') : x = x' ∧ y = y' ∧ HEq φ φ' := by
  obtain ⟨-, hW, hc, -⟩ := h
  obtain ⟨-, hW', hc', -⟩ := h'
  obtain rfl : x = x' := Subtype.ext
    ((hW.1 StripPath.bottomPoint rfl).symm.trans (hW'.1 StripPath.bottomPoint rfl))
  obtain rfl : y = y' := Subtype.ext
    ((hW.2.1 StripPath.topPoint rfl).symm.trans (hW'.2.1 StripPath.topPoint rfl))
  exact ⟨rfl, rfl, heq_of_eq (hc.symm.trans hc')⟩

/-- Pairs over the classes of two discs are equal if their members are, when a member determines
its class. -/
theorem pairs_ext {Y T T' : Type*} {A B : Y → Type*} {P : ∀ y, A y → Prop}
    {R : ∀ y, A y → B y → Prop} {O : ∀ y, A y → Set T} {M : ∀ y, B y → Set T'}
    (hO : ∀ {y y' : Y} {φ : A y} {φ' : A y'} {o : T}, o ∈ O y φ → o ∈ O y' φ' → y = y' ∧ HEq φ φ')
    (hM : ∀ {y : Y} {ψ ψ' : B y} {q : T'}, q ∈ M y ψ → q ∈ M y ψ' → ψ = ψ')
    {y y' : Y} {φ : {φ : A y // P y φ}} {φ' : {φ : A y' // P y' φ}} {ψ : {ψ : B y // R y φ.1 ψ}}
    {ψ' : {ψ : B y' // R y' φ'.1 ψ}} {p : O y φ.1 × M y ψ.1} {p' : O y' φ'.1 × M y' ψ'.1}
    (h : p.1.1 = p'.1.1) (h' : p.2.1 = p'.2.1) :
    (⟨y, φ, ψ, p⟩ : Σ (y : Y) (φ : {φ : A y // P y φ}) (ψ : {ψ : B y // R y φ.1 ψ}),
      O y φ.1 × M y ψ.1) = ⟨y', φ', ψ', p'⟩ := by
  obtain ⟨rfl, hφ⟩ := hO p.1.2 (h ▸ p'.1.2)
  obtain rfl := Subtype.ext (eq_of_heq hφ)
  obtain rfl : ψ = ψ' := Subtype.ext (hM p.2.2 (h' ▸ p'.2.2))
  rw [Prod.ext (Subtype.ext h) (Subtype.ext h')]

/-- A pair is determined by its orbit and its solution. -/
private theorem leftPairs_ext
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x v : D.Generator} {χ : Cls x v} {Q : ∀ p q, PointCls (D := D) p q → Prop}
    {i i' : LeftPairs Q J K χ}
    (hO : i.2.2.2.1.1 = i'.2.2.2.1.1) (hq : i.2.2.2.2.1 = i'.2.2.2.2.1) : i = i' :=
  pairs_ext (A := fun y => Cls x y) (B := fun y => Cls y v) (P := fun _ φ => Counted Q 1 φ)
    (R := fun _ φ ψ => Counted Q 0 ψ ∧ juxtapose φ ψ = χ) (O := fun _ φ => Orbits J φ)
    (M := fun _ ψ => Members K ψ) orbit_class_eq
    (fun h h' => eq_of_heq (member_class_eq h h').2.2) hO hq

/-- A pair is determined by its solution and its orbit. -/
private theorem rightPairs_ext
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x v : D.Generator} {χ : Cls x v} {Q : ∀ p q, PointCls (D := D) p q → Prop}
    {i i' : RightPairs Q J K χ}
    (hq : i.2.2.2.1.1 = i'.2.2.2.1.1) (hO : i.2.2.2.2.1 = i'.2.2.2.2.1) : i = i' :=
  pairs_ext (A := fun y => Cls x y) (B := fun y => Cls y v) (P := fun _ φ => Counted Q 0 φ)
    (R := fun _ φ ψ => Counted Q 1 ψ ∧ juxtapose φ ψ = χ) (O := fun _ φ => Members K φ)
    (M := fun _ ψ => Orbits J ψ) (fun h h' => (member_class_eq h h').2)
    (fun h h' => eq_of_heq (orbit_class_eq h h').2) hq hO

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Breaking in index one.**  A sequence of solutions of index one subconverges or comes
arbitrarily near a solution of index zero and a disc of index one, on one of the two sides. -/
private theorem tendsto_or_isSplicedAt
    {Q : ∀ p q, PointCls (D := D) p q → Prop}
    (hsplit : ∀ {m : ℕ} {p : Fin (m + 1 + 1) → SymmetricProductSpace D.Surface D.d}
      {ψ : ∀ i : Fin (m + 1), PointCls (p i.castSucc) (p i.succ)},
      (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) →
      (∀ i, ∃ u, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (ψ i) ∨
        u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ)
          (ψ i) ∨
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (ψ i)) →
      Q (p 0) (p (Fin.last (m + 1))) (GLUA.juxtaposeChain p ψ) →
        ∀ i, Q (p i.castSucc) (p i.succ) (ψ i))
    (hge₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      Q p q ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hge₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      Q p q ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hgeK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      Q p q ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    {x v : D.Generator} (χ : Cls x v) (hχ : Counted Q 1 χ)
    (hchain : ∀ u : ℕ → Members K χ,
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ)
        (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
        (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (c : ℕ → Fin m → ℝ) (i₀ : Fin m),
        (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧
        p 0 = x.1 ∧ p (Fin.last m) = v.1 ∧ (∀ n, c n i₀ = 0) ∧
        (∀ i < i₀, (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        (∃ ψ, w i₀ ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i₀.castSucc) (p i₀.succ) ψ) ∧
        (∀ i, i₀ < i → (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
          (fun i q => e (stripForm (w i) q)) c)
    (u : ℕ → Members K χ) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => u (k n)) atTop (𝓝 q)) ∨
      (∃ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted Q 1 φ ∧ Counted Q 0 ψ ∧
        juxtapose φ ψ = χ ∧ ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, ∃ q ∈ Members K ψ,
          ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ a, ∀ ε > 0, ∀ᶠ n in atTop, ∃ t, IsSplicedAt
            (stripCurve e (translate a r)) (stripCurve e q) ε t 0 (stripCurve e (u (k n)).1)) ∨
      ∃ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted Q 0 φ ∧ Counted Q 1 ψ ∧
        juxtapose φ ψ = χ ∧ ∃ q ∈ Members K φ, ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1 ψ,
          ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ a, ∀ ε > 0, ∀ᶠ n in atTop, ∃ t, IsSplicedAt (stripCurve e q)
            (stripCurve e (translate a r)) ε 0 t (stripCurve e (u (k n)).1) := by
  have hec : Continuous e := he.continuous
  have hinj : Function.Injective e := he.injective
  obtain ⟨j, hj, m, p, w, c, i₀, hp, hp0, hpl, hc0, hlow, ⟨ψK, hwK⟩, hhigh, hlim⟩ := hchain u
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, hv⟩ := v
  dsimp only at hp0 hpl
  subst hp0 hpl
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  have hcase : ∀ i, ∃ (h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc) (p i.succ) (w i)),
      (∃ u, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (Quot.mk _ ⟨w i, h⟩) ∨
        u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ)
          (Quot.mk _ ⟨w i, h⟩) ∨
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (Quot.mk _ ⟨w i, h⟩)) ∧
      (Q _ _ (Quot.mk _ ⟨w i, h⟩) →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨w i, h⟩) μ →
          (i ≠ i₀ → 1 ≤ μ) ∧ 0 ≤ μ) := by
    intro i
    rcases lt_trichotomy i i₀ with h | rfl | h
    · obtain ⟨⟨ψ, hψ⟩, hn⟩ := hlow i h
      obtain ⟨hW, rfl, -⟩ := hψ.2
      exact ⟨hW, ⟨_, .inl hψ⟩, fun hf μ hμ => ⟨fun _ => hge₀ _ _ _ hf _ hψ hn μ hμ,
        zero_le_one.trans (hge₀ _ _ _ hf _ hψ hn μ hμ)⟩⟩
    · obtain ⟨hW, rfl, -⟩ := hwK.2
      exact ⟨hW, ⟨_, .inr (.inl hwK)⟩, fun hf μ hμ => ⟨fun h => absurd rfl h,
        hgeK _ _ _ hf _ hwK μ hμ⟩⟩
    · obtain ⟨⟨ψ, hψ⟩, hn⟩ := hhigh i h
      obtain ⟨hW, rfl, -⟩ := hψ.2
      exact ⟨hW, ⟨_, .inr (.inr hψ)⟩, fun hf μ hμ => ⟨fun _ => hge₁ _ _ _ hf _ hψ hn μ hμ,
        zero_le_one.trans (hge₁ _ _ _ hf _ hψ hn μ hμ)⟩⟩
  choose hW hlink hidx using hcase
  have hu : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 0)
      (p (Fin.last m)) (u (j n)).1, Quot.mk _ ⟨_, h⟩ = χ := fun n =>
    let ⟨h, h', _⟩ := (u (j n)).2.2
    ⟨h, h'⟩
  choose hWu hχu using hu
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i₀.isLt; omega⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P hec hinj hp
    (fun n => ⟨_, hWu n⟩) fun i => ⟨w i, hW i⟩).exists
  have hchainχ : χ = GLUA.juxtaposeChain p fun i => Quot.mk _ ⟨w i, hW i⟩ :=
    (hχu n).symm.trans hn
  subst hchainχ
  have hfree := hsplit hp hlink hχ.1
  choose μ hμ _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (Quot.mk _ ⟨w i, hW i⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc) (p i.succ))
  obtain ⟨ν, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (GLUA.juxtaposeChain p fun i => Quot.mk _ ⟨w i, hW i⟩)
  have hsum : (∑ i, μ i) = 1 := (huniq _ (GLUA.isMaslovIndex_juxtaposeChain
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp hμ)).trans (huniq 1 hχ.2).symm
  have hμ0 : 0 ≤ μ i₀ := (hidx i₀ (hfree i₀) _ (hμ i₀)).2
  have hμ1 : ∀ i ∈ Finset.univ.erase i₀, 1 ≤ μ i := fun i hi =>
    (hidx i (hfree i) _ (hμ i)).1 (Finset.ne_of_mem_erase hi)
  have hcard : (m : ℤ) ≤ ∑ i ∈ Finset.univ.erase i₀, μ i := by
    simpa using Finset.card_nsmul_le_sum (Finset.univ.erase i₀) μ 1 hμ1
  have hsum' : μ i₀ + ∑ i ∈ Finset.univ.erase i₀, μ i = 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).trans hsum
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · -- one solution, to which the sequence converges
    obtain rfl : i₀ = 0 := Fin.fin_one_eq_zero i₀
    have hwχ : w 0 ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 0)
        (p (Fin.last 1)) (Quot.mk _ ⟨w 0, hW 0⟩) := by
      obtain ⟨hfam, h, -, heq⟩ := hwK
      exact ⟨hfam, h, rfl, heq⟩
    refine Or.inl ⟨⟨w 0, hwχ⟩, j, hj, tendsto_subtype_rng.2 ?_⟩
    refine (hlim.tendsto_translate he.isInducing).congr fun n => ?_
    exact GLUB.eq_of_forall_stripPointIn fun s t => by
      rw [translate_stripPointIn, hc0 n, add_zero]
  · have hμi : μ i₀ = 0 := by omega
    have hone : ∀ i, i ≠ i₀ → μ i = 1 := fun i hi => by
      have h1 := hμ1 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have h2 := Finset.single_le_sum (f := μ) (fun k hk => zero_le_one.trans (hμ1 k hk))
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      omega
    have hsp : ∀ {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → W} {a b : ℝ},
        (∀ (s : Icc (0 : ℝ) 1) t, f₁ s t = e (stripForm (w 0) (↑s, t + a))) →
        (∀ (s : Icc (0 : ℝ) 1) t, f₂ s t = e (stripForm (w 1) (↑s, t + b))) →
        ∀ ε > 0, ∀ᶠ n in atTop, IsSplicedAt f₁ f₂ ε (c n 0 + a) (c n 1 + b)
          fun s t => (⟨e, hec⟩ : C(_, W)).comp (u (j n)).1 (stripPointIn s t) :=
        fun h₁ h₂ ε hε => by
      simpa [apply_stripPointIn] using
        GLUA.eventually_isSplicedAt_of_isChainLimit hlim h₁ h₂ hε
    have hst : ∀ (q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (s : Icc (0 : ℝ) 1) (t : ℝ), stripCurve e q s t = e (stripForm q (↑s, t + 0)) :=
      fun q s t => by rw [add_zero, stripCurve, apply_stripPointIn]
    have hst' : ∀ (q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (r : ℝ)
        (s : Icc (0 : ℝ) 1) (t : ℝ),
        stripCurve e (translate r q) s t = e (stripForm q (↑s, t + r)) := fun q r s t => by
      rw [stripCurve, translate_stripPointIn, apply_stripPointIn]
    fin_cases i₀
    · -- the solution first, then a disc of the second path
      obtain ⟨⟨ψ, hψ⟩, -⟩ := hhigh 1 (by decide)
      obtain ⟨hW', rfl, -⟩ := hψ.2
      have hwK' : w 0 ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 0) (p 1)
          (Quot.mk _ ⟨w 0, hW 0⟩) := by
        obtain ⟨hfam, h, -, heq⟩ := hwK
        exact ⟨hfam, h, rfl, heq⟩
      refine Or.inr (Or.inr ⟨⟨p 1, hp 1⟩, Quot.mk _ ⟨w 0, hW 0⟩, Quot.mk _ ⟨w 1, hW 1⟩,
        ⟨hfree 0, hμi ▸ hμ 0⟩, ⟨hfree 1, hone 1 (by decide) ▸ hμ 1⟩, rfl, w 0, hwK', w 1, hψ,
        j, hj, fun a ε hε => ?_⟩)
      filter_upwards [hsp (f₁ := stripCurve e (w 0))
        (f₂ := stripCurve e (translate a (w 1))) (hst _) (hst' _ a) ε hε] with n hn
      refine ⟨c n 1 + a, ?_⟩
      rw [show c n 0 = 0 from hc0 n, add_zero] at hn
      exact hn
    · -- a disc of the first path, then the solution
      obtain ⟨⟨ψ, hψ⟩, -⟩ := hlow 0 (by decide)
      obtain ⟨hW', rfl, -⟩ := hψ.2
      have hwK' : w 1 ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 1)
          (p (Fin.last 2)) (Quot.mk _ ⟨w 1, hW 1⟩) := by
        obtain ⟨hfam, h, -, heq⟩ := hwK
        exact ⟨hfam, h, rfl, heq⟩
      refine Or.inr (Or.inl ⟨⟨p 1, hp 1⟩, Quot.mk _ ⟨w 0, hW 0⟩, Quot.mk _ ⟨w 1, hW 1⟩,
        ⟨hfree 0, hone 0 (by decide) ▸ hμ 0⟩, ⟨hfree 1, hμi ▸ hμ 1⟩, rfl, w 0, hψ, w 1, hwK',
        j, hj, fun a ε hε => ?_⟩)
      filter_upwards [hsp (f₁ := stripCurve e (translate a (w 0)))
        (f₂ := stripCurve e (w 1)) (hst' _ a) (hst _) ε hε] with n hn
      refine ⟨c n 0 + a, ?_⟩
      rw [show c n 1 = 0 from hc0 n, add_zero] at hn
      exact hn

section ClassEnds

variable
  {Q : ∀ p q, PointCls (D := D) p q → Prop}
  (hsplit : ∀ {m : ℕ} {p : Fin (m + 1 + 1) → SymmetricProductSpace D.Surface D.d}
    {ψ : ∀ i : Fin (m + 1), PointCls (p i.castSucc) (p i.succ)},
    (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) →
    (∀ i, ∃ u, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (ψ i) ∨
      u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ)
        (ψ i) ∨
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) (ψ i)) →
    Q (p 0) (p (Fin.last (m + 1))) (GLUA.juxtaposeChain p ψ) →
      ∀ i, Q (p i.castSucc) (p i.succ) (ψ i))
  (hge₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
    Q p q ψ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
  (hge₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
    Q p q ψ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
  (hgeK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
    Q p q ψ →
    ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ)
  {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
  {x v : D.Generator} (χ : Cls x v) (hχ : Counted Q 1 χ)
  (hline : ∀ u : Members K χ, ∃ Φ : OpenPartialHomeomorph (Members K χ) ℝ, u ∈ Φ.source)
  (hfin₀ : Finite (LeftPairs Q J₀ K χ)) (hfin₁ : Finite (RightPairs Q J₁ K χ))
  (hchain : ∀ u : ℕ → Members K χ,
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ)
      (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
      (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (c : ℕ → Fin m → ℝ) (i₀ : Fin m),
      (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧
      p 0 = x.1 ∧ p (Fin.last m) = v.1 ∧ (∀ n, c n i₀ = 0) ∧
      (∀ i < i₀, (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
      (∃ ψ, w i₀ ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i₀.castSucc) (p i₀.succ) ψ) ∧
      (∀ i, i₀ < i → (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
      IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
        (fun i q => e (stripForm (w i) q)) c)

include hsplit hge₀ hge₁ hgeK he hχ hline hfin₀ hfin₁ hchain

/-- **The half lines of the solutions of index one.**  Let `Q` be a property of classes that the
members of a chain inherit from its juxtaposition.  If discs of the two paths in classes with `Q`
have index at least one unless constant and solutions index at least zero, sequences of solutions
subconverge to chains through one solution at time zero, the solutions of the class have charts on
the line, there are finitely many pairs, and each pair, with a chosen representative of its orbit,
can be glued, then the solutions of the class have one end for each pair, and far out the point `l`
of its half line is the solution glued with neck `T₀ + l`. -/
theorem exists_isEndSystem_of_class
    {r₀ : LeftPairs Q J₀ K χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {r₁ : RightPairs Q J₁ K χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hr₀ : ∀ i, r₀ i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 i.1.1 i.2.1.1)
    (hO₀ : ∀ i, i.2.2.2.1.1 = {w | IsTranslate (r₀ i) w})
    (hr₁ : ∀ i, r₁ i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) i.1.1 v.1 i.2.2.1.1)
    (hO₁ : ∀ i, i.2.2.2.2.1 = {w | IsTranslate (r₁ i) w})
    {Φ₀ : LeftPairs Q J₀ K χ → Members K χ → ℝ → ℝ}
    (hΦ₀c : ∀ i, Continuous fun z : Members K χ × ℝ => Φ₀ i z.1 z.2)
    (hΦ₀ : ∀ i, ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
      IsSplicedAt (stripCurve e (r₀ i)) (stripCurve e i.2.2.2.2.1) ε t 0 (stripCurve e u.1) →
        ∃ t', |t' - t| ≤ η ∧ Φ₀ i u t' = 0 ∧
          ∀ t'', |t'' - t| ≤ δ → Φ₀ i u t'' = 0 → t'' = t')
    (hex₀ : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
      IsSplicedAt (stripCurve e (r₀ i)) (stripCurve e i.2.2.2.2.1) ε (-T) 0 (stripCurve e u.1) ∧
        Φ₀ i u (-T) = 0)
    (hu₀ : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
      IsSplicedAt (stripCurve e (r₀ i)) (stripCurve e i.2.2.2.2.1) ε (-T) 0 (stripCurve e u.1) →
        Φ₀ i u (-T) = 0 →
      IsSplicedAt (stripCurve e (r₀ i)) (stripCurve e i.2.2.2.2.1) ε (-T) 0 (stripCurve e u'.1) →
        Φ₀ i u' (-T) = 0 → u = u')
    {Φ₁ : RightPairs Q J₁ K χ → Members K χ → ℝ → ℝ}
    (hΦ₁c : ∀ i, Continuous fun z : Members K χ × ℝ => Φ₁ i z.1 z.2)
    (hΦ₁ : ∀ i, ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
      IsSplicedAt (stripCurve e i.2.2.2.1.1) (stripCurve e (r₁ i)) ε 0 t (stripCurve e u.1) →
        ∃ t', |t' - t| ≤ η ∧ Φ₁ i u t' = 0 ∧
          ∀ t'', |t'' - t| ≤ δ → Φ₁ i u t'' = 0 → t'' = t')
    (hex₁ : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
      IsSplicedAt (stripCurve e i.2.2.2.1.1) (stripCurve e (r₁ i)) ε 0 T (stripCurve e u.1) ∧
        Φ₁ i u T = 0)
    (hu₁ : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
      IsSplicedAt (stripCurve e i.2.2.2.1.1) (stripCurve e (r₁ i)) ε 0 T (stripCurve e u.1) →
        Φ₁ i u T = 0 →
      IsSplicedAt (stripCurve e i.2.2.2.1.1) (stripCurve e (r₁ i)) ε 0 T (stripCurve e u'.1) →
        Φ₁ i u' T = 0 → u = u') :
    ∃ (l : LeftPairs Q J₀ K χ ⊕ RightPairs Q J₁ K χ → ℝ → Members K χ) (T₀ : ℝ),
      IsEndSystem l ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        IsSplicedAt (stripCurve e (r₀ i)) (stripCurve e i.2.2.2.2.1) ε (-(T₀ + t)) 0
            (stripCurve e (l (Sum.inl i) t).1) ∧
          Φ₀ i (l (Sum.inl i) t) (-(T₀ + t)) = 0) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        IsSplicedAt (stripCurve e i.2.2.2.1.1) (stripCurve e (r₁ i)) ε 0 (T₀ + t)
            (stripCurve e (l (Sum.inr i) t).1) ∧
          Φ₁ i (l (Sum.inr i) t) (T₀ + t) = 0 := by
  have := hfin₀
  have := hfin₁
  have := secondCountableTopology_symmetricProduct D
  have hec : Continuous e := he.continuous
  have hinj : Function.Injective e := he.injective
  obtain ⟨τ, g, hτ, hgc, hg, hbot, htop⟩ := exists_time
  have hWd : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b ψ →
        IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b u :=
    fun hu => let ⟨_, h, _⟩ := hu; h
  have hne : ∀ {a b : D.Generator} {ψ : Cls a b}
      {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      Counted Q 1 ψ → ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1 ψ, ∃ c c', u c ≠ u c' :=
    fun {a _ _ _} hψ _ hu => let ⟨h, hψ', _⟩ := hu.2
      GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2
        hψ.2 one_ne_zero h hψ'
  have horbit : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b}
      {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      {r r' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        a b ψ → IsTranslate r r' → {w | IsTranslate r' w} = {w | IsTranslate r w} :=
    fun hr ht => by
      obtain ⟨τ', rfl⟩ := GLUB.exists_translate_eq ht
      exact (congrArg Subtype.val ((GLUB.mk_eq_mk_iff ⟨_, hr⟩
        ⟨_, translate_mem_moduliSpace hr τ'⟩).2 ht)).symm
  -- members read on the strip
  have hcurve : ∀ {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      stripCurve e u = stripCurve e u' → u = u' := fun h =>
    GLUB.eq_of_forall_stripPointIn fun s t => hinj (congrFun (congrFun h s) t)
  refine (exists_isEndSystem_of_members (M := Members K χ)
    (ι₀ := LeftPairs Q J₀ K χ) (ι₁ := RightPairs Q J₁ K χ) (π := stripPointIn) (τ := τ) (g := g)
    hline
    (ev := fun u : Members K χ => (⟨e, hec⟩ : C(_, W)).comp u.1)
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)
    (fun u u' h => Subtype.ext (GLUB.eq_of_forall_stripPointIn fun s t => hinj (h s t)))
    hτ hgc hg hbot htop (x := e x.1) (z := e v.1)
    (fun u => GLUB.hasLimits_stripCurve hec (hWd u.2))
    (y₀ := fun i => e i.1.1) (f₀ := fun i => stripCurve e (r₀ i))
    (h₀ := fun i => stripCurve e i.2.2.2.2.1)
    (fun i => GLUB.hasLimits_stripCurve hec (hr₀ i).2.1)
    (fun i => GLUB.hasLimits_stripCurve hec (hWd i.2.2.2.2.2))
    (fun i => GLUB.continuous_stripCurve hec _) (fun i => GLUB.continuous_stripCurve hec _)
    (fun i => GLUB.exists_stripCurve_ne hinj (hne i.2.1.2 _ (hr₀ i)) x.1)
    (fun i i' hii h => by
      obtain ⟨⟨r, hr⟩, hq⟩ := h
      exact hii (leftPairs_ext ((hO₀ i).trans (Eq.trans
        (horbit (hr₀ i') (GLUB.isTranslate_of_stripCurve_eq hinj hr)) (hO₀ i').symm)) (hcurve hq)))
    (Φ₀ := Φ₀) hΦ₀c hΦ₀ hex₀ hu₀
    (y₁ := fun i => e i.1.1) (h₁ := fun i => stripCurve e i.2.2.2.1.1)
    (f₁ := fun i => stripCurve e (r₁ i))
    (fun i => GLUB.hasLimits_stripCurve hec (hWd i.2.2.2.1.2))
    (fun i => GLUB.hasLimits_stripCurve hec (hr₁ i).2.1)
    (fun i => GLUB.continuous_stripCurve hec _) (fun i => GLUB.continuous_stripCurve hec _)
    (fun i => GLUB.exists_stripCurve_ne hinj (hne i.2.2.1.2.1 _ (hr₁ i)) v.1)
    (fun i i' hii h => by
      obtain ⟨hq, r, hr⟩ := h
      exact hii (rightPairs_ext (hcurve hq) ((hO₁ i).trans (Eq.trans
        (horbit (hr₁ i') (GLUB.isTranslate_of_stripCurve_eq hinj hr)) (hO₁ i').symm))))
    (Φ₁ := Φ₁) hΦ₁c hΦ₁ hex₁ hu₁
    (fun u => ?_))
  -- breaking
  rcases tendsto_or_isSplicedAt hsplit hge₀ hge₁ hgeK he χ hχ hchain u with
    h | ⟨y, φ, ψ, hφ, hψ, hj, r, hr, q, hq, k, hk, h⟩ |
      ⟨y, φ, ψ, hφ, hψ, hj, q, hq, r, hr, k, hk, h⟩
  · exact Or.inl h
  · let i : LeftPairs Q J₀ K χ := ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ, hj⟩, ⟨_, r, hr, rfl⟩, ⟨q, hq⟩⟩
    obtain ⟨a, ha⟩ := GLUB.exists_translate_eq ((GLUB.mk_eq_mk_iff
      ⟨r, hr⟩ ⟨_, hr₀ i⟩).1 (Subtype.ext (hO₀ i)))
    exact Or.inr (Or.inl ⟨i, k, hk, fun ε hε => (congrArg (stripCurve e) ha) ▸ h a ε hε⟩)
  · let i : RightPairs Q J₁ K χ := ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ, hj⟩, ⟨q, hq⟩, ⟨_, r, hr, rfl⟩⟩
    obtain ⟨a, ha⟩ := GLUB.exists_translate_eq ((GLUB.mk_eq_mk_iff
      ⟨r, hr⟩ ⟨_, hr₁ i⟩).1 (Subtype.ext (hO₁ i)))
    exact Or.inr (Or.inr ⟨i, k, hk, fun ε hε => (congrArg (stripCurve e) ha) ▸ h a ε hε⟩)

/-- **The ends of the solutions of index one.**  With gluing at every pair, the solutions of the
class are the interior of a compact one-manifold with boundary in bijection with the pairs. -/
theorem exists_compactification_of_class
    (hglue₀ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted Q 1 φ → Counted Q 0 ψ →
      juxtapose φ ψ = χ →
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ q ∈ Members K ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) ∧
            Φ u (-T) = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) →
            Φ u (-T) = 0 →
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u'.1) →
            Φ u' (-T) = 0 → u = u')
    (hglue₁ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted Q 0 φ → Counted Q 1 ψ →
      juxtapose φ ψ = χ →
      ∀ q ∈ Members K φ,
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) ∧
            Φ u T = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) → Φ u T = 0 →
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u'.1) → Φ u' T = 0 →
            u = u') :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (↥((𝓡∂ 1).boundary P) ≃ RightPairs Q J₁ K χ ⊕ LeftPairs Q J₀ K χ) := by
  -- representatives of the orbits
  choose r₀ hr₀ hO₀ using fun i : LeftPairs Q J₀ K χ => i.2.2.2.1.2
  choose r₁ hr₁ hO₁ using fun i : RightPairs Q J₁ K χ => i.2.2.2.2.2
  choose Φ₀ hΦ₀c hΦ₀ hex₀ hu₀ using fun i : LeftPairs Q J₀ K χ => hglue₀ i.1 i.2.1.1
    i.2.2.1.1 i.2.1.2
    i.2.2.1.2.1 i.2.2.1.2.2 (r₀ i) (hr₀ i) i.2.2.2.2.1 i.2.2.2.2.2
  choose Φ₁ hΦ₁c hΦ₁ hex₁ hu₁ using fun i : RightPairs Q J₁ K χ => hglue₁ i.1 i.2.1.1 i.2.2.1.1
    i.2.1.2
    i.2.2.1.2.1 i.2.2.1.2.2 i.2.2.2.1.1 i.2.2.2.1.2 (r₁ i) (hr₁ i)
  obtain ⟨l, -, hl, -⟩ := exists_isEndSystem_of_class hsplit hge₀ hge₁ hgeK he χ hχ hline hfin₀
    hfin₁ hchain hr₀ hO₀ hr₁ hO₁ hΦ₀c hΦ₀ hex₀ hu₀ hΦ₁c hΦ₁ hex₁ hu₁
  have := hfin₀
  have := hfin₁
  have := secondCountableTopology_symmetricProduct D
  obtain ⟨P, iP₁, iP₂, iP₃, iP₄, -, ⟨eP⟩⟩ := hl.exists_chartedSpace hline
  exact ⟨P, iP₁, iP₂, iP₃, iP₄, ⟨eP.trans (Equiv.sumComm _ _)⟩⟩

end ClassEnds

/-- **The ends of the solutions of index one.**  If discs of the two paths in classes that avoid
the basepoints have index at least one unless constant and solutions index at least zero, all
with non-negative multiplicities at the basepoints, sequences of solutions subconverge to chains
through one solution at time zero, the solutions of the class have charts on the line, there are
finitely many pairs and every pair can be glued, then the solutions of the class are the interior
of a compact one-manifold with boundary in bijection with the pairs. -/
theorem exists_compactification_of_index_one
    (hpos₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) ψ n → 0 ≤ n)
    (hpos₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) ψ n → 0 ≤ n)
    (hposK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) ψ n → 0 ≤ n)
    (hge₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hge₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hgeK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    {x v : D.Generator} (χ : Cls x v) (hχ : Counted WFree 1 χ)
    (hline : ∀ u : Members K χ, ∃ Φ : OpenPartialHomeomorph (Members K χ) ℝ, u ∈ Φ.source)
    (hfin₀ : Finite (LeftPairs WFree J₀ K χ)) (hfin₁ : Finite (RightPairs WFree J₁ K χ))
    (hchain : ∀ u : ℕ → Members K χ,
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ)
        (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
        (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (c : ℕ → Fin m → ℝ) (i₀ : Fin m),
        (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧
        p 0 = x.1 ∧ p (Fin.last m) = v.1 ∧ (∀ n, c n i₀ = 0) ∧
        (∀ i < i₀, (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        (∃ ψ, w i₀ ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i₀.castSucc) (p i₀.succ) ψ) ∧
        (∀ i, i₀ < i → (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
          (fun i q => e (stripForm (w i) q)) c)
    (hglue₀ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted WFree 1 φ →
      Counted WFree 0 ψ →
      juxtapose φ ψ = χ →
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ q ∈ Members K ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) ∧
            Φ u (-T) = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) →
            Φ u (-T) = 0 →
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u'.1) →
            Φ u' (-T) = 0 → u = u')
    (hglue₁ : ∀ (y : D.Generator) (φ : Cls x y) (ψ : Cls y v), Counted WFree 0 φ →
      Counted WFree 1 ψ →
      juxtapose φ ψ = χ →
      ∀ q ∈ Members K φ,
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) ∧
            Φ u T = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) → Φ u T = 0 →
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u'.1) → Φ u' T = 0 →
            u = u') :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (↥((𝓡∂ 1).boundary P) ≃ RightPairs WFree J₁ K χ ⊕ LeftPairs WFree J₀ K χ) :=
  exists_compactification_of_class (Q := WFree)
    (fun {_ _ ψ} hp hu hχ i => GLUA.isWFree_of_juxtaposeChain (fun i => D.w_notMem i) hp hχ
      (fun i => by
        obtain ⟨u, h | h | h⟩ := hu i
        exacts [hpos₀ _ _ _ u h, hposK _ _ _ u h, hpos₁ _ _ _ u h]) i)
    hge₀ hge₁ hgeK he χ hχ hline hfin₀ hfin₁ hchain hglue₀ hglue₁

end FloerAnalysis.Continuation
