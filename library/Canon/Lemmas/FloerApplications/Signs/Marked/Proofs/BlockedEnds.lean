/-
Lemmas only: the balance of the signs of continuation over the classes free of the basepoints.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.Balanced
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular

/-!
# The ends over classes free of the basepoints

Let a generic family join two regular paths of an admissible diagram, with any number of
basepoints.  Solutions are non-negative off the circles, so two of them whose juxtaposition avoids
some points both avoid them, and only finitely many discs of index one and solutions of index zero
avoid the basepoints.  Hence the solutions of a class of index one that avoids the basepoints are
a one-manifold whose ends are its broken pairs, and the signed pairs balance (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, p.52).

## Main results

* `FarFloer.Signs.isClassMultiplicity_zero_of_juxtapose`: avoiding a point splits.
* `FarFloer.Signs.isWFree_of_juxtapose`: avoiding the basepoints splits.
* `FarFloer.Signs.finite_disc_isWFree`, `FarFloer.Signs.finite_point_isWFree`: finiteness.
* `FarFloer.Signs.finsum_diskSign_memberSign_eq_of_isWFree`: the balance.
-/

open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Continuation (IsPathJoining IsStraightJoining IsRegularMember)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram}

/-- When two classes are non-negative at a point off the circles and their juxtaposition has
multiplicity zero there, so have both. -/
theorem isClassMultiplicity_zero_of_juxtapose {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x y v : D.Generator}
    {φ : Cls D.lower D.upper x y} {ψ : Cls D.lower D.upper y v}
    (hφ : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → 0 ≤ n)
    (hψ : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q ψ n → 0 ≤ n)
    (h : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (juxtapose φ ψ) 0) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q ψ 0 := by
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hqa hqb φ
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hqa hqb ψ
  have hsum : n + m = 0 := DiagramClasses.hasClassMultiplicity_unique hqa hqb
    (isClassMultiplicity_juxtapose hq x.2 y.2 v.2 hn hm) h
  have h₁ := hφ n hn
  have h₂ := hψ m hm
  obtain rfl : n = 0 := by omega
  obtain rfl : m = 0 := by omega
  exact ⟨hn, hm⟩

/-- When two classes are non-negative at the basepoints and their juxtaposition avoids them, both
avoid them. -/
theorem isWFree_of_juxtapose {x y v : D.Generator}
    {φ : Cls D.lower D.upper x y} {ψ : Cls D.lower D.upper y v}
    (hφ : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → 0 ≤ n)
    (hψ : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ n → 0 ≤ n)
    (h : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (juxtapose φ ψ)) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ := by
  have hw : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i => D.w_notMem i
  rw [FloerAnalysis.isWFree_iff hw, FloerAnalysis.isWFree_iff hw, ← forall_and]
  exact fun i => isClassMultiplicity_zero_of_juxtapose (D.w_notMem i) (hφ i) (hψ i) ((h i 0).2 rfl)

/-- Discs are non-negative off the circles. -/
theorem nonneg_disc (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator} (t : Disc D.lower D.upper J x y) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q t.1.1 n) : 0 ≤ n := by
  obtain ⟨u, hu, -⟩ := t.2.2
  exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hq hn

section Finiteness

variable (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible)

include hp hp' hadm in
/-- At a regular path finitely many discs of index one avoid the basepoints. -/
theorem finite_disc_isWFree
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsHatRegular p J) (x y : D.Generator) :
    Finite {t : Disc D.lower D.upper J x y //
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1} := by
  have := (A.finite_classes_of_isPath hJ hadm x y 1).to_subtype
  have : ∀ φ : ↥({φ : Cls D.lower D.upper x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}),
      Finite ↥(Orbits D.lower D.upper J φ.1) := fun φ =>
    (A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hr φ.2.1
      φ.2.2.1).to_subtype
  refine Finite.of_injective (β := Σ φ : ↥({φ : Cls D.lower D.upper x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}), ↥(Orbits D.lower D.upper J φ.1))
    (fun t => ⟨⟨t.1.1.1, t.2, t.1.1.2, t.1.2.1, t.1.2.2⟩, t.1.2⟩) ?_
  rintro ⟨⟨⟨φ, h⟩, O⟩, hO⟩ ⟨⟨⟨φ', h'⟩, O'⟩, hO'⟩ he
  obtain ⟨he₁, he₂⟩ := Sigma.mk.inj_iff.1 he
  obtain rfl : φ = φ' := congrArg Subtype.val he₁
  obtain rfl := eq_of_heq he₂
  rfl

variable {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)

include hp hp' hadm hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg in
/-- Finitely many solutions of index zero avoid the basepoints. -/
theorem finite_point_isWFree (x y : D.Generator) :
    Finite {t : Point (familyPoints K) x y //
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1} := by
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → D.IsHatRegular p J →
      ∀ (q q' : SymmetricProductSpace D.Surface D.d)
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          q q' ψ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ hr q q' ψ hψ u hu hn μ hμ => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact A.one_le_index_of_isHatRegular hp hp' hJ hr (x := ⟨q, hq⟩) (y := ⟨q', hq'⟩) hψ hu hn hμ
  have := (Continuation.finite_classes_of_isAdmissible A hjoin hK hadm x y).to_subtype
  have : ∀ φ : {φ : ↥({φ : Cls D.lower D.upper x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        (Continuation.discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
          φ).Nonempty}) // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ.1 0},
      Finite ↥(familyPoints K x y φ.1.1) := fun φ =>
    (Continuation.finite_discs_of_index_zero A hjoin hK (hge hJ₀ hr₀) (hge hJ₁ hr₁)
      (fun q q' ψ _ u hu => by
        obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
        exact index_nonneg_of_familyPoints A hp hp' hjoin hK hreg ⟨q, hq⟩ ⟨q', hq'⟩ ψ u hu)
      φ.1.2.1 φ.2 fun u => MinusContinuation.exists_chart_of_members (A := A) hp hp' hjoin hK hreg
        (n := 0) φ.2 u).to_subtype
  refine Finite.of_injective (β := Σ φ : {φ : ↥({φ : Cls D.lower D.upper x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        (Continuation.discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
          φ).Nonempty}) // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ.1 0},
      ↥(familyPoints K x y φ.1.1))
    (fun t => ⟨⟨⟨t.1.1.1, t.2, t.1.2.1, t.1.2.2⟩, t.1.1.2⟩, t.1.2⟩) ?_
  rintro ⟨⟨⟨φ, h⟩, u⟩, hu⟩ ⟨⟨⟨φ', h'⟩, u'⟩, hu'⟩ he
  obtain ⟨he₁, he₂⟩ := Sigma.mk.inj_iff.1 he
  obtain rfl : φ = φ' := congrArg (fun s => s.1.1) he₁
  obtain rfl := eq_of_heq he₂
  rfl

end Finiteness

/-- **The signed broken pairs over a class of index one free of the basepoints balance**, for
every number of basepoints. -/
theorem finsum_diskSign_memberSign_eq_of_isWFree (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    {o : CoherentOrientation {J | A.IsPath J} (TR.lowerTorus D) (TR.upperTorus D)}
    {F : Orientation.FramedTori (d := D.d) (TR.lowerTorus D) (TR.upperTorus D)}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hI : A.IsPath (Orientation.complexPath D.d _)) (hF : F.ExtendsLocally)
    (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K 1)
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hs₀ : ∀ c ∈ Icc (0 : ℝ) 1, A.IsPath (Scaling.scaledPath (fun _ _ => c) J₀))
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (hs₁ : ∀ c ∈ Icc (0 : ℝ) 1, A.IsPath (Scaling.scaledPath (fun _ _ => c) J₁))
    (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
        IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
    {x v : D.Generator}
    {χ : Cls D.lower D.upper x v}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ) :
    ∑ᶠ t : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
          memberSign (a := t.1.1) (b := v) o K t.1.2.2.1.1 t.1.2.2.2.1 =
      ∑ᶠ t : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J₁ t.1.2.2.1.1 t.1.2.2.2.1 := by
  classical
  have := D.finite_generator
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  have hoff : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i => D.w_notMem i
  let M := familyPoints K
  let Q : ∀ q q', WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q' → Prop :=
    fun _ _ ψ => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ
  have hline : ∀ u : M x v χ, ∃ Φ : OpenPartialHomeomorph (M x v χ) ℝ, u ∈ Φ.source := fun u => by
    obtain ⟨Φ, hΦ⟩ := MinusContinuation.exists_chart_of_members (A := A) hp hp' hjoin
      hK hreg (n := 1) hχ u
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique
      (Fin 1) ℝ ℝ)).toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩
  have hdisc : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ {q q' : SymmetricProductSpace D.Surface D.d}
        {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'}
        {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          q q' ψ → ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ n →
            0 ≤ n := by
    intro J hJ q q' ψ u hu i n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (hoff i) hn
  have hmem : ∀ {q q' : SymmetricProductSpace D.Surface D.d}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ Continuation.discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q' ψ →
        ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ n → 0 ≤ n :=
    fun {q q' ψ u} hu i n hn => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact nonneg_familyPoints A hK (a := ⟨q, hq⟩) (b := ⟨q', hq'⟩) ⟨u, hu⟩ (hoff i) hn
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → D.IsHatRegular p J →
      ∀ q q' ψ, Q q q' ψ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          q q' ψ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ hr q q' ψ hψ u hu hn μ hμ => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact A.one_le_index_of_isHatRegular hp hp' hJ hr (x := ⟨q, hq⟩) (y := ⟨q', hq'⟩) hψ hu hn hμ
  have hsplit₀ : ∀ {y : D.Generator} (a : Disc D.lower D.upper J₀ x y) (b : Point M y v),
      juxtapose a.1.1 b.1.1 = χ → Q x.1 y.1 a.1.1 ∧ Q y.1 v.1 b.1.1 := fun a b h => by
    obtain ⟨u, hu, -⟩ := a.2.2
    exact isWFree_of_juxtapose (hdisc hJ₀ hu) (hmem b.2.2) (h ▸ hfree)
  have hsplit₁ : ∀ {y : D.Generator} (a : Point M x y) (b : Disc D.lower D.upper J₁ y v),
      juxtapose a.1.1 b.1.1 = χ → Q x.1 y.1 a.1.1 ∧ Q y.1 v.1 b.1.1 := fun a b h => by
    obtain ⟨u, hu, -⟩ := b.2.2
    exact isWFree_of_juxtapose (hmem a.2.2) (hdisc hJ₁ hu) (h ▸ hfree)
  have hfin₀ : Finite (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1) := by
    have := fun y => finite_disc_isWFree A hp hp' hadm hJ₀ hr₀ x y
    have := fun y => finite_point_isWFree A hp hp' hadm hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg y v
    refine Finite.of_injective (β := Σ y : D.Generator,
        {t : Disc D.lower D.upper J₀ x y // Q x.1 y.1 t.1.1} ×
          {t : Point M y v // Q y.1 v.1 t.1.1})
      (fun t => ⟨t.1, ⟨⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩, t.2.1.2.1⟩,
        ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩, t.2.2.1.2.1.1⟩⟩) ?_
    rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂⟩, O, q⟩ ⟨y', ⟨φ', h₁'⟩, ⟨ψ', h₂'⟩, O', q'⟩ h
    have h' := congrArg (fun s => (⟨s.1, s.2.1.1, s.2.2.1⟩ :
      Σ y : D.Generator, Disc D.lower D.upper J₀ x y × Point M y v)) h
    dsimp only at h'
    clear h
    cases h'
    rfl
  have hfin₁ : Finite (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        M x y φ.1 × Orbits D.lower D.upper J₁ ψ.1) := by
    have := fun y => finite_point_isWFree A hp hp' hadm hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg x y
    have := fun y => finite_disc_isWFree A hp hp' hadm hJ₁ hr₁ y v
    refine Finite.of_injective (β := Σ y : D.Generator,
        {t : Point M x y // Q x.1 y.1 t.1.1} ×
          {t : Disc D.lower D.upper J₁ y v // Q y.1 v.1 t.1.1})
      (fun t => ⟨t.1, ⟨⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩, t.2.1.2.1⟩,
        ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩, t.2.2.1.2.1.1⟩⟩) ?_
    rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂⟩, q, O⟩ ⟨y', ⟨φ', h₁'⟩, ⟨ψ', h₂'⟩, q', O'⟩ h
    have h' := congrArg (fun s => (⟨s.1, s.2.1.1, s.2.2.1⟩ :
      Σ y : D.Generator, Point M x y × Disc D.lower D.upper J₁ y v)) h
    dsimp only at h'
    clear h
    cases h'
    rfl
  -- representatives of the orbits and the centres of the glued solutions
  choose r₀ hr₀' hO₀ using fun i : (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1) => i.2.2.2.1.2
  choose r₁ hr₁' hO₁ using fun i : (Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
        Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
      (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        M x y φ.1 × Orbits D.lower D.upper J₁ ψ.1) => i.2.2.2.2.2
  have hregular : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → D.IsHatRegular p J → ∀ {a b : D.Generator} {φ : Cls D.lower D.upper a b},
        Q a.1 b.1 φ → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          a.1 b.1 φ, TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 r := by
    intro J hJ hr a b φ hfr hφ r hmem
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hmem
    exact AnalyticData.isRegularDisc_of_mem_nonconstantDiscs (A := A) (hJ := hJ) hr hfr
      ⟨hmem, GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        a.2 hφ one_ne_zero hd.1.1 hd.2⟩
  have hindex := A.hasDiscIndex hp hp'
  have hglue₀ := fun (y : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v)
      (hfr : Q x.1 y.1 φ) (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0) (hj : juxtapose φ ψ = χ) r
      (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) q (hq : q ∈ M y v ψ) =>
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hr
    have hs := TR.hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ r hd.1
    Continuation.exists_gluing_disc_member hjoin hK hp hp' hindex Tg.isClosedEmbedding.isEmbedding
      hφ hj hr hs.1 hs.2 (hregular hJ₀ hr₀ hfr hφ r hr)
      hq (MinusContinuation.isRegularMember_of_mem (A := A) hp hp' hjoin hK hreg hq) hψ
  have hglue₁ := fun (y : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v)
      (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
      (hfr : Q y.1 v.1 ψ) (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1)
        (hj : juxtapose φ ψ = χ) q
      (hq : q ∈ M x y φ) r (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ) =>
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₁, hJ₁⟩)).1 hr
    have hs := TR.hasSmoothDiscs A y v ⟨J₁, hJ₁⟩ r hd.1
    Continuation.exists_gluing_member_disc hjoin hK hp hp' hindex Tg.isClosedEmbedding.isEmbedding
      hψ hj hq (MinusContinuation.isRegularMember_of_mem (A := A) hp hp' hjoin hK hreg hq)
      hφ hr hs.1 hs.2 (hregular hJ₁ hr₁ hfr hψ r hr)
  choose Φ₀ hΦ₀c hΦ₀ hex₀ hu₀ using fun i => hglue₀ i.1 i.2.1.1 i.2.2.1.1 i.2.1.2.1 i.2.1.2.2
    i.2.2.1.2.1.2 i.2.2.1.2.2 (r₀ i) (hr₀' i) i.2.2.2.2.1 i.2.2.2.2.2
  choose Φ₁ hΦ₁c hΦ₁ hex₁ hu₁ using fun i => hglue₁ i.1 i.2.1.1 i.2.2.1.1 i.2.1.2.2
    i.2.2.1.2.1.1 i.2.2.1.2.1.2 i.2.2.1.2.2 i.2.2.2.1.1 i.2.2.2.1.2 (r₁ i) (hr₁' i)
  obtain ⟨l, T₀, hl, hl₀, hl₁⟩ := Continuation.exists_isEndSystem_of_class (Q := Q)
    (fun hp hu hχ i => GLUA.isWFree_of_juxtaposeChain hoff hp hχ
      (fun i => by
        obtain ⟨u, h | h | h⟩ := hu i
        exacts [hdisc hJ₀ h, hmem h, hdisc hJ₁ h]) i)
    (hge hJ₀ hr₀) (hge hJ₁ hr₁)
    (fun q q' ψ _ u hu => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact index_nonneg_of_familyPoints A hp hp' hjoin hK hreg ⟨q, hq⟩ ⟨q', hq'⟩ ψ u hu)
    Tg.isClosedEmbedding.isEmbedding χ ⟨hfree, hχ⟩ hline hfin₀ hfin₁
    (Continuation.exists_subseq_chain_of_class A hjoin hK Tg hfree)
    hr₀' hO₀ hr₁' hO₁ hΦ₀c hΦ₀ hex₀ hu₀ hΦ₁c hΦ₁ hex₁ hu₁
  let E₀ : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃ _ :=
    { toFun := fun t => (⟨t.1.1, ⟨t.1.2.1.1.1, (hsplit₀ _ _ t.2).1, t.1.2.1.1.2⟩,
        ⟨t.1.2.2.1.1, ⟨(hsplit₀ _ _ t.2).2, t.1.2.2.1.2⟩, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩ :
          Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
            Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
          (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
            Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1)
      invFun := fun i => ⟨⟨i.1, ⟨⟨i.2.1.1, i.2.1.2.2⟩, i.2.2.2.1⟩,
        ⟨⟨i.2.2.1.1, i.2.2.1.2.1.2⟩, i.2.2.2.2⟩⟩, i.2.2.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E₁ : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃ _ :=
    { toFun := fun t => (⟨t.1.1, ⟨t.1.2.1.1.1, (hsplit₁ _ _ t.2).1, t.1.2.1.1.2⟩,
        ⟨t.1.2.2.1.1, ⟨(hsplit₁ _ _ t.2).2, t.1.2.2.1.2⟩, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩ :
          Σ (y : D.Generator) (φ : {φ : Cls D.lower D.upper x y //
            Q x.1 y.1 φ ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
          (ψ : {ψ : Cls D.lower D.upper y v // (Q y.1 v.1 ψ ∧ IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
            M x y φ.1 × Orbits D.lower D.upper J₁ ψ.1)
      invFun := fun i => ⟨⟨i.1, ⟨⟨i.2.1.1, i.2.1.2.2⟩, i.2.2.2.1⟩,
        ⟨⟨i.2.2.1.1, i.2.2.1.2.1.2⟩, i.2.2.2.2⟩⟩, i.2.2.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl' : GLUB.IsEndSystem fun i => l (Equiv.sumCongr E₀ E₁ i) := hl.comp_equiv _
  refine finsum_diskSign_memberSign_eq_of_isEndSystem (𝒥 := {J | A.IsPath J}) (o := o) A hp hp'
    hI hF hS hJ₀ hJ₀ hs₀ hJ₁ hJ₁ hs₁ hjoin hK hreg hχ Tg.isClosedEmbedding.isEmbedding
    hline (Finite.of_equiv _ (Equiv.sumCongr E₀ E₁).symm) hl' (fun t => ?_) (fun t => ?_)
    (fun t => hregular hJ₀ hr₀ (hsplit₀ _ _ t.2).1 t.1.2.1.1.2)
    fun t => hregular hJ₁ hr₁ (hsplit₁ _ _ t.2).2 t.1.2.2.1.2
  · exact ⟨r₀ (E₀ t), hr₀' (E₀ t), hO₀ (E₀ t), T₀,
      fun ε hε => (hl₀ (E₀ t) ε hε).mono fun _ h => h.1⟩
  · exact ⟨r₁ (E₁ t), hr₁' (E₁ t), hO₁ (E₁ t), T₀,
      fun ε hε => (hl₁ (E₁ t) ε hε).mono fun _ h => h.1⟩

end FarFloer.Signs

end
