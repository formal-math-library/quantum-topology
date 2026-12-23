/-
The square of the minus differential of a diagram from the ends of the classes of index two.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity

/-!
# Pairs of discs of index one

* `FloerAnalysis.MinusDifferential.BrokenPair`: the pairs of discs of index one, up to translation,
  over a class: a generator, two classes of index one with juxtaposition the class and of any
  multiplicities, and a disc of each.
* `FloerAnalysis.MinusDifferential.sigma_eq_of_mem_moduliSpace`: the classes in whose moduli spaces
  a disc from `x` lies are one class.
* `FloerAnalysis.MinusDifferential.natCard_brokenPair_eq_zero_of_finite`: the pairs over a class
  whose discs do not bubble are even.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

namespace FloerAnalysis.MinusDifferential

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

variable (D J) in
/-- The pairs of discs of index one, up to translation, over a class: a generator, two classes of
index one with juxtaposition the class and of any multiplicities, and a disc of each. -/
abbrev BrokenPair {x z : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) : Type :=
  Σ (y : D.Generator)
    (φ₁ : {φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1})
    (φ₂ : {φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧ juxtapose φ₁.1 φ₂ = φ}),
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ₁.1) ×
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 z.1 φ₂.1)

/-- The classes in whose moduli spaces a disc from `x` lies are one class. -/
theorem sigma_eq_of_mem_moduliSpace {x : SymmetricProductSpace D.Surface D.d}
    {y y' : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y.1}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y'.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x y.1 φ)
    (h' : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x y'.1 φ') :
    (⟨y, φ⟩ : Σ a : D.Generator, WhitneyClass _ _ x a.1) = ⟨y', φ'⟩ := by
  obtain ⟨-, hu, rfl, -⟩ := h
  obtain ⟨-, hu', rfl, -⟩ := h'
  obtain rfl : y = y' :=
    Subtype.ext ((hu.2.1 StripPath.topPoint rfl).symm.trans (hu'.2.1 StripPath.topPoint rfl))
  rfl

variable {l : ℕ} {w : Fin l → D.Surface}

/-- **The pairs over a class whose discs do not bubble are even.**  If non-constant discs between
generators have index at least one, the discs of a class of index two have chain subsequences, its
orbit space has charts on the line and every pair of discs of index one over it can be glued, then
the pairs are the boundary of a compact one-manifold, so their number is even. -/
theorem natCard_brokenPair_eq_zero_of_finite
    (h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsEmbedding e) {x z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    [Finite (BrokenPair D J φ)]
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J fun n => (u n).1)
    (hline : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ (y : D.Generator)
      (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1 →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 → juxtapose φ₁ φ₂ = φ →
      ∀ u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x.1 y.1 φ₁,
      ∀ u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ y.1 z.1 φ₂,
        GLUB.IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂) :
    (Nat.card (BrokenPair D J φ) : ZMod 2) = 0 := by
  have := secondCountableTopology_symmetricProduct D
  choose w₁ hw₁ hO₁ using fun b : BrokenPair D J φ => b.2.2.2.1.2
  choose w₂ hw₂ hO₂ using fun b : BrokenPair D J φ => b.2.2.2.2.2
  have hne : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ a.1 c.1 ψ, ∃ p q, u p ≠ u q := by
    intro a c ψ μ hμ h0 u hu
    obtain ⟨-, h, hψ, -⟩ := hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      a.2 hμ h0 h hψ
  -- a pair of translates is the same pair
  have hdiff : Pairwise fun b c =>
      ¬(IsTranslate (w₁ b) (w₁ c) ∧ IsTranslate (w₂ b) (w₂ c)) := by
    intro b c hbc ht
    have h₁ := GLUB.eq_setOf_isTranslate b.2.2.2.1.2
      (show w₁ c ∈ b.2.2.2.1.1 by rw [hO₁ b]; exact ht.1)
    have h₂ := GLUB.eq_setOf_isTranslate b.2.2.2.2.2
      (show w₂ c ∈ b.2.2.2.2.1 by rw [hO₂ b]; exact ht.2)
    have hp₁ := sigma_eq_of_mem_moduliSpace h₁.2 (hw₁ c)
    have e₁ := h₁.1.trans (hO₁ c).symm
    have e₂ := h₂.1.trans (hO₂ c).symm
    have m₂ := h₂.2
    have m₂' := hw₂ c
    apply hbc
    obtain ⟨y, ⟨φ₁, h₁'⟩, ⟨φ₂, h₂'⟩, O₁, O₂⟩ := b
    obtain ⟨y', ⟨φ₁', h₁''⟩, ⟨φ₂', h₂''⟩, O₁', O₂'⟩ := c
    dsimp only at hp₁ e₁ e₂ m₂ m₂' ⊢
    obtain ⟨rfl, hφ₁⟩ := Sigma.mk.inj_iff.1 hp₁
    obtain rfl := eq_of_heq hφ₁
    obtain ⟨-, hφ₂⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_mem_moduliSpace m₂ m₂')
    obtain rfl := eq_of_heq hφ₂
    obtain rfl := Subtype.ext e₁
    clear * - e₂
    obtain rfl := Subtype.ext e₂
    rfl
  -- a sequence subconverges or breaks at one of the chosen pairs
  have hbreak : ∀ v : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 z.1 φ (v (k n))) atTop (𝓝 p)) ∨
      ∃ b, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        GLUB.IsNearBroken (GLUB.stripCurve e (w₁ b)) (GLUB.stripCurve e (w₂ b)) ε
          (GLUB.stripCurve e (v (k n)).1) := by
    intro u
    refine (GLUA.exists_tendsto_or_isNearBroken (k := 0) (w := Fin.elim0) D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses (fun i => i.elim0) (fun i => i.elim0) h2
      (fun _ _ _ _ _ i => i.elim0) (fun p hp q hq ψ _ => h1 p hp q hq ψ) he
      (fun v => (hchain v).exists_discs he (v 0).2.1 fun n =>
        let ⟨h, _⟩ := (v n).2.2
        h) u).imp_right ?_
    rintro ⟨y, hy, ψ₁, ψ₂, ⟨-, hψ₁⟩, ⟨-, hψ₂, hj⟩, u₁, hu₁, u₂, hu₂, j, hjm, hnear⟩
    -- the chosen representatives of the orbits of the two limits differ from them by shifts
    let b : BrokenPair D J φ :=
      ⟨⟨y, hy⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂, hj⟩, ⟨_, u₁, hu₁, rfl⟩, ⟨_, u₂, hu₂, rfl⟩⟩
    obtain ⟨r₁, hr₁⟩ := GLUB.exists_translate_eq (show w₁ b ∈ {v | IsTranslate u₁ v} from
      (Set.ext_iff.1 (hO₁ b) (w₁ b)).2 (IsTranslate.refl (w₁ b)))
    obtain ⟨r₂, hr₂⟩ := GLUB.exists_translate_eq (show w₂ b ∈ {v | IsTranslate u₂ v} from
      (Set.ext_iff.1 (hO₂ b) (w₂ b)).2 (IsTranslate.refl (w₂ b)))
    refine ⟨b, j, hjm, fun ε hε => ?_⟩
    have hsh : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (r : ℝ),
        GLUB.stripCurve e u = fun s t => GLUB.stripCurve e (translate r u) s (t + -r) := fun u r =>
      funext fun s => funext fun t => congrArg e (by rw [GLUB.translate_stripPointIn,
        neg_add_cancel_right])
    obtain ⟨ε', hε', hsub⟩ := GLUB.exists_isNearBroken_of_shift
      (GLUB.hasLimits_stripCurve he.continuous (hw₁ b).2.1)
      (GLUB.hasLimits_stripCurve he.continuous (hw₂ b).2.1) (-r₁) (-r₂) hε
    filter_upwards [hnear ε' hε'] with n hn
    refine hsub _ ?_
    rw [← hr₁, ← hr₂, ← hsh, ← hsh]
    exact hn
  obtain ⟨P, _, _, _, _, -, ⟨q⟩⟩ := GLUB.exists_compactification_of_pairs he.continuous
    he.injective (hne h2 two_ne_zero) hline (y := fun b => b.1.1) (fun b => (hw₁ b).2.1)
    (fun b => (hw₂ b).2.1) (fun b => hne b.2.1.2 one_ne_zero _ (hw₁ b))
    (fun b => hne b.2.2.1.2.1 one_ne_zero _ (hw₂ b)) hdiff
    (fun b => hglue _ _ _ b.2.1.2 b.2.2.1.2.1 b.2.2.1.2.2 _ (hw₁ b) _ (hw₂ b)) hbreak
  exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv q).2

end FloerAnalysis.MinusDifferential
