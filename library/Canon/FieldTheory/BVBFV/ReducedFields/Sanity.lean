import Canon.FieldTheory.BVBFV.ReducedFields
import Canon.FieldTheory.BVBFV.SeamSplitting.Sanity
import Canon.Lemmas.Supplements.BVBFV.ZeroSection

/-!
# Tests for the reduced space of residual fields

The embedding of the residual fields of `M` in those of the pieces exists, preserves the BV pairing,
has restriction to the pieces as `a₁` and `b₂`, and is the section of a symplectic fibration.  In
the fibre the zero section `L^×` of the source is Lagrangian, and the integral over the seam is
nondegenerate on it.  The circle, glued from two intervals, has the fields of both pieces.
-/

noncomputable section

namespace BVBFV.ReducedFieldsSanity

open scoped Manifold ContDiff
open Function Manifold Module Set IntervalModel BoundaryGluingSanity

set_option maxSynthPendingDepth 3

section General

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- The residual fields of `M` embed as a reduced space. -/
theorem exists_reducedEmbedding (G : BoundaryGluing P₁ P₂ P) : ∃ Φ, IsReducedEmbedding G Φ :=
  exists_isReducedEmbedding G

variable {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **The embedding preserves the BV pairing.** -/
theorem pairForm_reducedEmbedding (hΦ : IsReducedEmbedding G Φ) (g h : ℤ) (v : ResidualFields P g)
    (w : ResidualFields P h) :
    pairForm (residualPairing P₁) (residualPairing P₂) g h (Φ g v) (Φ h w) =
      residualPairing P g h v w :=
  (hΦ.isCompatibleIdentification (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)).1 g h v w

/-- **The fibration `V₁ × V₂ → V_M` of the gluing formula:** the embedding is the section of exactly
one linear projection for which the pairing of the pieces is that of `M` on the projections plus
that of the fibre. -/
theorem existsUnique_fibration (hΦ : IsReducedEmbedding G Φ) :
    ∃! π : ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ResidualFields P g, (∀ g x, π g (Φ g x) = x) ∧
      ∀ g h v w, pairForm (residualPairing P₁) (residualPairing P₂) g h v w =
        residualPairing P g h (π g v) (π h w) +
          pairForm (residualPairing P₁) (residualPairing P₂) g h (v - Φ g (π g v))
            (w - Φ h (π h w)) :=
  BoundaryGluingSanity.existsUnique_fibration (hΦ.isCompatibleIdentification
    (isResidualPairing_residualPairing P₁) (isResidualPairing_residualPairing P₂)
    (isResidualPairing_residualPairing P))

/-- The `a₁` of a class on `M` is its restriction to the first piece, the `b₂` that to the
second. -/
theorem restrict_reducedEmbedding (hΦ : IsReducedEmbedding G Φ) :
    (∀ (p : ℕ) (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      componentA P₁ p (Φ _ (residualA P p (P.classA p α))).1 = P₁.classA p α₁) ∧
    ∀ (q : ℕ) (β : P.closedB q) (β₂ : P₂.closedB q),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      componentB P₂ q (Φ _ (residualB P q (P.classB q β))).2 = P₂.classB q β₂ := by
  have h := hΦ.isCompatibleIdentification (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)
  exact ⟨fun p α α₁ hα => (h.2.2.2.1 p α α₁ hα).1, fun q β β₂ hβ => (h.2.2.2.2 q β β₂ hβ).1⟩

/-- **The library's other notion:** an embedding as a reduced space is a compatible identification
for which `a₂` and `b₁` are orthogonal to `σ₂(L₂^×)` and `σ₁(L₁^×)`. -/
theorem exists_annihilator (hΦ : IsReducedEmbedding G Φ) :
    IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂) (residualPairing P) Φ ∧
      ∃ C : SeamSplitting G, ∀ g x, (∀ k, (Φ g x).2.1 k ∈ C.annihilatorA k.1) ∧
        ∀ k, (Φ g x).1.2 k ∈ C.annihilatorB k.1 := by
  refine ⟨hΦ.isCompatibleIdentification (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _), ?_⟩
  obtain ⟨C, f₁, f₂, rfl⟩ := hΦ
  exact ⟨C, fun g x => ⟨fun k => (C.splitA f₁ f₂ k.1 (x.1 k)).2.2,
    fun k => (C.splitB f₁ f₂ k.1 (x.2 k)).1.2⟩⟩

/-- **If every class `b₂` is matched on the seam, nothing is left of `a₂`.** -/
theorem second_eq_zero (hΦ : IsReducedEmbedding G Φ)
    (hG : ∀ q y, G.seamB q y ∈ G.orthogonalB q → y = 0) (g : ℤ) (x : ResidualFields P g) :
    (Φ g x).2.1 = 0 := by
  obtain ⟨-, C, hC⟩ := exists_annihilator hΦ
  funext k
  by_cases hk : k.1 ≤ n + 1
  swap
  · exact P₂.cohomologyA_eq_zero (by omega) _
  refine eq_zero_of_classPairing_left P₂ (q := n + 1 - k.1) (by omega) _ fun y => ?_
  obtain ⟨y', hy', _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isCompl_map_sectionB (n + 1 - k.1)).2).ge (Submodule.mem_top (x := y)))
  obtain rfl := hG _ y' hy'
  rw [zero_add]
  exact C.mem_annihilatorA.1 ((hC g x).1 k) _ d hd

end General

section ZeroSection

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- **The zero section `L^×`:** the fields `a₁` in `σ₁(L₁^×)` and `b₂` in `σ₂(L₂^×)`, with
`a₂` and `b₁` zero. -/
def zeroSection (C : SeamSplitting G) (g : ℤ) : Submodule ℝ (PairResidual P₁ P₂ g) where
  carrier := {v | v.1.2 = 0 ∧ v.2.1 = 0 ∧
    (∀ k, v.1.1 k ∈ (C.crossA k.1).map (C.sectionA k.1)) ∧
      ∀ k, v.2.2 k ∈ (C.crossB k.1).map (C.sectionB k.1)}
  zero_mem' := ⟨rfl, rfl, fun _ => zero_mem _, fun _ => zero_mem _⟩
  add_mem' := fun hv hw => ⟨(congrArg₂ (· + ·) hv.1 hw.1).trans (add_zero _),
    (congrArg₂ (· + ·) hv.2.1 hw.2.1).trans (add_zero _),
    fun k => add_mem (hv.2.2.1 k) (hw.2.2.1 k), fun k => add_mem (hv.2.2.2 k) (hw.2.2.2 k)⟩
  smul_mem' := fun c _ hv => ⟨(congrArg (c • ·) hv.1).trans (smul_zero _),
    (congrArg (c • ·) hv.2.1).trans (smul_zero _),
    fun k => Submodule.smul_mem _ c (hv.2.2.1 k), fun k => Submodule.smul_mem _ c (hv.2.2.2 k)⟩

/-- **The zero section `L^×` over which the source integrates** is Lagrangian in the complement of
the reduced fields. -/
theorem isLagrangianIn_zeroSection (C : SeamSplitting G) (f₁ : GaugeFixing P₁)
    (f₂ : GaugeFixing P₂) :
    IsLagrangianIn (pairForm (residualPairing P₁) (residualPairing P₂)) (zeroSection C)
      (orthogonal (pairForm (residualPairing P₁) (residualPairing P₂)) fun g =>
        LinearMap.range (C.embedding f₁ f₂ g)) :=
  Supplements.ZeroSection.isLagrangianIn (fun _ _ => Iff.rfl) f₁ f₂

/-- **The form `∫_Σ b₂ a₁` is nondegenerate on the zero section `L^×`**, so that its integral is
defined. -/
theorem eq_zero_of_mem_zeroSection (C : SeamSplitting G) (G₁ : GaugeFixing P₁)
    (G₂ : GaugeFixing P₂) {g : ℤ} {v : PairResidual P₁ P₂ g} (hv : v ∈ zeroSection C g)
    (h : ∀ h, ∀ w ∈ zeroSection C h, seamForm G G₁ G₂ g h v w = 0) : v = 0 :=
  Supplements.ZeroSection.eq_zero_of_seamForm (fun _ _ => Iff.rfl) G₁ G₂ hv h

end ZeroSection

/-- **Non-examples:** the zero maps are not an embedding as a reduced space.  Neither are the maps
that double the fields `a` and halve the fields `b`, which preserve the pairing but do not restrict
a class to itself. -/
theorem not_isReducedEmbedding {G : BoundaryGluing free (interval leftEnd) free} :
    ¬ IsReducedEmbedding G (fun _ => 0) ∧ ¬ IsReducedEmbedding G scaledFirst :=
  ⟨fun h => not_isCompatibleIdentification_zero _ _ (isResidualPairing_residualPairing free)
      (h.isCompatibleIdentification (isResidualPairing_residualPairing _)
        (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)),
    fun h => not_isCompatibleIdentification_scaled _
      (h.isCompatibleIdentification (isResidualPairing_residualPairing _)
        (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _))⟩

section Circle

open IntervalEdge FurtherNotions.BVBFV FurtherNotions.BVBFV.CircleGluing

variable {Φ : ∀ g, ResidualFields circle g →ₗ[ℝ] PairResidual (interval ∅) (interval univ) g}

/-- **Example:** the circle is glued from an interval with `𝔹` at both ends and one with `𝔸` at both
ends.  Its residual fields are those of both. -/
theorem bijective_reducedEmbedding_circle (hΦ : IsReducedEmbedding gluing Φ) (g : ℤ) :
    Bijective (Φ g) :=
  bijective_identification_circle (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)
    (hΦ.isCompatibleIdentification (isResidualPairing_residualPairing _)
      (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)) g

/-- The constants `a` on the circle come from the first interval, the constants `b` from the
second. -/
theorem reducedEmbedding_circle_one (hΦ : IsReducedEmbedding gluing Φ) :
    Φ _ (residualA circle 0 (circle.classA 0 (CircleGluing.one _))) =
      (residualA (interval ∅) 0 oneClass, 0) ∧
    Φ _ (residualB circle 0 (circle.classB 0 (CircleGluing.one _))) =
      (0, residualB (interval univ) 0 oneClassB) :=
  have h := identification_circle (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)
    (hΦ.isCompatibleIdentification (isResidualPairing_residualPairing _)
      (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _))
  ⟨h.1, h.2.1⟩

/-- The one-forms `a` on the circle come, with the same integral, from the second interval, the
one-forms `b` from the first. -/
theorem reducedEmbedding_circle_form (hΦ : IsReducedEmbedding gluing Φ) :
    (∀ α : circle.closedA 1, Φ _ (residualA circle 1 (circle.classA 1 α)) =
      (0, residualA (interval univ) 1 (period α.1.1 • dtClass))) ∧
    ∀ β : circle.closedB 1, Φ _ (residualB circle 1 (circle.classB 1 β)) =
      (residualB (interval ∅) 1 (period β.1.1 • dtClassB), 0) :=
  (identification_circle (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)
    (hΦ.isCompatibleIdentification (isResidualPairing_residualPairing _)
      (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _))).2.2

end Circle

end BVBFV.ReducedFieldsSanity

namespace Supplements.ReducedFieldsSanity

open scoped Manifold ContDiff
open BVBFV BVBFV.IntervalModel BVBFV.IntervalEdge BVBFV.ReducedFieldsSanity Function Manifold Set
open FurtherNotions.BVBFV FurtherNotions.BVBFV.CircleGluing

set_option maxSynthPendingDepth 3

section Circle

/-- The class of a one-form relative to both ends of an interval is determined by its integral. -/
theorem classA_eq_smul_dtClass (α : (interval univ).closedA 1) :
    (interval univ).classA 1 α =
      integral (𝓡∂ (0 + 1)) (interval univ).orientation α.1.1 • dtClass := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • dtClass = (interval univ).classA 1 α :=
    (IntervalForms.bijective_smul_classDt (s := (univ : Set Ends)) rfl).2 _
  have h : ∀ θ : (interval univ).closedA 1,
      classPairing (interval univ) 1 0 oneClassB ((interval univ).classA 1 θ) =
        integral (𝓡∂ (0 + 1)) (interval univ).orientation θ.1.1 := fun θ => by
    refine (classPairing_apply _ _ _).trans
      (congrArg (integral (𝓡∂ (0 + 1)) (interval univ).orientation) (funext fun z => ?_))
    ext v
    exact (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 1)) _ _ v).trans
      (one_mul _)
  have h1 : classPairing (interval univ) 1 0 oneClassB dtClass = 1 :=
    (h _).trans IntervalForms.integral_dt
  rw [← h α, ← hc, map_smul, h1, smul_eq_mul, mul_one]

variable {Φ : ∀ g, ResidualFields circle g →ₗ[ℝ] PairResidual (interval ∅) (interval univ) g}

/-- **Example:** the circle is glued from an interval with `𝔹` at both ends and one with `𝔸` at both
ends.  A constant field `a` on the circle is the constant on the first. -/
theorem reducedEmbedding_circle_const (hΦ : IsReducedEmbedding gluing Φ) (c : ℝ)
    (α : circle.closedA 0) (α₁ : (interval ∅).closedA 0) (h : ∀ x, α.1.1 x ![] = c)
    (h₁ : ∀ x, α₁.1.1 x ![] = c) : Φ _ (residualA circle 0 (circle.classA 0 α)) =
      (residualA (interval ∅) 0 ((interval ∅).classA 0 α₁), 0) := by
  have e : α = c • CircleGluing.one _ := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    ext v
    rw [Subsingleton.elim v ![], h]
    exact (mul_one c).symm
  have e₁ : α₁ = c • IntervalForms.closedOne rfl := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    ext v
    rw [Subsingleton.elim v ![], h₁]
    exact (mul_one c).symm
  have e₂ : (interval ∅).classA 0 α₁ = c • oneClass := congrArg _ e₁
  rw [e, e₂, map_smul, map_smul, map_smul, (reducedEmbedding_circle_one hΦ).1, map_smul]
  exact Prod.ext rfl (smul_zero c)

/-- **Example:** a one-form `a` on the circle is a form with the same integral on the second
interval. -/
theorem reducedEmbedding_circle_integral (hΦ : IsReducedEmbedding gluing Φ) (α : circle.closedA 1)
    (α₂ : (interval univ).closedA 1) (h : integral (𝓡∂ (0 + 1)) (interval univ).orientation α₂.1.1 =
      integral (𝓡∂ (0 + 1)) circle.orientation α.1.1) :
    Φ _ (residualA circle 1 (circle.classA 1 α)) =
      (0, residualA (interval univ) 1 ((interval univ).classA 1 α₂)) := by
  rw [(reducedEmbedding_circle_form hΦ).1 α, classA_eq_smul_dtClass, h]
  rfl

end Circle

end Supplements.ReducedFieldsSanity

end
