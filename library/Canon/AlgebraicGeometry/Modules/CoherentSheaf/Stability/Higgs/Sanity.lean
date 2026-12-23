import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Higgs
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Slope.Sanity

universe u

open CategoryTheory Limits Polynomial

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

set_option hygiene false in
/-- Coherence (finite presentation) of an `𝒪_Z`-module. -/
local notation "Coh" => SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf)

namespace HilbertPolynomialData

variable (H : Z.HilbertPolynomialData)

private lemma hilbertPoly_eq_zero_of_isZero {E : Z.Modules} (hE : IsZero E) (hc : Coh E) :
    H.hilbertPoly E = 0 := by
  have h := H.degree_hilbertPoly E hc
  rwa [Modules.dimension_eq_bot_of_isZero hE, WithBot.map_eq_bot_iff, degree_eq_bot] at h

end HilbertPolynomialData

namespace HiggsSheaf

variable {H : Z.HilbertPolynomialData} (E : Z.HiggsSheaf H)

/-- The whole sheaf is `θ`-invariant, whatever `θ` is. Catches invariance read as `θ|_F = 0`
(`F` in the kernel of `θ`) instead of `θ(F) ⊂ F ⊗ Ω¹`.
Catalogue: rt-def-stability-condition. -/
theorem isInvariant_top : E.IsInvariant ⊤ :=
  ⟨(⊤ : Subobject E.sheaf).arrow ≫ E.field ≫
      H.kaehlerTwist.map (inv (⊤ : Subobject E.sheaf).arrow), by
    rw [Category.assoc, Category.assoc, ← H.kaehlerTwist.map_comp, IsIso.inv_hom_id,
      H.kaehlerTwist.map_id, Category.comp_id]⟩

/-- Agreement: for `θ = 0` every subsheaf is invariant, and Higgs semistability is slope
(`deg / rk`) semistability of the underlying torsion-free sheaf. Catches an invariance
that fails for `θ = 0` and a test family other than the coherent subsheaves of positive rank.
Catalogue: rt-def-stability-condition. -/
theorem isSemistable_iff_of_field_eq_zero (hθ : E.field = 0) :
    E.IsSemistable ↔ Coh E.sheaf ∧ E.sheaf.IsPure ∧ 0 < H.genericRank E.sheaf ∧
      ∀ F : Subobject E.sheaf, Coh (F : Z.Modules) → 0 < H.genericRank F →
        H.bundleSlope F ≤ H.bundleSlope E.sheaf := by
  have hinv : ∀ F, E.IsInvariant F := fun F => ⟨0, by rw [hθ, Limits.comp_zero, Limits.zero_comp]⟩
  exact and_congr_right' <| and_congr_right' <| and_congr_right' <|
    forall_congr' fun F => ⟨fun h => h (hinv F), fun h _ => h⟩

/-- Degenerate: the zero Higgs sheaf is not semistable (a Higgs bundle has positive rank).
Catches a definition without the positive-rank requirement on `E` (vacuously semistable).
Catalogue: rt-def-stability-condition. -/
theorem not_isSemistable_of_isZero (h : IsZero E.sheaf) : ¬ E.IsSemistable := by
  rintro ⟨hc, -, hr, -⟩
  have hp := H.hilbertPoly_eq_zero_of_isZero h hc
  simp only [HilbertPolynomialData.genericRank, hp, coeff_zero, zero_mul, zero_div,
    lt_self_iff_false] at hr

/-- A semistable Higgs sheaf all of whose invariant subsheaves of positive rank have full rank
(e.g. a Higgs line bundle) is stable. Catches strictness demanded of full-rank invariant
subsheaves too (then `E ⊂ E` makes nothing stable).
Catalogue: rt-def-stability-condition. -/
theorem isStable_of_forall_rank_eq (hs : E.IsSemistable)
    (h : ∀ F : Subobject E.sheaf, E.IsInvariant F → Coh (F : Z.Modules) →
      0 < H.genericRank F → H.genericRank F = H.genericRank E.sheaf) : E.IsStable :=
  ⟨hs, fun F hF hc hr hlt => ((h F hF hc hr).not_lt hlt).elim⟩

/-- Non-instance: an invariant coherent subsheaf `F` with `0 < rk F < rk E` and `μ(F) = μ(E)`
(e.g. `𝒪 ⊂ 𝒪 ⊕ 𝒪` with `θ = 0`) makes `(E, θ)` not stable, although it may be semistable.
Catches a stability that is only semistability (the strict clause dropped or weakened to `≤`).
Catalogue: rt-def-stability-condition. -/
theorem not_isStable_of_bundleSlope_eq (F : Subobject E.sheaf) (hF : E.IsInvariant F)
    (hc : Coh (F : Z.Modules)) (h0 : 0 < H.genericRank F)
    (hlt : H.genericRank F < H.genericRank E.sheaf)
    (heq : H.bundleSlope F = H.bundleSlope E.sheaf) : ¬ E.IsStable :=
  fun hs => (hs.2 F hF hc h0 hlt).ne heq

end HiggsSheaf

end AlgebraicGeometry.Scheme
