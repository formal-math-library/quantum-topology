import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# Tangent vectors of families over the extended simplex

The total space of a family over the extended simplex lies in the affine hyperplane of points
whose simplex coordinates sum to one.  The tangent vectors of such a set therefore project into
the directions of the simplex, so that the projections `HigherBord.simplexProj` and
`HigherBord.cutProj` map every tangent space into the target of their submersion conditions.
-/

namespace HigherBord

/-- A vector killed by the derivative of a local equation of a set whose simplex coordinates sum
to one has simplex coordinates summing to zero. -/
theorem IsLocalEquation.mem_simplexDirection {r d l : ℕ} {S : Set (Ambient r d l)}
    (hS : ∀ y ∈ S, ∑ i, y.2.2 i = 1) {x : Ambient r d l} (hx : x ∈ S) {c : ℕ}
    {F : Ambient r d l → Fin c → ℝ} (hF : IsLocalEquation S x F) {e : Ambient r d l}
    (he : fderiv ℝ F x e = 0) : e.2.2 ∈ simplexDirection l := by
  have h := hF.clm_apply_eq_zero_of_subset_level hx (∑ i, coordS r d l i) 1
    (fun y hy => by simpa using hS y hy) he
  simpa [simplexDirection] using h

/-- The simplex coordinates of a point of the image in `ℝ^r × ℝ^d × ℝ^(l+1)` of a family sum to
one. -/
theorem sum_eq_one_of_mem_toAmbient_image {r d l : ℕ} {M : Set (Total r d l)} {y : Ambient r d l}
    (hy : y ∈ Total.toAmbient '' M) : ∑ i, y.2.2 i = 1 := by
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2.2.2

/-- The projection to the simplex maps the tangent vectors of a family into the directions of
the simplex. -/
theorem IsLocalEquation.simplexProj_mem {r d l : ℕ} {M : Set (Total r d l)} {x : Total r d l}
    (hx : x ∈ M) {c : ℕ} {F : Ambient r d l → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' M) x.toAmbient F) {e : Ambient r d l}
    (he : fderiv ℝ F x.toAmbient e = 0) : simplexProj r d l e ∈ simplexDirection l :=
  hF.mem_simplexDirection (fun _ => sum_eq_one_of_mem_toAmbient_image) ⟨x, hx, rfl⟩ he

/-- The projection to the upper box coordinates and the simplex maps the tangent vectors of a
family into the box coordinates times the directions of the simplex. -/
theorem IsLocalEquation.cutProj_mem {r d l : ℕ} {M : Set (Total r d l)} {x : Total r d l}
    (hx : x ∈ M) {c : ℕ} {F : Ambient r d l → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' M) x.toAmbient F) (i : Fin d) {e : Ambient r d l}
    (he : fderiv ℝ F x.toAmbient e = 0) :
    cutProj r d l i e ∈ Submodule.prod ⊤ (simplexDirection l) :=
  ⟨trivial, hF.simplexProj_mem hx he⟩

end HigherBord
