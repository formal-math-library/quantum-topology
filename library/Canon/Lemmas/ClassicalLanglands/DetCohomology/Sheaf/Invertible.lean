import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Generator
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# The determinant of cohomology is a line bundle

If resolutions exist near every point of the base, `D(E)` is invertible: over the open of a
resolution it is free on the section with value `1` at that resolution.

## Main statements

* `AlgebraicGeometry.DetCohomology.detCohomologyIso`.
* `AlgebraicGeometry.DetCohomology.isGenerator_generator`.
* `AlgebraicGeometry.DetCohomology.isInvertible_detCohomology`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- The isomorphism of determinants of cohomology of an isomorphism. -/
@[simps hom]
def detCohomologyIso {E' : (Total f S).Modules} (e : E ≅ E') :
    detCohomology f S E ≅ detCohomology f S E' where
  hom := detCohomologyMap e
  inv := detCohomologyMap e.symm
  hom_inv_id := by
    show detCohomologyMap (e ≪≫ e.symm) = detCohomologyMap (Iso.refl E)
    rw [Iso.self_symm_id]
  inv_hom_id := by
    show detCohomologyMap (e.symm ≪≫ e) = detCohomologyMap (Iso.refl E')
    rw [Iso.symm_self_id]

/-- The section with value `1` at a resolution generates freely on every smaller open. -/
theorem isGenerator_generator {W : S.left.affineOpens} (b : Resolution E W) :
    Scheme.Modules.IsGenerator (detCohomology f S E)
      (show Γ(detCohomology f S E, W.1) from generator b le_rfl) := fun _ h =>
  bijective_smul_generator b h

/-- The determinant of cohomology is invertible. -/
theorem isInvertible_detCohomology
    (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V)) :
    (detCohomology f S E).IsInvertible :=
  Scheme.Modules.isInvertible_of_isGenerator fun x =>
    let ⟨V, hV, ⟨b⟩⟩ := hE x
    ⟨V.1, hV, _, isGenerator_generator b⟩

end AlgebraicGeometry.DetCohomology
