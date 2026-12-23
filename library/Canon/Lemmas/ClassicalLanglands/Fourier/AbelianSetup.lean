import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Grothendieck

/-!
# Products over a field and their affine opens

Over a field every projection of a product is flat, and the preimages of affine opens of the two
factors meet in affine opens. Quasi-coherent modules on a scheme of finite type over a field form
a Grothendieck abelian category.

## Main results

* `ClassicalLanglands.isAffineOpen_preimage_fst_inf_preimage_snd`: the affine opens of a product.
* `ClassicalLanglands.isGrothendieckAbelian_qc_of_finiteType`: quasi-coherent modules on `S`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace

namespace ClassicalLanglands

open AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

section Product

variable {X S : Over (Spec (CommRingCat.of k))}

/-- Over a field every projection of a product is flat. -/
theorem flat_fst_left : Flat (CartesianMonoidalCategory.fst X S).left := by
  have : Flat S.hom := inferInstance
  exact inferInstanceAs (Flat (Limits.pullback.fst X.hom S.hom))

/-- The second projection from a product with a quasi-compact scheme is quasi-compact. -/
theorem quasiCompact_snd_left [QuasiCompact X.hom] :
    QuasiCompact (CartesianMonoidalCategory.snd X S).left :=
  inferInstanceAs (QuasiCompact (Limits.pullback.snd X.hom S.hom))

/-- The second projection from a product with a separated scheme is separated. -/
theorem isSeparated_snd_left [IsSeparated X.hom] :
    IsSeparated (CartesianMonoidalCategory.snd X S).left :=
  inferInstanceAs (IsSeparated (Limits.pullback.snd X.hom S.hom))

/-- In a product over a field the preimages of affine opens of the two factors meet in affine
opens. -/
theorem isAffineOpen_preimage_fst_inf_preimage_snd {U : X.left.Opens} (hU : IsAffineOpen U)
    {W : S.left.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U ⊓
      (CartesianMonoidalCategory.snd X S).left ⁻¹ᵁ W) := by
  refine Scheme.Modules.isAffineOpen_preimage_inf_of_isPullback
    (g := S.hom) (f := X.hom) ((IsPullback.of_hasPullback X.hom S.hom).flip) U
      (fun W' hW' => ?_) W hW
  have : IsAffine (U : Scheme) := hU
  have : IsAffineHom (U.ι ≫ X.hom) := inferInstance
  have h := hW'.preimage (U.ι ≫ X.hom)
  rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h

/-- The quasi-coherent modules on a scheme of finite type over a field form a Grothendieck abelian
category. -/
theorem isGrothendieckAbelian_qc_of_finiteType [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] :
    IsGrothendieckAbelian.{u} (Scheme.Modules.qcProp S.left).FullSubcategory := by
  have := LocallyOfFiniteType.isLocallyNoetherian S.hom
  have : CompactSpace S.left := QuasiCompact.compactSpace_of_compactSpace S.hom
  have : IsNoetherian S.left := ⟨⟩
  infer_instance

end Product

end ClassicalLanglands

end
