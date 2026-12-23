/-
The underlying ∞-category of manifolds in the model by the operadic nerve.
-/
import Canon.HomologyTheories.Proofs.Model.Iso
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# The underlying ∞-category of `MfldOp n` in the operadic model

The isomorphism of `MfldOp n` with the operadic nerve of `MfldCat n` restricts to the underlying
∞-categories, and the functor of members sends an embedding, as a morphism of one-member
families, to this embedding.

* `HomologyTheories.underlyingIso n`: the isomorphism of underlying ∞-categories.
* `HomologyTheories.single_comp_toFam`: the members of one-member families.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable (n : ℕ)

/-- The underlying ∞-category of `MfldOp n` is isomorphic to that of the operadic nerve of
`MfldCat n`. -/
def underlyingIso :
    (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ≅
      (underlying (OperadicNerve.proj (MfldCat.forget.{u} n) MfldCat.continuous_comp) :
        SSet.{u + 1}) where
  hom := underlyingMap (operadicIso n).hom (operadicIso_hom_comp_proj n)
  inv := underlyingMap (operadicIso n).inv (operadicIso_inv_comp_proj n)
  hom_inv_id := by
    rw [← cancel_mono (underlying (MfldOp.proj.{u} n)).ι]
    simp [underlyingMap_ι, underlyingMap_ι_assoc]
  inv_hom_id := by
    rw [← cancel_mono (underlying
      (OperadicNerve.proj (MfldCat.forget.{u} n) MfldCat.continuous_comp)).ι]
    simp [underlyingMap_ι, underlyingMap_ι_assoc]

/-- A manifold viewed as a one-member family has this manifold of `MfldCat n` as its member. -/
theorem single_comp_toFam :
    MfldOp.Fam.single.{u} n ⋙ toFam n = MfldCat.ofMfld n ⋙
      OperadicNerve.Fam.single (U := MfldCat.forget n) (hC := MfldCat.continuous_comp)
        (fun _ _ f => MfldCat.injective_forget_map f) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun M N f => heq_of_eq ?_
  refine (isMembers_members _).unique ⟨rfl, fun i j g hg x => ?_⟩
  obtain ⟨rfl, hfg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
  rw [← eq_of_heq hfg]
  rfl

end HomologyTheories
