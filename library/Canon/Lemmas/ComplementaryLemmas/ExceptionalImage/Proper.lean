import Canon.AlgebraicGeometry.Perverse.ConstructibleComplex

/-!
# Direct images with proper supports along proper maps

If the preimages of compact subsets under `f` are compact, every section has proper support over the
target, and the direct image with proper supports is the direct image.

## Main results

* `ComplementaryLemmas.properPushforwardIsoPushforward`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {f : X ⟶ Y}
  (h : ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K))

include h in
/-- If the preimages of compact subsets are compact, every section has proper support. -/
theorem hasProperSupport_of_isCompact_preimage (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) {V : Opens Y}
    (s : F.obj (op ((Opens.map f).obj V))) : HasProperSupport F s :=
  ⟨Set.univ, isClosed_univ, fun K _ hK ↦ by rw [Set.univ_inter]; exact h K hK,
    fun _ _ hx ↦ (hx trivial).elim⟩

/-- If the preimages of compact subsets are compact, the sections with proper support are all
sections. -/
def properSupportIso : sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
      properSupportPresheaf R f ≅ pushforward (ModuleCat.{u} R) f ⋙ sheafToPresheaf _ _ :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun _ ↦ LinearEquiv.toModuleIso
    { toFun := fun s ↦ s.1
      invFun := fun s ↦ ⟨s, hasProperSupport_of_isCompact_preimage h F.obj s⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl) fun _ ↦ rfl

/-- If the preimages of compact subsets are compact, the direct image with proper supports is the
direct image. -/
def properPushforwardIsoPushforward :
    properPushforwardModule R f ≅ pushforward (ModuleCat.{u} R) f :=
  Functor.isoWhiskerRight (properSupportIso h) (presheafToSheaf _ _) ≪≫
    Functor.isoWhiskerLeft (pushforward (ModuleCat.{u} R) f)
      (sheafificationNatIso (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).symm

end ComplementaryLemmas
