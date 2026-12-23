import Canon.ClassicalLanglands.DModule.GermRing
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Operators

/-!
# The inverse image of the differential operators along an open immersion

For an open immersion `j : V ⟶ Y` the sheaf `j⁻¹D_Y` is `D_V`: an operator of `V` on an open is
one of `Y` on the image, seen through its germs.

## Main definitions

* `ClassicalLanglands.operatorsGermsIso`: `D_V ≅ j⁻¹D_Y`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- The germs at the image points of an operator of `V`. -/
def operatorsGerms (U : V.left.Opens) :
    differentialOperatorsOn V U →+* germSubring j.left.base (differentialOperatorSheaf Y).obj U :=
  (toGerms (f := j.left.base) (P := (differentialOperatorSheaf Y).obj) (V := j.left ''ᵁ U)
      (eq_preimage_image j U).le).comp
    (pushOperators j (j.left.image_le_opensRange U) (j.left.preimage_image_eq U).le).toRingHom

/-- The germs of the restriction of an operator of `Y` are its germs. -/
theorem operatorsGerms_pullOperators {U : V.left.Opens} {W : Y.left.Opens}
    (h : j.left ''ᵁ U ≤ W) (r : differentialOperatorsOn Y W) :
    operatorsGerms j U (pullOperators j h r) =
      toGerms (f := j.left.base) (P := (differentialOperatorSheaf Y).obj) (V := W)
        ((eq_preimage_image j U).le.trans (j.left.preimage_mono h)) r := by
  refine Subtype.ext (funext fun x => ?_)
  refine Eq.trans (congrArg (germHom (differentialOperatorSheaf Y).obj
    (V := j.left ''ᵁ U) (j.left.base x.1) ⟨x.1, x.2, rfl⟩) ?_)
    (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj (homOfLE h)
      (j.left.base x.1) ⟨x.1, x.2, rfl⟩ r)
  exact pushOperators_pullOperators j (j.left.image_le_opensRange U) le_rfl
    (j.left.preimage_image_eq U).le (restrictOperators Y h r)

theorem operatorsGerms_injective (U : V.left.Opens) : Function.Injective (operatorsGerms j U) :=
  fun P Q h => by
    have e : pushOperators j (j.left.image_le_opensRange U) (j.left.preimage_image_eq U).le P =
        pushOperators j (j.left.image_le_opensRange U) (j.left.preimage_image_eq U).le Q := by
      refine TopCat.Presheaf.section_ext
        (⟨_, differentialOperatorPresheaf_isSheaf Y⟩ : TopCat.Sheaf RingCat.{u} Y.left)
        (j.left ''ᵁ U) _ _ fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      exact congrArg (fun s : germSubring j.left.base (differentialOperatorSheaf Y).obj U =>
        s.1 ⟨x, hx⟩) h
    have e' := congrArg (pullOperators j (le_refl (j.left ''ᵁ U))) e
    rwa [pullOperators_pushOperators, pullOperators_pushOperators] at e'

theorem operatorsGerms_restrict {U U' : V.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn V U) :
    operatorsGerms j U' (restrictOperators V h P) =
      germRestrict j.left.base (differentialOperatorSheaf Y).obj h (operatorsGerms j U P) :=
  Subtype.ext (funext fun x => TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj
    (homOfLE (j.left.image_mono h)) (j.left.base x.1) ⟨x.1, x.2, rfl⟩
    (pushOperators j (j.left.image_le_opensRange U) (j.left.preimage_image_eq U).le P))

theorem operatorsGerms_surjective (U : V.left.Opens) :
    Function.Surjective (operatorsGerms j U) := fun s => by
  choose W W₀ r hxW hU hW₀ he using fun x : U => s.2 x.1 x.2
  have hle : ∀ x, j.left ''ᵁ W x ≤ W₀ x := fun x =>
    (j.left.image_mono (hW₀ x)).trans (j.left.image_preimage_le (W₀ x))
  let P : ∀ x, differentialOperatorsOn V (W x) := fun x => pullOperators j (hle x) (r x)
  have hP : ∀ x, operatorsGerms j (W x) (P x) =
      germRestrict j.left.base (differentialOperatorSheaf Y).obj (hU x) s := fun x =>
    (operatorsGerms_pullOperators j (hle x) (r x)).trans
      (Subtype.ext (funext fun y => (he x y.1 y.2).symm))
  obtain ⟨Q, hQ, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (FC := fun R S : RingCat.{u} => R →+* S) (CC := fun R : RingCat.{u} => R)
    (⟨_, differentialOperatorPresheaf_isSheaf V⟩ : TopCat.Sheaf RingCat.{u} V.left) W U
    (fun x => homOfLE (hU x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) P
    fun x y => operatorsGerms_injective j _ <| by
      refine (operatorsGerms_restrict j inf_le_left (P x)).trans
        ((congrArg _ (hP x)).trans ?_)
      exact ((congrArg (germRestrict j.left.base (differentialOperatorSheaf Y).obj inf_le_right)
        (hP y)).symm.trans (operatorsGerms_restrict j inf_le_right (P y)).symm)
  refine ⟨Q, Subtype.ext (funext fun x => ?_)⟩
  have e := (operatorsGerms_restrict j (hU x) Q).symm.trans
    ((congrArg (operatorsGerms j (W x)) (hQ x)).trans (hP x))
  exact congrArg (fun t : germSubring j.left.base (differentialOperatorSheaf Y).obj (W x) =>
    t.1 ⟨x.1, hxW x⟩) e

/-- The operators of `V` on an open are the sections of `j⁻¹D_Y` there. -/
def operatorsGermsRingIso (U : V.left.Opens) : RingCat.of (differentialOperatorsOn V U) ≅
    RingCat.of (germSubring j.left.base (differentialOperatorSheaf Y).obj U) :=
  (RingEquiv.ofBijective (operatorsGerms j U)
    ⟨operatorsGerms_injective j U, operatorsGerms_surjective j U⟩).toRingCatIso

/-- **The inverse image of `D_Y` along an open immersion is `D_V`.** -/
def operatorsGermsIso : differentialOperatorSheaf V ≅
    inverseImageRing j.left.base (differentialOperatorSheaf Y).obj :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U : (Opens V.left.toTopCat)ᵒᵖ => operatorsGermsRingIso j U.unop)
    fun {U U' : (Opens V.left.toTopCat)ᵒᵖ} i => RingCat.hom_ext (RingHom.ext fun P =>
      operatorsGerms_restrict j (U := U.unop) (U' := U'.unop) i.unop.le P)

end ClassicalLanglands
