/-
The class of the cap with the first half of a circle is left adjoint to the class of the second.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedInvariant
import Canon.Lemmas.FusionFieldTheory.Labels.GoodCaps
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# The cap and the halves of the circle

In a selection by loops of the halves of a circle at the regular boundary, the cap closes the
circle.  So the class of the cap followed by the first half, read in the composite of the regular
boundary and the evaluation, is left adjoint to the class of the second half: it has a simple
value at the unit, as the class along the adjunction of the halves does, and the second class has
only scalar transformations of itself, being supported at one line of dimension one.

## Main results

* `FusionFieldTheory.Colour.exists_eq_smul_id_of_line`: transformations of such a functional.
* `FusionFieldTheory.Colour.exists_capClass_adjunction`: **the adjunction.**
-/

open CategoryTheory Module MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

open Boundary
open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ v u

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

omit [Finite G] in
/-- A transformation out of an additive functor of graded spaces which vanishes at every line
vanishes. -/
theorem app_eq_zero_of_single {D : Type u} [Category.{v} D] [Preadditive D]
    {F F' : VecG k ω ⥤ D} [F.Additive] (η : F ⟶ F') (h : ∀ g, η.app (single k ω g) = 0)
    (X : VecG k ω) : η.app X = 0 := by
  rw [← Category.id_comp (η.app X), ← F.map_id, ← proj_incl_total X, F.map_sum,
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [F.map_comp, Category.assoc, η.naturality, h, Limits.zero_comp, Limits.comp_zero]

variable {E : FinTensorCat.{0, 0, 1} k}
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {Q : FinBimodCat k (vect k) (vect k)}

/-- A functional of the composite which is one line at one translation and zero at the others has
only scalar transformations of itself. -/
theorem exists_eq_smul_id_of_line (cQ : Composite (vectRegular E) P.evaluation Q)
    (L : Q ⟶ regular (vect k)) (z : G)
    (hz : finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1)
    (hz' : ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0) (x : L ⟶ L) :
    ∃ a : k, x = a • 𝟙 L := by
  let T : VecG k ω ⥤ Q.carrier := unitTensor cQ
  have : T.IsEquivalence := isEquivalence_unitTensor cQ
  have : T.Additive := (cQ.functor.isRightExactBilinear.1 _).1
  let Lf : Q.carrier ⥤ FGModuleCat.{0} k := L.toFunctor
  have : Lf.Additive := L.isRightExactLinear.1
  let V : FGModuleCat.{0} k := Lf.obj (T.obj (single k ω z))
  let θ : Lf ⟶ Lf := x.1
  obtain ⟨w, hw, hsp⟩ := finrank_eq_one_iff'.1 (show finrank k V = 1 from hz)
  obtain ⟨a, ha⟩ := hsp ((θ.app (T.obj (single k ω z))).hom.hom w)
  refine ⟨a, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun Y => ?_))⟩
  let η : T ⋙ Lf ⟶ T ⋙ Lf := Functor.whiskerLeft T θ - a • 𝟙 (T ⋙ Lf)
  have hη : ∀ g, η.app (single k ω g) = 0 := fun g => by
    by_cases hg : g = z
    · subst hg
      refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      obtain ⟨r, rfl⟩ := hsp v
      change (θ.app (T.obj (single k ω g))).hom.hom (r • w) - a • r • w = 0
      rw [map_smul, ← ha, smul_comm r a w, sub_self]
    · exact ((fgModuleCat_isZero_iff_finrank _).2 (hz' g hg)).eq_of_src _ _
  let e := T.objObjPreimageIso Y
  have h0 : θ.app (T.obj (T.objPreimage Y)) = a • 𝟙 _ :=
    sub_eq_zero.1 (app_eq_zero_of_single η hη (T.objPreimage Y))
  change θ.app Y = a • 𝟙 (Lf.obj Y)
  rw [← cancel_epi (Lf.map e.hom), θ.naturality, h0, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

variable [CharZero k] [IsAlgClosed k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {R : Dualizable.TCReading k B} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {h : CircleHalves P R adj φ ε}
  {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)}

/-- **The cap and the halves.** The class of the cap followed by the first half is left adjoint to
the class of the second half. -/
theorem exists_capClass_adjunction (S : Boundary.LoopSelection h A) :
    ∃ p : regular (vect k) ⟶ h.middle,
      R.two p = (R.unit _).hom ≫ S.cap.unit ≫ R.two h.left ▷ R.one P.evaluation ≫
        (R.comp h.composite).hom ∧
      Nonempty (Bicategory.Adjunction p h.counitClass) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have : IsSemisimple P.evaluation.carrier := ‹IsSemisimple (VecG.finTensorCat k ω).carrier›
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have : IsSemisimple (vectRegular E).carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple h.middle.carrier := Separable.isSemisimple_composite hE h.composite
  -- the cap is the first adjunction followed by an automorphism of the evaluation
  obtain ⟨d, hd⟩ := (bijective_unit_comp_whiskerLeft adj).2 S.cap.unit
  have : IsIso d := (exists_adjunction_unit_comp_whiskerLeft_iff adj d).1 ⟨S.cap, hd.symm⟩
  obtain ⟨H, hH⟩ := R.exists_two ((R.comp h.composite).inv ≫ R.one (vectRegular E) ◁ d ≫
    (R.comp h.composite).hom)
  have : IsIso (R.two H) := hH ▸ inferInstance
  obtain ⟨H', hHH, hH'H⟩ := (R.isIso_two_iff H).1 this
  have hp : R.two (h.unitClass ≫ H) = (R.unit _).hom ≫ S.cap.unit ≫
      R.two h.left ▷ R.one P.evaluation ≫ (R.comp h.composite).hom := by
    have hu := congrArg ((R.unit (vect k)).hom ≫ · ≫
      R.one (vectRegular E) ◁ d ≫ (R.comp h.composite).hom) h.unit_left
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at hu
    rw [R.two_comp, hH, ← hd, Category.assoc]
    rw [Bicategory.whisker_exchange_assoc (R.two h.left) d]
    exact hu.symm
  refine ⟨h.unitClass ≫ H, hp, ?_⟩
  -- its value at the unit is simple
  have := h.simple_unitClass
  have : Simple ((h.unitClass ≫ H).toFunctor.obj (𝟙_ (vect k).carrier)) :=
    simple_obj_of_inverse H H' hHH hH'H (h.unitClass.toFunctor.obj (𝟙_ (vect k).carrier))
  obtain ⟨t', ⟨a⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple (h.unitClass ≫ H)
  -- the circle closes
  obtain ⟨i⟩ : Nonempty ((h.unitClass ≫ H) ≫ h.counitClass ≅ 𝟙 (regular (vect k))) :=
    R.two_eq_iff.1 (by
      have hc : R.two h.left ▷ R.one P.evaluation ≫ (R.comp h.composite).hom ≫
          R.two h.counitClass ≫ (R.unit (vect k)).hom = φ ▷ R.one P.evaluation ≫ ε := by
        rw [← h.counit_right, h.two_right, h.two_left, ← Bicategory.comp_whiskerRight_assoc,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← cancel_mono (R.unit (vect k)).hom, R.two_comp, hp, R.two_id, Category.id_comp,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, hc, S.cap_closes,
        Category.comp_id])
  refine Handles.nonempty_adjunction_of_scalar a
    ((Handles.finrank_hom_of_adjunction a t').trans (Normalisation.finrank_comp_rightAdjoint a))
    ?_ (exists_eq_smul_id_of_line h.composite h.counitClass h.line h.finrank_line h.finrank_ne)
  rw [Handles.finrank_hom_of_adjunction a h.counitClass]
  exact ne_of_eq_of_ne (((FGModuleCat.isoToLinearEquiv
    ((evalUnit (regular (vect k))).mapIso i)).finrank_eq).trans (finrank_self k)) one_ne_zero

end FusionFieldTheory.Colour
