/-
Classes of shifted formal summands and functors that commute with the shift.
-/
import Canon.Bridge.Proofs.KTheory.KaroubiMatMap
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Mat

/-!
# Classes of shifted formal summands and functors that commute with the shift

In the split Grothendieck category of shifted 1-morphisms the monomial `T ^ n` takes the class
of a summand of a formal sum to the class of the same summand with every shift moved by `n`.
So an additive functor of categories of shifted 1-morphisms that commutes with this operation
gives a map of classes that is linear over the Laurent polynomials.

## Main definitions

* `CategoryTheory.Bicategory.SplitGrothendieck.shiftKar`: the shifted summand.
* `CategoryTheory.Bicategory.SplitGrothendieck.classMap`: the linear map of classes of a functor
  that commutes with the shift.

## Main statements

* `CategoryTheory.Bicategory.SplitGrothendieck.T_smul_of`: `T ^ n • [P] = [P{n}]`.
-/

universe w v u w' v' u'

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace CategoryTheory.Bicategory.SplitGrothendieck

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

/-- An entry of a product of matrices of shifted 2-morphisms. -/
theorem val_matComp {M N N' : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)} (f : M ⟶ N)
    (g : N ⟶ N') (i : M.ι) (j : N'.ι) :
    ((f ≫ g) i j).1 = ∑ l, (f i l).1 ≫ (g l j).1 := by
  rw [Mat_.comp_apply]
  exact AddSubgroup.val_finsetSum _ _ _

/-- A summand of a formal sum of shifted 1-morphisms with every shift moved by `n`. -/
def shiftKar (n : ℤ) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))) :
    Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) where
  X := ⟨P.X.ι, fun i => Shifted.Hom.mk (P.X.X i).1 ((P.X.X i).2 + n)⟩
  p := fun i j => ⟨(P.p i j).1, Grading.mem_of_eq (by simp) (P.p i j).2⟩
  idem := by
    ext i j
    exact Subtype.ext ((val_matComp _ _ i j).trans ((val_matComp P.p P.p i j).symm.trans
      (congrArg Subtype.val (congrFun (congrFun P.idem i) j))))

/-- The monomial `T ^ n` moves the shifts by `n`. -/
theorem T_smul_of (n : ℤ) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) •
        (show (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b) from
          KTheory.SplitK0.of P) =
      KTheory.SplitK0.of (shiftKar n P) := by
  show (laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ _ = _
  rw [laurentToCenter_T, classOf, classOfIdem_eq, of_comp_of]
  refine KTheory.SplitK0.of_iso (Mat_.karoubiReindexIso (Equiv.punitProd P.X.ι)
    (fun i => ?_) fun i j => ?_)
  · exact
      { hom := ⟨(λ_ (P.X.X i.2).1).hom, Grading.mem_of_eq
          (show (0 : ℤ) = n + (P.X.X i.2).2 - ((P.X.X i.2).2 + n) by omega)
          (Grading.leftUnitor_hom_mem _)⟩
        inv := ⟨(λ_ (P.X.X i.2).1).inv, Grading.mem_of_eq
          (show (0 : ℤ) = (P.X.X i.2).2 + n - (n + (P.X.X i.2).2) by omega)
          (Grading.leftUnitor_inv_mem _)⟩
        hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
        inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  · exact Subtype.ext (hcomp₂_leftUnitor _)

variable {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  {a' b' : C}
  (F : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⥤
    ((Shifted.mk a' : Shifted C) ⟶ Shifted.mk b')) [F.Additive]

/-- A functor of shifted 1-morphisms commutes with the shift of summands. -/
def CommutesWithShift : Prop :=
  ∀ (n : ℤ) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
    (KTheory.karoubiMatMap F).obj (shiftKar n P) = shiftKar n ((KTheory.karoubiMatMap F).obj P)

variable {F}

/-- The map of classes of a functor that commutes with the shift. -/
def classMap (hF : CommutesWithShift F) :
    ((mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b))
      →ₗ[LaurentPolynomial ℤ]
      ((mk (Shifted.mk a') : SplitGrothendieck (Shifted C)) ⟶ mk (Shifted.mk b')) where
  toFun := KTheory.SplitK0.map (KTheory.karoubiMatMap F)
  map_add' := map_add _
  map_smul' c x := by
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq]; exact (add_smul p q _).symm
    | C_mul_T n m =>
      rw [RingHom.id_apply, mul_smul, mul_smul, eq_intCast LaurentPolynomial.C,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      congr 1
      induction x using KTheory.SplitK0.induction_on with
      | h0 => erw [smul_zero, map_zero, smul_zero]
      | hneg x hx => erw [smul_neg, map_neg, map_neg, smul_neg, hx]
      | hadd x y hx hy => erw [smul_add, map_add, map_add, smul_add, hx, hy]
      | hof P => erw [T_smul_of, KTheory.SplitK0.map_of, KTheory.SplitK0.map_of, T_smul_of, hF]

/-- The value of the map of classes on the class of a summand. -/
theorem classMap_of (hF : CommutesWithShift F)
    (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))) :
    classMap hF (KTheory.SplitK0.of P) = KTheory.SplitK0.of ((KTheory.karoubiMatMap F).obj P) :=
  KTheory.SplitK0.map_of _ P

/-- The value of the map of classes on the class of a shifted 1-morphism. -/
theorem classMap_classOf (hF : CommutesWithShift F)
    (M : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b) :
    classMap hF (classOf M) = classOf (F.obj M) :=
  (classMap_of hF (karOfIdem M (𝟙 M) (Category.id_comp _))).trans
    (KTheory.SplitK0.of_iso (Mat_.karoubiDiagonalIso (fun _ => Iso.refl _) fun i j => by
      cases i; cases j
      exact (Category.comp_id _).trans ((F.map_id M).trans (Category.id_comp _).symm)))

/-- The map of classes of an equivalence is bijective. -/
theorem classMap_bijective [F.IsEquivalence] (hF : CommutesWithShift F) :
    Function.Bijective (classMap hF) := by
  let e := F.asEquivalence
  have : e.functor.Additive := inferInstanceAs F.Additive
  have := e.inverse_additive
  refine ⟨Function.HasLeftInverse.injective ⟨KTheory.SplitK0.map (KTheory.karoubiMatMap e.inverse),
    fun x => DFunLike.congr_fun (f := (KTheory.SplitK0.map (KTheory.karoubiMatMap e.inverse)).comp
      (KTheory.SplitK0.map (KTheory.karoubiMatMap F))) (g := AddMonoidHom.id _)
      (KTheory.SplitK0.hom_ext fun P => ?_) x⟩,
    Function.HasRightInverse.surjective ⟨KTheory.SplitK0.map (KTheory.karoubiMatMap e.inverse),
      fun x => DFunLike.congr_fun (f := (KTheory.SplitK0.map (KTheory.karoubiMatMap F)).comp
        (KTheory.SplitK0.map (KTheory.karoubiMatMap e.inverse))) (g := AddMonoidHom.id _)
        (KTheory.SplitK0.hom_ext fun P => ?_) x⟩⟩
  all_goals
    simp only [AddMonoidHom.comp_apply, KTheory.SplitK0.map_of, AddMonoidHom.id_apply]
  · exact KTheory.SplitK0.of_iso (Mat_.karoubiDiagonalIso
      (fun i => (e.unitIso.app (P.X.X i)).symm) fun i j => e.unitIso.inv.naturality (P.p i j))
  · exact KTheory.SplitK0.of_iso (Mat_.karoubiDiagonalIso
      (fun i => e.counitIso.app (P.X.X i)) fun i j => e.counit.naturality (P.p i j))

end CategoryTheory.Bicategory.SplitGrothendieck

end
