import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Quasi-coherent sheaves on a prestack with an initial point

If a dg point `y` of a prestack is strongly initial among the dg points, then a quasi-coherent
sheaf is determined by its module at `y`: evaluation at `y` is a trivial fibration onto the
modules over the algebra of `y`, hence an equivalence of the underlying infinity-categories.  For
the de Rham prestack of the point this gives `D-mod(Spec k) ≃ Vect`.

The module family is assumed to be a coCartesian fibration over a quasicategory.

## Main results

* `DerivedGeometry.Prestack.isStronglyInitial_dgPoint_iff`: initial dg points of prestacks with
  contractible spaces of points.
* `DerivedGeometry.Prestack.rlp_evaluation_of_isStronglyInitial`: the trivial fibration.
* `DerivedGeometry.Prestack.exists_isEquivalence_of_isStronglyInitial`: the equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  MorphismProperty

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The modules over an algebra are the pullback of the module family along its vertex. -/
theorem isPullback_mod (R : (DGAlgebra k) _⦋0⦌) :
    IsPullback (Mod R).ι (modProj R) (moduleFamilyProj k)
      (lift (SSet.const R) (𝟙 InfinityCat.NFin.{u + 1})) := by
  have h : (Mod R).ι ≫ moduleFamilyProj k =
      modProj R ≫ lift (SSet.const R) (𝟙 InfinityCat.NFin.{u + 1}) := by
    rw [moduleFamilyProj, comp_lift, comp_lift, Category.comp_id, comp_const]
    exact congrArg (fun a => lift a (modProj R))
      (InfinityCat.fibre_ι_comp (moduleFamilyToAlgebra k) R)
  refine IsPullback.mk' h (fun _ _ _ h _ => (cancel_mono (Mod R).ι).1 h) fun C a b w => ?_
  have w₁ := w =≫ fst _ _
  have w₂ := w =≫ snd _ _
  rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const] at w₁
  rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd,
    Category.comp_id] at w₂
  refine ⟨Subcomplex.lift a (InfinityCat.range_le_fibre _ _ _ w₁), Subcomplex.lift_ι _ _, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans w₂)

/-- The dg points are the fibre product of the points and the dg algebras over animated
algebras. -/
theorem isPullback_dgPoints (Y : Prestack k) :
    IsPullback ((dgPoints Y).ι ≫ fst _ _) (dgPoints.algebra Y) Y.proj (toAnimated k) := by
  refine IsPullback.mk' (by
    ext d ⟨x, hx⟩
    exact hx) (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · exact (cancel_mono (dgPoints Y).ι).1 (CartesianMonoidalCategory.hom_ext _ _
      (by simpa only [Category.assoc] using h₁) (by simpa only [Category.assoc] using h₂))
  · have hr : Subcomplex.range (lift a b) ≤ dgPoints Y := by
      rintro d _ ⟨c, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app w d) c
    exact ⟨Subcomplex.lift (lift a b) hr,
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) (Subcomplex.lift_ι _ hr)).trans (lift_fst a b)),
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) (Subcomplex.lift_ι _ hr)).trans (lift_snd a b))⟩

/-- If the spaces of points of a prestack are contractible, a dg point is strongly initial
exactly when its algebra is. -/
theorem isStronglyInitial_dgPoint_iff (Y : Prestack k) (hY : SSet.trivialFibrations Y.proj)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsStronglyInitial ((dgPoints.algebra Y).app _ y) ↔
      InfinityCat.IsStronglyInitial y :=
  InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
    (MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u + 1}).rlp)
      (isPullback_dgPoints Y) hY) y

variable [Algebra ℚ k] [Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1})]
  (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k)
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : InfinityCat.IsStronglyInitial y)

include hq hy

/-- Evaluation at a strongly initial dg point is a trivial fibration. -/
theorem rlp_evaluation_of_isStronglyInitial :
    (monomorphisms SSet.{u + 1}).rlp (evaluation Y y) := by
  have hg : lift (SSet.const y) (𝟙 InfinityCat.NFin.{u + 1}) ≫
      dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1} =
        lift (SSet.const ((dgPoints.algebra Y).app _ y)) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  obtain ⟨e, _, he, h⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hy
    (hg ▸ isPullback_mod ((dgPoints.algebra Y).app _ y))
  have : evaluation Y y = e :=
    (cancel_mono (Mod _).ι).1 ((Subcomplex.lift_ι _ _).trans he.symm)
  exact this ▸ h

/-- Evaluation at a strongly initial dg point is an equivalence from the quasi-coherent sheaves
to the modules over the algebra of the point. -/
theorem exists_isEquivalence_of_isStronglyInitial
    [Quasicategory (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1})] :
    ∃ e : (QCoh Y : SSet.{u + 1}) ⟶
        InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)),
      InfinityCat.IsEquivalence e ∧
        e ≫ (InfinityCat.underlying (modProj _)).ι = (QCoh Y).ι ≫ evaluation Y y := by
  have hle : QCoh Y =
      (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y))).preimage
        (evaluation Y y) := by
    change InfinityCat.underlying (qcohProj Y) = _
    rw [← evaluation_proj Y y]
    rfl
  have hf := InfinityCat.rlp_fibreComp (rlp_evaluation_of_isStronglyInitial hq Y hy) (modProj _)
    (InfinityCat.NFin.pt 1)
  refine ⟨Subcomplex.homOfLE hle.le ≫ (InfinityCat.underlying _).fromPreimage _, ?_, ?_⟩
  · have : IsIso (Subcomplex.homOfLE hle.le) :=
      ⟨Subcomplex.homOfLE hle.ge, rfl, rfl⟩
    have hf' : (monomorphisms SSet.{u + 1}).rlp (Subcomplex.homOfLE hle.le ≫
        (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y))).fromPreimage
          (evaluation Y y)) :=
      MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hf
    have := quasicategory_of_trivialFibrations hf'
    exact InfinityCat.isEquivalence_of_trivialFibration _ fun n =>
      hf' _ (monomorphisms.infer_property _)
  · rw [Category.assoc, Subcomplex.fromPreimage_ι]
    rfl

end DerivedGeometry.Prestack
