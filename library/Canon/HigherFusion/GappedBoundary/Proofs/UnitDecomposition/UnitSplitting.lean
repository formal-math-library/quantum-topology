/-
A second object as a coproduct of copies of a first one.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.RegularSplitting
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionAction

/-!
# An object as a sum of copies of another

In a bicategory, `b` is a finite sum of copies of `a` when the identity of `b` is the coproduct of
composites through `a` whose first factors invert the second factors and kill the others, the
second factors being the simple objects of the semisimple category of 1-morphisms `a ⟶ b`. A
transfer from semisimple bimodule categories over vector spaces gives such a sum for the regular
one and any other.

* `HigherFusion.UnitSplitting a b`, `HigherFusion.UnitSplitting.nonempty_of_transfer`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat
open FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

universe w v u

/-- Equivalences keep zero objects, whether or not zero morphisms are given. -/
theorem isZero_obj_of_isEquivalence {C : Type u} [Category.{v} C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.IsEquivalence] {X : C} (h : IsZero X) : IsZero (F.obj X) where
  unique_to Y :=
    ⟨⟨⟨F.map (h.to_ (F.objPreimage Y)) ≫ (F.objObjPreimageIso Y).hom⟩, fun f => by
      rw [← cancel_mono (F.objObjPreimageIso Y).inv]
      exact (F.map_preimage _).symm.trans ((congrArg F.map (h.eq_of_src _ _)).trans
        (by simp : F.map (h.to_ (F.objPreimage Y)) = _))⟩⟩
  unique_from Y :=
    ⟨⟨⟨(F.objObjPreimageIso Y).inv ≫ F.map (h.from_ (F.objPreimage Y))⟩, fun f => by
      rw [← cancel_epi (F.objObjPreimageIso Y).hom]
      exact (F.map_preimage _).symm.trans ((congrArg F.map (h.eq_of_tgt _ _)).trans
        (by simp : F.map (h.from_ (F.objPreimage Y)) = _))⟩⟩

/-- `b` as a sum of copies of `a`, the inclusions being the simple 1-morphisms from `a` to `b`. -/
structure UnitSplitting {K : Type u} [Bicategory.{w, v} K] (a b : K) where
  /-- The number of summands. -/
  n : ℕ
  /-- The inclusions. -/
  s : Fin n → (a ⟶ b)
  /-- The projections. -/
  p : Fin n → (b ⟶ a)
  /-- The summands of the identity. -/
  ι : ∀ j, p j ≫ s j ⟶ 𝟙 b
  /-- They exhaust it. -/
  isColimit : IsColimit (Cofan.mk (𝟙 b) ι)
  diag : ∀ j, Nonempty (s j ≫ p j ≅ 𝟙 a)
  offDiag : ∀ i j, i ≠ j → IsZero (s i ≫ p j)
  /-- The semisimple category of 1-morphisms from `a` to `b`. -/
  model : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)
  /-- The comparison with it. -/
  equiv : (a ⟶ b) ≌ model.carrier
  simple : ∀ j, Simple (equiv.functor.obj (s j))
  orth : HomOrthogonal fun j => equiv.functor.obj (s j)
  decomp : ∀ m, Nonempty (Decomposition (fun j => equiv.functor.obj (s j)) m)

namespace UnitSplitting

variable {K : Type u} [Bicategory.{w, v} K] {a b : K}

/-- A transfer from bimodule categories over vector spaces splits the image of a semisimple one
into copies of that of the regular one. -/
theorem nonempty_of_transfer {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (hM : TensorCat.IsSemisimple M.carrier)
    (Φ : HomTransfer (fun i : Bool => cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ)))
      (fun i : Bool => cond i b a)) :
    Nonempty (UnitSplitting a b) := by
  classical
  obtain ⟨R⟩ := nonempty_regularSplitting M hM
  have hcol : IsColimit (Cofan.mk (𝟙 M) R.ι) := Cofan.IsColimit.mk _
    (fun t => ∑ j, R.π j ≫ t.inj j)
    (fun t j => by
      rw [cofan_mk_inj, Preadditive.comp_sum, Finset.sum_eq_single j
        (fun i _ hi => by rw [← Category.assoc, R.ι_π_ne j i (Ne.symm hi), zero_comp])
        (fun h => absurd (Finset.mem_univ j) h), ← Category.assoc, R.ι_π, Category.id_comp])
    (fun t m hm => by
      refine (Category.id_comp m).symm.trans ((congrArg (· ≫ m) R.total.symm).trans
        ((Preadditive.sum_comp _ _ _).trans ?_))
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, ← hm j, cofan_mk_inj])
  let F := (Φ.equiv true true).functor
  have hev := isEquivalence_evalAt_unit M
  let ev := ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
    (𝟙_ (FinTensorCat.vect ℂ).carrier)
  let E : (a ⟶ b) ≌ M.carrier := (Φ.equiv false true).symm.trans ev.asEquivalence
  let s' := fun j => Φ.obj (i := false) (j := true) (R.s j)
  let e : ∀ j, E.functor.obj (s' j) ≅ (R.s j).toFunctor.obj (𝟙_ (FinTensorCat.vect ℂ).carrier) :=
    fun j => ev.mapIso ((Φ.equiv false true).unitIso.app (R.s j)).symm
  refine ⟨{
    n := R.n, s := s', p := fun j => Φ.obj (i := true) (j := false) (R.p j)
    ι := fun j => (Φ.compIso (i := true) (j := false) (l := true) (R.p j) (R.s j)).hom ≫
      F.map (R.ι j) ≫ (Φ.idIso true).inv
    isColimit := isColimitOfCofanIso _ _ (isColimitCofanMkObjOfIsColimit F _ _ hcol)
      (fun j => Φ.compIso (i := true) (j := false) (l := true) (R.p j) (R.s j)) (Φ.idIso true).symm
      fun j => rfl
    diag := fun j => ⟨Φ.compIso (i := false) (j := true) (l := false) (R.s j) (R.p j) ≪≫
      (Φ.equiv false false).functor.mapIso (R.diag j).some ≪≫ (Φ.idIso false).symm⟩
    offDiag := fun i j h => (isZero_obj_of_isEquivalence (Φ.equiv false false).functor
      (R.offDiag i j h)).of_iso (Φ.compIso (i := false) (j := true) (l := false) (R.s i) (R.p j))
    model := M, equiv := E
    simple := fun j => @Simple.of_iso _ _ _ _ _ (R.simple j) (e j)
    orth := fun i j h => ⟨fun f g => ?_⟩
    decomp := fun m => (R.decomp m).map fun d =>
      { n := d.n, idx := d.idx
        ι := fun j => (e (d.idx j)).hom ≫ d.ι j
        π := fun j => d.π j ≫ (e (d.idx j)).inv
        ι_π := fun j => by simp [reassoc_of% d.ι_π j]
        ι_π_ne := fun j j' hj => by simp [reassoc_of% d.ι_π_ne j j' hj]
        total := by simpa using d.total } }⟩
  have : Subsingleton _ := R.orth h
  rw [← cancel_epi (e i).inv, ← cancel_mono (e j).hom]
  exact Subsingleton.elim (α := (R.s i).toFunctor.obj _ ⟶ (R.s j).toFunctor.obj _) _ _

end UnitSplitting

end HigherFusion
