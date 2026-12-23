import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.TupleFolds
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleMapFunctor
import Canon.Lemmas.IntegralTransform.Surface.TupleComparison

/-!
# Sheaves on tuples of stacks act by multilinear morphisms

For a functor of tuples of prestacks that computes sheaves and stacks with presentable categories
of sheaves, the binary fold is the tensor product of sheaves and maps of single entries are
pullbacks.  So every map of tuples acts by a morphism of families that preserves small colimits
separately in each variable (Ben-Zvi, Francis and Nadler, Section 3).

## Main results

* `DerivedGeometry.Prestack.TupleComparison.isEquivalence_piSSetLift_eval`: the values.
* `DerivedGeometry.Prestack.TupleComparison.isEquivalence_piSSetLift_mapFunctor`: along a
  functor of the entries.
* `DerivedGeometry.Prestack.TupleComparison.exists_tensor`: the binary fold is multilinear.
* `DerivedGeometry.Prestack.TupleComparison.exists_isMultilinear`: every map of tuples is.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace DerivedGeometry.Prestack.TupleComparison

variable {k : Type u} [CommRing k] {G : PointedTuple (Prestack k) ⥤ SSet.{u + 1}}
  (T : TupleComparison G)

include T in
/-- The value at a tuple is the product of the sheaves on the entries. -/
theorem isEquivalence_piSSetLift_eval (X : PointedTuple (Prestack k)) :
    InfinityCat.IsEquivalence
      (piSSetLift fun i => G.map (X.inert i) ≫ T.eval (X.obj i)) := by
  have := fun i => (T.eval_isEquivalence (X.obj i)).2.1
  refine isEquivalence_piSSetLift_of_pi_lift ?_
  have h := (T.components X).comp (isEquivalence_pi_map
    (fun i : Fin X.index.card => T.eval (X.obj i)) fun i => T.eval_isEquivalence _)
  rwa [show ((Pi.lift fun i : Fin X.index.card => G.map (X.inert i)) ≫
      Pi.lift fun i => Pi.π _ i ≫ T.eval (X.obj i)) =
      Pi.lift fun i => G.map (X.inert i) ≫ T.eval (X.obj i) from
    Pi.hom_ext _ _ fun i => by simp] at h

include T in
/-- **The fold of two equal entries is the tensor product of sheaves**, which preserves small
colimits separately. -/
theorem exists_tensor (Y : Prestack k)
    (hY : ∃ _ : Quasicategory (QC Y : SSet.{u + 1}),
      InfinityCat.IsPresentable.{u} (QC Y : SSet.{u + 1})) :
    ∃ μ : piSSet (fun _ : Fin 2 => (QC Y : SSet.{u + 1})) ⟶ (QC Y : SSet.{u + 1}),
      PreservesColimitsSeparately.{u} μ ∧
        AreNaturallyEquivalent (G.map (PointedTuple.fold 2 Y) ≫ T.eval Y)
          ((piSSetLift fun i : Fin 2 =>
            G.map (((PointedTuple.constant 2).obj (op Y)).inert i) ≫ T.eval Y) ≫ μ) := by
  obtain ⟨hQ, hU⟩ := hY
  let hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let C := qcMonoidal hq Y
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := hQ
  have hC : C.IsPresentablySymmetricMonoidal.{u} :=
    C.isPresentablySymmetricMonoidal_of_compatible hU fun K hK =>
      isCompatibleWithColimitsOfShape_qcProj hq
        (fun A K hK => isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
          A K hK) Y K hK
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u + 1}) := fun _ => quasicategory_fibre _ _
  choose B hB hE using C.isSymmetricMonoidal.segal
  choose R hR using fun n => (isEquivalence_piSSetLift_of_pi_lift (hE n)).2.2
  choose Φ hΦ using fun n => hc.exists_isAssociatedFunctor (NFin.fold.{u + 1} n)
  have hμ : ∀ n F, IsAssociatedFunctor C.proj (NFin.fold n) F →
      AreNaturallyEquivalent F (piSSetLift (B n) ≫ R n ≫ Φ n) := fun n F hF => by
    have h := (hR n).1.comp_right (Φ n)
    rw [Category.id_comp, Category.assoc] at h
    exact (IsAssociatedFunctor.areNaturallyEquivalent hc rfl hF (hΦ n)).trans h
  have hsep := preservesColimitsSeparately_two (C := C) (G := B) hB hC
    (μ := fun n => R n ≫ Φ n) hμ
  refine ⟨R 2 ≫ Φ 2, hsep, ?_⟩
  let K := G.obj ((PointedTuple.constant 2).obj (op Y))
  have : Quasicategory K := T.quasicategory _
  have hp : T.evalPair Y ≫ qcProj Y = SSet.const (NFin.pt 2) := by
    rw [← T.tensor_start Y, Category.assoc, T.tensor_proj, ← Category.assoc, ι₀_snd, const_comp,
      yonedaEquiv_symm_app_zero, (NFin.fold.{u + 1} 2).src_eq]
  let β : K ⟶ (fibre C.proj (NFin.pt 2) : SSet.{u + 1}) :=
    Subcomplex.lift (T.evalPair Y) (range_le_fibre _ _ _ hp)
  have hr : ∀ i, AreNaturallyEquivalent (β ≫ B 2 i)
      (G.map (((PointedTuple.constant 2).obj (op Y)).inert i) ≫ T.eval Y) := fun i =>
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (Straightening.natEquiv_comp_of_transformation hc (hB 2 i)
        (h := T.projection Y i) ⟨T.projection_proj Y i, T.projection_isCoCartesian Y i⟩
        ((T.projection_start Y i).trans (Subcomplex.lift_ι _ _).symm)
        ((T.projection_end Y i).trans (Category.assoc _ _ _).symm))
  have ht : AreNaturallyEquivalent (β ≫ Φ 2) (G.map (PointedTuple.fold 2 Y) ≫ T.eval Y) :=
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (Straightening.natEquiv_comp_of_transformation hc (hΦ 2)
        (h := T.tensor Y) ⟨T.tensor_proj Y, T.tensor_isCoCartesian Y⟩
        ((T.tensor_start Y).trans (Subcomplex.lift_ι _ _).symm)
        ((T.tensor_end Y).trans (Category.assoc _ _ _).symm))
  have h := (hμ 2 _ (hΦ 2)).comp_left β
  rw [← Category.assoc β] at h
  exact (ht.symm.trans h).trans
    ((AreNaturallyEquivalent.piSSet_lift (f := fun i => β ≫ B 2 i) hr).comp_right (R 2 ≫ Φ 2))

variable {C : Type (u + 2)} [Category.{v} C] (e : C ⥤ Prestack k)
  (hV : ∀ Y, ∃ _ : Quasicategory (QC (e.obj Y) : SSet.{u + 1}),
    InfinityCat.IsPresentable.{u} (QC (e.obj Y) : SSet.{u + 1}))

include T in
/-- The value at a tuple of stacks along a functor is the product of the sheaves on the entries. -/
theorem isEquivalence_piSSetLift_mapFunctor (X : PointedTuple C) :
    InfinityCat.IsEquivalence (piSSetLift fun i =>
      (PointedTuple.mapFunctor e ⋙ G).map (X.inert i) ≫ T.eval (e.obj (X.obj i))) := by
  simp only [Functor.comp_map, PointedTuple.mapFunctor_map_inert]
  exact T.isEquivalence_piSSetLift_eval _

include T in
/-- **Every map of tuples of stacks with presentable sheaves acts by a multilinear morphism**,
through the sheaves on the entries. -/
theorem exists_isMultilinear {X Y : PointedTuple C} (f : X ⟶ Y) :
    ∃ o : PresentableFamily.toCatFamily
          ⟨X.index.card, fun i => (⟨_, hV (X.obj i)⟩ : PresentableObj.{u, u + 1})⟩ ⟶
        PresentableFamily.toCatFamily
          ⟨Y.index.card, fun j => (⟨_, hV (Y.obj j)⟩ : PresentableObj.{u, u + 1})⟩,
      PresentableFamily.IsMultilinear.{u} o ∧ CatFamily.index o = f.index ∧
        AreNaturallyEquivalent
          ((PointedTuple.mapFunctor e ⋙ G).map f ≫ piSSetLift fun j =>
            (PointedTuple.mapFunctor e ⋙ G).map (Y.inert j) ≫ T.eval (e.obj (Y.obj j)))
          ((piSSetLift fun i => (PointedTuple.mapFunctor e ⋙ G).map (X.inert i) ≫
            T.eval (e.obj (X.obj i))) ≫ CatFamily.productHom o) := by
  refine PointedTuple.exists_isMultilinear (PointedTuple.mapFunctor e ⋙ G)
    (fun Y => (⟨_, hV Y⟩ : PresentableObj.{u, u + 1})) (fun Y => T.eval (e.obj Y))
    (T.isEquivalence_piSSetLift_mapFunctor e) (fun Y => ?_) (fun {Y' Y} h => ?_) f
  · obtain ⟨μ, hμ, hμ'⟩ := T.exists_tensor (e.obj Y) (hV Y)
    refine ⟨μ, hμ, ?_⟩
    simp only [Functor.comp_map]
    rw [show (fun i : Fin 2 => G.map ((PointedTuple.mapFunctor e).map
        (((PointedTuple.constant 2).obj (op Y)).inert i)) ≫ T.eval (e.obj Y)) = fun i =>
        G.map (((PointedTuple.constant 2).obj (op (e.obj Y))).inert i) ≫ T.eval (e.obj Y) from
      funext fun i => congrArg (fun φ => G.map φ ≫ T.eval (e.obj Y))
        (PointedTuple.mapFunctor_map_inert e ((PointedTuple.constant 2).obj (op Y)) i)]
    rw [show (PointedTuple.mapFunctor e).map (PointedTuple.fold 2 Y) =
      PointedTuple.fold 2 (e.obj Y) from
        PointedTuple.Hom.ext' rfl fun _ _ _ _ => e.map_id Y]
    exact hμ'
  · refine ⟨_, preservesSmallColimits_qcPullback_of_commRing (e.map h), ?_⟩
    rw [Functor.comp_map, PointedTuple.mapFunctor_map_constant]
    exact (congrArg (AreNaturallyEquivalent _) (T.eval_natural (e.map h))).mp
      (areNaturallyEquivalent_refl _)

end DerivedGeometry.Prestack.TupleComparison

end
