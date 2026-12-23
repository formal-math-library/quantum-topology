import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.OverSlice
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedIndex
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.OverSliceCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange

/-!
# The slice of the resolutions over a dg algebra, to the reduced algebras over its reduced points

Let `S` be a semifree dg algebra and `A` the reduced quotient of `π₀ S`. An algebra of finite type
with a map from its resolution to `S` gets a map to `A`, so the slice of the resolutions over `S`
maps to the algebras of finite type over `A` and, by reduction, to the reduced ones.

## Main definitions and results

* `ReducedPoints.reducedClasses k`: the reduced quotient of `π₀` of the resolutions, with
  `ReducedPoints.reducedClassesIso k`.
* `ReducedPoints.resolutionSlice S`, with `ReducedPoints.sliceToOver S` and
  `ReducedPoints.sliceToIndex S`.
* `ReducedPoints.sliceToIndex_cocone`: the cocone of the indices pulls back to that of the slice.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat

noncomputable section

namespace InfinityCat

universe v w

/-- The edge over a vertex of the cocone pulled back along a map to the nerve of its index. -/
theorem nerveCocone_pullback_edge {J C : Type (max v w)} [Category.{v} J] [Category.{v} C]
    {F : J ⥤ C} (c : Limits.Cocone F) {L : SSet.{max v w}} (f : L ⟶ nerve J) (l : L _⦋0⦌) (j : J)
    (hj : f.app _ l = nerveEquiv.symm j) :
    (f ▷ Δ[1] ≫ nerveCocone c).app _ ((L.σ 0 l, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))) :
      (L ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (c.ι.app j) := by
  have e : (f ▷ Δ[1]).app _ ((L.σ 0 l, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))) :
      (L ⊗ Δ[1]) _⦋1⦌) = ((nerve J).σ 0 (nerveEquiv.symm j),
        yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))) :=
    Prod.ext ((σ_naturality_apply f (n := 0) 0 l).trans (congrArg _ hj)) rfl
  exact (congrArg ((nerveCocone c).app _) e).trans
    ((component_eq_app_σ (nerveCocone c) (nerveEquiv.symm j)).symm.trans
      (component_nerveHomotopy c.ι j))

/-- Functors with the same composite have nerves with the same composite. -/
theorem nerveMap_comp_congr {A B B' C : Type w} [Category.{v} A] [Category.{v} B]
    [Category.{v} B'] [Category.{v} C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
    (h : F ⋙ G = F' ⋙ G') :
    nerveMap F ≫ nerveMap G = nerveMap F' ≫ nerveMap G' :=
  congrArg nerveMap h

end InfinityCat

namespace ReducedPoints

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The reduced quotient of `π₀` of the resolutions. -/
def reducedClasses : RanContractible.Algebras k ⥤ CommAlgCat.{u} k :=
  RanContractible.resolution k ⋙ RanContractible.semifreePiZero k ⋙
    CommAlgCat.nilradicalReduction k

/-- It is the reduced quotient of the algebras. -/
def reducedClassesIso :
    reducedClasses k ≅ ObjectProperty.ι _ ⋙ CommAlgCat.nilradicalReduction k :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (RanContractible.resolutionPiZeroIso k) _

/-- On the resolutions the reduced `π₀` is the nerve of that functor. -/
theorem resolutionPoints_reducedPiZero :
    RanContractible.resolutionPoints k ≫ toAnimated k ≫ animatedAlgebras.reducedPiZero k =
      nerveMap (reducedClasses k) := by
  rw [animatedAlgebras.reducedPiZero, ← Category.assoc (toAnimated k),
    ← Category.assoc (RanContractible.resolutionPoints k), RanContractible.resolutionPoints_piZero]
  rfl

variable {k} (A : CommAlgCat.{u} k)

/-- The algebras of finite type over `A`, as algebras of finite type. -/
def toAlgebras : AlgebrasOver A ⥤ RanContractible.Algebras k :=
  ObjectProperty.lift _ ((isFiniteTypeOver A).ι ⋙ Over.forget A) fun B => B.property

variable [IsReduced A]

/-- The reduction in the form of the classes of the resolution. -/
def classIndex : AlgebrasOver A ⥤ Index A :=
  (isIndex A).lift
    { obj := fun B => Over.mk ((reducedClassesIso k).hom.app ((toAlgebras A).obj B) ≫
        CommAlgCat.ofHom (reductionHom A B.obj))
      map := fun {B C} f => Over.homMk ((reducedClasses k).map ((toAlgebras A).map f))
        (by
          refine ((reducedClassesIso k).hom.naturality_assoc ((toAlgebras A).map f) _).trans ?_
          exact congrArg (((reducedClassesIso k).hom.app ((toAlgebras A).obj B)) ≫ ·)
            (Over.w ((toIndex A).map f).hom))
      map_id := fun B => Over.OverMorphism.ext (by
        exact (congrArg (reducedClasses k).map ((toAlgebras A).map_id B)).trans
          ((reducedClasses k).map_id _))
      map_comp := fun f g => Over.OverMorphism.ext (by
        exact (congrArg (reducedClasses k).map ((toAlgebras A).map_comp f g)).trans
          ((reducedClasses k).map_comp _ _)) }
    fun B =>
      have h : Algebra.FiniteType k ((toIndex A).obj B).obj.left ∧
          IsReduced ((toIndex A).obj B).obj.left := ((toIndex A).obj B).property
      let i := (reducedClassesIso k).app ((toAlgebras A).obj B)
      ⟨@Algebra.FiniteType.of_surjective _ _ _ _ _ _ _ _ h.1 i.inv.hom fun c =>
          ⟨i.hom.hom c, congr($(i.hom_inv_id).hom c)⟩,
        ⟨fun c hc => by
          have hz : i.hom.hom c = 0 := h.2.eq_zero _ (hc.map i.hom.hom)
          exact (congr($(i.hom_inv_id).hom c)).symm.trans
            ((congrArg i.inv.hom hz).trans (map_zero _))⟩⟩

/-- The two forms of the reduction agree. -/
def classIndexIso : classIndex A ≅ toIndex A :=
  NatIso.ofComponents
    (fun B => (isIndex A).isoMk
      (@Over.isoMk _ _ A ((classIndex A).obj B).obj ((toIndex A).obj B).obj
        (show ((classIndex A).obj B).obj.left ≅ ((toIndex A).obj B).obj.left from
          (reducedClassesIso k).app ((toAlgebras A).obj B)) rfl))
    fun f => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((reducedClassesIso k).hom.naturality ((toAlgebras A).map f)))

variable {A} (S : (DGAlgebra k) _⦋0⦌)

/-- The reduced quotient of the components of a dg algebra. -/
@[reducible] def sliceTarget : CommAlgCat.{u} k :=
  nerveEquiv ((toAnimated k ≫ animatedAlgebras.reducedPiZero k).app _ S)

instance isReduced_sliceTarget : IsReduced (sliceTarget S) :=
  isReduced_quotient_nilradical

/-- The resolutions with a map to `S`. -/
abbrev resolutionSlice : SSet.{u + 1} :=
  (baseChange.complex (altSliceOver.forget (yonedaEquiv.symm S : Δ[0] ⟶ DGAlgebra k))
    (RanContractible.resolutionPoints k) : SSet.{u + 1})

/-- The algebra of a point of the slice. -/
abbrev sliceBase : resolutionSlice S ⟶ nerve (RanContractible.Algebras k) :=
  (baseChange.complex (altSliceOver.forget _) (RanContractible.resolutionPoints k)).ι ≫ fst _ _

/-- The map to `S` of a point of the slice. -/
abbrev sliceMap : resolutionSlice S ⟶ altSliceOver (yonedaEquiv.symm S : Δ[0] ⟶ DGAlgebra k) :=
  (baseChange.complex (altSliceOver.forget _) (RanContractible.resolutionPoints k)).ι ≫ snd _ _

theorem sliceBase_comp :
    sliceBase S ≫ RanContractible.resolutionPoints k = sliceMap S ≫ altSliceOver.forget _ := by
  ext d x
  exact x.2

/-- The cocone of the slice, in ordinary algebras. -/
abbrev sliceCocone : resolutionSlice S ⊗ Δ[1] ⟶ nerve (CommAlgCat.{u} k) :=
  sliceMap S ▷ Δ[1] ≫ altSliceOver.cocone S ≫ toAnimated k ≫ animatedAlgebras.reducedPiZero k

theorem ι₀_sliceCocone : ι₀ ≫ sliceCocone S = sliceBase S ≫ nerveMap (reducedClasses k) := by
  rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone,
    ← Category.assoc (sliceMap S), ← sliceBase_comp, Category.assoc, resolutionPoints_reducedPiZero]

theorem ι₁_sliceCocone :
    ι₁ ≫ sliceCocone S = const (nerveEquiv.symm (sliceTarget S)) := by
  rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, SSet.const_comp,
    SSet.comp_const]
  exact congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm

/-- The algebra of a vertex of the slice. -/
abbrev sliceAlgebra (l : (resolutionSlice S) _⦋0⦌) : RanContractible.Algebras k :=
  nerveEquiv ((sliceBase S).app _ l)

theorem exists_sliceLeg :
    ∃ α : ∀ l, (reducedClasses k).obj (sliceAlgebra S l) ⟶ sliceTarget S,
      (∀ l, (sliceCocone S).app _ (((resolutionSlice S).σ 0 l,
        yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (resolutionSlice S ⊗ Δ[1]) _⦋1⦌) =
          ComposableArrows.mk₁ (α l)) ∧
      ∀ {l l' : (resolutionSlice S) _⦋0⦌} (e : Edge l l'),
        (reducedClasses k).map (nerve.homEquiv (e.map (sliceBase S))) ≫ α l' = α l := by
  obtain ⟨a, α, ha, hα, hc⟩ :=
    exists_legs_of_cocone.{u, u + 1} (D := CommAlgCat.{u} k) (K := resolutionSlice S)
      (sliceCocone S) (ι₀_sliceCocone S) (nerveEquiv.symm (sliceTarget S)) (ι₁_sliceCocone S)
  obtain rfl : sliceTarget S = a := nerveEquiv.symm.injective ha
  refine ⟨α, hα, fun {l l'} e => ?_⟩
  rw [← homEquiv_map_comp_nerveMap.{u, u + 1} (sliceBase S) (reducedClasses k) e]
  exact hc e

/-- The map to the reduced quotient of a vertex of the slice. -/
def sliceLeg (l : (resolutionSlice S) _⦋0⦌) :
    (reducedClasses k).obj (sliceAlgebra S l) ⟶ sliceTarget S :=
  (exists_sliceLeg S).choose l

theorem sliceLeg_edge (l : (resolutionSlice S) _⦋0⦌) :
    (sliceCocone S).app _ (((resolutionSlice S).σ 0 l,
      yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (resolutionSlice S ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ (sliceLeg S l) :=
  (exists_sliceLeg S).choose_spec.1 l

theorem sliceLeg_comp {l l' : (resolutionSlice S) _⦋0⦌} (e : Edge l l') :
    (reducedClasses k).map (nerve.homEquiv (e.map (sliceBase S))) ≫ sliceLeg S l' =
      sliceLeg S l :=
  (exists_sliceLeg S).choose_spec.2 e

/-- The map to the reduced quotient of the algebra of a vertex of the slice. -/
def slicePoint (l : (resolutionSlice S) _⦋0⦌) : (sliceAlgebra S l).obj ⟶ sliceTarget S :=
  (CommAlgCat.toReduction k).app _ ≫ (reducedClassesIso k).inv.app (sliceAlgebra S l) ≫ sliceLeg S l

theorem slicePoint_comp {l l' : (resolutionSlice S) _⦋0⦌} (e : Edge l l') :
    (nerve.homEquiv (e.map (sliceBase S))).hom ≫ slicePoint S l' = slicePoint S l := by
  let f : sliceAlgebra S l ⟶ sliceAlgebra S l' := nerve.homEquiv (e.map (sliceBase S))
  refine ((CommAlgCat.toReduction k).naturality_assoc f.hom _).trans ?_
  refine congrArg ((CommAlgCat.toReduction k).app _ ≫ ·) ?_
  refine ((reducedClassesIso k).inv.naturality_assoc f _).trans ?_
  exact congrArg ((reducedClassesIso k).inv.app _ ≫ ·) (sliceLeg_comp S e)

/-- The slice maps to the algebras over the reduced quotient. -/
def sliceToOver :
    resolutionSlice S ⟶ (nerve (AlgebrasOver (sliceTarget S)) : SSet.{u + 1}) :=
  nerveLift (fun l => (⟨Over.mk (slicePoint S l), (sliceAlgebra S l).property⟩ :
      AlgebrasOver (sliceTarget S)))
    (fun e => ObjectProperty.homMk (Over.homMk (nerve.homEquiv (e.map (sliceBase S))).hom
      (slicePoint_comp S e)))
    (fun l => ObjectProperty.hom_ext _ (Over.OverMorphism.ext (congrArg (fun f => f.hom)
      ((congrArg nerve.homEquiv (Edge.map_id l (sliceBase S))).trans (nerve.homEquiv_id _)))))
    (fun h => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (congrArg (fun f => f.hom) (nerve.homEquiv_comp (h.map (sliceBase S))))))

/-- The slice maps to the reduced algebras of finite type over the reduced quotient. -/
def sliceToIndex : resolutionSlice S ⟶ (nerve (Index (sliceTarget S)) : SSet.{u + 1}) :=
  sliceToOver S ≫ nerveMap (classIndex (sliceTarget S))

theorem sliceToOver_app_zero (l : (resolutionSlice S) _⦋0⦌) :
    (sliceToOver S).app (op ⦋0⦌) l =
      nerveEquiv.symm (⟨Over.mk (slicePoint S l), (sliceAlgebra S l).property⟩ :
        AlgebrasOver (sliceTarget S)) := by
  unfold sliceToOver
  apply nerveLift_app_zero
  exact fun h => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun f => f.hom) (nerve.homEquiv_comp (h.map (sliceBase S)))))

/-- The map to the algebras over the reduced quotient lies over the algebras. -/
theorem sliceToOver_comp_toAlgebras :
    sliceToOver S ≫ nerveMap (toAlgebras (sliceTarget S)) = sliceBase S := by
  refine hom_ext_of_app_one fun e => ?_
  let obj : (resolutionSlice S) _⦋0⦌ → AlgebrasOver (sliceTarget S) := fun l =>
    ⟨Over.mk (slicePoint S l), (sliceAlgebra S l).property⟩
  let f : obj ((resolutionSlice S).δ 1 e) ⟶ obj ((resolutionSlice S).δ 0 e) :=
    ObjectProperty.homMk (Over.homMk (nerve.homEquiv ((Edge.mk' e).map (sliceBase S))).hom
      (slicePoint_comp S (Edge.mk' e)))
  have h₁ : (sliceToOver S).app (op ⦋1⦌) (Edge.mk' e).edge = ComposableArrows.mk₁ f := by
    unfold sliceToOver
    apply nerveLift_app_edge
    exact fun h => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (congrArg (fun f => f.hom) (nerve.homEquiv_comp (h.map (sliceBase S)))))
  exact ((congrArg ((nerveMap (toAlgebras (sliceTarget S))).app (op ⦋1⦌)) h₁).trans
    (nerveMap_app_mk₁ (toAlgebras (sliceTarget S)) _)).trans
      (mk₁_homEquiv_map (sliceBase S) (Edge.mk' e))

/-- The reduction of the point of a vertex of the slice is its leg. -/
theorem classIndex_slicePoint (l : (resolutionSlice S) _⦋0⦌) :
    (reducedClassesIso k).hom.app (sliceAlgebra S l) ≫
      CommAlgCat.ofHom (reductionHom (sliceTarget S) (Over.mk (slicePoint S l))) =
        sliceLeg S l := by
  have h : CommAlgCat.ofHom (reductionHom (sliceTarget S) (Over.mk (slicePoint S l))) =
      ((reducedClassesIso k).inv.app (sliceAlgebra S l) ≫ sliceLeg S l :) :=
    CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl))
  exact (congrArg ((reducedClassesIso k).hom.app (sliceAlgebra S l) ≫ ·) h).trans
    ((reducedClassesIso k).hom_inv_id_app_assoc (sliceAlgebra S l) _)

/-- **The cocone of the indices pulls back to that of the slice.** -/
theorem sliceToIndex_cocone :
    sliceToIndex S ▷ Δ[1] ≫ nerveCocone (indexForgetCocone (sliceTarget S)) = sliceCocone S := by
  refine cylinder_hom_ext ?_ ?_ fun l => ?_
  · rw [ι₀_comp_assoc, ι₀_nerveCocone, ι₀_sliceCocone, sliceToIndex, Category.assoc,
      ← sliceToOver_comp_toAlgebras, Category.assoc]
    exact congrArg (sliceToOver S ≫ ·) (InfinityCat.nerveMap_comp_congr rfl)
  · rw [ι₁_comp_assoc, ι₁_nerveCocone, ι₁_sliceCocone]
    exact comp_const _ _
  · rw [sliceLeg_edge S l]
    let B : AlgebrasOver (sliceTarget S) :=
      ⟨Over.mk (slicePoint S l), (sliceAlgebra S l).property⟩
    have hj : (sliceToIndex S).app _ l =
        nerveEquiv.symm ((classIndex (sliceTarget S)).obj B) :=
      (NatTrans.comp_app_apply _ _ _ _).trans
        ((congrArg ((nerveMap (classIndex (sliceTarget S))).app (op ⦋0⦌))
          (sliceToOver_app_zero S l)).trans (ComposableArrows.ext₀ rfl))
    refine (InfinityCat.nerveCocone_pullback_edge.{u, u + 1}
      (indexForgetCocone (sliceTarget S)) (sliceToIndex S) l _ hj).trans ?_
    exact congrArg ComposableArrows.mk₁ (classIndex_slicePoint S l)

end ReducedPoints

end
