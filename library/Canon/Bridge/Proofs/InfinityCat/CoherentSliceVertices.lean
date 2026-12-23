/-
The vertices of the slice of a coherent nerve given by maps.
-/
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceFamilies
import Canon.Lemmas.InfinityCat.CoherentSliceNerve

/-!
# The vertices of the slice of a coherent nerve given by maps

A map `f : X ⟶ T` is a vertex of the mapping object, hence gives a vertex of the slice of the
coherent nerve under `X`. It is the vertex of the edge of `f`, and for `f = 𝟙` it is strongly
initial.

## Main results

* `CoherentNerve.familyInSlice_app_morphism`
* `CoherentNerve.isStronglyInitial_familyInSlice_id`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet Limits
  InfinityCat InfinityCat.KanExtensions
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X T : C}

/-- The vertex of the lifted mapping object of a map. -/
abbrev mapVertex (f : X ⟶ T) : (liftedHom X T) _⦋0⦌ :=
  ⟨homEquiv' X T f⟩

/-- The simplices of a functor to `C` on two vertices, constant on each mapping object. -/
theorem morphismEdge_sigma (f : X ⟶ T) {i j : ULift.{v} (Fin 2)} (h : i ≤ j)
    {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) {P Q : C} {g : P ⟶ Q}
    (hg : (⟨_, _, (ComposableArrows.mk₁ f).map (homOfLE (show i.down ≤ j.down from h))⟩ :
      Σ A B : C, A ⟶ B) = ⟨P, Q, g⟩) :
    let F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
      (morphismEdge f).edge
    (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d w⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨P, Q, constSimplex g d⟩ :=
  congrArg (fun s : Σ A B : C, A ⟶ B =>
    (⟨s.1, s.2.1, constSimplex s.2.2 d⟩ : Σ A B : C, (sHom A B).obj d)) hg

/-- The cylinder of maps at a vertex is the edge of the map. -/
theorem homCylinder_app_morphism (f : X ⟶ T) :
    (homCylinder X T).app (op ⦋1⦌)
        (((liftedHom X T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mapVertex f),
          stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (liftedHom X T) _⦋1⦌ × (Δ[1] : SSet.{max u v}) _⦋1⦌) =
      (morphismEdge f).edge := by
  let x : (liftedHom X T ⊗ Δ[1]).obj (op ⦋1⦌) :=
    ((liftedHom X T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mapVertex f),
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have ht : ∀ a : ULift.{v} (Fin 2), thr (snd (liftedHom X T) Δ[1]) x a = a.down := fun a => by
    show (stdSimplex.objEquiv.{max u v} (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).toOrderHom a.down = _
    rw [Equiv.apply_symm_apply]
    rfl
  let H := isConstantAtZero_const T (snd (liftedHom X T) Δ[1])
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  have hij : i ≤ j := SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)
  have hle : thr (snd (liftedHom X T) Δ[1]) x i ≤ thr (snd (liftedHom X T) Δ[1]) x j :=
    (thr _ x).monotone hij
  refine (BottomAction.functor_sigma
    (BottomAction.ofHom (fst (liftedHom X T) Δ[1]) x) (H.isBottomed x) i j hle w).trans ?_
  rcases Fin.exists_fin_two.1 ⟨j.down, rfl⟩ with hj | hj
  · have hi : i.down = 0 := le_antisymm (le_of_le_of_eq hij hj) (Fin.zero_le _)
    refine ((BottomTransfer.self X).sigma_bottomApp_zero ((ht i).trans hi) ((ht j).trans hj)
      _ _ _).trans (Eq.symm ?_)
    refine (morphismEdge_sigma f hij w (g := 𝟙 X) ?_).trans ?_
    · obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      obtain rfl : i = 0 := hi
      obtain rfl : j = 0 := hj
      rfl
    · exact congrArg (fun z => (⟨X, X, z⟩ : Σ A B : C, (sHom A B).obj d))
        (constSimplex_id X d)
  · rcases Fin.exists_fin_two.1 ⟨i.down, rfl⟩ with hi | hi
    · refine ((BottomTransfer.self X).sigma_bottomApp_zero_one ((ht i).trans hi)
        ((ht j).trans hj) _ _ _).trans ?_
      refine ((leg_const_sigma X T x i j ((ht i).trans hi) ((ht j).trans hj) w).trans ?_).trans
        (morphismEdge_sigma f hij w (g := f) ?_).symm
      · refine congrArg (fun z => (⟨X, T, z⟩ : Σ A B : C, (sHom A B).obj d)) ?_
        refine (Functor.map_comp_apply (sHom X T) _ _ _).symm.trans
          (congrArg (fun θ => (sHom X T).map θ (homEquiv' X T f)) ?_)
        exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
      · obtain ⟨i⟩ := i
        obtain ⟨j⟩ := j
        obtain rfl : i = 0 := hi
        obtain rfl : j = 1 := hj
        rfl
    · refine ((BottomTransfer.self X).sigma_bottomApp_one ((ht i).trans hi) ((ht j).trans hj)
        _ _ _).trans ?_
      refine (vertexOf_sigma T _ _ (Chains.push
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap w)).trans (Eq.symm ?_)
      refine (morphismEdge_sigma f hij w (g := 𝟙 T) ?_).trans ?_
      · obtain ⟨i⟩ := i
        obtain ⟨j⟩ := j
        obtain rfl : i = 1 := hi
        obtain rfl : j = 1 := hj
        rfl
      · exact congrArg (fun z => (⟨T, T, z⟩ : Σ A B : C, (sHom A B).obj d))
          (constSimplex_id T d)

/-- The vertex of the slice of a map is the vertex of its edge. -/
theorem familyInSlice_app_morphism (f : X ⟶ T) :
    (familyInSlice X T).app (op ⦋0⦌) (mapVertex f) =
      altSlice.edgeVertex (vertexOf X) (morphismEdge f) := by
  refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
  refine altSlice.hom_ext_cylinder ?_ ?_
  · rw [familyInSlice, comp_whiskerRight, Category.assoc, altSlice.lift_cylinder,
      altSlice.edgeVertex_cylinder]
    ext d ⟨z, t⟩
    refine Eq.trans ?_ ((congrArg ((SimplicialNerve C).map (stdSimplex.objEquiv t).op)
      (homCylinder_app_morphism f)))
    refine Eq.trans ?_ (NatTrans.naturality_apply (homCylinder X T) (stdSimplex.objEquiv t).op
      (((liftedHom X T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mapVertex f),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
          (liftedHom X T) _⦋1⦌ × (Δ[1] : SSet.{max u v}) _⦋1⦌))
    refine congrArg ((homCylinder X T).app d) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (Functor.map_comp_apply (liftedHom X T) _ _ _)
      exact congrArg (fun θ => (liftedHom X T).map θ (mapVertex f))
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine Eq.trans ?_ (stdSimplex.map_objEquiv_symm _ _).symm
      exact (stdSimplex.objEquiv.symm_apply_apply t).symm.trans
        (congrArg _ (Category.comp_id _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (familyInSlice_forget X T)).trans ?_)
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg _ (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    exact (congrArg (fun θ => (SimplicialNerve C).map θ (vertexOf T))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (Functor.map_id_apply _ _ _)

/-- The vertex of an identity is strongly initial. -/
theorem isStronglyInitial_familyInSlice_id [∀ A B : C, KanComplex (sHom A B)]
    [Quasicategory (SimplicialNerve C)] (X : C) :
    IsStronglyInitial ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))) := by
  rw [familyInSlice_app_morphism]
  convert HomInitial.isStronglyInitial_identity (vertexOf X) using 1
  refine altSlice.obj_ext ?_ rfl
  have he : (morphismEdge (𝟙 X)).edge = (SimplicialNerve C).σ 0 (vertexOf X) := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.σ 0).op _)
    exact congrArg ((ofNerve C).app _) (nerve.σ₀_mk₀_eq X).symm
  have hc : SSet.yonedaEquiv.symm (morphismEdge (𝟙 X)).edge =
      (SSet.const (vertexOf X) : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C) := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one, he]
  change (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm _ = (fst _ _ ▷ Δ[1]) ≫ SSet.const _
  rw [hc, SSet.comp_const (X := (Δ[0] : SSet.{max u v}) ⊗ Δ[1])]

end CoherentNerve

end
