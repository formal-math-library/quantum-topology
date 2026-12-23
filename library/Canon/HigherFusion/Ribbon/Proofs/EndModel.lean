import Canon.HigherFusion.Ribbon.Proofs.EndLabels
import Canon.HigherFusion.Ribbon.Proofs.EndSmoothing

/-!
# Smooth families with ends model continuous ones

The pairs of a family of labelled tangles with a continuous map of ends, all labels at a parameter
ending at its value there, form a model of families, as smoothing keeps the ends of the labels.
So the labelled tangles over extended simplices with one end at each parameter are weakly
equivalent to the continuous such pairs over topological simplices.

## Main definitions

* `HigherFusion.endModel π K`: the model.
* `HigherFusion.toEndSub π`: restriction to topological simplices.

## Main results

* `HigherFusion.isWeakEquivalence_toEndSub`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set HigherBord
open HigherTangle Canon.Bordism
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled LabelledSimplex PathSpace pathStart labelModel)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The end of a label. -/
abbrev pathEnd : C(PathSpace π, X) :=
  ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- A member and a point at which all its labels end, continuously. -/
def IsEndFamily {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]
    (v : P → TangMember π K × X) : Prop :=
  IsTangFamily (fun s ↦ (v s).1) ∧ Continuous (fun s ↦ (v s).2) ∧ ∀ s, EndsAt (v s).2 (v s).1

/-- **The model of families with ends.** -/
def endModel (K : Fin (k + n) → ℕ) : FamilyModel where
  Member := TangMember π K × X
  IsFamily v := IsEndFamily π v
  isFamily_comp hv φ := ⟨hv.1.comp φ, hv.2.1.comp φ.continuous, fun s ↦ hv.2.2 (φ s)⟩
  isFamily_glue C hC hcov hv := ⟨IsTangFamily.of_closedCover C hC hcov fun j ↦ (hv j).1,
    (locallyFinite_of_finite C).continuous (iUnion_eq_univ_iff.2 hcov) hC
      fun j ↦ continuousOn_iff_continuous_domRestrict.2 (hv j).2.1,
    fun s ↦ by
      obtain ⟨j, hj⟩ := hcov s
      exact (hv j).2.2 ⟨s, hj⟩⟩
  IsSmooth v := (tangModel π K).IsSmooth (fun s ↦ (v s).1) ∧
    Continuous (fun s ↦ (v s).2) ∧ ∀ s, EndsAt (v s).2 (v s).1
  isFamily_of_isSmooth hv := ⟨hv.1.1, hv.2⟩
  isSmooth_comp hv f :=
    ⟨(tangModel π K).isSmooth_comp hv.1 f, hv.2.1.comp (ExtSimplex.continuous_map f),
      fun _ ↦ hv.2.2 _⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).1.base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink θ v := (v.1.shrink θ, v.2)
  shrink_zero v := Prod.ext ((tangModel π K).shrink_zero v.1) rfl
  isFamily_shrink hv θ := ⟨hv.1.shrink θ, hv.2⟩
  isSmooth_shrink hv c := ⟨(tangModel π K).isSmooth_shrink hv.1 c, hv.2⟩
  isRoomy_shrink_one hv := hv.1.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.1.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {l v} F hv hr hF := by
    obtain ⟨W, hW, he, h0, hs, hr', hF'⟩ := exists_endSmoothing F _ hv.1 hr
      (fun j hj m f hf ↦ (hF j hj m f hf).1.2) hv.2.2
    have hc : Continuous fun q : ExtSimplex l × unitInterval ↦ (v q.1).2 :=
      hv.2.1.comp continuous_fst
    exact ⟨fun q ↦ (W q, (v q.1).2), ⟨hW, hc, he⟩, fun s ↦ Prod.ext (h0 s) rfl,
      ⟨⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs⟩, hv.2.1, fun s ↦ he (s, 1)⟩, hr',
      fun j hj s t hst ↦ Prod.ext (hF' j hj s t hst) rfl⟩

variable {π} in
/-- The labels of the family of a simplex end where those of the simplex do. -/
theorem forall_endsAt_simplexMembers_iff {K : Fin (k + n) → ℕ} {l : ℕ}
    (τ : LabelledSimplex (r := 0) (pathStart π) K l) (γ : C(ExtSimplex l, X)) :
    (∀ s, EndsAt (γ s) (simplexMembers τ s)) ↔ HasEnds (pathEnd π) τ γ := by
  refine ⟨fun h q ↦ ?_, fun h s e z hz ↦ ?_⟩
  · have hq : ofEuclid (k + n) q.1.1 ∈ (simplexMembers τ q.1.2).base.union :=
      mem_union_stableTuple.2 ⟨funext fun j ↦ by simp [ofEuclid, inclLinear],
        by rw [toEuclid_ofEuclid]; exact q.2⟩
    refine Eq.trans ?_ (h q.1.2 _ _ (label_simplexMembers_of_mem τ hq))
    exact congrArg (fun z : PathSpace π ↦ z.1.1)
      (τ.label_congr (Prod.ext (toEuclid_ofEuclid q.1.1).symm rfl))
  · by_cases he : e ∈ (simplexMembers τ s).base.union
    · obtain rfl := Option.some_injective _ ((label_simplexMembers_of_mem τ he).symm.trans hz)
      exact h _
    · exact absurd (hz.symm.trans (label_simplexMembers_of_notMem τ he)) (Option.some_ne_none z)

variable {π} in
/-- At a point of a topological simplex the labels end at the point of the restricted simplex. -/
theorem endsAt_toSing {K : Fin (k + n) → ℕ} {L : SimplexCategoryᵒᵖ}
    (τ : LabelledSimplex (r := 0) (pathStart π) K L.unop.len) (γ : C(ExtSimplex L.unop.len, X))
    (h : HasEnds (pathEnd π) τ γ) (s : Canon.TopologicalSimplex L.unop.len) :
    EndsAt (simplexPoint ((HigherCat.extSing.toSing X).app L γ) s)
      (simplexMembers τ (stdToExt s)) :=
  fun e z hz ↦ ((forall_endsAt_simplexMembers_iff τ γ).2 h (stdToExt s) e z hz).trans
    (HigherCat.extSing.toSing_app_apply L γ s).symm

/-- Restriction to topological simplices, of tangles and of simplices of ends. -/
def restrictAmbient : labelAmbient (pathStart π) X ⟶ endAmbient π where
  app d := (toLabelDiagram π).app d ⊗ₘ HigherCat.extSing.toSing X
  naturality d d' g := by
    change ((Labelled (pathStart π)).map g ▷ _) ≫
        ((toLabelDiagram π).app d' ⊗ₘ HigherCat.extSing.toSing X) =
      ((toLabelDiagram π).app d ⊗ₘ HigherCat.extSing.toSing X) ≫
        ((labelModel π).diagram.map g ▷ _)
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      (toLabelDiagram π).naturality, Category.id_comp, Category.comp_id]

variable {π} in
/-- Restrictions lie in the pairs with ends. -/
theorem restrictAmbient_mem {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((endLabelled (pathStart π) (pathEnd π)).toDiagram.obj d).obj L) :
    (endSub π (univ : Set X)).Mem (((restrictAmbient π).app d).app L z.1) :=
  ⟨fun _ ↦ trivial, fun s ↦ endsAt_toSing
    (z.1.1 : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (d.unop i).len) L.unop.len)
    (z.1.2 : C(ExtSimplex L.unop.len, X)) z.2 s⟩

/-- Labelled tangles with ends, restricted to topological simplices. -/
def toEndSub : (endLabelled (pathStart π) (pathEnd π)).toDiagram ⟶
    (endSub π (univ : Set X)).toDiagram :=
  Sub.lift ((endLabelled (pathStart π) (pathEnd π)).ι ≫ restrictAmbient π) _
    fun z ↦ restrictAmbient_mem z

/-- Forgetting the ends commutes with restriction to topological simplices. -/
theorem toEndSub_fst :
    toEndSub π ≫ (endSub π (univ : Set X)).ι ≫ endFst π =
      endLabelledFst (pathStart π) (pathEnd π) ≫ toLabelDiagram π :=
  rfl

/-- **Smooth families with ends model continuous ones.** -/
theorem isWeakEquivalence_toEndSub (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toEndSub π).app d) := by
  let M := endModel π fun i ↦ (d.unop i).len
  let α : (endLabelled (pathStart π) (pathEnd π)).toDiagram.obj d ⟶ M.smooth :=
    { app := fun L ↦ ↾fun z ↦ ⟨fun s ↦ (simplexMembers
          (z.1.1 : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (d.unop i).len) L.unop.len) s,
        (show C(ExtSimplex L.unop.len, X) from z.1.2) s),
        ⟨isTangFamily_simplexMembers _, stableTuple _, rfl⟩,
        (show C(ExtSimplex L.unop.len, X) from z.1.2).continuous,
        (forall_endsAt_simplexMembers_iff _ _).2 z.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext (funext fun s ↦ Prod.ext ?_ rfl)
        exact congrFun (simplexMembers_spatial f.unop.toOrderHom
          (z.1.1 : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (d.unop i).len) L.unop.len)) s }
  have hα : ∀ L, IsIso (α.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun z w h ↦ endLabelled_ext
      (simplexMembers_injective (funext fun s ↦ congrArg (fun v ↦ (v.1 s).1) h))
      (ContinuousMap.ext fun s ↦ congrArg (fun v ↦ (v.1 s).2) h), fun v ↦ by
        obtain ⟨τ, hτ⟩ := exists_simplexMembers_eq v.2.1.1 v.2.1.2
        exact ⟨⟨(τ, ⟨fun s ↦ (v.1 s).2, v.2.2.1⟩),
          (forall_endsAt_simplexMembers_iff τ _).1 fun s ↦ congrFun hτ s ▸ v.2.2.2 s⟩,
          Subtype.ext (funext fun s ↦ Prod.ext (congrFun hτ s) rfl)⟩⟩
  have := NatIso.isIso_of_isIso_app α
  let β : M.cont ⟶ (endSub π (univ : Set X)).toDiagram.obj d :=
    { app := fun L ↦ ↾fun v ↦ ⟨(⟨fun s ↦ (v.1 s).1, v.2.1⟩,
          ((TopCat.of X).toSSetObjEquiv L).symm ⟨fun s ↦ (v.1 s).2, v.2.2.1⟩),
        fun _ ↦ trivial, fun s ↦ by
          have e : simplexPoint (((TopCat.of X).toSSetObjEquiv L).symm
              ⟨fun s ↦ (v.1 s).2, v.2.2.1⟩) s = (v.1 s).2 :=
            DFunLike.congr_fun (Equiv.apply_symm_apply _ _) s
          exact e ▸ v.2.2.2 s⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun s ↦ ?_)
        exact (DFunLike.congr_fun (Equiv.apply_symm_apply _ _) s).trans
          ((simplexPoint_map f _ s).trans
            (DFunLike.congr_fun (Equiv.apply_symm_apply _ _) _)).symm }
  have hβ : ∀ L, IsIso (β.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun v w h ↦ Subtype.ext (funext fun s ↦ Prod.ext
      (congrArg (fun z ↦ z.1.1.1 s) h)
      ((DFunLike.congr_fun (Equiv.apply_symm_apply _ _) s).symm.trans
        ((congrArg (fun z ↦ simplexPoint z.1.2 s) h).trans
          (DFunLike.congr_fun (Equiv.apply_symm_apply _ _) s)))), fun z ↦
      ⟨⟨fun s ↦ (z.1.1.1 s, simplexPoint z.1.2 s), z.1.1.2, (simplexPoint z.1.2).continuous,
          z.2.2⟩, Subtype.ext (Prod.ext rfl (((TopCat.of X).toSSetObjEquiv L).symm_apply_apply _))⟩⟩
  have := NatIso.isIso_of_isIso_app β
  have h : (toEndSub π).app d = α ≫ M.restrict ≫ β := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  rw [h]
  exact (HigherCat.isWeakEquivalence_of_isIso α).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 M.isWeakEquivalence_restrict).comp
      (HigherCat.isWeakEquivalence_of_isIso β))

end HigherFusion

end
