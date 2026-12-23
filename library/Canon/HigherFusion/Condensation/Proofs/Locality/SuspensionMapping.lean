import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Backward
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# Mapping spaces out of suspensions

The simplices of the mapping space out of a suspension with constant values at the two objects are
those of the mapping space into the strict morphisms between these values.

## Main definitions

* `HigherFusion.Condensation.suspensionTensor A K`: the collapse of a tensor over the two objects.
* `HigherFusion.Condensation.suspensionMap a b A`: the map of mapping spaces.
* `HigherFusion.Condensation.HasEnds`: constant values at the two objects.

## Main results

* `HigherFusion.Condensation.suspensionMap_injective`
* `HigherFusion.Condensation.mem_range_suspensionMap_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom homι objectSimplex)

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {A B : NUpleSimplicialSpace.{u} n}

/-- A suspension tensored with a simplicial set collapses onto the suspension of the tensor over
the two objects. -/
def suspensionTensor (A : NUpleSimplicialSpace.{u} n) (K : SSet.{u}) :
    suspension.obj A ⋙ tensorRight K ⟶ suspension.obj (A ⋙ tensorRight K) where
  app Q :=
    { app := fun j => ↾fun (x : SuspensionSimplex A Q.unop j × K.obj j) =>
        (⟨(x.1.1.1, x.1.1.2.map fun z => (z, x.2)), Option.map_eq_none_iff.trans x.1.2⟩ :
          SuspensionSimplex (A ⋙ tensorRight K) Q.unop j)
      naturality := fun j j' θ => by
        ext ⟨⟨⟨⟨c⟩, z⟩, hz⟩, t⟩
        refine SuspensionSimplex.ext rfl ?_
        cases z <;> rfl }
  naturality Q Q' φ := by
    ext j ⟨⟨⟨⟨c⟩, z⟩, hz⟩, t⟩
    refine SuspensionSimplex.ext rfl ?_
    change (if _ then none else z.map _).map _ = if _ then none else (z.map _).map _
    by_cases h : IsConstantMap (φ.unop 0 ≫ c)
    · exact (congrArg (Option.map _) (if_pos h)).trans (if_pos h).symm
    · refine ((congrArg (Option.map _) (if_neg h)).trans ?_).trans (if_neg h).symm
      cases z <;> rfl

/-- Maps into strict morphisms as maps out of the suspension. -/
def suspensionMap (a b : X.Obj) (A : NUpleSimplicialSpace.{u} n) :
    Canon.mapSpace A (Hom a b) ⟶ Canon.mapSpace (suspension.obj A) X where
  app _ := ↾fun φ => suspensionTensor A _ ≫ suspensionDesc φ
  naturality l l' θ := by
    ext φ
    refine NatTrans.ext (funext fun Q => ?_)
    ext j ⟨⟨⟨⟨c⟩, z⟩, hz⟩, t⟩
    cases z <;> rfl

/-- The map is natural in the source. -/
theorem suspensionMap_precomp (a b : X.Obj) (f : A ⟶ B) :
    suspensionMap a b B ≫ Canon.mapSpace.precomp (suspension.map f) X =
      Canon.mapSpace.precomp f (Hom a b) ≫ suspensionMap a b A := by
  ext l φ
  refine NatTrans.ext (funext fun Q => ?_)
  ext j ⟨⟨⟨⟨c⟩, z⟩, hz⟩, t⟩
  cases z <;> rfl

/-- The arrows of a map out of a tensor of a suspension. -/
def tensorArrows {K : SSet.{u}} (ψ : suspension.obj A ⋙ tensorRight K ⟶ X) :
    A ⋙ tensorRight K ⟶ X.curry _⦋1⦌ where
  app k := (suspensionEdge A).app k ▷ K ≫ ψ.app (op ((consFunctor n).obj (⦋1⦌, k.unop)))
  naturality k k' φ := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (ψ.naturality
      ((consFunctor n).map (Prod.mkHom (𝟙 ⦋1⦌) φ.unop)).op)).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((comp_whiskerRight _ _ K).symm.trans
      ((congrArg (· ▷ K) ((suspensionEdge A).naturality φ)).trans
        (comp_whiskerRight _ _ K)))).trans (Category.assoc _ _ _))

/-- A map out of a tensor of a suspension commutes with the maps of indices. -/
theorem app_mapIndex {K : SSet.{u}} (ψ : suspension.obj A ⋙ tensorRight K ⟶ X)
    {Q Q' : Fin (n + 1) → SimplexCategory} (φ : Q' ⟶ Q) {j : SimplexCategoryᵒᵖ}
    (q : SuspensionSimplex A Q j) (t : K.obj j) :
    (ψ.app (op Q')).app j (SuspensionSimplex.mapIndex φ q, t) =
      (X.map φ.op).app j ((ψ.app (op Q)).app j (q, t)) :=
  congrArg (fun s => (s.app j) ((q, t) : SuspensionSimplex A Q j × K.obj j)) (ψ.naturality φ.op)

/-- The map `ψ` is constant at `a` and at `b` over the two objects of the suspension. -/
def HasEnds {K : SSet.{u}} (ψ : suspension.obj A ⋙ tensorRight K ⟶ X) (a b : X.Obj) : Prop :=
  ∀ (Q : Fin (n + 1) → SimplexCategory) (j : SimplexCategoryᵒᵖ)
    (p : SuspensionSimplex A Q j) (t : K.obj j), p.1.2 = none →
      (ψ.app (op Q)).app j (p, t) = endValue a b Q j (p.1.1.down.toOrderHom 0)

/-- The arrows of the map given by a map into strict morphisms are those morphisms. -/
theorem tensorArrows_suspensionTensor {K : SSet.{u}} {a b : X.Obj}
    (φ : A ⋙ tensorRight K ⟶ Hom a b) :
    tensorArrows (suspensionTensor A K ≫ suspensionDesc φ) = arrowsOf φ := by
  ext k j ⟨z, t⟩
  have h : spread (K := (consFunctor n).obj (⦋1⦌, k.unop)) (𝟙 ⦋1⦌) = 𝟙 _ := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  change (X.map (spread (K := (consFunctor n).obj (⦋1⦌, k.unop)) (𝟙 ⦋1⦌)).op).app j
    (((arrowsOf φ).app k).app j (z, t)) = _
  exact congrArg (fun s => (X.map (Quiver.Hom.op s)).app j _) h |>.trans
    (congrArg (fun s : X.obj _ ⟶ X.obj _ => s.app j _) (X.map_id _))

/-- Distinct maps into strict morphisms give distinct maps out of the suspension. -/
theorem suspensionMap_injective (a b : X.Obj) (A : NUpleSimplicialSpace.{u} n)
    (l : SimplexCategoryᵒᵖ) : Function.Injective ((suspensionMap a b A).app l) := by
  intro φ φ' h
  have e := (tensorArrows_suspensionTensor φ).symm.trans
    ((congrArg tensorArrows h).trans (tensorArrows_suspensionTensor φ'))
  have e' : φ ≫ homι a b = φ' ≫ homι a b :=
    (cancel_mono ((sliceIso X).hom.app (op ⦋1⦌))).1
      ((Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm))
  refine NatTrans.ext (funext fun k => ?_)
  ext j x
  have e'' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e' k) j) x
  exact Subtype.ext e''

/-- The value over an end of the arrows of a map with constant ends. -/
theorem HasEnds.map_tensorArrows {K : SSet.{u}} {ψ : suspension.obj A ⋙ tensorRight K ⟶ X}
    {a b : X.Obj} (hψ : HasEnds ψ a b) (v : Fin 2) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {j : SimplexCategoryᵒᵖ} (x : ((A ⋙ tensorRight K).obj k).obj j) :
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k).app j
        (((tensorArrows ψ).app k).app j x) =
      endValue a b ((consFunctor n).obj (⦋0⦌, k.unop)) j v := by
  obtain ⟨z, t⟩ := x
  let φ : (consFunctor n).obj (⦋0⦌, k.unop) ⟶ (consFunctor n).obj (⦋1⦌, k.unop) :=
    (consFunctor n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 k.unop))
  have hc : IsConstantMap (φ 0 ≫ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌)) := rfl
  let q : SuspensionSimplex A ((consFunctor n).obj (⦋1⦌, k.unop)) j :=
    ⟨(⟨𝟙 ⦋1⦌⟩, some z), iff_of_false (Option.some_ne_none z) not_isConstantMap_id⟩
  refine (app_mapIndex ψ φ q t).symm.trans ?_
  exact hψ _ j (SuspensionSimplex.mapIndex φ q) t (if_pos hc)

/-- A map with constant ends comes from one into strict morphisms. -/
theorem HasEnds.exists_eq {K : SSet.{u}} {ψ : suspension.obj A ⋙ tensorRight K ⟶ X}
    {a b : X.Obj} (hψ : HasEnds ψ a b) :
    ∃ φ : A ⋙ tensorRight K ⟶ Hom a b, suspensionTensor A K ≫ suspensionDesc φ = ψ := by
  let α := tensorArrows ψ ≫ (sliceIso X).inv.app (op ⦋1⦌)
  have hv : ∀ (v : Fin 2) (k : (Fin n → SimplexCategory)ᵒᵖ) (j : SimplexCategoryᵒᵖ)
      (x : ((A ⋙ tensorRight K).obj k).obj j),
      (((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k).app j
          ((α.app k).app j x) =
        (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋0⦌)).obj k).map
          (SimplexCategory.const j.unop ⦋0⦌ 0).op (objectSimplex (![a, b] v) k.unop) :=
      fun v k j x => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((sliceIso X).inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op) k) j)
      (((tensorArrows ψ).app k).app j x)).symm.trans ?_
    refine (congrArg (((((sliceIso X).inv).app (op ⦋0⦌)).app k).app j)
      (hψ.map_tensorArrows v k x)).trans ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (const_objectSimplex_comp_sliceIso (![a, b] v) k.unop) j)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const j.unop ⦋0⦌ 0))
    refine (congrArg (((((sliceIso X).inv).app (op ⦋0⦌)).app k).app j) e.symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((sliceIso X).hom_inv_id_app (op ⦋0⦌)) k) j) _
  let φ : A ⋙ tensorRight K ⟶ Hom a b := liftHom α a b fun k m σ => by
    refine ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩,
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩⟩
    · have h := hv 0 k m σ
      rw [← SimplexCategory.δ_one_eq_const] at h
      exact h.symm
    · have h := hv 1 k m σ
      rw [← SimplexCategory.δ_zero_eq_const] at h
      exact h.symm
  have hφ : arrowsOf φ = tensorArrows ψ := by
    have : φ ≫ homι a b = α := rfl
    rw [arrowsOf, reassoc_of% this]
    change (tensorArrows ψ ≫ _) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  refine ⟨φ, NatTrans.ext (funext fun Q => ?_)⟩
  ext j ⟨⟨⟨⟨c⟩, z⟩, hz⟩, t⟩
  cases z with
  | none => exact (hψ Q.unop j ⟨(⟨c⟩, none), hz⟩ t rfl).symm
  | some z =>
    have hc : ¬ IsConstantMap c := fun h => Option.some_ne_none z (hz.2 h)
    change (X.map (spread c).op).app j (((arrowsOf φ).app (op (restIndex Q.unop))).app j (z, t)) = _
    rw [hφ]
    refine (app_mapIndex ψ (spread c) _ t).symm.trans ?_
    refine congrArg (fun p => (ψ.app Q).app j (p, t)) (SuspensionSimplex.ext ?_ ?_)
    · exact Category.comp_id c
    · change (if IsConstantMap (spread c 0 ≫ 𝟙 ⦋1⦌) then none else _) = some z
      rw [if_neg (fun h => hc (by
        change IsConstantMap (c ≫ 𝟙 ⦋1⦌) at h
        rwa [Category.comp_id] at h))]
      exact congrArg some (congrArg (fun s => s.app j z) (A.map_id _))

/-- The maps given by maps into strict morphisms have constant ends. -/
theorem hasEnds_suspensionTensor {K : SSet.{u}} {a b : X.Obj}
    (φ : A ⋙ tensorRight K ⟶ Hom a b) :
    HasEnds (suspensionTensor A K ≫ suspensionDesc φ) a b := by
  rintro Q j ⟨⟨⟨c⟩, z⟩, hz⟩ t rfl
  rfl

/-- The image consists of the maps with constant ends. -/
theorem mem_range_suspensionMap_iff (a b : X.Obj) (A : NUpleSimplicialSpace.{u} n)
    {l : SimplexCategoryᵒᵖ} (ψ : (Canon.mapSpace (suspension.obj A) X).obj l) :
    ψ ∈ Set.range ((suspensionMap a b A).app l) ↔ HasEnds ψ a b :=
  ⟨fun ⟨φ, hφ⟩ => hφ ▸ hasEnds_suspensionTensor φ,
    fun h => let ⟨φ, hφ⟩ := h.exists_eq; ⟨φ, hφ⟩⟩

end HigherFusion.Condensation
