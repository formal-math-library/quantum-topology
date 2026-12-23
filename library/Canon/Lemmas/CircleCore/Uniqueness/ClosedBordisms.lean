/-
Chains of bordisms between closed curves.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.CircleCore.Geometry.Surfaces

/-!
# Chains of bordisms without corners

The bordisms between closed 1-manifolds are those all of whose corners are empty 0-manifolds. The
planar surfaces that multiply the states on the bounding circle are of this kind.

## Main definition and results

* `AdditionalLemmas.CircleCore.IsClosedBord s`: all corners of the chain `s` are empty.
* `AdditionalLemmas.CircleCore.isClosedBord_surface`: planar surfaces have empty corners.
* `AdditionalLemmas.CircleCore.isClosedBord_circle`: so has the bounding circle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The empty 0-manifolds. -/
abbrev emptyPoints : Set (NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ))) :=
  {x | x.1.2 = fun _ => ∅}

/-- All corners of a chain of bordisms are empty: it lies in the full sub-3-category on the empty
0-manifolds. -/
def IsClosedBord {m : SegalGamma} {a l : ℕ}
    (s : (((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).obj (op (zeroIndex 1))) _⦋l⦌) :
    Prop :=
  s ∈ (subGammaLevel (PBordFrGamma 3 3) emptyPoints Set.univ m
    (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))))).obj (op ⦋l⦌)

/-- Faces and changes of colours keep closed bordisms. -/
theorem IsClosedBord.map {m m' : SegalGamma} {a b l : ℕ}
    {s : (((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).obj (op (zeroIndex 1))) _⦋l⦌}
    (hs : IsClosedBord s) (γ : m ⟶ m') (β : ⦋b⦌ ⟶ ⦋a⦌) :
    IsClosedBord (((gridsMap γ (𝟙 _) β).app _).app _ s) := by
  have h₁ := app_mem_subGammaLevel (PBordFrGamma 3 3) emptyPoints Set.univ γ _ hs
  have h₂ := map_mem_subGammaLevel (PBordFrGamma 3 3) emptyPoints Set.univ m'
    ((consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ 𝟙 ((consFunctor 1).obj (⦋a⦌, zeroIndex 1)))).op h₁
  exact map_mem_subGammaLevel (PBordFrGamma 3 3) emptyPoints Set.univ m'
    ((consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ (consFunctor 1).map (β ×ₘ 𝟙 (zeroIndex 1)))).op h₂

/-- The corners of a chain of bordisms in several colours are empty when they are so in each. -/
theorem isClosedBord_iff {m a l : ℕ} {s : ((Bord m a).obj (op (zeroIndex 1))) _⦋l⦌} :
    IsClosedBord s ↔ ∀ (v : op ⦋l⦌ ⟶ op ⦋0⦌)
      (φ : op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
        op (zeroIndex 3)) β,
      ((((PBordFrGamma 3 3).obj m).map φ).app (op ⦋0⦌)
        ((((PBordFrGamma 3 3).obj m).obj _).map v s)).1.2 β = ∅ := by
  constructor
  · intro h v φ β
    have h₁ := congrFun ((h (SegalGamma.ofFun fun _ => 1) v).1 φ) 0
    have h₂ : (⋃ β : Fin m, ⋃ (_ : (Fin.cases 0 (fun _ => 1) β.succ : Fin 2) = (0 : Fin 1).succ),
      ((((PBordFrGamma 3 3).obj m).map φ).app (op ⦋0⦌)
        ((((PBordFrGamma 3 3).obj m).obj _).map v s)).1.2 β) = ∅ := h₁
    simp only [Set.iUnion_eq_empty] at h₂
    exact h₂ β rfl
  · intro h g v
    refine ⟨fun φ => funext fun j => ?_, fun _ => trivial⟩
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
    exact (h v φ β).le hz

/-- A bordism is closed when it is so after its colours got other names. -/
theorem IsClosedBord.of_fold {m m' a l : ℕ} {s : ((Bord m a).obj (op (zeroIndex 1))) _⦋l⦌}
    {γ : Fin m → Fin (m' + 1)} (hγ : ∀ i, γ i ≠ 0)
    (h : IsClosedBord (((gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)).app _).app _ s)) :
    IsClosedBord s := by
  let t : ((Bord m' a).obj (op (zeroIndex 1))) _⦋l⦌ :=
    (((PBordFrGamma 3 3).map (SegalGamma.ofFun γ)).app
      (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))))).app _ s
  have ht : IsClosedBord t := Set.mem_of_eq_of_mem (congrArg
      (fun t => (t.app (op (zeroIndex 1))).app _ s)
        (grids_map_gamma (PBordFrGamma 3 3) (SegalGamma.ofFun γ) (op ⦋1⦌) (op ⦋a⦌))).symm h
  refine isClosedBord_iff.2 fun v φ β => ?_
  have e := congrArg (fun t => t.app (op ⦋0⦌) ((((PBordFrGamma 3 3).obj m).obj _).map v s))
    (((PBordFrGamma 3 3).map (SegalGamma.ofFun γ)).naturality φ)
  have h₁ := isClosedBord_iff.1 ht v φ ((γ β).pred (hγ β))
  have e' : (((PBordFrGamma 3 3).obj m').obj _).map v t =
    (((PBordFrGamma 3 3).map (SegalGamma.ofFun γ)).app _).app _
      ((((PBordFrGamma 3 3).obj m).obj _).map v s) := (NatTrans.naturality_apply _ _ _).symm
  have h₂ := (congrArg (fun t => t.1.2 ((γ β).pred (hγ β))) (e.trans (congrArg
    ((((PBordFrGamma 3 3).obj m').map φ).app (op ⦋0⦌)) e'.symm))).trans h₁
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  exact h₂.le (Set.mem_iUnion₂.2 ⟨β, (Fin.succ_pred _ _).symm, hz⟩)

/-- The multi-index map of a face in the second direction. -/
abbrev faceIndex {a b : ℕ} (β : ⦋b⦌ ⟶ ⦋a⦌) :
    op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
      op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1))) :=
  ((consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ (consFunctor 1).map (β ×ₘ 𝟙 (zeroIndex 1)))).op

/-- Every vertex lies on a face. -/
theorem exists_eq_comp_δ {a : ℕ} (f : ⦋0⦌ ⟶ ⦋a + 1⦌) :
    ∃ (i : Fin (a + 2)) (g : ⦋0⦌ ⟶ ⦋a⦌), f = g ≫ SimplexCategory.δ i := by
  obtain ⟨i, hi⟩ := exists_ne (f.toOrderHom 0 : Fin (a + 2))
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hi.symm
  refine ⟨i, SimplexCategory.const ⦋0⦌ ⦋a⦌ z, ?_⟩
  rw [SimplexCategory.eq_const_of_zero f, ← hz]
  rfl

/-- The corners of a chain are corners of its faces. -/
theorem exists_faceIndex_comp
    {a : ℕ} (φ : op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a + 1⦌, zeroIndex 1))) ⟶
      op (zeroIndex 3)) : ∃ (i : Fin (a + 2))
    (φ' : op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
      op (zeroIndex 3)), φ = faceIndex (SimplexCategory.δ i) ≫ φ' := by
  obtain ⟨i, g, hi⟩ := exists_eq_comp_δ (φ.unop (1 : Fin 3))
  refine ⟨i, Quiver.Hom.op fun
    | 0 => φ.unop 0
    | 1 => g
    | 2 => φ.unop 2, Quiver.Hom.unop_inj (funext fun
    | 0 => (Category.comp_id _).symm
    | 1 => hi
    | 2 => (Category.comp_id _).symm)⟩

/-- A chain is closed when its faces are. -/
theorem IsClosedBord.of_faces {m : SegalGamma} {a l : ℕ}
    {s : (((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj (op (zeroIndex 1))) _⦋l⦌}
    (h : ∀ i : Fin (a + 2),
      IsClosedBord (((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)).app _).app _ s)) :
    IsClosedBord s := by
  intro g v
  refine ⟨fun φ => ?_, fun _ => trivial⟩
  obtain ⟨i, φ', rfl⟩ := exists_faceIndex_comp φ
  let t : (((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).obj (op (zeroIndex 1))) _⦋l⦌ :=
    (((PBordFrGamma 3 3).obj m).map (faceIndex (SimplexCategory.δ i))).app _ s
  have ht : IsClosedBord t := Set.mem_of_eq_of_mem (congrArg
    (fun t => (t.app (op (zeroIndex 1))).app _ s)
      (grids_map_right (PBordFrGamma 3 3) m (op ⦋1⦌) (SimplexCategory.δ i).op)).symm (h i)
  have e := NatTrans.naturality_apply (((PBordFrGamma 3 3).obj m).map
    (faceIndex (SimplexCategory.δ i))) v s
  have e' := congrArg (fun u => u.app (op ⦋0⦌) ((((PBordFrGamma 3 3).obj m).obj _).map v s))
    (((PBordFrGamma 3 3).obj m).map_comp (faceIndex (SimplexCategory.δ i)) φ')
  refine Set.mem_of_eq_of_mem (congrArg _ (e'.trans (congrArg
    ((((PBordFrGamma 3 3).obj m).map φ').app (op ⦋0⦌)) e))) ((ht g v).1 φ')

/-- The multi-index map of a side. -/
abbrev sideIndex (a : ℕ) (i : Fin 2) :
    op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
      op ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) :=
  ((consFunctor 2).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ×ₘ 𝟙 _)).op

/-- The corners of a chain are corners of its sides. -/
theorem exists_sideIndex_comp {a : ℕ}
    (φ : op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
      op (zeroIndex 3)) : ∃ (i : Fin 2)
    (φ' : op ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))) ⟶
      op (zeroIndex 3)), φ = sideIndex a i ≫ φ' :=
  ⟨(SimplexCategory.Hom.toOrderHom (show ⦋0⦌ ⟶ ⦋1⦌ from φ.unop (0 : Fin 3))) 0,
    Quiver.Hom.op fun
    | 0 => 𝟙 ⦋0⦌
    | 1 => φ.unop 1
    | 2 => φ.unop 2, Quiver.Hom.unop_inj (funext fun
    | 0 => SimplexCategory.eq_const_of_zero _
    | 1 => (Category.comp_id _).symm
    | 2 => (Category.comp_id _).symm)⟩

/-- Chains whose sides are the unit are closed. -/
theorem IsClosedBord.of_sides {m a l : ℕ} {s : ((Bord m a).obj (op (zeroIndex 1))) _⦋l⦌}
    (h : ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ s ∈
      (unitCells (PBordFrGamma 3 3) _ _).obj _) : IsClosedBord s := by
  refine isClosedBord_iff.2 fun v φ β => ?_
  obtain ⟨i, φ', rfl⟩ := exists_sideIndex_comp φ
  obtain ⟨y, hy⟩ := h i
  have h₁ : (((PBordFrGamma 3 3).map (SegalGamma.unitHom m)).app
      (op ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))))).app _ y =
        (((PBordFrGamma 3 3).obj m).map (sideIndex a i)).app _ s :=
    (congrArg (fun t => (t.app (op (zeroIndex 1))).app _ y)
      (grids_map_gamma (PBordFrGamma 3 3) (SegalGamma.unitHom m) (op ⦋0⦌) (op ⦋a⦌))).symm.trans
    (hy.trans (congrArg (fun t => (t.app (op (zeroIndex 1))).app _ s)
      (grids_map_left (PBordFrGamma 3 3) m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋a⦌))))
  have e := NatTrans.naturality_apply (((PBordFrGamma 3 3).obj m).map (sideIndex a i)) v s
  have e' := congrArg (fun u => u.app (op ⦋0⦌) ((((PBordFrGamma 3 3).obj m).obj _).map v s))
    (((PBordFrGamma 3 3).obj m).map_comp (sideIndex a i) φ')
  have e'' := NatTrans.naturality_apply (((PBordFrGamma 3 3).map (SegalGamma.unitHom m)).app
    (op ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))))) v y
  have e₃ := congrArg (fun u => u.app (op ⦋0⦌) ((((PBordFrGamma 3 3).obj (0 : ℕ)).obj _).map v y))
    (((PBordFrGamma 3 3).map (SegalGamma.unitHom m)).naturality φ')
  have k := e'.trans ((congrArg ((((PBordFrGamma 3 3).obj m).map φ').app (op ⦋0⦌))
    (e.trans ((congrArg _ h₁.symm).trans e''.symm))).trans e₃.symm)
  refine (congrArg (fun x => x.1.2 β) k).trans (Set.eq_empty_of_forall_notMem fun z hz => ?_)
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
  exact β'.elim0

/-- Planar surfaces are closed. -/
theorem isClosedBord_surface {l : ℕ} (Z : SurfaceFamily l) : IsClosedBord Z.bordism := by
  refine .of_sides fun i => side_toTuple_mem_unitCells Z.family (fun β s x t ht hx => ?_)
    Z.toTuple_family i
  have h₁ := SurfaceFamily.circleHeight_lt_of_mem Z.cut_one Z.isCut_zero ht hx
  have h₂ : (Z.family.I 0).b (0 : Fin 2) s = 1 / 4 := (Z.cut_zero 0 s).2
  have h₃ : (Z.family.I 0).a (1 : Fin 2) s = 3 / 4 := (Z.cut_zero 1 s).1
  rw [h₂, h₃]
  constructor <;> nlinarith

/-- The bounding circle is closed. -/
theorem isClosedBord_circle : IsClosedBord (m := (1 : ℕ)) (l := 0) circle := by
  have h₀ (q) : -2 + 1 < circleHeight q := by
    unfold circleHeight
    nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2)]
  let Z : SurfaceFamily 0 := .ofHeights (D := ∅) (a := -2) (fun _ => contDiff_circleHeight)
    (fun _ => ⟨fun {d} => d.2.elim, fun {d} => d.2.elim, fun _ => h₀ _⟩)
    (fun _ => by simpa using isCut_self circleHeight 0) (by norm_num)
  exact Set.mem_of_eq_of_mem Z.face_zero.symm
    ((isClosedBord_surface Z).map (𝟙 _) (SimplexCategory.δ (0 : Fin 2)))

end AdditionalLemmas.CircleCore

end
