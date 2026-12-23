import Canon.CobordismLurie.RecursiveAdjoints.Proofs.FibreAdjointable
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreDiagonal

/-!
# Adjoints for higher morphisms through the spaces of arrows

In a complete (N+1)-fold Segal space the morphisms of dimension `k + 1` form the total space of a
map to pairs of objects whose homotopy fibres are the `k`-morphisms of the spaces of arrows. An
adjunction of the total space descends to the fibres and every component of the total space
meets one of them. So for `0 < k < N` adjoints for `(k + 1)`-morphisms are adjoints for
`k`-morphisms in every space of arrows.

## Main results

* `CobordismLurie.RecursiveAdjoints.isCompleteNFoldSegal_homSpace`
* `CobordismLurie.RecursiveAdjoints.admitsAdjoints_succ_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismGeneral CobordismGeneral.Values
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.RecursiveAdjoints

variable {N k : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}

/-- The spaces of arrows of a complete fold Segal space are complete. -/
theorem isCompleteNFoldSegal_homSpace (h : IsCompleteNFoldSegal X) (a b : X.Obj) :
    IsCompleteNFoldSegal (X.homSpace a b) :=
  have h' : IsHybrid 0 (X.homSpace a b) :=
    IsHybrid.homSpace (m := 0) ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun _ hj => absurd hj (by omega)⟩
      a b
  ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-- Putting an edge in front of the index of `k`- and `(k + 1)`-morphisms gives that of the
morphisms of one dimension more. -/
theorem cellIndexFunctor_cons_one (hk : 0 < k) :
    cellIndexFunctor k N ⋙ Prod.sectR ⦋1⦌ _ ⋙ consFunctor N =
      cellIndexFunctor (k + 1) (N + 1) := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [cellIndexFunctor, cellIndexFunctor, consFunctor, Functor.assoc, Functor.assoc,
    Functor.pi'_eval, Functor.pi'_eval]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cases_zero, if_pos (by simp; omega)]
    rfl
  | succ i =>
    rw [Fin.cases_succ]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    exact Functor.pi'_eval _ i

/-- The cells of the level of edges are the cells of the space one dimension up. -/
theorem cells_curry_one (X : NUpleSimplicialSpace.{u} (N + 1)) (hk : 0 < k) :
    NUpleSimplicialSpace.cells k (X.curry _⦋1⦌) = X.cells (k + 1) := by
  change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (cellIndexFunctor k N ⋙ Prod.sectR ⦋1⦌ _ ⋙ consFunctor N).op ⋙ X) = _
  rw [cellIndexFunctor_cons_one hk]
  rfl

/-- The source and the target of the cells of edges. -/
noncomputable abbrev cellEnds (k : ℕ) (X : NUpleSimplicialSpace.{u} (N + 1)) :
    NUpleSimplicialSpace.cells k (X.curry _⦋1⦌) ⟶
      NUpleSimplicialSpace.cells k (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌) :=
  cellsMap k (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))

/-- The degenerate images of a pair of objects among the cells. -/
noncomputable abbrev cellPair (k : ℕ) (X : NUpleSimplicialSpace.{u} (N + 1)) (a b : X.Obj) :
    levelPoint (NUpleSimplicialSpace.cells k (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)) 0 :=
  mapPoint (cellsMap k (lift (X.objPoint a) (X.objPoint b))) terminalPoint

/-- The cells of a space of arrows are the homotopy fibre of the ends over the pair of objects. -/
theorem nonempty_cells_homSpace_iso (k : ℕ) (X : NUpleSimplicialSpace.{u} (N + 1))
    (a b : X.Obj) :
    Nonempty ((X.homSpace a b).cells k ≅ pairFibre (cellEnds k X) (cellPair k X a b)) := by
  refine ⟨cellsHoPullback _ _ k ≪≫ eqToIso (congrArg (hoPullbackRows (cellEnds k X)) ?_)⟩
  exact terminalRows_hom_ext ((mapPoint_pointRows _).symm.trans rfl)

/-- Every component of a level of the space of pairs of objects has a degenerate pair. -/
theorem exists_objPoint_π₀_eq (hX : IsNFoldSegal X) (K : Fin N → SimplexCategory)
    (z : ((X.curry _⦋0⦌).obj (op K)) _⦋0⦌) :
    ∃ a : X.Obj, SSet.π₀.mk (((X.objPoint a).app (op K)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = SSet.π₀.mk z := by
  have h : IsWeakEquivalence (X.map (toZero ((consFunctor N).obj (⦋0⦌, K))).op) :=
    DualPart.isWeakEquivalence_map_of_globular (hX.2 (0 : Fin (N + 1))) _
      (fun m hm => absurd hm (by simp)) rfl rfl
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨a, (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _)))).trans hc⟩

/-- An adjointable morphism is up to paths a left and a right adjoint. -/
theorem hasAdjointCells_of_isAdjointable {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {f : levelPoint Y 1} (h : IsAdjointable Y f) : HasAdjointCells Y f := by
  obtain ⟨ω, hω, e, -⟩ := h.exists_right
  obtain ⟨ω', hω', e', -⟩ := h.exists_left
  exact ⟨⟨ω, hω, e⟩, ω', hω', e'⟩

/-- With adjoints for `(k + 1)`-morphisms every space of arrows has them for `k`-morphisms. -/
theorem admitsAdjoints_homSpace (hX : IsCompleteNFoldSegal X) (hk : 0 < k) (hkN : k < N)
    (h : AdmitsAdjoints (k + 1) X) (a b : X.Obj) : AdmitsAdjoints k (X.homSpace a b) := by
  refine AdmitsAdjointCells.admitsAdjoints
    (fun K => (isCompleteNFoldSegal_homSpace hX a b).2.1 K.unop) fun f => ?_
  obtain ⟨e⟩ := nonempty_cells_homSpace_iso k X a b
  have hc : ∀ s : SimplexCategory, SatisfiesCSS (X.curry.obj (op s)) ⟨k, hkN⟩ :=
    fun s => (hX.2.2 (⟨k, hkN⟩ : Fin N).succ).curry_obj s
  have hf : IsAdjointable (pairFibre (cellEnds k X) (cellPair k X a b)) (mapPoint e.hom f) :=
    isAdjointable_pairFibre (cellPair k X a b)
      (DualPart.isCompleteSegalSpace_cells_row hkN ((hc _).tensor (hc _)))
      ((isNFoldSegal_tensor (hX.1.curry_obj _) (hX.1.curry_obj _)).1.isSegalSpace_cells_column
        hk hkN)
      (DualPart.isCompleteSegalSpace_cells_row hkN (hc _))
      ((hX.1.curry_obj _).1.isSegalSpace_cells_column hk hkN)
      (by rw [cells_curry_one X hk]; exact isAdjointable_cells hX (by omega) h) _
  have hf' := (hasAdjointCells_of_isAdjointable hf).map (φ := e.inv)
  exact (congrArg (HasAdjointCells ((X.homSpace a b).cells k))
    (congrArg (fun t => mapPoint t f) e.hom_inv_id)).mp hf'

/-- With adjoints for `k`-morphisms in every space of arrows there are adjoints for
`(k + 1)`-morphisms. -/
theorem admitsAdjoints_succ_of_homSpace (hX : IsCompleteNFoldSegal X) (hk : 0 < k) (hkN : k < N)
    (h : ∀ a b : X.Obj, AdmitsAdjoints k (X.homSpace a b)) : AdmitsAdjoints (k + 1) X := by
  suffices AdmitsAdjointCells (X.cells (k + 1)) from
    this.admitsAdjoints fun K => hX.2.1 K.unop
  rw [← cells_curry_one X hk]
  intro f
  let K := (cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌)
  let ends := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let p := (ends.app (op K)).app (op ⦋0⦌) f
  obtain ⟨a, ha⟩ := exists_objPoint_π₀_eq hX.1 K p.1
  obtain ⟨b, hb⟩ := exists_objPoint_π₀_eq hX.1 K p.2
  have kan : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) :=
    hX.2.1 ((consFunctor N).obj (⦋0⦌, K))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) := kanComplex_tensor _ _
  have e : SSet.π₀.mk p = SSet.π₀.mk (((lift (X.objPoint a) (X.objPoint b)).app (op K)).app
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) :=
    π₀_mk_prod_eq ha.symm hb.symm
  obtain ⟨g, hg⟩ := exists_hoPullback_point _ _ e
  have hA := hasAdjointCells_of_isAdjointable
    (isAdjointable_cells (isCompleteNFoldSegal_homSpace hX a b) hkN (h a b) g)
  have hg' := hA.map (φ := cellsMap k (hoPullbackFunctor.fst ends
    (lift (X.objPoint a) (X.objPoint b))))
  exact hg'.congr (congrArg SSet.π₀.mk hg)

/-- **Adjoints for `(k + 1)`-morphisms of a complete space are adjoints for `k`-morphisms in all
its spaces of arrows.** -/
theorem admitsAdjoints_succ_iff (hX : IsCompleteNFoldSegal X) (hk : 0 < k) (hkN : k < N) :
    AdmitsAdjoints (k + 1) X ↔ ∀ a b : X.Obj, AdmitsAdjoints k (X.homSpace a b) :=
  ⟨admitsAdjoints_homSpace hX hk hkN, admitsAdjoints_succ_of_homSpace hX hk hkN⟩

end CobordismLurie.RecursiveAdjoints
