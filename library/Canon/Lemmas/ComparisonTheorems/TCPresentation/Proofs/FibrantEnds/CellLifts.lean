import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.ConstantMaps
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.FibrantTransfer
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.HornEnds

/-!
# Source and target of cells as Kan fibrations, tested on horns

The cells of a multi-simplicial space whose ends in the earlier directions are constant extend from
horns to simplices with given source and target.  If this holds in every direction, source and
target of the cells of every dimension are Kan fibrations.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.HasCellLifts`
* `ComparisonTheorems.TCPresentation.HasCellLifts.hasFibrantEnds`
-/

universe a u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon Canon.MultiSimplicialSpace Supplements.HornEnds

namespace ComparisonTheorems.TCPresentation

variable {n : ℕ}

/-- The endomorphism of a multi-index that is constant in one direction, at the last vertex for
`ε = 0` and at the first one for `ε = 1`. -/
def toEnd (K : MultiSimplex n) (t : Fin n) (ε : Fin 2) : K ⟶ K := fun i =>
  if i = t then SimplexCategory.const (K i) (K i) (if ε = 0 then Fin.last _ else 0) else 𝟙 (K i)

/-- In the first direction, this is the degeneracy followed by a face. -/
theorem toEnd_zero (K : MultiSimplex n) (ε : Fin 2) :
    toEnd ((MultiSimplex.cons n).obj (⦋1⦌, K)) 0 ε = firstDegeneracy K ≫ firstEnd K ε := by
  funext i
  cases i using Fin.cases with
  | zero =>
    ext j
    fin_cases ε <;> fin_cases j <;> rfl
  | succ i => exact (Category.comp_id _).symm

/-- In a later direction, this is the endomorphism for the later directions. -/
theorem toEnd_succ (b : SimplexCategory) (K : MultiSimplex n) (t : Fin n) (ε : Fin 2) :
    toEnd ((MultiSimplex.cons n).obj (b, K)) t.succ ε = later b (toEnd K t ε) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact ite_congr (Fin.succ_inj.eq) (fun _ => rfl) fun _ => rfl

/-- In one direction, cells whose ends in the earlier directions are constant extend from horns to
simplices with given source and target. -/
def HasCellLiftsAt (X : MultiSimplicialSpace.{u} n) (K : MultiSimplex n) (t : Fin n) : Prop :=
  ∀ {N : ℕ} (j : Fin (N + 2)) (g : (Λ[N + 1, j] : SSet.{u}) ⟶ X.obj (op K))
    (S : Fin 2 → ((Δ[N + 1] : SSet.{u}) ⟶ X.obj (op K))),
    (∀ ε, S ε ≫ X.map (toEnd K t ε).op = S ε) →
    (∀ ε, g ≫ X.map (toEnd K t ε).op = Λ[N + 1, j].ι ≫ S ε) →
    (∀ i < t, ∀ ε, IsConstantMap (g ≫ X.map (toEnd K i ε).op)) →
    (∀ i < t, ∀ ε ε', IsConstantMap (S ε ≫ X.map (toEnd K i ε').op)) →
      ∃ G : (Δ[N + 1] : SSet.{u}) ⟶ X.obj (op K), Λ[N + 1, j].ι ≫ G = g ∧
        (∀ ε, G ≫ X.map (toEnd K t ε).op = S ε) ∧
          ∀ i < t, ∀ ε, IsConstantMap (G ≫ X.map (toEnd K i ε).op)

/-- Cells whose ends in the earlier directions are constant extend from horns to simplices with
given source and target. -/
def HasCellLifts (X : MultiSimplicialSpace.{u} n) : Prop :=
  ∀ (K : MultiSimplex n) (t : Fin n), (∀ i ≤ t, K i = ⦋1⦌) → HasCellLiftsAt X K t

namespace HasCellLifts

/-- A restriction along a retraction, followed by that along its section. -/
theorem map_comp_map {X : MultiSimplicialSpace.{u} n} {K K' : MultiSimplex n} {w : K ⟶ K'}
    {w' : K' ⟶ K} (h : w' ≫ w = 𝟙 _) : X.map w.op ≫ X.map w'.op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]

/-- Source and target of the arrows in the first direction are a Kan fibration. -/
theorem hasFibrantEnds_first {X : MultiSimplicialSpace.{u} (n + 1)} (hX : HasCellLifts X) :
    MultiSimplicialSpace.HasFibrantEnds X := by
  refine hasFibrantEnds_of_horn fun k {N j} f s hs => ?_
  have hσ ε : X.map (firstDegeneracy k).op ≫ X.map (firstEnd k ε).op = 𝟙 _ :=
    map_comp_map (firstEnd_comp_firstDegeneracy k ε)
  have he ε : X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0 ε).op =
      X.map (firstEnd k ε).op ≫ X.map (firstDegeneracy k).op := by
    rw [toEnd_zero, op_comp, Functor.map_comp]
  obtain ⟨G, hG, hGs, -⟩ := hX ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0
    (fun i hi => by
      obtain rfl : i = 0 := le_antisymm hi (Fin.zero_le _)
      rfl) j f (fun ε => s ε ≫ X.map (firstDegeneracy k).op)
    (fun ε => by rw [he, Category.assoc, reassoc_of% (hσ ε)])
    (fun ε => by rw [he, reassoc_of% (hs ε)]) (fun i hi => absurd hi (Fin.not_lt_zero i))
    fun i hi => absurd hi (Fin.not_lt_zero i)
  refine ⟨G, hG, fun ε => ?_⟩
  have h := congrArg (· ≫ X.map (firstEnd k ε).op) (hGs ε)
  simpa [he, hσ] using h

variable {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}

/-- The arrows between two objects among all arrows. -/
abbrev homIncl (x y : X.Object) (k : MultiSimplex n) : (Hom x y).obj (op k) ⟶
    X.obj (op ((MultiSimplex.cons n).obj (⦋1⦌, k))) :=
  (homι x y).app (op k)

/-- Different arrows between two objects are different arrows. -/
theorem mono_homIncl (k : MultiSimplex n) : Mono (homIncl x y k) :=
  inferInstanceAs (Mono (homSubcomplex x y k).ι)

/-- The arrows between two objects have constant ends. -/
theorem isConstantMap_homIncl (k : MultiSimplex n) (ε : Fin 2) : IsConstantMap (homIncl x y k ≫
    X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0 ε).op) := by
  have h : IsConstantMap (homIncl x y k ≫ X.map (firstEnd k ε).op) := by
    fin_cases ε
    · exact isConstantMap_homι_targetMap
    · exact isConstantMap_homι_sourceMap
  rw [toEnd_zero, op_comp, Functor.map_comp]
  exact h.comp (X.map (firstDegeneracy k).op)

/-- Restriction of arrows between two objects in the later directions. -/
theorem homIncl_map {k : MultiSimplex n} (t : Fin n) (ε : Fin 2) :
    (Hom x y).map (toEnd k t ε).op ≫ homIncl x y k =
      homIncl x y k ≫ X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) t.succ ε).op := by
  rw [toEnd_succ]
  exact (homι x y).naturality _

/-- A family of arrows with constant ends is one of arrows between two objects if this holds for
one of its vertices. -/
theorem exists_comp_homIncl {k : MultiSimplex n} {L : SSet.{u}}
    {g : L ⟶ X.obj (op ((MultiSimplex.cons n).obj (⦋1⦌, k)))} (v : L _⦋0⦌)
    (hv : g.app _ v ∈ (homSubcomplex x y k).obj _)
    (hg : ∀ ε, IsConstantMap (g ≫ X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0 ε).op)) :
    ∃ g' : L ⟶ (Hom x y).obj (op k), g' ≫ homIncl x y k = g := by
  have h (ε : Fin 2) : IsConstantMap (g ≫ X.map (firstEnd k ε).op) := by
    have e : X.map (firstEnd k ε).op =
        X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0 ε).op ≫ X.map (firstEnd k ε).op := by
      rw [toEnd_zero, op_comp, Functor.map_comp, Category.assoc,
        map_comp_map (firstEnd_comp_firstDegeneracy k ε), Category.comp_id]
    rw [e, ← Category.assoc]
    exact (hg ε).comp _
  exact ⟨SSet.Subcomplex.lift g (range_le_homSubcomplex v hv (h 1) (h 0)), rfl⟩

/-- The arrows between two objects extend from horns if all cells do. -/
theorem hom (hX : HasCellLifts X) (x y : X.Object) : HasCellLifts (Hom x y) := by
  intro k t hk N j g S hS hg hgc hSc
  have hc {L : SSet.{u}} {f : L ⟶ (Hom x y).obj (op k)} {i : Fin n} {ε : Fin 2} :
      IsConstantMap (f ≫ (Hom x y).map (toEnd k i ε).op) ↔ IsConstantMap ((f ≫ homIncl x y k) ≫
        X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) i.succ ε).op) := by
    have := mono_homIncl (x := x) (y := y) k
    rw [Category.assoc, ← homIncl_map, ← Category.assoc]
    exact ⟨fun h => h.comp _, fun h => h.of_comp_mono⟩
  have hc₀ {L : SSet.{u}} (f : L ⟶ (Hom x y).obj (op k)) (ε : Fin 2) :
      IsConstantMap ((f ≫ homIncl x y k) ≫
        X.map (toEnd ((MultiSimplex.cons n).obj (⦋1⦌, k)) 0 ε).op) := fun m s t => by
    rw [Category.assoc]
    exact isConstantMap_homIncl k ε m _ _
  obtain ⟨G, hG, hGS, hGc⟩ := hX ((MultiSimplex.cons n).obj (⦋1⦌, k)) t.succ
    (Fin.cases (fun _ => rfl) fun i hi => hk i (Fin.succ_le_succ_iff.1 hi)) j
    (g ≫ homIncl x y k) (fun ε => S ε ≫ homIncl x y k)
    (fun ε => by rw [Category.assoc, ← homIncl_map, reassoc_of% (hS ε)])
    (fun ε => by rw [Category.assoc, ← homIncl_map, reassoc_of% (hg ε)])
    (Fin.cases (fun _ ε => hc₀ g ε) fun i hi ε => hc.1 (hgc i (Fin.succ_lt_succ_iff.1 hi) ε))
    (Fin.cases (fun _ ε ε' => hc₀ (S ε) ε')
      fun i hi ε ε' => hc.1 (hSc i (Fin.succ_lt_succ_iff.1 hi) ε ε'))
  obtain ⟨l, hl⟩ := exists_ne j
  let v : (Λ[N + 1, j] : SSet.{u}) _⦋0⦌ :=
    (SSet.horn.ι j l hl).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hv : G.app _ (Λ[N + 1, j].ι.app _ v) = (g.app _ v).1 :=
    congrArg (fun f : (Λ[N + 1, j] : SSet.{u}) ⟶ _ => f.app _ v) hG
  obtain ⟨G, rfl⟩ := exists_comp_homIncl (x := x) (y := y) _ (hv ▸ (g.app _ v).2)
    fun ε => hGc 0 (Fin.succ_pos t) ε
  have := mono_homIncl (x := x) (y := y) k
  refine ⟨G, ?_, fun ε => ?_, fun i hi ε => hc.2 (hGc i.succ (Fin.succ_lt_succ_iff.2 hi) ε)⟩
  · rw [← cancel_mono (homIncl x y k), Category.assoc, hG]
  · rw [← cancel_mono (homIncl x y k), Category.assoc, homIncl_map, ← hGS, Category.assoc]

/-- Source and target of the cells of every dimension are Kan fibrations. -/
theorem hasFibrantEnds {X : MultiSimplicialSpace.{u} n} (hX : HasCellLifts X) {I : CellLabels.{a} n}
    (c : Cells I X) : c.HasFibrantEnds := by
  induction I with
  | last => trivial
  | cons O H h => exact ⟨hX.hasFibrantEnds_first, fun _ _ => h _ _ (hX.hom _ _) _⟩

end HasCellLifts

end ComparisonTheorems.TCPresentation
