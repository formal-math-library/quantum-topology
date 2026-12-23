import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.InfinityCat.BaseChange
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Tests for the cut functor from `Δⁿ` to pointed finite sets

The values of the cut functor on objects; the lexicographic numbering of the cells, which is
that of the iterated smash product; the value on a morphism, cell by cell; for `n = 1` the
agreement with Segal's functor; the cell maps go to the maps `ρ`; inert morphisms go to inert
pointed maps and active morphisms to active ones; the faces of `[2]`; a morphism of `Δ²` that
tells the two numberings of the cells apart; the map of nerves on vertices and on the edges of
the cells; the pullback of a symmetric monoidal infinity-category along the map of nerves is an
infinity-category with `n` compatible tensor products.
-/

namespace InfinityCat

namespace DeltaCutSanity

universe u

open CategoryTheory SSet Simplicial Opposite DeltaN Limits

variable {n : ℕ}

/-! ### Objects -/

/-- The cut functor sends `([i₁], …, [iₙ])` to the pointed set with `i₁ ⋯ iₙ` points other
than the base point. -/
theorem cut_obj (I : Fin n → SimplexCategory) :
    (cut.{u} n).obj (op (of I)) = FinPtd.of (∏ k, (I k).len) :=
  rfl

/-- The corolla has one cell: the cut functor sends it to `{*, 1}`. -/
theorem numCells_corolla (n : ℕ) : numCells (corolla.{u} n).shape = 1 :=
  Finset.prod_eq_one fun _ _ => rfl

/-- The cut functor sends the corolla to `{*, 1}`. -/
theorem cut_obj_corolla (n : ℕ) : (cut.{u} n).obj (op (corolla.{u} n)) = FinPtd.of 1 :=
  congrArg FinPtd.of (numCells_corolla.{u} n)

/-- An object with a coordinate `[0]` has no cells: the cut functor sends it to `{*}`. -/
theorem numCells_eq_zero {I : Fin n → SimplexCategory} {k : Fin n} (h : (I k).len = 0) :
    numCells I = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) h

/-- For `n = 0` the only object has one cell, the empty family. -/
theorem numCells_zero (I : Fin 0 → SimplexCategory) : numCells I = 1 :=
  rfl

/-! ### The numbering of the cells -/

/-- The number of a cell, written with the coordinates in reverse order: the last coordinate
is the least significant one, and the `i`-th coordinate from the end is multiplied by the
product of the numbers of intervals of the coordinates after it. -/
theorem cellEquiv_val (I : Fin n → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = ∑ i : Fin n, (c (Fin.rev i) : ℕ) *
      ∏ j : Fin (i : ℕ), (I (Fin.rev (Fin.castLE i.is_lt.le j))).len := by
  change ((finPiFinEquiv (n := fun b : Fin n => (I (Fin.rev b)).len)
    (fun b : Fin n => c (Fin.rev b)) : Fin _) : ℕ) = _
  rw [finPiFinEquiv_apply]

/-- The numbering is the one of the iterated smash product of the source: the number of a
cell of `([i₀], [i₁], …, [iₙ])` is `x b + y`, where `x` is its first coordinate, `y` the
number of the cell of `([i₁], …, [iₙ])` given by the other coordinates, and `b` the number of
cells of `([i₁], …, [iₙ])`. -/
theorem cellEquiv_succ (I : Fin (n + 1) → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = c 0 * numCells (fun k => I k.succ) +
      cellEquiv (fun k => I k.succ) (fun k => c k.succ) := by
  rw [cellEquiv_val, cellEquiv_val, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · rw [Fin.rev_last]
    congr 1
    rw [numCells, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    have hj := j.isLt
    exact Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, Fin.val_succ,
      Fin.val_last] at hj ⊢; omega)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    have hj := j.isLt
    have hi := i.isLt
    exact Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ,
      Fin.val_castSucc] at hj ⊢; omega)

/-- For `n = 1` the cell `c` has the number `c`. -/
theorem cellEquiv_one (I : Fin 1 → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = c 0 := by
  rw [cellEquiv_val]
  simp

/-- For `n = 2` the cell `(a, b)` of `([i₁], [i₂])` has the number `a i₂ + b`: the order of
the smash product `⟨i₁⟩ ∧ ⟨i₂⟩ = ⟨i₁ i₂⟩` of the source, whose point `(a, b)`, counted from
`1`, is `(a - 1) i₂ + b`. -/
theorem cellEquiv_two (I : Fin 2 → SimplexCategory) (c : Cell I) :
    (cellEquiv I c : ℕ) = c 0 * (I 1).len + c 1 := by
  rw [cellEquiv_val, Fin.sum_univ_two]
  simp [Fin.rev, add_comm]

/-- The numbering is not the one with the first coordinate least significant: the cell
`(0, 1)` of `([2], [2])` has the number `1`, not `2`. -/
theorem cellEquiv_two_example :
    (cellEquiv (fun _ : Fin 2 => ⦋2⦌) ![0, 1] : ℕ) = 1 := by
  rw [cellEquiv_two]
  rfl

/-! ### Morphisms -/

/-- The cell `d` covers the cell `c` under `f` exactly when `f k (d k) ≤ c k` and
`c k + 1 ≤ f k (d k + 1)` for every coordinate `k`. -/
theorem cutCell_eq_some_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    cutCell f c = some d ↔ ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
      (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  have hk : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ ↔
      (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
    intro k
    rw [HigherCat.cutIndex_eq_succ_iff, Fin.le_castSucc_iff]
  rw [cutCell]
  constructor
  · intro h k
    split_ifs at h with h'
    have := congrFun (Option.some.inj h) k
    exact (hk k).1 (by rw [← this, Fin.succ_pred])
  · intro h
    have h' : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ = (d k).succ :=
      fun k => (hk k).2 (h k)
    rw [dif_pos fun k => by rw [h' k]; exact Fin.succ_ne_zero _]
    congr 1
    funext k
    simp only [h' k, Fin.pred_succ]

/-- The value of the cut functor on a morphism `f` from `X` to `Y` of `Δⁿ`: the cell `c` of
`Y` goes to the cell `d` of `X` exactly when `f k (d k) ≤ c k` and `c k + 1 ≤ f k (d k + 1)`
for every coordinate `k`. -/
theorem cut_map_eq_some_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    (cut n).map f.op (cellEquiv Y.shape c) = some (cellEquiv X.shape d) ↔
      ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  change (cutCell f ((cellEquiv Y.shape).symm (cellEquiv Y.shape c))).map (cellEquiv X.shape) =
    some (cellEquiv X.shape d) ↔ _
  rw [Equiv.symm_apply_apply, ← cutCell_eq_some_iff]
  cases cutCell f c with
  | none => simp
  | some d' => simp

/-- The cell `c` goes to the base point exactly when no cell of the source covers it. -/
theorem cut_map_eq_none_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : Cell Y.shape) :
    (cut n).map f.op (cellEquiv Y.shape c) = none ↔
      ∀ d : Cell X.shape, ¬ ∀ k, (f k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (f k).toOrderHom (d k).succ := by
  constructor
  · intro h d hd
    rw [← cut_map_eq_some_iff, h] at hd
    cases hd
  · intro h
    cases hc : (cut n).map f.op (cellEquiv Y.shape c) with
    | none => rfl
    | some j =>
      refine absurd ((cut_map_eq_some_iff f c ((cellEquiv X.shape).symm j)).1 ?_) (h _)
      rw [hc]
      exact congrArg some ((cellEquiv X.shape).apply_symm_apply j).symm

/-! ### Segal's functor -/

/-- The morphism of `Δ¹` given by a morphism of the simplex category. -/
def hom₁ {a b : SimplexCategory} (f : a ⟶ b) :
    of.{u} (fun _ : Fin 1 => a) ⟶ of fun _ => b :=
  fun _ => f

/-- For `n = 1` the cut functor is Segal's functor from the opposite of the simplex category
to `Γ`: the step `c` of `[b]` goes to the step `d` of `[a]` under the one exactly when it
does under the other.  The element `c + 1` of `⟨b⟩` is the step `c`. -/
theorem cut_one_eq_some_iff {a b : SimplexCategory} (f : a ⟶ b) (c : Fin b.len)
    (d : Fin a.len) :
    (cut.{u} 1).map (hom₁ f).op (cellEquiv _ fun _ => c) = some (cellEquiv _ fun _ => d) ↔
      (HigherCat.SegalGamma.ofSimplex.map f.op).hom.toFun c.succ = d.succ := by
  rw [cut_map_eq_some_iff]
  change _ ↔ HigherCat.cutIndex f.toOrderHom c.succ = d.succ
  rw [HigherCat.cutIndex_eq_succ_iff, ← Fin.le_castSucc_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- For `n = 1`, in the terms of the source: the step `c` of `[b]` goes to the step `d` of
`[a]` exactly when `f d ≤ c < f (d + 1)`. -/
theorem cut_one_eq_some_iff_lt {a b : SimplexCategory} (f : a ⟶ b) (c : Fin b.len)
    (d : Fin a.len) :
    (cut.{u} 1).map (hom₁ f).op (cellEquiv _ fun _ => c) = some (cellEquiv _ fun _ => d) ↔
      (f.toOrderHom d.castSucc : ℕ) ≤ c ∧ (c : ℕ) < f.toOrderHom d.succ := by
  rw [cut_map_eq_some_iff]
  constructor
  · intro h
    have := h 0
    rwa [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff] at this
  · intro h _
    rwa [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff]

/-! ### Cells, the active maps from the corolla, inert and active morphisms -/

/-- The cut functor sends the morphism from the corolla that picks out the cell `c` to the
pointed map `ρ` of that cell: the cell `c` goes to the point of `{*, 1}`, and every other
cell to the base point. -/
theorem cut_map_cellHom_eq_some_iff (I : Fin n → SimplexCategory) (c : Cell I)
    (i : Fin (numCells I)) (j : Fin (numCells (corolla.{u} n).shape)) :
    (cut n).map (cellHom.{u} I c).op i = some j ↔ i = cellEquiv I c := by
  obtain ⟨c', rfl⟩ := (cellEquiv I).surjective i
  obtain ⟨d, rfl⟩ := (cellEquiv (corolla.{u} n).shape).surjective j
  rw [cut_map_eq_some_iff (cellHom.{u} I c) c' d, (cellEquiv I).apply_eq_iff_eq]
  have hd : ∀ k, d k = (0 : Fin 1) := fun k => Subsingleton.elim (α := Fin 1) _ _
  constructor
  · intro h
    funext k
    have := h k
    rw [hd k] at this
    change (SimplexCategory.mkOfSucc (c k)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c k)).toOrderHom 1 at this
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one, Fin.le_def, Fin.le_def, Fin.val_castSucc,
      Fin.val_castSucc, Fin.val_succ, Fin.val_succ] at this
    exact Fin.ext (by omega)
  · rintro rfl k
    rw [hd k]
    change (SimplexCategory.mkOfSucc (c' k)).toOrderHom 0 ≤ _ ∧
      _ ≤ (SimplexCategory.mkOfSucc (c' k)).toOrderHom 1
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero,
      SimplexCategory.mkOfSucc_homToOrderHom_one]
    exact ⟨le_refl _, le_refl _⟩

/-- The cell `c` itself does go to a point other than the base point. -/
theorem cut_map_cellHom_self (I : Fin n → SimplexCategory) (c : Cell I) :
    (cut n).map (cellHom.{u} I c).op (cellEquiv I c) =
      some (cellEquiv (corolla.{u} n).shape fun _ => (0 : Fin 1)) :=
  (cut_map_cellHom_eq_some_iff I c _ _).2 rfl

/-- A cell other than `c` goes to the base point. -/
theorem cut_map_cellHom_of_ne (I : Fin n → SimplexCategory) (c : Cell I)
    {i : Fin (numCells I)} (h : i ≠ cellEquiv I c) : (cut n).map (cellHom.{u} I c).op i = none := by
  cases hi : (cut n).map (cellHom.{u} I c).op i with
  | none => rfl
  | some j => exact absurd ((cut_map_cellHom_eq_some_iff I c i j).1 hi) h

/-- An active morphism of `Δⁿ` goes to an active pointed map: no cell goes to the base
point.  For the active morphism from the corolla to `I` this is the map from the cells of `I`
to `{*, 1}` that sends every cell to `1`, whose functor is the tensor product of all the
cells. -/
theorem cut_map_ne_none_of_isActive {X Y : DeltaN.{u} n} {f : X ⟶ Y} (hf : IsActive f)
    (i : Fin (numCells Y.shape)) : (cut n).map f.op i ≠ none := by
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  rw [Ne, cut_map_eq_none_iff]
  intro h
  have hk : ∀ k, HigherCat.cutIndex (f k).toOrderHom (c k).succ ≠ 0 := by
    intro k h0
    rw [HigherCat.cutIndex_eq_zero_iff, (hf k).1, (hf k).2] at h0
    rcases h0 with h0 | h0
    · exact Fin.succ_ne_zero _ (Fin.le_zero_iff.1 h0)
    · exact absurd h0 (not_lt.2 (Fin.le_last _))
  refine h (fun k => (HigherCat.cutIndex (f k).toOrderHom (c k).succ).pred (hk k)) fun k => ?_
  rw [Fin.le_castSucc_iff, ← HigherCat.cutIndex_eq_succ_iff, Fin.succ_pred]

/-- An inert morphism of `Δⁿ` goes to an inert pointed map: every point other than the base
point is the image of exactly one cell. -/
theorem existsUnique_cut_map_eq_some_of_isInert {X Y : DeltaN.{u} n} {f : X ⟶ Y}
    (hf : IsInert f) (j : Fin (numCells X.shape)) :
    ∃! i, (cut n).map f.op i = some j := by
  obtain ⟨d, rfl⟩ := (cellEquiv X.shape).surjective j
  have hlt : ∀ k, ((f k).toOrderHom 0 : ℕ) + (d k : ℕ) < (Y.shape k).len := by
    intro k
    have h1 := hf k (d k).succ
    have h2 : ((f k).toOrderHom (d k).succ : ℕ) < (Y.shape k).len + 1 :=
      ((f k).toOrderHom (d k).succ).isLt
    rw [Fin.val_succ] at h1
    omega
  have key : ∀ c : Cell Y.shape,
      (cut n).map f.op (cellEquiv Y.shape c) = some (cellEquiv X.shape d) ↔
        c = fun k => ⟨((f k).toOrderHom 0 : ℕ) + (d k : ℕ), hlt k⟩ := by
    intro c
    rw [cut_map_eq_some_iff]
    constructor
    · intro h
      funext k
      have h1 := hf k (d k).succ
      have h2 := hf k (d k).castSucc
      have h3 := h k
      rw [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h3
      rw [Fin.val_succ] at h1
      rw [Fin.val_castSucc] at h2
      exact Fin.ext (by simp only; omega)
    · rintro rfl k
      have h1 := hf k (d k).succ
      have h2 := hf k (d k).castSucc
      rw [Fin.val_succ] at h1
      rw [Fin.val_castSucc] at h2
      rw [Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      dsimp only
      omega
  refine ⟨cellEquiv Y.shape fun k => ⟨((f k).toOrderHom 0 : ℕ) + (d k : ℕ), hlt k⟩,
    (key _).2 rfl, fun i hi => ?_⟩
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  rw [(key c).1 hi]

/-! ### Faces -/

/-- The inner face of `[2]` goes to the fold map from `⟨2⟩` to `⟨1⟩`: both steps of `[2]` go
to the step of `[1]`. -/
theorem cut_inner_face (c : Fin 2) :
    (cut.{u} 1).map (hom₁ (SimplexCategory.δ (1 : Fin 3))).op
        (cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => c) =
      some (cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1)) := by
  rw [cut_one_eq_some_iff_lt]
  fin_cases c <;> decide

/-- The last face of `[2]`, an inert map, keeps the first step of `[2]` and sends the second
one to the base point: it is not the fold map. -/
theorem cut_last_face :
    (cut.{u} 1).map (Quiver.Hom.op (X := of fun _ : Fin 1 => ⦋1⦌) (Y := of fun _ : Fin 1 => ⦋2⦌)
        fun _ => SimplexCategory.δ (2 : Fin 3))
        (cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)) =
      some (cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1)) ∧
    (cut.{u} 1).map (Quiver.Hom.op (X := of fun _ : Fin 1 => ⦋1⦌) (Y := of fun _ : Fin 1 => ⦋2⦌)
        fun _ => SimplexCategory.δ (2 : Fin 3))
        (cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)) = none := by
  constructor
  · exact (cut_one_eq_some_iff_lt (SimplexCategory.δ (2 : Fin 3)) 0 0).2 (by decide)
  · rw [cut_map_eq_none_iff]
    intro d h
    have := h 0
    revert this
    generalize d 0 = x
    revert x
    decide

/-- Not every cell is kept: the last face of `[2]` sends a step of `[2]` to the base point. -/
theorem exists_cut_last_face_eq_none :
    ∃ i, (cut.{u} 1).map (Quiver.Hom.op (X := of fun _ : Fin 1 => ⦋1⦌)
      (Y := of fun _ : Fin 1 => ⦋2⦌) fun _ => SimplexCategory.δ (2 : Fin 3)) i = none :=
  ⟨_, cut_last_face.2⟩

/-- A morphism of `Δ²` that tells the numberings apart.  Let `φ` be the map of `[2]` with
values `0, 1, 1`; the morphism `(φ, id)` of `([2], [2])` sends the point number `1`, the cell
with first coordinate `0` and second coordinate `1`, to the point number `1`.  If the first
coordinate were the least significant one, the point number `1` would be the cell with first
coordinate `1`, which `φ` does not cover, and it would go to the base point. -/
theorem cut_two_example :
    ∀ i : Fin (numCells fun _ : Fin 2 => ⦋2⦌), (i : ℕ) = 1 →
      ∃ j, (cut.{u} 2).map (Quiver.Hom.op (X := of fun _ : Fin 2 => ⦋2⦌)
        (Y := of fun _ : Fin 2 => ⦋2⦌) fun k =>
          if k = 0 then SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)
          else 𝟙 _) i = some j ∧ (j : ℕ) = 1 := by
  intro i hi
  obtain rfl : i = cellEquiv (fun _ : Fin 2 => ⦋2⦌) ![0, 1] :=
    Fin.ext (hi.trans cellEquiv_two_example.symm)
  have key := cut_map_eq_some_iff.{u} (X := of fun _ : Fin 2 => ⦋2⦌)
    (Y := of fun _ : Fin 2 => ⦋2⦌)
    (fun k => if k = 0 then SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)
      else 𝟙 _) (![0, 1] : Cell fun _ : Fin 2 => ⦋2⦌) (![0, 1] : Cell fun _ : Fin 2 => ⦋2⦌)
  refine ⟨cellEquiv (fun _ : Fin 2 => ⦋2⦌) ![0, 1], key.2 fun k => ?_, cellEquiv_two_example⟩
  fin_cases k
  · exact ⟨by decide, by decide⟩
  · exact ⟨le_refl _, le_refl _⟩

/-! ### The map of nerves -/

/-- The map of nerves sends the vertex `I` to the vertex `{*, 1, …, i₁ ⋯ iₙ}`. -/
theorem ndeltaCut_pt (I : Fin n → SimplexCategory) :
    (NDelta.cut.{u} n).app _ (NDelta.pt I) = NFin.pt (numCells I) := by
  unfold NDelta.cut NDelta.pt NFin.pt
  erw [nerveMap_app_mk₀]
  rfl

/-- The map of nerves sends the corolla to the vertex `{*, 1}`. -/
theorem ndeltaCut_corolla (n : ℕ) :
    (NDelta.cut.{u} n).app _ (NDelta.corolla n) = NFin.pt 1 := by
  rw [← numCells_corolla.{u} n]
  exact ndeltaCut_pt _

/-- The map of nerves sends the edge of the cell `c` of `I` to the edge `ρ` of the number of
`c`: the pullback of a symmetric monoidal infinity-category along it satisfies the Segal
condition over `Δⁿ`. -/
theorem ndeltaCut_cellEdge (I : Fin n → SimplexCategory) (c : Cell I) :
    (NDelta.cut.{u} n).app _ (NDelta.cellEdge.{u} I c).edge =
      (NFin.rho (numCells I) (cellEquiv I c)).edge := by
  have key : ∀ (m : ℕ) (hm : m = 1) (g : FinPtd.of.{u} (numCells I) ⟶ FinPtd.of m),
      (∀ i, g i = if i = cellEquiv I c then some (Fin.cast hm.symm (0 : Fin 1)) else none) →
        ComposableArrows.mk₁ g =
          ComposableArrows.mk₁ (FinPtd.rho (numCells I) (cellEquiv I c)) := by
    rintro m rfl g hg
    have : g = FinPtd.rho (numCells I) (cellEquiv I c) := funext hg
    rw [this]
  have e1 : (NDelta.cellEdge.{u} I c).edge = ComposableArrows.mk₁ (cellHom.{u} I c).op := rfl
  have e2 : (NFin.rho.{u} (numCells I) (cellEquiv I c)).edge =
      ComposableArrows.mk₁ (FinPtd.rho (numCells I) (cellEquiv I c)) := rfl
  rw [e1, e2]
  refine (nerveMap_app_mk₁ (cut.{u} n) (cellHom.{u} I c).op).trans
    (key _ (numCells_corolla.{u} n) _ fun i => ?_)
  split_ifs with h
  · rw [h, cut_map_cellHom_self]
    exact congrArg some (Fin.ext (by
      have := (cellEquiv (corolla.{u} n).shape fun _ => (0 : Fin 1)).isLt
      have h1 := numCells_corolla.{u} n
      rw [Fin.val_cast, Fin.val_zero]
      omega))
  · exact cut_map_cellHom_of_ne I c h

/-! ### The pullback of a symmetric monoidal infinity-category -/

/-- The pullback of a symmetric monoidal infinity-category along the nerve of the cut functor
is an infinity-category with `n` compatible tensor products: the cut functor carries the
structure that defines the second kind of object to the structure that defines the first. -/
theorem isDeltaMonoidal_of_isPullback_ndeltaCut {C V : SSet.{u}} {q : V ⟶ NFin.{u}} {t : C ⟶ V}
    {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p q (NDelta.cut.{u} n))
    (hq : IsSymmetricMonoidal q) : IsDeltaMonoidal n p := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq hq.isCoCartesianFibration, fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hq.segal (numCells I)
  refine exists_isAssociatedFunctor_of_isPullback_of_eq sq (NDelta.cellEdge I)
    (fun c => NFin.rho (numCells I) (cellEquiv I c))
    (ndeltaCut_cellEdge I) (ndeltaCut_pt I) (fun _ => ndeltaCut_corolla n)
    (fun c => F (cellEquiv I c)) (fun c => hF _) ?_
  have key : (Pi.lift fun c => F (cellEquiv I c)) =
      Pi.lift F ≫ (Pi.reindex (cellEquiv I)
        fun _ => (fibre q (NFin.pt 1) : SSet.{u})).inv := by
    apply Pi.hom_ext
    intro c
    rw [Pi.lift_π, Category.assoc]
    erw [Pi.reindex_inv_π]
    rw [Pi.lift_π]
  rw [key]
  have := hE.iso_comp_iso (Iso.refl _) (Pi.reindex (cellEquiv I)
        fun _ => (fibre q (NFin.pt 1) : SSet.{u})).symm
  simpa using this

/-- The underlying infinity-category of the pullback of `q : V ⟶ N(Fin_*)` along the nerve of
the cut functor is the underlying infinity-category of `q`: the corolla goes to `{*, 1}`. -/
theorem nonempty_deltaUnderlying_iso_of_isPullback_ndeltaCut {C V : SSet.{u}}
    {q : V ⟶ NFin.{u}} {t : C ⟶ V} {p : C ⟶ NDelta.{u} n}
    (sq : IsPullback t p q (NDelta.cut.{u} n)) :
    Nonempty ((deltaUnderlying n p : SSet.{u}) ≅ (underlying q : SSet.{u})) := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq (ndeltaCut_corolla.{u} n)
  exact ⟨e⟩

end DeltaCutSanity

end InfinityCat
