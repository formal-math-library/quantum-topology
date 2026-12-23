import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Turn

/-!
# The smash product with a semifree symmetric spectrum

Let a group `G` act on a simplicial set `L` and on `q` letters, and let `Y` be a symmetric spectrum.
The simplices `e · (y, l)`, for `y` in level `m` of `Y`, `l` in `L` and `e` a bijection from `m + q`
to `n` letters, form level `n` of a symmetric spectrum. For `G` the group of all permutations of
the `q` letters it is the smash product of `Y` with the semifree spectrum on `L` in level `q`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.Semifree.spectrum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-! ### More on bijections of blocks -/

/-- Extensions by one letter compose. -/
theorem up_trans {a b c : ℕ} (e : Fin a ≃ Fin b) (f : Fin b ≃ Fin c) :
    up (e.trans f) = (up e).trans (up f) :=
  (blk_trans e (Equiv.refl (Fin 1)) f (Equiv.refl (Fin 1))).symm

/-- The extension of an inverse by one letter. -/
theorem up_symm {a b : ℕ} (e : Fin a ≃ Fin b) : up e.symm = (up e).symm :=
  Equiv.ext fun i => (up e).injective (by
    rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← up_trans, Equiv.symm_trans_self]
    exact congrArg (fun f => f i) (blk_refl _ 1))

/-- Block sums commute with moving the last letter back. -/
theorem turn_symm_trans_up {m q n : ℕ} (δ : Equiv.Perm (Fin m)) (ε : Equiv.Perm (Fin q))
    (e : Fin (m + q) ≃ Fin n) : (turn m q).symm.trans (up ((blk δ ε).trans e)) =
      (blk (up δ) ε).trans ((turn m q).symm.trans (up e)) := by
  have h := congrArg (fun f => ((turn m q).symm.trans f).trans ((turn m q).symm.trans (up e)))
    (up_blk_trans_turn δ ε)
  rw [up_trans]
  refine Eq.trans (Equiv.ext fun i => ?_) (h.trans (Equiv.ext fun i => ?_))
  · simp
  · simp

/-- Moving the last letter back twice commutes with exchanges. -/
theorem turn_twice {m q n : ℕ} (e : Fin (m + q) ≃ Fin n) :
    (blk (swp m) (Equiv.refl (Fin q))).trans
        ((turn (m + 1) q).symm.trans (up ((turn m q).symm.trans (up e)))) =
      ((turn (m + 1) q).symm.trans (up ((turn m q).symm.trans (up e)))).trans (swp n) := by
  have e₁ : (turn (m + 1) q).symm.trans (up ((turn m q).symm.trans (up e))) =
      ((up (turn m q)).trans (turn (m + 1) q)).symm.trans (up (up e)) := by
    rw [up_trans, up_symm]
    rfl
  rw [e₁]
  refine Equiv.ext fun i => ?_
  have h := congrArg (fun f => f (((up (turn m q)).trans (turn (m + 1) q)).symm i))
    (up_turn_trans_turn m q)
  have h' := congrArg (fun f => f (((up (turn m q)).trans (turn (m + 1) q)).symm i))
    (up_up_trans_swp e)
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply] at h h' ⊢
  rw [h, h']
  simp

namespace Semifree

variable {G : Type*} [Group G] {q : ℕ} (ρ : G →* Equiv.Perm (Fin q))
  (Y : SSet.SymmetricSpectrum.{u}) {L : SSet.{u}} (τ : G →* Aut L)

variable (q L) in
/-- The simplices that generate a level: the base point and the simplices `e · (y, l)`. -/
inductive Cell (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u
  /-- The base point. -/
  | star : Cell n k
  /-- A simplex `e · (y, l)`. -/
  | el (m : ℕ) (e : Fin (m + q) ≃ Fin n) (y : (Y.X m).obj k) (l : L.obj k) : Cell n k

/-- The identifications of the generating simplices. -/
inductive Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) : Cell q Y L n k → Cell q Y L n k → Prop
  /-- Permutations of the two blocks act on the two factors. -/
  | act (m : ℕ) (e : Fin (m + q) ≃ Fin n) (δ : Equiv.Perm (Fin m)) (g : G) (y : (Y.X m).obj k)
      (l : L.obj k) :
      Rel n k (.el m ((blk δ (ρ g)).trans e) y l) (.el m e (mv δ y) ((τ g).hom.app k l))
  /-- The base points are identified. -/
  | base (m : ℕ) (e : Fin (m + q) ≃ Fin n) (l : L.obj k) : Rel n k (.el m e (pt Y m k) l) .star

variable {Y}

/-- The simplicial operators on the generating simplices. -/
def Cell.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : Cell q Y L n k) :
    Cell q Y L n k' :=
  c.casesOn .star fun m e y l => .el m e ((Y.X m).map θ y) (L.map θ l)

/-- The permutations of the generating simplices. -/
def Cell.ac {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (c : Cell q Y L n k) :
    Cell q Y L n k :=
  c.casesOn .star fun m e y l => .el m (e.trans γ) y l

/-- The structure maps on the generating simplices. -/
def Cell.str {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k)
    (c : Cell q Y L n k) : Cell q Y L (n + 1) k :=
  c.casesOn .star fun m e y l => .el (m + 1) ((turn m q).symm.trans (up e)) (st y t) l

variable {ρ τ}

/-- The simplicial operators respect the identifications. -/
theorem Rel.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {a b : Cell q Y L n k}
    (h : Rel ρ Y τ n k a b) : Rel ρ Y τ n k' (a.map θ) (b.map θ) := by
  induction h with
  | act m e δ g y l =>
    change Rel ρ Y τ n k' (.el _ _ _ _) (.el _ _ _ _)
    rw [map_mv, map_app]
    exact .act m e δ g _ _
  | base m e l =>
    change Rel ρ Y τ n k' (.el _ _ _ _) .star
    rw [map_pt]
    exact .base m e _

/-- The permutations respect the identifications. -/
theorem Rel.ac {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) {a b : Cell q Y L n k}
    (h : Rel ρ Y τ n k a b) : Rel ρ Y τ n k (a.ac γ) (b.ac γ) := by
  induction h with
  | act m e δ g y l => exact .act m (e.trans γ) δ g y l
  | base m e l => exact .base m (e.trans γ) l

/-- The structure maps respect the identifications. -/
theorem Rel.str {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k) {a b : Cell q Y L n k}
    (h : Rel ρ Y τ n k a b) : Rel ρ Y τ (n + 1) k (a.str t) (b.str t) := by
  induction h with
  | act m e δ g y l =>
    change Rel ρ Y τ (n + 1) k (.el _ _ _ _) (.el _ _ _ _)
    rw [st_mv, turn_symm_trans_up]
    exact .act (m + 1) _ (up δ) g _ _
  | base m e l =>
    change Rel ρ Y τ (n + 1) k (.el _ _ _ _) .star
    rw [st_pt]
    exact .base (m + 1) _ _

variable (ρ Y τ) in
/-- The levels. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel ρ Y τ n k)
  map θ := TypeCat.ofHom (Quot.map (Cell.map θ) fun _ _ => Rel.map θ)
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l => exact congrArg (Quot.mk _) (by simp [Cell.map])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l => exact congrArg (Quot.mk _) (by simp [Cell.map])

variable (ρ τ) in
/-- The simplex `e · (y, l)`. -/
def cell {n m : ℕ} {k : SimplexCategoryᵒᵖ} (e : Fin (m + q) ≃ Fin n) (y : (Y.X m).obj k)
    (l : L.obj k) : (level ρ Y τ n).obj k :=
  Quot.mk _ (.el m e y l)

/-- Permutations of the two blocks act on the two factors. -/
theorem cell_act {n m : ℕ} {k : SimplexCategoryᵒᵖ} (e : Fin (m + q) ≃ Fin n)
    (δ : Equiv.Perm (Fin m)) (g : G) (y : (Y.X m).obj k) (l : L.obj k) :
    cell ρ τ ((blk δ (ρ g)).trans e) y l = cell ρ τ e (mv δ y) ((τ g).hom.app k l) :=
  Quot.sound (.act m e δ g y l)

/-- Permutations of the first block act on the first factor. -/
theorem cell_mv {n m : ℕ} {k : SimplexCategoryᵒᵖ} (e : Fin (m + q) ≃ Fin n)
    (δ : Equiv.Perm (Fin m)) (y : (Y.X m).obj k) (l : L.obj k) :
    cell ρ τ e (mv δ y) l = cell ρ τ ((blk δ (Equiv.refl (Fin q))).trans e) y l := by
  have h := cell_act (ρ := ρ) (τ := τ) e δ 1 y l
  rw [map_one, map_one] at h
  exact h.symm

variable (ρ Y τ) in
/-- The symmetric spectrum, simplex by simplex. -/
def elements : Elements.{u} where
  X := level ρ Y τ
  pt _ _ := Quot.mk _ .star
  ac γ := Quot.map (Cell.ac γ) fun _ _ => Rel.ac γ
  st x t := Quot.map (Cell.str t) (fun _ _ => Rel.str t) x
  map_pt _ _ _ _ := rfl
  map_ac n k k' θ γ x := by
    induction x using Quot.ind with | mk a =>
    cases a <;> rfl
  map_st n k k' θ x t := by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l => exact congrArg (fun z => cell ρ τ _ z _) (map_st θ y t)
  ac_one n k x := by
    induction x using Quot.ind with | mk a =>
    cases a <;> rfl
  ac_mul n k γ δ x := by
    induction x using Quot.ind with | mk a =>
    cases a <;> rfl
  ac_pt _ _ _ := rfl
  st_pt _ _ _ := rfl
  st_boundary n k x t ht := by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l =>
      exact (congrArg (fun z => cell ρ τ _ z _) (st_boundary y ht)).trans
        (Quot.sound (.base (m + 1) _ l))
  st_ac n k γ x t := by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l => exact congrArg (fun f => cell ρ τ f _ _) (by rw [up_trans]; rfl)
  st_st n k x s t := by
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => rfl
    | el m e y l =>
      exact (congrArg (fun z => cell ρ τ _ z _) (st_st y s t)).trans
        ((cell_mv _ _ _ _).trans (congrArg (fun f => cell ρ τ f _ _) (turn_twice e)))

variable (ρ Y τ) in
/-- The symmetric spectrum of the simplices `e · (y, l)`. -/
def spectrum : SSet.SymmetricSpectrum.{u} :=
  (elements ρ Y τ).spectrum

end Semifree

end ComplementaryLemmas.SymmetricSmash
