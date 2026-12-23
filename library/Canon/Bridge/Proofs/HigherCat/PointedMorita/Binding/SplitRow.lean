import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.TerminalCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite

/-!
# Rows which split

In a row of the bar construction over two steps, forget the cells after the two steps and
remember the cell crossing the first. This gives a functor to finite chains with a marked
element, a category with a terminal object, which is final when the bar index is trivial in the
other directions: the chain with one more cell at the end, its last one crossing the second step,
is initial under a marked chain. A diagram which extends to marked chains thus has an absolute
colimit: this is the extra degeneracy of a bar construction of a module over itself.

## Main definitions and results

* `Canon.FlaggedChain`, with `Canon.FlaggedChain.isTerminalPoint`
* `Canon.SplitRow.toFlagged`: the functor from the bar index.
* `Canon.SplitRow.isWeakEquivalence_structuredArrow_toFlagged`
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon

/-- A finite chain with a marked element. -/
structure FlaggedChain where
  /-- The number of elements. -/
  len : ℕ
  /-- The marked element. -/
  flag : Fin len

namespace FlaggedChain

/-- A monotone map keeping the marked element. -/
@[ext]
structure Hom (X Y : FlaggedChain) where
  /-- The monotone map. -/
  toOrderHom : Fin X.len →o Fin Y.len
  map_flag : toOrderHom X.flag = Y.flag

instance : SmallCategory FlaggedChain where
  Hom := Hom
  id X := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, by simp [f.map_flag, g.map_flag]⟩

theorem hom_ext {X Y : FlaggedChain} {f g : X ⟶ Y}
    (h : ∀ i, f.toOrderHom i = g.toOrderHom i) : f = g :=
  Hom.ext (OrderHom.ext _ _ (funext h))

/-- The chain with one element. -/
def point : FlaggedChain := ⟨1, 0⟩

/-- The chain with one element is terminal. -/
def isTerminalPoint : IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨⟨fun _ ↦ (0 : Fin 1), fun _ _ _ ↦ le_rfl⟩, rfl⟩)
    fun _ _ ↦ hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

end FlaggedChain

namespace SplitRow

open MultiSimplex

section OneDirection

variable {p q : ℕ}

/-- The cell of the target of `g` containing a cell of the source. -/
def cover (g : Fin (q + 1) →o Fin (p + 1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin q ↦ (g c.succ : ℕ) ≤ i).card

theorem cover_mono (g : Fin (q + 1) →o Fin (p + 1)) : Monotone (cover g) :=
  fun i j h ↦ Finset.card_le_card fun c hc ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    omega

theorem cover_lt {g : Fin (q + 1) →o Fin (p + 1)} (hg : g (Fin.last q) = Fin.last p) {i : ℕ}
    (hi : i < p) (h0 : g 0 = 0) : cover g i < q := by
  match q, g, hg, h0 with
  | 0, g, hg, h0 =>
    have h : (0 : Fin (p + 1)) = Fin.last p := h0.symm.trans hg
    have := congrArg Fin.val h
    simp at this
    omega
  | q + 1, g, hg, _ =>
    by_contra h
    have h' := (Fin.lt_card_filter_univ_iff_apply_of_imp (j := Fin.last q)
      (fun c : Fin (q + 1) ↦ (g c.succ : ℕ) ≤ i)
      (fun b a hab hb ↦ le_trans (g.monotone (Fin.succ_le_succ_iff.2 hab)) hb)).1
      (by simp only [Fin.val_last]; unfold cover at h; omega)
    simp only [Fin.succ_last, hg, Fin.val_last] at h'
    omega

theorem cover_spec {g : Fin (q + 1) →o Fin (p + 1)} (hg : g (Fin.last q) = Fin.last p)
    (h0 : g 0 = 0) {i : ℕ} (hi : i < p) :
    (g (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).castSucc : ℕ) ≤ i ∧
      i < g (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).succ := by
  have hdown : ∀ b a : Fin q, a ≤ b → (g b.succ : ℕ) ≤ i → (g a.succ : ℕ) ≤ i :=
    fun b a hab hb ↦ le_trans (g.monotone (Fin.succ_le_succ_iff.2 hab)) hb
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (cover g i) with h | h
    · have : (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).castSucc = 0 := Fin.ext h
      rw [this, h0]
      exact Nat.zero_le _
    · have hlt := cover_lt hg hi h0
      have h' := (Fin.lt_card_filter_univ_iff_apply_of_imp (j := ⟨cover g i - 1, by omega⟩) _
        hdown).1
        (show cover g i - 1 < cover g i by omega)
      rwa [show (⟨cover g i - 1, by omega⟩ : Fin q).succ =
        (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).castSucc from Fin.ext (by simp; omega)] at h'
  · by_contra h
    exact lt_irrefl _ ((Fin.lt_card_filter_univ_iff_apply_of_imp
      (j := ⟨cover g i, cover_lt hg hi h0⟩) _ hdown).2 (not_lt.1 h))

/-- The covering cell is unique. -/
theorem eq_cover {g : Fin (q + 1) →o Fin (p + 1)} (hg : g (Fin.last q) = Fin.last p)
    (h0 : g 0 = 0) {i : ℕ} (hi : i < p) (c : Fin q) (h₁ : (g c.castSucc : ℕ) ≤ i)
    (h₂ : i < g c.succ) : (c : ℕ) = cover g i := by
  obtain ⟨k₁, k₂⟩ := cover_spec hg h0 hi
  rcases lt_trichotomy (c : ℕ) (cover g i) with h | h | h
  · have := Fin.le_def.1 (g.monotone (show c.succ ≤
      (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).castSucc from h))
    omega
  · exact h
  · have := Fin.le_def.1 (g.monotone (show (⟨cover g i, cover_lt hg hi h0⟩ : Fin q).succ ≤
      c.castSucc from h))
    omega

/-- The number of cells of a map which start in the first step or before its end. -/
def rowLen (a : ℕ) {b : ℕ} (ψ : Fin (p + 1) →o Fin (b + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ (ψ i.castSucc : ℕ) ≤ a + 1).card

/-- The index of the cell crossing the first step. -/
def rowFlag (a : ℕ) {b : ℕ} (ψ : Fin (p + 1) →o Fin (b + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ (ψ i.succ : ℕ) ≤ a).card

variable {a b : ℕ} {ψ : Fin (p + 1) →o Fin (b + 1)}

theorem lt_rowLen_iff (i : Fin p) : (i : ℕ) < rowLen a ψ ↔ (ψ i.castSucc : ℕ) ≤ a + 1 :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (fun i : Fin p ↦ (ψ i.castSucc : ℕ) ≤ a + 1)
    (fun _ _ h hj ↦ le_trans (Fin.le_def.1 (ψ.monotone (Fin.castSucc_le_castSucc_iff.2 h))) hj)

theorem lt_rowFlag_iff (i : Fin p) : (i : ℕ) < rowFlag a ψ ↔ (ψ i.succ : ℕ) ≤ a :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (fun i : Fin p ↦ (ψ i.succ : ℕ) ≤ a)
    (fun _ _ h hj ↦ le_trans (Fin.le_def.1 (ψ.monotone (Fin.succ_le_succ_iff.2 h))) hj)

theorem rowLen_le : rowLen a ψ ≤ p :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin p).le

theorem rowFlag_lt (h0 : (ψ 0 : ℕ) = a) (h1 : (ψ (Fin.last p) : ℕ) = a + 2) :
    rowFlag a ψ < rowLen a ψ := by
  have hle : rowFlag a ψ ≤ p := (Finset.card_filter_le _ _).trans (Finset.card_fin p).le
  have hlt : rowFlag a ψ < p := by
    rcases hle.lt_or_eq with h | h
    · exact h
    match p, ψ, h0, h1, h with
    | 0, ψ, h0, h1, _ =>
      have : (ψ (Fin.last 0) : ℕ) = (ψ 0 : ℕ) := rfl
      omega
    | p + 1, ψ, _, h1, h =>
      have h' := (lt_rowFlag_iff (a := a) (ψ := ψ) (Fin.last p)).1 (by simp; omega)
      rw [Fin.succ_last, h1] at h'
      omega
  refine (lt_rowLen_iff ⟨rowFlag a ψ, hlt⟩).2 ?_
  rcases Nat.eq_zero_or_pos (rowFlag a ψ) with h | h
  · rw [show (⟨rowFlag a ψ, hlt⟩ : Fin p).castSucc = 0 from Fin.ext h, h0]
    omega
  · have h' := (lt_rowFlag_iff (a := a) (ψ := ψ) ⟨rowFlag a ψ - 1, by omega⟩).1
      (show rowFlag a ψ - 1 < rowFlag a ψ by omega)
    rw [show (⟨rowFlag a ψ, hlt⟩ : Fin p).castSucc = (⟨rowFlag a ψ - 1, by omega⟩ : Fin p).succ
      from Fin.ext (by simp; omega)]
    omega

/-- The crossing cell is the one starting in the first step and ending after it. -/
theorem eq_rowFlag (i : Fin p) (h₁ : (ψ i.castSucc : ℕ) ≤ a) (h₂ : a < ψ i.succ) :
    (i : ℕ) = rowFlag a ψ := by
  have hge : rowFlag a ψ ≤ i := by
    by_contra h
    exact absurd ((lt_rowFlag_iff i).1 (not_le.1 h)) (not_le.2 h₂)
  refine le_antisymm ?_ hge
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · omega
  · have hi := i.isLt
    have h' := (lt_rowFlag_iff (a := a) (ψ := ψ) ⟨(i : ℕ) - 1, by omega⟩).2 (by
      rwa [show (⟨(i : ℕ) - 1, by omega⟩ : Fin p).succ = i.castSucc from Fin.ext (by simp; omega)])
    simp only at h'
    omega

end OneDirection

variable {n : ℕ} {k : MultiSimplex n} (φ : one n ⟶ k) (d : Fin n)
  (hd : ((φ d).toOrderHom 1 : ℕ) = ((φ d).toOrderHom 0 : ℕ) + 2)

/-- The start of the two steps. -/
abbrev start : ℕ := ((φ d).toOrderHom 0 : ℕ)

variable {φ d}

/-- An object of the bar index in the direction of the two steps. -/
abbrev rowMap (X : BarIndex φ) :
    Fin ((X.obj.obj.left d).len + 1) →o Fin ((k d).len + 1) :=
  (X.obj.obj.hom d).toOrderHom

theorem rowMap_zero (X : BarIndex φ) : (rowMap (d := d) X 0 : ℕ) = start φ d :=
  congrArg (fun h : one n ⟶ k ↦ ((h d).toOrderHom 0 : ℕ)) X.property.2

theorem rowMap_last (X : BarIndex φ) :
    (rowMap (d := d) X (Fin.last _) : ℕ) = ((φ d).toOrderHom 1 : ℕ) :=
  congrArg (fun h : one n ⟶ k ↦ ((h d).toOrderHom 1 : ℕ)) X.property.2

/-- A map of the bar index in the direction of the two steps. -/
abbrev rowStep {X Y : BarIndex φ} (f : X ⟶ Y) :
    Fin ((X.obj.obj.left d).len + 1) →o Fin ((Y.obj.obj.left d).len + 1) :=
  (f.hom.1.left d).toOrderHom

theorem rowMap_rowStep {X Y : BarIndex φ} (f : X ⟶ Y) (c : Fin ((X.obj.obj.left d).len + 1)) :
    (rowMap (d := d) Y (rowStep f c) : ℕ) = rowMap (d := d) X c :=
  congrArg (fun h : X.obj.obj.left ⟶ k ↦ ((h d).toOrderHom c : ℕ)) (Over.w f.hom.1)

theorem cover_rowStep_lt {X Y : BarIndex φ} (f : X ⟶ Y) {i : ℕ}
    (hi : i < rowLen (start φ d) (rowMap (d := d) Y)) :
    cover (rowStep (d := d) f) i < rowLen (start φ d) (rowMap (d := d) X) := by
  have hp : i < (Y.obj.obj.left d).len := lt_of_lt_of_le hi rowLen_le
  have hg := (f.hom.2 d).2
  have h0 := (f.hom.2 d).1
  refine (lt_rowLen_iff ⟨_, cover_lt hg hp h0⟩).2 ?_
  rw [← rowMap_rowStep f]
  exact le_trans ((rowMap (d := d) Y).monotone
    (show rowStep f _ ≤ (⟨i, hp⟩ : Fin _).castSucc from (cover_spec hg h0 hp).1))
    ((lt_rowLen_iff ⟨i, hp⟩).1 hi)

/-- The row of an object of the bar index. -/
def rowOf (X : (BarIndex φ)ᵒᵖ) : FlaggedChain :=
  ⟨rowLen (start φ d) (rowMap (d := d) X.unop), ⟨rowFlag (start φ d) (rowMap (d := d) X.unop),
    rowFlag_lt (rowMap_zero X.unop) ((rowMap_last X.unop).trans hd)⟩⟩

include hd in
theorem cover_rowFlag {X Y : BarIndex φ} (f : X ⟶ Y) :
    cover (rowStep (d := d) f) (rowFlag (start φ d) (rowMap (d := d) Y)) =
      rowFlag (start φ d) (rowMap (d := d) X) := by
  have hi := rowFlag_lt (a := start φ d) (rowMap_zero (d := d) Y) ((rowMap_last Y).trans hd)
  have hp := lt_of_lt_of_le hi rowLen_le
  have hg := (f.hom.2 d).2
  have h0 := (f.hom.2 d).1
  obtain ⟨k₁, k₂⟩ := cover_spec (g := rowStep (d := d) f) hg h0 hp
  refine eq_rowFlag ⟨_, cover_lt (g := rowStep (d := d) f) hg hp h0⟩ ?_ ?_
  · rw [← rowMap_rowStep f]
    generalize hc : rowStep (d := d) f
      (⟨_, cover_lt (g := rowStep (d := d) f) hg hp h0⟩ : Fin _).castSucc = c at k₁ ⊢
    rcases Nat.eq_zero_or_pos (rowFlag (start φ d) (rowMap (d := d) Y)) with h | h
    · obtain rfl : c = 0 := Fin.ext (show (c : ℕ) = 0 by omega)
      rw [rowMap_zero]
    · have h' := (lt_rowFlag_iff (a := start φ d) (ψ := rowMap (d := d) Y)
        ⟨rowFlag (start φ d) (rowMap (d := d) Y) - 1, by omega⟩).1
          (show rowFlag (start φ d) (rowMap (d := d) Y) - 1 < _ by omega)
      exact le_trans (Fin.le_def.1 ((rowMap (d := d) Y).monotone
        (Fin.le_def.2 (show (c : ℕ) ≤ _ - 1 + 1 by omega)))) h'
  · rw [← rowMap_rowStep f]
    have h' : ¬ (rowMap (d := d) Y (⟨_, hp⟩ : Fin _).succ : ℕ) ≤ start φ d := fun h ↦
      lt_irrefl _ ((lt_rowFlag_iff ⟨_, hp⟩).2 h)
    exact lt_of_lt_of_le (not_le.1 h') (Fin.le_def.1 ((rowMap (d := d) Y).monotone
      (Fin.le_def.2 k₂)))

/-- The functor from the bar index to marked chains: the cells of the row before the end of the
second step, with the one crossing the first step. -/
def toFlagged : (BarIndex φ)ᵒᵖ ⥤ FlaggedChain where
  obj := rowOf hd
  map {X Y} f :=
    { toOrderHom := ⟨fun i ↦ ⟨cover (rowStep (d := d) f.unop) i, cover_rowStep_lt f.unop i.2⟩,
        fun _ _ h ↦ cover_mono _ h⟩
      map_flag := Fin.ext (cover_rowFlag hd f.unop) }
  map_id X := FlaggedChain.hom_ext fun i ↦ Fin.ext (eq_cover
    (g := rowStep (d := d) (𝟙 X.unop)) rfl rfl (lt_of_lt_of_le i.2 rowLen_le)
    ⟨i, lt_of_lt_of_le i.2 rowLen_le⟩ le_rfl (Nat.lt_succ_self _)).symm
  map_comp {X Y Z} f g := FlaggedChain.hom_ext fun i ↦ Fin.ext (by
    have hp : (i : ℕ) < (X.unop.obj.obj.left d).len := lt_of_lt_of_le i.2 rowLen_le
    obtain ⟨a₁, a₂⟩ := cover_spec (f.unop.hom.2 d).2 (f.unop.hom.2 d).1 hp
    have hp' := cover_lt (f.unop.hom.2 d).2 hp (f.unop.hom.2 d).1
    obtain ⟨b₁, b₂⟩ := cover_spec (g.unop.hom.2 d).2 (g.unop.hom.2 d).1 hp'
    symm
    refine eq_cover ((g.unop ≫ f.unop).hom.2 d).2 ((g.unop ≫ f.unop).hom.2 d).1 hp
      ⟨_, cover_lt (g.unop.hom.2 d).2 hp' (g.unop.hom.2 d).1⟩ ?_ ?_
    · exact le_trans ((rowStep (d := d) f.unop).monotone (show rowStep (d := d) g.unop _ ≤
        (⟨_, hp'⟩ : Fin _).castSucc from b₁)) a₁
    · exact lt_of_lt_of_le a₂ ((rowStep (d := d) f.unop).monotone
        (show (⟨_, hp'⟩ : Fin _).succ ≤ rowStep (d := d) g.unop _ from b₂)))

end SplitRow

end Canon
