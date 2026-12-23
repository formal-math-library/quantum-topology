import Canon.Bridge.Proofs.InfinityCat.Directions.Corner
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Tuples

/-!
# The arms of the corner see the same sections

The cells of the cross outside the maps lying apart are the diagonal ones, which are also the
cells of each line.  On the column over a cell of a line the long edge and the diagonal cell are
both sections of the collapse onto the unit cell, so evaluation at either gives equivalent maps;
hence restriction to an arm is a categorical equivalence of the spaces of sections.

## Main results

* `Canon.EnMonoidalQuasicategory.isCategoricalEquivalence_sections_armSet`
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace Canon

open RelativeNerve

theorem HasCellSections.isCategoricalEquivalence_evalAt {I : Type} [SmallCategory I]
    {G : I ⥤ SSet.{u}} {X : I ⥤ Type u} {o : I} {κ : Type} [Unique κ] {x : κ → X.obj o}
    (h : HasCellSections G X x) :
    SSet.IsCategoricalEquivalence_o (evalAt (G := G) X (x default)) := by
  have : IsIso (Pi.π (fun _ : κ ↦ G.obj o) default) :=
    ⟨Pi.lift fun _ ↦ 𝟙 _, Pi.hom_ext _ _ fun k ↦ by
      rw [Unique.eq_default k]
      simp, Pi.lift_π _ _⟩
  have h' := SSet.IsCategoricalEquivalence_o.comp_isIso h (Pi.π (fun _ : κ ↦ G.obj o) default)
  rwa [Pi.lift_π] at h'

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n}

/-- The maps with values in one direction between two bounds. -/
def side (k : MultiSimplex n) (a : Fin n) (lo hi : ℕ) : Sieve k where
  arrows _ f := ∀ v, lo ≤ ((f a).toOrderHom v : ℕ) ∧ ((f a).toOrderHom v : ℕ) ≤ hi
  downward_closed {_ _ _} hf g v := hf ((g a).toOrderHom v)

theorem exists_betweenAny_side (a : Fin n) (lo hi : ℕ) :
    ∃ L, side k a lo hi = betweenAny k L := by
  refine ⟨[(Function.update (fun _ ↦ 0) a lo, Function.update (fun l ↦ (k l).len) a hi)],
    Sieve.ext fun Y f ↦ ⟨fun hf ↦ ⟨_, List.mem_singleton_self _, fun l v ↦ ?_⟩, fun hf v ↦ ?_⟩⟩
  · by_cases h : l = a
    · subst h
      simpa using hf v
    · simpa [h] using Nat.le_of_lt_succ ((f l).toOrderHom v).2
  · obtain ⟨b, hb, h⟩ := hf
    obtain rfl := List.mem_singleton.1 hb
    simpa using h a v

theorem exists_betweenAny_inf {S T : Sieve k} (hS : ∃ L, S = betweenAny k L)
    (hT : ∃ L, T = betweenAny k L) : ∃ L, S ⊓ T = betweenAny k L := by
  obtain ⟨L, rfl⟩ := hS
  obtain ⟨L', rfl⟩ := hT
  induction L with
  | nil =>
    refine ⟨[], Sieve.ext fun Y f ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · exact h.1
    · simp [betweenAny] at h
  | cons b L ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨L'.map (meetBounds b) ++ M, Sieve.ext fun Y f ↦ ?_⟩
    have e : betweenAny k (b :: L) ⊓ betweenAny k L' =
        betweenAny k (L'.map (meetBounds b)) ⊔ betweenAny k M := by
      rw [betweenAny_cons, ← between_inf_betweenAny, ← hM]
      refine Sieve.ext fun Y f ↦ ?_
      simp only [Sieve.inter_apply, Sieve.union_apply]
      tauto
    rw [e]
    constructor
    · rintro (⟨b', hb, h⟩ | ⟨b', hb, h⟩)
      · exact ⟨b', List.mem_append_left _ hb, h⟩
      · exact ⟨b', List.mem_append_right _ hb, h⟩
    · rintro ⟨b', hb, h⟩
      exact (List.mem_append.1 hb).imp (fun hb ↦ ⟨b', hb, h⟩) fun hb ↦ ⟨b', hb, h⟩

theorem exists_betweenAny_of_iff {α : Type*} (s : Finset α) (S' : α → Sieve k)
    (h : ∀ a ∈ s, ∃ L, S' a = betweenAny k L) {S : Sieve k}
    (hS : ∀ {Y} (f : Y ⟶ k), S f ↔ ∃ a ∈ s, S' a f) : ∃ L, S = betweenAny k L := by
  classical
  choose L hL using h
  refine ⟨(s.attach.toList).flatMap fun a ↦ L a.1 a.2, Sieve.ext fun Y f ↦ ?_⟩
  rw [hS f]
  constructor
  · rintro ⟨a, ha, hf⟩
    rw [hL a ha] at hf
    obtain ⟨b, hb, hf⟩ := hf
    exact ⟨b, List.mem_flatMap.2 ⟨⟨a, ha⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), hb⟩, hf⟩
  · rintro ⟨b, hb, hf⟩
    obtain ⟨⟨a, ha⟩, -, hb⟩ := List.mem_flatMap.1 hb
    exact ⟨a, ha, by rw [hL a ha]; exact ⟨b, hb, hf⟩⟩

variable {J : Finset (Fin n)} {i : Fin n}

theorem len_corner_obj (m : SimplexCategory) (l : Fin n) :
    (((corner J).obj m) l).len = if l ∈ J then m.len + 2 else 1 :=
  rfl

theorem exists_betweenAny_cross (m : SimplexCategory) :
    ∃ L, cross J m = betweenAny ((corner J).obj m) L :=
  exists_betweenAny_of_iff J (fun a ↦ side _ a 1 (m.len + 1))
    (fun a _ ↦ exists_betweenAny_side a _ _) fun _ ↦ Iff.rfl

theorem exists_betweenAny_apart (m : SimplexCategory) :
    ∃ L, apart J m = betweenAny ((corner J).obj m) L := by
  classical
  let s := ((J ×ˢ J).filter fun p ↦ p.1 ≠ p.2) ×ˢ Finset.range (m.len + 3)
  let D : Sieve ((corner J).obj m) :=
    { arrows := fun _ f ↦ ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧
        ∀ v w, ((f a).toOrderHom v : ℕ) ≤ ((f b).toOrderHom w : ℕ)
      downward_closed := fun {_ _ _} hf g ↦
        let ⟨a, ha, b, hb, hab, h⟩ := hf
        ⟨a, ha, b, hb, hab, fun v w ↦ h ((g a).toOrderHom v) ((g b).toOrderHom w)⟩ }
  have hD : ∃ L, D = betweenAny _ L := by
    refine exists_betweenAny_of_iff s
      (fun p ↦ side _ p.1.1 0 p.2 ⊓ side _ p.1.2 p.2 (m.len + 2))
      (fun p _ ↦ exists_betweenAny_inf (exists_betweenAny_side _ _ _)
        (exists_betweenAny_side _ _ _)) fun {Y} f ↦ ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hab, h⟩
      have ht : ((f a).toOrderHom (Fin.last _) : ℕ) < m.len + 3 :=
        ((f a).toOrderHom (Fin.last _)).2.trans_eq
          (congrArg (· + 1) ((len_corner_obj m a).trans (if_pos ha)))
      refine ⟨((a, b), ((f a).toOrderHom (Fin.last _) : ℕ)),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩,
          Finset.mem_range.2 ht⟩, fun v ↦ ⟨Nat.zero_le _, ?_⟩, fun v ↦ ⟨h _ v, ?_⟩⟩
      · exact (f a).toOrderHom.monotone (Fin.le_last v)
      · exact Nat.le_of_lt_succ (((f b).toOrderHom v).2.trans_eq
          (congrArg (· + 1) ((len_corner_obj m b).trans (if_pos hb))))
    · rintro ⟨⟨⟨a, b⟩, t⟩, hp, h₁, h₂⟩
      obtain ⟨hp, -⟩ := Finset.mem_product.1 hp
      obtain ⟨hp, hab⟩ := Finset.mem_filter.1 hp
      exact ⟨a, (Finset.mem_product.1 hp).1, b, (Finset.mem_product.1 hp).2, hab,
        fun v w ↦ (h₁ v).2.trans (h₂ w).1⟩
  obtain ⟨L, hL⟩ := exists_betweenAny_inf (exists_betweenAny_cross m) hD
  exact ⟨L, (Sieve.ext fun Y f ↦ Iff.rfl : apart J m = cross J m ⊓ D).trans hL⟩

/-- The unit cell in the degenerate boxes at its ends in one of the directions. -/
def degenerate (J : Finset (Fin n)) : Sieve (one n) where
  arrows _ f := ∃ p ∈ J ×ˢ Finset.range 2, side (one n) p.1 p.2 p.2 f
  downward_closed {_ _ _} hf g :=
    let ⟨p, hp, h⟩ := hf
    ⟨p, hp, (side _ _ _ _).downward_closed h g⟩

/-- The collapse of the corner onto the unit cell which separates at a vertex. -/
def cornerCollapse (J : Finset (Fin n)) (m : SimplexCategory) (t : ℕ) :
    (corner J).obj m ⟶ one n :=
  valueMap (fun l v ↦ if l ∈ J then (if v ≤ t then 0 else 1) else min v 1)
    (fun l v w h ↦ by
      by_cases hl : l ∈ J
      · simp only [hl, if_true]
        split_ifs <;> omega
      · simp only [hl, if_false]
        omega)
    fun l ↦ by
      show _ ≤ 1
      split_ifs <;> omega

theorem cornerCollapse_apply (m : SimplexCategory) (t : ℕ) {Y : MultiSimplex n}
    (f : Y ⟶ (corner J).obj m) (l : Fin n) (v : Fin ((Y l).len + 1)) :
    (((f ≫ cornerCollapse J m t) l).toOrderHom v : ℕ) =
      if l ∈ J then (if ((f l).toOrderHom v : ℕ) ≤ t then 0 else 1)
      else min ((f l).toOrderHom v : ℕ) 1 :=
  rfl

theorem degenerate_comp_cornerCollapse {m : SimplexCategory} (t : ℕ) {Y : MultiSimplex n}
    (f : Y ⟶ (corner J).obj m) (hf : apart J m f) : degenerate J (f ≫ cornerCollapse J m t) := by
  obtain ⟨-, a, ha, b, hb, -, h⟩ := hf
  by_cases hle : ∀ v, ((f a).toOrderHom v : ℕ) ≤ t
  · refine ⟨(a, 0), by simp [ha], fun v ↦ ?_⟩
    rw [cornerCollapse_apply, if_pos ha, if_pos (hle v)]
    omega
  · push Not at hle
    obtain ⟨v, hv⟩ := hle
    refine ⟨(b, 1), by simp [hb], fun w ↦ ?_⟩
    dsimp only at w ⊢
    have := h v w
    rw [cornerCollapse_apply, if_pos hb, if_neg (by omega)]
    omega

theorem val_cell_lineThrough {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) {l : Fin n}
    (hl : l ≠ i) : (c l : ℕ) = 0 :=
  Nat.lt_one_iff.1 ((c l).2.trans_eq ((len_lineThrough_obj i x l).trans (if_neg hl)))

theorem val_cell_lineThrough_lt {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    (c i : ℕ) < (x 0).len :=
  (c i).2.trans_eq ((len_lineThrough_obj i x i).trans (if_pos rfl))

/-- The diagonal cell of the corner over a cell of a line. -/
def diagonalCell (J : Finset (Fin n)) {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    Cell ((corner J).obj (x 0)) :=
  fun l ↦ ⟨if l ∈ J then (c i : ℕ) + 1 else 0, by
    rw [len_corner_obj]
    have := val_cell_lineThrough_lt c
    split_ifs <;> omega⟩

theorem side_diagonalCell (hi : i ∈ J) {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    side _ i ((c i : ℕ) + 1) ((c i : ℕ) + 2) (cellMap (diagonalCell J c)) := fun v ↦ by
  have := v.2
  simp only [one, SimplexCategory.len_mk] at this
  rw [cellMap_apply]
  simp only [diagonalCell, hi, if_true]
  omega

theorem side_le_cross (hi : i ∈ J) {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    side ((corner J).obj (x 0)) i ((c i : ℕ) + 1) ((c i : ℕ) + 2) ≤ cross J (x 0) :=
  fun _ f hf ↦ ⟨i, hi, fun v ↦ by
    have := hf v
    have := val_cell_lineThrough_lt c
    omega⟩

theorem not_apart_diagonalCell {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    ¬apart J (x 0) (cellMap (diagonalCell J c)) := by
  rintro ⟨-, a, ha, b, hb, -, h⟩
  have := h 1 0
  rw [cellMap_apply, cellMap_apply] at this
  simp [diagonalCell, ha, hb] at this

/-- A cell of the cross outside the maps lying apart has all its coordinates in the directions of
the corner equal. -/
theorem val_eq_of_not_apart {m : SimplexCategory} {d : Cell ((corner J).obj m)}
    (hd : cross J m (cellMap d) ∧ ¬apart J m (cellMap d)) {a b : Fin n} (ha : a ∈ J) (hb : b ∈ J) :
    (d a : ℕ) = d b := by
  by_contra h
  refine hd.2 ⟨hd.1, ?_⟩
  rcases Nat.lt_or_gt_of_ne h with h | h
  · refine ⟨a, ha, b, hb, fun e ↦ by subst e; omega, fun v w ↦ ?_⟩
    have := v.2
    simp only [one, SimplexCategory.len_mk] at this
    rw [cellMap_apply, cellMap_apply]
    omega
  · refine ⟨b, hb, a, ha, fun e ↦ by subst e; omega, fun v w ↦ ?_⟩
    have := v.2
    simp only [one, SimplexCategory.len_mk] at this
    rw [cellMap_apply, cellMap_apply]
    omega

theorem val_eq_zero_of_notMem {m : SimplexCategory} (d : Cell ((corner J).obj m)) {l : Fin n}
    (hl : l ∉ J) : (d l : ℕ) = 0 :=
  Nat.lt_one_iff.1 ((d l).2.trans_eq ((len_corner_obj m l).trans (if_neg hl)))

/-- The cells of a line are those of the cross outside the maps lying apart. -/
theorem bijective_diagonalCell (hi : i ∈ J) (x : MultiSimplex 1) :
    Function.Bijective fun c : Cell ((lineThrough i).obj x) ↦
      (⟨diagonalCell J c, side_le_cross hi c _ (side_diagonalCell hi c),
        not_apart_diagonalCell c⟩ : CellsOutside (cross J (x 0)) (apart J (x 0))) := by
  refine ⟨fun c c' e ↦ funext fun l ↦ Fin.ext ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · by_cases hl : l = i
    · subst hl
      have := congrArg (fun z : CellsOutside (cross J (x 0)) (apart J (x 0)) ↦ (z.1 l : ℕ)) e
      simpa [diagonalCell, hi] using this
    · rw [val_cell_lineThrough c hl, val_cell_lineThrough c' hl]
  · obtain ⟨a, ha, h⟩ := hd.1
    have h₀ := (h 0).1
    have h₁ := (h 1).2
    rw [cellMap_apply] at h₀ h₁
    simp only [Fin.val_zero, add_zero, one] at h₀
    have h₁' : (d a : ℕ) + 1 ≤ (x 0).len + 1 := h₁
    rw [val_eq_of_not_apart hd ha hi] at h₀ h₁'
    refine ⟨fun l ↦ ⟨if l = i then (d i : ℕ) - 1 else 0, ?_⟩, Subtype.ext (funext fun l ↦
      Fin.ext ?_)⟩
    · rw [len_lineThrough_obj]
      split_ifs <;> omega
    · show (if l ∈ J then _ + 1 else 0) = (d l : ℕ)
      simp only [if_true]
      by_cases hl : l ∈ J
      · rw [if_pos hl, val_eq_of_not_apart hd hl hi]
        omega
      · rw [if_neg hl, val_eq_zero_of_notMem d hl]

theorem cellMap_diagonalCell_cornerCollapse {x : MultiSimplex 1}
    (c : Cell ((lineThrough i).obj x)) :
    cellMap (diagonalCell J c) ≫ cornerCollapse J (x 0) ((c i : ℕ) + 1) = 𝟙 (one n) := by
  refine hom_ext_val fun l v ↦ ?_
  have := v.2
  simp only [one, SimplexCategory.len_mk] at this
  rw [cornerCollapse_apply, cellMap_apply, id_apply_val]
  by_cases hl : l ∈ J
  · simp only [diagonalCell, hl, if_true]
    split_ifs <;> omega
  · simp only [diagonalCell, hl, if_false]
    omega

theorem cellMap_arm_cornerCollapse (hi : i ∈ J) {x : MultiSimplex 1}
    (c : Cell ((lineThrough i).obj x)) :
    (cellMap c ≫ arm hi x) ≫ cornerCollapse J (x 0) ((c i : ℕ) + 1) = 𝟙 (one n) := by
  refine hom_ext_val fun l v ↦ ?_
  have := v.2
  simp only [one, SimplexCategory.len_mk] at this
  rw [cornerCollapse_apply, comp_apply_val, arm_apply, cellMap_apply, id_apply_val]
  by_cases hli : l = i
  · subst hli
    simp only [armVal, hi, if_true]
    split_ifs <;> omega
  · rw [val_cell_lineThrough c hli]
    have := val_cell_lineThrough_lt c
    by_cases hl : l ∈ J
    · simp only [armVal, hli, hl, if_true, if_false, zero_add]
      rcases (Nat.le_one_iff_eq_zero_or_eq_one).1 (show (v : ℕ) ≤ 1 by omega) with e | e <;>
        rw [e] <;> split_ifs <;> omega
    · simp only [armVal, hli, hl, if_false, zero_add]
      omega

theorem side_arm (hi : i ∈ J) {x : MultiSimplex 1} (c : Cell ((lineThrough i).obj x)) :
    side _ i ((c i : ℕ) + 1) ((c i : ℕ) + 2) (cellMap c ≫ arm hi x) := fun v ↦ by
  have := v.2
  simp only [one, SimplexCategory.len_mk] at this
  rw [comp_apply_val, arm_apply, cellMap_apply]
  simp only [armVal, if_true]
  omega

end MultiSimplex

open MultiSimplex

namespace EnMonoidalQuasicategory

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) {J : Finset (Fin n)} {i : Fin n}

/-- Evaluation at the long edge over a cell of a line and at the diagonal cell over it are
equivalent. -/
theorem areEquivalentMaps_arm_diagonal (hi : i ∈ J) {x : MultiSimplex 1}
    (c : Cell ((lineThrough i).obj x)) :
    SSet.AreEquivalentMaps
      (evalAt (G := C.diagram) ((cornerSet.{u} J).obj x)
        ((quotientMap (cross J (x 0)) (apart J (x 0))).app (op (one n))
          (ULift.up ⟨cellMap c ≫ arm hi x, cross_comp_arm hi x _⟩)))
      (evalAt (G := C.diagram) ((cornerSet.{u} J).obj x)
        ((quotientMap (cross J (x 0)) (apart J (x 0))).app (op (one n))
          (ULift.up ⟨cellMap (diagonalCell J c),
            side_le_cross hi c _ (side_diagonalCell hi c)⟩))) := by
  classical
  have hn : 0 < n := Fin.pos i
  let S := side ((corner J).obj (x 0)) i ((c i : ℕ) + 1) ((c i : ℕ) + 2)
  let T := S ⊓ apart J (x 0)
  have hS' : ∃ L, S = betweenAny _ L := exists_betweenAny_side _ _ _
  let incl : quotientSet.{u} S T ⟶ (cornerSet.{u} J).obj x :=
    quotientPush (𝟙 _) (fun f hf ↦ by rw [Category.comp_id]; exact side_le_cross hi c _ hf)
      fun f hf ↦ by rw [Category.comp_id]; exact hf.2
  let retr : quotientSet.{u} S T ⟶ quotientSet.{u} (⊤ : Sieve (one n)) (degenerate J) :=
    quotientPush (cornerCollapse J (x 0) ((c i : ℕ) + 1)) (fun f _ ↦ trivial)
      fun f hf ↦ degenerate_comp_cornerCollapse _ f hf.2
  let el : ∀ (g : one n ⟶ (corner J).obj (x 0)), S g → (quotientSet.{u} S T).obj (op (one n)) :=
    fun g hg ↦ ULift.up (collapse S T g hg)
  have hincl : ∀ g hg, incl.app _ (el g hg) =
      (quotientMap (cross J (x 0)) (apart J (x 0))).app (op (one n))
        (ULift.up ⟨g, side_le_cross hi c _ hg⟩) := fun g hg ↦ by
    refine (quotientPush_app _ _ _ (a := op (one n)) g hg).trans (ULift.ext _ _ ?_)
    exact collapse_congr (Category.comp_id g)
      (by rw [Category.comp_id]; exact side_le_cross hi c g hg) (side_le_cross hi c g hg)
  have hdeg : ¬degenerate J (𝟙 (one n)) := by
    rintro ⟨⟨a, t⟩, -, h⟩
    have h₀ := h 0
    have h₁ := h 1
    rw [id_apply_val] at h₀ h₁
    simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
    omega
  let oneCell : (quotientSet.{u} (⊤ : Sieve (one n)) (degenerate J)).obj (op (one n)) :=
    ULift.up (some ⟨𝟙 _, trivial, hdeg⟩)
  have hretr : ∀ g hg, g ≫ cornerCollapse J (x 0) ((c i : ℕ) + 1) = 𝟙 (one n) →
      retr.app _ (el g hg) = oneCell := fun g hg e ↦ by
    refine (quotientPush_app _ _ _ (a := op (one n)) g hg).trans (ULift.ext _ _ ?_)
    exact (collapse_congr (S := (⊤ : Sieve (one n))) (T := degenerate J) e trivial trivial).trans
      (collapse_eq_some ⊤ (degenerate J) trivial hdeg)
  have hmid : ¬T (cellMap (diagonalCell J c)) := fun h ↦ not_apart_diagonalCell c h.2
  let uniqueCell : Unique (CellsOutside S T) :=
    { default := ⟨diagonalCell J c, side_diagonalCell hi c, hmid⟩
      uniq := fun ⟨d, hd⟩ ↦ by
        refine Subtype.ext (funext fun l ↦ Fin.ext ?_)
        have hdc : cross J (x 0) (cellMap d) ∧ ¬apart J (x 0) (cellMap d) :=
          ⟨side_le_cross hi c _ hd.1, fun h ↦ hd.2 ⟨hd.1, h⟩⟩
        have h₀ := (hd.1 0).1
        have h₁ := (hd.1 1).2
        rw [cellMap_apply] at h₀ h₁
        simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
        show (d l : ℕ) = if l ∈ J then _ + 1 else 0
        by_cases hl : l ∈ J
        · rw [if_pos hl, val_eq_of_not_apart hdc hl hi]
          omega
        · rw [if_neg hl, val_eq_zero_of_notMem d hl] }
  have hevMid : SSet.IsCategoricalEquivalence_o
      (evalAt (G := C.diagram) _ (el _ (side_diagonalCell hi c))) := by
    have h := (C.hasCellSections_quotient hn (inf_le_left : T ≤ S) hS'
      (exists_betweenAny_inf hS' (exists_betweenAny_apart _))).isCategoricalEquivalence_evalAt
    refine Eq.mp (congrArg (fun e ↦ SSet.IsCategoricalEquivalence_o
      (evalAt (G := C.diagram) (quotientSet.{u} S T) e)) ?_) h
    exact ULift.ext _ _ (collapse_eq_some S T (side_diagonalCell hi c) hmid).symm
  have hone : SSet.IsCategoricalEquivalence_o (evalAt (G := C.diagram) _ oneCell) := by
    have : Unique (CellsOutside (⊤ : Sieve (one n)) (degenerate J)) :=
      { default := ⟨fun _ ↦ (0 : Fin 1), trivial, by
          refine Eq.mpr (congrArg (fun f : one n ⟶ one n ↦ ¬degenerate J f) ?_) hdeg
          exact hom_ext_val fun l v ↦ by
            rw [cellMap_apply, id_apply_val]
            exact zero_add (v : ℕ)⟩
        uniq := fun d ↦ Subtype.ext (funext fun l ↦ Subsingleton.elim (α := Fin 1) _ _) }
    have hTop : ∃ L, (⊤ : Sieve (one n)) = betweenAny (one n) L := by
      obtain ⟨L, hL⟩ := exists_betweenAny_side (k := one n) i 0 1
      refine ⟨L, Eq.trans (Sieve.ext fun Y f ↦ ⟨fun _ v ↦ ⟨Nat.zero_le _, ?_⟩,
        fun _ ↦ trivial⟩) hL⟩
      exact Nat.le_of_lt_succ ((f i).toOrderHom v).2
    have h := (C.hasCellSections_quotient hn (le_top : degenerate J ≤ ⊤) hTop
      (exists_betweenAny_of_iff _ _ (fun p _ ↦ exists_betweenAny_side _ _ _)
        fun _ ↦ Iff.rfl)).isCategoricalEquivalence_evalAt
    refine Eq.mp (congrArg (fun e ↦ SSet.IsCategoricalEquivalence_o
      (evalAt (G := C.diagram) _ e)) ?_) h
    refine ULift.ext _ _ (congrArg some (Subtype.ext ?_))
    exact hom_ext_val fun l v ↦ by
      rw [cellMap_apply, id_apply_val]
      exact (congrArg (· + (v : ℕ)) (Nat.lt_one_iff.1 (Fin.isLt _))).trans (zero_add _)
  have hG := C.isQuasicategory
  have := hG (op (one n))
  have := quasicategory_sections hG (quotientSet.{u} S T)
  have := quasicategory_sections hG (quotientSet.{u} (⊤ : Sieve (one n)) (degenerate J))
  have hmap : SSet.IsCategoricalEquivalence_o ((sections C.diagram).map retr.op) := by
    refine hevMid.of_comp ?_
    rw [sections_map_evalAt, hretr _ _ (cellMap_diagonalCell_cornerCollapse c)]
    exact hone
  have key : SSet.AreEquivalentMaps (evalAt (G := C.diagram) _ (el _ (side_arm hi c)))
      (evalAt (G := C.diagram) _ (el _ (side_diagonalCell hi c))) := by
    refine hmap.areEquivalentMaps_of_precomp ?_
    rw [sections_map_evalAt, sections_map_evalAt, hretr _ _ (cellMap_arm_cornerCollapse hi c),
      hretr _ _ (cellMap_diagonalCell_cornerCollapse c)]
    exact .refl _
  have h := key.precomp ((sections C.diagram).map incl.op)
  rw [sections_map_evalAt, sections_map_evalAt, hincl, hincl] at h
  exact h

/-- Restriction of the sections over the corner to an arm is a categorical equivalence. -/
theorem isCategoricalEquivalence_sections_armSet (hi : i ∈ J) (x : MultiSimplex 1) :
    SSet.IsCategoricalEquivalence_o ((sections C.diagram).map ((armSet.{u} hi).app x).op) := by
  have hn : 0 < n := Fin.pos i
  have hG := C.isQuasicategory
  have := hG (op (one n))
  have := quasicategory_sections hG ((cornerSet.{u} J).obj x)
  have : SSet.Quasicategory
      ((sections C.diagram).obj (op (quotientSet.{u} (cross J (x 0)) (apart J (x 0))))) :=
    quasicategory_sections hG _
  have := quasicategory_sections hG ((lineSet.{u} i).obj x)
  have := SSet.quasicategory_piConst (Cell ((lineThrough i).obj x)) (C.diagram.obj (op (one n)))
  refine SSet.IsCategoricalEquivalence_o.of_comp (C.hasCellSections_cells _) ?_
  have h := (C.hasCellSections_quotient hn (apart_le_cross (J := J) (x 0))
    (exists_betweenAny_cross _) (exists_betweenAny_apart _)).reindex
      (Equiv.ofBijective _ (bijective_diagonalCell hi x))
      (x' := fun c ↦ (quotientMap (cross J (x 0)) (apart J (x 0))).app (op (one n))
        (ULift.up ⟨cellMap (diagonalCell J c), side_le_cross hi c _ (side_diagonalCell hi c)⟩))
      fun c ↦ ULift.ext _ _ (collapse_eq_some (cross J (x 0)) (apart J (x 0))
        (side_le_cross hi c _ (side_diagonalCell hi c)) (not_apart_diagonalCell c)).symm
  refine h.congr_areEquivalentMaps (SSet.AreEquivalentMaps.pi fun c ↦ ?_)
  rw [Pi.lift_π]
  refine Eq.mpr (congrArg (SSet.AreEquivalentMaps _) ?_)
    (C.areEquivalentMaps_arm_diagonal hi c).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ c)).trans
    (sections_map_evalAt _ _))

end EnMonoidalQuasicategory

end Canon
