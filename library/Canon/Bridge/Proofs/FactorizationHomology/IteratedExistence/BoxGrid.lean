import Canon.Other.Proofs.HigherCategory.FactorizationHomology.GridDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorVertical
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.GradedPoset
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalData

/-!
# Grids of boxes are a localisation over multi-simplices

Grids of boxes in the standard cube lie over multi-simplices.  The grids over one multi-simplex
are ordered by inclusion and can be spliced and joined rank by rank, also those that contain the
boxes of a given grid.  So the fibres are weakly contractible and final, and in the collage of
the projection the arrows from grids to their multi-simplices are vertical data.

## Main definitions and results

* `FactorizationHomology.Iterated.BoxGrid`, with its projection `BoxGrid.toBase`
* `FactorizationHomology.Iterated.BoxGrid.isVerticalData_toBase`
-/

open CategoryTheory Limits Opposite Set OrderDual
open Canon (MultiSimplex SegalGamma fibreArrows IsWeakEquivalence)

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- A grid of boxes in `(-1, 1)^n`: for each edge of a multi-simplex an interval, in each
direction pairwise disjoint and in increasing order. -/
structure BoxGrid (n : ℕ) where
  /-- The multi-simplex whose tuples of edges index the boxes. -/
  index : MultiSimplex n
  /-- The left ends. -/
  lo : ∀ i, Fin (index i).len → ℝ
  /-- The right ends. -/
  hi : ∀ i, Fin (index i).len → ℝ
  lo_gt : ∀ i e, -1 < lo i e
  lo_lt_hi : ∀ i e, lo i e < hi i e
  hi_lt : ∀ i e, hi i e < 1
  gap : ∀ i e e', e < e' → hi i e < lo i e'

namespace BoxGrid

/-- A map of grids carries every interval with a target into that interval. -/
def Nests (X Y : BoxGrid n) (θ : Y.index ⟶ X.index) : Prop :=
  ∀ i e γ, SegalGamma.Covers (θ i) γ e → Y.lo i γ ≤ X.lo i e ∧ X.hi i e ≤ Y.hi i γ

theorem nests_id (X : BoxGrid n) : Nests X X (𝟙 X.index) := fun i e γ h ↦ by
  obtain rfl := Canon.Bordism.CutBoxes.covers_id.1 h
  exact ⟨le_rfl, le_rfl⟩

theorem Nests.comp {X Y Z : BoxGrid n} {θ : Y.index ⟶ X.index} {φ : Z.index ⟶ Y.index}
    (h : Nests X Y θ) (h' : Nests Y Z φ) : Nests X Z (φ ≫ θ) := fun i e δ hδ ↦ by
  obtain ⟨γ, hφ, hθ⟩ := Canon.Bordism.CutBoxes.exists_covers_comp (φ i) (θ i) hδ
  exact ⟨(h' i γ δ hφ).1.trans (h i e γ hθ).1, (h i e γ hθ).2.trans (h' i γ δ hφ).2⟩

instance : Category (BoxGrid n) where
  Hom X Y := {θ : Y.index ⟶ X.index // Nests X Y θ}
  id X := ⟨𝟙 X.index, nests_id X⟩
  comp f g := ⟨g.1 ≫ f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- The multi-simplex of a grid, functorially. -/
def toBase (n : ℕ) : BoxGrid n ⥤ (MultiSimplex n)ᵒᵖ where
  obj X := op X.index
  map f := f.1.op

theorem lo_lt_one (X : BoxGrid n) (i : Fin n) (e : Fin (X.index i).len) : X.lo i e < 1 :=
  (X.lo_lt_hi i e).trans (X.hi_lt i e)

theorem neg_one_lt_hi (X : BoxGrid n) (i : Fin n) (e : Fin (X.index i).len) : -1 < X.hi i e :=
  (X.lo_gt i e).trans (X.lo_lt_hi i e)

/-- Pairs of ends for the edges of a multi-simplex, ordered by inclusion. -/
abbrev Ends (k : MultiSimplex n) : Type := (Σ i, Fin (k i).len) → ℝᵒᵈ × ℝ

variable {k : MultiSimplex n}

/-- The ends are those of a grid. -/
structure IsGrid (z : Ends k) : Prop where
  lo_gt : ∀ j, -1 < ofDual (z j).1
  lo_lt_hi : ∀ j, ofDual (z j).1 < (z j).2
  hi_lt : ∀ j, (z j).2 < 1
  gap : ∀ i (e e' : Fin (k i).len), e < e' → (z ⟨i, e⟩).2 < ofDual (z ⟨i, e'⟩).1

/-- The boxes with these ends contain those of `L` and `R` along `ψ`. -/
def Contains {j : MultiSimplex n} (z : Ends k) (ψ : k ⟶ j) (L R : ∀ i, Fin (j i).len → ℝ) :
    Prop :=
  ∀ i e γ, SegalGamma.Covers (ψ i) γ e →
    ofDual (z ⟨i, γ⟩).1 ≤ L i e ∧ R i e ≤ (z ⟨i, γ⟩).2

/-- The grid with given ends. -/
def ofEnds (z : Ends k) (hz : IsGrid z) : BoxGrid n where
  index := k
  lo i e := ofDual (z ⟨i, e⟩).1
  hi i e := (z ⟨i, e⟩).2
  lo_gt _ _ := hz.lo_gt _
  lo_lt_hi _ _ := hz.lo_lt_hi _
  hi_lt _ _ := hz.hi_lt _
  gap := hz.gap

/-- The ends of a grid. -/
def ends (X : BoxGrid n) : Ends X.index := fun j ↦ (toDual (X.lo j.1 j.2), X.hi j.1 j.2)

theorem isGrid_ends (X : BoxGrid n) : IsGrid X.ends :=
  ⟨fun _ ↦ X.lo_gt _ _, fun _ ↦ X.lo_lt_hi _ _, fun _ ↦ X.hi_lt _ _, X.gap⟩

/-- The hull of two ends at rank `t`, both ends moved to the right above it. -/
def join (t : ℕ) (x y : Ends k) : Ends k := fun j ↦
  if j.2.val < t then x j else if j.2.val = t then x j ⊔ y j
  else (toDual (ofDual (x j).1 ⊔ ofDual (y j).1), (x j).2 ⊔ (y j).2)

theorem join_of_lt {t : ℕ} (x y : Ends k) {j : Σ i, Fin (k i).len} (h : j.2.val < t) :
    join t x y j = x j := if_pos h

theorem join_of_eq {t : ℕ} (x y : Ends k) {j : Σ i, Fin (k i).len} (h : j.2.val = t) :
    join t x y j = x j ⊔ y j := (if_neg (not_lt.2 h.ge)).trans (if_pos h)

theorem join_of_gt {t : ℕ} (x y : Ends k) {j : Σ i, Fin (k i).len} (h : t < j.2.val) :
    join t x y j = (toDual (ofDual (x j).1 ⊔ ofDual (y j).1), (x j).2 ⊔ (y j).2) :=
  (if_neg (not_lt.2 h.le)).trans (if_neg h.ne')

theorem IsGrid.join {t : ℕ} {x y : Ends k} (hx : IsGrid x) (hy : IsGrid y)
    (h : ∀ j, j.2.val < t → x j = y j) : IsGrid (BoxGrid.join t x y) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i e e' he ↦ ?_⟩
  rotate_left 3
  · have he' : e.val < e'.val := he
    have hxy : e.val < t → (x ⟨i, e⟩).2 = (y ⟨i, e⟩).2 := fun h' ↦
      congrArg Prod.snd (h ⟨i, e⟩ h')
    rcases lt_trichotomy e'.val t with h' | h' | h'
    · rw [join_of_lt x y (j := ⟨i, e'⟩) h', join_of_lt x y (j := ⟨i, e⟩) (he'.trans h')]
      exact hx.gap i e e' he
    · rw [join_of_eq x y (j := ⟨i, e'⟩) h', join_of_lt x y (j := ⟨i, e⟩) (h' ▸ he')]
      exact lt_min (hx.gap i e e' he) (hxy (h' ▸ he') ▸ hy.gap i e e' he)
    · rw [join_of_gt x y (j := ⟨i, e'⟩) h']
      show _ < ofDual (x _).1 ⊔ ofDual (y _).1
      rcases lt_trichotomy e.val t with h'' | h'' | h''
      · rw [join_of_lt x y (j := ⟨i, e⟩) h'']
        exact lt_max_iff.2 (Or.inl (hx.gap i e e' he))
      · rw [join_of_eq x y (j := ⟨i, e⟩) h'']
        exact max_lt_max (hx.gap i e e' he) (hy.gap i e e' he)
      · rw [join_of_gt x y (j := ⟨i, e⟩) h'']
        exact max_lt_max (hx.gap i e e' he) (hy.gap i e e' he)
  all_goals rcases lt_trichotomy j.2.val t with h' | h' | h'
  · rw [join_of_lt x y h']; exact hx.lo_gt j
  · rw [join_of_eq x y h']; exact lt_min (hx.lo_gt j) (hy.lo_gt j)
  · rw [join_of_gt x y h']; exact lt_max_iff.2 (Or.inl (hx.lo_gt j))
  · rw [join_of_lt x y h']; exact hx.lo_lt_hi j
  · rw [join_of_eq x y h']
    exact lt_of_le_of_lt (min_le_left _ _) ((hx.lo_lt_hi j).trans_le (le_max_left _ _))
  · rw [join_of_gt x y h']; exact max_lt_max (hx.lo_lt_hi j) (hy.lo_lt_hi j)
  · rw [join_of_lt x y h']; exact hx.hi_lt j
  · rw [join_of_eq x y h']; exact max_lt (hx.hi_lt j) (hy.hi_lt j)
  · rw [join_of_gt x y h']; exact max_lt (hx.hi_lt j) (hy.hi_lt j)

theorem Contains.join {j : MultiSimplex n} {ψ : k ⟶ j} {L R : ∀ i, Fin (j i).len → ℝ} {t : ℕ}
    {x y : Ends k} (hx : Contains x ψ L R) (hy : Contains y ψ L R) :
    Contains (BoxGrid.join t x y) ψ L R := fun i e γ h ↦ by
  obtain ⟨hx₁, hx₂⟩ := hx i e γ h
  obtain ⟨hy₁, hy₂⟩ := hy i e γ h
  rcases lt_trichotomy γ.val t with h' | h' | h'
  · rw [join_of_lt x y (j := ⟨i, γ⟩) h']
    exact ⟨hx₁, hx₂⟩
  · rw [join_of_eq x y (j := ⟨i, γ⟩) h']
    exact ⟨min_le_of_left_le hx₁, le_max_of_le_left hx₂⟩
  · rw [join_of_gt x y (j := ⟨i, γ⟩) h']
    exact ⟨max_le hx₁ hy₁, le_max_of_le_left hx₂⟩

/-- The ends of the grids which contain given boxes form a contractible poset, if there are
any. -/
theorem isWeakEquivalence_nerve_containing {j : MultiSimplex n} (ψ : k ⟶ j)
    (L R : ∀ i, Fin (j i).len → ℝ) (hne : ∃ z, IsGrid z ∧ Contains z ψ L R) :
    IsWeakEquivalence (terminal.from (nerve {z : Ends k | IsGrid z ∧ Contains z ψ L R})) := by
  refine Canon.isWeakEquivalence_terminalFrom_nerve_of_splice_of_sup (fun j ↦ j.2.val)
    (N := ∑ i, (k i).len) (fun j ↦ j.2.isLt.trans_le
      (Finset.single_le_sum (f := fun i ↦ (k i).len) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ _))) hne ?_ ?_
  · intro t x hx y hy h
    refine ⟨fun j ↦ if j.2.val < t then x j else y j, ⟨⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun i e e' he ↦ ?_⟩, fun i e γ hγ ↦ ?_⟩, fun j hj ↦ if_pos hj,
      fun j hj ↦ if_neg (not_lt.2 hj)⟩
    · split_ifs <;> [exact hx.1.lo_gt j; exact hy.1.lo_gt j]
    · split_ifs <;> [exact hx.1.lo_lt_hi j; exact hy.1.lo_lt_hi j]
    · split_ifs <;> [exact hx.1.hi_lt j; exact hy.1.hi_lt j]
    · split_ifs with h₁ h₂ h₂
      · exact hx.1.gap i e e' he
      · exact lt_of_le_of_lt (h ⟨i, e⟩ h₁).2 (hy.1.gap i e e' he)
      · exact absurd ((Fin.lt_def.1 he).trans h₂) h₁
      · exact hy.1.gap i e e' he
    · dsimp only
      split_ifs <;> [exact hx.2 i e γ hγ; exact hy.2 i e γ hγ]
  · intro t x hx y hy h
    exact ⟨_, ⟨hx.1.join hy.1 h, hx.2.join hy.2⟩, fun j hj ↦ join_of_lt x y hj,
      fun j hj ↦ join_of_eq x y hj⟩

/-- Grids with every index exist. -/
theorem exists_isGrid (k : MultiSimplex n) : ∃ z : Ends k, IsGrid z := by
  let p : ℝ → (Σ i, Fin (k i).len) → ℝ := fun a j ↦
    (2 * (j.2.val : ℝ) + a) / (2 * (k j.1).len + 2)
  have hj : ∀ j : Σ i, Fin (k i).len, (j.2.val : ℝ) + 1 ≤ (k j.1).len := fun j ↦ by
    exact_mod_cast j.2.isLt
  have hp : ∀ j : Σ i, Fin (k i).len, 0 < 2 * ((k j.1).len : ℝ) + 2 := fun j ↦ by positivity
  refine ⟨(fun j : Σ i, Fin (k i).len ↦ (toDual (p 1 j), p 2 j) : Ends k), fun j ↦ ?_,
    fun j ↦ ?_, fun j ↦ ?_, fun i e e' he ↦ ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (div_nonneg (by positivity) (hp j).le)
  · exact (div_lt_div_iff_of_pos_right (hp j)).2 (by linarith)
  · rw [div_lt_one (hp j)]
    linarith [hj j]
  · refine (div_lt_div_iff_of_pos_right (hp ⟨i, e⟩)).2 ?_
    have : (e.val : ℝ) + 1 ≤ e'.val := by exact_mod_cast Fin.lt_def.1 he
    linarith

variable {b : MultiSimplex n} (X : BoxGrid n) (ψ : b ⟶ X.index)

/-- There is a grid with the coarser index whose boxes contain those of a given grid. -/
theorem exists_isGrid_contains : ∃ z : Ends b, IsGrid z ∧ Contains z ψ X.lo X.hi := by
  classical
  -- the floor and ceiling of the free room at each vertex of the coarser index
  let v : ∀ i, Fin ((b i).len + 1) → ℕ := fun i w ↦ ((ψ i).toOrderHom w).val
  let a : ∀ i, Fin ((b i).len + 1) → ℝ := fun i w ↦
    (Finset.univ.filter fun e : Fin (X.index i).len ↦ e.val < v i w).fold max (-1) (X.hi i)
  let c : ∀ i, Fin ((b i).len + 1) → ℝ := fun i w ↦
    (Finset.univ.filter fun e : Fin (X.index i).len ↦ v i w ≤ e.val).fold min 1 (X.lo i)
  have hmono : ∀ i w w', w ≤ w' → v i w ≤ v i w' := fun i w w' h ↦
    Fin.le_def.1 ((ψ i).toOrderHom.monotone h)
  have hac : ∀ i w, a i w < c i w := fun i w ↦ by
    refine (Finset.fold_max_lt _).2
      ⟨(Finset.lt_fold_min _).2 ⟨by norm_num, fun e' _ ↦ X.lo_gt i e'⟩,
      fun e he ↦ (Finset.lt_fold_min _).2 ⟨X.hi_lt i e, fun e' he' ↦ X.gap i e e' ?_⟩⟩
    exact Fin.lt_def.2 (lt_of_lt_of_le (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2)
  have ha : ∀ i w w', w ≤ w' → a i w ≤ a i w' := fun i w w' h ↦ by
    refine (Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun e he ↦ ?_⟩
    refine (Finset.le_fold_max _).2 (Or.inr ⟨e, ?_, le_rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.trans_le (hmono i w w' h)
  have hc : ∀ i w w', w ≤ w' → c i w ≤ c i w' := fun i w w' h ↦ by
    refine (Finset.le_fold_min _).2 ⟨(Finset.fold_min_le _).2 (Or.inl le_rfl), fun e he ↦ ?_⟩
    refine (Finset.fold_min_le _).2 (Or.inr ⟨e, ?_, le_rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (hmono i w w' h).trans he
  have ha₁ : ∀ i w, -1 ≤ a i w := fun i w ↦ (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hc₁ : ∀ i w, c i w ≤ 1 := fun i w ↦ (Finset.fold_min_le _).2 (Or.inl le_rfl)
  let q : ℝ → ∀ i, Fin ((b i).len + 1) → ℝ := fun s i w ↦ (1 - s) * a i w + s * c i w
  have q_mem : ∀ s, 0 < s → s < 1 → ∀ i w, q s i w ∈ Ioo (a i w) (c i w) := fun s h₀ h₁ i w ↦ by
    constructor <;> simp only [q] <;> nlinarith [hac i w]
  have q_lt : ∀ s s', 0 ≤ s → s ≤ 1 → s < s' → ∀ i w w', w ≤ w' → q s i w < q s' i w' :=
    fun s s' h₀ h₁ h i w w' hw ↦ by
      simp only [q]
      nlinarith [hac i w', ha i w w' hw, hc i w w' hw]
  let den : Fin n → ℝ := fun i ↦ 2 * (b i).len + 2
  let pos : ℝ → (Σ i, Fin (b i).len) → ℝ := fun r j ↦ (2 * (j.2.val : ℝ) + r) / den j.1
  have hden : ∀ i, 0 < den i := fun i ↦ by positivity
  have hpos : ∀ r, 0 < r → r ≤ 2 → ∀ j, 0 < pos r j ∧ pos r j < 1 := fun r h₀ h₂ j ↦ by
    refine ⟨div_pos (by positivity) (hden _), (div_lt_one (hden _)).2 ?_⟩
    have : (j.2.val : ℝ) + 1 ≤ (b j.1).len := by exact_mod_cast j.2.isLt
    simp only [den]
    linarith
  refine ⟨fun j ↦ (toDual (q (pos 1 j) j.1 j.2.castSucc), q (pos 2 j) j.1 j.2.succ),
    ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i e e' he ↦ ?_⟩, fun i e γ h ↦ ⟨?_, ?_⟩⟩
  · exact (ha₁ _ _).trans_lt (q_mem _ (hpos 1 one_pos one_le_two j).1
      (hpos 1 one_pos one_le_two j).2 _ _).1
  · exact q_lt _ _ (hpos 1 one_pos one_le_two j).1.le (hpos 1 one_pos one_le_two j).2.le
      ((div_lt_div_iff_of_pos_right (hden _)).2 (by linarith)) _ _ _ (Fin.castSucc_le_succ _)
  · exact (q_mem _ (hpos 2 two_pos le_rfl j).1 (hpos 2 two_pos le_rfl j).2 _ _).2.trans_le
      (hc₁ _ _)
  · refine q_lt _ _ (hpos 2 two_pos le_rfl ⟨i, e⟩).1.le (hpos 2 two_pos le_rfl ⟨i, e⟩).2.le
      ((div_lt_div_iff_of_pos_right (hden i)).2 ?_) _ _ _
      (Fin.le_def.2 (Nat.succ_le_of_lt he))
    have : (e.val : ℝ) + 1 ≤ e'.val := by exact_mod_cast Fin.lt_def.1 he
    linarith
  · refine (q_mem _ (hpos 1 one_pos one_le_two ⟨i, γ⟩).1 (hpos 1 one_pos one_le_two ⟨i, γ⟩).2
      _ _).2.le.trans ((Finset.fold_min_le _).2 (Or.inr ⟨e, ?_, le_rfl⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.1
  · refine le_trans ?_ (q_mem _ (hpos 2 two_pos le_rfl ⟨i, γ⟩).1 (hpos 2 two_pos le_rfl ⟨i, γ⟩).2
      _ _).1.le
    refine (Finset.le_fold_max _).2 (Or.inr ⟨e, ?_, le_rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.2

/-- Ends of grids of index `k`, as objects of the fibre. -/
def fibreObj (z : Ends k) (hz : IsGrid z) :
    (fibreArrows (toBase n) (op k)).FullSubcategory :=
  ⟨CostructuredArrow.mk (Y := ofEnds z hz) (𝟙 (op k)), rfl, rfl⟩

/-- Larger ends give larger grids. -/
theorem nests_ofEnds {z z' : Ends k} (hz : IsGrid z) (hz' : IsGrid z') (h : z ≤ z') :
    Nests (ofEnds z hz) (ofEnds z' hz') (𝟙 k) := fun i e γ hγ ↦ by
  obtain rfl := Canon.Bordism.CutBoxes.covers_id.1 hγ
  exact ⟨(h ⟨i, γ⟩).1, (h ⟨i, γ⟩).2⟩

/-- A map between grids of one index over the identity orders their ends. -/
theorem le_of_nests {z z' : Ends k} (hz : IsGrid z) (hz' : IsGrid z')
    (h : Nests (ofEnds z hz) (ofEnds z' hz') (𝟙 k)) : z ≤ z' := fun ⟨i, e⟩ ↦
  ⟨(h i e e (Canon.Bordism.CutBoxes.covers_id.2 rfl)).1,
    (h i e e (Canon.Bordism.CutBoxes.covers_id.2 rfl)).2⟩

/-- A map in the fibre lies over the identity. -/
theorem fibre_hom_index {z z' : Ends k} {hz : IsGrid z} {hz' : IsGrid z'}
    (f : fibreObj z hz ⟶ fibreObj z' hz') : f.hom.left.1 = 𝟙 k := by
  have h := congrArg Quiver.Hom.unop (CostructuredArrow.w f.hom)
  exact (Category.id_comp _).symm.trans h

/-- The poset of ends as the fibre. -/
def toFibre (k : MultiSimplex n) :
    {z : Ends k // IsGrid z} ⥤ (fibreArrows (toBase n) (op k)).FullSubcategory where
  obj z := fibreObj z.1 z.2
  map {z z'} f := ObjectProperty.homMk
    (CostructuredArrow.homMk ⟨𝟙 k, nests_ofEnds z.2 z'.2 (leOfHom f)⟩ (Category.comp_id _))
  map_id _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (Subtype.ext (Category.id_comp _).symm))

theorem isEquivalence_toFibre (k : MultiSimplex n) : (toFibre k).IsEquivalence := by
  have : (toFibre k).Faithful := ⟨fun {_ _ f g} _ ↦ Subsingleton.elim f g⟩
  have : (toFibre k).Full := ⟨fun {z z'} f ↦ by
    have h := f.hom.left.2
    rw [show f.hom.left.1 = 𝟙 k from fibre_hom_index f] at h
    exact ⟨homOfLE (le_of_nests z.2 z'.2 h), ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ (Subtype.ext (fibre_hom_index f).symm))⟩⟩
  have : (toFibre k).EssSurj := by
    refine ⟨fun ⟨x, e, he⟩ ↦ ?_⟩
    obtain ⟨Y, ⟨⟨⟩⟩, u⟩ := x
    obtain rfl : Y.index = k := Opposite.op_injective e
    refine ⟨⟨Y.ends, Y.isGrid_ends⟩, ⟨(fibreArrows _ _).isoMk (CostructuredArrow.isoMk
      (Iso.refl Y) ?_)⟩⟩
    show (toBase n).map (𝟙 Y) ≫ u = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact he
  exact { }

/-- The ends which contain given boxes, as grids over the identity under them. -/
def toUnder (x : CostructuredArrow (toBase n) (op k)) :
    {z : Ends k | IsGrid z ∧ Contains z x.hom.unop x.left.lo x.left.hi} ⥤
      StructuredArrow x (toFibre k ⋙ (fibreArrows (toBase n) (op k)).ι) where
  obj z := StructuredArrow.mk (Y := (⟨z.1, z.2.1⟩ : {z : Ends k // IsGrid z}))
    (CostructuredArrow.homMk ⟨x.hom.unop, z.2.2⟩ (Category.comp_id _))
  map {z z'} f := StructuredArrow.homMk (homOfLE (show z.1 ≤ z'.1 from leOfHom f))
    (CostructuredArrow.hom_ext _ _ (Subtype.ext (Category.id_comp _)))
  map_id _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

theorem isEquivalence_toUnder (x : CostructuredArrow (toBase n) (op k)) :
    (toUnder x).IsEquivalence := by
  have : (toUnder x).Faithful := ⟨fun {_ _ f g} _ ↦ Subsingleton.elim f g⟩
  have : (toUnder x).Full := ⟨fun {z z'} f ↦
    ⟨homOfLE (show z.1 ≤ z'.1 from leOfHom f.right),
      StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩⟩
  have : (toUnder x).EssSurj := by
    refine ⟨fun S ↦ ?_⟩
    have hψ : S.hom.left.1 = x.hom.unop :=
      (Category.id_comp _).symm.trans (congrArg Quiver.Hom.unop (CostructuredArrow.w S.hom))
    have hc : Nests x.left (ofEnds S.right.1 S.right.2) x.hom.unop := hψ ▸ S.hom.left.2
    exact ⟨⟨S.right.1, S.right.2, hc⟩, ⟨StructuredArrow.isoMk (Iso.refl _)
      (CostructuredArrow.hom_ext _ _ (Subtype.ext ((Category.id_comp _).trans hψ.symm)))⟩⟩
  exact { }

/-- The fibres are weakly contractible. -/
theorem isWeakEquivalence_fibreArrows (b : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (fibreArrows (toBase n) b).FullSubcategory)) := by
  obtain ⟨k⟩ := b
  let ψ := MultiSimplex.toZero k
  obtain ⟨z, hz⟩ := exists_isGrid k
  have hno : ∀ {z : Ends k}, Contains z ψ (fun _ _ ↦ (0 : ℝ)) fun _ _ ↦ 0 := fun i e ↦ e.elim0
  let e : {z : Ends k | IsGrid z ∧ Contains z ψ (fun _ _ ↦ (0 : ℝ)) fun _ _ ↦ 0} ⥤
      {z : Ends k // IsGrid z} :=
    { obj := fun z ↦ ⟨z.1, z.2.1⟩
      map := fun {z z'} f ↦ homOfLE (show z.1 ≤ z'.1 from leOfHom f) }
  have : e.Faithful := ⟨fun {_ _ f g} _ ↦ Subsingleton.elim f g⟩
  have : e.Full := ⟨fun {z z'} f ↦ ⟨homOfLE (show z.1 ≤ z'.1 from leOfHom f),
    Subsingleton.elim _ _⟩⟩
  have : e.EssSurj := ⟨fun z ↦ ⟨⟨z.1, z.2, hno⟩, ⟨Iso.refl _⟩⟩⟩
  have : e.IsEquivalence := { }
  have := isEquivalence_toFibre k
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (e ⋙ toFibre k).inv
    (isWeakEquivalence_nerve_containing ψ _ _ ⟨z, hz, hno⟩)

/-- The fibres are final among the grids over their points. -/
theorem isWeakEquivalence_fibreArrows_under (b : (MultiSimplex n)ᵒᵖ)
    (x : CostructuredArrow (toBase n) b) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow x (fibreArrows (toBase n) b).ι))) := by
  obtain ⟨k⟩ := b
  have := isEquivalence_toFibre k
  have := isEquivalence_toUnder x
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (toUnder x ⋙ StructuredArrow.pre x (toFibre k) _).inv
    (isWeakEquivalence_nerve_containing _ _ _ (exists_isGrid_contains x.left x.hom.unop))

/-- The arrows over identities. -/
def fibreClass (n : ℕ) : MorphismProperty (BoxGrid n) := fun X Y f ↦
  ∃ h : (toBase n).obj X = (toBase n).obj Y, (toBase n).map f = eqToHom h

/-- In the collage of the projection the arrows to multi-simplices over identities are vertical
data. -/
theorem isVerticalData_toBase (n : ℕ) :
    Canon.NerveSection.IsVerticalData (Canon.FunctorCollage.inclLeft (toBase n))
      (Canon.FunctorCollage.vertical (toBase n) (fibreClass n)) :=
  Canon.NerveSection.isVerticalData_collage (fun _ _ _ h he ↦ ⟨h, he⟩)
    isWeakEquivalence_fibreArrows isWeakEquivalence_fibreArrows_under

end BoxGrid

end FactorizationHomology.Iterated
