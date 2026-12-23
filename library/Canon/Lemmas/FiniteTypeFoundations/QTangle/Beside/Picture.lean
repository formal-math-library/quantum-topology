import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Slab
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Transport
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MorseTransfer

/-!
# The picture of two diagrams side by side

When the pictures of two diagrams stand side by side, that of the first on the left and its levels
above those of the second, the whole is a picture of the diagram of the two side by side.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt`: the picture read at given heights.
* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt.rescale`: rescalings keep it.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.draws`: pictures side by side.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set Kontsevich
open Autonomous.WordCat (Slab)
open TangleB (familyDomain)

namespace QTangleDecomposition

variable {X Y : Type} {a c a' c' a'' c'' : ℕ}

/-- The picture of `D` is read off the projection of `T` at the heights `z`. -/
structure IsPictureAt (D : QTangleDecomposition X) (e : X ≃ Fin a ⊕ Fin c) (T : TangleB a c)
    (z : ℕ → ℝ) : Prop where
  /-- Circles are closed curves. -/
  closed : ∀ x, D.closed x = (e x).isRight
  /-- The heights decrease. -/
  decreasing : ∀ j ∈ Iio D.levels.length, z (j + 1) < z j
  /-- The lowest is inside the box. -/
  bottom_pos : 0 < z D.levels.length
  /-- The highest is inside the box. -/
  top_lt : z 0 < T.height
  /-- Nothing happens above. -/
  above : T.IsWordIn 0 T.width (z 0) T.height [] []
  /-- Nothing happens below. -/
  below : T.IsWordIn 0 T.width 0 (z D.levels.length) [] []
  /-- The windows between read as the levels. -/
  level : ∀ j : Fin D.levels.length,
    T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (levelSlab D.levels[j]).toList
  /-- The heights read as the cuts. -/
  cut : ∀ j : Fin (D.levels.length + 1),
    T.IsLevelWord 0 T.width (z j) (((QTangle.dirs D.top D.levels).getD j []).map not) ∧
      ∀ x i, ((j : ℕ), i) ∈ D.walk x →
        ∃ t ∈ familyDomain (e x), (T.comp (e x) t).2.2 = z j ∧
          {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < (T.comp (e x) t).1}.ncard = i

/-- A drawn diagram is a picture read at some heights. -/
theorem Draws.exists_isPictureAt {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c} {T : TangleB a c}
    (h : D.Draws e T) : ∃ z, D.IsPictureAt e T z := by
  obtain ⟨h1, z, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨z, h1, h2, h3, h4, h5, h6, h7, h8⟩

namespace IsPictureAt

variable {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c} {T : TangleB a c} {z : ℕ → ℝ}
  (h : D.IsPictureAt e T z)
include h

/-- A picture read at some heights is a drawn diagram. -/
theorem draws : D.Draws e T :=
  ⟨h.closed, z, h.decreasing, h.bottom_pos, h.top_lt, h.above, h.below, h.level, h.cut⟩

theorem le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.levels.length) : z j ≤ z i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (h.decreasing (i + k) (show i + k < D.levels.length by omega)).le.trans
      (ih (Nat.le_add_right _ _) (by omega))

theorem mem_Ioo {j : ℕ} (hj : j ≤ D.levels.length) : z j ∈ Ioo 0 T.height :=
  ⟨h.bottom_pos.trans_le (h.le_of_le hj le_rfl), (h.le_of_le (Nat.zero_le j) hj).trans_lt h.top_lt⟩

/-- A rescaled picture is a picture. -/
theorem rescale {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    D.IsPictureAt e (T.rescale f g hf hg hf0 hg0) (g ∘ z) := by
  have word : ∀ {z₀ z₁ : ℝ} {w}, T.IsWordIn 0 T.width z₀ z₁ [] w →
      (T.rescale f g hf hg hf0 hg0).IsWordIn 0 (f T.width) (g z₀) (g z₁) [] w := fun hw =>
    TangleB.IsWordIn.of_isLevelMap (X := fun _ => f) hw hg.strictMono hg.surjective
      (fun z _ => T.isLevelMap_rescale hf hg hf0 hg0 z) (fun _ _ => hf0) (fun _ _ => rfl)
      (fun _ _ _ _ _ _ ht => ht.rescale hf hg hf0 hg0)
  refine ⟨h.closed, fun j hj => hg.strictMono (h.decreasing j hj), ?_,
    hg.strictMono h.top_lt, word h.above, ?_, fun j => word (h.level j), fun j => ?_⟩
  · show (0 : ℝ) < g (z _)
    rw [← hg0]; exact hg.strictMono h.bottom_pos
  · have := word h.below
    rwa [hg0] at this
  · obtain ⟨hl, hw⟩ := h.cut j
    refine ⟨?_, fun x i hx => ?_⟩
    · have := (T.isLevelMap_rescale hf hg hf0 hg0 (z j)).isLevelWord hl
      rwa [hf0] at this
    · obtain ⟨t, ht, he, hn⟩ := hw x i hx
      refine ⟨t, ht, ?_, ?_⟩
      · rw [TangleB.rescale_comp]
        exact congrArg g he
      · rw [← hn, TangleB.rescale_comp, ← Set.ncard_image_of_injective
          {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < (T.comp (e x) t).1}
          (f := fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, g q.2.2))
          (fun p q hpq => by
            simp only [Prod.mk.injEq] at hpq
            exact Prod.ext (hf.strictMono.injective hpq.1)
              (Prod.ext hpq.2.1 (hg.strictMono.injective hpq.2.2)))]
        congr 1
        ext q
        simp only [TangleB.mem_carrier_iff_comp, mem_ofPred_eq, mem_image, TangleB.rescale_comp]
        constructor
        · rintro ⟨⟨κ, s, hs, rfl⟩, h1, h2⟩
          exact ⟨_, ⟨⟨κ, s, hs, rfl⟩, hg.strictMono.injective h1, hf.strictMono.lt_iff_lt.1 h2⟩,
            rfl⟩
        · rintro ⟨_, ⟨⟨κ, s, hs, rfl⟩, h1, h2⟩, rfl⟩
          exact ⟨⟨κ, s, hs, rfl⟩, congrArg g h1, hf.strictMono h2⟩

end IsPictureAt

/-- The successor of a point of a component lies on it. -/
theorem mem_walk_of_next? (D : QTangleDecomposition X) {x : X} {s s' : ℕ × ℕ} (hs : s ∈ D.walk x)
    (h : QTangle.next? D.top D.levels s = some s') : s' ∈ D.walk x := by
  have hm : some s' ∈ (D.walk x).map (QTangle.next? D.top D.levels) := h ▸ List.mem_map_of_mem hs
  cases hc : D.closed x with
  | true =>
    rw [D.walk_circle x hc] at hm
    simpa using hm
  | false =>
    rw [(D.walk_arc x hc).2] at hm
    obtain ⟨u, hu, he⟩ := List.mem_map.1 ((List.mem_append.1 hm).resolve_right (by simp))
    obtain rfl := Option.some.inj he
    exact List.mem_of_mem_tail hu

variable {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X} {B : QTangleDecomposition Y}

/-- Two neighbouring points one of which follows the other are on one component. -/
theorem mem_walk_iff_of_next? {W : Type} (C : QTangleDecomposition W) {w : W} {s s' : ℕ × ℕ}
    (hs : s ∈ QTangle.points C.top C.levels) (h : QTangle.next? C.top C.levels s = some s') :
    s ∈ C.walk w ↔ s' ∈ C.walk w := by
  refine ⟨fun hw => C.mem_walk_of_next? hw h, fun hw => ?_⟩
  obtain ⟨v, hv, -⟩ := C.covers s hs
  have hv' := C.mem_walk_of_next? hv h
  rwa [(C.covers s' ((C.walk_nodup v).2 s' hv')).unique hw hv']

/-- The component of a point on the left. -/
theorem IsBeside.mem_walk_inl (hD : D.IsBeside A B) {x : X} {j i : ℕ}
    (hj : j ≤ A.levels.length + B.levels.length) (h : (min j A.levels.length, i) ∈ A.walk x) :
    (j, i) ∈ D.walk (.inl x) := by
  rcases le_total j A.levels.length with hle | hle
  · rw [Nat.min_eq_left hle] at h
    exact (hD.walk_left x).subset h
  · rw [Nat.min_eq_right hle] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hi := bottom_lt A h
    induction k with
    | zero => exact (hD.walk_left x).subset h
    | succ k ih =>
      have hm := ih (by omega) (by omega)
      have key := next?_besideLevels_below A B hi (show k < B.levels.length by omega)
      rw [← hD.top, ← hD.levels] at key
      have hp : (A.levels.length + k + 1, i) ∈ QTangle.points D.top D.levels := by
        rw [hD.top, hD.levels, mem_points_besideLevels]
        refine ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
        · rw [offset_of_ge A (by omega)]; exact hi
        · rw [Nat.min_eq_right (by omega)]; exact (A.walk_nodup x).2 _ h
      cases hu : A.isUp (A.levels.length, i) with
      | false =>
        exact (D.mem_walk_iff_of_next? ((D.walk_nodup _).2 _ hm) (key.1 hu)).1 hm
      | true => exact (D.mem_walk_iff_of_next? hp (key.2 hu)).2 hm

/-- The component of a point on the right. -/
theorem IsBeside.mem_walk_inr (hD : D.IsBeside A B) {y : Y} {j i : ℕ}
    (hj : j ≤ A.levels.length + B.levels.length) (h : (j - A.levels.length, i) ∈ B.walk y) :
    (j, A.offset j + i) ∈ D.walk (.inr y) := by
  rcases le_total A.levels.length j with hle | hle
  · have := (hD.walk_right y).subset (List.mem_map_of_mem (f := besideShift A) h)
    rwa [besideShift_eq, Nat.add_sub_cancel' hle] at this
  · rw [Nat.sub_eq_zero_of_le hle] at h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hi := top_lt B h
    induction k generalizing j with
    | zero =>
      have := (hD.walk_right y).subset (List.mem_map_of_mem (f := besideShift A) h)
      rw [besideShift_eq] at this
      obtain rfl : A.levels.length = j := by omega
      simpa using this
    | succ k ih =>
      have hm := ih (j := j + 1) (hk := by omega) (by omega) (by omega)
      have key := next?_besideLevels_above A B hi (show j < A.levels.length by omega)
      rw [← hD.top, ← hD.levels] at key
      have hp : (j, A.offset j + i) ∈ QTangle.points D.top D.levels := by
        rw [hD.top, hD.levels, mem_points_besideLevels]
        refine ⟨hj, Or.inr ⟨Nat.le_add_right _ _, ?_⟩⟩
        rw [Nat.sub_eq_zero_of_le hle, Nat.add_sub_cancel_left]
        exact (B.walk_nodup y).2 _ h
      cases hu : B.isUp (0, i) with
      | false => exact (D.mem_walk_iff_of_next? hp (key.1 hu)).2 hm
      | true => exact (D.mem_walk_iff_of_next? ((D.walk_nodup _).2 _ hm) (key.2 hu)).1 hm

/-- The points of a component of two diagrams side by side. -/
theorem IsBeside.exists_of_mem_walk (hD : D.IsBeside A B) {w : X ⊕ Y} {j i : ℕ}
    (h : (j, i) ∈ D.walk w) :
    (∃ x, w = .inl x ∧ i < A.offset j ∧ (min j A.levels.length, i) ∈ A.walk x) ∨
      ∃ y k, w = .inr y ∧ i = A.offset j + k ∧ (j - A.levels.length, k) ∈ B.walk y := by
  have hp := (D.walk_nodup w).2 _ h
  have hp' := hp
  rw [hD.top, hD.levels, mem_points_besideLevels] at hp'
  obtain ⟨hj, ⟨hi, hA⟩ | ⟨hi, hB⟩⟩ := hp'
  · obtain ⟨x, hx, -⟩ := A.covers _ hA
    exact Or.inl ⟨x, (D.covers _ hp).unique h (hD.mem_walk_inl hj hx), hi, hx⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    simp only at hk hj hB
    rw [hk, Nat.add_sub_cancel_left] at hB
    obtain ⟨y, hy, -⟩ := B.covers _ hB
    subst hk
    exact Or.inr ⟨y, k, (D.covers _ hp).unique h (hD.mem_walk_inr hj hy), rfl, hy⟩

/-- An empty window stays empty inside. -/
theorem isWordIn_nil_mono {T : TangleB a c} {x₀ x₁ z₀ z₁ y₀ y₁ : ℝ}
    (h : T.IsWordIn x₀ x₁ z₀ z₁ [] []) (h0 : z₀ ≤ y₀) (h1 : y₁ ≤ z₁) :
    T.IsWordIn x₀ x₁ y₀ y₁ [] [] := by
  obtain ⟨zs, ws, -, -, hf, hw, ho⟩ := h
  have hz : zs = [] := by
    rcases hf with _ | ⟨hi, -⟩
    · rfl
    · obtain ⟨s, -, rfl⟩ := TangleB.isItemAt_nil_iff.1 hi
      simp at hw
  subst hz
  exact ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil, rfl,
    fun z hz _ => ho z ⟨h0.trans hz.1, hz.2.trans h1⟩ List.not_mem_nil⟩

/-- The points of a regular level are as many as the letters of its word. -/
theorem ncard_levelPoints {T : TangleB a c} {z : ℝ} {l : List Bool}
    (h : T.IsLevelWord 0 T.width z l) : {q ∈ T.carrier | q.2.2 = z}.ncard = l.length := by
  rw [← h.2.ncard_levelJets, ← ncard_carrier_left T T.width z]
  congr 1
  ext q
  refine ⟨fun hq => ⟨hq.1, hq.2, ?_⟩, fun hq => ⟨hq.1, hq.2.1⟩⟩
  obtain ⟨j, hj, rfl⟩ : q ∈ Prod.fst '' T.jets := T.carrier_eq_image_jets ▸ hq.1
  exact (T.fst_mem_Ioo_of_mem_jets hj).2

/-- The carrier of a tensor product is that of the left factor and that of the right one moved. -/
theorem carrier_tensor {TA : TangleB a c} {TB : TangleB a' c'} {T : TangleB a'' c''}
    (hT : TA.IsTensor TB T) :
    T.carrier = TA.carrier ∪ (fun q => q + (TA.width, 0, 0)) '' TB.carrier := by
  ext q
  have key : ∀ {a c} (S : TangleB a c) (p : ℝ × ℝ × ℝ),
      p ∈ S.carrier ↔ ∃ v, (p, v) ∈ S.orientedCarrier := fun S p => by
    rw [TangleB.carrier_eq_image_jets]
    constructor
    · rintro ⟨⟨p, v⟩, hj, rfl⟩
      exact ⟨v, S.jets_subset_orientedCarrier hj⟩
    · rintro ⟨v, hv⟩
      obtain ⟨u, hu, -⟩ := S.exists_mem_jets_of_mem_orientedCarrier hv
      exact ⟨_, hu, rfl⟩
  simp only [mem_union, mem_image, key, hT.2.2.2]
  constructor
  · rintro ⟨v, h | ⟨⟨p, w⟩, h, e⟩⟩
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr ⟨p, ⟨w, h⟩, congrArg Prod.fst e⟩
  · rintro (⟨v, h⟩ | ⟨p, ⟨v, h⟩, rfl⟩)
    · exact ⟨v, Or.inl h⟩
    · exact ⟨v, Or.inr ⟨(p, v), h, rfl⟩⟩

section Tensor

variable {TA : TangleB a c} {TB : TangleB a' c'} {T : TangleB a'' c''} {eA : X ≃ Fin a ⊕ Fin c}
  {eB : Y ≃ Fin a' ⊕ Fin c'} {zA zB : ℕ → ℝ}

theorem isWordIn_tensor_left (hT : TA.IsTensor TB T) {z₀ z₁ : ℝ} {w}
    (h : TA.IsWordIn 0 TA.width z₀ z₁ [] w) (h0 : 0 ≤ z₀) (h1 : z₁ ≤ TA.height) :
    T.IsWordIn 0 TA.width z₀ z₁ [] w := by
  have := TangleB.IsWordIn.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) h
    TA.width_pos.le h0 h1 fun p v _ hp _ _ => by
      rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
      exact (hT.mem_orientedCarrier_iff_of_le hp).symm
  simpa only [add_zero] using this

theorem isWordIn_tensor_right (hT : TA.IsTensor TB T) {z₀ z₁ : ℝ} {w}
    (h : TB.IsWordIn 0 TB.width z₀ z₁ [] w) (h0 : 0 ≤ z₀) (h1 : z₁ ≤ TB.height) :
    T.IsWordIn TA.width T.width z₀ z₁ [] w := by
  have := TangleB.IsWordIn.of_orientedCarrier_window (S := T) (dx := TA.width) (dz := 0) h
    TB.width_pos.le h0 h1 fun p v hp _ _ _ => (hT.add_mem_orientedCarrier_iff hp).symm
  simpa only [zero_add, add_zero, hT.width_eq, add_comm TB.width] using this

theorem isLevelWord_tensor_left (hT : TA.IsTensor TB T) {z : ℝ} {l}
    (h : TA.IsLevelWord 0 TA.width z l) : T.IsLevelWord 0 TA.width z l := by
  have := h.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) TA.width_pos.le
    fun p v _ hp _ => by
      rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
      exact (hT.mem_orientedCarrier_iff_of_le hp).symm
  simpa only [add_zero] using this

theorem isLevelWord_tensor_right (hT : TA.IsTensor TB T) {z : ℝ} {l}
    (h : TB.IsLevelWord 0 TB.width z l) : T.IsLevelWord TA.width T.width z l := by
  have := h.of_orientedCarrier_window (S := T) (dx := TA.width) (dz := 0) TB.width_pos.le
    fun p v hp _ _ => (hT.add_mem_orientedCarrier_iff hp).symm
  simpa only [zero_add, add_zero, hT.width_eq, add_comm TB.width] using this

/-- **Pictures side by side draw the diagrams side by side.** -/
theorem IsBeside.draws (hD : D.IsBeside A B) (hA : A.IsPictureAt eA TA zA)
    (hB : B.IsPictureAt eB TB zB) (hsep : zB 0 < zA A.levels.length) (hT : TA.IsTensor TB T)
    {e : X ⊕ Y ≃ Fin a'' ⊕ Fin c''} (hcl : ∀ w, D.closed w = (e w).isRight)
    (hl : ∀ x, T.comp (e (.inl x)) = TA.comp (eA x))
    (hr : ∀ y, T.comp (e (.inr y)) = fun t => TB.comp (eB y) t + (TA.width, 0, 0)) :
    D.Draws e T := by
  have hw : TA.width < T.width := by rw [hT.width_eq]; linarith [TB.width_pos]
  have hhA : T.height = TA.height := hT.height_left
  have hhB : T.height = TB.height := hT.height_left.trans hT.height_eq
  set n := A.levels.length with hn
  set m := B.levels.length
  set z : ℕ → ℝ := fun j => if j ≤ n then zA j else zB (j - n)
  have hzA : ∀ j, j ≤ n → z j = zA j := fun j hj => if_pos hj
  have hzB : ∀ j, n < j → z j = zB (j - n) := fun j hj => if_neg hj.not_ge
  have hlen : D.levels.length = n + m := hD.length_levels
  -- the strands that run straight past the other part
  have dirA : (QTangle.dirs A.top A.levels).getD n [] = Level.signList A.bottom := by
    simp only [hn, QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_cuts_length, Option.map_some, Option.getD_some]
  have dirB : (QTangle.dirs B.top B.levels).getD 0 [] = Level.signList B.top := rfl
  obtain ⟨lB, hlB⟩ := hB.above.exists_levelWord hB.top_lt.le
    (hB.mem_Ioo (Nat.zero_le _)).1.le le_rfl
  obtain rfl : lB = (Level.signList B.top).map not := by
    have := (hB.cut ⟨0, Nat.succ_pos _⟩).1
    rw [dirB] at this
    exact (hlB _ (left_mem_Icc.2 hB.top_lt.le)).unique this
  obtain ⟨lA, hlA⟩ := hA.below.exists_levelWord hA.bottom_pos.le le_rfl
    (hA.mem_Ioo le_rfl).2.le
  obtain rfl : lA = (Level.signList A.bottom).map not := by
    have := (hA.cut ⟨n, Nat.lt_succ_self _⟩).1
    rw [dirA] at this
    exact (hlA _ (right_mem_Icc.2 hA.bottom_pos.le)).unique this
  -- the two sides of a level
  have sideA : ∀ {j}, j ≤ n + m → TA.IsLevelWord 0 TA.width (z j)
      (((QTangle.dirs A.top A.levels).getD (min j n) []).map not) := by
    intro j hj
    rcases le_or_gt j n with h | h
    · rw [hzA j h, Nat.min_eq_left h]
      exact (hA.cut ⟨j, Nat.lt_succ_of_le h⟩).1
    · rw [hzB j h, Nat.min_eq_right h.le, dirA]
      exact hlA _ ⟨(hB.mem_Ioo (j := j - n) (by omega)).1.le,
        (hB.le_of_le (Nat.zero_le _) (by omega)).trans hsep.le⟩
  have sideB : ∀ {j}, j ≤ n + m → TB.IsLevelWord 0 TB.width (z j)
      (((QTangle.dirs B.top B.levels).getD (j - n) []).map not) := by
    intro j hj
    rcases le_or_gt j n with h | h
    · rw [hzA j h, Nat.sub_eq_zero_of_le h, dirB]
      refine hlB _ ⟨hsep.le.trans (hA.le_of_le h le_rfl), ?_⟩
      rw [← hhB, hhA]; exact (hA.mem_Ioo h).2.le
    · rw [hzB j h]
      exact (hB.cut ⟨j - n, by omega⟩).1
  have whole : ∀ {z₀ z₁ : ℝ} {w} {l}, T.IsWordIn 0 TA.width z₀ z₁ [] w →
      T.IsWordIn TA.width T.width z₀ z₁ [] [] → T.IsLevelWord TA.width T.width z₀ l →
      z₀ ≤ z₁ → 0 ≤ z₀ → z₁ ≤ T.height →
      T.IsWordIn 0 T.width z₀ z₁ [] (w.map (Slab.addRight l)) := fun h1 h2 h3 =>
    h1.addRight h2 h3 TA.width_pos hw
  have hA0 := hA.mem_Ioo (Nat.zero_le A.levels.length)
  have hBm := hB.mem_Ioo (le_refl B.levels.length)
  have z0 : z 0 = zA 0 := hzA 0 (Nat.zero_le _)
  have htop : zA n ≤ zA 0 := hA.le_of_le (Nat.zero_le _) le_rfl
  have hBgap : TB.IsWordIn 0 TB.width (zB 0) T.height [] [] := hhB ▸ hB.above
  have hzm : ∀ {k}, k ≤ m → zB k ≤ zB 0 := fun hk => hB.le_of_le (Nat.zero_le _) hk
  refine ⟨hcl, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [mem_Iio, hlen] at hj
    rcases lt_trichotomy j n with h | rfl | h
    · rw [hzA j h.le, hzA _ h]; exact hA.decreasing j h
    · rw [hzA _ le_rfl, hzB _ (Nat.lt_succ_self _)]
      exact (hzm (by omega)).trans_lt hsep
    · rw [hzB j h, hzB _ (h.trans (Nat.lt_succ_self _)), show j + 1 - n = j - n + 1 by omega]
      exact hB.decreasing _ (show j - n < B.levels.length by omega)
  · rw [hlen]
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.add_zero, hzA n le_rfl]; exact hA.bottom_pos
    · rw [hzB _ (by omega), Nat.add_sub_cancel_left]; exact hB.bottom_pos
  · rw [z0, hhA]; exact hA.top_lt
  · -- above
    have w1 : T.IsWordIn 0 TA.width (z 0) T.height [] [] := by
      rw [z0, hhA]
      exact isWordIn_tensor_left hT hA.above hA0.1.le le_rfl
    have w2 : T.IsWordIn TA.width T.width (z 0) T.height [] [] := by
      rw [z0]
      exact isWordIn_tensor_right hT (isWordIn_nil_mono hBgap (hsep.le.trans htop) le_rfl)
        hA0.1.le hhB.le
    exact whole w1 w2 (isLevelWord_tensor_right hT (sideB (Nat.zero_le _)))
      (by rw [z0, hhA]; exact hA.top_lt.le) (z0 ▸ hA0.1.le) le_rfl
  · -- below
    rw [hlen]
    have hz : z (n + m) ≤ zA n ∧ z (n + m) < T.height ∧ 0 < z (n + m) ∧
        TB.IsWordIn 0 TB.width 0 (z (n + m)) [] [] := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.add_zero, hzA n le_rfl]
        refine ⟨le_rfl, hhA ▸ (hA.mem_Ioo le_rfl).2, hA.bottom_pos, ?_⟩
        have hbel := hB.below
        rw [show B.levels.length = 0 from h] at hbel
        exact hbel.append (hB.mem_Ioo (Nat.zero_le _)).1.le hsep.le
          (isWordIn_nil_mono hBgap le_rfl (hhA ▸ (hA.mem_Ioo le_rfl).2.le))
      · rw [hzB _ (by omega), Nat.add_sub_cancel_left]
        exact ⟨(hzm le_rfl).trans hsep.le, hhB ▸ hBm.2, hB.bottom_pos, hB.below⟩
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have w1 : T.IsWordIn 0 TA.width 0 (z (n + m)) [] [] :=
      isWordIn_tensor_left hT (isWordIn_nil_mono hA.below le_rfl h1) le_rfl (hhA ▸ h2.le)
    have w2 := isWordIn_tensor_right hT h4 le_rfl (hhB ▸ h2.le)
    obtain ⟨l, hl0⟩ := w2.exists_levelWord h3.le le_rfl h2.le
    exact whole w1 w2 (hl0 0 (left_mem_Icc.2 h3.le)) h3.le le_rfl h2.le
  · -- the levels
    intro j
    have hj : (j : ℕ) < n + m := hlen ▸ j.2
    have hdl : D.levels[j] =
        (besideLevels A B)[(j : ℕ)]'(by rw [length_besideLevels]; exact hj) := by
      simp [hD.levels]
    rw [hdl]
    rcases Nat.lt_or_ge j n with h | h
    · have e : (besideLevels A B)[(j : ℕ)]'(by rw [length_besideLevels]; exact hj) =
          (A.levels[(j : ℕ)]).onRight B.top := by
        simp only [besideLevels]
        rw [List.getElem_append_left (by simpa using h)]
        simp
      rw [e, hzA j h.le, hzA _ h]
      obtain ⟨st, sb, sp⟩ := Level.onRight_spec B.top A.levels[(j : ℕ)]
      have hj0 := hA.mem_Ioo (show (j : ℕ) ≤ n from h.le)
      have hj1 := hA.mem_Ioo (show (j : ℕ) + 1 ≤ n from h)
      have hlv := whole (isWordIn_tensor_left hT (hA.level ⟨j, h⟩) hj1.1.le hj0.2.le)
        (isWordIn_tensor_right hT (isWordIn_nil_mono hBgap
          (hsep.le.trans (hA.le_of_le h le_rfl)) (hhA ▸ hj0.2.le)) hj1.1.le
          (by rw [← hhB, hhA]; exact hj0.2.le))
        (isLevelWord_tensor_right hT (hzA _ h ▸ sideB (j := j + 1) (by omega)))
        (hA.decreasing j h).le hj1.1.le (hhA ▸ hj0.2.le)
      rw [levelSlab_of_isPadding (l := A.levels[(j : ℕ)]) (L := []) (R := Level.signList B.top)
        (by rw [st, Level.signList_mul, List.nil_append])
        (by rw [sb, Level.signList_mul, List.nil_append]) (by simpa using sp)]
      rw [Nat.sub_eq_zero_of_le (show (j : ℕ) + 1 ≤ n from h), dirB] at hlv
      simpa [Slab.addLeft] using hlv
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have hk' : k < m := by omega
      have e : (besideLevels A B)[(j : ℕ)]'(by rw [length_besideLevels]; exact hj) =
          (B.levels[k]).onLeft A.bottom := by
        simp [besideLevels, List.getElem_append_right, hk, n, m]
      rw [e, hzB _ (by omega : n < j + 1), show (j : ℕ) + 1 - n = k + 1 by omega]
      obtain ⟨st, sb, sp⟩ := Level.onLeft_spec A.bottom B.levels[k]
      have hk1 := hB.mem_Ioo (show k + 1 ≤ m from hk')
      have hzj : zB (k + 1) ≤ z j ∧ z j ≤ zA n ∧
          TB.IsWordIn 0 TB.width (zB (k + 1)) (z j) [] (levelSlab B.levels[k]).toList := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          simp only [hk, Nat.add_zero]
          rw [hzA _ le_rfl]
          refine ⟨(hzm hk').trans hsep.le, le_rfl, ?_⟩
          have := (hB.level ⟨0, hk'⟩).append (hB.decreasing 0 hk').le hsep.le
            (isWordIn_nil_mono hBgap le_rfl (hhA ▸ (hA.mem_Ioo le_rfl).2.le))
          simpa using this
        · rw [hk, hzB _ (by omega), show n + k - n = k by omega]
          exact ⟨(hB.decreasing k hk').le, (hzm hk'.le).trans hsep.le, hB.level ⟨k, hk'⟩⟩
      obtain ⟨hz1, hz2, hzw⟩ := hzj
      have hjH : z j ≤ T.height := hz2.trans (hhA ▸ (hA.mem_Ioo le_rfl).2.le)
      have w1 : T.IsWordIn 0 TA.width (zB (k + 1)) (z j) [] [] :=
        isWordIn_tensor_left hT (isWordIn_nil_mono hA.below hk1.1.le hz2) hk1.1.le
          (hhA ▸ hjH)
      have w2 := isWordIn_tensor_right hT hzw hk1.1.le (hhB ▸ hjH)
      have hl1 := isLevelWord_tensor_left hT
        (hlA _ ⟨hk1.1.le, (hzm hk').trans hsep.le⟩)
      have hlv := w2.addLeft w1 hl1 TA.width_pos hw hz1 hk1.1.le hjH
      rw [levelSlab_of_isPadding (l := B.levels[k]) (L := Level.signList A.bottom) (R := [])
        (by rw [st, Level.signList_mul, List.append_nil])
        (by rw [sb, Level.signList_mul, List.append_nil]) (by simpa using sp)]
      simpa [Slab.addRight] using hlv
  · -- the cuts
    intro j
    have hj : (j : ℕ) ≤ n + m := hlen ▸ Nat.lt_succ_iff.1 j.2
    refine ⟨?_, fun w i hwi => ?_⟩
    · have e : (QTangle.dirs D.top D.levels).getD j [] =
          (QTangle.dirs (A.top * B.top) (besideLevels A B)).getD j [] := by
        rw [hD.top]
        exact congrArg (fun l => (QTangle.dirs (A.top * B.top) l).getD (j : ℕ) []) hD.levels
      rw [e, dirs_besideLevels A B hj, List.map_append]
      exact (isLevelWord_tensor_left hT (sideA hj)).append (isLevelWord_tensor_right hT (sideB hj))
        TA.width_pos hw
    rcases hD.exists_of_mem_walk hwi with ⟨x, rfl, hi, hx⟩ | ⟨y, k, rfl, rfl, hy⟩
    · obtain ⟨t, ht, he, hc⟩ : ∃ t ∈ familyDomain (eA x), (TA.comp (eA x) t).2.2 = z j ∧
          {q ∈ TA.carrier | q.2.2 = z j ∧ q.1 < (TA.comp (eA x) t).1}.ncard = i := by
        obtain ⟨t, ht, he, hc⟩ := (hA.cut ⟨min j n, by omega⟩).2 x i hx
        rcases le_or_gt (j : ℕ) n with h | h
        · simp only [Nat.min_eq_left h] at he hc
          exact ⟨t, ht, by rw [hzA _ h, he], by rw [hzA _ h]; exact hc⟩
        · simp only [Nat.min_eq_right h.le] at he hc
          have hzj : z j ≤ zA n := by
            rw [hzB _ h]; exact (hzm (by omega)).trans hsep.le
          have hzj0 : 0 ≤ z j := by
            rw [hzB _ h]; exact (hB.mem_Ioo (by omega)).1.le
          exact exists_param_of_regular le_rfl (hA.mem_Ioo le_rfl).2.le hlA
            (right_mem_Icc.2 hA.bottom_pos.le) ⟨hzj0, hzj⟩ ht he hc
      have hd : ∀ {κ : Fin a ⊕ Fin c} {μ : Fin a'' ⊕ Fin c''}, κ.isRight = μ.isRight →
          t ∈ familyDomain κ → t ∈ familyDomain μ := by
        rintro (κ | κ) (μ | μ) h' h <;> first | exact h | simp at h'
      refine ⟨t, hd (by rw [← hA.closed, ← hcl, hD.closed]; rfl) ht, by rw [hl]; exact he, ?_⟩
      rw [hl, ← hc]
      congr 1
      ext q
      rw [mem_ofPred_eq, mem_ofPred_eq, carrier_tensor hT]
      refine ⟨?_, fun h' => ⟨Or.inl h'.1, h'.2⟩⟩
      rintro ⟨h' | ⟨p, hp, rfl⟩, h1, h2⟩
      · exact ⟨h', h1, h2⟩
      · have h3 : (TA.comp (eA x) t).1 < TA.width :=
          (TA.fst_mem_Ioo_of_mem_jets (TA.comp_mem_jets _ ht)).2
        have h4 : p.1 + TA.width < (TA.comp (eA x) t).1 := h2
        obtain ⟨jp, hjp, rfl⟩ : p ∈ Prod.fst '' TB.jets := TB.carrier_eq_image_jets ▸ hp
        linarith [(TB.fst_mem_Ioo_of_mem_jets hjp).1]
    · obtain ⟨t, ht, he, hc⟩ : ∃ t ∈ familyDomain (eB y), (TB.comp (eB y) t).2.2 = z j ∧
          {q ∈ TB.carrier | q.2.2 = z j ∧ q.1 < (TB.comp (eB y) t).1}.ncard = k := by
        obtain ⟨t, ht, he, hc⟩ := (hB.cut ⟨(j : ℕ) - n, by omega⟩).2 y k hy
        rcases le_or_gt (j : ℕ) n with h | h
        · simp only [Nat.sub_eq_zero_of_le h] at he hc
          refine exists_param_of_regular (hB.mem_Ioo (Nat.zero_le _)).1.le le_rfl hlB
            (left_mem_Icc.2 hB.top_lt.le) ⟨?_, ?_⟩ ht he hc
          · rw [hzA _ h]; exact hsep.le.trans (hA.le_of_le h le_rfl)
          · rw [hzA _ h, ← hhB, hhA]; exact (hA.mem_Ioo h).2.le
        · exact ⟨t, ht, by rw [hzB _ h]; exact he, by rw [hzB _ h]; exact hc⟩
      have hd : ∀ {κ : Fin a' ⊕ Fin c'} {μ : Fin a'' ⊕ Fin c''}, κ.isRight = μ.isRight →
          t ∈ familyDomain κ → t ∈ familyDomain μ := by
        rintro (κ | κ) (μ | μ) h' h <;> first | exact h | simp at h'
      refine ⟨t, hd (by rw [← hB.closed, ← hcl, hD.closed]; rfl) ht, ?_, ?_⟩
      · rw [hr]; simpa using he
      set P := (TB.comp (eB y) t).1
      have hP : 0 < P := (TB.fst_mem_Ioo_of_mem_jets (TB.comp_mem_jets _ ht)).1
      have hsplit : {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < (T.comp (e (.inr y)) t).1} =
          {q ∈ TA.carrier | q.2.2 = z j} ∪ (fun q => q + (TA.width, 0, 0)) ''
            {q ∈ TB.carrier | q.2.2 = z j ∧ q.1 < P} := by
        ext q
        simp only [hr, carrier_tensor hT, mem_ofPred_eq, mem_union, mem_image, Prod.fst_add]
        constructor
        · rintro ⟨h' | ⟨p, hp, rfl⟩, h1, h2⟩
          · exact Or.inl ⟨h', h1⟩
          · exact Or.inr ⟨p, ⟨hp, by simpa using h1, by simpa using h2⟩, rfl⟩
        · rintro (⟨h', h1⟩ | ⟨p, ⟨hp, h1, h2⟩, rfl⟩)
          · obtain ⟨jp, hjp, rfl⟩ : q ∈ Prod.fst '' TA.jets := TA.carrier_eq_image_jets ▸ h'
            exact ⟨Or.inl h', h1, by linarith [(TA.fst_mem_Ioo_of_mem_jets hjp).2]⟩
          · exact ⟨Or.inr ⟨p, hp, rfl⟩, by simpa using h1, by simpa using h2⟩
      have hfin : ∀ {a c} (S : TangleB a c) {z : ℝ} {l}, S.IsLevelWord 0 S.width z l →
          {q ∈ S.carrier | q.2.2 = z}.Finite := fun S z l h' => by
        refine ((h'.2.finite_levelJets).image Prod.fst).subset fun q hq => ?_
        obtain ⟨jp, hjp, rfl⟩ : q ∈ Prod.fst '' S.jets := S.carrier_eq_image_jets ▸ hq.1
        exact ⟨jp, ⟨hjp, hq.2, S.fst_mem_Ioo_of_mem_jets hjp⟩, rfl⟩
      rw [hsplit, ncard_union_eq ?_ (hfin TA (sideA hj))
          (((hfin TB (sideB hj)).subset fun q hq => ⟨hq.1, hq.2.1⟩).image _),
        ncard_image_of_injective _ (add_left_injective _), hc, ncard_levelPoints (sideA hj),
        List.length_map]
      · rfl
      · refine disjoint_left.2 fun q hq hq' => ?_
        obtain ⟨p, hp, rfl⟩ := hq'
        obtain ⟨jp, hjp, hjp'⟩ : p + (TA.width, 0, 0) ∈ Prod.fst '' TA.jets :=
          TA.carrier_eq_image_jets ▸ hq.1
        obtain ⟨jq, hjq, rfl⟩ : p ∈ Prod.fst '' TB.jets := TB.carrier_eq_image_jets ▸ hp.1
        have := (TA.fst_mem_Ioo_of_mem_jets hjp).2
        rw [hjp', Prod.fst_add] at this
        linarith [(TB.fst_mem_Ioo_of_mem_jets hjq).1]

end Tensor

end QTangleDecomposition

end FiniteTypeFoundations
