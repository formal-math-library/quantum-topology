/-
The ten tetrahedra between a triangle and its barycentric subdivision.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Pattern

/-!
# The prism between a triangle and its subdivision

The product of a triangle and an interval is cut into ten tetrahedra with the corners of the
triangle above and the centres of its seven faces below: the corners of a face above and the
centres of a chain of faces from that face on below.  A point of the product knows its weights on
the ten labels: the part below is the place cut off at the level at which the part above has the
given height.

## Main definitions

* `FieldTheoryResults.Orbifold.pieceLabel`: the labels of the ten tetrahedra.
* `FieldTheoryResults.Orbifold.innerMate`: the gluing inside the prism.
* `FieldTheoryResults.Orbifold.prismBase`, `FieldTheoryResults.Orbifold.prismHeight`: place and height.

## Main results

* `FieldTheoryResults.Orbifold.eq_of_prism_eq`: place and height determine the weights.
* `FieldTheoryResults.Orbifold.eqvGen_innerStep`: equal weights are joined inside the prism.
* `FieldTheoryResults.Orbifold.exists_prism_eq`: every place and height occurs.
-/

open Set Function
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The labels of the ten tetrahedra: `0, 1, 2` are the corners above, `3, 4, 5` those below,
`8 - l` the centre of the edge opposite `l`, `9` the centre of the triangle. -/
def pieceLabel : Fin 10 → Fin 4 → Fin 10 :=
  ![![0, 1, 2, 9], ![0, 1, 6, 9], ![0, 2, 7, 9], ![1, 2, 8, 9], ![0, 3, 6, 9], ![0, 3, 7, 9],
    ![1, 4, 6, 9], ![1, 4, 8, 9], ![2, 5, 7, 9], ![2, 5, 8, 9]]

/-- Whether the order of a tetrahedron agrees with that of the triangle. -/
def pieceAgrees : Fin 10 → Bool :=
  ![true, false, true, false, true, false, false, true, true, false]

/-- The face glued to a face inside the prism. -/
def innerMate : Fin 10 × Fin 4 → Option (Fin 10 × Fin 4) :=
  fun a => ![![some (3, 2), some (2, 2), some (1, 2), none],
    ![some (6, 1), some (4, 1), some (0, 2), none],
    ![some (8, 1), some (5, 1), some (0, 1), none],
    ![some (9, 1), some (7, 1), some (0, 0), none],
    ![none, some (1, 1), some (5, 2), none],
    ![none, some (2, 1), some (4, 2), none],
    ![none, some (1, 0), some (7, 2), none],
    ![none, some (3, 1), some (6, 2), none],
    ![none, some (2, 0), some (9, 2), none],
    ![none, some (3, 0), some (8, 2), none]] a.1 a.2

/-- The corner opposite the side on which a tetrahedron other than the first has its last face. -/
def sideOpposite : Fin 10 → Fin 3 :=
  ![0, 2, 1, 0, 2, 1, 2, 0, 1, 0]

/-- The gluing inside is mutual. -/
theorem innerMate_symm : ∀ a b, innerMate a = some b → innerMate b = some a := by
  decide

/-- Inside, no face is glued to itself. -/
theorem innerMate_ne : ∀ a, innerMate a ≠ some a := by
  decide

/-- Glued faces inside have the same labels. -/
theorem pieceLabel_innerMate : ∀ a b, innerMate a = some b → ∀ l : Fin 3,
    pieceLabel a.1 (a.2.succAbove l) = pieceLabel b.1 (b.2.succAbove l) := by
  decide

/-- Glued faces inside lie on different sides of their tetrahedra. -/
theorem pieceAgrees_innerMate : ∀ a b, innerMate a = some b →
    (pieceAgrees a.1 == decide ((a.2 : ℕ) % 2 = 1)) =
      !(pieceAgrees b.1 == decide ((b.2 : ℕ) % 2 = 1)) := by
  decide

/-- The labels of a tetrahedron are distinct. -/
theorem pieceLabel_injective : ∀ j, Injective (pieceLabel j) := by
  decide

/-- The number of labels of a tetrahedron that another lacks. -/
def missingLabels (j j' : Fin 10) : ℕ :=
  (Finset.univ.filter fun l : Fin 4 => ∀ i : Fin 4, pieceLabel j l ≠ pieceLabel j' i).card

/-- Whether a face leads to a tetrahedron keeping the labels common with another. -/
def keepsLabels (j j' k : Fin 10) (a : Fin 4) : Bool :=
  (innerMate (j, a)).any fun c => c.1 == k && decide (∀ l, pieceLabel j a ≠ pieceLabel j' l)

/-- Between two tetrahedra a step, or two, keeps their common labels and gains one. -/
theorem exists_innerMate_closer : ∀ j j' : Fin 10, j ≠ j' →
    ∃ k a, keepsLabels j j' k a = true ∧ (missingLabels k j' < missingLabels j j' ∨
      ∃ m a', keepsLabels k j' m a' = true ∧ missingLabels m j' < missingLabels j j') := by
  decide +kernel

/-- The coordinates of the corners and centres of the triangle at the labels. -/
def labelCoord : Fin 10 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![2⁻¹, 2⁻¹, 0], ![2⁻¹, 0, 2⁻¹], ![0, 2⁻¹, 2⁻¹], ![3⁻¹, 3⁻¹, 3⁻¹]]

/-- The corners and centres of the triangle at the labels. -/
def labelPoint (l : Fin 10) : stdSimplex ℝ (Fin 3) :=
  ⟨labelCoord l, fun r => by fin_cases l <;> fin_cases r <;> simp [labelCoord], by
    fin_cases l <;> simp [labelCoord, Fin.sum_univ_succ] <;> norm_num⟩

/-- The weights of the part below at the three corners. -/
def lowPart (w : Fin 10 → ℝ) : Fin 3 → ℝ :=
  ![w 3 + w 6 / 2 + w 7 / 2 + w 9 / 3, w 4 + w 6 / 2 + w 8 / 2 + w 9 / 3,
    w 5 + w 7 / 2 + w 8 / 2 + w 9 / 3]

/-- The place of weights on the labels. -/
def prismBase : C(stdSimplex ℝ (Fin 10), stdSimplex ℝ (Fin 3)) :=
  spanMap labelPoint

/-- The height of weights on the labels. -/
def prismHeight (w : stdSimplex ℝ (Fin 10)) : ℝ :=
  w 0 + w 1 + w 2

/-- The height is continuous. -/
theorem continuous_prismHeight : Continuous prismHeight :=
  ((((continuous_apply 0).comp continuous_subtype_val).add
    ((continuous_apply 1).comp continuous_subtype_val))).add
      ((continuous_apply 2).comp continuous_subtype_val)

/-- The height lies between `0` and `1`. -/
theorem prismHeight_mem (w : stdSimplex ℝ (Fin 10)) : prismHeight w ∈ Icc (0 : ℝ) 1 := by
  have h : ∑ l, w l = 1 := stdSimplex.sum_eq_one w
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight] at h
  simp only [Fin.reduceCastSucc, Fin.reduceLast] at h
  have hw : ∀ l, 0 ≤ w l := stdSimplex.zero_le w
  unfold prismHeight
  exact ⟨add_nonneg (add_nonneg (hw 0) (hw 1)) (hw 2),
    by linarith [hw 3, hw 4, hw 5, hw 6, hw 7, hw 8, hw 9]⟩

/-- The place is the part above plus the part below. -/
theorem prismBase_apply (w : stdSimplex ℝ (Fin 10)) (r : Fin 3) :
    prismBase w r = w (r.castLE (by norm_num)) + lowPart w r := by
  rw [prismBase, spanMap_apply]
  show ∑ l, w l * labelCoord l r = _
  fin_cases r <;> simp [labelCoord, lowPart, Fin.sum_univ_succ] <;> ring

/-- The weights of a point of one tetrahedron vanish off its labels. -/
theorem map_pieceLabel_eq_zero (j : Fin 10) (y : stdSimplex ℝ (Fin 4)) {l : Fin 10}
    (hl : ∀ a, pieceLabel j a ≠ l) : stdSimplex.map (pieceLabel j) y l = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.1 ha).2 (hl a)

/-- In a tetrahedron the part below is largest where something is above. -/
theorem lowPart_le_of_pos {w : stdSimplex ℝ (Fin 10)} {j : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) {r : Fin 3}
    (hr : w (r.castLE (by norm_num)) ≠ 0) (r' : Fin 3) : lowPart w r' ≤ lowPart w r := by
  have h0 : ∀ l, 0 ≤ w l := stdSimplex.zero_le w
  fin_cases j <;> fin_cases r <;> first
    | exact absurd (hw _ (by decide)) hr
    | (fin_cases r' <;> simp (discharger := decide) [lowPart, hw] <;>
        linarith [h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9])

/-- The weights of the centres, from the part below. -/
def centreWeight (k : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![max 0 (k 0 - max (k 1) (k 2)), max 0 (k 1 - max (k 0) (k 2)), max 0 (k 2 - max (k 0) (k 1)),
    2 * max 0 (min (k 0) (k 1) - k 2), 2 * max 0 (min (k 0) (k 2) - k 1),
    2 * max 0 (min (k 1) (k 2) - k 0), 3 * min (k 0) (min (k 1) (k 2))]

/-- The weights of the corners below follow from the part below. -/
theorem centreWeight_lowPart_corner {w : stdSimplex ℝ (Fin 10)} {j : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) (l : Fin 7) (hl : (l : ℕ) < 3) :
    w (l.natAdd 3) = centreWeight (lowPart w) l := by
  have h0 : ∀ l, 0 ≤ w l := stdSimplex.zero_le w
  have h3 := h0 3; have h4 := h0 4; have h5 := h0 5; have h6 := h0 6
  have h7 := h0 7; have h8 := h0 8; have h9 := h0 9
  fin_cases l <;> simp at hl <;> fin_cases j <;>
    simp (discharger := decide) [lowPart, centreWeight, hw] <;>
    first
    | linarith
    | (left; linarith)
    | (simp only [max_def]; split_ifs <;> linarith)

/-- The weights of the middles of edges follow from the part below. -/
theorem centreWeight_lowPart_middle {w : stdSimplex ℝ (Fin 10)} {j : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) (l : Fin 7) 
    (hl : 3 ≤ (l : ℕ) ∧ (l : ℕ) < 6) :
    w (l.natAdd 3) = centreWeight (lowPart w) l := by
  have h0 : ∀ l, 0 ≤ w l := stdSimplex.zero_le w
  have h3 := h0 3; have h4 := h0 4; have h5 := h0 5; have h6 := h0 6
  have h7 := h0 7; have h8 := h0 8; have h9 := h0 9
  fin_cases l <;> simp at hl <;> fin_cases j <;>
    simp (discharger := decide) [lowPart, centreWeight, hw] <;>
    first
    | linarith
    | (left; linarith)
    | (right; linarith)
    | (simp only [max_def, min_def]; split_ifs <;> linarith)

/-- The weight of the centre follows from the part below. -/
theorem centreWeight_lowPart_centre {w : stdSimplex ℝ (Fin 10)} {j : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) (l : Fin 7) (hl : 6 ≤ (l : ℕ)) :
    w (l.natAdd 3) = centreWeight (lowPart w) l := by
  have h0 : ∀ l, 0 ≤ w l := stdSimplex.zero_le w
  have h3 := h0 3; have h4 := h0 4; have h5 := h0 5; have h6 := h0 6
  have h7 := h0 7; have h8 := h0 8; have h9 := h0 9
  fin_cases l <;> simp at hl
  fin_cases j <;> simp (discharger := decide) [lowPart, centreWeight, hw] <;>
    first
    | linarith
    | (simp only [min_def]; split_ifs <;> linarith)

/-- In a tetrahedron the weights of the centres follow from the part below. -/
theorem centreWeight_lowPart {w : stdSimplex ℝ (Fin 10)} {j : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0) (l : Fin 7) :
    w (l.natAdd 3) = centreWeight (lowPart w) l :=
  if h : (l : ℕ) < 3 then centreWeight_lowPart_corner hw l h
  else if h' : (l : ℕ) < 6 then centreWeight_lowPart_middle hw l ⟨not_lt.1 h, h'⟩
  else centreWeight_lowPart_centre hw l (not_lt.1 h')

/-- **Place and height determine the weights.** -/
theorem eq_of_prism_eq {w w' : stdSimplex ℝ (Fin 10)} {j j' : Fin 10}
    (hw : ∀ l, (∀ a, pieceLabel j a ≠ l) → w l = 0)
    (hw' : ∀ l, (∀ a, pieceLabel j' a ≠ l) → w' l = 0)
    (hbase : prismBase w = prismBase w') (hheight : prismHeight w = prismHeight w') : w = w' := by
  have hp : ∀ r : Fin 3, w (r.castLE (by norm_num)) + lowPart w r =
      w' (r.castLE (by norm_num)) + lowPart w' r := fun r => by
    rw [← prismBase_apply, ← prismBase_apply, hbase]
  have key : ∀ r r', lowPart w r < lowPart w' r → lowPart w' r' < lowPart w r' → False :=
    fun r r' h h' => by
      have e := hp r
      have e' := hp r'
      have hr : w (r.castLE (by norm_num)) ≠ 0 := fun z => by
        linarith [stdSimplex.zero_le w' (r.castLE (by norm_num : 3 ≤ 10))]
      have hr' : w' (r'.castLE (by norm_num)) ≠ 0 := fun z => by
        linarith [stdSimplex.zero_le w (r'.castLE (by norm_num : 3 ≤ 10))]
      linarith [lowPart_le_of_pos hw hr r', lowPart_le_of_pos hw' hr' r]
  have hsum : ∑ r, lowPart w r = ∑ r, lowPart w' r := by
    have h : prismHeight w + ∑ r, lowPart w r = prismHeight w' + ∑ r, lowPart w' r := by
      have e0 := hp 0; have e1 := hp 1; have e2 := hp 2
      simp only [prismHeight, Fin.sum_univ_three] at e0 e1 e2 ⊢
      simp at e0 e1 e2
      linarith
    linarith
  have hlow : ∀ r, lowPart w r = lowPart w' r := fun r => by
    rcases lt_trichotomy (lowPart w r) (lowPart w' r) with h | h | h
    · obtain ⟨r', -, hr'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.erase r)
        (f := lowPart w') (g := lowPart w) (by
          have a := Finset.sum_erase_add Finset.univ (lowPart w) (Finset.mem_univ r)
          have b := Finset.sum_erase_add Finset.univ (lowPart w') (Finset.mem_univ r)
          linarith)
      exact (key r r' h hr').elim
    · exact h
    · obtain ⟨r', -, hr'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.erase r)
        (f := lowPart w) (g := lowPart w') (by
          have a := Finset.sum_erase_add Finset.univ (lowPart w) (Finset.mem_univ r)
          have b := Finset.sum_erase_add Finset.univ (lowPart w') (Finset.mem_univ r)
          linarith)
      exact (key r' r hr' h).elim
  refine Subtype.ext (funext fun l => ?_)
  show w l = w' l
  induction l using Fin.addCases (m := 3) (n := 7) with
  | left r =>
    show w (r.castLE _) = w' (r.castLE _)
    linarith [hp r, hlow r]
  | right l =>
    rw [centreWeight_lowPart hw l, centreWeight_lowPart hw' l, funext hlow]

/-- A step across a face inside the prism. -/
def InnerStep (z z' : Fin 10 × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a b q, innerMate (z.1, a) = some (z'.1, b) ∧ z.2 = stdSimplex.map (Fin.succAbove a) q ∧
    z'.2 = stdSimplex.map (Fin.succAbove b) q

/-- A step keeps the weights. -/
theorem map_pieceLabel_of_innerStep {z z' : Fin 10 × stdSimplex ℝ (Fin 4)}
    (h : InnerStep z z') :
    stdSimplex.map (pieceLabel z.1) z.2 = stdSimplex.map (pieceLabel z'.1) z'.2 := by
  obtain ⟨a, b, q, hm, hz, hz'⟩ := h
  rw [hz, hz', stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f q) (funext fun l => pieceLabel_innerMate _ _ hm l)

/-- The weights at the labels of one tetrahedron are its coordinates. -/
theorem map_pieceLabel_apply (j : Fin 10) (y : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    stdSimplex.map (pieceLabel j) y (pieceLabel j a) = y a := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_single a (fun b hb hne => absurd
    (pieceLabel_injective j (Finset.mem_filter.1 hb).2) hne) fun h =>
      (h (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)).elim

/-- A face off the labels of another point with the same weights is crossed. -/
theorem exists_innerStep {j k : Fin 10} {a : Fin 4} {y : stdSimplex ℝ (Fin 4)} {j' : Fin 10}
    {y' : stdSimplex ℝ (Fin 4)} (hk : keepsLabels j j' k a = true)
    (h : stdSimplex.map (pieceLabel j) y = stdSimplex.map (pieceLabel j') y') :
    ∃ y'', InnerStep (j, y) (k, y'') ∧
      stdSimplex.map (pieceLabel k) y'' = stdSimplex.map (pieceLabel j') y' := by
  obtain ⟨⟨k', b⟩, hm, hk'⟩ := (Option.any_eq_true _ _).1 hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk'
  obtain ⟨rfl, ha⟩ := hk'
  have hy : y a = 0 := by
    rw [← map_pieceLabel_apply j y a, h, map_pieceLabel_eq_zero j' y' fun l e => ha l e.symm]
  obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq a y hy
  have hs : InnerStep (j, y) (k', stdSimplex.map b.succAbove q) := ⟨a, b, q, hm, hq.symm, rfl⟩
  exact ⟨_, hs, (map_pieceLabel_of_innerStep hs).symm.trans h⟩

/-- **Equal weights are joined inside the prism.** -/
theorem eqvGen_innerStep {j j' : Fin 10} {y y' : stdSimplex ℝ (Fin 4)}
    (h : stdSimplex.map (pieceLabel j) y = stdSimplex.map (pieceLabel j') y') :
    EqvGen InnerStep (j, y) (j', y') := by
  suffices H : ∀ n j y, missingLabels j j' < n →
      stdSimplex.map (pieceLabel j) y = stdSimplex.map (pieceLabel j') y' →
      EqvGen InnerStep (j, y) (j', y') from H _ j y (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun j y hn => absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro j y hn h
    rcases eq_or_ne j j' with rfl | hne
    · rw [show y = y' from Subtype.ext (funext fun a => by
        have e := map_pieceLabel_apply j y a
        rw [h, map_pieceLabel_apply] at e
        exact e.symm)]
      exact EqvGen.refl _
    · obtain ⟨k, a, ha, hc⟩ := exists_innerMate_closer j j' hne
      obtain ⟨y₁, hs, h₁⟩ := exists_innerStep ha h
      rcases hc with hc | ⟨m, a', ha', hc⟩
      · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ hs) (ih k y₁ (by omega) h₁)
      · refine EqvGen.trans _ _ _ (EqvGen.rel _ _ hs) ?_
        obtain ⟨y₂, hs', h₂⟩ := exists_innerStep ha' h₁
        exact EqvGen.trans _ _ _ (EqvGen.rel _ _ hs') (ih m y₂ (by omega) h₂)

/-- A tetrahedron with given coordinates at a given place and height. -/
theorem exists_prism_of_coords (j : Fin 10) (v : Fin 4 → ℝ) (hv : ∀ a, 0 ≤ v a)
    (hsum : ∑ a, v a = 1) {x : stdSimplex ℝ (Fin 3)} {s : ℝ}
    (hx : ∀ r, ∑ a, v a * labelPoint (pieceLabel j a) r = x r)
    (hs : ∑ a, (if (pieceLabel j a : ℕ) < 3 then v a else 0) = s) :
    ∃ (j : Fin 10) (y : stdSimplex ℝ (Fin 4)),
      prismBase (stdSimplex.map (pieceLabel j) y) = x ∧
        prismHeight (stdSimplex.map (pieceLabel j) y) = s := by
  refine ⟨j, ⟨v, hv, hsum⟩, Subtype.ext (funext fun r => (Eq.trans ?_ (hx r))),
    Eq.trans ?_ hs⟩
  · exact spanMap_map labelPoint (pieceLabel j) _ r
  · simp only [prismHeight, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (if _ then v a else 0) + (if _ then v a else 0) + (if _ then v a else 0) = _
    generalize pieceLabel j a = l
    fin_cases l <;> simp

/-- The coordinates of a piece whose place has corners `p ≥ q ≥ r` in the order of its labels. -/
def pieceCoords (d : Fin 3) (p q r s : ℝ) : Fin 4 → ℝ :=
  ![![s, p - s - q, 2 * (q - r), 3 * r],
    ![(p - q + s) / 2, (q - p + s) / 2, p + q - s - 2 * r, 3 * r],
    ![p - (1 - s) / 3, q - (1 - s) / 3, r - (1 - s) / 3, 1 - s]] d

/-- The corners and centres of the pieces over a corner, at the corners in decreasing order. -/
def cornerRows : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1, 0, 0], ![2⁻¹, 2⁻¹, 0], ![3⁻¹, 3⁻¹, 3⁻¹]]

/-- The corners and centres of the pieces over an edge. -/
def edgeRows : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![2⁻¹, 2⁻¹, 0], ![3⁻¹, 3⁻¹, 3⁻¹]]

/-- Every height over a place with corners in a given order of size occurs. -/
theorem exists_prism_sorted (x : stdSimplex ℝ (Fin 3)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {σ τ : Equiv.Perm (Fin 3)} {j k : Fin 10} (h₁ : x (σ 1) ≤ x (σ 0)) (h₂ : x (σ 2) ≤ x (σ 1))
    (hτ : τ = σ ∨ τ = σ * Equiv.swap 0 1)
    (hj : (pieceLabel j 0 : ℕ) < 3 ∧ ∀ a : Fin 4, a ≠ 0 → 3 ≤ (pieceLabel j a : ℕ))
    (hk : ∀ a : Fin 4, (a : ℕ) < 2 ↔ (pieceLabel k a : ℕ) < 3)
    (hjr : ∀ a i, labelCoord (pieceLabel j a) (σ i) = cornerRows a i)
    (hkr : ∀ a i, labelCoord (pieceLabel k a) (τ i) = edgeRows a i) :
    ∃ (j : Fin 10) (y : stdSimplex ℝ (Fin 4)),
      prismBase (stdSimplex.map (pieceLabel j) y) = x ∧
        prismHeight (stdSimplex.map (pieceLabel j) y) = s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hsum : x (σ 0) + x (σ 1) + x (σ 2) = 1 := by
    rw [← Fin.sum_univ_three fun i => x (σ i), Equiv.sum_comp σ fun i => x i]
    exact stdSimplex.sum_eq_one x
  have hr := stdSimplex.zero_le x (σ 2)
  rcases le_or_gt s (x (σ 0) - x (σ 1)) with h | h
  · refine exists_prism_of_coords j (pieceCoords 0 (x (σ 0)) (x (σ 1)) (x (σ 2)) s) (fun a => ?_)
      ?_ (fun l => ?_) ?_
    · fin_cases a <;> simp [pieceCoords] <;> linarith
    · simp [pieceCoords, Fin.sum_univ_succ]; linarith
    · obtain ⟨i, rfl⟩ := σ.surjective l
      show ∑ a, _ * labelCoord (pieceLabel j a) (σ i) = _
      simp only [hjr]
      fin_cases i <;> simp [pieceCoords, cornerRows, Fin.sum_univ_succ] <;> ring
    · rw [Fin.sum_univ_four, if_pos hj.1, if_neg (not_lt.2 (hj.2 1 (by decide))),
        if_neg (not_lt.2 (hj.2 2 (by decide))), if_neg (not_lt.2 (hj.2 3 (by decide)))]
      simp [pieceCoords]
  have hp : x (τ 0) + x (τ 1) = x (σ 0) + x (σ 1) ∧ x (τ 0) - x (τ 1) ≤ s ∧
      x (τ 1) - x (τ 0) ≤ s ∧ x (τ 2) = x (σ 2) := by
    rcases hτ with rfl | rfl <;>
      simp [show Equiv.swap (0 : Fin 3) 1 2 = 2 from by decide] <;>
      constructorm* _ ∧ _ <;> linarith
  obtain ⟨hp₀, hp₁, hp₂, hp₃⟩ := hp
  rcases le_or_gt s (x (σ 0) + x (σ 1) - 2 * x (σ 2)) with h' | h'
  · refine exists_prism_of_coords k (pieceCoords 1 (x (τ 0)) (x (τ 1)) (x (τ 2)) s) (fun a => ?_)
      ?_ (fun l => ?_) ?_
    · fin_cases a <;> simp [pieceCoords] <;> linarith
    · simp [pieceCoords, Fin.sum_univ_succ]; linarith
    · obtain ⟨i, rfl⟩ := τ.surjective l
      show ∑ a, _ * labelCoord (pieceLabel k a) (τ i) = _
      simp only [hkr]
      fin_cases i <;> simp [pieceCoords, edgeRows, Fin.sum_univ_succ] <;> ring
    · rw [Fin.sum_univ_four, if_pos ((hk 0).1 (by decide)), if_pos ((hk 1).1 (by decide)),
        if_neg fun e => absurd ((hk 2).2 e) (by decide),
        if_neg fun e => absurd ((hk 3).2 e) (by decide)]
      simp [pieceCoords]
      ring
  · have hx : x 0 + x 1 + x 2 = 1 := by
      rw [← Fin.sum_univ_three fun l => x l]; exact stdSimplex.sum_eq_one x
    have hmin : ∀ l, x (σ 2) ≤ x l := fun l => by
      obtain ⟨i, rfl⟩ := σ.surjective l
      fin_cases i <;> simp <;> linarith
    refine exists_prism_of_coords 0 (pieceCoords 2 (x 0) (x 1) (x 2) s) (fun a => ?_) ?_
      (fun l => ?_) ?_
    · fin_cases a <;> simp [pieceCoords] <;> linarith [hmin 0, hmin 1, hmin 2]
    · simp [pieceCoords, Fin.sum_univ_succ]
      linarith
    · show ∑ a, _ * labelCoord (pieceLabel 0 a) l = _
      fin_cases l <;> simp [pieceCoords, pieceLabel, labelCoord, Fin.sum_univ_succ] <;> ring
    · simp [pieceCoords, pieceLabel, Fin.sum_univ_succ]
      linarith

/-- **Every place and height occurs.** -/
theorem exists_prism_eq (x : stdSimplex ℝ (Fin 3)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (j : Fin 10) (y : stdSimplex ℝ (Fin 4)),
      prismBase (stdSimplex.map (pieceLabel j) y) = x ∧
        prismHeight (stdSimplex.map (pieceLabel j) y) = s := by
  rcases le_total (x 1) (x 0) with h₁ | h₁ <;> rcases le_total (x 2) (x 0) with h₂ | h₂ <;>
    rcases le_total (x 2) (x 1) with h₃ | h₃
  · refine exists_prism_sorted x hs (σ := 1) (τ := 1) (j := 4) (k := 1)
      ?_ ?_ (Or.inl rfl) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp; linarith
    · simp; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows]
  · refine exists_prism_sorted x hs (σ := (Equiv.swap 1 2)) (τ := (Equiv.swap 1 2))
      (j := 5) (k := 2)
      ?_ ?_ (Or.inl rfl) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp [Equiv.swap_apply_def]; linarith
    · simp; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows, Equiv.swap_apply_def]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows, Equiv.swap_apply_def]
  · refine exists_prism_sorted x hs (σ := 1) (τ := 1) (j := 4) (k := 1)
      ?_ ?_ (Or.inl rfl) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp; linarith
    · simp; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows]
  · refine exists_prism_sorted x hs (σ := (Equiv.swap 1 2 * Equiv.swap 0 1)) (τ := (Equiv.swap 1 2))
      (j := 8) (k := 2)
      ?_ ?_ (Or.inr (by decide)) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp [Equiv.swap_apply_def]; linarith
    · simp [Equiv.swap_apply_def]; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows, Equiv.swap_apply_def]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows, Equiv.swap_apply_def]
  · refine exists_prism_sorted x hs (σ := (Equiv.swap 0 1)) (τ := 1) (j := 6) (k := 1)
      ?_ ?_ (Or.inr (by decide)) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp; linarith
    · simp [Equiv.swap_apply_def]; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows, Equiv.swap_apply_def]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows]
  · refine exists_prism_sorted x hs (σ := 1) (τ := 1) (j := 4) (k := 1)
      ?_ ?_ (Or.inl rfl) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp; linarith
    · simp; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows]
  · refine exists_prism_sorted x hs (σ := (Equiv.swap 0 1 * Equiv.swap 1 2))
      (τ := (Equiv.swap 0 1 * Equiv.swap 1 2)) (j := 7) (k := 3)
      ?_ ?_ (Or.inl rfl) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp [Equiv.swap_apply_def]; linarith
    · simp [Equiv.swap_apply_def]; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows, Equiv.swap_apply_def]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows, Equiv.swap_apply_def]
  · refine exists_prism_sorted x hs (σ := (Equiv.swap 0 2)) (τ := (Equiv.swap 0 1 * Equiv.swap 1 2))
      (j := 9) (k := 3)
      ?_ ?_ (Or.inr (by decide)) (by decide) (by decide) (fun a i => ?_) (fun a i => ?_)
    · simp [Equiv.swap_apply_def]; linarith
    · simp [Equiv.swap_apply_def]; linarith
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, cornerRows, Equiv.swap_apply_def]
    · fin_cases a <;> fin_cases i <;>
        simp [pieceLabel, labelCoord, edgeRows, Equiv.swap_apply_def]

end FieldTheoryResults.Orbifold
