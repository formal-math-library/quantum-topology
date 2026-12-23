/-
The tensor product of cobordisms is associative.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.RowIsotopy

/-!
# Associativity of the sum along the side

The two bracketed sums of three cobordisms lay the same pieces in a row.  The rows differ in the
narrow bands about the seams, where no handle stands, and on the side by a horizontal isotopy.

## Main results

* `FiniteTypeFoundations.Cobordism.IsTensor.assoc`.
* `FiniteTypeFoundations.CobordismClass.tensor_assoc`, `LagrangianClass.tensor_assoc`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The stretched coordinate of a point of a left summand. -/
theorem stretch_leftCoord (g h : ℕ) (x : ℝ) :
    (((g + h : ℕ) : ℝ) + 1) / 2 * (leftCoord g h x + 1) =
      leftStretch g (((g : ℝ) + 1) / 2 * (x + 1)) := by
  rw [leftCoord]
  push_cast
  field_simp
  ring

/-- The stretched coordinate of a point of a right summand. -/
theorem stretch_rightCoord (g h : ℕ) (x : ℝ) :
    (((g + h : ℕ) : ℝ) + 1) / 2 * (rightCoord g h x + 1) =
      rightStretch g (((h : ℝ) + 1) / 2 * (x + 1)) := by
  rw [rightCoord]
  push_cast
  field_simp
  ring

/-- A band of width `1/12` about a seam is off the handles. -/
theorem offHandles_of_band {T : ℕ} {y : ℝ} (n : ℕ)
    (h₁ : (n : ℝ) + 11 / 24 ≤ ((T : ℝ) + 1) / 2 * (y + 1))
    (h₂ : ((T : ℝ) + 1) / 2 * (y + 1) ≤ (n : ℝ) + 13 / 24) : OffHandles T y := fun j => by
  rcases le_or_gt ((j : ℕ) + 1) n with h | h
  · have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have : (n : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ h
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- The first coordinates of the pieces of `(M ⊗ N) ⊗ K`. -/
def rowLeft (g h l f k m : ℕ) : RowCoords where
  coord := ![⟨fun p => sideLeftCoord (g + h) (f + k) l m (sideLeftCoord g f h k p.1 p.2) p.2,
      by unfold sideLeftCoord; fun_prop⟩,
    ⟨fun p => sideLeftCoord (g + h) (f + k) l m (sideRightCoord g f h k p.1 p.2) p.2,
      by unfold sideLeftCoord sideRightCoord; fun_prop⟩,
    ⟨fun p => sideRightCoord (g + h) (f + k) l m p.1 p.2,
      by unfold sideRightCoord; fun_prop⟩]
  strictMono i z hz := by
    fin_cases i
    exacts [(strictMono_sideLeftCoord hz).comp (strictMono_sideLeftCoord hz),
      (strictMono_sideLeftCoord hz).comp (strictMono_sideRightCoord hz),
      strictMono_sideRightCoord hz]
  left_end z := by simp [sideLeftCoord_neg_one]
  right_end z := by simp [sideRightCoord_one]
  meet₀ z := by simp [sideLeftCoord_one_eq]
  meet₁ z := by
    show sideLeftCoord _ _ _ _ (sideRightCoord g f h k 1 z) z = sideRightCoord _ _ _ _ (-1) z
    rw [sideRightCoord_one, sideLeftCoord_one_eq]

/-- The first coordinates of the pieces of `M ⊗ (N ⊗ K)`. -/
def rowRight (g h l f k m : ℕ) : RowCoords where
  coord := ![⟨fun p => sideLeftCoord g f (h + l) (k + m) p.1 p.2,
      by unfold sideLeftCoord; fun_prop⟩,
    ⟨fun p => sideRightCoord g f (h + l) (k + m) (sideLeftCoord h k l m p.1 p.2) p.2,
      by unfold sideLeftCoord sideRightCoord; fun_prop⟩,
    ⟨fun p => sideRightCoord g f (h + l) (k + m) (sideRightCoord h k l m p.1 p.2) p.2,
      by unfold sideRightCoord; fun_prop⟩]
  strictMono i z hz := by
    fin_cases i
    exacts [strictMono_sideLeftCoord hz,
      (strictMono_sideRightCoord hz).comp (strictMono_sideLeftCoord hz),
      (strictMono_sideRightCoord hz).comp (strictMono_sideRightCoord hz)]
  left_end z := by simp [sideLeftCoord_neg_one]
  right_end z := by simp [sideRightCoord_one]
  meet₀ z := by
    show sideLeftCoord _ _ _ _ 1 z = sideRightCoord _ _ _ _ (sideLeftCoord h k l m (-1) z) z
    rw [sideLeftCoord_neg_one, sideLeftCoord_one_eq]
  meet₁ z := by simp [sideLeftCoord_one_eq]

/-- On an end the two rows differ only in the bands about the seams. -/
theorem row_agree_or_offHandles (g h l : ℕ) {x : ℝ} (hx : |x| ≤ 1) (i : Fin 3) :
    let a := ![leftCoord (g + h) l (leftCoord g h x), leftCoord (g + h) l (rightCoord g h x),
      rightCoord (g + h) l x]
    let b := ![leftCoord g (h + l) x, rightCoord g (h + l) (leftCoord h l x),
      rightCoord g (h + l) (rightCoord h l x)]
    a i = b i ∨ ∀ t : unitInterval,
      OffHandles (g + h + l) ((t : ℝ) * b i + (1 - (t : ℝ)) * a i) := by
  intro a b
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  let T : ℝ := (((g + h + l : ℕ) : ℝ) + 1) / 2
  have hT : T ≠ 0 := by positivity
  -- it is enough to compare the stretched coordinates
  have key : ∀ (i : Fin 3) (n : ℕ), (T * (a i + 1) = T * (b i + 1) ∨
      (T * (a i + 1) ∈ Icc ((n : ℝ) + 11 / 24) (n + 13 / 24) ∧
        T * (b i + 1) ∈ Icc ((n : ℝ) + 11 / 24) (n + 13 / 24))) →
      a i = b i ∨ ∀ t : unitInterval,
        OffHandles (g + h + l) ((t : ℝ) * b i + (1 - (t : ℝ)) * a i) := fun i n H =>
    H.imp (fun e => by linarith [mul_left_cancel₀ hT e]) fun ⟨ha, hb⟩ t => by
      have h := convex_Icc ((n : ℝ) + 11 / 24) (n + 13 / 24) hb ha t.2.1
        (sub_nonneg.2 t.2.2) (add_sub_cancel _ _)
      rw [show (t : ℝ) • (T * (b i + 1)) + (1 - (t : ℝ)) • (T * (a i + 1)) =
        T * ((t : ℝ) * b i + (1 - (t : ℝ)) * a i + 1) by simp only [smul_eq_mul]; ring] at h
      exact offHandles_of_band n h.1 h.2
  have e₁ : ∀ y, T * (leftCoord (g + h) l y + 1) =
      leftStretch (g + h) ((((g + h : ℕ) : ℝ) + 1) / 2 * (y + 1)) := stretch_leftCoord _ _
  have e₂ : ∀ y, T * (rightCoord g (h + l) y + 1) =
      rightStretch g ((((h + l : ℕ) : ℝ) + 1) / 2 * (y + 1)) := fun y => by
    rw [← stretch_rightCoord]; simp only [T, Nat.add_assoc]
  fin_cases i
  · refine key 0 g ?_
    show T * (leftCoord (g + h) l (leftCoord g h x) + 1) = T * (leftCoord g (h + l) x + 1) ∨
      T * (leftCoord (g + h) l (leftCoord g h x) + 1) ∈ _ ∧
        T * (leftCoord g (h + l) x + 1) ∈ _
    rw [e₁, stretch_leftCoord, show T * (leftCoord g (h + l) x + 1) =
      leftStretch g (((g : ℝ) + 1) / 2 * (x + 1)) by
        rw [← stretch_leftCoord g (h + l)]; simp only [T, Nat.add_assoc]]
    have hX : ((g : ℝ) + 1) / 2 * (x + 1) ≤ g + 1 := by nlinarith
    generalize ((g : ℝ) + 1) / 2 * (x + 1) = X at hX
    rcases le_total X (g + 11 / 24) with hle | hle
    · rw [leftStretch_of_le hle, leftStretch_of_le (by push_cast; linarith)]
      exact Or.inl rfl
    · have h1 := (strictMono_leftStretch g).monotone hle
      have h2 := (strictMono_leftStretch g).monotone hX
      rw [leftStretch_of_le le_rfl] at h1
      rw [leftStretch_end] at h2
      have h3 := (strictMono_leftStretch (g + h)).monotone h1
      rw [leftStretch_of_le (by push_cast; linarith)] at h3
      have h4 : leftStretch (g + h) (leftStretch g X) ≤ leftStretch g X := min_le_left _ _
      exact Or.inr ⟨⟨h3, by linarith⟩, ⟨h1, by linarith⟩⟩
  · show a 1 = b 1 ∨ _
    have ea : T * (a 1 + 1) = leftStretch (g + h)
        (rightStretch g (((h : ℝ) + 1) / 2 * (x + 1))) := by
      show T * (leftCoord (g + h) l (rightCoord g h x) + 1) = _
      rw [e₁, stretch_rightCoord]
    have eb : T * (b 1 + 1) = rightStretch g
        (leftStretch h (((h : ℝ) + 1) / 2 * (x + 1))) := by
      show T * (rightCoord g (h + l) (leftCoord h l x) + 1) = _
      rw [e₂, stretch_leftCoord]
    have hX0 : (0 : ℝ) ≤ ((h : ℝ) + 1) / 2 * (x + 1) := by nlinarith
    have hX : ((h : ℝ) + 1) / 2 * (x + 1) ≤ h + 1 := by nlinarith
    generalize ((h : ℝ) + 1) / 2 * (x + 1) = X at ea eb hX0 hX
    have hr := (strictMono_rightStretch g).monotone hX0
    rw [rightStretch_zero] at hr
    have hls : leftStretch h X ≤ X := min_le_left _ _
    have hl0 := (strictMono_leftStretch h).monotone hX0
    rw [leftStretch_zero] at hl0
    rcases le_total X (13 / 24) with hA | hA
    · refine key 1 g (Or.inr ⟨?_, ?_⟩)
      · rw [ea]
        have h1 := (strictMono_rightStretch g).monotone hA
        rw [rightStretch_of_ge g le_rfl] at h1
        refine ⟨le_trans ?_ ((strictMono_leftStretch (g + h)).monotone hr),
          (min_le_left _ _).trans h1⟩
        exact le_min (by linarith) (by push_cast; linarith)
      · rw [eb]
        have h1 := (strictMono_rightStretch g).monotone (hls.trans hA)
        have h2 := (strictMono_rightStretch g).monotone hl0
        rw [rightStretch_of_ge g le_rfl] at h1
        rw [rightStretch_zero] at h2
        exact ⟨by linarith, h1⟩
    · rcases le_total X (h + 11 / 24) with hB | hB
      · refine key 1 g (Or.inl ?_)
        rw [ea, eb, rightStretch_of_ge g hA, leftStretch_of_le hB, rightStretch_of_ge g hA,
          leftStretch_of_le (by push_cast; linarith)]
      · refine key 1 (g + h) (Or.inr ⟨?_, ?_⟩)
        · rw [ea, rightStretch_of_ge g hA]
          have h1 := (strictMono_leftStretch (g + h)).monotone
            (show (g : ℝ) + h + 11 / 24 ≤ g + X by linarith)
          have h2 := (strictMono_leftStretch (g + h)).monotone
            (show (g : ℝ) + X ≤ ((g + h : ℕ) : ℝ) + 1 by push_cast; linarith)
          rw [leftStretch_of_le (by push_cast; linarith)] at h1
          rw [leftStretch_end] at h2
          push_cast at h2 ⊢
          exact ⟨by linarith, by linarith⟩
        · rw [eb]
          have h1 := (strictMono_leftStretch h).monotone hB
          have h2 := (strictMono_leftStretch h).monotone hX
          rw [leftStretch_of_le le_rfl] at h1
          rw [leftStretch_end] at h2
          push_cast
          refine ⟨?_, ?_⟩ <;> unfold rightStretch
          · linarith [le_max_left (leftStretch h X) (1 / 2 + leftStretch h X / 13)]
          · linarith [max_le (show leftStretch h X ≤ (h : ℝ) + 13 / 24 by linarith)
              (show 1 / 2 + leftStretch h X / 13 ≤ (h : ℝ) + 13 / 24 by linarith)]
  · show a 2 = b 2 ∨ _
    have ea : T * (a 2 + 1) = rightStretch (g + h) (((l : ℝ) + 1) / 2 * (x + 1)) := by
      show T * (rightCoord (g + h) l x + 1) = _
      exact stretch_rightCoord _ _ _
    have eb : T * (b 2 + 1) = rightStretch g
        (rightStretch h (((l : ℝ) + 1) / 2 * (x + 1))) := by
      show T * (rightCoord g (h + l) (rightCoord h l x) + 1) = _
      rw [e₂, stretch_rightCoord]
    have hX0 : (0 : ℝ) ≤ ((l : ℝ) + 1) / 2 * (x + 1) := by nlinarith
    generalize ((l : ℝ) + 1) / 2 * (x + 1) = X at ea eb hX0
    rcases le_total X (13 / 24) with hA | hA
    · refine key 2 (g + h) (Or.inr ⟨?_, ?_⟩)
      · rw [ea]
        have h1 := (strictMono_rightStretch (g + h)).monotone hA
        have h2 := (strictMono_rightStretch (g + h)).monotone hX0
        rw [rightStretch_of_ge _ le_rfl] at h1
        rw [rightStretch_zero] at h2
        exact ⟨by linarith, h1⟩
      · rw [eb]
        have h1 := (strictMono_rightStretch h).monotone hA
        have h2 := (strictMono_rightStretch h).monotone hX0
        rw [rightStretch_of_ge _ le_rfl] at h1
        rw [rightStretch_zero] at h2
        push_cast
        refine ⟨?_, ?_⟩ <;> unfold rightStretch at h1 h2 ⊢
        · linarith [le_max_left ((h : ℝ) + max X (1 / 2 + X / 13))
            (1 / 2 + ((h : ℝ) + max X (1 / 2 + X / 13)) / 13)]
        · linarith [max_le h1 (show 1 / 2 + ((h : ℝ) + max X (1 / 2 + X / 13)) / 13 ≤
            (h : ℝ) + 13 / 24 by linarith)]
    · refine key 2 (g + h) (Or.inl ?_)
      rw [ea, eb, rightStretch_of_ge _ hA, rightStretch_of_ge _ hA,
        rightStretch_of_ge g (by linarith)]
      push_cast
      ring

/-- A point at which the side of a sum meets the side of a piece comes from the side of the
piece. -/
theorem side_mem_of_coord {F : ℝ → ℝ} (hF : StrictMono F) (h₁ : |F (-1)| ≤ 1)
    (h₂ : |F 1| ≤ 1)
    {u : ℝ} (hu : |u| ≤ 1) {p : sideFaces} (e : (p : Space) 0 = F u) :
    (!₂[u, (p : Space) 1, (p : Space) 2] : Space) ∈ sideFaces := by
  refine ⟨le_antisymm (max_le hu ((le_max_right _ _).trans p.2.1.le)) ?_, p.2.2⟩
  rcases max_choice |(p : Space) 0| |(p : Space) 1| with c | c <;> rw [p.2.1] at c
  · refine le_trans ?_ (le_max_left _ _)
    by_contra hlt
    have hlt' : -1 < u ∧ u < 1 := abs_lt.1 (not_le.1 hlt)
    have a := hF hlt'.1
    have b := hF hlt'.2
    have : |F u| < 1 := abs_lt.2 ⟨by linarith [(abs_le.1 h₁).1],
      by linarith [(abs_le.1 h₂).2]⟩
    exact this.ne (e ▸ c.symm)
  · exact c.le.trans (le_max_right _ _)

namespace Cobordism

variable {g h l f k m : ℕ} {M : Cobordism g f} {N : Cobordism h k} {K : Cobordism l m}

/-- **The sum along the side is associative**: the two bracketed sums of three cobordisms give
one class, the genera renamed. -/
theorem IsTensor.assoc {P₁ : Cobordism (g + h) (f + k)} {P : Cobordism (g + h + l) (f + k + m)}
    {Q₁ : Cobordism (h + l) (k + m)} {Q : Cobordism (g + (h + l)) (f + (k + m))}
    (hP₁ : IsTensor M N P₁) (hP : IsTensor P₁ K P) (hQ₁ : IsTensor N K Q₁)
    (hQ : IsTensor M Q₁ Q) :
    cast (congrArg₂ CobordismClass (Nat.add_assoc g h l) (Nat.add_assoc f k m)) (Quot.mk _ P) =
      Quot.mk _ Q := by
  obtain ⟨i₁, j₁, hi₁, hj₁, hc₁, hm₁, t1, t2, b1, b2, s1, s2⟩ := hP₁
  obtain ⟨i, j, hi, hj, hc, hm, u1, u2, c1, c2, r1, r2⟩ := hP
  obtain ⟨i₁', j₁', hi₁', hj₁', hc₁', hm₁', t1', t2', b1', b2', s1', s2'⟩ := hQ₁
  obtain ⟨i', j', hi', hj', hc', hm', u1', u2', c1', c2', r1', r2'⟩ := hQ
  have := M.compactSpace
  have := N.compactSpace
  have := K.compactSpace
  have := P₁.compactSpace
  have := Q₁.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := P₁.isTopologicalManifold.t2Space
  have := Q.isTopologicalManifold.t2Space
  have := Q₁.isTopologicalManifold.t2Space
  obtain ⟨u, uM, uN⟩ := exists_map_of_two_pieces hi₁.injective hj₁.injective hc₁ i'
    (j'.comp i₁') fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm₁ a b).1 e
      show i' _ = j' (i₁' _)
      rw [← s1' (leftFace y z) (leftFace y z) (sideLeftCoord_neg_one _).symm rfl rfl]
      exact (hm' _ _).2 ⟨y, z, rfl, rfl⟩
  obtain ⟨G, GP, GK⟩ := exists_map_of_two_pieces hi.injective hj.injective hc u (j'.comp j₁')
    fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm a b).1 e
      rw [s2 (rightFace y z) (rightFace y z) (sideRightCoord_one _).symm rfl rfl, uN]
      exact congrArg j' ((hm₁' _ _).2 ⟨y, z, rfl, rfl⟩)
  obtain ⟨v, vN, vK⟩ := exists_map_of_two_pieces hi₁'.injective hj₁'.injective hc₁'
    (i.comp j₁) j fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm₁' a b).1 e
      show i (j₁ _) = j _
      rw [← s2 (rightFace y z) (rightFace y z) (sideRightCoord_one _).symm rfl rfl]
      exact (hm _ _).2 ⟨y, z, rfl, rfl⟩
  obtain ⟨G', GM', GQ'⟩ := exists_map_of_two_pieces hi'.injective hj'.injective hc'
    (i.comp i₁) v
    fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hm' a b).1 e
      rw [s1' (leftFace y z) (leftFace y z) (sideLeftCoord_neg_one _).symm rfl rfl, vN]
      exact congrArg i ((hm₁ _ _).2 ⟨y, z, rfl, rfl⟩)
  have hleft : ∀ x, G' (G x) = x := fun x => by
    rcases hc.symm.subset (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases hc₁.symm.subset (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [GP, uM, GM']; rfl
      · rw [GP, uN, ContinuousMap.comp_apply, GQ', vN]; rfl
    · rw [GK, ContinuousMap.comp_apply, GQ', vK]
  have hright : ∀ x, G (G' x) = x := fun x => by
    rcases hc'.symm.subset (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [GM', ContinuousMap.comp_apply, GP, uM]
    · rcases hc₁'.symm.subset (mem_univ b) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [GQ', vN, ContinuousMap.comp_apply, GP, uN]; rfl
      · rw [GQ', vK, GK]; rfl
  refine mk_eq_of_rowMove (Nat.add_assoc g h l) (Nat.add_assoc f k m)
    (rowLeft g h l f k m) (rowRight g h l f k m) (fun i x hx => ?_) (fun i x hx => ?_)
    ⟨⟨G, G', hleft, hright⟩, G.continuous, G'.continuous⟩ (fun q' => ?_) (fun p' => ?_)
    fun q' => ?_
  · have := row_agree_or_offHandles g h l hx i
    fin_cases i <;> simpa [rowLeft, rowRight, sideLeftCoord, sideRightCoord] using this
  · have := row_agree_or_offHandles f k m hx i
    fin_cases i <;> simpa [rowLeft, rowRight, sideLeftCoord, sideRightCoord] using this
  · rcases (range_sumLeft_union_range_sumRight g (h + l)).symm.subset (mem_univ q') with
      ⟨y, rfl⟩ | ⟨y', rfl⟩
    · refine ⟨0, _, y.2.1, by simp [rowRight, sideLeftCoord, sumLeft, leftPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumLeft (g + h) l (sumLeft g h y) := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideLeftCoord, sumLeft, leftPoint])) e1 e2)
      show G _ = _
      rw [u1, GP, t1, uM, u1']
    rcases (range_sumLeft_union_range_sumRight h l).symm.subset (mem_univ y') with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨1, _, y.2.1,
        by simp [rowRight, sideLeftCoord, sideRightCoord, sumLeft, leftPoint, sumRight, rightPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumLeft (g + h) l (sumRight g h y) := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideLeftCoord, sideRightCoord, sumLeft, leftPoint, sumRight, rightPoint]))
        e1 e2)
      show G _ = _
      rw [u1, GP, t2, uN, u2', t1']; rfl
    · refine ⟨2, _, y.2.1, by simp [rowRight, sideRightCoord, sumRight, rightPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumRight (g + h) l y := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideRightCoord, sumRight, rightPoint])) e1 e2)
      show G _ = _
      rw [u2, GK, u2', t2']; rfl
  · rcases exists_sideLeftCoord_or_sideRightCoord g f (h + l) (k + m) p' with
      ⟨y, h0, h1, h2⟩ | ⟨y', h0, h1, h2⟩
    · refine ⟨0, _, (le_max_left _ _).trans y.2.1.le, by simpa [rowRight, h2] using h0,
        fun p e0 e1 e2 => ?_⟩
      have e0' : (p : Space) 0 = sideLeftCoord (g + h) (f + k) l m
          (sideLeftCoord g f h k ((y : Space) 0) ((y : Space) 2)) ((y : Space) 2) := by
        simpa [rowLeft, h2] using e0
      have hz : |(y : Space) 2| ≤ 1 := y.2.2
      have hu := abs_sideLeftCoord_le (g := g) (f := f) (h := h) (k := k)
        ((le_max_left _ _).trans y.2.1.le) hz
      let p₁ : sideFaces := ⟨_, side_mem_of_coord
        (F := fun u => sideLeftCoord (g + h) (f + k) l m u ((y : Space) 2))
        (strictMono_sideLeftCoord hz) (abs_sideLeftCoord_le (by simp) hz)
        (abs_sideLeftCoord_le (by simp) hz) hu e0'⟩
      show G _ = _
      rw [r1 p p₁ (e0'.trans (by simp [p₁, e2, h2])) rfl rfl, GP,
        s1 p₁ y rfl (e1.trans h1) (e2.trans h2), uM, r1' p' y h0 h1 h2]
    rcases exists_sideLeftCoord_or_sideRightCoord h k l m y' with
      ⟨y, k0, k1, k2⟩ | ⟨y, k0, k1, k2⟩
    · have ez : (p' : Space) 2 = (y : Space) 2 := h2.trans k2
      refine ⟨1, _, (le_max_left _ _).trans y.2.1.le,
        by simpa [rowRight, ez, k0, k2] using h0, fun p e0 e1 e2 => ?_⟩
      have e0' : (p : Space) 0 = sideLeftCoord (g + h) (f + k) l m
          (sideRightCoord g f h k ((y : Space) 0) ((y : Space) 2)) ((y : Space) 2) := by
        simpa [rowLeft, ez] using e0
      have hz : |(y : Space) 2| ≤ 1 := y.2.2
      have hu := abs_sideRightCoord_le (g := g) (f := f) (h := h) (k := k)
        ((le_max_left _ _).trans y.2.1.le) hz
      let p₁ : sideFaces := ⟨_, side_mem_of_coord
        (F := fun u => sideLeftCoord (g + h) (f + k) l m u ((y : Space) 2))
        (strictMono_sideLeftCoord hz) (abs_sideLeftCoord_le (by simp) hz)
        (abs_sideLeftCoord_le (by simp) hz) hu e0'⟩
      show G _ = _
      rw [r1 p p₁ (e0'.trans (by simp [p₁, e2, ez])) rfl rfl, GP,
        s2 p₁ y rfl ((e1.trans h1).trans k1) (e2.trans ez), uN, r2' p' y' h0 h1 h2,
        s1' y' y k0 k1 k2]
      rfl
    · have ez : (p' : Space) 2 = (y : Space) 2 := h2.trans k2
      refine ⟨2, _, (le_max_left _ _).trans y.2.1.le,
        by simpa [rowRight, ez, k0, k2] using h0, fun p e0 e1 e2 => ?_⟩
      show G _ = _
      rw [r2 p y (by simpa [rowLeft, ez] using e0) ((e1.trans h1).trans k1) (e2.trans ez), GK,
        r2' p' y' h0 h1 h2, s2' y' y k0 k1 k2]
      rfl
  · rcases (range_sumLeft_union_range_sumRight f (k + m)).symm.subset (mem_univ q') with
      ⟨y, rfl⟩ | ⟨y', rfl⟩
    · refine ⟨0, _, y.2.1, by simp [rowRight, sideLeftCoord, sumLeft, leftPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumLeft (f + k) m (sumLeft f k y) := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideLeftCoord, sumLeft, leftPoint])) e1 e2)
      show G _ = _
      rw [c1, GP, b1, uM, c1']
    rcases (range_sumLeft_union_range_sumRight k m).symm.subset (mem_univ y') with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨1, _, y.2.1,
        by simp [rowRight, sideLeftCoord, sideRightCoord, sumLeft, leftPoint, sumRight, rightPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumLeft (f + k) m (sumRight f k y) := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideLeftCoord, sideRightCoord, sumLeft, leftPoint, sumRight, rightPoint]))
        e1 e2)
      show G _ = _
      rw [c1, GP, b2, uN, c2', b1']; rfl
    · refine ⟨2, _, y.2.1, by simp [rowRight, sideRightCoord, sumRight, rightPoint],
        fun q e0 e1 e2 => ?_⟩
      obtain rfl : q = sumRight (f + k) m y := Subtype.ext (space_ext (e0.trans (by
        simp [rowLeft, sideRightCoord, sumRight, rightPoint])) e1 e2)
      show G _ = _
      rw [c2, GK, c2', b2']; rfl

end Cobordism

variable {g h l f k m : ℕ}

/-- **The tensor product of classes is associative**, the genera renamed. -/
theorem CobordismClass.tensor_assoc (a : CobordismClass g f) (b : CobordismClass h k)
    (c : CobordismClass l m) :
    cast (congrArg₂ CobordismClass (Nat.add_assoc g h l) (Nat.add_assoc f k m))
      (tensor (tensor a b) c) = tensor a (tensor b c) := by
  induction a using Quot.ind with | mk M => ?_
  induction b using Quot.ind with | mk N => ?_
  induction c using Quot.ind with | mk K => ?_
  obtain ⟨P₁, hP₁⟩ := Cobordism.exists_isTensor M N
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor P₁ K
  obtain ⟨Q₁, hQ₁⟩ := Cobordism.exists_isTensor N K
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isTensor M Q₁
  rw [tensor_mk hP₁, tensor_mk hP, tensor_mk hQ₁, tensor_mk hQ]
  exact Cobordism.IsTensor.assoc hP₁ hP hQ₁ hQ

/-- **The tensor product of Lagrangian classes is associative**, the genera renamed. -/
theorem LagrangianClass.tensor_assoc (a : LagrangianClass g f) (b : LagrangianClass h k)
    (c : LagrangianClass l m) :
    cast (congrArg₂ LagrangianClass (Nat.add_assoc g h l) (Nat.add_assoc f k m))
      (tensor (tensor a b) c) = tensor a (tensor b c) := by
  have key : ∀ {p q p' q' : ℕ} (e : p = p') (e' : q = q') (x : LagrangianClass p q),
      (cast (congrArg₂ LagrangianClass e e') x).1 =
        cast (congrArg₂ CobordismClass e e') x.1 := by
    rintro p q _ _ rfl rfl x
    rfl
  exact Subtype.ext ((key (Nat.add_assoc g h l) (Nat.add_assoc f k m) _).trans
    (CobordismClass.tensor_assoc a.1 b.1 c.1))

end FiniteTypeFoundations

end
