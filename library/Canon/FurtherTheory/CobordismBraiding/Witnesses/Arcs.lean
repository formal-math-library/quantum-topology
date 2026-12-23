/-
Arcs over the handles which the braiding of relative cobordisms carries along.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Crossing
import Canon.Lemmas.FurtherTheory.HandleSlide.NotSymmetric

/-!
# Arcs over crossing handles

An arc over a handle of the first surface, with its ends on the front edge of the square, can follow
the handle through the braiding, because the handle passes in front of the others.  An arc with its
ends on the back edge cannot: another handle is in the way.

## Main definitions

* `FurtherTheory.handleArc i ε`: the arc over handle `i` with its ends on the edge `ε`.
* `FurtherTheory.CarriesArc N ε a b`: the cobordism `N` carries the arc `a` to `b`.

## Main results

* `FurtherTheory.IsCobordismBraiding.carriesArc`: which arcs follow their handles.
* `FurtherTheory.IsCobordismBraiding.carriesArc_iff`: an arc with its ends on the other edge does
  not.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open RelativeCobordismCat

variable {n s t f g : ℕ} {e : ℝ} {ε : ℤˣ}

/-! ### The times of the three parts -/

theorem partTime_zero (k : ℕ) : partTime k 0 = 0 :=
  max_eq_left ((min_le_right _ _).trans (by simp))

section

variable {k l : ℕ} {τ r : I}

/-- In the part `k` its time runs. -/
theorem partTime_self (h : 3 * (τ : ℝ) = k + r) : partTime k τ = r := by
  rw [partTime, h, add_sub_cancel_left, min_eq_right r.2.2, max_eq_right r.2.1]

theorem partTime_of_lt (h : 3 * (τ : ℝ) = k + r) (hl : l < k) : partTime l τ = 1 := by
  have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
  rw [partTime, h, min_eq_left (by linarith [r.2.1]), max_eq_right zero_le_one]

theorem partTime_of_gt (h : 3 * (τ : ℝ) = k + r) (hl : k < l) : partTime l τ = 0 := by
  have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hl
  rw [partTime, h, max_eq_left ((min_le_right _ _).trans (by linarith [r.2.2]))]

theorem partTime_one (h : k ≤ 2) : partTime k 1 = 1 := by
  have h1 : 3 * ((1 : I) : ℝ) = (2 : ℕ) + (1 : I) := by norm_num
  rcases h.eq_or_lt with rfl | h
  exacts [partTime_self h1, partTime_of_lt h1 h]

end

theorem continuous_partTime (k : ℕ) : Continuous (partTime k) := by
  unfold partTime
  fun_prop

/-! ### Arcs over moved handles -/

/-- The arc over handle `i` of `F_n`, moved by the vector `v`: it comes from the edge with second
coordinate `e` straight to the handle, runs over it and returns to the edge. -/
def arcPoint (i : Fin n) (e : ℝ) (v : ℝ × ℝ) (u : I) : Space :=
  handlePoint i (v.1 - Real.cos (Real.pi * partTime 1 u) / 3)
    (v.2 + (e - v.2) * (1 - partTime 0 u + partTime 2 u)) (Real.sin (Real.pi * partTime 1 u) / 3)

theorem continuous_arcPoint (i : Fin n) (e : ℝ) :
    Continuous fun z : (ℝ × ℝ) × I => arcPoint i e z.1 z.2 := by
  have := continuous_partTime
  unfold arcPoint handlePoint
  fun_prop

/-- The ends of the arc lie on the edge. -/
theorem arcPoint_end (i : Fin n) (v : ℝ × ℝ) {u : I} (hu : u ∈ ({0, 1} : Set I)) :
    arcPoint i e v u 1 = e ∧ arcPoint i e v u 2 = 0 := by
  rcases hu with rfl | rfl
  · simp [arcPoint, handlePoint, partTime_zero]
  · simp [arcPoint, handlePoint, partTime_one]

theorem coreDistSq_arcPoint (i j : Fin n) (v w : ℝ × ℝ) (u : I) :
    coreDistSq n j (arcPoint i e v u - handleVector n w) =
      (√(((i : ℕ) + v.1 - ((j : ℕ) + w.1) - Real.cos (Real.pi * partTime 1 u) / 3) ^ 2 +
          (Real.sin (Real.pi * partTime 1 u) / 3) ^ 2) - 1 / 4) ^ 2 +
        (v.2 + (e - v.2) * (1 - partTime 0 u + partTime 2 u) - w.2) ^ 2 := by
  have h : handleCoord n j (arcPoint i e v u - handleVector n w) =
      (i : ℕ) + v.1 - ((j : ℕ) + w.1) - Real.cos (Real.pi * partTime 1 u) / 3 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [handleCoord, arcPoint, handlePoint, handleVector]
    field_simp
    ring
  rw [coreDistSq, h]
  simp [arcPoint, handlePoint, handleVector]

/-- **An arc over a moved handle** lies in the surface if no handle stands between this handle and
the edge. -/
theorem arcPoint_mem {d : Fin n → ℝ × ℝ} {i : Fin n} (he : e = 1 ∨ e = -1)
    (h0 : 0 ≤ (i : ℕ) + (d i).1) (h1 : (i : ℕ) + (d i).1 ≤ n - 1) (h2 : |(d i).2| ≤ 1)
    (h3 : ∀ j ≠ i, 1 ≤ |(i : ℕ) + (d i).1 - ((j : ℕ) + (d j).1)| ∨
      e * (d j).2 + 1 / 12 ≤ e * (d i).2) (u : I) :
    arcPoint i e (d i) u ∈ movedSurface d := by
  have hc := abs_le.1 (Real.abs_cos_le_one (Real.pi * partTime 1 u))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - partTime 0 u + partTime 2 u := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by linarith [(partTime_mem 0 u).2, (partTime_mem 2 u).1]
  have hw1 : w ≤ 1 := by linarith [partTime_anti (show 0 ≤ 2 by norm_num) u]
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hs : 0 ≤ Real.sin (Real.pi * partTime 1 u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (partTime_mem 1 u).1)
      (mul_le_of_le_one_right Real.pi_pos.le (partTime_mem 1 u).2)
  have h2' := abs_le.1 h2
  refine ⟨?_, ?_, div_nonneg hs (by norm_num), ?_⟩
  · show |2 * (((i : ℕ) : ℝ) + 1 + ((d i).1 - Real.cos (Real.pi * partTime 1 u) / 3)) /
      ((n : ℝ) + 1) - 1| ≤ 1
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> linarith
  · show |(d i).2 + (e - (d i).2) * (1 - partTime 0 u + partTime 2 u)| ≤ 1
    rw [← hw, abs_le]
    rcases he with rfl | rfl <;> constructor <;> nlinarith
  -- before and after the handle the arc lies in the square, outside the feet
  · have key : ∀ c : ℝ, |c| = 1 → Real.cos (Real.pi * partTime 1 u) = c →
        Real.sin (Real.pi * partTime 1 u) = 0 → arcPoint i e (d i) u 2 = 0 ∧
        ∀ j, (1 / 12) ^ 2 ≤ coreDistSq n j (arcPoint i e (d i) u - handleVector n (d j)) := by
      intro c hc' h h'
      refine ⟨by rw [← zero_div, ← h']; rfl, fun j => ?_⟩
      rw [coreDistSq_arcPoint, h, h', zero_div, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs, ← hw]
      have hc3 : |c / 3| = 1 / 3 := by rw [abs_div, hc']; norm_num
      rcases eq_or_ne j i with rfl | hj
      · rw [sub_self, zero_sub, abs_neg, hc3]
        nlinarith [sq_nonneg ((d j).2 + (e - (d j).2) * w - (d j).2)]
      rcases h3 j hj with h | h
      · have := abs_sub_abs_le_abs_sub ((i : ℕ) + (d i).1 - ((j : ℕ) + (d j).1)) (c / 3)
        nlinarith [sq_nonneg ((d i).2 + (e - (d i).2) * w - (d j).2)]
      · have hd : e * (d i).2 ≤ 1 := by rcases he with rfl | rfl <;> linarith
        have : 1 / 12 ≤ e * ((d i).2 + (e - (d i).2) * w - (d j).2) := by
          have : e * ((d i).2 + (e - (d i).2) * w - (d j).2) =
            e * (d i).2 + (1 - e * (d i).2) * w - e * (d j).2 := by linear_combination w * he2
          rw [this]
          nlinarith
        refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        have h4 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 12) this
        nlinarith
    rcases partTime_one_cases u with h | h | ⟨h, h'⟩
    · exact Or.inl (key 1 abs_one (by rw [h, mul_zero, Real.cos_zero])
        (by rw [h, mul_zero, Real.sin_zero]))
    · exact Or.inl (key (-1) (by simp) (by rw [h, mul_one, Real.cos_pi])
        (by rw [h, mul_one, Real.sin_pi]))
    · refine Or.inr ⟨i, ?_⟩
      rw [coreDistSq_arcPoint, h, h', sub_self, zero_sub, neg_sq,
        show (Real.cos (Real.pi * partTime 1 u) / 3) ^ 2 +
          (Real.sin (Real.pi * partTime 1 u) / 3) ^ 2 = (1 / 3) ^ 2 by
            linear_combination (1 / 9 : ℝ) * Real.sin_sq_add_cos_sq (Real.pi * partTime 1 u),
        Real.sqrt_sq (by norm_num)]
      norm_num

/-- Without a motion the surface is the standard one. -/
theorem movedSurface_zero : movedSurface (fun _ : Fin n => (0 : ℝ × ℝ)) = standardSurface n := by
  have h : handleVector n 0 = 0 := by
    ext j
    fin_cases j <;> simp [handleVector]
  simp only [movedSurface, standardSurface, h, sub_zero]

theorem one_le_abs_sub {i j : Fin n} (h : i ≠ j) : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_injective.ne h)))

theorem coe_units_eq (ε : ℤˣ) : ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem arcPoint_zero_mem (i : Fin n) (ε : ℤˣ) (u : I) :
    arcPoint i (ε : ℤ) 0 u ∈ standardSurface n := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact movedSurface_zero.subset (arcPoint_mem (d := 0) (coe_units_eq ε) (by simp)
    (by simp; linarith) (by simp) (fun j hj => Or.inl (by simpa using one_le_abs_sub hj.symm)) u)

/-- The arc over handle `i` of `F_n` with its ends on the edge of the square with second coordinate
`ε`: the front edge for `-1` and the back edge for `1`. -/
def handleArc (i : Fin n) (ε : ℤˣ) : C(I, standardSurface n) where
  toFun u := ⟨arcPoint i (ε : ℤ) 0 u, arcPoint_zero_mem i ε u⟩
  continuous_toFun :=
    ((continuous_arcPoint i (ε : ℤ)).comp (Continuous.prodMk_right 0)).subtype_mk _

/-- The cobordism `N` **carries** the arc `a` of its bottom surface to the arc `b` of its top
surface while the ends stay on the side face with second coordinate `ε`. -/
def CarriesArc (N : Cobordism g f) (ε : ℤˣ) (a : C(I, standardSurface f))
    (b : C(I, standardSurface g)) : Prop :=
  (N.bottom.comp a).HomotopicWith (N.top.comp b) fun γ =>
    ∀ u ∈ ({0, 1} : Set I), γ u ∈ N.side '' {p | (p : Space) 1 = (ε : ℤ)}

/-- Which arcs a cobordism carries depends on its class. -/
theorem CarriesArc.of_mk_eq {M N : Cobordism g f} {a : C(I, standardSurface f)}
    {b : C(I, standardSurface g)} (h : CarriesArc M ε a b)
    (e : CobordismClass.mk M = CobordismClass.mk N) : CarriesArc N ε a b := by
  obtain ⟨F⟩ := h
  obtain ⟨E, hE, -⟩ := Cobordism.equivalent_of_mk_eq e
  refine ⟨⟨⟨(E : C(M.carrier, N.carrier)).comp F.toContinuousMap, fun u => ?_, fun u => ?_⟩,
    fun τ u hu => ?_⟩⟩
  · exact (congrArg E (F.apply_zero u)).trans (hE _)
  · exact (congrArg E (F.apply_one u)).trans (hE _)
  · obtain ⟨p, hp, e⟩ := F.prop τ u hu
    exact ⟨p, hp, (hE _).symm.trans (congrArg E e)⟩

/-! ### The arcs follow the handles -/

theorem continuous_exchangePath (i : Fin (s + t)) : Continuous (exchangePath s t i) := by
  have := continuous_partTime
  unfold exchangePath
  split_ifs <;> fun_prop

/-- The handles stay in the square. -/
theorem exchangePath_mem (i : Fin (s + t)) (τ : I) :
    0 ≤ (i : ℕ) + (exchangePath s t i τ).1 ∧
      (i : ℕ) + (exchangePath s t i τ).1 ≤ ((s + t : ℕ) : ℝ) - 1 ∧
      |(exchangePath s t i τ).2| ≤ 1 := by
  have h0 := partTime_mem 0 τ
  have h1 := partTime_mem 1 τ
  have h2 := partTime_mem 2 τ
  have hi : ((i : ℕ) : ℝ) + 1 ≤ s + t := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have ht := mul_le_of_le_one_right (Nat.cast_nonneg t : (0 : ℝ) ≤ t) h1.2
  have ht0 := mul_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) h1.1
  have hs := mul_le_of_le_one_right (Nat.cast_nonneg s : (0 : ℝ) ≤ s) h1.2
  have hs0 := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) h1.1
  rw [exchangePath, Nat.cast_add]
  split_ifs with h
  · have h : ((i : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast h
    exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith [h0.2, h2.1], by linarith [h0.1, h2.2]⟩⟩
  · have h : (s : ℝ) ≤ (i : ℕ) := by exact_mod_cast not_lt.1 h
    exact ⟨by linarith, by linarith, by simp⟩

/-- Two first handles, or two last ones, stay apart. -/
theorem exchangePath_apart_of_iff {i j : Fin (s + t)} (hij : i ≠ j) (h : (i : ℕ) < s ↔ (j : ℕ) < s)
    (τ : I) :
    1 ≤ |(i : ℕ) + (exchangePath s t i τ).1 - ((j : ℕ) + (exchangePath s t j τ).1)| := by
  have e : (exchangePath s t i τ).1 = (exchangePath s t j τ).1 := by simp only [exchangePath, h]
  rw [e, add_sub_add_right_eq_sub]
  exact one_le_abs_sub hij

/-- A first handle and a last one are apart along the first axis unless the first one is in
front. -/
theorem exchangePath_apart {i j : Fin (s + t)} (hi : (i : ℕ) < s) (hj : s ≤ j) (τ : I) :
    1 ≤ |(i : ℕ) + (exchangePath s t i τ).1 - ((j : ℕ) + (exchangePath s t j τ).1)| ∨
      (exchangePath s t i τ).2 = -1 / 2 := by
  have hij : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hi.trans_le hj
  have hj' : ((j : ℕ) : ℝ) + 1 ≤ s + t := by exact_mod_cast j.isLt
  have hi' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [exchangePath, if_pos hi, if_neg hj.not_gt]
  rcases partTime_one_cases τ with h | h | ⟨h, h'⟩
  · exact Or.inl (le_abs.2 (Or.inr (by rw [h]; linarith)))
  · exact Or.inl (le_abs.2 (Or.inl (by rw [h]; linarith)))
  · exact Or.inr (by rw [h, h', zero_sub])

/-- The arcs over the first handles can follow them with their ends in front, those over the last
handles with their ends at the back. -/
theorem arcPoint_exchangePath_mem {i : Fin (s + t)} (h : (i : ℕ) < s ↔ ε = -1) (τ u : I) :
    arcPoint i (ε : ℤ) (exchangePath s t i τ) u ∈ movedSurface fun i => exchangePath s t i τ := by
  obtain ⟨h0, h1, h2⟩ := exchangePath_mem i τ
  refine arcPoint_mem (d := fun i => exchangePath s t i τ) (coe_units_eq ε) h0 h1 h2
    (fun j hj => ?_) u
  by_cases hij : (i : ℕ) < s ↔ (j : ℕ) < s
  · exact Or.inl (exchangePath_apart_of_iff hj.symm hij τ)
  by_cases hi : (i : ℕ) < s
  · have hj' : ¬ (j : ℕ) < s := fun hj' => hij (iff_of_true hi hj')
    refine (exchangePath_apart hi (not_lt.1 hj') τ).imp_right fun e => ?_
    rw [e, exchangePath, if_neg hj', h.1 hi]
    norm_num
  · have hj' : (j : ℕ) < s := by_contra fun hj' => hij (iff_of_false hi hj')
    refine (exchangePath_apart hj' (not_lt.1 hi) τ).imp (fun e => (abs_sub_comm _ _).le.trans' e)
      fun e => ?_
    rw [e, exchangePath, if_neg hi, (Int.units_eq_one_or ε).resolve_right fun e => hi (h.2 e)]
    norm_num

/-- In the end the arc lies over the handle which has taken the new place. -/
theorem arcPoint_exchangePath_one (i : Fin (s + t)) (e : ℝ) (u : I) :
    arcPoint i e (exchangePath s t i 1) u = arcPoint (finAddFlip i : Fin (t + s)) e 0 u := by
  have h : exchangePath s t i 1 = (((finAddFlip i : Fin (t + s)) : ℕ) - ((i : ℕ) : ℝ), 0) := by
    rw [exchangePath, partTime_one one_le_two, partTime_one le_rfl, partTime_one (Nat.zero_le 2)]
    obtain ⟨i, hi⟩ := i
    split_ifs with h
    · simp [finAddFlip_apply_mk_left h]
    · simp [finAddFlip_apply_mk_right (not_lt.1 h) hi, Nat.cast_sub (not_lt.1 h)]
  rw [h]
  ext k
  fin_cases k <;> simp [arcPoint, handlePoint]
  ring

/-- **The first handles pass in front**: the braiding carries the arcs over the first handles with
their ends on the front face, and those over the last handles with their ends on the back face. -/
theorem IsCobordismBraiding.carriesArc {c : of s ⊗ of t ⟶ of t ⊗ of s}
    (h : IsCobordismBraiding s t c) {N : Cobordism (t + s) (s + t)} (hN : CobordismClass.mk N = c)
    {i : Fin (s + t)} (hi : (i : ℕ) < s ↔ ε = -1) :
    CarriesArc N ε (handleArc i ε) (handleArc (finAddFlip i) ε) := by
  obtain ⟨M, H, hb, ht, hs, hM⟩ := h
  refine CarriesArc.of_mk_eq (M := M) ?_ (hM.trans hN.symm)
  let G : C(I × I, handleCrossing s t) := ⟨fun z =>
    ⟨(arcPoint i (ε : ℤ) (exchangePath s t i z.1) z.2, 2 * z.1 - 1), z.1, rfl,
      arcPoint_exchangePath_mem hi z.1 z.2⟩,
    (((continuous_arcPoint i (ε : ℤ)).comp (((continuous_exchangePath i).comp
      continuous_fst).prodMk continuous_snd)).prodMk (by fun_prop)).subtype_mk _⟩
  refine ⟨⟨⟨(H.symm : C(handleCrossing s t, M.carrier)).comp G, fun u => H.symm_apply_eq.2
    (Subtype.ext (Eq.trans ?_ (hb _).symm)), fun u => H.symm_apply_eq.2
    (Subtype.ext (Eq.trans ?_ (ht _).symm))⟩, fun τ u hu => ?_⟩⟩
  · refine Prod.ext ?_ (by simp [G])
    simp [G, exchangePath, partTime_zero]
    rfl
  · refine Prod.ext ?_ (by norm_num [G])
    exact arcPoint_exchangePath_one i _ u
  · obtain ⟨h1, h2⟩ := arcPoint_end i (e := (ε : ℤ)) (exchangePath s t i τ) hu
    have hx := (arcPoint_exchangePath_mem hi τ u).1
    refine ⟨⟨!₂[arcPoint i (ε : ℤ) (exchangePath s t i τ) u 0, (ε : ℤ), 2 * τ - 1], ?_, ?_⟩, rfl,
      (H.symm_apply_eq.2 (Subtype.ext (Eq.trans ?_ (hs _).symm))).symm⟩
    · show max |_| |((ε : ℤ) : ℝ)| = 1
      have hε : |((ε : ℤ) : ℝ)| = 1 := by rcases coe_units_eq ε with e | e <;> simp [e]
      rw [hε]
      exact max_eq_right hx
    · show |2 * (τ : ℝ) - 1| ≤ 1
      exact abs_le.2 ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩
    · refine Prod.ext ?_ rfl
      ext k
      fin_cases k
      exacts [rfl, h1, h2]

/-! ### The other arcs do not -/

section Transport

variable {G : Type} [Group G] {ρ : PathTransport (standardSurface n) G}
  {φ : standardSurface n ≃ₜ standardSurface n}

theorem max_abs_of_mem_edge {q : standardSurface n} (h : (q : Space) 1 = (ε : ℤ)) :
    max |(q : Space) 0| |(q : Space) 1| = 1 := by
  have h : |(q : Space) 1| = 1 := by rcases coe_units_eq ε with e | e <;> simp [h, e]
  rw [h, max_eq_right q.2.1]

/-- A map that fixes the rim keeps the transport along the edge. -/
theorem isPotentialOn_comap_of_fixesRim (hφ : FixesRim φ)
    (hρ : ρ.IsPotentialOn {q | (q : Space) 1 = (ε : ℤ)} fun _ => 1) :
    (ρ.comap (φ : C(standardSurface n, standardSurface n))).IsPotentialOn
      {q | (q : Space) 1 = (ε : ℤ)} fun _ => 1 := fun _ _ γ hγ =>
  (ρ.toFun_congr (γ.map φ.continuous) γ fun r => hφ _ (max_abs_of_mem_edge (hγ r))).trans (hρ γ hγ)

/-- An arc has the same transport as the arc to which a mapping cylinder carries it, if the
transport along the edge is trivial. -/
theorem CarriesArc.toFun_eq {hφ : FixesRim φ} {a b : C(I, standardSurface n)}
    (h : CarriesArc (Cobordism.mappingCylinder φ hφ) ε a b)
    (hρ : ρ.IsPotentialOn {q | (q : Space) 1 = (ε : ℤ)} fun _ => 1) :
    (ρ.comap ((φ : C(standardSurface n, standardSurface n)).comp b)).toFun .id =
      (ρ.comap a).toFun .id := by
  obtain ⟨F⟩ := h
  let H : a.Homotopy ((φ : C(standardSurface n, standardSurface n)).comp b) :=
    ⟨ContinuousMap.fst.comp F.toContinuousMap,
      fun u => congrArg Prod.fst ((F.apply_zero u).trans (Cobordism.mappingCylinder_bottom hφ _)),
      fun u => congrArg Prod.fst ((F.apply_one u).trans (Cobordism.mappingCylinder_top hφ _))⟩
  have hH : ∀ u ∈ ({0, 1} : Set I), ρ.toFun (H.evalAt u) = 1 := fun u hu => by
    refine (hρ (H.evalAt u) fun τ => ?_).trans (by simp)
    obtain ⟨p, hp, e⟩ := F.prop τ u hu
    have e : H (τ, u) = Cobordism.rimPoint p :=
      congrArg Prod.fst (e.symm.trans (Cobordism.mappingCylinder_side hφ p))
    show (H (τ, u) : Space) 1 = (ε : ℤ)
    rw [e, ← hp]
    simp [Cobordism.rimPoint, vertical]
  have key := congrArg (fun ω : PathTransport I G => ω.toFun .id) (ρ.comap_eq_gauge_of_homotopy H)
  simp only [PathTransport.gauge_toFun, hH 0 (Or.inl rfl), hH 1 (Or.inr rfl), inv_one, one_mul,
    mul_one] at key
  exact key

end Transport

namespace HandleTurn

variable {G : Type} [Group G]

/-- The arc over the first handle of `F_2` comes from the back edge, runs over the handle and
returns. -/
theorem toFun_handleArc (ρ : PathTransport (standardSurface 2) G) :
    (ρ.comap (handleArc (0 : Fin 2) 1)).toFun .id =
      (ρ.toFun (backPath abs_neg_third))⁻¹ * ρ.toFun archPath * ρ.toFun (backPath abs_third) := by
  let A := Path.id.map (handleArc (0 : Fin 2) 1).continuous
  let t₁ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let t₂ : I := ⟨2 / 3, by norm_num, by norm_num⟩
  have h1 : ∀ r : I, 3 * (Icc.convexComb 0 t₁ r : ℝ) = (0 : ℕ) + r := fun r => by
    simp [t₁]
    ring
  have h2 : ∀ r : I, 3 * (Icc.convexComb t₁ t₂ r : ℝ) = (1 : ℕ) + r := fun r => by
    simp [t₁, t₂]
    ring
  have h3 : ∀ r : I, 3 * (Icc.convexComb t₂ 1 r : ℝ) = (2 : ℕ) + r := fun r => by
    simp [t₂]
    ring
  have e1 : ρ.toFun (A.subpath 0 t₁) = (ρ.toFun (backPath abs_neg_third))⁻¹ := by
    rw [← ρ.toFun_symm]
    refine ρ.toFun_congr _ _ fun r => Subtype.ext ?_
    show arcPoint _ _ _ (Icc.convexComb 0 t₁ r) = handlePoint _ _ (1 - r : ℝ) _
    simp [arcPoint, partTime_self (h1 r), partTime_of_gt (h1 r)]
  have e2 : ρ.toFun (A.subpath t₁ t₂) = ρ.toFun archPath := by
    refine ρ.toFun_congr _ _ fun r => Subtype.ext ?_
    have hr := div_nonneg (sin_nonneg_of_unitInterval r) (by norm_num : (0 : ℝ) ≤ 3)
    show arcPoint _ _ _ (Icc.convexComb t₁ t₂ r) = parallelPoint _ _
    rw [parallelPoint, min_eq_left hr, max_eq_right hr]
    simp [arcPoint, partTime_self (h2 r), partTime_of_lt (h2 r), partTime_of_gt (h2 r), mul_sub,
      neg_div]
  have e3 : ρ.toFun (A.subpath t₂ 1) = ρ.toFun (backPath abs_third) := by
    refine ρ.toFun_congr _ _ fun r => Subtype.ext ?_
    show arcPoint _ _ _ (Icc.convexComb t₂ 1 r) = handlePoint _ _ _ _
    simp [arcPoint, partTime_self (h3 r), partTime_of_lt (h3 r), neg_div]
  have key := ρ.map_subpath_mul A 0 t₂ 1
  rw [← ρ.map_subpath_mul A 0 t₁ t₂, e1, e2, e3, Path.subpath_zero_one, ρ.map_cast] at key
  exact key.symm

end HandleTurn

open HandleTurn in
/-- **The first handle does not pass behind**: the braiding of two punctured tori carries an arc
over the first handle along if the ends of the arc are in front, but not if they are at the back. -/
theorem IsCobordismBraiding.carriesArc_iff {c : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (h : IsCobordismBraiding 1 1 c) {N : Cobordism 2 2} (hN : CobordismClass.mk N = c) :
    CarriesArc N ε (handleArc 0 ε) (handleArc 1 ε) ↔ ε = -1 := by
  refine ⟨fun hA => (Int.units_eq_one_or ε).resolve_left ?_, fun e =>
    h.carriesArc hN (i := 0) (iff_of_true one_pos e)⟩
  rintro rfl
  obtain ⟨d, hd, hc⟩ := isCobordismBraiding_iff.1 h
  rw [eqToHom_refl, Category.comp_id] at hc
  subst hc
  obtain ⟨φ, hφ, hc⟩ : IsExchange 2 0 1 1 d := hd
  obtain ⟨ρ, hρ⟩ := exists_isHandleTransport (G := Equiv.Perm (Fin 3)) (.swap 0 1) (.swap 1 2)
    (.swap 0 1)
  let Φ : C(standardSurface 2, standardSurface 2) := φ
  have h0 : ρ.IsPotentialOn {q | (q : Space) 1 = ((1 : ℤˣ) : ℤ)} fun _ => 1 :=
    hρ.1.mono fun q hq => ⟨(apply_two_of_rim q.2 (max_abs_of_mem_edge hq)).trans_lt (by norm_num),
      (by norm_num : -(1 / 12 : ℝ) < ((1 : ℤˣ) : ℤ)).trans_eq hq.symm⟩
  have h1 := isPotentialOn_comap_of_fixesRim hφ.fixesRim h0
  have h2 := isPotentialOn_comap_of_fixesRim hφ.fixesRim h1
  -- the exchange carries the first arc to the second by assumption, and the second to the first
  have k0 := (hA.of_mk_eq (hN.trans hc.symm)).toFun_eq h2
  have k1 := CarriesArc.toFun_eq (φ := φ.symm) (hφ := hφ.fixesRim.symm) (b := handleArc 0 1)
    (h.carriesArc (i := 1) (ε := 1) hc (by simp)) h1
  have hΦ : ∀ (ρ : PathTransport (standardSurface 2) (Equiv.Perm (Fin 3)))
      (A : C(I, standardSurface 2)), ((ρ.comap Φ).comap
        ((φ.symm : C(standardSurface 2, standardSurface 2)).comp A)).toFun .id =
        (ρ.comap A).toFun .id := fun ρ A =>
    ρ.toFun_congr _ _ fun t => φ.apply_symm_apply (A t)
  have key := k0.symm.trans ((hΦ _ _).trans (k1.symm.trans (hΦ _ _)))
  -- but two exchanges conjugate the arc by a loop round the second handle
  have hψ := hφ.trans hφ exchangePlaces_two_one
  have g1 : ∀ {ξ : ℝ} (hξ : |ξ| = 1 / 3), ((ρ.comap Φ).comap Φ).toFun (backPath hξ) = _ :=
    hρ.toFun_backPath hψ
  have g2 : ((ρ.comap Φ).comap Φ).toFun archPath = _ :=
    (ρ.toFun_congr _ _ (map_archPath hψ)).trans hρ.toFun_archPath
  have g3 : ∀ {ξ : ℝ} (hξ : |ξ| = 1 / 3), ρ.toFun (backPath hξ) = 1 := fun hξ =>
    hρ.toFun_eq_one _ fun r => ⟨rfl, r.2.1⟩
  rw [toFun_handleArc, toFun_handleArc, g1, g1, g2, g3, g3, hρ.toFun_archPath] at key
  exact absurd key (by decide)

end FurtherTheory

end
