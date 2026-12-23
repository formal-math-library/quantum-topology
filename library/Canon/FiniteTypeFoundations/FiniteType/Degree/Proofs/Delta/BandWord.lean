/-
The word of a band in which a braid word is drawn between vertical strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Member
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Word
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# The word of a band

A tangle which consists, in a band of levels, of vertical strands and of the strands of a braid
word drawn in the place of the middle ones reads the slabs of the braid word there.

## Main results

* `FiniteTypeFoundations.HasBandStrands.isWordIn`.
-/

open Set TangleB
open Autonomous.WordCat (Slab IsPath)
open Canon (BraidWord)
open Canon.BraidWord (Layer)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The horizontal place at the height `z` of the strand with the number `i` of a band in which
the braid word `w` is drawn from the strand `p₀` on between the heights `ζ` and `ζ + δ`. -/
def bandStrand {n : ℕ} (ε ζ δ : ℝ) (p₀ : ℕ) (w : BraidWord n) (i : ℕ) (z : ℝ) : ℝ × ℝ :=
  if h : p₀ ≤ i ∧ i < p₀ + n then
    (ε * ((p₀ : ℝ) + 1) + ε * Layer.x (Layer.ofWord w) ⟨i - p₀, by omega⟩
        (w.length * (1 - (z - ζ) / δ)),
      ε * Layer.y (Layer.ofWord w) ⟨i - p₀, by omega⟩ (w.length * (1 - (z - ζ) / δ)))
  else (windowPlace ε p₀ n i, 0)

/-- In the band the tangle consists of the strands `bandStrand` with the directions `col`. -/
def HasBandStrands {a c n : ℕ} (T : TangleB a c) (ε ζ δ : ℝ) (p₀ : ℕ) (w : BraidWord n)
    (col : List Bool) : Prop :=
  ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ∈ Icc (ζ - δ) (ζ + 2 * δ) →
    (q ∈ T.orientedCarrier ↔ ∃ i : Fin col.length, ∃ k : ℝ, 0 < k ∧
      q = (((bandStrand ε ζ δ p₀ w i q.1.2.2).1, (bandStrand ε ζ δ p₀ w i q.1.2.2).2, q.1.2.2),
        (if col[i] then -k else k) • ((deriv (bandStrand ε ζ δ p₀ w i) q.1.2.2).1,
          (deriv (bandStrand ε ζ δ p₀ w i) q.1.2.2).2, (1 : ℝ))))

variable {n : ℕ} {ε ζ δ : ℝ} {p₀ : ℕ} {w : BraidWord n}

theorem bandStrand_mid (w : BraidWord n) (p : Fin n) (z : ℝ) :
    bandStrand ε ζ δ p₀ w (p₀ + p) z =
      (ε * ((p₀ : ℝ) + 1) + ε * Layer.x (Layer.ofWord w) p (w.length * (1 - (z - ζ) / δ)),
        ε * Layer.y (Layer.ofWord w) p (w.length * (1 - (z - ζ) / δ))) := by
  rw [bandStrand, dif_pos ⟨Nat.le_add_right _ _, by omega⟩]
  simp

theorem bandStrand_out {i : ℕ} (h : ¬(p₀ ≤ i ∧ i < p₀ + n)) (z : ℝ) :
    bandStrand ε ζ δ p₀ w i z = (windowPlace ε p₀ n i, 0) := by
  rw [bandStrand, dif_neg h]

theorem contDiff_bandStrand (i : ℕ) : ContDiff ℝ ∞ (bandStrand ε ζ δ p₀ w i) := by
  by_cases h : p₀ ≤ i ∧ i < p₀ + n
  · have hu : ContDiff ℝ ∞ fun z : ℝ => (w.length : ℝ) * (1 - (z - ζ) / δ) := by fun_prop
    rw [show bandStrand ε ζ δ p₀ w i = _ from funext fun z => dif_pos h]
    exact (contDiff_const.add (contDiff_const.mul ((Layer.contDiff_x _ _).comp hu))).prodMk
      (contDiff_const.mul ((Layer.contDiff_y _ _).comp hu))
  · rw [show bandStrand ε ζ δ p₀ w i = fun _ => (windowPlace ε p₀ n i, 0) from
      funext (bandStrand_out h)]
    exact contDiff_const

/-- The strands of a braid word stay over their places and within distance one half. -/
theorem layer_mem (w : BraidWord n) (p : Fin n) (u : ℝ) :
    (1 ≤ Layer.x (Layer.ofWord w) p u ∧ Layer.x (Layer.ofWord w) p u ≤ n) ∧
      |Layer.y (Layer.ofWord w) p u| ≤ 1 / 2 := by
  rw [Layer.x_ofWord, Layer.y_ofWord]
  exact Canon.BraidWord.strand_mem_box w p u

/-- **The word of a band** is that of the braid drawn in it. -/
theorem HasBandStrands.isWordIn {a c : ℕ} {T : TangleB a c} {l r : List Bool}
    {colm : Fin n → Bool}
    (h : HasBandStrands T ε ζ δ l.length w (l ++ List.ofFn colm ++ r))
    (hn : 1 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hεW : ε * (((l ++ List.ofFn colm ++ r).length : ℝ) + 4) ≤ T.width) (hδ : 0 < δ) :
    T.IsWordIn 0 T.width (ζ - δ) (ζ + 2 * δ) [] (braidSlabs l r w colm) := by
  set col := l ++ List.ofFn colm ++ r with hcol
  set L := col.length with hL
  have hLeq : L = l.length + n + r.length := by simp [L, col]
  let P : Fin L → ℝ → ℝ × ℝ := fun i z => bandStrand ε ζ δ l.length w i (z + (ζ - δ))
  have hP : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    (contDiff_bandStrand _).comp (contDiff_id.add contDiff_const)
  have hx : ∀ (i : ℕ) z, i < L →
      (i < l.length → (bandStrand ε ζ δ l.length w i z).1 < ε * ((l.length : ℝ) + 1) + ε ∧
        bandStrand ε ζ δ l.length w i z = (windowPlace ε l.length n i, 0)) ∧
      (l.length + n ≤ i →
        ε * ((l.length : ℝ) + 1) + ε * n < (bandStrand ε ζ δ l.length w i z).1 ∧
        bandStrand ε ζ δ l.length w i z = (windowPlace ε l.length n i, 0)) ∧
      0 < (bandStrand ε ζ δ l.length w i z).1 ∧
      (bandStrand ε ζ δ l.length w i z).1 < T.width ∧
      |(bandStrand ε ζ δ l.length w i z).2| < 1 := by
    intro i z hi
    have hiL : ((i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hi
    have hLr : (L : ℝ) = l.length + n + r.length := by exact_mod_cast hLeq
    have h' : ε * ((L : ℝ) + 4) ≤ T.width := hεW
    have hr0 := (r.length).cast_nonneg (α := ℝ)
    by_cases hm : l.length ≤ i ∧ i < l.length + n
    · obtain ⟨⟨b1, b2⟩, b3⟩ := layer_mem w ⟨i - l.length, by omega⟩
        (w.length * (1 - (z - ζ) / δ))
      rw [bandStrand, dif_pos hm]
      refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left b1 hε.le
        have : 0 < ε * ((l.length : ℝ) + 1) := mul_pos hε (by positivity)
        simp only
        linarith
      · have := mul_le_mul_of_nonneg_left b2 hε.le
        simp only
        nlinarith
      · rw [abs_mul, abs_of_pos hε]
        nlinarith [abs_nonneg (Layer.y (Layer.ofWord w) ⟨i - l.length, by omega⟩
          (w.length * (1 - (z - ζ) / δ)))]
    · rw [bandStrand_out hm]
      refine ⟨fun h => ⟨?_, rfl⟩, fun h => ⟨?_, rfl⟩, ?_, ?_, by simp⟩
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ l.length := by exact_mod_cast h
        simp only [windowPlace]
        rw [if_neg (by omega), if_neg (by omega)]
        nlinarith
      · have h' : ((l.length : ℝ) + n) ≤ (i : ℕ) := by exact_mod_cast h
        simp only [windowPlace]
        rw [if_pos (by omega), if_pos h]
        nlinarith
      · exact mul_pos hε (by positivity)
      · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hε) h'
        split_ifs <;> linarith
  have hmid : ∀ (p : Fin n) z, P ⟨l.length + p, by omega⟩ z =
      (ε * ((l.length : ℝ) + 1) +
          ε * Layer.x (Layer.ofWord w) p (w.length * (1 - (z - δ) / δ)),
        ε * Layer.y (Layer.ofWord w) p (w.length * (1 - (z - δ) / δ))) := fun p z => by
    rw [show (z - δ) / δ = (z + (ζ - δ) - ζ) / δ by ring]
    exact bandStrand_mid w p _
  have hflat : ∀ (i : ℕ) z, z ∉ Ioo ζ (ζ + δ) → (bandStrand ε ζ δ l.length w i z).2 = 0 := by
    intro i z hz
    by_cases hm : l.length ≤ i ∧ i < l.length + n
    · rw [bandStrand, dif_pos hm]
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      rcases hz with hz | hz
      · rw [Layer.y_below _ _ ?_, mul_zero]
        rw [Layer.ofWord, List.length_map]
        refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
        have : (z - ζ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        linarith
      · rw [Layer.y_above _ _ ?_, mul_zero]
        refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
        have : 1 ≤ (z - ζ) / δ := (one_le_div hδ).2 (by linarith)
        linarith
    · rw [bandStrand_out hm]
  have hG : IsGraphBraid T.width (3 * δ) P := by
    refine ⟨T.width_pos, by positivity, hP, fun i z _ => ?_, fun i => ?_, fun i => ?_,
      fun i j z _ e => ?_⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hx i (z + (ζ - δ)) i.2
      exact ⟨h1, h2, (abs_lt.1 h3).1, (abs_lt.1 h3).2⟩
    · exact hflat _ _ fun h => by linarith [h.1]
    · exact hflat _ _ fun h => by linarith [h.2]
    · have ex := congrArg Prod.fst e
      have hl := fun k : Fin L => (hx k (z + (ζ - δ)) k.2)
      have hbound : ∀ k : Fin L, l.length ≤ (k : ℕ) → (k : ℕ) < l.length + n →
          ε * ((l.length : ℝ) + 1) + ε ≤ (P k z).1 ∧
            (P k z).1 ≤ ε * ((l.length : ℝ) + 1) + ε * n := fun k h1 h2 => by
        obtain ⟨⟨b1, b2⟩, -⟩ := layer_mem w ⟨k - l.length, by omega⟩
          (w.length * (1 - (z + (ζ - δ) - ζ) / δ))
        simp only [P, bandStrand, dif_pos (And.intro h1 h2)]
        constructor <;> nlinarith
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hεn : ε ≤ ε * n := le_mul_of_one_le_right hε.le hn'
      rcases lt_or_ge (i : ℕ) l.length with hi | hi <;>
        rcases lt_or_ge (j : ℕ) l.length with hj | hj
      · refine Fin.ext ?_
        by_contra hne
        simp only [P, ((hl i).1 hi).2, ((hl j).1 hj).2] at ex
        rcases lt_or_gt_of_ne hne with h | h <;> linarith [windowPlace_lt hε l.length n h]
      · rcases lt_or_ge (j : ℕ) (l.length + n) with hj' | hj'
        · linarith [((hl i).1 hi).1, (hbound j hj hj').1]
        · linarith [((hl i).1 hi).1, ((hl j).2.1 hj').1]
      · rcases lt_or_ge (i : ℕ) (l.length + n) with hi' | hi'
        · linarith [((hl j).1 hj).1, (hbound i hi hi').1]
        · linarith [((hl j).1 hj).1, ((hl i).2.1 hi').1]
      · rcases lt_or_ge (i : ℕ) (l.length + n) with hi' | hi' <;>
          rcases lt_or_ge (j : ℕ) (l.length + n) with hj' | hj'
        · obtain ⟨p, hp⟩ : ∃ p : Fin n, i = ⟨l.length + p, by omega⟩ :=
            ⟨⟨i - l.length, by omega⟩, Fin.ext (by simp; omega)⟩
          obtain ⟨q, hq⟩ : ∃ q : Fin n, j = ⟨l.length + q, by omega⟩ :=
            ⟨⟨j - l.length, by omega⟩, Fin.ext (by simp; omega)⟩
          rw [hp, hq, hmid, hmid, Prod.mk.injEq] at e
          have e1 := mul_left_cancel₀ hε.ne' (add_left_cancel e.1)
          have e2 := mul_left_cancel₀ hε.ne' e.2
          rw [Layer.x_ofWord, Layer.x_ofWord] at e1
          rw [Layer.y_ofWord, Layer.y_ofWord] at e2
          have := Canon.BraidWord.strandXY_injective w e1 e2
          rw [hp, hq, this]
        · linarith [((hl j).2.1 hj').1, (hbound i hi hi').2]
        · linarith [((hl i).2.1 hi').1, (hbound j hj hj').2]
        · refine Fin.ext ?_
          by_contra hne
          simp only [P, ((hl i).2.1 hi').2, ((hl j).2.1 hj').2] at ex
          rcases lt_or_gt_of_ne hne with h | h <;> linarith [windowPlace_lt hε l.length n h]
  let lI : List (Fin L) := List.ofFn fun i : Fin l.length => ⟨i, by omega⟩
  let rI : List (Fin L) := List.ofFn fun i : Fin r.length => ⟨l.length + n + i, by omega⟩
  let e : Fin n → Fin L := fun p => ⟨l.length + p, by omega⟩
  let d : Fin L → Bool := fun i => col[i]
  have hdl : lI.map d = l := by
    refine List.ext_getElem (by simp [lI]) fun i h1 h2 => ?_
    simp [lI, d, col, List.getElem_append, h2]
  have hdr : rI.map d = r := by
    refine List.ext_getElem (by simp [rI]) fun i h1 h2 => ?_
    simp [rI, d, col, List.getElem_append, show ¬l.length + n + i < l.length by omega,
      show ¬l.length + n + i - l.length < n by omega,
      show l.length + n + i - l.length - n = i by omega]
  have hde : d ∘ e = colm := by
    funext p
    simp [d, e, col, List.getElem_append]
  have hword := isMorseWord_tangle_strands hn w hG d lI rI e hε hδ (c := δ) hδ.le (by linarith)
    hmid (fun z _ => ⟨?_, fun i hi => ?_⟩) (fun z _ => ⟨?_, fun i hi => ?_⟩) fun i => ?_
  · rw [hdl, hdr, hde] at hword
    have hband : ∀ p v, 0 ≤ p.2.2 → p.2.2 ≤ 3 * δ →
        ((p, v) ∈ (hG.tangle d).orientedCarrier ↔ (p + (0, 0, ζ - δ), v) ∈ T.orientedCarrier) := by
      rintro ⟨x, y, z⟩ v hz0 hz1
      rw [hG.orientedCarrier_tangle d, mem_iUnion,
        h ((x, y, z) + (0, 0, ζ - δ), v) ⟨by simp; linarith, by simp; linarith⟩]
      have hd : ∀ i : Fin L, deriv (P i) z = deriv (bandStrand ε ζ δ l.length w i) (z + (ζ - δ)) :=
        fun i => deriv_comp_add_const (bandStrand ε ζ δ l.length w i) (ζ - δ) z
      refine exists_congr fun i => ?_
      constructor
      · rintro ⟨z', -, k, hk, eq⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj eq
        obtain ⟨rfl, rfl, rfl⟩ : x = (P i z').1 ∧ y = (P i z').2 ∧ z = z' := by
          simpa using e1
        exact ⟨k, hk, by simp [e2, hd, P, d]⟩
      · rintro ⟨k, hk, eq⟩
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at eq
        obtain ⟨⟨rfl, rfl, -⟩, e2⟩ := eq
        exact ⟨z, ⟨hz0, hz1⟩, k, hk, by simp [e2, hd, P, d]⟩
    have key := IsWordIn.of_orientedCarrier (S := T) (d := ζ - δ) hword le_rfl
      (le_of_eq rfl) fun p v h1 h2 => hband p v h1 (h2.trans (le_of_eq (hG.tangle_height d)))
    rw [hG.tangle_height, hG.tangle_width, zero_add,
      show 3 * δ + (ζ - δ) = ζ + 2 * δ by ring] at key
    exact key
  · refine List.pairwise_ofFn.2 fun i k hik => ?_
    simp only [P]
    rw [((hx (i : ℕ) _ (by omega)).1 i.2).2, ((hx (k : ℕ) _ (by omega)).1 k.2).2]
    exact windowPlace_lt hε _ _ hik
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hi
    exact ((hx (k : ℕ) _ (by omega)).1 k.2).1
  · refine List.pairwise_ofFn.2 fun i k hik => ?_
    simp only [P]
    rw [((hx (l.length + n + i) _ (by omega)).2.1 (Nat.le_add_right _ _)).2,
      ((hx (l.length + n + k) _ (by omega)).2.1 (Nat.le_add_right _ _)).2]
    exact windowPlace_lt hε _ _ (by simpa using hik)
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hi
    exact ((hx (l.length + n + k) _ (by omega)).2.1 (Nat.le_add_right _ _)).1
  · rcases lt_or_ge (i : ℕ) l.length with hi | hi
    · exact Or.inl (List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩)
    rcases lt_or_ge (i : ℕ) (l.length + n) with hi' | hi'
    · exact Or.inr (Or.inr ⟨⟨i - l.length, by omega⟩, Fin.ext (by simp [e]; omega)⟩)
    · exact Or.inr (Or.inl (List.mem_ofFn.2
        ⟨⟨i - (l.length + n), by omega⟩, Fin.ext (by simp; omega)⟩))

end FiniteTypeFoundations

end
