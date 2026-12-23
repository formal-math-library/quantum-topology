/-
Regular diagrams on the boundary of the cube are tame.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkVolume
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellOrientation
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular

/-!
# Tame diagrams on the boundary of the cube

A steady diagram on the boundary of the cube that shows bulk on the faces of the first coordinate,
and lines and creases on the horizontal faces only, the creases turning within their faces, is
tame for the outward normal, so spheres with a chart on it have cylinders in shells.

## Main results

* `DefectTQFT.IsSteady.isTame_cubeBoundary`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L}

/-- A small step along a direction of weight zero stays among the positive weights. -/
theorem exists_pos_weights {k : ℕ} {w b : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k))
    (h0 : ∀ a, 0 < w a) (hb : ∑ a, b a = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (-ε) ε, w + t • b ∈ stdSimplex ℝ (Fin k) ∧
      ∀ a, 0 < (w + t • b) a := by
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, 0 < (w + t • b) a :=
    eventually_all.2 fun a => ((by fun_prop : Continuous fun t : ℝ => (w + t • b) a).tendsto'
      0 (w a)
      (by simp)).eventually_const_lt (h0 a)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
  have h : ∀ a, 0 < (w + t • b) a := hball (by
    rw [Real.dist_0_eq_abs]; exact lt_of_le_of_lt (abs_le.2 ht) (half_lt_self hε))
  exact ⟨⟨fun a => (h a).le, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb, hw.2]⟩, h⟩

/-- On the open hull of a tuple in the boundary the extreme coordinates are the same
everywhere. -/
theorem coord_eq_iff_of_hull {k : ℕ} {q : Fin k → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) → ∑ a, w a • q a ∈ cubeBoundary)
    {w w' : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k)) (hw' : w' ∈ stdSimplex ℝ (Fin k))
    (h0 : ∀ a, 0 < w a) (h0' : ∀ a, 0 < w' a) (i : Fin 3) (one : Bool) :
    (∑ a, w a • q a) i = (if one then 1 else 0) ↔
      (∑ a, w' a • q a) i = if one then 1 else 0 := by
  suffices key : ∀ {w w' : Fin k → ℝ}, w ∈ stdSimplex ℝ (Fin k) → w' ∈ stdSimplex ℝ (Fin k) →
      (∀ a, 0 < w a) → (∀ a, 0 < w' a) → (∑ a, w a • q a) i = (if one then 1 else 0) →
      (∑ a, w' a • q a) i = if one then 1 else 0 from
    ⟨key hw hw' h0 h0', key hw' hw h0' h0⟩
  intro w w' hw hw' h0 h0' h
  have hb : ∑ a, (w - w') a = 0 := by simp [Finset.sum_sub_distrib, hw.2, hw'.2]
  obtain ⟨ε, hε, hs⟩ := exists_pos_weights hw h0 hb
  obtain ⟨hs₁, hs₂⟩ := hs ε ⟨by linarith, le_rfl⟩
  have h1 := (hq _ hs₁ hs₂).1 i
  have h2 := (hq w' hw' h0').1 i
  have e : (∑ a, (w + ε • (w - w')) a • q a) i =
      (∑ a, w a • q a) i + ε * ((∑ a, w a • q a) i - (∑ a, w' a • q a) i) := by
    simp [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      smul_sub, Finset.sum_apply, Finset.mul_sum, mul_sub]
  rw [e, h] at h1
  cases one <;> simp at h1 h2 ⊢ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- A segment of the surface through a crease turning within its horizontal face keeps the middle
coordinate. -/
theorem eq_of_crease_of_hull {x : L 2} {q : Fin 2 → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin 2), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ cubeBoundary ∧ (μ (∑ a, w a • q a)).stratum = ⟨2, x⟩)
    {w : Fin 2 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 2)) (h0 : ∀ a, 0 < w a) {p : Fin 3 → ℝ}
    (hp : ∑ a, w a • q a = p) (h2 : p 2 = 0 ∨ p 2 = 1)
    (ht : IsDrawingTurn {r | ![r 0, r 1, p 2] ∈ cubeBoundary} (fun r => μ ![r 0, r 1, p 2]) p) :
    q 1 1 = q 0 1 := by
  obtain ⟨one, hone⟩ : ∃ one : Bool, p 2 = if one then 1 else 0 :=
    h2.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  by_contra hne
  set w' : Fin 3 → ℝ := ![w 0 / 2, w 1, w 0 / 2] with hw'
  have hsum : ∀ v : Fin 3 → ℝ, ∑ a, v a • (![q 0 - Pi.single 2 1, q 1, q 0 + Pi.single 2 1] :
      Fin 3 → Fin 3 → ℝ) a =
      (∑ a, (![v 0 + v 2, v 1] : Fin 2 → ℝ) a • q a) + (v 2 - v 0) • Pi.single 2 1 := fun v => by
    simp [Fin.sum_univ_three, Fin.sum_univ_two]
    module
  refine not_isTurn_of_det_ne (x := x) (q := ![q 0 - Pi.single 2 1, q 1, q 0 + Pi.single 2 1])
    (X := {r | ![r 0, r 1, p 2] ∈ cubeBoundary}) (μ := fun r => μ ![r 0, r 1, p 2])
    (fun v hv hv0 => ?_) ?_ (w := w') ⟨?_, ?_⟩ ?_ ?_
  · set v' : Fin 2 → ℝ := ![v 0 + v 2, v 1]
    have hv' : v' ∈ stdSimplex ℝ (Fin 2) := ⟨fun a => by
      fin_cases a <;> simp [v'] <;> linarith [hv.1 0, hv.1 1, hv.1 2], by
        simp [v', Fin.sum_univ_two]; linarith [hv.2, Fin.sum_univ_three v]⟩
    have hv0' : ∀ a, 0 < v' a := fun a => by
      fin_cases a <;> simp [v'] <;> linarith [hv0 0, hv0 1, hv0 2]
    have hz := (coord_eq_iff_of_hull (fun u hu hu0 => (hq u hu hu0).1) hw hv' h0 hv0' 2 one).1
      (hp ▸ hone)
    rw [hsum v]
    set P : Fin 3 → ℝ := ∑ a, v' a • q a + (v 2 - v 0) • Pi.single 2 1 with hP
    have e : (![P 0, P 1, p 2] : Fin 3 → ℝ) =
        ∑ a, v' a • q a := by
      funext j
      fin_cases j
      · simp [hP]
      · simp [hP]
      · exact hone.trans hz.symm
    show ![P 0, P 1, p 2] ∈ cubeBoundary ∧ (μ ![P 0, P 1, p 2]).stratum = _
    rw [e]
    exact hq v' hv' hv0'
  · simp [hne, sub_eq_zero]
  · intro a; fin_cases a <;> simp [hw'] <;> linarith [h0 0, h0 1]
  · simp [hw', Fin.sum_univ_three]; linarith [hw.2, Fin.sum_univ_two w]
  · intro a; fin_cases a <;> simp [hw'] <;> linarith [h0 0, h0 1]
  · rw [hsum w', ← hp] at *
    convert ht using 2
    simp [hw', Fin.sum_univ_two]

/-- A steady diagram on the boundary with bulk on the faces of the first coordinate, and lines and
turning creases on the horizontal faces only, is tame. -/
theorem IsSteady.isTame_cubeBoundary (h : IsSteady cubeBoundary μ)
    (hfin : ∀ y z, {q ∈ cubeBoundary | q 1 = y ∧ q 2 = z ∧ (μ q).stratum.1 = 2}.Finite)
    (hbulk : ∀ q ∈ cubeBoundary, q 0 = 0 ∨ q 0 = 1 → (μ q).stratum.1 = 3)
    (hline : ∀ q ∈ cubeBoundary, (μ q).stratum.1 = 1 → q 2 = 0 ∨ q 2 = 1)
    (hfold : ∀ p ∈ cubeBoundary, ∀ x, μ p = .crease x → (p 2 = 0 ∨ p 2 = 1) ∧
      IsDrawingTurn {r | ![r 0, r 1, p 2] ∈ cubeBoundary} (fun r => μ ![r 0, r 1, p 2]) p) :
    IsTame cubeBoundary μ (fun q => [cubeOutward q]) 1 where
  isVolume σ k q W hq hW hW0 := by
    have hq' : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
        ∑ a, w a • q a ∈ cubeBoundary ∧ (μ (∑ a, w a • q a)).stratum = σ := fun w hw hw0 =>
      ⟨(hq w hw hw0).1, Option.some_inj.1 (hq w hw hw0).2⟩
    have outward : ∀ {w w' : Fin k → ℝ}, w ∈ stdSimplex ℝ (Fin k) → w' ∈ stdSimplex ℝ (Fin k) →
        (∀ a, 0 < w a) → (∀ a, 0 < w' a) →
        cubeOutward (∑ a, w a • q a) = cubeOutward (∑ a, w' a • q a) := fun hw hw' hw0 hw0' => by
      have key := fun i one => coord_eq_iff_of_hull (fun v hv hv0 => (hq' v hv hv0).1) hw hw' hw0
        hw0' i one
      have h21 := key 2 true
      have h20 := key 2 false
      have h11 := key 1 true
      have h10 := key 1 false
      have h01 := key 0 true
      simp only [if_true, Bool.false_eq_true, if_false] at h21 h20 h11 h10 h01
      simp only [cubeOutward, h21, h20, h11, h10, h01]
    by_cases hgood : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
        ∀ x, μ (∑ a, w a • q a) ≠ .crease x
    · exact markVolume_means μ _ (fun w hw w' hw' hw0 hw0' => ⟨h.eq_of_hull hq' hgood hw hw' hw0
        hw0', congrArg (fun n => [n]) (outward hw hw' hw0 hw0')⟩) hW hW0
    -- around a crease all values vanish
    simp only [not_forall, not_not] at hgood
    obtain ⟨w, hw, hw0, x, hx⟩ := hgood
    obtain rfl : (⟨2, x⟩ : Σ i, L i) = σ := by
      have := (hq' w hw hw0).2; rwa [hx] at this
    rcases k with _ | k
    · simp [markVolume]
    set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
    have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
    have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
    have zero : ∀ V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, (∀ i, ∑ j, V i j = 1) →
        ∀ u ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < u a) →
        ∑ a, e a • ∑ j, V a j • q j = ∑ a, u a • q a →
        markVolume μ (fun q => [cubeOutward q]) (k + 1) (fun i => ∑ j, V i j • q j) = 0 := by
      intro V hV u hu hu0 hbar
      simp only [markVolume]
      rw [show (∑ a, ((k : ℝ) + 1)⁻¹ • ∑ j, V a j • q j) = _ from hbar]
      obtain ⟨c, hc⟩ := Mark.exists_orientValue_eq (m₀ := .surface (x, 1)) (hq' u hu hu0).2
        fun _ => nofun
      rw [hc]
      rcases k with _ | _ | k
      · simp [Mark.orientValue]
      swap
      · simp [Mark.orientValue, List.ofFn_succ]
      -- a segment
      obtain ⟨h2, ht⟩ := hfold _ (hq' w hw hw0).1 x hx
      have hy := eq_of_crease_of_hull hq' hw hw0 rfl h2 ht
      have hout : cubeOutward (∑ a, u a • q a) 1 = 0 := by
        rw [← outward hw hu hw0 hu0]
        rcases h2 with h | h <;> simp only [cubeOutward] <;> split_ifs <;>
          simp_all
      have hy' : ∀ a, (∑ j, V a j • q j) 1 = q 0 1 := fun a => by
        have := hV a
        rw [Finset.sum_apply, Fin.sum_univ_two] at *
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hy, ← add_mul, this, one_mul]
      simp only [Mark.orientValue, List.ofFn_succ, List.ofFn_zero, List.cons_append,
        List.nil_append, Pi.sub_apply, hy', hout, sub_self]
      ring
    rw [zero W hW _ ((convex_stdSimplex ℝ _).sum_mem (fun i _ => he.1 i) he.2
        fun i _ => ⟨fun j => (hW0 i j).le, hW i⟩) (fun a => weights_pos he fun i => hW0 i a)
        (sum_smul_sum e (fun i => W i) q)]
    have := zero 1 (fun i => by simp [Matrix.one_apply]) e he he0 (by simp [Matrix.one_apply])
    simp [Matrix.one_apply] at this
    rw [this, mul_zero]
  ne_zero σ k q hpos hk hq hind := by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
    have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
    have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
    set x₀ : Fin 3 → ℝ := ∑ a, e a • q a
    obtain ⟨hx₀, hσ⟩ := hq e he he0
    obtain ⟨i, one, hi, hout⟩ := exists_facet_of_cubeBoundary hx₀
    set v : Fin k → Fin 3 → ℝ := fun a => q a.succ - q 0 with hv
    -- a combination of the frame
    have move : ∀ c : Fin k → ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (-ε) ε,
        x₀ + t • ∑ a, c a • v a ∈ cubeBoundary ∧ (μ (x₀ + t • ∑ a, c a • v a)).stratum = σ ∧
          (x₀ + t • ∑ a, c a • v a) i = if one then 1 else 0 := by
      intro c
      set b : Fin (k + 1) → ℝ := Fin.cons (-∑ a, c a) c
      have hb : ∑ a, b a = 0 := by simp [b, Fin.sum_univ_succ]
      obtain ⟨ε, hε, hs⟩ := exists_pos_weights he he0 hb
      refine ⟨ε, hε, fun t ht => ?_⟩
      obtain ⟨hs₁, hs₂⟩ := hs t ht
      have e' : ∑ a, (e + t • b) a • q a = x₀ + t • ∑ a, c a • v a := by
        have : ∑ a, b a • q a = ∑ a, c a • v a := by
          simp [b, Fin.sum_univ_succ, hv, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
            neg_smul]
          abel
        simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, this, x₀]
      rw [← e']
      exact ⟨(hq _ hs₁ hs₂).1, (hq _ hs₁ hs₂).2,
        (coord_eq_iff_of_hull (fun v hv hv0 => (hq v hv hv0).1) he hs₁ he0 hs₂ i one).1 hi⟩
    have vanish : ∀ c : Fin k → ℝ, (∑ a, c a • v a) i = 0 := fun c => by
      obtain ⟨ε, hε, hs⟩ := move c
      have := (hs ε ⟨by linarith, le_rfl⟩).2.2
      have hi' : x₀ i = if one then 1 else 0 := hi
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      replace this : ε * (∑ a, c a • v a) i = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hε.ne'
    have indep : ∀ c : Fin k → ℝ, ∑ a, c a • v a = 0 → c = 0 := fun c hc => by
      set b : Fin (k + 1) → ℝ := Fin.cons (-∑ a, c a) c
      have hb : ∑ a, b a = 0 := by simp [b, Fin.sum_univ_succ]
      have : ∑ a, b a • q a = ∑ a, c a • v a := by
        simp [b, Fin.sum_univ_succ, hv, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
          neg_smul]
        abel
      funext a
      simpa [b] using congrFun (hind b hb (this.trans hc)) a.succ
    have hval : markVolume μ (fun q => [cubeOutward q]) (k + 1) q = (μ x₀).orientValue
        (List.ofFn v ++ [(if one then (1 : ℝ) else -1) • Pi.single i 1]) := by
      rw [← hout]; rfl
    have hε : (if one then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
    rw [hval]
    -- no segment of a surface projects to a point
    have segment : k = 1 → σ.1 = 2 → ∀ a : Fin k, v a 1 = 0 → v a 2 = 0 → False := by
      rintro rfl h2 a h1' h2'
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain ⟨ε, hεp, hs⟩ := move 1
      refine ((Icc_infinite (neg_lt_self hεp)).image (f := fun t : ℝ => x₀ + t • v 0) ?_)
        ((hfin (x₀ 1) (x₀ 2)).subset ?_)
      · intro t _ t' _ ht
        refine smul_left_injective ℝ (fun hv => one_ne_zero (indep 1 (by simp [hv]) :
          (1 : Fin 1 → ℝ) = 0)) (add_left_cancel ht)
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨h1, h3, -⟩ := hs t ht
        simp only [Fin.sum_univ_one, Pi.one_apply, one_smul] at h1 h3
        exact ⟨h1, by simp [h1'], by simp [h2'], by rw [h3]; exact h2⟩
    cases hμ : μ x₀ with
    | crease x =>
      rw [hμ] at hσ
      subst hσ
      obtain rfl : k = 1 := by
        have : k + 1 + 1 = 2 + 1 := hk
        omega
      obtain ⟨h2, ht⟩ := hfold x₀ hx₀ x hμ
      have hy := eq_of_crease_of_hull hq he he0 rfl h2 ht
      obtain rfl : i = 2 := by
        by_contra hne
        have e2 : cubeOutward x₀ 2 ≠ 0 := by rcases h2 with h2 | h2 <;> simp [cubeOutward, h2]
        refine e2 ((congrFun hout 2).trans ?_)
        simp [Ne.symm hne]
      exact (segment rfl rfl 0 (by simp [hv, hy]) (by simpa using vanish 1)).elim
    | bulk u =>
      rw [hμ] at hσ
      subst hσ
      obtain rfl : k = 2 := by
        have : k + 1 + 1 = 3 + 1 := hk
        omega
      intro h0
      obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2
        (show (Matrix.of ![v 0, v 1, (if one then (1 : ℝ) else -1) • Pi.single i 1]).det = 0 by
          simpa [Mark.orientValue, List.ofFn_succ] using h0)
      have hsum : ∀ l, c 0 * v 0 l + c 1 * v 1 l +
          c 2 * ((if one then (1 : ℝ) else -1) * (Pi.single i 1 : Fin 3 → ℝ) l) = 0 := fun l => by
        have := congrFun hc0 l
        cases one <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
      have hvi : c 0 * v 0 i + c 1 * v 1 i = 0 := by
        simpa [Fin.sum_univ_two, Finset.sum_apply] using vanish ![c 0, c 1]
      have hc2 : c 2 = 0 := by
        have := hsum i
        rw [Pi.single_eq_same, hvi, zero_add, mul_one] at this
        exact (mul_eq_zero.1 this).resolve_right hε
      have := indep ![c 0, c 1] (funext fun l => by
        simpa [Fin.sum_univ_two, Finset.sum_apply, hc2] using hsum l)
      refine hc (funext fun a => ?_)
      fin_cases a
      exacts [by simpa using congrFun this 0, by simpa using congrFun this 1, hc2]
    | surface x =>
      rw [hμ] at hσ
      subst hσ
      obtain rfl : k = 1 := by
        have : k + 1 + 1 = 2 + 1 := hk
        omega
      intro h0
      have hi0 : i ≠ 0 := fun hi0 => by
        have h3 : (μ x₀).stratum.1 = 3 := hbulk x₀ hx₀ (by
          subst hi0; cases one
          exacts [.inl (hi.trans (if_neg Bool.false_ne_true)), .inr (hi.trans (if_pos rfl))])
        rw [hμ] at h3
        simp [Mark.stratum] at h3
      have hv0 : v 0 i = 0 := by simpa using vanish 1
      have hflat : v 0 1 = 0 ∧ v 0 2 = 0 := by
        have hs : ((x.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 x.2.ne_zero
        fin_cases i
        · exact absurd rfl hi0
        · cases one <;> simp [Mark.orientValue, List.ofFn_succ, hs] at h0
          all_goals exact ⟨hv0, by linarith⟩
        · cases one <;> simp [Mark.orientValue, List.ofFn_succ, hs] at h0
          all_goals exact ⟨by linarith, hv0⟩
      exact segment rfl rfl 0 hflat.1 hflat.2
    | line Y τ =>
      rw [hμ] at hσ
      subst hσ
      obtain rfl : k = 0 := by
        have : k + 1 + 1 = 1 + 1 := hk
        omega
      intro h0
      have hτ : ((τ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 τ.ne_zero
      simp only [List.ofFn_zero, List.nil_append, Mark.orientValue, mul_eq_zero, hτ, false_or] at h0
      have hl := hline x₀ hx₀ (by rw [hμ]; rfl)
      have e2 : cubeOutward x₀ 2 ≠ 0 := by
        rcases hl with hl | hl <;> simp [cubeOutward, hl]
      rw [hout] at e2
      exact e2 h0
    | point P τ =>
      rw [hμ] at hσ
      subst hσ
      have : k + 1 + 1 = 0 + 1 := hk
      omega

end DefectTQFT
