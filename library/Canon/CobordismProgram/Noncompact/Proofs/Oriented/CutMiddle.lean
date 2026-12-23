import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounit
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersDiscs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsClasses
import Canon.Lemmas.CobordismProgram.CalabiYau.HemisphereCut

/-!
# The middle of a cut of the circle of a round disc

A cut of the circle of a round disc with data `(β, v, c)` has the intervals `[-4, -2]`,
`[lo, hi]`, `[2, 4]` in the first direction and `[-4, -2]` in the second, and consists of the
points of the disc over them, those with `2 < w₀ ^ 2 + w₁ ^ 2 < 4`, with their vectors.  The
first time is regular at the middle interval and the middle has a point, so both its ends have
squares at most `2 (c₀ ^ 2 + c₁ ^ 2)`.

## Main results

* `CobordismProgram.Oriented.intervals_roundCut`: the outer intervals.
* `CobordismProgram.Oriented.mem_roundCut_iff`: the surface.
* `CobordismProgram.Oriented.exists_middle_roundCut`: the middle interval and its bounds.
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherCat HigherBord
open CobordismLow

noncomputable section

namespace CobordismProgram.Oriented

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
  {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌} (h : IsCircleCut E k T)
include h

/-- The outer intervals of a cut and its intervals in the second direction. -/
theorem intervals_roundCut (s : ExtSimplex 0) :
    ((T.1.1.1 (0 : Fin 2)).a (0 : Fin 3) s = -4 ∧ (T.1.1.1 (0 : Fin 2)).b (0 : Fin 3) s = -2) ∧
      ((T.1.1.1 (0 : Fin 2)).a (2 : Fin 3) s = 2 ∧ (T.1.1.1 (0 : Fin 2)).b (2 : Fin 3) s = 4) ∧
        (T.1.1.1 (1 : Fin 2)).a (0 : Fin 1) s = -4 ∧
          (T.1.1.1 (1 : Fin 2)).b (0 : Fin 1) s = -2 := by
  have e := congrArg (fun p ↦ p.1.1.1) (h.1.trans (discFace_apply k))
  have e₀ := congrFun e (0 : Fin 2)
  have e₁ := congrFun e (1 : Fin 2)
  exact
    ⟨⟨(congrFun (congrFun (congrArg IntSimplex.a e₀) (0 : Fin 2)) s :).trans (k.2.1 0 _ _).1,
      (congrFun (congrFun (congrArg IntSimplex.b e₀) (0 : Fin 2)) s :).trans (k.2.1 0 _ _).2⟩,
      ⟨(congrFun (congrFun (congrArg IntSimplex.a e₀) (1 : Fin 2)) s :).trans (k.2.1 0 _ _).1,
      (congrFun (congrFun (congrArg IntSimplex.b e₀) (1 : Fin 2)) s :).trans (k.2.1 0 _ _).2⟩,
      (congrFun (congrFun (congrArg IntSimplex.a e₁) (0 : Fin 1)) s :).trans (k.2.1 1 _ _).1,
      (congrFun (congrFun (congrArg IntSimplex.b e₁) (0 : Fin 1)) s :).trans (k.2.1 1 _ _).2⟩

/-- The box of a cut. -/
theorem mem_boxFamily_roundCut (q : (Fin 2 → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily T.1.1.1 ↔ (-4 < q.1 0 ∧ q.1 0 < 4) ∧ -4 < q.1 1 ∧ q.1 1 < -2 := by
  obtain ⟨⟨h0, -⟩, ⟨-, h2⟩, h1, h1'⟩ := intervals_roundCut h q.2
  show (∀ i : Fin 2, _ ∧ _) ↔ _
  rw [Fin.forall_fin_two]
  show ((T.1.1.1 (0 : Fin 2)).a (0 : Fin 3) q.2 < _ ∧ _ < (T.1.1.1 (0 : Fin 2)).b (2 : Fin 3) q.2) ∧
    ((T.1.1.1 (1 : Fin 2)).a (0 : Fin 1) q.2 < _ ∧
      _ < (T.1.1.1 (1 : Fin 2)).b (0 : Fin 1) q.2) ↔ _
  rw [h0, h2, h1, h1']

variable {β : OrthonormalFrameB 2 E} {v : StableTuple 2} {c : Fin 2 → ℝ}
  (hd : ∀ s, IsDiscData k.1.1 s β v c)
include hd

/-- **The surface of a cut** consists of the points of the disc over its box, with their
vectors. -/
theorem mem_roundCut_iff (z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0) :
    z ∈ T.1.1.2 (0 : Fin 1) ↔ ∃ w a : Fin 2 → ℝ,
      (2 < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 4) ∧
        z = roundPoint E v c β.proj β.basis z.1.1.2.2 w a := by
  have e := Set.ext_iff.1
    (congrFun (congrArg (fun p ↦ p.1.1.2) (h.1.trans (discFace_apply k))) (0 : Fin 1)) z
  have hbox : ∀ w a : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 →
      ((roundPoint E v c β.proj β.basis z.1.1.2.2 w a).1.1.2 ∈ boxFamily T.1.1.1 ↔
        2 < w 0 ^ 2 + w 1 ^ 2) := fun w a hw ↦ by
    have hc := (hd z.1.1.2.2).2.1
    have : |c 0 * w 0 + c 1 * w 1| < 2 := abs_lt_of_sq_lt_sq
      (by nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)])
      zero_le_two
    obtain ⟨hl, hr⟩ := abs_lt.1 this
    rw [mem_boxFamily_roundCut h]
    simp only [roundPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun hb ↦ by linarith [hb.2.2],
      fun hb ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  constructor
  · intro hz
    have hb : z.1.1.2 ∈ boxFamily T.1.1.1 := by
      obtain ⟨r, hσ⟩ := T.1.2.1
      obtain ⟨σ, hI, hG⟩ := hσ (0 : Fin 1)
      obtain ⟨x, hx, hxz⟩ : z.1.1 ∈ Total.toInf '' σ.M := σ.image_graphInf ▸ ⟨z, hG ▸ hz, rfl⟩
      rw [← hI, ← hxz]
      exact σ.subset_box x hx
    obtain ⟨hk, -⟩ := e.1 ⟨hz, Fin.forall_fin_two.2 ⟨hb 0, hb 1⟩⟩
    obtain ⟨β', hk⟩ := mem_iUnion.1 hk
    obtain ⟨-, hk⟩ := mem_iUnion.1 hk
    obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨w, a, hw, hzw⟩ := ((hd z.1.1.2.2).2.2 z rfl).1 hk
    exact ⟨w, a, ⟨(hbox w a hw).1
      ((congrArg (fun y ↦ y.1.1.2 ∈ boxFamily T.1.1.1) hzw).mp hb), hw⟩, hzw⟩
  · rintro ⟨w, a, ⟨h2, h4⟩, hz⟩
    have hk : z ∈ k.1.1.1.2 (0 : Fin 1) :=
      ((hd z.1.1.2.2).2.2 z rfl).2 ⟨w, a, h4, hz⟩
    obtain ⟨⟨hb0, hb0'⟩, hb1, hb1'⟩ :=
      (mem_boxFamily_roundCut h _).1 ((hbox w a h4).2 h2)
    rw [← hz] at hb0 hb0' hb1 hb1'
    refine (e.2 ⟨mem_iUnion.2 ⟨(0 : Fin 1), mem_iUnion.2 ⟨rfl, hk⟩⟩,
      Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩).1
    · exact (k.2.1 0 _ _).1.trans_lt hb0
    · exact hb0'.trans_eq (k.2.1 (0 : Fin 2) (1 : Fin 2) _).2.symm
    · exact (k.2.1 1 _ _).1.trans_lt hb1
    · exact hb1'.trans_eq (k.2.1 (1 : Fin 2) (0 : Fin 2) _).2.symm

/-- The frame and the coordinate vectors represent the class of the cut at its points. -/
theorem isRepAt_roundCut {w : Fin 2 → ℝ} (h2 : 2 < w 0 ^ 2 + w 1 ^ 2)
    (h4 : w 0 ^ 2 + w 1 ^ 2 < 4) (s : ExtSimplex 0) :
    IsRepAt T.1 (discPoint v c w, s) (β, discFrame v c w) := by
  refine ⟨(0 : Fin 1), fun a ↦ (mem_roundCut_iff h hd _).2 ⟨w, a, ⟨h2, h4⟩, ?_⟩⟩
  rw [sum_smul_discFrame, Fin.sum_univ_two]
  rfl

/-- The points of a cut. -/
theorem mem_total_roundCut_iff (e : Bordism.Ambient 2) (s : ExtSimplex 0) :
    (e, s) ∈ T.1.forget.toFamily.total ↔ ∃ w : Fin 2 → ℝ,
      (2 < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 4) ∧ discPoint v c w = e := by
  constructor
  · intro he
    obtain ⟨i, z, hz, hze⟩ := mem_iUnion.1 he
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨w, a, hw, hzw⟩ := (mem_roundCut_iff h hd z).1 hz
    rw [hzw] at hze
    exact ⟨w, hw, Prod.ext (congrArg Prod.fst hze :)
      (congrArg (fun y : TotalInf 2 0 ↦ y.2.1) hze :)⟩
  · rintro ⟨w, ⟨h2, h4⟩, rfl⟩
    refine mem_iUnion.2 ⟨(0 : Fin 1), roundPoint E v c β.proj β.basis s w 0,
      (mem_roundCut_iff h hd _).2 ⟨w, 0, ⟨h2, h4⟩, rfl⟩, rfl⟩

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- At the middle interval the disc submerses onto both times. -/
theorem submerses_roundCut {w : Fin 2 → ℝ} (h2 : 2 < w 0 ^ 2 + w 1 ^ 2)
    (h4 : w 0 ^ 2 + w 1 ^ 2 < 4) {s : Canon.TopologicalSimplex 0}
    (hm : c 0 * w 0 + c 1 * w 1 ∈
      Icc ((T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) (stdToExt s))
        ((T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) (stdToExt s)))
    (W : Fin 2 → ℝ) :
    ∃ a : Fin 2 → ℝ, c 0 * a 0 + c 1 * a 1 = W 0 ∧ -(2 * (w 0 * a 0 + w 1 * a 1)) = W 1 := by
  let σ := strToFields (a := ⦋0⦌) T.1
  have hp : (discPoint v c w, s) ∈ σ.family.total := by
    show _ ∈ (T.1.forget.toFamily.pull (stdIncl 0)).total
    rw [ParamFamily.total_pull]
    exact (mem_total_roundCut_iff h hd _ _).2 ⟨w, ⟨h2, h4⟩, rfl⟩
  obtain ⟨e, he, hew⟩ := σ.family.isBordismFamily_total.submersive _ hp (0 : Fin 2) (1 : Fin 3) hm W
  have hval : Opens.value σ ⟨_, hp⟩ = Quotient.mk _ (β, discFrame v c w) :=
    classAt_eq_of_isRepAt _ (isRepAt_roundCut h hd h2 h4 _)
  have hspan := ((σ.str : TangentField _ σ.family.total).isAdmissible ⟨_, hp⟩ β
    (discFrame v c w) hval).2
  rw [← hspan] at he
  obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 he
  rw [sum_smul_discFrame] at hew
  exact ⟨a, hew 0 le_rfl, hew 1 (Fin.zero_le _)⟩

/-- **The middle interval of a cut**: it is short and both its ends are small against the tilt. -/
theorem exists_middle_roundCut :
    ∃ lo hi : ℝ, lo < hi ∧ lo ^ 2 ≤ 2 * (c 0 ^ 2 + c 1 ^ 2) ∧ hi ^ 2 ≤ 2 * (c 0 ^ 2 + c 1 ^ 2) ∧
      ∀ s, (T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) s = lo ∧
        (T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) s = hi := by
  let s₀ : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  set lo := (T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) (stdToExt s₀) with hlo
  set hi := (T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) (stdToExt s₀) with hhi
  have hsub : ∀ s : ExtSimplex 0, s = stdToExt s₀ := fun s ↦
    (ExtSimplex.eq_vertex_zero s).trans (ExtSimplex.eq_vertex_zero _).symm
  set n := √(c 0 ^ 2 + c 1 ^ 2) with hn_def
  have hn : n ^ 2 = c 0 ^ 2 + c 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hr : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hr0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg _
  have hlt : lo < hi := (T.1.1.1 (0 : Fin 2)).lt (1 : Fin 3) _
  -- no value of the first time on a critical direction lies in the middle
  have crit : ∀ τ ∈ Icc lo hi, ¬ (√2 * n < |τ| ∧ |τ| < 2 * n) := by
    rintro τ hτ ⟨hτl, hτr⟩
    have hpos : 0 < n := by nlinarith
    have hc : (c 0 ^ 2 + c 1 ^ 2) ≠ 0 := by nlinarith
    set t := τ / (c 0 ^ 2 + c 1 ^ 2) with ht
    have htc : t * (c 0 ^ 2 + c 1 ^ 2) = τ := div_mul_cancel₀ _ hc
    have hw : (t * c 0) ^ 2 + (t * c 1) ^ 2 = τ ^ 2 / n ^ 2 := by
      rw [eq_div_iff (by positivity), hn, ← htc]
      ring
    have hl2 : 2 < (t * c 0) ^ 2 + (t * c 1) ^ 2 := by
      rw [hw, lt_div_iff₀ (by positivity), ← sq_abs τ]
      calc 2 * n ^ 2 = (√2 * n) ^ 2 := by rw [mul_pow, hr]
        _ < |τ| ^ 2 := pow_lt_pow_left₀ hτl (by positivity) two_ne_zero
    have hl4 : (t * c 0) ^ 2 + (t * c 1) ^ 2 < 4 := by
      rw [hw, div_lt_iff₀ (by positivity), ← sq_abs τ]
      calc |τ| ^ 2 < (2 * n) ^ 2 := pow_lt_pow_left₀ hτr (abs_nonneg τ) two_ne_zero
        _ = 4 * n ^ 2 := by ring
    obtain ⟨a, ha₀, ha₁⟩ := submerses_roundCut h hd (w := ![t * c 0, t * c 1]) (by simpa using hl2)
      (by simpa using hl4) (s := s₀) (by
        convert hτ using 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination htc) ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha₀ ha₁
    have : t = 0 := by linear_combination (-1 / 2 : ℝ) * ha₁ - t * ha₀
    simp [this] at hl2
    linarith
  -- the middle has a point
  obtain ⟨_, ⟨z, ⟨hz, hzbox⟩, -⟩, -⟩ := h.exists_equator
  obtain ⟨w, a, ⟨hw2, hw4⟩, hzw⟩ := (mem_roundCut_iff h hd z).1 hz
  have hmid : lo < c 0 * w 0 + c 1 * w 1 ∧ c 0 * w 0 + c 1 * w 1 < hi := by
    have := hzbox (0 : Fin 2)
    rw [congrArg (fun y ↦ y.1.1.2.1) hzw] at this
    rw [hlo, hhi, ← hsub z.1.1.2.2]
    exact this
  have habs : |c 0 * w 0 + c 1 * w 1| < 2 * n := by
    have hpos : 0 < n := by
      by_contra hle
      have hz0 : n = 0 := le_antisymm (not_lt.1 hle) hn0
      have hc0 : c 0 = 0 := by nlinarith
      have hc1 : c 1 = 0 := by nlinarith
      obtain ⟨a, ha, -⟩ := submerses_roundCut h hd hw2 hw4 (s := s₀)
        ⟨hmid.1.le, hmid.2.le⟩ ![1, 0]
      simp [hc0, hc1] at ha
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), pow_pos hpos 2]
  obtain ⟨hml, hmr⟩ := abs_lt.1 habs
  have hs : √2 * n < 2 * n := by
    have : 0 < n := by nlinarith [abs_nonneg (c 0 * w 0 + c 1 * w 1)]
    nlinarith [Real.sqrt_lt_sqrt zero_le_two (show (2 : ℝ) < 2 ^ 2 by norm_num),
      Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2)]
  have bound : ∀ x : ℝ, |x| ≤ √2 * n → x ^ 2 ≤ 2 * (c 0 ^ 2 + c 1 ^ 2) := fun x hx ↦ by
    rw [← hn, ← sq_abs x]
    calc |x| ^ 2 ≤ (√2 * n) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ = 2 * n ^ 2 := by rw [mul_pow, hr]
  have hs0 : 0 ≤ √2 * n := mul_nonneg hr0 hn0
  refine ⟨lo, hi, hlt, bound lo (abs_le.2 ⟨?_, ?_⟩), bound hi (abs_le.2 ⟨?_, ?_⟩),
    fun s ↦ by rw [hsub s, hlo, hhi]; exact ⟨rfl, rfl⟩⟩ <;> by_contra! hx
  · obtain ⟨τ, h₁, h₂⟩ := exists_between (max_lt (lt_min hlt hx)
      (lt_min (by linarith) (by linarith))
      : max lo (-(2 * n)) < min hi (-(√2 * n)))
    rw [max_lt_iff] at h₁
    rw [lt_min_iff] at h₂
    exact crit τ ⟨h₁.1.le, h₂.1.le⟩
      ⟨by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
  · exact crit lo ⟨le_rfl, hlt.le⟩
      ⟨by rw [abs_of_pos (by linarith)]; exact hx, by rw [abs_of_pos (by linarith)]; linarith⟩
  · exact crit hi ⟨hlt.le, le_rfl⟩
      ⟨by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
  · obtain ⟨τ, h₁, h₂⟩ := exists_between (max_lt (lt_min hlt (by linarith)) (lt_min hx hs)
      : max lo (√2 * n) < min hi (2 * n))
    rw [max_lt_iff] at h₁
    rw [lt_min_iff] at h₂
    exact crit τ ⟨h₁.1.le, h₂.1.le⟩
      ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith⟩

end CobordismProgram.Oriented

end
