import Canon.CobordismProgram.Noncompact
import Canon.Lemmas.CobordismProgram.CalabiYau.GraphSurface

/-!
# The standard disc as a tuple of the noncompact part

The disc over the plane of the first two coordinates of `ℝ^∞`, tilted along the first one, over
intervals of level one equal to `[-4, -2] ≤ [2, 4]` in both directions.

## Main definitions

* `CobordismProgram.IsDiscIntervals I`: the intervals are those of the disc.
* `CobordismProgram.tiltedTimes c`: the times of the disc with the tilt `c`.
* `CobordismProgram.discTupleOf h p e`: this disc.

## Main results

* `CobordismProgram.isNoncompactTuple_discTupleOf`: it lies in the noncompact part.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

/-- The times of the disc tilted along the first coordinate. -/
def tiltTimes (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![w 0, -(w 0 ^ 2 + w 1 ^ 2)]

/-- The times are smooth. -/
theorem contDiff_tiltTimes : ContDiff ℝ ⊤ tiltTimes := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ (0 : Fin 2)
  · show ContDiff ℝ ⊤ fun w : Fin 2 → ℝ => -(w 0 ^ 2 + w 1 ^ 2)
    fun_prop

/-- The derivative of the times. -/
theorem fderiv_tiltTimes (w a : Fin 2 → ℝ) :
    fderiv ℝ tiltTimes w a = ![a 0, -(2 * (w 0 * a 0 + w 1 * a 1))] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_tiltTimes.differentiable (by simp) w) fun i => ?_
  have hl : ∀ j : Fin 2, HasDerivAt (fun s : ℝ => w j + s * a j) (a j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add (w j)
  fin_cases i
  · exact hl 0
  · have h := (((hl 0).pow 2).add ((hl 1).pow 2)).neg
    refine h.congr_deriv ?_
    simp
    ring

/-- The coordinates of a point over the box of the disc are less than two in absolute value. -/
theorem abs_le_two_of_tiltTimes {w : Fin 2 → ℝ} (h : -4 < tiltTimes w 1) : ∀ i, |w i| < 2 := by
  have h' : w 0 ^ 2 + w 1 ^ 2 < 4 := by simp [tiltTimes] at h; linarith
  intro i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine abs_lt.2 ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

variable {k : Fin 2 → ℕ} {I : ∀ i, IntSimplex (k i) 0}

/-- The intervals `[-4, -2] ≤ [2, 4]`. -/
def IsDiscIntervals (I : ∀ i, IntSimplex (k i) 0) : Prop :=
  (∀ i, k i = 1) ∧ ∀ (i) (j : Fin (k i + 1)) (s), (I i).a j s = (if (j : ℕ) = 0 then -4 else 2) ∧
    (I i).b j s = if (j : ℕ) = 0 then -2 else 4

/-- The two cases of an interval of the disc. -/
theorem IsDiscIntervals.cases (h : IsDiscIntervals I) (i : Fin 2) (j : Fin (k i + 1))
    (s : ExtSimplex 0) :
    (j = 0 ∧ (I i).a j s = -4 ∧ (I i).b j s = -2) ∨
      (j = Fin.last _ ∧ (I i).a j s = 2 ∧ (I i).b j s = 4) := by
  obtain ⟨ha, hb⟩ := h.2 i j s
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj] at ha hb
    exact Or.inl ⟨Fin.ext hj, ha, hb⟩
  · rw [if_neg hj] at ha hb
    refine Or.inr ⟨Fin.ext ?_, ha, hb⟩
    have := j.is_lt
    have := h.1 i
    simp only [Fin.val_last]
    omega

/-- The first interval starts at `-4`. -/
theorem IsDiscIntervals.first (h : IsDiscIntervals I) (i : Fin 2) (s : ExtSimplex 0) :
    (I i).a 0 s = -4 ∧ (I i).b 0 s = -2 := by
  rcases h.cases i 0 s with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · simpa [h.1 i] using congrArg Fin.val h'

/-- The last interval ends at `4`. -/
theorem IsDiscIntervals.last (h : IsDiscIntervals I) (i : Fin 2) (s : ExtSimplex 0) :
    (I i).a (Fin.last _) s = 2 ∧ (I i).b (Fin.last _) s = 4 := by
  rcases h.cases i (Fin.last _) s with ⟨h', -⟩ | ⟨-, h'⟩
  · simpa [h.1 i] using congrArg Fin.val h'
  · exact h'

/-- The times of a disc with the tilt `c`. -/
def tiltedTimes (c w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)]

/-- The tilt along the first coordinate. -/
theorem tiltedTimes_first : tiltedTimes ![1, 0] = tiltTimes :=
  funext fun w => by simp [tiltedTimes, tiltTimes]

/-- The tilted times are smooth. -/
theorem contDiff_tiltedTimes (c : Fin 2 → ℝ) : ContDiff ℝ ⊤ (tiltedTimes c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ⊤ fun w : Fin 2 → ℝ => c 0 * w 0 + c 1 * w 1
    fun_prop
  · show ContDiff ℝ ⊤ fun w : Fin 2 → ℝ => -(w 0 ^ 2 + w 1 ^ 2)
    fun_prop

/-- The derivative of the tilted times. -/
theorem fderiv_tiltedTimes (c w a : Fin 2 → ℝ) :
    fderiv ℝ (tiltedTimes c) w a =
      ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_tiltedTimes c).differentiable (by simp) w) fun i => ?_
  have hl : ∀ j : Fin 2, HasDerivAt (fun s : ℝ => w j + s * a j) (a j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add (w j)
  fin_cases i
  · exact ((hl 0).const_mul (c 0)).add ((hl 1).const_mul (c 1))
  · refine (((hl 0).pow 2).add ((hl 1).pow 2)).neg.congr_deriv ?_
    simp
    ring

/-- A disc with a tilt of length at most one is a bordism. -/
theorem IsDiscIntervals.isCutGraph_tilted (h : IsDiscIntervals I) {c : Fin 2 → ℝ}
    (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) : IsCutGraph I (tiltedTimes c) := by
  refine ⟨(contDiff_tiltedTimes c).of_le le_top, fun x hx => ?_, fun i j x hx ha hb W => ?_⟩
  · have h1 := (hx.2 1).1
    rw [hx.1, (h.first 1 _).1] at h1
    exact (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i =>
      (Real.norm_eq_abs _).trans_le (abs_le_two_of_tiltTimes (w := x.1) h1 i).le
  have h1 := (hx.2 1).1
  rw [hx.1] at ha hb h1
  rw [(h.first 1 _).1] at h1
  have hw : x.1 0 ^ 2 + x.1 1 ^ 2 < 4 := by simp [tiltedTimes] at h1; linarith
  have hcw : (c 0 * x.1 0 + c 1 * x.1 1) ^ 2 < 4 := by
    nlinarith [sq_nonneg (c 0 * x.1 1 - c 1 * x.1 0), sq_nonneg (c 0), sq_nonneg (c 1)]
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · rcases h.cases 0 j x.2.2 with ⟨-, ea, eb⟩ | ⟨-, ea, eb⟩ <;> rw [ea] at ha <;> rw [eb] at hb <;>
      simp [tiltedTimes] at ha hb <;> exact absurd hcw (by nlinarith)
  · have hne : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := fun h0 => by
      rcases h.cases 1 j x.2.2 with ⟨-, ea, eb⟩ | ⟨-, ea, eb⟩ <;> rw [ea] at ha <;>
        rw [eb] at hb <;> simp [tiltedTimes] at ha hb <;> linarith
    refine ⟨(-W 1 / (2 * (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1, fun m hm => ?_⟩
    obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
    rw [fderiv_tiltedTimes]
    simp
    field_simp
    ring

/-- The disc tilted along the first coordinate is a bordism. -/
theorem IsDiscIntervals.isCutGraph (h : IsDiscIntervals I) : IsCutGraph I tiltTimes :=
  tiltedTimes_first ▸ h.isCutGraph_tilted (by simp)

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (h : IsDiscIntervals I) (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- The first two coordinate vectors of `ℝ^∞`. -/
def coordPair (i : Fin 2) (r : ℕ) : ℝ := if r = i then 1 else 0

/-- A combination of the two coordinate vectors. -/
theorem extendZero_two (w : Fin 2 → ℝ) :
    extendZero 2 w = w 0 • coordPair 0 + w 1 • coordPair 1 := by
  funext r
  rcases r with _ | _ | r <;> simp [extendZero, coordPair]

/-- The disc as a tuple. -/
def discTupleOf : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k 0 :=
  ⟨(I, fun _ : Fin 1 => (StrSimplex.graphSurface I tiltTimes h.isCutGraph p e).graphInf),
    ⟨2, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The triples of the disc: the points over the open disc of radius two, with the tangent
vectors of the graph. -/
theorem mem_discTupleOf_iff (β : Fin 1) (z : GraphInf (EuclideanSpace ℝ (Fin 2)) E 2 0) :
    z ∈ (discTupleOf h p e).1.2 β ↔ ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
      w 0 ^ 2 + w 1 ^ 2 < 4 ∧
        z = (((extendZero 2 w, tiltTimes w, s), (extendZero 2 a, fderiv ℝ tiltTimes w a)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a 0 • e 0 + a 1 • e 1)) := by
  refine (StrSimplex.mem_graphInf_graphSurface h.isCutGraph p e z).trans ⟨?_, ?_⟩
  · rintro ⟨w, a, s, hb, rfl⟩
    refine ⟨s, w, a, ?_, rfl⟩
    have h1 := (hb 1).1
    rw [(h.first 1 _).1] at h1
    simp [tiltTimes] at h1
    linarith
  · rintro ⟨s, w, a, hw, rfl⟩
    refine ⟨w, a, s, fun i => ?_, rfl⟩
    rw [(h.first i _).1, (h.last i _).2]
    revert i
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show -4 < w 0
      nlinarith [sq_nonneg (w 1)]
    · show w 0 < 4
      nlinarith [sq_nonneg (w 1)]
    · show -4 < -(w 0 ^ 2 + w 1 ^ 2)
      linarith
    · show -(w 0 ^ 2 + w 1 ^ 2) < 4
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- The point of the disc under a point of the plane, forgetting the parameter. -/
def discPlace (w : Fin 2 → ℝ) : (ℕ → ℝ) × (Fin 2 → ℝ) := (extendZero 2 w, tiltTimes w)

/-- The places vary continuously. -/
theorem continuous_discPlace : Continuous discPlace := by
  refine Continuous.prodMk (continuous_pi fun r => ?_) contDiff_tiltTimes.continuous
  by_cases h : r < 2
  · simpa only [extendZero, dif_pos h] using continuous_apply (⟨r, h⟩ : Fin 2)
  · simpa only [extendZero, dif_neg h] using continuous_const

/-- The open disc of radius two is convex. -/
theorem convex_openDisc : Convex ℝ {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < 4} := by
  intro u hu v hv a b ha hb hab
  change u 0 ^ 2 + u 1 ^ 2 < 4 at hu
  change v 0 ^ 2 + v 1 ^ 2 < 4 at hv
  show (a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2 < 4
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1)), mul_nonneg ha (sub_nonneg.2 hu.le),
    mul_nonneg hb (sub_nonneg.2 hv.le)]

/-- Every component of every cell of the disc reaches the lower cut. -/
theorem isNoncompactTuple_discTupleOf : IsNoncompactTuple (discTupleOf h p e) := by
  intro β s lo hi _ x hx
  by_cases hlow : x.2 1 ≤ (I 1).b (lo 1) s
  · exact ⟨x, mem_connectedComponentIn hx, hlow⟩
  obtain ⟨⟨z, hz, hzx⟩, hbox⟩ := hx
  obtain ⟨s', w, a, hw, rfl⟩ := (mem_discTupleOf_iff h p e β z).1 hz
  have h1 := congrArg (fun q : TotalInf 2 0 => q.1) hzx
  have h2 := congrArg (fun q : TotalInf 2 0 => q.2.1) hzx
  obtain rfl : discPlace w = x := Prod.ext h1 h2
  obtain ⟨hb0, hb0'⟩ : (I 0).a (lo 0) s < _ ∧ _ < (I 0).b (hi 0) s := hbox 0
  obtain ⟨hb1, hb1'⟩ : (I 1).a (lo 1) s < _ ∧ _ < (I 1).b (hi 1) s := hbox 1
  have hw0 : (discPlace w).2 0 = w 0 := rfl
  have hw1 : (discPlace w).2 1 = -(w 0 ^ 2 + w 1 ^ 2) := rfl
  rw [hw0] at hb0 hb0'
  rw [hw1] at hb1 hb1'
  have hl0 : lo 0 = 0 := by
    rcases h.cases 0 (lo 0) s with ⟨e', -⟩ | ⟨-, ea, -⟩
    · exact e'
    · rw [ea] at hb0
      nlinarith [sq_nonneg (w 1)]
  have hh0 : hi 0 = Fin.last _ := by
    rcases h.cases 0 (hi 0) s with ⟨-, -, eb⟩ | ⟨e', -⟩
    · rw [eb] at hb0'
      nlinarith [sq_nonneg (w 1)]
    · exact e'
  have hl1 : lo 1 = 0 := by
    rcases h.cases 1 (lo 1) s with ⟨e', -⟩ | ⟨-, ea, -⟩
    · exact e'
    · rw [ea] at hb1
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  rw [hw1, hl1, (h.first 1 s).2] at hlow
  have hh1 : hi 1 = Fin.last _ := by
    rcases h.cases 1 (hi 1) s with ⟨-, -, eb⟩ | ⟨e', -⟩
    · rw [eb] at hb1'
      linarith [not_le.1 hlow]
    · exact e'
  refine ⟨discPlace ![3 / 2, 0], ?_, ?_⟩
  · have hsub : discPlace '' {w | w 0 ^ 2 + w 1 ^ 2 < 4} ⊆
        cellFibre (discTupleOf h p e).1.1 ((discTupleOf h p e).1.2 β) s lo hi := by
      rintro _ ⟨v, hv, rfl⟩
      change v 0 ^ 2 + v 1 ^ 2 < 4 at hv
      refine ⟨⟨_, (mem_discTupleOf_iff h p e β _).2 ⟨s, v, 0, hv, rfl⟩, rfl⟩, ?_⟩
      show ∀ i, (I i).a (lo i) s < tiltTimes v i ∧ tiltTimes v i < (I i).b (hi i) s
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [hl0, hh0, (h.first 0 s).1, (h.last 0 s).2]
        show -4 < v 0 ∧ v 0 < 4
        constructor <;> nlinarith [sq_nonneg (v 1)]
      · rw [hl1, hh1, (h.first 1 s).1, (h.last 1 s).2]
        show -4 < -(v 0 ^ 2 + v 1 ^ 2) ∧ -(v 0 ^ 2 + v 1 ^ 2) < 4
        constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (convex_openDisc.isPreconnected.image _ continuous_discPlace.continuousOn)
      |>.subset_connectedComponentIn ⟨w, hw, rfl⟩ hsub
      ⟨![3 / 2, 0], by simp; norm_num, rfl⟩
  · show -((3 / 2 : ℝ) ^ 2 + 0 ^ 2) ≤ (I 1).b (lo 1) s
    rw [hl1, (h.first 1 s).2]
    norm_num

end CobordismProgram
