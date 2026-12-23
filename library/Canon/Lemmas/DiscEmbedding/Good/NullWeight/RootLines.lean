/-
The lines of the copy of the root surface along its curves have the weights of the children.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The lines of the copy of the root surface

A line of the copy of the root surface along a first curve is the circle of the copy of the child
on that curve.  A line along a second curve is homotopic to that circle across the band by which
the curve reaches its side.

## Main definitions

* `DiscEmbedding.CopyRoutes.IsRootLine`: the lines.

## Main results

* `DiscEmbedding.CopyRoutes.exists_isRootLine`, `loopWeight_rootLine`.
-/

open Set Complex
open scoped unitInterval

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

/-- Every number is an integer away from one in `(-1/2, 1/2]`. -/
theorem exists_int_sub_mem_Ioc (y : ℝ) : ∃ n : ℤ, y - n ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) :=
  ⟨⌈y - 1 / 2⌉, by linarith [Int.ceil_lt_add_one (y - 1 / 2)],
    by linarith [Int.le_ceil (y - 1 / 2)]⟩

namespace CopyInput

variable (A)

/-- The point at angle `y` and time `s` of the homotopy, across the band at the offset `a`, from
the circle of the child on the curve `c` to the line of the root. -/
def rootSweep (c : A.ι × Bool) (a s y : ℝ) : E :=
  A.φ₀ (A.σ c.1 (torusPoint c.2 y a),
    ⟨(1 - s) * (sideFlip c.2 (diagPoint a)).re + s * a, a⟩)

variable {A}

/-- The sweep has period one. -/
theorem rootSweep_sub_int (c : A.ι × Bool) (a s y : ℝ) (n : ℤ) :
    A.rootSweep c a s (y - n) = A.rootSweep c a s y := by
  have hl : torusPoint c.2 (y - n) a - torusPoint c.2 y a ∈ gaussLattice := by
    refine mem_gaussLattice.2 ?_
    cases c.2
    · exact ⟨⟨-n, by simp [torusPoint]⟩, 0, by simp [torusPoint]⟩
    · exact ⟨⟨0, by simp [torusPoint]⟩, -n, by simp [torusPoint]⟩
  rw [rootSweep, rootSweep, ← A.σ_periodic _ (torusPoint c.2 y a) _ hl, add_sub_cancel]

/-- The side coordinate of the sweep stays within the offset. -/
theorem abs_sweep_le {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) (h : Bool) :
    |(1 - s) * (sideFlip h (diagPoint a)).re + s * a| ≤ a := by
  cases h <;> simp only [sideFlip, diagPoint, Bool.false_eq_true, ↓reduceIte, abs_le] <;>
    constructor <;> nlinarith [hs.1, hs.2]

/-- The sweep is continuous. -/
theorem continuous_rootSweep (c : A.ι × Bool) {a : ℝ} (ha : a ∈ Ioo 0 A.δ) :
    Continuous fun q : I × ℝ => A.rootSweep c a q.1 q.2 := by
  refine A.continuous_φ₀.comp_continuous (((A.continuous_σ c.1).comp_continuous
    ((continuous_torusPoint c.2 a).comp continuous_snd) fun q => mem_nearCurves_torusPoint c.2
      (by rw [abs_of_pos ha.1]; exact ha.2) q.2).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((Continuous.add (by fun_prop) (by fun_prop)).prodMk continuous_const))) fun q => ?_
  exact max_lt ((abs_sweep_le ha.1.le q.1.2 c.2).trans_lt ha.2)
    (by rw [abs_of_pos ha.1]; exact ha.2)

end CopyInput

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The line of the copy of the root surface along the curve `c`, at its offset. -/
def IsRootLine (c : A.ι × Bool) (g : C(Circle, (R.layout k).support)) : Prop :=
  ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), (g (Circle.exp (2 * Real.pi * y)) : E) =
    A.φ₀ (A.σ c.1 (torusPoint c.2 y (R.layout k).a₀), diagPoint (R.layout k).a₀)

/-- The sweep lies in the copy of the root surface and its bands. -/
theorem rootSweep_mem_support (c : A.ι × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    A.rootSweep c (R.layout k).a₀ s y ∈ (R.layout k).support := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioc y
  rw [← A.rootSweep_sub_int c (R.layout k).a₀ s y n]
  have ha := (R.isValid_layout k).a₀_mem
  refine Or.inr (mem_iUnion.2 ⟨1, (A.σ c.1 (torusPoint c.2 (y - n) (R.layout k).a₀),
    ⟨(1 - s) * (sideFlip c.2 (diagPoint (R.layout k).a₀)).re + s * (R.layout k).a₀,
      (R.layout k).a₀⟩), ?_, one_smul G _⟩)
  obtain ⟨i, h⟩ := c
  cases h
  · refine Or.inl ⟨rfl, Or.inl (Complex.ext ?_ rfl)⟩
    simp only [sideFlip, diagPoint, Bool.false_eq_true, ↓reduceIte]
    ring
  · exact Or.inl ⟨rfl, Or.inr ⟨i, _, torusPoint_mem hn
      ⟨by linarith [ha.1], by linarith [ha.2, A.δ_pos.2]⟩, rfl, acrossCoord_torusPoint _ _ _, rfl,
      CopyInput.abs_sweep_le ha.1.le hs true⟩⟩

/-- A loop read on the interval of angles is read by the sweep at every angle. -/
theorem eq_rootSweep_of_forall_mem_Ioc {c : A.ι × Bool} {s : ℝ}
    {γ : C(Circle, (R.layout k).support)}
    (h : ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (γ (Circle.exp (2 * Real.pi * y)) : E) = A.rootSweep c (R.layout k).a₀ s y) (y : ℝ) :
    (γ (Circle.exp (2 * Real.pi * y)) : E) = A.rootSweep c (R.layout k).a₀ s y := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem_Ioc y
  rw [← A.rootSweep_sub_int c (R.layout k).a₀ s y n, ← h _ hn,
    show 2 * Real.pi * (y - n) = 2 * Real.pi * y - n * (2 * Real.pi) by ring, Circle.exp_sub,
    Circle.exp_int_mul_two_pi, div_one]

/-- The end of the sweep is the line of the root. -/
theorem rootSweep_one (c : A.ι × Bool) (y : ℝ) :
    A.rootSweep c (R.layout k).a₀ 1 y =
      A.φ₀ (A.σ c.1 (torusPoint c.2 y (R.layout k).a₀), diagPoint (R.layout k).a₀) := by
  simp [CopyInput.rootSweep, diagPoint]

/-- Every curve of the root surface has its line. -/
theorem exists_isRootLine (c : A.ι × Bool) : ∃ g, R.IsRootLine k c g := by
  have hmem := R.rootSweep_mem_support k c (right_mem_Icc.2 zero_le_one)
  obtain ⟨g, hg⟩ := exists_circle_map_of_eq
    (f := fun y => (⟨_, hmem y⟩ : (R.layout k).support))
    (Continuous.continuousOn (((A.continuous_rootSweep c (R.isValid_layout k).a₀_mem).comp
      (continuous_const (y := (1 : I)) |>.prodMk continuous_id)).subtype_mk hmem))
    (Subtype.ext (by
      have h := A.rootSweep_sub_int c (R.layout k).a₀ 1 (1 / 2) 1
      norm_num at h ⊢
      exact h))
  exact ⟨g, fun y hy => by rw [hg y (Ioc_subset_Icc_self hy), ← R.rootSweep_one k c y]⟩

/-- **A line of the copy of the root has the weight of the child on its curve.** -/
theorem loopWeight_rootLine [T2Space E] [ContinuousConstSMul G E] {c : A.ι × Bool}
    {g : C(Circle, (R.layout k).support)} (hg : R.IsRootLine k c g)
    {S : Set C(Circle, (R.layout k).support)} {w : ℕ}
    (hrim : ∀ γ, R.IsStageRim k (.inl c) γ → LoopWeight S w γ) : LoopWeight S w g := by
  obtain ⟨γ, hγ⟩ := R.exists_isStageRim k (.inl c)
  have ha := (R.isValid_layout k).a₀_mem
  refine (hrim γ hγ).of_homotopic ?_
  have hmem : ∀ q : I × I, A.rootSweep c (R.layout k).a₀ q.1 q.2 ∈ (R.layout k).support :=
    fun q => R.rootSweep_mem_support k c q.1.2 q.2
  refine FundamentalGroup.homotopic_of_square ⟨fun q => ⟨_, hmem q⟩,
    ((A.continuous_rootSweep c ha).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk hmem⟩
    (fun s => Subtype.ext ?_) (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
  · show A.rootSweep c (R.layout k).a₀ s (0 : ℝ) = A.rootSweep c (R.layout k).a₀ s (1 : ℝ)
    rw [← A.rootSweep_sub_int c (R.layout k).a₀ s 1 1, Int.cast_one, sub_self]
  · refine R.eq_rootSweep_of_forall_mem_Ioc k (s := 0) (fun y hy => ?_) t
    have h := A.glue_child c (torusPoint c.2 y (R.layout k).a₀) (R.layout k).a₀ (R.layout k).a₀
      (torusPoint_mem hy ⟨by linarith [ha.1], by linarith [ha.2, A.δ_pos.2]⟩)
      (by rw [acrossCoord_torusPoint, abs_of_pos ha.1]; exact ha.2) ⟨ha.1.le, ha.2⟩
      (by rw [abs_of_pos ha.1]; exact ha.2)
    rw [alongCoord_torusPoint, acrossCoord_torusPoint] at h
    rw [hγ y hy]
    show (1 : G) • A.φ₁ c (A.rim c y (R.layout k).a₀, diagPoint (R.layout k).a₀) = _
    rw [one_smul, show diagPoint (R.layout k).a₀ = ⟨(R.layout k).a₀, (R.layout k).a₀⟩ from rfl, h]
    simp only [CopyInput.rootSweep, sub_zero, one_mul, zero_mul, add_zero]
    congr 2
    exact Complex.ext rfl (sideFlip_im _ _)
  · refine R.eq_rootSweep_of_forall_mem_Ioc k (s := 1) (fun y hy => ?_) t
    rw [hg y hy, R.rootSweep_one]

end CopyRoutes

end DiscEmbedding
