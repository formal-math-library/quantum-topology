import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.FurtherNotions.GluedExcision.NestedGaps

/-!
# The ends of nested rows of intervals

A chain in the opposite of the cellular objects over `[2]` prescribes rows of intervals of
`[-1, 1]`, one interval for each step, of which the later ones contain the earlier ones.  Such an
interval starts at `-1` or has a free lower end, and it stops at `1` or has a free upper end.  The
free ends of these nested rows are the points of a convex set of a finite-dimensional real space,
which is not empty, and all intervals can be made a little smaller.

## Main definitions and results

* `ComparisonTheorems.RelativeTensor.FreeEnd`: the free ends of the intervals over a chain.
* `ComparisonTheorems.RelativeTensor.IsNested`: the real functions on the free ends that describe nested
  rows, with `convex_isNested`, `IsNested.exists_smaller` and `exists_isNested`.
-/

universe w

open CategoryTheory Opposite SSet Simplicial Topology
open InfinityCat FurtherNotions.GluedExcision

namespace ComparisonTheorems.RelativeTensor

variable {n : ℕ} (τ : ComposableArrows (ULiftHom.{w} (DeltaN.CellOver.{w} DeltaN.two)ᵒᵖ) n)

/-- The cellular object at a time. -/
def cell (i : Fin (n + 1)) : DeltaN.CellOver.{w} DeltaN.two :=
  (ULiftHom.objDown (τ.obj i)).unop

/-- The number of steps at a time. -/
def steps (i : Fin (n + 1)) : ℕ :=
  ((cell τ i).obj.left.shape 0).len

/-- The heights of the ends of the steps at a time: their images in `[2]`. -/
def height (i : Fin (n + 1)) : Fin (steps τ i + 1) →o Fin 3 :=
  ((cell τ i).obj.hom 0).toOrderHom

/-- The place of an end of a later step among the ends of the earlier steps. -/
def around {i j : Fin (n + 1)} (h : i ⟶ j) : Fin (steps τ j + 1) →o Fin (steps τ i + 1) :=
  ((τ.map h).down.unop.hom.left 0).toOrderHom

/-- The place of an end has the height of that end. -/
theorem height_around {i j : Fin (n + 1)} (h : i ⟶ j) (l : Fin (steps τ j + 1)) :
    height τ i (around τ h l) = height τ j l :=
  congrArg (fun f => (f 0).toOrderHom l) (Over.w (τ.map h).down.unop.hom)

/-- The free ends: the lower ends of the steps that start at height one, and the upper ends of the
steps that stop there. -/
def FreeEnd : Type :=
  {x : (Σ i, Fin (steps τ i)) ⊕ (Σ i, Fin (steps τ i)) //
    x.elim (fun x => height τ x.1 x.2.castSucc = 1) fun x => height τ x.1 x.2.succ = 1}

instance : Finite (FreeEnd τ) :=
  inferInstanceAs (Finite (Subtype _))

variable {τ}

/-- The lower end of a step. -/
def lowerEnd {i : Fin (n + 1)} {c : Fin (steps τ i)} (h : height τ i c.castSucc = 1) :
    FreeEnd τ :=
  ⟨.inl ⟨i, c⟩, h⟩

/-- The upper end of a step. -/
def upperEnd {i : Fin (n + 1)} {c : Fin (steps τ i)} (h : height τ i c.succ = 1) :
    FreeEnd τ :=
  ⟨.inr ⟨i, c⟩, h⟩

/-- The function `v` describes nested rows of intervals of `[-1, 1]`: its values are the negatives
of the lower ends and the upper ends. -/
structure IsNested (v : FreeEnd τ → ℝ) : Prop where
  neg_one_lt : ∀ x, -1 < v x
  le_one : ∀ x, v x ≤ 1
  lt : ∀ ⦃i⦄ ⦃c : Fin (steps τ i)⦄ (h : height τ i c.castSucc = 1) (h' : height τ i c.succ = 1),
    0 < v (lowerEnd h) + v (upperEnd h')
  ordered : ∀ ⦃i⦄ ⦃c c' : Fin (steps τ i)⦄ (_ : c < c') (h : height τ i c.succ = 1)
    (h' : height τ i c'.castSucc = 1), v (upperEnd h) + v (lowerEnd h') ≤ 0
  lower_le : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃c : Fin (steps τ i)⦄ ⦃d : Fin (steps τ j)⦄
    (_ : around τ f d.castSucc ≤ c.castSucc) (_ : c.succ ≤ around τ f d.succ)
    (h : height τ i c.castSucc = 1) (h' : height τ j d.castSucc = 1),
    v (lowerEnd h) ≤ v (lowerEnd h')
  upper_le : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃c : Fin (steps τ i)⦄ ⦃d : Fin (steps τ j)⦄
    (_ : around τ f d.castSucc ≤ c.castSucc) (_ : c.succ ≤ around τ f d.succ)
    (h : height τ i c.succ = 1) (h' : height τ j d.succ = 1),
    v (upperEnd h) ≤ v (upperEnd h')

/-- The ends of nested rows form a convex set. -/
theorem convex_isNested : Convex ℝ {v | IsNested (τ := τ) v} := by
  intro v hv v' hv' a b ha hb hab
  have hle : ∀ {x y x' y' : ℝ}, x ≤ y → x' ≤ y' → a * x + b * x' ≤ a * y + b * y' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → a * x + b * x' < a * y + b * y' := fun h h' => by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left h'.le hb)
  have key : ∀ x, (a • v + b • v') x = a * v x + b * v' x := fun _ => rfl
  refine ⟨fun x => ?_, fun x => ?_, fun i c h h' => ?_, fun i c c' hc h h' => ?_,
    fun i j f c d h₁ h₂ h h' => ?_, fun i j f c d h₁ h₂ h h' => ?_⟩
  · have := hlt (hv.neg_one_lt x) (hv'.neg_one_lt x)
    rw [key]
    linarith
  · have := hle (hv.le_one x) (hv'.le_one x)
    rw [key]
    linarith
  · have := hlt (hv.lt h h') (hv'.lt h h')
    rw [key, key]
    linarith
  · have := hle (hv.ordered hc h h') (hv'.ordered hc h h')
    rw [key, key]
    linarith
  · exact hle (hv.lower_le f h₁ h₂ h h') (hv'.lower_le f h₁ h₂ h h')
  · exact hle (hv.upper_le f h₁ h₂ h h') (hv'.upper_le f h₁ h₂ h h')

/-- All intervals can be made a little smaller. -/
theorem IsNested.exists_smaller {v : FreeEnd τ → ℝ} (hv : IsNested v) :
    ∃ ε > 0, IsNested (v - Function.const (FreeEnd τ) ε) := by
  have small : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ => by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε h using h.2
  obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := (((Filter.eventually_all.2 fun x =>
    small (v x + 1) (by linarith [hv.neg_one_lt x])).and
    (Filter.eventually_all.2 fun x : FreeEnd τ × FreeEnd τ => Filter.eventually_all.2
      fun h : 0 < v x.1 + v x.2 => small ((v x.1 + v x.2) / 2) (by linarith))).and
    self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have key : ∀ x, (v - Function.const (FreeEnd τ) ε) x = v x - ε := fun _ => rfl
  refine ⟨ε, hε, ⟨fun x => ?_, fun x => ?_, fun i c h h' => ?_, fun i c c' hc h h' => ?_,
    fun i j f c d h₁ h₂ h h' => ?_, fun i j f c d h₁ h₂ h h' => ?_⟩⟩
  · rw [key]
    linarith [h₁ x]
  · rw [key]
    linarith [hv.le_one x]
  · rw [key, key]
    linarith [h₂ (lowerEnd h, upperEnd h') (hv.lt h h')]
  · rw [key, key]
    linarith [hv.ordered hc h h']
  · exact sub_le_sub_right (hv.lower_le f h₁ h₂ h h') ε
  · exact sub_le_sub_right (hv.upper_le f h₁ h₂ h h') ε

/-- The shape of a cellular object over `[2]`. -/
def cellShape : ULiftHom.{w} (DeltaN.CellOver.{w} DeltaN.two)ᵒᵖ ⥤ ULiftHom.{w} (DeltaN.{w} 1)ᵒᵖ :=
  ULiftHom.down ⋙ ((DeltaN.cellular.{w} DeltaN.two).ι ⋙ Over.forget _).op ⋙ ULiftHom.up

variable (τ) in
/-- There are nested rows of intervals: nested gaps lie between the intervals. -/
theorem exists_isNested : ∃ v : FreeEnd τ → ℝ, IsNested v := by
  obtain ⟨z⟩ := NestedGaps.nonempty (τ ⋙ cellShape)
  have hstart : ∀ i, StrictMono (z.start i) := fun i k l h =>
    (z.start_le_stop i k).trans_lt (z.separated i h)
  have hstop : ∀ i, StrictMono (z.stop i) := fun i k l h =>
    (z.separated i h).trans_le (z.start_le_stop i l)
  refine ⟨fun x => Sum.elim (fun x : Σ i, Fin (steps τ i) => -z.stop x.1 x.2.castSucc)
    (fun x => z.start x.1 x.2.succ) x.1, ⟨?_, ?_, fun i c _ _ => ?_, fun i c c' hc _ _ => ?_,
      fun i j f c d h₁ _ _ _ => ?_, fun i j f c d _ h₂ _ _ => ?_⟩⟩
  · rintro ⟨x | x, -⟩
    · exact neg_lt_neg (z.stop_lt_one _ _)
    · exact z.neg_one_lt _ _
  · rintro ⟨x | x, -⟩
    · exact neg_le.1 ((z.neg_one_lt _ _).trans_le (z.start_le_stop _ _)).le
    · exact ((z.start_le_stop _ _).trans_lt (z.stop_lt_one _ _)).le
  · exact lt_neg_add_iff_lt.2 (z.separated i (Fin.castSucc_lt_succ (i := c)))
  · exact add_neg_nonpos_iff.2 (((hstart i).monotone (show c.succ ≤ c'.castSucc from hc)).trans
      (z.start_le_stop i _))
  · exact neg_le_neg ((z.le_stop f d.castSucc).trans ((hstop i).monotone h₁))
  · exact ((hstart i).monotone h₂).trans (z.start_le f d.succ)

end ComparisonTheorems.RelativeTensor
