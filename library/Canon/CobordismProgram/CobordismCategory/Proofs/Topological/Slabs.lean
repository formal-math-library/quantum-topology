import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LongFamily
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Members
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Preimages
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SplitTime
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Vertical

/-!
# Slabs of long manifolds

The part of a long manifold between two times is stretched to the times from `0` to `1`.  When the
long manifolds are products near the two times, the stretched parts over near parameters are
displaced points of one of them, by displacements that keep the ends.

## Main definitions

* `CobordismProgram.Topological.stretched S a b`: the stretched long manifolds.
* `CobordismProgram.Topological.IsCollaredAt`: invariance in time near the ends.
* `CobordismProgram.Topological.IsSlabMap`: displacements of one slab onto the near ones.

## Main results

* `CobordismProgram.Topological.eventually_isCollaredAt`
* `CobordismProgram.Topological.exists_slabMap`
-/

open Set Filter Function TopCat CobordismProgram.Submanifolds
open FurtherTheorems.TopologicalCobordism Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N : ℕ} {Y T : Type} {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → Y}
  {a b : T → ℝ}

/-- The derivatives of the stretchings to non-degenerate intervals are surjective. -/
theorem surjective_fibreDeriv_stretch (hab : ∀ s, a s < b s)
    (q : EuclideanSpace ℝ (Fin (N + 1)) × T) : Surjective (fibreDeriv (stretch a b) q) := fun u ↦ by
  refine ⟨(splitTime N).symm ((splitTime N u).1, (b q.2 - a q.2)⁻¹ * u 0), ?_⟩
  rw [fibreDeriv_stretch, ContinuousLinearEquiv.symm_apply_eq, ← splitTime_snd,
    ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (mul_inv_cancel_left₀ (sub_ne_zero.2 (hab q.2).ne') _)

/-- The stretchings to non-degenerate intervals are transverse to everything. -/
theorem isTransverse_stretch (hab : ∀ s, a s < b s)
    (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) : IsTransverse (stretch a b) S := fun q _ u ↦ by
  obtain ⟨w, rfl⟩ := surjective_fibreDeriv_stretch hab q u
  exact ⟨w, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- The long manifolds with the times between `a` and `b` stretched to `[0, 1]`. -/
def stretched (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) (a b : T → ℝ) :
    Set (EuclideanSpace ℝ (Fin (N + 1)) × T) :=
  {q | (stretch a b q, q.2) ∈ S}

/-- The map `g` on the stretched long manifolds. -/
def stretchedMap (g : S → Y) (a b : T → ℝ) (q : stretched S a b) : Y :=
  g ⟨(stretch a b q, q.1.2), q.2⟩

/-- The points with times between `0` and `1`. -/
def slab (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {e | 0 ≤ e 0 * (1 - e 0)}

/-- The slab by two inequalities. -/
theorem mem_slab_iff {e : EuclideanSpace ℝ (Fin (N + 1))} : e ∈ slab N ↔ e 0 ∈ Icc (0 : ℝ) 1 := by
  show 0 ≤ e 0 * (1 - e 0) ↔ 0 ≤ e 0 ∧ e 0 ≤ 1
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ mul_nonneg h.1 (sub_nonneg.2 h.2)⟩ <;> by_contra! h' <;>
    nlinarith

/-- The slab is closed. -/
theorem isClosed_slab : IsClosed (slab N) := by
  have h : Continuous fun e : EuclideanSpace ℝ (Fin (N + 1)) ↦ e 0 := PiLp.continuous_apply 2 _ 0
  exact isClosed_le continuous_const (h.mul (continuous_const.sub h))

/-- The stretched member over `s` and the map on it are invariant under translations in time within
distance `ε` of the ends. -/
def IsCollaredAt (g : S → Y) (a b : T → ℝ) (ε : ℝ) (s : T) : Prop :=
  ∀ c : ℝ, c = 0 ∨ c = 1 → IsInvariantAt (stretchedMap g a b) ε s c

/-- Invariance in time is stretched. -/
theorem IsInvariantAt.stretchedMap {ε ε' c : ℝ} {s : T} (hab : a s < b s)
    (hε : (b s - a s) * ε' ≤ ε) (h : IsInvariantAt g ε s (a s + (b s - a s) * c)) :
    IsInvariantAt (stretchedMap g a b) ε' s c := fun e x h₁ h₂ ↦ by
  have hsc : ∀ y, |y - c| < ε' → |a s + (b s - a s) * y - (a s + (b s - a s) * c)| < ε :=
    fun y hy ↦ by
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (sub_pos.2 hab)]
      exact (mul_lt_mul_of_pos_left hy (sub_pos.2 hab)).trans_le hε
  have h₃ := h (stretch a b (e, s)) ((b s - a s) * x) (by
    rw [stretch_zero]
    exact hsc _ h₁) (by
    rw [stretch_zero, add_assoc, ← mul_add]
    exact hsc _ h₂)
  have h₄ := stretch_add_single (a := a) (b := b) e s x
  refine ⟨?_, fun h h' ↦ ?_⟩
  · show (stretch a b (e + EuclideanSpace.single 0 x, s), s) ∈ S ↔ _
    rw [h₄]
    exact h₃.1
  · have h'' : (stretch a b (e + EuclideanSpace.single 0 x, s), s) ∈ S := h'
    have h₅ : (stretch a b (e, s) + EuclideanSpace.single 0 ((b s - a s) * x), s) ∈ S := h₄ ▸ h''
    exact (congrArg g (Subtype.ext (Prod.ext h₄ rfl) : (⟨_, h''⟩ : S) = ⟨_, h₅⟩)).trans
      (h₃.2 h h₅)

/-- The part between the times `a` and `b` of the member over `s`, stretched. -/
def slabPart (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) (a b : T → ℝ) (s : T) :
    Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {e | (e, s) ∈ stretched S a b} ∩ slab N

variable [TopologicalSpace T] {s₀ : T}

/-- Collars are collars of one width after stretching. -/
theorem eventually_isCollaredAt (ha : Continuous a) (hb : Continuous b) (hab : ∀ s, a s < b s)
    {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ᶠ s in 𝓝 s₀, IsInvariantAt g ε s (a s) ∧ IsInvariantAt g ε s (b s)) :
    ∃ ε' > 0, ε' ≤ 1 ∧ ∀ᶠ s in 𝓝 s₀, IsCollaredAt g a b ε' s := by
  set B := b s₀ - a s₀ + 1 with hB
  have hB0 : 0 < B := by linarith [hab s₀]
  have hε' : 0 < min 1 (ε / B) := lt_min one_pos (div_pos hε hB0)
  refine ⟨min 1 (ε / B), hε', min_le_left _ _, ?_⟩
  filter_upwards [hcol, (hb.sub ha).continuousAt.eventually_lt_const (lt_add_one (b s₀ - a s₀))]
    with s hs hsB c hc
  refine IsInvariantAt.stretchedMap (hab s) ?_ (ε := ε) ?_
  · calc (b s - a s) * min 1 (ε / B) ≤ B * min 1 (ε / B) :=
          mul_le_mul_of_nonneg_right hsB.le hε'.le
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le
      _ = ε := mul_div_cancel₀ _ hB0.ne'
  · rcases hc with rfl | rfl
    · simpa using hs.1
    · simpa using hs.2

/-- The maps `F` displace the slab of the member over `s₀` onto the slabs of the members over `U`,
and they keep the ends. -/
structure IsSlabMap (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) (a b : T → ℝ) (s₀ : T) (δ : ℝ)
    (U : Set T) (F : EuclideanSpace ℝ (Fin (N + 1)) × T → EuclideanSpace ℝ (Fin (N + 1))) :
    Prop where
  isNormalMap : IsNormalMap (stretched S a b) s₀ (slabPart S a b s₀) δ U F
  bijOn : ∀ s ∈ U, BijOn (fun w ↦ F (w, s)) (slabPart S a b s₀) (slabPart S a b s)
  eq_iff : ∀ s ∈ U, ∀ w ∈ slabPart S a b s₀, ∀ c : ℝ, c = 0 ∨ c = 1 → (w 0 = c ↔ F (w, s) 0 = c)

/-- The stretching with its parameter is continuous. -/
theorem continuous_stretch (ha : Continuous a) (hb : Continuous b) :
    Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) × T ↦ (stretch a b q, q.2) :=
  (continuousOn_univ.1 (continuousOn_of_isSmoothAlongFibres
    (isSmoothAlongFibres_stretch ha hb))).prodMk continuous_snd

variable [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)} (hg : IsLongFamily η S g)

include hg

/-- The slabs over near parameters are bounded. -/
theorem IsLongFamily.eventually_norm_le (ha : Continuous a) (hb : Continuous b) (s₀ : T) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ slab N, (e, s) ∈ stretched S a b → ‖e‖ ≤ C := by
  obtain ⟨c, hc⟩ := norm_le_of_forall_abs_le (N + 1)
  obtain ⟨C, hC⟩ := hg.exists_bound s₀ (|a s₀| + |b s₀| + 1)
  refine ⟨c * (|C| + 1), ?_⟩
  filter_upwards [hC, (ha.abs.add hb.abs).continuousAt.eventually_lt_const
    (lt_add_one (|a s₀| + |b s₀|))] with s hs hts e he heS
  obtain ⟨h₁, h₂⟩ := mem_slab_iff.1 he
  refine hc e _ (by positivity) (Fin.cases ?_ fun i ↦ ?_)
  · rw [abs_of_nonneg h₁]
    linarith [abs_nonneg C]
  · have h₃ : stretch a b (e, s) i.succ = e i.succ := by
      rw [← splitTime_fst, splitTime_stretch, splitTime_fst]
    rw [← h₃]
    refine (hs _ heS (le_trans ?_ hts.le) i).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rw [stretch_zero, show a s + (b s - a s) * e 0 = (1 - e 0) * a s + e 0 * b s by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The stretched family is given by equations. -/
theorem IsLongFamily.isCutOut_stretched (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s, a s < b s) :
    IsCutOut (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) - d) (stretched S a b) :=
  (isCutOut_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold).preimage
    (isSmoothAlongFibres_stretch ha hb) (isTransverse_stretch hab _)

/-- **The slabs are displaced.** Near a parameter where the ends are collared, the slabs are the
displaced points of one of them. -/
theorem IsLongFamily.exists_slabMap (ha : Continuous a) (hb : Continuous b) (hab : ∀ s, a s < b s)
    {ε : ℝ} (hε : 0 < ε) (hcol : IsCollaredAt g a b ε s₀) : IsCompact (slabPart S a b s₀) ∧
      ∃ (δ : ℝ) (U : Set T) (F : _), IsOpen U ∧ s₀ ∈ U ∧ IsSlabMap S a b s₀ δ U F := by
  have hScl : IsClosed (stretched S a b) := hg.isClosed.preimage (continuous_stretch ha hb)
  obtain ⟨C, hC⟩ := hg.eventually_norm_le ha hb s₀
  have hside : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ w e, (w, s₀) ∈ stretched S a b → dist e w < ε →
      IsNormal {e | (e, s₀) ∈ stretched S a b} w e → (w 0 ≤ c ↔ e 0 ≤ c) ∧ (c ≤ w 0 ↔ c ≤ e 0) :=
    fun c hc w e hw hd hn ↦ le_iff_of_isNormal (fun e x h₁ h₂ he ↦
      (hcol c hc e x h₁ h₂).1.2 he) hw hd hn
  obtain ⟨δ, U, F, hδ, hU, hsU, hF, hbij⟩ := (hg.isCutOut_stretched ha hb hab).exists_bijOn hScl
    isClosed_slab hC hε fun w e hw hd hn ↦ by
      rw [mem_slab_iff, mem_slab_iff]
      exact and_congr (hside 0 (.inl rfl) w e hw hd hn).2 (hside 1 (.inr rfl) w e hw hd hn).1
  refine ⟨?_, δ, U, F, hU, hsU, hF, hbij, fun s hs w hw c hc ↦ ?_⟩
  · have := FiniteDimensional.proper_real (EuclideanSpace ℝ (Fin (N + 1)))
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) C).of_isClosed_subset
      ((hScl.preimage (Continuous.prodMk_left s₀)).inter isClosed_slab) fun e he ↦
        mem_closedBall_zero_iff.2 (hC.self_of_nhds e he.2 he.1)
  · have h := hside c hc w _ hw.1 ((hF.dist_lt w hw s hs).trans_le hδ) (hF.isNormal w hw s hs)
    rw [le_antisymm_iff, le_antisymm_iff, h.1, h.2]

end CobordismProgram.Topological
