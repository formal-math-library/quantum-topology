/-
The two discs in the surface of the pointed matched circle without points.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient

/-!
# The marked disc and its complement

The surface of the pointed matched circle without points is a sphere: the marked disc and the
closure of its complement are discs.

## Main results

* `BorderedFloer.PointedMatchedCircle.Surface.setOf_polar`: the points at given radii.
* `BorderedFloer.PointedMatchedCircle.Surface.exists_disc_markedDisc`,
  `BorderedFloer.PointedMatchedCircle.Surface.exists_disc_markedComplement`: the two discs, in a
  space in which the surface is embedded.
-/

open Set Topology
open scoped Real

namespace BorderedFloer.PointedMatchedCircle.Surface

/-- The points of the surface at given radii come from the points of the disc at these radii. -/
theorem setOf_polar {k : ℕ} (Z : PointedMatchedCircle k) {R : Set ℝ} (hR : R ⊆ Icc 0 1) :
    {x | ∃ r t, r ∈ R ∧ x = polar Z r t} =
      mk '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ ∈ R} := by
  ext x
  constructor
  · rintro ⟨r, t, hr, rfl⟩
    rw [polar, dif_pos (hR hr)]
    refine ⟨_, ?_, rfl⟩
    change ‖(r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ ∈ R
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (hR hr).1]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨‖(z : ℂ)‖, (z : ℂ).arg / (2 * π), hz, ?_⟩
    rw [polar, dif_pos (hR hz)]
    refine congrArg _ (Subtype.ext ?_)
    change (z : ℂ) = (‖(z : ℂ)‖ : ℂ) *
      Complex.exp (((2 * π * ((z : ℂ).arg / (2 * π)) : ℝ) : ℂ) * Complex.I)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I]

variable {Z : PointedMatchedCircle 0}

/-- Without arcs only points of the boundary circle of the disc are glued, and all of them. -/
theorem mk_eq_mk_iff_norm {z w : Metric.closedBall (0 : ℂ) 1} :
    (mk z : Z.Surface) = mk w ↔ z = w ∨ ‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 := by
  rw [mk_eq_mk_iff]
  refine or_congr_right ⟨?_, fun h => Or.inr ⟨h.1, pow_zero _, h.2, pow_zero _⟩⟩
  rintro (⟨p, -⟩ | h)
  exacts [p.elim0, ⟨h.1, h.2.2.1⟩]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ : Z.Surface → Y}

/-- The marked disc is a disc. -/
theorem exists_disc_markedDisc (hφ : IsEmbedding φ) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F = φ '' markedDisc Z := by
  have hn : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ) / 2‖ ≤ 1 / 2 := fun z => by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 z.2]
  let h : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z =>
    ⟨(z : ℂ) / 2, mem_closedBall_zero_iff.2 ((hn z).trans (by norm_num))⟩
  have hc : Continuous fun z => φ (mk (h z)) := hφ.continuous.comp
    (continuous_mk.comp (Continuous.subtype_mk (continuous_subtype_val.div_const 2) _))
  refine ⟨_, (hc.isClosedEmbedding fun z w e => ?_).isEmbedding, ?_⟩
  · rcases mk_eq_mk_iff_norm.1 (hφ.injective e) with e | e
    · exact Subtype.ext ((div_left_inj' two_ne_zero).1 (congrArg Subtype.val e))
    · have h1 : ‖(z : ℂ) / 2‖ = 1 := e.1
      linarith [hn z]
  · rw [markedDisc, setOf_polar Z (Icc_subset_Icc_right (by norm_num)), ← image_comp]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨h z, ⟨norm_nonneg _, hn z⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨2 * z, ?_⟩,
        congrArg φ (congrArg mk (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero)))⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith [hz.2]

/-- Without arcs the rest of the surface is a disc too. -/
theorem exists_disc_markedComplement (hφ : IsEmbedding φ) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F = φ '' markedComplement Z := by
  -- the annulus, with its outer circle collapsed
  let A : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ ∈ Icc (1 / 2 : ℝ) 1}
  have hA : IsClosed A := isClosed_Icc.preimage (by fun_prop)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hA0 : ∀ x : A, ‖(x : ℂ)‖ ≠ 0 := fun x => (lt_of_lt_of_le (by norm_num) x.2.1).ne'
  let c : A → ℂ := fun x => (((2 - 2 * ‖(x : ℂ)‖) / ‖(x : ℂ)‖ : ℝ) : ℂ) * x
  have hc : Continuous c := (Complex.continuous_ofReal.comp
    (Continuous.div (by fun_prop) (by fun_prop) hA0)).mul (by fun_prop)
  have hn : ∀ x, ‖c x‖ = 2 - 2 * ‖(x : ℂ)‖ := fun x => by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg (by linarith [x.2.2]) (norm_nonneg _)),
      div_mul_cancel₀ _ (hA0 x)]
  let q : A → Metric.closedBall (0 : ℂ) 1 := fun x =>
    ⟨c x, mem_closedBall_zero_iff.2 (by rw [hn x]; linarith [x.2.1])⟩
  have hqc : Continuous q := hc.subtype_mk _
  have hqs : Function.Surjective q := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    by_cases h0 : (z : ℂ) = 0
    · refine ⟨⟨⟨1, by simp⟩, by simp [A]; norm_num⟩, Subtype.ext ?_⟩
      simp [q, c, h0]
    · have hz0 := norm_ne_zero_iff.2 h0
      have hx : ‖(((1 - ‖(z : ℂ)‖ / 2) / ‖(z : ℂ)‖ : ℝ) : ℂ) * z‖ = 1 - ‖(z : ℂ)‖ / 2 := by
        rw [norm_mul, Complex.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
          div_mul_cancel₀ _ hz0]
      have hx1 : 1 - ‖(z : ℂ)‖ / 2 ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨by linarith, by linarith [norm_nonneg (z : ℂ)]⟩
      obtain ⟨x, hxz⟩ : ∃ x : A, (x : ℂ) = (((1 - ‖(z : ℂ)‖ / 2) / ‖(z : ℂ)‖ : ℝ) : ℂ) * z :=
        ⟨⟨⟨_, mem_closedBall_zero_iff.2 (hx.trans_le hx1.2)⟩,
          (Set.mem_of_eq_of_mem hx hx1 : ‖_‖ ∈ Icc (1 / 2 : ℝ) 1)⟩, rfl⟩
      refine ⟨x, Subtype.ext ?_⟩
      change (((2 - 2 * ‖(x : ℂ)‖) / ‖(x : ℂ)‖ : ℝ) : ℂ) * x = z
      rw [hxz, hx, ← mul_assoc, ← Complex.ofReal_mul, mul_sub, mul_div_cancel₀ _ two_ne_zero,
        mul_one, sub_sub_cancel, div_mul_div_cancel₀ (by linarith), div_self hz0,
        Complex.ofReal_one, one_mul]
  have hq : ∀ x y, q x = q y ↔ (mk x : Z.Surface) = mk y := fun x y => by
    rw [mk_eq_mk_iff_norm]
    constructor
    · intro h
      have h1 : c x = c y := congrArg Subtype.val h
      have h2 : ‖(x : ℂ)‖ = ‖(y : ℂ)‖ := by linarith [hn x, hn y, congrArg norm h1]
      by_cases h3 : ‖(x : ℂ)‖ = 1
      · exact Or.inr ⟨h3, h2 ▸ h3⟩
      · refine Or.inl (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
          (div_ne_zero (fun h => h3 (by linarith)) (hA0 x))) (h1.trans ?_)))
        simp only [c, h2]
    · rintro (h | ⟨h1, h2⟩)
      · exact congrArg q (Subtype.ext h)
      · exact Subtype.ext (by simp [q, c, h1, h2])
  let F : Metric.closedBall (0 : ℂ) 1 → Y := fun z => φ (mk (Function.surjInv hqs z : A))
  have hFq : ∀ x, F (q x) = φ (mk x) := fun x =>
    congrArg φ ((hq _ _).1 (Function.surjInv_eq hqs (q x)))
  have hF : Continuous F := (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2
    ((hφ.continuous.comp (continuous_mk.comp continuous_subtype_val)).congr fun x => (hFq x).symm)
  refine ⟨F, (hF.isClosedEmbedding fun z w e => ?_).isEmbedding, ?_⟩
  · rw [← Function.surjInv_eq hqs z, ← Function.surjInv_eq hqs w]
    exact (hq _ _).2 (hφ.injective e)
  · rw [markedComplement, setOf_polar Z (Icc_subset_Icc_left (by norm_num)), ← image_comp]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (Function.surjInv hqs z).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hFq ⟨z, hz⟩⟩

end BorderedFloer.PointedMatchedCircle.Surface
