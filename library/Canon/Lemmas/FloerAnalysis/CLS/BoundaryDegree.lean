/-
Invariants of paths on the boundary of a function in a twice punctured surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings

/-!
# Boundaries in a twice punctured surface

Let a function on a closed surface be constant near the points off two crossing families of
curves and jump by the passages of boundary paths.  An additive invariant of paths of the surface
without two points `w` and `z` off the curves sums on these paths to the difference of the values
at `z` and at `w` times its value on a small circle round `z`.

## Main results

* `FloerAnalysis.sum_boundary_eq_zsmul`: the sum on the boundary.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- **The boundary of a function in a twice punctured surface.** The sum of an additive invariant
of paths on the boundary paths is the difference of the values at the two points, times its
value on a small circle round the one. -/
theorem sum_boundary_eq_zsmul (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {w z : S} (hw : w ∈ offCurves (range ∘ a) (range ∘ b))
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b)) (hwz : w ≠ z) {T : TopologicalSpace.Opens S}
    (hT : (T : Set S) = {w, z}ᶜ) {s t s' t' : Fin d → ℝ} {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ q in 𝓝 p, f q = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k)))
    {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃p q : T⦄, Path p q → G} (hΘ : IsPathInvariant Θ) {δ : G}
    (hδ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle z ε ζ ∈ T)
      (hc : Continuous fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)),
      Θ (curvePath (fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)) hc 0 (2 * π)) = δ)
    (hA : ∀ k ζ, a k ζ ∈ T) (hB : ∀ k ζ, b k ζ ∈ T) :
    (∑ k, Θ (curvePath (fun ζ => (⟨a k ζ, hA k ζ⟩ : T)) ((ha.continuous k).subtype_mk _)
        (s k) (t k))) +
      ∑ k, Θ (curvePath (fun ζ => (⟨b k ζ, hB k ζ⟩ : T)) ((hb.continuous k).subtype_mk _)
        (s' k) (t' k)) = (f z - f w) • δ := by
  obtain ⟨W, hWf, hW, hwW⟩ := eventually_nhds_iff.1 (hf w hw)
  obtain ⟨V, hVf, hV, hzV⟩ := eventually_nhds_iff.1
    ((hf z hz).and (((isOpen_offCurves (a := range ∘ a) (b := range ∘ b) ha.isClosed_range
      hb.isClosed_range).eventually_mem hz).and (eventually_ne_nhds hwz.symm)))
  set φ := chartAt ℂ z
  -- a disc round `z` inside `V`
  obtain ⟨R, hR, hRV⟩ : ∃ R > 0, closedBall (φ z) R ⊆ φ.target ∩ φ.symm ⁻¹' V :=
    nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (φ.open_target.mem_nhds (mem_chart_target ℂ z))
      ((φ.continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds
        (hV.mem_nhds (by rwa [φ.left_inv (mem_chart_source ℂ z)]))))
  obtain ⟨ε, hεδ, hε, hεR⟩ := (hδ.and (Ioo_mem_nhdsGT hR)).exists
  have hball : closedBall (φ z) ε ⊆ φ.target :=
    ((closedBall_subset_closedBall hεR.le).trans hRV).trans inter_subset_left
  set K : Set S := φ.symm '' closedBall (φ z) ε
  have hKV : K ⊆ V :=
    image_subset_iff.2 (((closedBall_subset_closedBall hεR.le).trans hRV).trans inter_subset_right)
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
  have hwK : w ∉ K := fun h => (hVf w (hKV h)).2.2 rfl
  have hcK : ∀ ζ, coordCircle z ε ζ ∈ K :=
    fun ζ => ⟨_, coordCircle_mem_closedBall z hε.le ζ, rfl⟩
  have hcT : ∀ ζ, coordCircle z ε ζ ∈ T := by
    intro ζ
    rw [← SetLike.mem_coe, hT, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    rintro (h | h)
    · exact hwK (h ▸ hcK ζ)
    · have h1 := (coordCircle_spec hε.le hball ζ).2
      rw [h] at h1
      simp [hε.ne'] at h1
  have hca : ∀ k, Disjoint (range (a k)) K ∧ Disjoint (range (b k)) K := fun k => by
    refine ⟨disjoint_left.2 fun p hp hpK => ?_, disjoint_left.2 fun p hp hpK => ?_⟩
    · exact (hVf p (hKV hpK)).2.1 (Or.inl (mem_iUnion.2 ⟨k, hp⟩))
    · exact (hVf p (hKV hpK)).2.1 (Or.inr (mem_iUnion.2 ⟨k, hp⟩))
  have hrK : range (coordCircle z ε) ⊆ K := range_subset_iff.2 hcK
  -- the curves and the small circle
  set g : (Fin d ⊕ Fin d) ⊕ Unit → Circle → T := Sum.elim
    (Sum.elim (fun k ζ => ⟨a k ζ, hA k ζ⟩) (fun k ζ => ⟨b k ζ, hB k ζ⟩))
    (fun _ ζ => ⟨coordCircle z ε ζ, hcT ζ⟩)
  set g₀ : (Fin d ⊕ Fin d) ⊕ Unit → Circle → S := fun i ζ => (g i ζ : S)
  have hinter : ∀ i j, i ≠ j → (range (g₀ i) ∩ range (g₀ j)).Finite := by
    have hfin := finite_curves_inter ha hb hab
    rintro ((i | i) | i) ((j | j) | j) hij
    · exact finite_empty.subset (ha.disjoint fun h => hij (by rw [h])).inter_eq.subset
    · exact hfin.subset (inter_subset_inter (subset_iUnion (fun k => range (a k)) i)
        (subset_iUnion (fun k => range (b k)) j))
    · exact finite_empty.subset ((hca i).1.mono_right hrK).inter_eq.subset
    · exact hfin.subset (inter_comm _ _ ▸ inter_subset_inter
        (subset_iUnion (fun k => range (a k)) j) (subset_iUnion (fun k => range (b k)) i))
    · exact finite_empty.subset (hb.disjoint fun h => hij (by rw [h])).inter_eq.subset
    · exact finite_empty.subset ((hca i).2.mono_right hrK).inter_eq.subset
    · exact finite_empty.subset ((hca j).1.mono_right hrK).symm.inter_eq.subset
    · exact finite_empty.subset ((hca j).2.mono_right hrK).symm.inter_eq.subset
    · exact absurd rfl hij
  have hinj : ∀ i, Function.Injective (g₀ i) := by
    rintro ((k | k) | k)
    exacts [ha.injective k, hb.injective k, injective_coordCircle hε hball]
  have hdiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g₀ i (Circle.exp θ) := by
    rintro ((k | k) | k)
    exacts [ha.contMDiff k, hb.contMDiff k, contMDiff_coordCircle hε.le hball]
  have hg : IsArrangement g := by
    refine ⟨fun i p q h => hinj i (congrArg Subtype.val h), fun i x =>
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := T)
        (fun θ : ℝ => g i (Circle.exp θ)) univ x).1 (hdiff i x), ?_, fun i j hij => ?_⟩
    · rintro ((k | k) | k) ζ
      exacts [ha.velocity_ne_zero k ζ, hb.velocity_ne_zero k ζ,
        velocity_coordCircle_ne_zero hε hball ζ]
    · refine ((hinter i j hij).preimage Subtype.val_injective.injOn).subset ?_
      rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      exact ⟨⟨p, rfl⟩, q, congrArg Subtype.val hq⟩
  have hoff : ∀ p : T, p ∉ ⋃ i, range (g i) →
      (p : S) ∈ offCurves (range ∘ a) (range ∘ b) ∧ (p : S) ∉ range (coordCircle z ε) := by
    refine fun p hp => ⟨fun h => ?_, fun ⟨ζ, hζ⟩ =>
      hp (mem_iUnion.2 ⟨.inr (), ζ, Subtype.ext hζ⟩)⟩
    rcases h with h | h
    · obtain ⟨k, ζ, hζ⟩ := mem_iUnion.1 h
      exact hp (mem_iUnion.2 ⟨.inl (.inl k), ζ, Subtype.ext hζ⟩)
    · obtain ⟨k, ζ, hζ⟩ := mem_iUnion.1 h
      exact hp (mem_iUnion.2 ⟨.inl (.inr k), ζ, Subtype.ext hζ⟩)
  -- the function of compact support
  set m : ℤ := f z - f w
  set F : S → ℤ := fun p => f p - f z + m * outside z ε p
  have hKin : φ.symm '' ball (φ z) ε ⊆ K := image_mono ball_subset_closedBall
  have hU : IsOpen (φ.symm '' ball (φ z) ε) :=
    φ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball)
  have hzU : z ∈ φ.symm '' ball (φ z) ε :=
    ⟨_, mem_ball_self hε, φ.left_inv (mem_chart_source ℂ z)⟩
  have hFU : ∀ p ∈ φ.symm '' ball (φ z) ε ∪ (W ∩ Kᶜ), F p = 0 := by
    rintro p (hp | ⟨hpW, hpK⟩)
    · simp [F, outside, φ, show p ∈ K from hKin hp, (hVf p (hKV (hKin hp))).1, K]
    · simp [F, m, outside, φ, show p ∉ K from hpK, hWf p hpW, K]
  have hcl : IsCompact (closure {p : T | p ∉ ⋃ i, range (g i) ∧ F p ≠ 0}) := by
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : T → S) ⁻¹'
      (φ.symm '' ball (φ z) ε ∪ (W ∩ Kᶜ))ᶜ) ?_ isClosed_closure (closure_minimal
        (fun p hp hpU => hp.2 (hFU p hpU))
        (((hU.union (hW.inter hKc.isOpen_compl)).isClosed_compl).preimage continuous_subtype_val))
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun p hp => ?_]
    · exact (hU.union (hW.inter hKc.isOpen_compl)).isClosed_compl.isCompact
    · refine ⟨⟨p, ?_⟩, rfl⟩
      rw [← SetLike.mem_coe, hT, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      exacts [hp (Or.inr ⟨hwW, hwK⟩), hp (Or.inl hzU)]
  have h := hg.sum_curvePath_eq_zero hΘ (f := fun p : T => F p) (fun p hp => ?_) hcl
    (s := Sum.elim (Sum.elim s s') fun _ => m * (2 * π)) (t := Sum.elim (Sum.elim t t') 0)
    (fun i θ hθ _ _ => ?_)
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply] at h
    set c : Circle → T := fun ζ => ⟨coordCircle z ε ζ, hcT ζ⟩
    have hc : Continuous c := hg.continuous (.inr ())
    have hturn : Θ (curvePath c hc (m * (2 * π)) 0) = -(m • δ) := by
      have h1 := hΘ.curvePath_trans hc 0 (2 * π * m) 0
      rw [hΘ.curvePath_two_pi_mul hc m, hεδ hcT hc, curvePath_eq_primitive hc hΘ 0 0,
        sub_self, mul_comm (2 * π)] at h1
      exact eq_neg_of_add_eq_zero_right h1
    rw [← sub_eq_zero, sub_eq_add_neg, ← hturn]
    exact h
  · have hKp : ∀ᶠ q in 𝓝 (p : S), q ∈ K ↔ (p : S) ∈ K :=
      eventually_mem_coordDisc hε hball (hoff p hp).2
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hf _ (hoff p hp).1).and hKp)] with q ⟨h1, h2⟩
    simp only [F, h1]
    refine congrArg (fun x => f p - f z + m * x) ?_
    by_cases hpK : (p : S) ∈ K
    · exact (if_pos (h2.2 hpK)).trans (if_pos hpK).symm
    · exact (if_neg (mt h2.1 hpK)).trans (if_neg hpK).symm
  · rw [hasJump_coe_iff T (g i) F θ]
    have hzero : ∀ {c : Circle → S}, Disjoint (range c) K →
        HasJump (fun p => m * outside z ε p) c θ 0 := fun {c} hd => by
      have hev : ∀ᶠ q in 𝓝 (c (Circle.exp θ)), outside z ε q = 1 := by
        filter_upwards [hKc.isOpen_compl.mem_nhds (disjoint_left.1 hd (mem_range_self _))]
          with q hq
        simp [outside, show q ∉ K from hq, K, φ]
      filter_upwards [((tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds).eventually hev,
        ((tendsto_sidePoint c θ).comp ((continuous_neg.tendsto' 0 0
          neg_zero).mono_left nhdsWithin_le_nhds)).eventually hev] with η h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, h2, sub_self]
    rcases i with (k | k) | k
    · have h := ((hja k θ fun j ⟨ζ, hζ⟩ => hθ (.inl (.inr j)) (by simp)
        ⟨ζ, Subtype.ext hζ⟩).sub (hasJump_const (f z))).add (hzero (hca k).1)
      rw [sub_zero, add_zero] at h
      exact h
    · have h := ((hjb k θ fun j ⟨ζ, hζ⟩ => hθ (.inl (.inl j)) (by simp)
        ⟨ζ, Subtype.ext hζ⟩).sub (hasJump_const (f z))).add (hzero (hca k).2)
      rw [sub_zero, add_zero] at h
      exact h
    · simp only [Sum.elim_inr, Pi.zero_apply]
      have hcc : crossCount θ (m * (2 * π)) 0 = -m := by
        rw [crossCount_swap]
        simpa using DomainDetermines.crossCount_add_int_mul θ 0 m
      have hev : ∀ᶠ q in 𝓝 (coordCircle z ε (Circle.exp θ)), f q = f z :=
        eventually_nhds_iff.2 ⟨V, fun q hq => (hVf q hq).1, hV, hKV (hcK _)⟩
      rw [hcc]
      filter_upwards [((tendsto_sidePoint _ θ).mono_left nhdsWithin_le_nhds).eventually hev,
        ((tendsto_sidePoint _ θ).comp ((continuous_neg.tendsto' 0 0
          neg_zero).mono_left nhdsWithin_le_nhds)).eventually hev,
        hasJump_outside hε hball θ] with η h1 h2 h3
      simp only [Function.comp_apply] at h2
      show F (sidePoint (coordCircle z ε) θ η) - F (sidePoint (coordCircle z ε) θ (-η)) = -m
      simp only [F, h1, h2]
      linear_combination m * h3

end FloerAnalysis
