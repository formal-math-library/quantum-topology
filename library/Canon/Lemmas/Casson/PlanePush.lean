/-
Sliding points of a Heegaard surface inside the planes of adapted charts.
-/
import Canon.Lemmas.Casson.ChartTransition
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Canon.Lemmas.Topology.DiscHomogeneous
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-!
# Sliding points of a Heegaard surface

The plane of an adapted chart is an open subset of the surface `H₁ ∩ H₂`.  A push of this plane
with compact support away from a point `x₀` is a homeomorphism of the surface, homotopic to the
identity relative to `x₀`, and it preserves the orientation which the adapted charts induce.  When
the surface is connected and the planes of adapted charts cover it, such homeomorphisms move
every point other than `x₀` to every other one.

## Main definitions

* `Casson.planeMap`: the plane of an adapted chart, as a map to the surface.
* `Casson.SlidesTo`: a homeomorphism of the surface of this kind moves one point to another.

## Main results

* `Casson.isOpenEmbedding_planeMap`: the plane is open in the surface.
* `Casson.slidesTo_of_ne`: every point other than `x₀` slides to every other one.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff
open Casson.IsCassonOrientation (IsDiscChart)

namespace Casson

/-- A push of the plane by a vector shorter than its radius is a homeomorphism that preserves
orientation at every point. -/
theorem exists_homeomorph_push (a : ℂ) {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : ‖v‖ < r) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, H z = DiscHomogeneous.push a r v z) ∧
      ∀ z, IsOrientationPreservingAt H z := by
  set f := DiscHomogeneous.push a r v
  set q : ℝ := 1 - ‖v‖ / r with hqdef
  have hq : 0 < q := by
    rw [hqdef, sub_pos, div_lt_one hr]
    exact hv
  -- a push moves two points by amounts that differ by less than their distance
  have hdiff : ∀ z z', ‖(f z - f z') - (z - z')‖ ≤ (1 - q) * ‖z - z'‖ := fun z z' => by
    have e : (f z - f z') - (z - z') =
        ((DiscHomogeneous.bump a r z - DiscHomogeneous.bump a r z' : ℝ) : ℂ) * v := by
      simp only [f, DiscHomogeneous.push]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, hqdef, sub_sub_cancel]
    calc |DiscHomogeneous.bump a r z - DiscHomogeneous.bump a r z'| * ‖v‖
        ≤ ‖z - z'‖ / r * ‖v‖ :=
          mul_le_mul_of_nonneg_right (DiscHomogeneous.abs_bump_sub_le a hr z z') (norm_nonneg v)
      _ = ‖v‖ / r * ‖z - z'‖ := by ring
  have hlow : ∀ z z', q * ‖z - z'‖ ≤ ‖f z - f z'‖ := fun z z' => by
    have h := norm_sub_norm_le (z - z') (f z - f z')
    rw [norm_sub_rev (z - z')] at h
    linarith [hdiff z z']
  let E : ℂ ≃ ℂ := Equiv.ofBijective f ⟨DiscHomogeneous.push_injective a hr hv, fun w =>
    let ⟨t, _, _, _, ht⟩ := DiscHomogeneous.exists_push_eq a hr v w
    ⟨_, ht⟩⟩
  have hsymm : Continuous E.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨q⁻¹, (inv_pos.2 hq).le⟩) fun w w' => ?_).continuous
    show dist (E.symm w) (E.symm w') ≤ q⁻¹ * dist w w'
    rw [dist_eq_norm, dist_eq_norm, ← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]
    calc q * ‖E.symm w - E.symm w'‖ ≤ ‖f (E.symm w) - f (E.symm w')‖ := hlow _ _
      _ = ‖w - w'‖ := by
        rw [show f (E.symm w) = w from E.apply_symm_apply w,
          show f (E.symm w') = w' from E.apply_symm_apply w']
  refine ⟨⟨E, DiscHomogeneous.continuous_push a r v, hsymm⟩, fun z => rfl, fun z => ?_⟩
  refine isOrientationPreservingAt_of_segment one_pos
    (DiscHomogeneous.continuous_push a r v).continuousOn fun t ht y hy h => ?_
  change (1 - t) • (f y - f z) + t • (y - z) = 0 at h
  have hne : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
  have e : y - z = -((1 - t) • ((f y - f z) - (y - z))) := by
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ h
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h' : ‖y - z‖ ≤ (1 - q) * ‖y - z‖ := by
    conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    calc (1 - t) * ‖(f y - f z) - (y - z)‖ ≤ 1 * ‖(f y - f z) - (y - z)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
      _ ≤ (1 - q) * ‖y - z‖ := by rw [one_mul]; exact hdiff y z
  nlinarith [mul_pos hq hne]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The plane `v 2 = 0` of an adapted chart, as a map to the surface. -/
def planeMap (hψ : IsDiscChart o H₁ H₂ ψ) (z : ℂ) : ↥(H₁ ∩ H₂) :=
  ⟨ψ !₂[z.re, z.im, 0], (hψ.2.1 _).2 (by simp), (hψ.2.2.1 _).2 (by simp)⟩

/-- The value of the plane map. -/
theorem coe_planeMap (hψ : IsDiscChart o H₁ H₂ ψ) (z : ℂ) :
    (planeMap hψ z : M) = ψ !₂[z.re, z.im, 0] :=
  rfl

/-- The points of the surface in the range of an adapted chart lie on its plane. -/
theorem exists_planeMap_eq (hψ : IsDiscChart o H₁ H₂ ψ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ψ v ∈ H₁ ∩ H₂) : v = !₂[(⟨v 0, v 1⟩ : ℂ).re, (⟨v 0, v 1⟩ : ℂ).im, 0] := by
  have h2 : v 2 = 0 := le_antisymm ((hψ.2.1 v).1 hv.1) ((hψ.2.2.1 v).1 hv.2)
  ext i
  fin_cases i <;> simp [h2]

/-- The plane of an adapted chart is open in the surface. -/
theorem isOpenEmbedding_planeMap (hψ : IsDiscChart o H₁ H₂ ψ) :
    IsOpenEmbedding (planeMap hψ) := by
  let e : ℂ ≃ₜ ↥(ψ ⁻¹' (H₁ ∩ H₂)) :=
    { toFun := fun z => ⟨!₂[z.re, z.im, 0], (planeMap hψ z).2⟩
      invFun := fun v => ⟨(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1⟩
      left_inv := fun z => by simp
      right_inv := fun v => Subtype.ext (exists_planeMap_eq hψ v.2).symm
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
        fin_cases i
        exacts [Complex.continuous_re, Complex.continuous_im, continuous_const]
      continuous_invFun := by
        have hc : ∀ i : Fin 3, Continuous fun v : ↥(ψ ⁻¹' (H₁ ∩ H₂)) =>
            (v : EuclideanSpace ℝ (Fin 3)) i := fun i =>
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
        exact Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1)) }
  exact (hψ.1.restrictPreimage (H₁ ∩ H₂)).comp e.isOpenEmbedding

/-- The change of two adapted charts on their planes, in the surface. -/
theorem exists_planeMap_transition (hψ : IsDiscChart o H₁ H₂ ψ) (hψ' : IsDiscChart o H₁ H₂ ψ')
    {z z' : ℂ} (h : planeMap hψ z = planeMap hψ' z') :
    ∃ g : ℂ → ℂ, g z = z' ∧ (∀ᶠ w in 𝓝 z, planeMap hψ' (g w) = planeMap hψ w) ∧
      IsOrientationPreservingAt g z := by
  obtain ⟨g, hg, hev, ho⟩ := exists_planeTransition hψ hψ' (z := z) (z' := z')
    (congrArg Subtype.val h)
  exact ⟨g, hg, hev.mono fun w hw => Subtype.ext hw, ho⟩

variable (o) in
/-- A homeomorphism of the surface that fixes `x₀`, is homotopic to the identity relative to it and
preserves the orientation induced by the adapted charts moves `y` to `y'`. -/
def SlidesTo (x₀ y y' : ↥(H₁ ∩ H₂)) : Prop :=
  ∃ S : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂), S x₀ = x₀ ∧ S y = y' ∧
    (S : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))).HomotopicRel (ContinuousMap.id _) {x₀} ∧
    ∀ ⦃χ χ' : EuclideanSpace ℝ (Fin 3) → M⦄ (hχ : IsDiscChart o H₁ H₂ χ)
      (hχ' : IsDiscChart o H₁ H₂ χ') ⦃z z' : ℂ⦄, planeMap hχ z = y → planeMap hχ' z' = y' →
      ∃ g : ℂ → ℂ, g z = z' ∧ (∀ᶠ w in 𝓝 z, planeMap hχ' (g w) = S (planeMap hχ w)) ∧
        IsOrientationPreservingAt g z

variable {x₀ y y' y'' : ↥(H₁ ∩ H₂)}

/-- Slides compose, through a point on the plane of an adapted chart. -/
theorem SlidesTo.trans (h : SlidesTo o x₀ y y') (h' : SlidesTo o x₀ y' y'')
    (hψ : IsDiscChart o H₁ H₂ ψ) {a : ℂ} (ha : planeMap hψ a = y') : SlidesTo o x₀ y y'' := by
  obtain ⟨S, hS₀, hS, ⟨F⟩, hSo⟩ := h
  obtain ⟨T, hT₀, hT, ⟨G⟩, hTo⟩ := h'
  refine ⟨S.trans T, by simp [hS₀, hT₀], by simp [hS, hT], ⟨?_⟩, fun χ χ' hχ hχ' z z' hz hz' => ?_⟩
  · exact
      { toFun := fun p => G (p.1, F p)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by simp
        map_one_left := fun x => by simp
        prop' := fun s x hx => by
          obtain rfl : x = x₀ := hx
          show G (s, F (s, x)) = T (S x)
          rw [F.eq_fst s (mem_singleton x)]
          show G (s, S x) = T (S x)
          rw [hS₀]
          exact G.eq_fst s (mem_singleton x) }
  · obtain ⟨g₁, h₁z, h₁e, h₁o⟩ := hSo hχ hψ hz ha
    obtain ⟨g₂, h₂z, h₂e, h₂o⟩ := hTo hψ hχ' ha hz'
    refine ⟨g₂ ∘ g₁, by simp [h₁z, h₂z], ?_, IsOrientationPreservingAt.comp (by rwa [h₁z]) h₁o⟩
    have h2 : ∀ᶠ w in 𝓝 z, planeMap hχ' (g₂ (g₁ w)) = T (planeMap hψ (g₁ w)) :=
      h₁o.1.eventually (h₁z.symm ▸ h₂e)
    filter_upwards [h₁e, h2] with w hw hw'
    rw [Function.comp_apply, hw', hw]
    rfl

variable [T2Space M]

/-- Inside the plane of an adapted chart a point slides to every point near it, when the disc
around it avoids the base point. -/
theorem slidesTo_of_planeMap (hψ : IsDiscChart o H₁ H₂ ψ) {a v : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ‖v‖ < r) (hx : ∀ w, ‖w - a‖ ≤ r → planeMap hψ w ≠ x₀) :
    SlidesTo o x₀ (planeMap hψ a) (planeMap hψ (a + v)) := by
  classical
  set ι := (isOpenEmbedding_planeMap hψ).toOpenPartialHomeomorph (planeMap hψ)
  set φ := ι.symm
  have hι : ∀ w, φ (planeMap hψ w) = w := fun w =>
    (isOpenEmbedding_planeMap hψ).toOpenPartialHomeomorph_left_inv (planeMap hψ)
  have hsrc : ∀ w, planeMap hψ w ∈ φ.source := fun w => by simp [φ, ι]
  obtain ⟨H, hH, hHo⟩ := exists_homeomorph_push a hr hv
  set C := closedBall a r
  have hout : ∀ p ∉ C, H p = p := fun p hp => by
    rw [hH]
    exact DiscHomogeneous.push_of_le a hr v (by
      rw [mem_closedBall, dist_eq_norm] at hp
      linarith)
  have hCt : C ⊆ φ.target := fun p _ => by simp [φ, ι]
  obtain ⟨S, -, hin, hnot⟩ := φ.exists_homeomorph_homotopic_id (isCompact_closedBall a r)
    (convex_closedBall a r) hCt H hout
  have hval : ∀ w, S (planeMap hψ w) = planeMap hψ (H w) := fun w => by
    obtain ⟨h1, h2⟩ := hin _ (hsrc w)
    rw [hι] at h2
    rw [← φ.left_inv h1, h2]
    rfl
  let G : unitInterval → ℂ → ℂ := fun s => DiscHomogeneous.push a r (((1 - (s : ℝ) : ℝ) : ℂ) * v)
  have hnorm : ∀ s : unitInterval, ‖(((1 - (s : ℝ) : ℝ) : ℂ) * v)‖ ≤ r := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    nlinarith [s.2.1, norm_nonneg v]
  have hGout : ∀ s, ∀ p ∉ C, G s p = p := fun s p hp =>
    DiscHomogeneous.push_of_le a hr _ (by
      rw [mem_closedBall, dist_eq_norm] at hp
      linarith)
  have hGin : ∀ s, ∀ p ∈ C, G s p ∈ C := fun s p hp => by
    rw [mem_closedBall, dist_eq_norm] at hp ⊢
    exact DiscHomogeneous.norm_push_sub_le a hr (hnorm s) hp
  have hGc : Continuous fun z : unitInterval × ℂ => G z.1 z.2 := by
    have hb := (DiscHomogeneous.continuous_bump a r).comp
      (continuous_snd : Continuous fun z : unitInterval × ℂ => z.2)
    simp only [G, DiscHomogeneous.push, Function.comp_def] at hb ⊢
    fun_prop
  have hx₀ : ∀ s, (if x₀ ∈ φ.source then φ.symm (G s (φ x₀)) else x₀) = x₀ := fun s => by
    split_ifs with h
    · have hp : φ x₀ ∉ C := fun hp => by
        rw [mem_closedBall, dist_eq_norm] at hp
        exact hx _ hp (φ.left_inv h)
      rw [hGout s _ hp, φ.left_inv h]
    · rfl
  have hG0 : ∀ x, (if x ∈ φ.source then φ.symm (G 0 (φ x)) else x) = S x := fun x => by
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hin x h
      rw [← φ.left_inv h1, h2, hH]
      simp [G]
    · exact (hnot x h).symm
  have hS₀ : S x₀ = x₀ := (hG0 x₀).symm.trans (hx₀ 0)
  refine ⟨S, hS₀, ?_, ⟨?_⟩, fun χ χ' hχ hχ' z z' hz hz' => ?_⟩
  · rw [hval, hH, DiscHomogeneous.push_self]
  · exact
      { toFun := fun z => if z.2 ∈ φ.source then φ.symm (G z.1 (φ z.2)) else z.2
        continuous_toFun := φ.continuous_extend_id (isCompact_closedBall a r) hCt hGc hGout hGin
        map_zero_left := hG0
        map_one_left := fun x => by
          by_cases h : x ∈ φ.source <;>
            simp [G, DiscHomogeneous.push, h, φ.left_inv]
        prop' := fun s x hxe => by
          obtain rfl : x = x₀ := hxe
          exact (hx₀ s).trans hS₀.symm }
  · obtain ⟨g₁, h₁z, h₁e, h₁o⟩ := exists_planeMap_transition hχ hψ hz
    obtain ⟨g₂, h₂z, h₂e, h₂o⟩ := exists_planeMap_transition hψ hχ' (z := a + v) hz'.symm
    have hHa : H (g₁ z) = a + v := by rw [h₁z, hH, DiscHomogeneous.push_self]
    refine ⟨g₂ ∘ (H ∘ g₁), by simp [hHa, h₂z], ?_,
      IsOrientationPreservingAt.comp (by rwa [Function.comp_apply, hHa]) ((hHo _).comp h₁o)⟩
    have hc : ContinuousAt (H ∘ g₁) z := H.continuous.continuousAt.comp h₁o.1
    have h2 : ∀ᶠ w in 𝓝 z, planeMap hχ' (g₂ (H (g₁ w))) = planeMap hψ (H (g₁ w)) :=
      hc.eventually ((show (H ∘ g₁) z = a + v from hHa).symm ▸ h₂e)
    filter_upwards [h₁e, h2] with w hw hw'
    rw [Function.comp_apply, Function.comp_apply, hw', ← hw, hval]

omit [T2Space M] in
/-- The surface less a point on the plane of an adapted chart is connected. -/
theorem isPreconnected_compl_singleton (hconn : IsPreconnected (H₁ ∩ H₂))
    (hψ : IsDiscChart o H₁ H₂ ψ) (a : ℂ) [T1Space M] :
    IsPreconnected ({planeMap hψ a}ᶜ : Set ↥(H₁ ∩ H₂)) := by
  have : PreconnectedSpace ↥(H₁ ∩ H₂) := Subtype.preconnectedSpace hconn
  set p := planeMap hψ a
  have hι := isOpenEmbedding_planeMap hψ
  have hD : IsPreconnected (planeMap hψ '' {a}ᶜ) :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) a).image _
        hι.continuous.continuousOn).isPreconnected
  have hDp : planeMap hψ '' {a}ᶜ ⊆ {p}ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hw (hι.injective h)
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov huv => ?_
  wlog hDu : planeMap hψ '' {a}ᶜ ⊆ u generalizing u v
  · exact (this v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v]) ((
      isPreconnected_iff_subset_of_disjoint.1 hD u v hu hv (hDp.trans hcov)
        (subset_empty_iff.1 ((inter_subset_inter_left _ hDp).trans huv.subset))).resolve_left
          hDu)).symm
  refine Or.inl fun x hx => ?_
  by_contra hxu
  obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_univ (u ∩ {p}ᶜ ∪ range (planeMap hψ)) (v ∩ {p}ᶜ)
    ((hu.inter isOpen_compl_singleton).union hι.isOpen_range) (hv.inter isOpen_compl_singleton)
    (fun z _ => by
      by_cases hzp : z = p
      · exact Or.inl (Or.inr ⟨a, hzp.symm⟩)
      · rcases hcov hzp with h | h
        exacts [Or.inl (Or.inl ⟨h, hzp⟩), Or.inr ⟨h, hzp⟩])
    ⟨p, mem_univ _, Or.inr ⟨a, rfl⟩⟩ ⟨x, mem_univ _, (hcov hx).resolve_left hxu, hx⟩
  have hzu : z ∈ u := by
    rcases hz₁ with h | ⟨w, rfl⟩
    · exact h.1
    · exact hDu ⟨w, fun hw => hz₂.2 (congrArg _ hw), rfl⟩
  exact eq_empty_iff_forall_notMem.1 huv z ⟨hz₂.2, hzu, hz₂.1⟩

/-- Every point other than the base point slides to every other one, when the surface is connected
and the planes of adapted charts cover it. -/
theorem slidesTo_of_ne (hconn : IsPreconnected (H₁ ∩ H₂))
    (hcov : ∀ x : ↥(H₁ ∩ H₂), ∃ (χ : EuclideanSpace ℝ (Fin 3) → M)
      (hχ : IsDiscChart o H₁ H₂ χ) (z : ℂ), planeMap hχ z = x)
    (hy : y ≠ x₀) (hy' : y' ≠ x₀) : SlidesTo o x₀ y y' := by
  obtain ⟨χ₀, hχ₀, a₀, ha₀⟩ := hcov x₀
  have hs := isPreconnected_compl_singleton hconn hχ₀ a₀
  rw [ha₀] at hs
  refine hs.induction₂' (SlidesTo o x₀) (fun x hx => ?_)
    (fun x x' x'' _ _ _ h h' => let ⟨χ, hχ, z, hz⟩ := hcov x'; h.trans h' hχ hz) hy hy'
  obtain ⟨χ, hχ, a, rfl⟩ := hcov x
  have hι := isOpenEmbedding_planeMap hχ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_compl_singleton (x := x₀)).preimage hι.continuous) a hx
  have hmem : planeMap hχ '' ball a (r / 4) ∈ 𝓝 (planeMap hχ a) :=
    hι.isOpenMap.image_mem_nhds (ball_mem_nhds a (by linarith))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with x' hx'
  obtain ⟨w, hw, rfl⟩ := hx'
  rw [mem_ball, dist_eq_norm] at hw
  have havoid : ∀ c, ‖c - a‖ < r / 4 → ∀ w, ‖w - c‖ ≤ r / 4 → planeMap hχ w ≠ x₀ :=
    fun c hc w hw => hball (by
      rw [mem_ball, dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub w c a])
  have h1 := slidesTo_of_planeMap hχ (a := a) (v := w - a) (by linarith) hw
    (havoid a (by simpa using by linarith))
  have h2 := slidesTo_of_planeMap hχ (a := w) (v := a - w) (by linarith)
    (by rwa [norm_sub_rev]) (havoid w hw)
  rw [add_sub_cancel] at h1 h2
  exact ⟨h1, h2⟩

end Casson
