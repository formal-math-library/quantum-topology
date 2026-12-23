import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous families of homeomorphisms carrying a tuple to the nearby ones

A family of homeomorphisms of a space `X` with parameter in `T` is a homeomorphism of `T × X`
over `T`. In a manifold without boundary, distinct points `a j` have such a family, parametrised
by the tuples `u` near `a`, which carries each `a j` to `u j`: in disjoint charts around the
points push `z` to `z + max 0 (1 - ‖z - a‖ / r) • v`, one point after the other.

## Main results

* `ConfigurationSpace.exists_push_family`: pushes of a normed space, jointly continuous with
  their inverses.
* `ConfigurationSpace.exists_motionFamily`: the family carrying a tuple to the nearby ones.
-/

open Set Metric Topology Filter

noncomputable section

namespace ConfigurationSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The weight of a push is Lipschitz with constant `1 / r`. -/
theorem abs_weight_sub_le (a : E) {r : ℝ} (hr : 0 < r) (x y : E) :
    |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - ‖x - a‖ / r - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r by ring, abs_div,
    abs_of_pos hr]
  refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq ?_) hr.le
  rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- The pushes at `a` by the vectors shorter than `r` form a family of homeomorphisms that rest
off the closed ball of radius `r`. -/
theorem exists_push_family (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ Φ : ball (0 : E) r × E ≃ₜ ball (0 : E) r × E, (∀ p, (Φ p).1 = p.1) ∧
      (∀ v, (Φ (v, a)).2 = a + v.1) ∧ ∀ v z, z ∉ closedBall a r → (Φ (v, z)).2 = z := by
  set φ : E → ℝ := fun z => max 0 (1 - ‖z - a‖ / r) with hφ
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => le_max_left _ _
  have hφ1 : ∀ z, φ z ≤ 1 := fun z =>
    max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (z - a)) hr.le])
  have hLip : ∀ x y, |φ x - φ y| ≤ ‖x - y‖ / r := abs_weight_sub_le a hr
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbij : ∀ v : ball (0 : E) r, Function.Bijective fun z => z + φ z • v.1 := fun v => by
    have hv : ‖v.1‖ < r := mem_ball_zero_iff.1 v.2
    have hK : ∀ w, ContractingWith (‖v.1‖ / r).toNNReal fun z => w - φ z • v.1 := fun w =>
      ⟨Real.toNNReal_lt_one.2 ((div_lt_one hr).2 hv), LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
          Real.coe_toNNReal _ (by positivity), dist_eq_norm, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_right (hLip x y) (norm_nonneg _)).trans_eq (by ring)⟩
    refine ⟨fun x y hxy => (hK (x + φ x • v.1)).fixedPoint_unique'
      (add_sub_cancel_right x _) ?_, fun w => ?_⟩
    · show x + φ x • v.1 - φ y • v.1 = y
      rw [show x + φ x • v.1 = y + φ y • v.1 from hxy, add_sub_cancel_right]
    · obtain ⟨z, hz⟩ : ∃ z, w - φ z • v.1 = z := ⟨_, (hK w).fixedPoint_isFixedPt⟩
      refine ⟨z, ?_⟩
      show z + φ z • v.1 = w
      nth_rw 1 [← hz]
      rw [sub_add_cancel]
  let q : ball (0 : E) r × E → E := fun p => (Equiv.ofBijective _ (hbij p.1)).symm p.2
  have hq : ∀ p, q p = p.2 - φ (q p) • p.1.1 := fun p =>
    eq_sub_of_add_eq ((Equiv.ofBijective _ (hbij p.1)).apply_symm_apply p.2)
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun p₀ => by
    have hv₀ : ‖p₀.1.1‖ / r < 1 := (div_lt_one hr).2 (mem_ball_zero_iff.1 p₀.1.2)
    have hbound : ∀ p, ‖q p - q p₀‖ ≤
        (‖p.2 - p₀.2‖ + ‖p.1.1 - p₀.1.1‖) / (1 - ‖p₀.1.1‖ / r) := fun p => by
      have hsplit : q p - q p₀ = (p.2 - p₀.2) - φ (q p) • (p.1.1 - p₀.1.1) -
          (φ (q p) - φ (q p₀)) • p₀.1.1 := by
        conv_lhs => rw [hq p, hq p₀]
        rw [smul_sub, sub_smul]
        abel
      have h1 : ‖q p - q p₀‖ ≤ ‖p.2 - p₀.2‖ + ‖p.1.1 - p₀.1.1‖ +
          ‖q p - q p₀‖ / r * ‖p₀.1.1‖ := by
        conv_lhs => rw [hsplit]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl ?_)) ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg _)
      rw [le_div_iff₀ (sub_pos.2 hv₀)]
      calc ‖q p - q p₀‖ * (1 - ‖p₀.1.1‖ / r)
          = ‖q p - q p₀‖ - ‖q p - q p₀‖ / r * ‖p₀.1.1‖ := by ring
        _ ≤ _ := by linarith
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hcont : Continuous fun p : ball (0 : E) r × E => p.2 + φ p.2 • p.1.1 := by fun_prop
  refine ⟨{
    toFun := fun p => (p.1, p.2 + φ p.2 • p.1.1)
    invFun := fun p => (p.1, q p)
    left_inv := fun p => Prod.ext rfl ((Equiv.ofBijective _ (hbij p.1)).symm_apply_apply p.2)
    right_inv := fun p => Prod.ext rfl ((Equiv.ofBijective _ (hbij p.1)).apply_symm_apply p.2)
    continuous_toFun := continuous_fst.prodMk hcont
    continuous_invFun := continuous_fst.prodMk hqc }, fun _ => rfl, fun v => ?_, fun v z hz => ?_⟩
  · simp [hφ]
  · rw [mem_closedBall, dist_eq_norm, not_le, ← one_lt_div hr] at hz
    simp [hφ, max_eq_left (sub_nonpos.2 hz.le)]

variable {X : Type*} [TopologicalSpace X]

/-- A family of homeomorphisms pulled back along a map of the parameters. -/
theorem exists_comp_family {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    (Φ : T × X ≃ₜ T × X) (hΦ : ∀ p, (Φ p).1 = p.1) {f : T' → T} (hf : Continuous f) :
    ∃ Ψ : T' × X ≃ₜ T' × X, (∀ p, (Ψ p).1 = p.1) ∧
      ∀ t x, (Ψ (t, x)).2 = (Φ (f t, x)).2 := by
  have hs : ∀ p, (Φ.symm p).1 = p.1 := fun p => by rw [← hΦ (Φ.symm p), Φ.apply_symm_apply]
  refine ⟨{
    toFun := fun p => (p.1, (Φ (f p.1, p.2)).2)
    invFun := fun p => (p.1, (Φ.symm (f p.1, p.2)).2)
    left_inv := fun p => Prod.ext rfl ?_
    right_inv := fun p => Prod.ext rfl ?_
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, fun _ => rfl, fun _ _ => rfl⟩
  · show (Φ.symm (f p.1, (Φ (f p.1, p.2)).2)).2 = p.2
    rw [show ((f p.1, (Φ (f p.1, p.2)).2) : T × X) = Φ (f p.1, p.2) from
      Prod.ext (hΦ (f p.1, p.2)).symm rfl, Φ.symm_apply_apply]
  · show (Φ (f p.1, (Φ.symm (f p.1, p.2)).2)).2 = p.2
    rw [show ((f p.1, (Φ.symm (f p.1, p.2)).2) : T × X) = Φ.symm (f p.1, p.2) from
      Prod.ext (hs (f p.1, p.2)).symm rfl, Φ.apply_symm_apply]

variable [T2Space X]

/-- The pushes carried along a chart: a family that moves the centre of a ball of the target to
all points of the ball and rests outside the closed ball. -/
theorem exists_chart_push_family (ψ : OpenPartialHomeomorph X E) (a : E) {r : ℝ} (hr : 0 < r)
    (hball : closedBall a r ⊆ ψ.target) :
    ∃ Φ : ball (0 : E) r × X ≃ₜ ball (0 : E) r × X, (∀ p, (Φ p).1 = p.1) ∧
      (∀ v, (Φ (v, ψ.symm a)).2 = ψ.symm (a + v.1)) ∧
      ∀ v x, x ∉ ψ.symm '' closedBall a r → (Φ (v, x)).2 = x := by
  classical
  obtain ⟨P, hP, hPa, hPout⟩ := exists_push_family a hr
  let G : ball (0 : E) r → E → E := fun v z => (P (v, z)).2
  let G' : ball (0 : E) r → E → E := fun v z => (P.symm (v, z)).2
  have hG : ∀ v z, P (v, z) = (v, G v z) := fun v z => Prod.ext (hP _) rfl
  have hG' : ∀ v z, P.symm (v, z) = (v, G' v z) := fun v z =>
    Prod.ext (by rw [← hP (P.symm (v, z)), P.apply_symm_apply]) rfl
  have hGG' : ∀ v z, G v (G' v z) = z := fun v z =>
    congrArg Prod.snd ((congrArg P (hG' v z)).symm.trans (P.apply_symm_apply _))
  have hG'G : ∀ v z, G' v (G v z) = z := fun v z =>
    congrArg Prod.snd ((congrArg P.symm (hG v z)).symm.trans (P.symm_apply_apply _))
  have hout' : ∀ v z, z ∉ closedBall a r → G' v z = z := fun v z hz => by
    conv_lhs => rw [← hPout v z hz]
    exact hG'G v z
  have hkeep : ∀ (H H' : E → E), (∀ z, H' (H z) = z) → (∀ z ∉ closedBall a r, H' z = z) →
      ∀ z ∈ closedBall a r, H z ∈ closedBall a r := fun H H' hinv hrest z hz => by
    by_contra h
    exact h (((hrest _ h).symm.trans (hinv z)).symm ▸ hz)
  let act : (ball (0 : E) r → E → E) → ball (0 : E) r × X → X := fun H p =>
    if p.2 ∈ ψ.source then ψ.symm (H p.1 (ψ p.2)) else p.2
  have hinv : ∀ (H H' : ball (0 : E) r → E → E), (∀ v z, H' v (H v z) = z) →
      (∀ v, ∀ z ∉ closedBall a r, H v z = z) → (∀ v, ∀ z ∉ closedBall a r, H' v z = z) →
      ∀ p, act H' (p.1, act H p) = p.2 := fun H H' hHH hH hH' p => by
    by_cases hx : p.2 ∈ ψ.source
    · have ht : H p.1 (ψ p.2) ∈ ψ.target := by
        by_cases h : ψ p.2 ∈ closedBall a r
        · exact hball (hkeep _ _ (hHH p.1) (hH' p.1) _ h)
        · exact (hH p.1 _ h).symm ▸ ψ.map_source hx
      simp [act, hx, ψ.map_target ht, ψ.right_inv ht, hHH, ψ.left_inv hx]
    · simp [act, hx]
  have hC : IsCompact (closedBall a r) := isCompact_closedBall a r
  refine ⟨{
    toFun := fun p => (p.1, act G p)
    invFun := fun p => (p.1, act G' p)
    left_inv := fun p => Prod.ext rfl (hinv G G' hG'G hPout hout' p)
    right_inv := fun p => Prod.ext rfl (hinv G' G hGG' hout' hPout p)
    continuous_toFun := continuous_fst.prodMk (ψ.continuous_extend_id hC hball
      (continuous_snd.comp P.continuous) hPout
      fun v => hkeep _ _ (hG'G v) (hout' v))
    continuous_invFun := continuous_fst.prodMk (ψ.continuous_extend_id hC hball
      (continuous_snd.comp P.symm.continuous) hout'
      fun v => hkeep _ _ (hGG' v) (hPout v)) }, fun _ => rfl, fun v => ?_, fun v x hx => ?_⟩
  · have ha : a ∈ ψ.target := hball (mem_closedBall_self hr.le)
    show act G (v, ψ.symm a) = ψ.symm (a + v.1)
    simp only [act, if_pos (ψ.map_target ha), ψ.right_inv ha]
    exact congrArg ψ.symm (hPa v)
  · show act G (v, x) = x
    by_cases hxs : x ∈ ψ.source
    · have : ψ x ∉ closedBall a r := fun h => hx ⟨_, h, ψ.left_inv hxs⟩
      simp only [act, if_pos hxs]
      rw [show G v (ψ x) = ψ x from hPout v _ this, ψ.left_inv hxs]
    · simp [act, hxs]

variable [ChartedSpace E X]

variable (E) in
include E in
/-- **Motions.** Near a tuple of distinct points of a manifold there is a family of
homeomorphisms, continuous in the tuple, that carries the tuple to the nearby ones. -/
theorem exists_motionFamily {κ : Type*} [Finite κ] {a : κ → X} (ha : Function.Injective a) :
    ∃ U : Set (κ → X), IsOpen U ∧ a ∈ U ∧
      ∃ Φ : U × X ≃ₜ U × X, (∀ p, (Φ p).1 = p.1) ∧ ∀ u i, (Φ (u, a i)).2 = u.1 i := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range a).t2_separation
  let ψ : κ → OpenPartialHomeomorph X E := fun i => chartAt E (a i)
  have hs : ∀ i, a i ∈ (ψ i).source := fun i => mem_chart_source E (a i)
  have hr : ∀ i, ∃ r > 0, closedBall (ψ i (a i)) r ⊆
      (ψ i).target ∩ (ψ i).symm ⁻¹' V (a i) := fun i => nhds_basis_closedBall.mem_iff.1
    (inter_mem ((ψ i).open_target.mem_nhds ((ψ i).map_source (hs i)))
      (((ψ i).continuousAt_symm ((ψ i).map_source (hs i))).preimage_mem_nhds
        (by rw [(ψ i).left_inv (hs i)]; exact (hV _).2.mem_nhds (hV _).1)))
  choose r hr0 hball using hr
  have hW : ∀ i, IsOpen ((ψ i).source ∩ ψ i ⁻¹' ball (ψ i (a i)) (r i)) := fun i =>
    (ψ i).isOpen_inter_preimage isOpen_ball
  let U : Set (κ → X) :=
    ⋂ i, (fun u => u i) ⁻¹' ((ψ i).source ∩ ψ i ⁻¹' ball (ψ i (a i)) (r i))
  refine ⟨U, isOpen_iInter_of_finite fun i => (hW i).preimage (continuous_apply i),
    mem_iInter.2 fun i => ⟨hs i, mem_ball_self (hr0 i)⟩, ?_⟩
  have huV : ∀ (u : U) i, u.1 i ∈ V (a i) := fun u i => by
    have h := mem_iInter.1 u.2 i
    have := (hball i (ball_subset_closedBall h.2)).2
    rwa [mem_preimage, (ψ i).left_inv h.1] at this
  suffices h : ∀ s : Finset κ, ∃ Φ : U × X ≃ₜ U × X, (∀ p, (Φ p).1 = p.1) ∧
      (∀ u, ∀ i ∈ s, (Φ (u, a i)).2 = u.1 i) ∧
        ∀ u x, (∀ i ∈ s, x ∉ V (a i)) → (Φ (u, x)).2 = x by
    obtain ⟨Φ, h1, h2, -⟩ := h Finset.univ
    exact ⟨Φ, h1, fun u i => h2 u i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, fun _ => rfl, by simp, fun _ _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨Φ, hΦ, hΦa, hΦout⟩ := ih
    obtain ⟨P, hP, hPa, hPout⟩ := exists_chart_push_family (ψ i) (ψ i (a i)) (hr0 i)
      ((hball i).trans inter_subset_left)
    let f : U → ball (0 : E) (r i) := fun u => ⟨ψ i (u.1 i) - ψ i (a i),
      mem_ball_zero_iff.2 (mem_ball_iff_norm.1 (mem_iInter.1 u.2 i).2)⟩
    have hf : Continuous f := by
      refine Continuous.subtype_mk (Continuous.sub ?_ continuous_const) _
      exact (ψ i).continuousOn.comp_continuous
        ((continuous_apply i).comp continuous_subtype_val) fun u => (mem_iInter.1 u.2 i).1
    obtain ⟨Ψ, hΨ, hΨf⟩ := exists_comp_family P hP hf
    have hrest : ∀ u x, x ∉ V (a i) → (Ψ (u, x)).2 = x := fun u x hx => by
      rw [hΨf]
      exact hPout _ _ fun ⟨z, hz, e⟩ => hx (e ▸ (hball i hz).2)
    have hsep : ∀ {x j}, x ∈ V (a j) → j ≠ i → x ∉ V (a i) := fun hx hj hx' =>
      disjoint_left.1 (hdisj (mem_range_self _) (mem_range_self _) fun e => hj (ha e)) hx hx'
    refine ⟨Φ.trans Ψ, fun p => (hΨ _).trans (hΦ p), fun u j hj => ?_, fun u x hx => ?_⟩
    · show (Ψ (Φ (u, a j))).2 = _
      rw [show Φ (u, a j) = (u, (Φ (u, a j)).2) from Prod.ext (hΦ _) rfl]
      rcases eq_or_ne j i with rfl | hji
      · rw [hΦout u _ fun k hk => ?_, hΨf]
        · have h := hPa (f u)
          rw [(ψ j).left_inv (hs j)] at h
          rw [h, show ψ j (a j) + (f u).1 = ψ j (u.1 j) from add_sub_cancel _ _,
            (ψ j).left_inv (mem_iInter.1 u.2 j).1]
        · exact fun hk' => disjoint_left.1 (hdisj (mem_range_self _) (mem_range_self _)
            fun e => hi (by rwa [ha e])) (hV (a j)).1 hk'
      · rw [hΦa u j ((Finset.mem_insert.1 hj).resolve_left hji)]
        exact hrest u _ (hsep (huV u j) hji)
    · show (Ψ (Φ (u, x))).2 = x
      rw [show Φ (u, x) = (u, (Φ (u, x)).2) from Prod.ext (hΦ _) rfl,
        hΦout u x fun k hk => hx k (Finset.mem_insert_of_mem hk),
        hrest u x (hx i (Finset.mem_insert_self _ _))]

end ConfigurationSpace
