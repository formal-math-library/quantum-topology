/-
Isotopies that move the vertices of simplicial complexes with constant velocities.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Linear motions of simplicial complexes extend to isotopies

The vertices of a finite simplicial complex in a vector space move with constant velocities, so that
the complex stays embedded.  Then an isotopy of the space carries it along: it takes the point with
given barycentric coordinates to the point with the same coordinates at every time.  If all moving
vertices stay in a bounded convex open set and the others in its closure, then the isotopy is the
identity outside that set.

The velocities of the points of the complex depend on their places in a Lipschitz way, so they
extend to a Lipschitz field on the space that is zero outside the open set.  Its flow is the
isotopy.

## Main result

* `SimplicialMotion.exists_isotopy`
-/

open Set Metric AffineMap
open scoped NNReal

namespace SimplicialMotion

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex combination of points of the closure of a convex open set lies in that set, if a point
of the set has a positive coefficient. -/
theorem sum_mem_of_mem {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) {w : ι → ℝ}
    (hw : w ∈ stdSimplex ℝ ι) {f : ι → E} (hf : ∀ v, f v ∈ closure U) {v : ι} (hv : 0 < w v)
    (hfv : f v ∈ U) : ∑ i, w i • f i ∈ U := by
  classical
  let φ : E ≃ₜ E := (Homeomorph.smulOfNeZero (w v) hv.ne').trans
    (Homeomorph.addRight (∑ i ∈ Finset.univ.erase v, w i • f i))
  have hφ (x : E) : φ x = ∑ i, w i • Function.update f v x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]
    exact congrArg (w v • x + ·) (Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hsub : φ '' U ⊆ closure U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hφ]
    refine hUc.closure.sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => ?_
    rcases eq_or_ne i v with rfl | hi
    · simpa using subset_closure hx
    · simpa [hi] using hf i
  have h3 := interior_maximal hsub (φ.isOpenMap U hU)
  rw [hUc.interior_closure_eq_interior_of_nonempty_interior (hU.interior_eq.symm ▸ ⟨_, hfv⟩),
    hU.interior_eq] at h3
  simpa [hφ] using h3 ⟨f v, hfv, rfl⟩

/-- A function of places given through a parametrisation is Lipschitz and extends, if its values
differ by at most a multiple of the distances of the places. -/
theorem exists_lipschitzWith [FiniteDimensional ℝ E] {X A : Type*} [PseudoMetricSpace A]
    {S : Set X} {q : X → A} {f : X → E} {C : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist (q x) (q y)) :
    ∃ (g : A → E) (C' : ℝ≥0), LipschitzWith C' g ∧ ∀ x ∈ S, g (q x) = f x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, 0, LipschitzWith.const 0, fun x => hX.elim x⟩
  have hs {a : A} (ha : a ∈ q '' S) := Function.invFunOn_mem ha
  have hq {a : A} (ha : a ∈ q '' S) := Function.invFunOn_eq ha
  have hF : LipschitzOnWith C (f ∘ Function.invFunOn q S) (q '' S) :=
    .of_dist_le_mul fun a ha b hb => by
      simpa only [Function.comp_apply, hq ha, hq hb] using h _ (hs ha) _ (hs hb)
  obtain ⟨g, hg, hgf⟩ := hF.extend_finite_dimension
  refine ⟨g, _, hg, fun x hx => (hgf (mem_image_of_mem q hx)).symm.trans (dist_le_zero.1 ?_)⟩
  simpa only [Function.comp_apply, hq (mem_image_of_mem q hx), dist_self, mul_zero] using
    h _ (hs (mem_image_of_mem q hx)) x hx

variable {K : Set (Finset ι)} {a b : ι → E}

/-- Faces without common vertices keep a positive distance during the motion. -/
private theorem exists_separation (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ τ ∈ K, Disjoint σ τ →
      Disjoint (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' σ))
        (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' τ))) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ τ ∈ K, Disjoint σ τ →
      ∀ w ∈ stdSimplex ℝ ι, (∀ v ∉ σ, w v = 0) → ∀ w' ∈ stdSimplex ℝ ι, (∀ v ∉ τ, w' v = 0) →
        c ≤ dist (∑ v, w v • lineMap (a v) (b v) t) (∑ v, w' v • lineMap (a v) (b v) t) := by
  let F (σ : Finset ι) : Set (ι → ℝ) := stdSimplex ℝ ι ∩ {w | ∀ v ∉ σ, w v = 0}
  have hF (σ) : IsCompact (F σ) := (isCompact_stdSimplex ℝ ι).inter_right <| by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  have hmem {σ : Finset ι} {w : ι → ℝ} (hw : w ∈ F σ) (t : ℝ) :
      ∑ v, w v • lineMap (a v) (b v) t ∈
        convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' (σ : Set ι)) := by
    have h0 : ∀ v ∈ Finset.univ, v ∉ σ → w v = 0 := fun v _ hv => hw.2 v hv
    rw [← Finset.sum_subset (Finset.subset_univ σ) fun v hv hv' => by rw [h0 v hv hv', zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hw.1.1 v)
      ((Finset.sum_subset (Finset.subset_univ σ) h0).trans hw.1.2)
      fun v hv => subset_convexHull ℝ _ (mem_image_of_mem _ hv)
  let Z : Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
    ⋃ p ∈ {p : Finset ι × Finset ι | p.1 ∈ K ∧ p.2 ∈ K ∧ Disjoint p.1 p.2},
      Icc 0 1 ×ˢ F p.1 ×ˢ F p.2
  have hZ : IsCompact Z := (toFinite _).isCompact_biUnion fun p _ =>
    isCompact_Icc.prod ((hF p.1).prod (hF p.2))
  obtain ⟨c, hc, hcZ⟩ := hZ.exists_forall_le' (a := 0)
    (f := fun z => dist (∑ v, z.2.1 v • lineMap (a v) (b v) z.1)
      (∑ v, z.2.2 v • lineMap (a v) (b v) z.1))
    (by
      simp only [lineMap_apply_module]
      fun_prop) fun z hz => by
      simp only [Z, mem_iUnion] at hz
      obtain ⟨p, ⟨h1, h2, h3⟩, hz⟩ := hz
      exact dist_pos.2 fun he => (h z.1 hz.1 p.1 h1 p.2 h2 h3).le_bot
        ⟨hmem hz.2.1 z.1, he ▸ hmem hz.2.2 z.1⟩
  exact ⟨c, hc, fun t ht σ hσ τ hτ hd w hw hwσ w' hw' hwτ =>
    hcZ (t, w, w') (mem_biUnion (x := (σ, τ)) ⟨hσ, hτ, hd⟩ ⟨ht, ⟨hw, hwσ⟩, ⟨hw', hwτ⟩⟩)⟩

/-- The velocities of the points of the complex differ by at most a multiple of the distance of the
points, at every time. -/
private theorem exists_velocity_le (hK : ∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ τ ∈ K, Disjoint σ τ →
      Disjoint (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' σ))
        (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' τ))) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ τ ∈ K,
      ∀ w ∈ stdSimplex ℝ ι, (∀ v ∉ σ, w v = 0) → ∀ w' ∈ stdSimplex ℝ ι, (∀ v ∉ τ, w' v = 0) →
        dist (∑ v, w v • (b v - a v)) (∑ v, w' v • (b v - a v)) ≤
          C * dist (∑ v, w v • lineMap (a v) (b v) t) (∑ v, w' v • lineMap (a v) (b v) t) := by
  classical
  obtain ⟨c, hc, hsep⟩ := exists_separation h
  let M : ℝ≥0 := ∑ v, ‖b v - a v‖₊
  refine ⟨M / c.toNNReal, fun t ht σ hσ τ hτ w hw hwσ w' hw' hwτ => ?_⟩
  let m : ℝ := ∑ v, (w v - w' v)⁺
  have hm' : ∑ v, (w v - w' v)⁻ = m := by
    have : ∑ v, ((w v - w' v)⁺ - (w v - w' v)⁻) = 0 := by
      simp only [posPart_sub_negPart, Finset.sum_sub_distrib, hw.2, hw'.2, sub_self]
    rw [Finset.sum_sub_distrib] at this
    exact (sub_eq_zero.1 this).symm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun v _ => posPart_nonneg _
  rcases hm0.eq_or_lt with hm | hm
  · have hp : ∀ v, (w v - w' v)⁺ = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => posPart_nonneg _).1 hm.symm v (Finset.mem_univ v)
    have hn : ∀ v, (w v - w' v)⁻ = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => negPart_nonneg _).1 (hm'.trans hm.symm) v
        (Finset.mem_univ v)
    have : w = w' := funext fun v => sub_eq_zero.1 <| by
      rw [← posPart_sub_negPart (w v - w' v), hp, hn, sub_zero]
    simp [this]
  · let α : ι → ℝ := fun v => (w v - w' v)⁺ / m
    let β : ι → ℝ := fun v => (w v - w' v)⁻ / m
    have hα : α ∈ stdSimplex ℝ ι := ⟨fun v => div_nonneg (posPart_nonneg _) hm0, by
      rw [← Finset.sum_div, div_self hm.ne']⟩
    have hβ : β ∈ stdSimplex ℝ ι := ⟨fun v => div_nonneg (negPart_nonneg _) hm0, by
      rw [← Finset.sum_div, hm', div_self hm.ne']⟩
    have key (g : ι → E) : ∑ v, w v • g v - ∑ v, w' v • g v =
        m • (∑ v, α v • g v - ∑ v, β v • g v) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul, smul_smul, mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne', ← sub_smul,
        ← sub_smul, posPart_sub_negPart]
    have h1 : c ≤ dist (∑ v, α v • lineMap (a v) (b v) t) (∑ v, β v • lineMap (a v) (b v) t) := by
      refine hsep t ht (σ.filter fun v => w' v < w v) (hK σ hσ _ (Finset.filter_subset _ _))
        (τ.filter fun v => w v < w' v) (hK τ hτ _ (Finset.filter_subset _ _)) ?_ α hα ?_ β hβ ?_
      · exact Finset.disjoint_left.2 fun v hv hv' =>
          lt_asymm (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hv').2
      · intro v hv
        have : w v ≤ w' v := le_of_not_gt fun hlt => hv (Finset.mem_filter.2
          ⟨by_contra fun hvσ => (hwσ v hvσ ▸ hlt).not_ge (hw'.1 v), hlt⟩)
        simp [α, posPart_eq_zero.2 (sub_nonpos.2 this)]
      · intro v hv
        have : w' v ≤ w v := le_of_not_gt fun hlt => hv (Finset.mem_filter.2
          ⟨by_contra fun hvτ => (hwτ v hvτ ▸ hlt).not_ge (hw.1 v), hlt⟩)
        simp [β, negPart_eq_zero.2 (sub_nonneg.2 this)]
    have h2 : dist (∑ v, α v • (b v - a v)) (∑ v, β v • (b v - a v)) ≤ M := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [← sub_smul, norm_smul, coe_nnnorm]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      · linarith [hβ.1 v, (mem_Icc_of_mem_stdSimplex hα v).2]
      · linarith [hα.1 v, (mem_Icc_of_mem_stdSimplex hβ v).2]
    rw [dist_eq_norm, dist_eq_norm, key, key, norm_smul, norm_smul, Real.norm_of_nonneg hm0,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hm0
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine h2.trans ?_
    rw [NNReal.coe_div, Real.coe_toNNReal c hc.le, div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left h1 M.2

/-- The velocity of a point is at most a multiple of its distance from the complement of a convex
open set in which the moving vertices stay. -/
private theorem exists_velocity_le_dist {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hab : ∀ v, a v = b v ∧ a v ∈ closure U ∨ a v ∈ U ∧ b v ∈ U) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ stdSimplex ℝ ι, ∀ y ∉ U,
      ‖∑ v, w v • (b v - a v)‖ ≤ C * dist (∑ v, w v • lineMap (a v) (b v) t) y := by
  classical
  have hQ : IsCompact (⋃ v ∈ {v | a v ≠ b v}, segment ℝ (a v) (b v)) :=
    (toFinite _).isCompact_biUnion fun v _ => by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image lineMap_continuous
  have hmov {v : ι} (hv : a v ≠ b v) : a v ∈ U ∧ b v ∈ U := (hab v).resolve_left fun h => hv h.1
  obtain ⟨δ, hδ, hδU⟩ := hQ.exists_thickening_subset_open hU
    (iUnion₂_subset fun v hv => hUc.segment_subset (hmov hv).1 (hmov hv).2)
  let M : ℝ≥0 := ∑ v, ‖b v - a v‖₊
  refine ⟨M / δ.toNNReal, fun t ht w hw y hy => ?_⟩
  let m : ℝ := ∑ v, if a v = b v then 0 else w v
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun v _ => by
    split_ifs
    exacts [le_rfl, hw.1 v]
  have h1 : ‖∑ v, w v • (b v - a v)‖ ≤ M * m := by
    rw [NNReal.coe_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_smul, coe_nnnorm, mul_comm, Real.norm_of_nonneg (hw.1 v)]
    by_cases hv : a v = b v
    · simp [hv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (if_neg hv).symm.le.trans (Finset.single_le_sum
      (f := fun v => if a v = b v then 0 else w v) (fun v _ => ?_) (Finset.mem_univ v))
    split_ifs
    exacts [le_rfl, hw.1 v]
  have h2 : δ * m ≤ dist (∑ v, w v • lineMap (a v) (b v) t) y := by
    by_contra! hlt
    have hm : 0 < m := by
      refine hm0.lt_of_ne fun h => ?_
      rw [← h, mul_zero] at hlt
      exact hlt.not_ge dist_nonneg
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
    have hv₀' : a v₀ ≠ b v₀ := fun h => hv₀ (if_pos h)
    rw [if_neg hv₀'] at hv₀
    let z : E := m⁻¹ • (y - ∑ v, w v • lineMap (a v) (b v) t)
    have hz : ‖z‖ < δ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hm0, ← dist_eq_norm, dist_comm,
        inv_mul_lt_iff₀ hm, mul_comm]
      exact hlt
    let f (v : ι) : E := lineMap (a v) (b v) t + if a v = b v then 0 else z
    have hf {v : ι} (hv : a v ≠ b v) : f v ∈ U := hδU <| mem_thickening_iff.2
      ⟨lineMap (a v) (b v) t, mem_biUnion hv (segment_eq_image_lineMap ℝ (a v) (b v) ▸
        mem_image_of_mem _ ht), by simpa [f, hv, dist_eq_norm] using hz⟩
    refine hy ?_
    convert sum_mem_of_mem hU hUc hw (f := f) (fun v => ?_) ((hw.1 v₀).lt_of_ne' hv₀) (hf hv₀')
    · have : ∑ v, w v • (if a v = b v then 0 else z) = m • z := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      simp only [f, smul_add, Finset.sum_add_distrib, this]
      rw [smul_inv_smul₀ hm.ne', add_sub_cancel]
    · by_cases hv : a v = b v
      · simpa [f, hv] using ((hab v).elim (fun h => h.2) fun h => subset_closure h.1)
      · exact subset_closure (hf hv)
  rw [NNReal.coe_div, Real.coe_toNNReal δ hδ.le, div_mul_eq_mul_div, le_div_iff₀ hδ]
  calc _ ≤ M * m * δ := mul_le_mul_of_nonneg_right h1 hδ.le
    _ = M * (δ * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 M.2

/-- **Linear motions extend to isotopies.**  The vertices `v` of a finite simplicial complex move
from `a v` to `b v` with constant velocities, so that at every time faces without common vertices
are disjoint.  Then there is an isotopy of the space that carries the complex along, with the
barycentric coordinates of its points.  It is the identity outside a bounded convex open set in
which all moving vertices stay, if the others lie in the closure. -/
theorem exists_isotopy [FiniteDimensional ℝ E] [Nontrivial E] {U : Set E} (hU : IsOpen U)
    (hUc : Convex ℝ U) (hUb : Bornology.IsBounded U)
    (hab : ∀ v, a v = b v ∧ a v ∈ closure U ∨ a v ∈ U ∧ b v ∈ U) (hK : ∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ τ ∈ K, Disjoint σ τ →
      Disjoint (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' σ))
        (convexHull ℝ ((fun v => lineMap (a v) (b v) t) '' τ))) :
    ∃ ψ : ℝ → E ≃ₜ E, (Continuous fun p : ℝ × E => ψ p.1 p.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ t, ∀ x ∉ U, ψ t x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ K, ∀ w ∈ stdSimplex ℝ ι, (∀ v ∉ σ, w v = 0) →
        ψ t (∑ v, w v • a v) = ∑ v, w v • lineMap (a v) (b v) t := by
  obtain ⟨C₁, h₁⟩ := exists_velocity_le hK h
  obtain ⟨C₂, h₂⟩ := exists_velocity_le_dist hU hUc hab
  let M : ℝ≥0 := ∑ v, ‖b v - a v‖₊
  let pos (w : ι → ℝ) (t : ℝ) : E := ∑ v, w v • lineMap (a v) (b v) t
  let vel (w : ι → ℝ) : E := ∑ v, w v • (b v - a v)
  have hpos {w : ι → ℝ} (hw : w ∈ stdSimplex ℝ ι) (s t : ℝ) :
      dist (pos w s) (pos w t) ≤ M * dist s t := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [← smul_sub, lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub,
      ← sub_smul, norm_smul, norm_smul, coe_nnnorm, Real.norm_of_nonneg (hw.1 v), Real.dist_eq,
      Real.norm_eq_abs, mul_comm ‖b v - a v‖]
    exact mul_le_of_le_one_left (by positivity) (mem_Icc_of_mem_stdSimplex hw v).2
  let q : ℝ × ((ι → ℝ) ⊕ E) → ℝ × E := fun x => (x.1, x.2.elim (pos · x.1) id)
  let f : ℝ × ((ι → ℝ) ⊕ E) → E := fun x => x.2.elim vel 0
  let S : Set (ℝ × ((ι → ℝ) ⊕ E)) := {x | x.2.elim (fun w => x.1 ∈ Icc (0 : ℝ) 1 ∧
    w ∈ stdSimplex ℝ ι ∧ ∃ σ ∈ K, ∀ v ∉ σ, w v = 0) (· ∉ U)}
  obtain ⟨g, C, hg, hgf⟩ := exists_lipschitzWith (S := S) (q := q) (f := f)
    (C := max (C₁ * (1 + M)) C₂) (by
      have h₃ {t s : ℝ} {w : ι → ℝ} {y : E} (hw : (t, .inl w) ∈ S) (hy : (s, .inr y) ∈ S) :
          dist (f (t, .inl w)) (f (s, .inr y)) ≤
            (max (C₁ * (1 + M)) C₂ : ℝ≥0) * dist (q (t, .inl w)) (q (s, .inr y)) := by
        refine (dist_zero_right _).le.trans ((h₂ t hw.1 w hw.2.1 y hy).trans ?_)
        exact mul_le_mul (NNReal.coe_le_coe.2 (le_max_right _ _)) (le_max_right _ _) dist_nonneg
          (NNReal.coe_nonneg _)
      rintro ⟨t, w | y⟩ hw ⟨s, w' | y'⟩ hw'
      · obtain ⟨ht, hw, σ, hσ, hwσ⟩ := hw
        obtain ⟨hs, hw', τ, hτ, hwτ⟩ := hw'
        set d := dist (q (t, .inl w)) (q (s, .inl w'))
        have h4 : dist (pos w t) (pos w' t) ≤ (1 + M) * d := by
          refine (dist_triangle _ (pos w' s) _).trans ?_
          rw [add_mul, one_mul]
          refine add_le_add (le_max_right _ _) ((hpos hw' s t).trans ?_)
          exact mul_le_mul_of_nonneg_left ((dist_comm s t).le.trans (le_max_left _ _)) M.2
        calc _ ≤ C₁ * dist (pos w t) (pos w' t) := h₁ t ht σ hσ τ hτ w hw hwσ w' hw' hwτ
          _ ≤ C₁ * ((1 + M) * d) := mul_le_mul_of_nonneg_left h4 C₁.2
          _ = (C₁ * (1 + M) : ℝ≥0) * d := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _)) dist_nonneg
      · exact h₃ hw hw'
      · rw [dist_comm (f _), dist_comm (q _)]
        exact h₃ hw' hw
      · exact (dist_self _).le.trans (by positivity))
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  obtain ⟨y₀, hy₀⟩ := NormedSpace.exists_lt_norm ℝ E R
  have hout (t : ℝ) {y : E} (hy : y ∉ U) : g (t, y) = 0 := hgf (t, .inr y) hy
  have hlip (t : ℝ) : LipschitzWith C fun x => g (t, x) :=
    .of_dist_le_mul fun x y => by simpa using hg.dist_le_mul (t, x) (t, y)
  have hbd (t : ℝ) (x : E) : ‖g (t, x)‖ ≤ (C * (R.toNNReal + ‖y₀‖₊) : ℝ≥0) := by
    by_cases hx : x ∈ U
    · have h3 := (hlip t).dist_le_mul x y₀
      rw [hout t (y := y₀) fun h => hy₀.not_ge (by simpa using hR h), dist_zero_right] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ C.2)
      refine (dist_le_norm_add_norm x y₀).trans (add_le_add_left ?_ _)
      exact (by simpa using hR hx : ‖x‖ ≤ R).trans (Real.le_coe_toNNReal R)
    · rw [hout t hx, norm_zero]
      exact NNReal.coe_nonneg _
  have hcont (x : E) : Continuous fun t => g (t, x) := hg.continuous.comp (by fun_prop)
  refine ⟨LipschitzFlow.flowHomeomorph hlip hcont hbd 0,
    LipschitzFlow.continuous_flow hlip hcont hbd 0, LipschitzFlow.flow_self hlip hcont hbd 0,
    fun t x hx => ?_, fun t ht σ hσ w hw hwσ => ?_⟩
  · exact (LipschitzFlow.IsSol.eq_flow hlip hcont hbd (γ := fun _ => x)
      (fun s => by simpa [hout s hx] using hasDerivAt_const s x) 0 t).symm
  · have hγ (s : ℝ) : HasDerivAt (pos w) (vel w) s :=
      HasDerivAt.fun_sum fun v _ => AffineMap.hasDerivAt_lineMap.const_smul (w v)
    refine Eq.trans ?_ (LipschitzFlow.eq_flow_of_Icc hlip hcont hbd (γ := pos w) (a := 0) (b := 1)
      (fun s _ => (hγ s).continuousAt.continuousWithinAt) (fun s hs => ?_) ht).symm
    · simp [pos]
    · rw [show g (s, pos w s) = vel w from
        hgf (s, .inl w) ⟨Ico_subset_Icc_self hs, hw, σ, hσ, hwσ⟩]
      exact (hγ s).hasDerivWithinAt

end SimplicialMotion
