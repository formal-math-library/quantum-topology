import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect

/-!
# Radii of tubes and projections injective at the foot

A family compact over the compact subsets of an open set of times and parameters has, for a
neighbourhood of its diagonal, a radius continuous on that set.  With a normal defect, the pairs
of a point and a map which is injective on the tangent space at the foot of the point form, near
the tangent projections of the family, an open set.

## Main results

* `CobordismSingularities.Product.exists_tubeRadius`
* `CobordismSingularities.Product.IsNormalDefect.exists_isOpen_injOn_foot`
-/

open Set Filter HigherBord Canon.Bordism CobordismLow
open scoped Topology

namespace CobordismSingularities.Product

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Near a family compact over compact sets of times and parameters a neighbourhood of the
diagonal contains the balls of a radius which is continuous in times and parameters. -/
theorem exists_tubeRadius [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] (τ : E →L[ℝ] T)
    {Bx : Set (T × V)} (hBx : IsOpen Bx) {S : Set (E × V)}
    (hS : ∀ K ⊆ Bx, IsCompact K → IsCompact (S ∩ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' K))
    {Gd : Set ((E × V) × E)} (hGd : IsOpen Gd) (hSGd : ∀ p ∈ S, (p, p.1) ∈ Gd) :
    ∃ ε : T × V → ℝ, ContinuousOn ε Bx ∧ (∀ x ∈ Bx, 0 < ε x) ∧
      ∀ p ∈ S, ∀ e e', (τ e, p.2) ∈ Bx → dist e p.1 < ε (τ e, p.2) →
        dist e' p.1 < ε (τ e, p.2) → (p, e') ∈ Gd := by
  classical
  have := FiniteDimensional.proper ℝ T
  have := FiniteDimensional.proper ℝ V
  let P : T × V → Set ℝ := fun x ↦ {ε | 0 < ε ∧ ∀ p ∈ S, ∀ e e', (τ e, p.2) = x →
    dist e p.1 < ε → dist e' p.1 < ε → (p, e') ∈ Gd}
  obtain ⟨ε, hε⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : Bx ↦ P x)
    (fun x ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1,
      fun p hp e e' he h h' ↦ hb.2 p hp e e' he (h.trans_le hc.2) (h'.trans_le hc.2)⟩⟩)
    fun x ↦ by
      obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hBx.mem_nhds x.2)
      let C : Set (E × V) := S ∩ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Metric.closedBall (x : T × V) r
      have hev : ∀ᶠ u in 𝓝 (0 : E), ∀ p ∈ C, (p, p.1 + u) ∈ Gd := by
        refine (hS _ hrB
          (ProperSpace.isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
          fun p hp ↦ ?_
        refine ContinuousAt.eventually_mem (f := fun z : E × (E × V) ↦ (z.2, z.2.1 + z.1))
          (by fun_prop) (hGd.mem_nhds ?_)
        simpa using hSGd p hp.1
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hτ : 0 < r / (2 * (‖τ‖ + 1)) := by positivity
      refine ⟨min δ (r / (2 * (‖τ‖ + 1))), ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually_mem
        (Metric.ball_mem_nhds (x : T × V) (half_pos hr))] with y hy
      refine ⟨lt_min hδ hτ, fun p hp e e' he h h' ↦ ?_⟩
      have hpC : p ∈ C := ⟨hp, Metric.mem_closedBall.2 (le_trans (dist_triangle _ (y : T × V) _)
        ?_)⟩
      · have := hball (y := e' - p.1)
          (by rw [dist_zero_right, ← dist_eq_norm]; exact h'.trans_le (min_le_left _ _)) p hpC
        rwa [add_sub_cancel] at this
      · have h1 : dist (τ p.1, p.2) (y : T × V) ≤ r / 2 := by
          rw [← he, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, ← map_sub]
          calc ‖τ (p.1 - e)‖ ≤ ‖τ‖ * dist e p.1 := by
                rw [dist_comm, dist_eq_norm]
                exact τ.le_opNorm _
            _ ≤ (‖τ‖ + 1) * (r / (2 * (‖τ‖ + 1))) :=
                mul_le_mul (le_add_of_nonneg_right zero_le_one)
                  (h.trans_le (min_le_right _ _)).le dist_nonneg (by positivity)
            _ = r / 2 := by field_simp
        exact (add_le_add h1 (Metric.mem_ball.1 hy).le).trans (add_halves r).le
  refine ⟨fun x ↦ if h : x ∈ Bx then ε ⟨x, h⟩ else 1, ?_, fun x hx ↦ ?_,
    fun p hp e e' heB h h' ↦ ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (ε.continuous.congr fun x ↦ ?_)
    simp [Set.domRestrict, x.2]
  · simp only [dif_pos hx]
    exact (hε ⟨x, hx⟩).1
  · simp only [dif_pos heB] at h h'
    exact (hε ⟨_, heB⟩).2 p hp e e' rfl h h'

variable [FiniteDimensional ℝ E] {S : Set (E × V)} {β : E →L[ℝ] E →L[ℝ] ℝ}
  {g : E × V → E} {W : Set (E × V)}

omit [NormedSpace ℝ V] in
/-- The pairs of a point of the domain of a normal defect and a map injective on the tangent space
at its foot contain an open set containing the tangent projections of the family. -/
theorem IsNormalDefect.exists_isOpen_injOn_foot (h : IsNormalDefect β S g W) :
    ∃ R₁ : Set ((E × V) × (E →L[ℝ] E)), IsOpen R₁ ∧
      (∀ x ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) → (x, P) ∈ R₁) ∧
      ∀ q P, (q, P) ∈ R₁ → q ∈ W ∧
        InjOn P (Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} (q.1 - g q))) := by
  let foot : E × V → E × V := fun q ↦ (q.1 - g q, q.2)
  let Pr : E × V → E →L[ℝ] E := fun q ↦ 1 - fibreDeriv g (foot q)
  have hfoot : ContinuousOn foot W := (continuous_fst.continuousOn.sub
    h.isSmoothAlongFibres.continuousOn).prodMk continuous_snd.continuousOn
  have hPrc : ContinuousOn Pr W := continuousOn_const.sub
    ((h.isSmoothAlongFibres.fibreDeriv h.isOpen).continuousOn.comp hfoot
      fun q hq ↦ h.subset (h.foot_mem q hq))
  have hPrfix : ∀ q ∈ W, ∀ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, q.2) ∈ S} (q.1 - g q)), Pr q v = v := fun q hq v hv ↦ by
    rw [← (h.fibreDeriv_spec (h.foot_mem q hq)).2] at hv
    show v - fibreDeriv g (foot q) v = v
    rw [show fibreDeriv g (foot q) v = 0 from hv, sub_zero]
  let test : (E × V) × (E →L[ℝ] E) → E →L[ℝ] E × E := fun z ↦
    (z.2.comp (Pr z.1)).prod (1 - Pr z.1)
  refine ⟨{z | z.1 ∈ W ∧ Function.Injective (test z)}, ?_, fun x hx P hP hrange ↦ ?_,
    fun q P hz ↦ ⟨hz.1, fun a ha b hb hab ↦ hz.2 ?_⟩⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ (h.isOpen.preimage continuous_fst)
      isOpen_setOfPred_injective
    have h' := hPrc.comp continuous_fst.continuousOn (fun z hz ↦ hz :
      MapsTo (Prod.fst : (E × V) × (E →L[ℝ] E) → _) (Prod.fst ⁻¹' W) W)
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      ((continuous_snd.continuousOn.clm_comp h').prodMk (continuousOn_const.sub h'))
  · have hx' : foot x = x := by simp [foot, h.eq_zero x hx]
    refine ⟨h.subset hx, (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_⟩
    have h1 : P (Pr x v) = 0 := congrArg Prod.fst hv
    have h2 : v - Pr x v = 0 := congrArg Prod.snd hv
    rw [sub_eq_zero] at h2
    obtain ⟨hidem, hker⟩ := h.fibreDeriv_spec hx
    have hv0 : fibreDeriv g x v = 0 := by
      have h3 : v = v - fibreDeriv g x v := by
        conv_lhs => rw [h2]
        show v - fibreDeriv g (foot x) v = _
        rw [hx']
      exact sub_eq_self.1 h3.symm
    have h4 : v ∈ LinearMap.range P.toLinearMap := by
      rw [hrange, ← hker]
      exact hv0
    obtain ⟨u, rfl⟩ := h4
    rw [← h2] at h1
    rwa [show P (P.toLinearMap u) = P.toLinearMap u from DFunLike.congr_fun hP.eq u] at h1
  · exact Prod.ext
      (show P (Pr q a) = P (Pr q b) by rw [hPrfix q hz.1 a ha, hPrfix q hz.1 b hb, hab])
      (show a - Pr q a = b - Pr q b by
        rw [hPrfix q hz.1 a ha, hPrfix q hz.1 b hb, sub_self, sub_self])

end CobordismSingularities.Product
