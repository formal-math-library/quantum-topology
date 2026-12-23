/-
Models of switch squares which are those of interpolating data outside an interval.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.HessianSwitchModel
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator

/-!
# Models of data equal to known ones outside an interval

Operators of a path whose linearised one is a moving equation with a term of order zero, and which
outside an interval are those of interpolating data along a path with ends, have there the terms
and readings of these data.  So they have a model with the limits of the data, and the operators
of its ends are theirs.  Operators which are the Hessians outside an interval are an instance.

## Main results

* `FarTopology.InstantonClosed.exists_isSwitchModel_of_rays`: the model.
* `FarTopology.InstantonClosed.exists_isSwitchModel_of_rest`: Hessians outside an interval.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- At a time around which two moving equations have the same frames and operators their deformed
terms agree. -/
theorem Cylinder.IsMovingOperator.term_eq_of_eventuallyEq {F F' : ℝ → OrientedFrame o}
    {K K' : ℝ → End ℝ (PairFields e)} {L L' : ℝ → Pair M → Pair M} {s : ℝ → ℝ}
    (h : IsMovingOperator e F K (pathOperator L s))
    (h' : IsMovingOperator e F' K' (pathOperator L' s)) {t : ℝ} (hF : F =ᶠ[𝓝 t] F')
    (hL : ∀ v, IsSmoothPair v → L t v = L' t v) : K t = K' t := by
  have key : ∀ {G : ℝ → OrientedFrame o} {J : ℝ → End ℝ (PairFields e)}
      {N : ℝ → Pair M → Pair M}, IsMovingOperator e G J (pathOperator N s) →
      IsMovingOperator e G J
        (pathOperator (fun r v => -deformedOperator (N r) (s r) v) fun _ => 0) :=
    fun {G J N} hN => by
      convert hN using 1
      funext p r
      simp [pathOperator, deformedOperator]
  have ht : Tendsto (fun r => t + r) (𝓝 (0 : ℝ)) (𝓝 t) :=
    (continuous_const.add continuous_id).tendsto' _ _ (by simp)
  refine (key h).term_eq (key h') (ht.eventually hF) fun v hv => ?_
  simp [deformedOperator, hL v hv, hL (pairI v) (isSmoothPair_pairI hv)]

variable [T2Space M] [ConnectedSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The model of operators which are those of interpolating data outside an interval**, in every
order and every small weight, where the Hessians at the ends are injective. -/
theorem exists_isSwitchModel_of_rays (H : Homotopy P π P' π') {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∀ {F : ℝ → OrientedFrame o} {a : ℝ} {L : ℝ → Pair M → Pair M}
        {K : ℝ → End ℝ (PairFields e)}
        {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}, 1 ≤ a →
      (∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) →
      (∀ t, a ≤ |t| → F t = H.frame t) →
      (∀ t, a < |t| → ∀ v, IsSmoothPair v → L t v = H.operatorAt t (A t) v) →
      IsMovingOperator e F K (pathOperator L fun _ => 0) →
      IsZeroOrderPath isConnection_trivial K B₀ →
      ∃ B Xm Xp, IsSwitchModel e n d L (endOperator P π α) (endOperator P' π' β) F a B Xm Xp := by
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_homotopy H hα hβ hinjα hinjβ
  refine ⟨g, hg, fun d hd n hn A hA F a L K B₀ ha hF hFe hLe hop hK => ?_⟩
  obtain ⟨Br, Xm, Xp, hr⟩ := hmod d hd n hn A hA
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith), H.frame_left t (by linarith)]
  have hR : ∀ t, a ≤ t → F t = e' := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), H.frame_right t (by linarith)]
  have hFm : F (-a) = H.frame (-1) := by
    rw [hl _ le_rfl, H.frame_left _ (by norm_num)]
  have hFp : F a = H.frame 1 := by rw [hR _ le_rfl, H.frame_right 1 le_rfl]
  have hrest : IsRestingPath e F a :=
    ⟨hF, fun t ht => (hl t ht).trans (hl _ le_rfl).symm,
      fun t ht => (hR t ht).trans (hR _ le_rfl).symm⟩
  have hread : ∀ {s : ℝ → ℝ}, (∀ j, IsBddSmooth j s) →
      ∀ {C' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      IsReadOperator e H.frame n d (pathOperator (fun t => H.operatorAt t (A t)) s) C' →
      ∃ B', IsMovingDeformedTerm e n d F K s B' ∧
        IsReadOperator e F n d (pathOperator L s) B' ∧ ∀ t, a < |t| → B' t = C' t := by
    intro s hs C' hC'
    obtain ⟨a', K', Bk, hrest', hK', hop', ⟨Yp, Ym, κ, C, hκ, hp, hm, hgp, hgm⟩, hrel'⟩ := hC'
    obtain ⟨B, B', hB, hrel, hterm, -⟩ :=
      exists_movingReadTerm hF hrest.left hrest.right hK hs d hn
    have hext : ∀ t, a < |t| → B t = Bk t := fun t ht => by
      refine ContinuousLinearMap.coeFn_injective
        (eq_of_forall_coe (B t).continuous (Bk t).continuous fun u => ?_)
      rw [hB.apply_coe, hK'.apply_coe,
        (hop.deformed s).term_eq_of_eventuallyEq hop'
          (((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono
            fun r hr => hFe r hr.le) (hLe t ht)]
    obtain ⟨C₁, hm', hp'⟩ := exists_exp_rates_of_le B Bk (N := a + 1) hκ.le hm hp
      (fun t ht _ => by rw [hext t (by rw [abs_of_neg (by linarith)]; linarith)])
      fun t ht _ => by rw [hext t (by rw [abs_of_pos (by linarith)]; linarith)]
    refine ⟨B', hterm, ⟨a, _, B, hrest, hB, hop.deformed s,
      ⟨Yp, Ym, κ, C₁, hκ, hp', hm', ?_, ?_⟩, hrel⟩, fun t ht => ?_⟩
    · have h : H.frame a' = F a := by
        exact ((hrest'.right _ (le_max_left a' 1)).symm.trans
          (H.frame_right _ (le_max_right a' 1))).trans (hR a le_rfl).symm
      rwa [show movingHessian e F a = movingHessian e H.frame a' by simp [movingHessian, h]]
    · have h : H.frame (-a') = F (-a) := by
        exact ((hrest'.left _ (min_le_left (-a') 0)).symm.trans
          (H.frame_left _ (min_le_right (-a') 0))).trans (hl _ le_rfl).symm
      rwa [show movingHessian e F (-a) = movingHessian e H.frame (-a') by simp [movingHessian, h]]
    · refine ContinuousLinearMap.ext fun x => (trivialScale e).injective_inclusion_pow n ?_
      rw [hrel, hrel', hext t ht]
  obtain ⟨C₀, hC₀, hr₀, he₀⟩ := hread (isBddSmooth_const _) hr.linearised
  obtain ⟨C₁, hC₁, hr₁, he₁⟩ := hread (isBddSmooth_const _) hr.complexLinear
  have hlim : ∀ (C : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ j t, a < |t| → C j t = Br j t) → (∀ j, Tendsto (C j) atBot (𝓝 (Xm j))) ∧
        ∀ j, Tendsto (C j) atTop (𝓝 (Xp j)) := fun C hC =>
    ⟨fun j => (hr.tendsto_atBot j).congr' ((eventually_lt_atBot (-a)).mono fun t ht =>
        (hC j t (by rw [abs_of_neg (by linarith)]; linarith)).symm),
      fun j => (hr.tendsto_atTop j).congr' ((eventually_gt_atTop a).mono fun t ht =>
        (hC j t (ht.trans_le (le_abs_self t))).symm)⟩
  obtain ⟨hbot, htop⟩ := hlim ![C₀, C₁] (Fin.forall_fin_two.2 ⟨he₀, he₁⟩)
  refine ⟨![C₀, C₁], Xm, Xp,
    { rest := hrest
      linearised := hr₀
      complexLinear := hr₁
      switched := fun r => ?_
      early := by rw [hFm]; exact hr.early
      late := by rw [hFp]; exact hr.late
      tendsto_atBot := hbot
      tendsto_atTop := htop }⟩
  have hsr : switchOperator (fun t => H.operatorAt t (A t)) (0, r) =
      pathOperator (fun t => H.operatorAt t (A t)) fun t => Real.smoothTransition (r - t) := by
    simp [switchOperator, neg_sub]
  have hswr := hr.switched r
  rw [hsr] at hswr
  obtain ⟨B', hB', hrB, -⟩ := hread (isBddSmooth_smoothTransition_sub r) hswr
  rw [show (![C₀, C₁] : Fin 2 → _) 0 = C₀ from rfl, show (![C₀, C₁] : Fin 2 → _) 1 = C₁ from rfl,
    ← hB'.eq (isMovingDeformedTerm_switchTerm hC₀ hC₁ r)]
  simpa [switchOperator, neg_sub] using hrB

/-- **The model of operators which are the Hessians outside an interval.** -/
theorem exists_isSwitchModel_of_rest (P : PerturbationFamily e) (π : P.Element) {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∀ {F : ℝ → OrientedFrame o} {a : ℝ} {L : ℝ → Pair M → Pair M}
        {K : ℝ → End ℝ (PairFields e)}
        {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}, 1 ≤ a →
      (∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) →
      (∀ t, a ≤ |t| → F t = e) →
      (∀ t, a < |t| → ∀ v, IsSmoothPair v → L t v = hessian P π (A t) v) →
      IsMovingOperator e F K (pathOperator L fun _ => 0) →
      IsZeroOrderPath isConnection_trivial K B₀ →
      ∃ B Xm Xp, IsSwitchModel e n d L (endOperator P π α) (endOperator P π β) F a B Xm Xp := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  obtain ⟨g, hg, h⟩ := exists_isSwitchModel_of_rays H hα hβ hinjα hinjβ
  exact ⟨g, hg, fun d hd n hn A hA F a L K B₀ ha hF hFe hL hop hK => h d hd n hn A hA ha hF
    (fun t ht => (hFe t ht).trans (hf t).symm)
    (fun t ht v hv =>
      (hL t ht v hv).trans (congrFun (operatorAt_constantData hf hc t (A t)) v).symm)
    hop hK⟩

end FarTopology.InstantonClosed

end
