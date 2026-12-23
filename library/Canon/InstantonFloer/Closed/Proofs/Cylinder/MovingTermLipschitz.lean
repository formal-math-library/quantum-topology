/-
The term of two moving perturbations is Lipschitz in the connection and follows translations.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeData

/-!
# The term of two moving perturbations at nearby connections

At one time the term beside the moving Hessian is fixed by the frames near that time and the two
perturbations there.  Where the frames rest outside an interval and the norms of the perturbations
are bounded, it is Lipschitz in the supremum of the connection, uniformly in the time, in the
operator norm of square mean.

* `FarTopology.InstantonClosed.Cylinder.movingPathTerm_comp_add`: translated data.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_twoGradientTerm_sub_le`: the two gradients.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_movingPathTerm_sub_le`: the bound.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_movingPath_sub_le`: the bound for extensions.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  (P : PerturbationFamily e) (P' : PerturbationFamily e')
  {F F₁ : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hF₁ : ∀ a b, IsSmoothFamily fun t x => e.transition (F₁ t) x a b)
  (η η₁ : ℝ → P.Element) (η' η₁' : ℝ → P'.Element)

/-- **The term of translated data**: where frames and perturbations are translates, so are the
terms. -/
theorem movingPathTerm_comp_add {t c : ℝ} (hFF : ∀ᶠ s in 𝓝 t, F s = F₁ (s + c))
    (hη : η t = η₁ (t + c)) (hη' : η' t = η₁' (t + c)) {A : Form M} (hA : IsConnection A) :
    movingPathTerm P P' F hF η η' t hA = movingPathTerm P P' F₁ hF₁ η₁ η₁' (t + c) hA := by
  have hm : intoGradient e F t = intoGradient e F₁ (t + c) ∧
      fromGradient e F t = fromGradient e F₁ (t + c) := by
    constructor <;> funext x <;> simp only [intoGradient, fromGradient, hFF.self_of_nhds]
  simp only [movingPathTerm, driftTerm_comp_add hFF, hm.1, hm.2, hη, hη', hFF.self_of_nhds]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A continuous family that is constant on both rays of time is bounded by a constant that is not
negative. -/
theorem exists_norm_le_of_rays {Y : Type*} [NormedAddCommGroup Y] {Z : ℝ → M → Y}
    (hZ : Continuous fun p : ℝ × M => Z p.1 p.2) {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, ‖Z t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hZ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t x => le_trans ?_ (le_max_left _ _)⟩
  rcases le_total t (-R) with h | h
  · rw [hl t h]
    exact hC (-R, x) ⟨⟨le_rfl, by linarith⟩, trivial⟩
  rcases le_total R t with h' | h'
  · rw [hr t h']
    exact hC (R, x) ⟨⟨by linarith, le_rfl⟩, trivial⟩
  · exact hC (t, x) ⟨⟨h, h'⟩, trivial⟩

variable [T2Space M]

omit [T2Space M] in
/-- An operator moved to the fields of the first frame keeps its bound up to a constant. -/
theorem exists_norm_conj_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : End ℝ (PairFields e')) (c : ℝ), 0 ≤ c →
    (∀ w, ‖G w‖ ≤ c * ‖w‖) → ∀ u : PairFields e,
      ‖(mulField (e := e) _ (contMDiff_secondOuter (e := e) (e' := e')) *
        (frameFields e e').toLinearEquiv.conj G *
        mulField (e := e) _ (contMDiff_secondInner (e := e) (e' := e'))) u‖ ≤ C * c * ‖u‖ := by
  obtain ⟨O, hO0, hO⟩ :=
    exists_norm_le_of_compact (contMDiff_secondOuter (e := e) (e' := e')).continuous
  obtain ⟨I, hI0, hI⟩ :=
    exists_norm_le_of_compact (contMDiff_secondInner (e := e) (e' := e')).continuous
  refine ⟨O * I, by positivity, fun G c hc hG u => ?_⟩
  simp only [Module.End.mul_apply, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm]
  refine (norm_mulField_le _ hO0 hO _).trans ?_
  rw [LinearIsometryEquiv.norm_map, show O * I * c * ‖u‖ = O * (c * (I * ‖u‖)) by ring]
  refine mul_le_mul_of_nonneg_left ((hG _).trans ?_) hO0
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_mulField_le _ hI0 hI u) hc

/-- **The derivatives of two gradients** are bounded by the norms of the elements, and Lipschitz in
the supremum of the connection with that bound. -/
theorem exists_norm_twoGradientTerm_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : P.Element)
    (η' : P'.Element) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
    (u : PairFields e),
      ‖twoGradientTerm P P' η η' hA u‖ ≤ C * (‖η‖ + ‖η'‖) * ‖u‖ ∧
        ∀ ρ : ℝ, 0 < ρ → (∀ a x, ‖A' a x - A a x‖ ≤ ρ) →
          ‖twoGradientTerm P P' η η' hA' u - twoGradientTerm P P' η η' hA u‖ ≤
            C * (‖η‖ + ‖η'‖) * ρ * ‖u‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_gradientDerivEnd_le_norm (P := P)
  obtain ⟨L', hL0', hL'⟩ := exists_norm_gradientDerivEnd_le_norm (P := P')
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_sub_le_mul P
  obtain ⟨K', hK0', hK'⟩ := exists_norm_gradientDerivEnd_sub_le_mul P'
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_compact (Z := fun x => fun a b => e.transition e' x a b)
    (continuous_pi fun a => continuous_pi fun b => (contMDiff_transition e e' a b).continuous)
  obtain ⟨W, hW0, hW⟩ := exists_norm_conj_le (e := e) (e' := e')
  set D := L + K + W * L' + W * K' * (3 * S + 1) with hD
  have h₁ : 0 ≤ W * L' := by positivity
  have h₂ : 0 ≤ W * K' * (3 * S + 1) := by positivity
  refine ⟨D, by positivity, fun η η' {A A'} hA hA' u => ⟨?_, fun ρ hρ hd => ?_⟩⟩
  · rw [twoGradientTerm, LinearMap.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (hL η hA u) (hW _ (L' * ‖η'‖)
      (mul_nonneg hL0' (norm_nonneg η')) (hL' η' (isConnection_matForm e e' hA)) u)).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    have k₁ : L * ‖η‖ ≤ D * ‖η‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)
    have k₂ : W * L' * ‖η'‖ ≤ D * ‖η'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η')
    linarith
  have hd' : ∀ a x, ‖matForm (e.transition e') A' a x - matForm (e.transition e') A a x‖ ≤
      (3 * S + 1) * ρ := fun a x =>
    (norm_matForm_sub_le hS0 (fun y i j => le_trans (norm_le_pi_norm
      (fun b => e.transition e' y i b) j) ((norm_le_pi_norm
        (fun a b => e.transition e' y a b) i).trans (hS y))) hd a x).trans (by nlinarith)
  have hd₂ : ∀ w, ‖(gradientDerivEnd P' η' (isConnection_matForm e e' hA') -
      gradientDerivEnd P' η' (isConnection_matForm e e' hA)) w‖ ≤
        K' * ‖η'‖ * ((3 * S + 1) * ρ) * ‖w‖ := fun w => by
    rw [LinearMap.sub_apply]
    exact hK' η' (isConnection_matForm e e' hA) (isConnection_matForm e e' hA') _
      (by positivity) hd' w
  have h2 := hW _ _ (mul_nonneg (mul_nonneg hK0' (norm_nonneg η')) (by positivity)) hd₂ u
  have h1 : ‖gradientDerivEnd P η hA' u - gradientDerivEnd P η hA u‖ ≤ K * ‖η‖ * ρ * ‖u‖ :=
    hK η hA hA' ρ hρ hd u
  simp only [Module.End.mul_apply, LinearEquiv.conj_apply_apply, LinearMap.sub_apply,
    LinearMap.map_sub, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.map_sub] at h2
  simp only [twoGradientTerm, LinearMap.add_apply, Module.End.mul_apply,
    LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm]
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
  have k₁ : K * (‖η‖ * ρ) ≤ D * (‖η‖ * ρ) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg η) hρ.le)
  have k₂ : W * K' * (3 * S + 1) * (‖η'‖ * ρ) ≤ D * (‖η'‖ * ρ) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg η') hρ.le)
  linarith

/-- **Nearby connections have nearby terms**, with one constant for all times. -/
theorem exists_norm_movingPathTerm_sub_le {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {N : ℝ}
    (hη : ∀ t, P.norm (η t) ≤ N) (hη' : ∀ t, P'.norm (η' t) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
      (ρ : ℝ), 0 < ρ → (∀ i x, ‖A' i x - A i x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖movingPathTerm P P' F hF η η' t hA' u - movingPathTerm P P' F hF η η' t hA u‖ ≤
          C * ρ * ‖u‖ := by
  obtain ⟨C₀, hC₀, hbr⟩ := exists_norm_bracketMap_formField_sub_le (e := e)
  obtain ⟨C₂, hC₂, htwo⟩ := exists_norm_twoGradientTerm_sub_le P P'
  have hU := isSmoothFramePath_of_smooth hF
  obtain ⟨W, hW0, hW⟩ := exists_norm_le_of_rays
    (Z := fun t x => fun a b => (F t).transition e x a b)
    (continuous_pi fun a => continuous_pi fun b => (hU.smooth_symm a b).continuous) hR
    (fun t ht => by rw [hl t ht]) (fun t ht => by rw [hr t ht])
  obtain ⟨-, -, hi, ho⟩ := isSmoothFamily_multipliers F hF
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_le_of_rays ho.continuous hR
    (fun t ht => (frameMultipliers_congr F (hl t ht)).2.2)
    (fun t ht => (frameMultipliers_congr F (hr t ht)).2.2)
  obtain ⟨I', hI'0, hI'⟩ := exists_norm_le_of_rays hi.continuous hR
    (fun t ht => (frameMultipliers_congr F (hl t ht)).2.1)
    (fun t ht => (frameMultipliers_congr F (hr t ht)).2.1)
  set M₁ := 3 * W + 1
  set D := C₂ * (|N| + |N|) * M₁
  refine ⟨C₀ + J * (D * I'), by positivity, fun t {A A'} hA hA' ρ hρ hd u => ?_⟩
  set T := (F t).transition e
  have hA₁ := isConnection_matForm (F t) e hA
  have hA₁' := isConnection_matForm (F t) e hA'
  have hM₁ : 0 < M₁ := by positivity
  have hd₁ : ∀ i x, ‖matForm T A' i x - matForm T A i x‖ ≤ M₁ * ρ := fun i x =>
    (norm_matForm_sub_le hW0 (fun y a b => le_trans (norm_le_pi_norm
      (fun b => T y a b) b) ((norm_le_pi_norm (fun a b => T y a b) a).trans (hW t y)))
        hd i x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ.le)
  set v := mulField (e := e) _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u
  have hv : ‖v‖ ≤ I' * ‖u‖ := norm_mulField_le _ hI'0 (hI' t) u
  have hΓ : ‖twoGradientTerm P P' (η t) (η' t) hA₁' v -
      twoGradientTerm P P' (η t) (η' t) hA₁ v‖ ≤ D * ρ * ‖v‖ := by
    refine ((htwo _ _ hA₁ hA₁' v).2 (M₁ * ρ) (by positivity) hd₁).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [show D * ρ = C₂ * (|N| + |N|) * (M₁ * ρ) by simp only [D]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add ((hη t).trans (le_abs_self N)) ((hη' t).trans (le_abs_self N))) hC₂)
        (by positivity)
  have key : movingPathTerm P P' F hF η η' t hA' u - movingPathTerm P P' F hF η η' t hA u =
      -((bracketMap (formField e A' hA') u - bracketMap (formField e A hA) u) +
        mulField (e := e) _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
          (twoGradientTerm P P' (η t) (η' t) hA₁' v -
            twoGradientTerm P P' (η t) (η' t) hA₁ v)) := by
    simp only [movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply,
      map_sub, v]
    abel
  rw [key, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add (hbr hA hA' ρ hd u hρ.le)
    ((norm_mulField_le _ hJ0 (hJ t) _).trans (mul_le_mul_of_nonneg_left
      (hΓ.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hJ0))).trans_eq ?_)
  ring

/-- **Nearby connections have nearby extensions**, with one constant for all times. -/
theorem exists_norm_movingPath_sub_le {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {N : ℝ}
    (hη : ∀ t, P.norm (η t) ≤ N) (hη' : ∀ t, P'.norm (η' t) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
      (ρ : ℝ), 0 < ρ → (∀ i x, ‖A' i x - A i x‖ ≤ ρ) →
      ∀ X X' : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ u : PairFields e, X u = ((movingPathTerm P P' F hF η η' t hA u : PairFields e) :
          Completion (PairFields e))) →
        (∀ u : PairFields e, X' u = ((movingPathTerm P P' F hF η η' t hA' u : PairFields e) :
          Completion (PairFields e))) → ‖X' - X‖ ≤ C * ρ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_movingPathTerm_sub_le P P' hF η η' hR hl hr hη hη'
  refine ⟨C, hC, fun t {A A'} hA hA' ρ hρ hd X X' hX hX' =>
    norm_le_of_forall_coe (by positivity) fun u => ?_⟩
  rw [sub_apply, hX, hX', ← Completion.coe_sub, Completion.norm_coe]
  exact hb t hA hA' ρ hρ hd u

end FarTopology.InstantonClosed.Cylinder

end
