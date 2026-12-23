/-
The critical point of a nearby perturbation beside a non-degenerate irreducible one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.FixedPoint
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum
import Canon.InstantonFloer.Closed.Proofs.Compact.HessianInverse
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Generic.LocalNull
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields

/-!
# Non-degenerate critical points persist

At a non-degenerate irreducible critical point `α` of `π₀` the Hessian is invertible and gains a
derivative.  What is left of the equation of a critical point of `π` in the slice at `α` has order
zero, has a small derivative near `(π₀, α)` and is small at `α`.  So the equation has a solution
near `α`, a smooth fixed point; it is the only critical point there in the slice, and it is
non-degenerate and irreducible.

## Main results

* `FarTopology.InstantonClosed.exists_radius_slice_critical`: one near critical point in the slice,
  and that a non-degenerate one.
* `FarTopology.InstantonClosed.exists_nearCriticalPoint`: it exists.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  {π₀ : P.Element} {α : Form M}

/-- **The orders of the scale are the jet norms**, up to constants. -/
theorem exists_jetNorm_embed_equiv (hα : IsConnection α) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u : PairFields e,
      jetNorm e.toFun n ⇑u ≤ C * ‖(solvableOperator_extendedHessianEnd hα).embed n u‖ ∧
      ‖(solvableOperator_extendedHessianEnd hα).embed n u‖ ≤ C * jetNorm e.toFun n ⇑u := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hα
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (solvableOperator_extendedHessianEnd hα) n
  obtain ⟨b, hb, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD
    (solvableOperator_extendedHessianEnd hα) n
  refine ⟨a + b + 1, by positivity, fun u => ?_⟩
  rw [SolvableOperator.norm_embed]
  exact ⟨(hle u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    (hge u).trans (mul_le_mul_of_nonneg_right (by linarith) (jetNorm_nonneg _ _))⟩

variable [ConnectedSpace M]

/-- Small forms in the third order are small with one derivative. -/
theorem exists_hasCBound_of_jetNorm {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ b : Form M,
    IsConnection b → (∀ a, jetNorm e.toFun 3 (b a) ≤ ρ) → HasCBound e 1 ε b := by
  obtain ⟨S, hS, hSb⟩ :=
    exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine ⟨ε / (S + 1), by positivity, fun b hb hρ w hw a x => ?_⟩
  have key : ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      jetNorm e.toFun 2 f ≤ ε / (S + 1) → ‖f x‖ ≤ ε := fun f hf hle => by
    refine ((hSb f hf x).trans (mul_le_mul_of_nonneg_left hle hS)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  match w, hw with
  | [], _ => exact key _ (hb a).1 ((jetNorm_mono (by norm_num) _).trans (hρ a))
  | [j], _ =>
    exact key _ (e.contMDiff_deriv j (hb a).1) ((jetNorm_frameDeriv_le 2 _ j).trans (hρ a))
  | _ :: _ :: _, hw => simp at hw

/-- **A slice at a non-degenerate critical point has at most one critical point near the centre**,
for every perturbation near, and that is non-degenerate. -/
theorem exists_radius_slice_critical (hα : α ∈ criticalSet P π₀)
    (hnd : IsNondegenerate P π₀ α) : ∃ ε > 0, ∀ π : P.Element, ‖π - π₀‖ < ε →
      ∀ A ∈ criticalSet P π, covAdjoint e α (A - α) = 0 → HasCBound e 1 ε (A - α) →
        IsNondegenerate P π A ∧ ∀ A' ∈ criticalSet P π, covAdjoint e α (A' - α) = 0 →
          HasCBound e 1 ε (A' - α) → A' = A := by
  let η : Fin 0 → P.Element := Fin.elim0
  have hspan : ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.gradient (η i) α) b = 0) → b = 0 := fun b hb h _ =>
    (hnd (0, b) ⟨contMDiff_const, fun _ => by simp, hb⟩ h).1
  obtain ⟨Φ, ε₁, C, hε₁, -, -, hco⟩ := exists_coordinates_nearCritical P π₀ hα η hspan
  obtain ⟨ε₂, hε₂, hnull⟩ := exists_null_degenerate P π₀ hα η hspan
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun π hπ A hA hAs hAb => ?_⟩
  have h0 : ∀ π' : P.Element, π' + parameterMap P η 0 = π' := fun π' => by simp
  have hnear : ∀ ε', 0 < ε' → min ε₁ ε₂ ≤ ε' → ∀ {B}, B ∈ criticalSet P π →
      covAdjoint e α (B - α) = 0 → HasCBound e 1 (min ε₁ ε₂) (B - α) →
      IsNearCritical P α η π ε' B 0 := fun ε' hpos hle B hB hs hb =>
    ⟨by rwa [h0], by simpa using hpos, hs, fun w hw a x => (hb w hw a x).trans hle⟩
  refine ⟨?_, fun A' hA' hA's hA'b => ?_⟩
  · by_contra hdeg
    have hzero := hnull π (hπ.trans_le (min_le_right _ _))
    have huniv : {s : EuclideanSpace ℝ (Fin 0) | ∃ B, IsNearCritical P α η π ε₂ B s ∧
        ¬ IsNondegenerate P (π + parameterMap P η s) B} = univ :=
      eq_univ_of_forall fun s => ⟨A, by
        rw [Subsingleton.elim s 0, h0]
        exact ⟨hnear ε₂ hε₂ (min_le_right _ _) hA hAs hAb, hdeg⟩⟩
    rw [huniv] at hzero
    exact isOpen_univ.measure_ne_zero _ univ_nonempty hzero
  · have h := (hco π (hπ.trans_le (min_le_left _ _))).1 hA.1 hA'.1
      (hnear ε₁ hε₁ (min_le_left _ _) hA hAs hAb) (hnear ε₁ hε₁ (min_le_left _ _) hA' hA's hA'b)
    rw [Subsingleton.elim (Φ (formField e _ (isConnection_sub hA'.1 hα.1), 0))
      (Φ (formField e _ (isConnection_sub hA.1 hα.1), 0))] at h
    simp only [sub_self, norm_zero, mul_zero, add_zero] at h
    have hu : formField e _ (isConnection_sub hA'.1 hA.1) = 0 := norm_le_zero_iff.1 h
    have h2 := congrArg (fun v => (toPair v).2) hu
    simp only [toPair_formField, map_zero, Prod.snd_zero] at h2
    exact sub_eq_zero.1 h2

/-- The brackets of second order are Lipschitz in every order from the second, with a constant
that vanishes at zero. -/
theorem exists_jetNorm_brackets_sub_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : PairFields e,
      jetNorm e.toFun m ⇑(bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u) -
          bracketMap (formPart v) (v - (1 / 2 : ℝ) • formPart v)) ≤
        C * (jetNorm e.toFun m ⇑u + jetNorm e.toFun m ⇑v) * jetNorm e.toFun m ⇑(u - v) := by
  obtain ⟨A, hA, hAb⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin hessianBracket m hm
  obtain ⟨F₀, hF₀⟩ := (isJetBounded_formPart (e := e)).exists_jetNorm_le m hm
  set F := |F₀|
  have hF : ∀ u : PairFields e,
      jetNorm e.toFun m ⇑(formPart u) ≤ F * jetNorm e.toFun m ⇑u := fun u =>
    (hF₀ u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (jetNorm_nonneg _ _))
  have hrest : ∀ u : PairFields e, jetNorm e.toFun m ⇑(u - (1 / 2 : ℝ) • formPart u) ≤
      (1 + F) * jetNorm e.toFun m ⇑u := fun u => by
    rw [FrameFields.coe_sub]
    refine (jetNorm_sub_le e.isFrame m u.contMDiff
      ((1 / 2 : ℝ) • formPart u).contMDiff).trans ?_
    rw [FrameFields.coe_smul, jetNorm_const_smul _ m (formPart u).contMDiff e.isFrame]
    norm_num
    nlinarith [hF u, jetNorm_nonneg (e := e.toFun) m ⇑u,
      jetNorm_nonneg (e := e.toFun) m ⇑(formPart u)]
  have hB : ∀ f g : PairFields e, jetNorm e.toFun m ⇑(bracketMap f g) ≤
      A * jetNorm e.toFun m ⇑f * jetNorm e.toFun m ⇑g := fun f g => by
    rw [mul_assoc]
    exact hAb _ f.contMDiff _ g.contMDiff
  refine ⟨A * F * (1 + F), by positivity, fun u v => ?_⟩
  have hd : bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u) -
      bracketMap (formPart v) (v - (1 / 2 : ℝ) • formPart v) =
      bracketMap (formPart (u - v)) (u - (1 / 2 : ℝ) • formPart u) +
        bracketMap (formPart v) ((u - v) - (1 / 2 : ℝ) • formPart (u - v)) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, smul_sub]
    abel
  rw [hd, FrameFields.coe_add]
  refine (jetNorm_add_le e.isFrame m (FrameFields.contMDiff _) (FrameFields.contMDiff _)).trans
    ((add_le_add (hB _ _) (hB _ _)).trans ?_)
  have h1 := mul_le_mul (hF (u - v)) (hrest u) (jetNorm_nonneg _ _)
    (mul_nonneg (abs_nonneg F₀) (jetNorm_nonneg _ _))
  have h2 := mul_le_mul (hF v) (hrest (u - v)) (jetNorm_nonneg _ _)
    (mul_nonneg (abs_nonneg F₀) (jetNorm_nonneg _ _))
  nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hA]

omit [ConnectedSpace M] in
/-- **The gradient near a connection in the jet norms**: bounded on bounded sets, continuous, and
with the derivative at the centre a strict one. -/
theorem exists_gradientField_jet_bounds (π₀ : P.Element) (hα : IsConnection α) {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ B : ℝ, ∃ C : ℝ, ∀ (π : P.Element) (u : PairFields e), ‖π‖ ≤ B →
      jetNorm e.toFun n ⇑u ≤ B → jetNorm e.toFun n
        ⇑(gradientField P (isConnection_add_snd_toPair hα u) π) ≤ C) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ π : P.Element, ‖π - π₀‖ < δ →
      jetNorm e.toFun n ⇑(gradientField P hα π - gradientField P hα π₀) ≤ ε) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ π : P.Element, ‖π - π₀‖ < δ → ∀ u v : PairFields e,
      jetNorm e.toFun n ⇑u < δ → jetNorm e.toFun n ⇑v < δ →
      jetNorm e.toFun n ⇑(gradientField P (isConnection_add_snd_toPair hα u) π -
          gradientField P (isConnection_add_snd_toPair hα v) π -
          gradientDerivEnd P π₀ hα (u - v)) ≤ ε * jetNorm e.toFun n ⇑(u - v) := by
  obtain ⟨G, hG, hGb, hG0, hGd⟩ := exists_contDiff_gradientMap P hα hn
  obtain ⟨K, hK, hKb⟩ := exists_jetNorm_embed_equiv (e := e) hα n
  set E := (solvableOperator_extendedHessianEnd (e := e) hα).embed n
  have hval : ∀ (π : P.Element) (u : PairFields e),
      E (gradientField P (isConnection_add_snd_toPair hα u) π) = G (π, E u) := fun π u =>
    (hG0 π u).symm
  have hz : gradientField P (isConnection_add_snd_toPair hα (0 : PairFields e)) =
      gradientField P hα :=
    LinearMap.ext fun π => toPair_injective <| by simp [gradientField, toPair_formField]
  refine ⟨fun B => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := hGb 0 (max B (K * B))
    refine ⟨K * C, fun π u hπ hu => (hKb _).1.trans (mul_le_mul_of_nonneg_left ?_ hK.le)⟩
    rw [hval]
    have hp : ‖(π, E u)‖ ≤ max B (K * B) := (Prod.norm_def _).trans_le
      (max_le_max hπ ((hKb u).2.trans (mul_le_mul_of_nonneg_left hu hK.le)))
    simpa [norm_iteratedFDeriv_zero] using hC _ hp
  · obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1
      (hG.continuous.continuousAt (x := (π₀, E 0))) (ε / K) (by positivity)
    refine ⟨δ, hδ, fun π hπ => (hKb _).1.trans ?_⟩
    rw [map_sub, ← hz, hval, hval]
    refine (mul_le_mul_of_nonneg_left
      (dist_eq_norm (G (π, E 0)) _ ▸ (hδb (by simpa [Prod.dist_eq, dist_eq_norm] using hπ)).le)
      hK.le).trans_eq ?_
    field_simp
  · have hstrict := (hG.contDiffAt (x := (π₀, E 0))).hasStrictFDerivAt (by simp)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
      (hstrict.isLittleO.def (show 0 < ε / (K * K) by positivity))
    refine ⟨min δ (δ / K), by positivity, fun π hπ u v hu hv => ?_⟩
    have hsmall : ∀ w : PairFields e, jetNorm e.toFun n ⇑w < min δ (δ / K) →
        ‖E w‖ < δ := fun w hw => (hKb w).2.trans_lt (by
      have := (lt_div_iff₀ hK).1 (hw.trans_le (min_le_right _ _))
      linarith)
    have hd : fderiv ℝ G (π₀, E 0) (0, E (u - v)) = E (gradientDerivEnd P π₀ hα (u - v)) := by
      rw [hGd π₀ 0 0 (u - v), formField_gradient_zero, zero_add,
        (hessianEnd_apply_congr P π₀ (isConnection_add_snd_toPair hα (0 : PairFields e)) hα
          (by simp) _).2]
    have h := hδb (y := ((π, E u), (π, E v))) (by
      have hπ' : dist π π₀ < δ := by rw [dist_eq_norm]; exact hπ.trans_le (min_le_left _ _)
      simp only [Prod.dist_eq, max_lt_iff, map_zero, dist_zero_right]
      exact ⟨⟨hπ', hsmall u hu⟩, hπ', hsmall v hv⟩)
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, ← map_sub E] at h
    rw [max_eq_right (norm_nonneg _), hd, ← hval, ← hval, ← map_sub, ← map_sub] at h
    refine (hKb _).1.trans ((mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left (hKb (u - v)).2 (by positivity))) hK.le).trans_eq ?_)
    field_simp

/-- The part of the equation of a critical point of `π` in the slice at `α` beyond the Hessian of
`π₀`. -/
def sliceRemainder (π₀ : P.Element) (hα : IsConnection α) (π : P.Element) (u : PairFields e) :
    PairFields e :=
  fieldTerm P π hα u - gradientDerivEnd P π₀ hα u

/-- **The rest of the equation**: bounded on bounded sets in every order from the second, small
at the critical point, with small Lipschitz constant near it. -/
theorem sliceRemainder_bounds (hα : α ∈ criticalSet P π₀) :
    (∀ n, 2 ≤ n → ∀ B : ℝ, ∃ C : ℝ, ∀ (π : P.Element) (u : PairFields e), ‖π‖ ≤ B →
      jetNorm e.toFun n ⇑u ≤ B →
        jetNorm e.toFun n ⇑(sliceRemainder P π₀ hα.1 π u) ≤ C) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ π : P.Element, ‖π - π₀‖ < δ →
      jetNorm e.toFun 2 ⇑(sliceRemainder P π₀ hα.1 π 0) ≤ ε) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ π : P.Element, ‖π - π₀‖ < δ → ∀ u v : PairFields e,
      jetNorm e.toFun 2 ⇑u < δ → jetNorm e.toFun 2 ⇑v < δ →
      jetNorm e.toFun 2 ⇑(sliceRemainder P π₀ hα.1 π u - sliceRemainder P π₀ hα.1 π v) ≤
        ε * jetNorm e.toFun 2 ⇑(u - v) := by
  set q : PairFields e → PairFields e := fun u =>
    bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u)
  set c := formField e (starCurvature e α) (isConnection_starCurvature hα.1)
  set g : P.Element → PairFields e → PairFields e := fun π u =>
    gradientField P (isConnection_add_snd_toPair hα.1 u) π
  have hN : ∀ π u, sliceRemainder P π₀ hα.1 π u =
      q u + c + g π u - gradientDerivEnd P π₀ hα.1 u := fun π u => by
    rw [sliceRemainder, fieldTerm, add_assoc (q u)]
    congr 2
    exact toPair_injective (by simp [c, g, gradientField, toPair_formField])
  refine ⟨fun n hn B => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨Cq, hCq, hCqb⟩ := exists_jetNorm_brackets_sub_le (e := e) hn
    obtain ⟨Cd, hCd⟩ := exists_jetNorm_gradientDerivEnd_le P π₀ hα.1 hn
    obtain ⟨Cg, hCg⟩ := (exists_gradientField_jet_bounds P π₀ hα.1 hn).1 B
    refine ⟨Cq * (B * B) + jetNorm e.toFun n ⇑c + Cg + |Cd| * B, fun π u hπ hu => ?_⟩
    rw [hN, FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_add]
    refine (jetNorm_sub_le e.isFrame n (((q u).contMDiff.add c.contMDiff).add (g π u).contMDiff)
      (FrameFields.contMDiff _)).trans (add_le_add ?_ ?_)
    · refine (jetNorm_add_le e.isFrame n ((q u).contMDiff.add c.contMDiff)
        (g π u).contMDiff).trans (add_le_add ?_ (hCg π u hπ hu))
      refine (jetNorm_add_le e.isFrame n (q u).contMDiff c.contMDiff).trans
        (add_le_add ?_ le_rfl)
      have h := hCqb u 0
      have h0 := jetNorm_const_smul (0 : ℝ) n u.contMDiff e.isFrame
      rw [zero_smul, abs_zero, zero_mul] at h0
      simp only [map_zero, smul_zero, sub_zero, FrameFields.coe_zero, h0, add_zero] at h
      refine h.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hu hu (jetNorm_nonneg _ _)
        ((jetNorm_nonneg _ _).trans hu)) hCq
    · exact ((hCd u).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (jetNorm_nonneg _ _))).trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  · obtain ⟨δ, hδ, hδb⟩ := (exists_gradientField_jet_bounds P π₀ hα.1 le_rfl).2.1 ε hε
    refine ⟨δ, hδ, fun π hπ => ?_⟩
    convert hδb π hπ using 4
    rw [hN]
    have hc : c = -gradientField P hα.1 π₀ := toPair_injective <| by
      simp only [c, gradientField, LinearMap.coe_mk, AddHom.coe_mk, map_neg, toPair_formField]
      exact Prod.ext (by simp) (eq_neg_of_add_eq_zero_left hα.2)
    have hgz : g π 0 = gradientField P hα.1 π :=
      toPair_injective <| by simp [g, gradientField, toPair_formField]
    simp only [q, map_zero, LinearMap.zero_apply, hc, hgz]
    abel
  · obtain ⟨Cq, hCq, hCqb⟩ := exists_jetNorm_brackets_sub_le (e := e) (m := 2) le_rfl
    obtain ⟨δ, hδ, hδb⟩ :=
      (exists_gradientField_jet_bounds P π₀ hα.1 le_rfl).2.2 (ε / 2) (by positivity)
    refine ⟨min δ (ε / (4 * (Cq + 1))), by positivity, fun π hπ u v hu hv => ?_⟩
    have he : sliceRemainder P π₀ hα.1 π u - sliceRemainder P π₀ hα.1 π v =
        (q u - q v) + (g π u - g π v - gradientDerivEnd P π₀ hα.1 (u - v)) := by
      rw [hN, hN, map_sub]
      abel
    rw [he, FrameFields.coe_add]
    refine (jetNorm_add_le e.isFrame 2 (FrameFields.contMDiff _) (FrameFields.contMDiff _)).trans
      ((add_le_add (hCqb u v) (hδb π (hπ.trans_le (min_le_left _ _)) u v
        (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)))).trans ?_)
    have hr : ∀ {t : ℝ}, t < min δ (ε / (4 * (Cq + 1))) → 0 ≤ t → Cq * t ≤ ε / 4 := by
      intro t ht ht0
      have h := (lt_div_iff₀ (by positivity)).1 (ht.trans_le (min_le_right _ _))
      nlinarith
    have h1 : Cq * (jetNorm e.toFun 2 ⇑u + jetNorm e.toFun 2 ⇑v) ≤ ε / 2 := by
      linarith [hr hu (jetNorm_nonneg _ _), hr hv (jetNorm_nonneg _ _)]
    linarith [mul_le_mul_of_nonneg_right h1 (jetNorm_nonneg (e := e.toFun) 2 ⇑(u - v))]

/-- **A non-degenerate irreducible critical point persists**: a perturbation near has an
irreducible non-degenerate critical point in the slice near it. -/
theorem exists_nearCriticalPoint (hα : α ∈ criticalSet P π₀) (hirr : IsIrreducible e α)
    (hnd : IsNondegenerate P π₀ α) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ π : P.Element, ‖π - π₀‖ < δ → ∃ A ∈ criticalSet P π, IsIrreducible e A ∧
      IsNondegenerate P π A ∧ covAdjoint e α (A - α) = 0 ∧ HasCBound e 1 η (A - α) ∧
        ∀ a, jetNorm e.toFun 3 (A a - α a) ≤ η := by
  obtain ⟨ε, hε, hslice⟩ := exists_radius_slice_critical P hα hnd
  obtain ⟨ρ, hρ, hopen⟩ := exists_radius_isIrreducible hα.1 hirr
  obtain ⟨τ, hτ, hbound⟩ := exists_hasCBound_of_jetNorm (e := e)
    (ε := min η (min ε (ρ / 2))) (by positivity)
  obtain ⟨R, Q, hTR, hTQ, hgain, -⟩ := exists_tame_inverse P π₀ hα.1
  have hinj : ∀ v : PairFields e, hessianEnd P π₀ hα.1 v = 0 → v = 0 := fun v hv => by
    have h := congrArg toPair hv
    rw [map_zero, toPair_hessianEnd] at h
    obtain ⟨hs, hre, -⟩ := isSmoothPair_toPair v
    obtain ⟨h2, h1⟩ := hnd _ (isSmoothPair_toPair v) h
    exact toPair_injective (Prod.ext (by simpa using eq_zero_of_covDeriv_eq_zero hirr hs hre h1)
      (by simpa using h2))
  obtain ⟨CR, hCR, hCRb⟩ := hgain 2 le_rfl
  obtain ⟨hgrow, hzero, hlip⟩ := sliceRemainder_bounds P hα
  obtain ⟨δ₁, hδ₁, hlipb⟩ := hlip (1 / (2 * (CR + 1))) (by positivity)
  set pr : Fin 3 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun a =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp imaginaryValues.subtypeL
  set p := ∑ a, ‖pr a‖
  have hp : ∀ a, ‖pr a‖ ≤ p := fun a => Finset.single_le_sum
    (f := fun a => ‖pr a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  set r := min (δ₁ / 2) (min τ η / (p + 1))
  have hr : 0 < r := by positivity
  obtain ⟨δ₂, hδ₂, hzb⟩ := hzero (r / (2 * (CR + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ ε), by positivity, fun π hπ => ?_⟩
  set N := sliceRemainder P π₀ hα.1 π
  classical
  set Φ : (M → imaginaryValues) → M → imaginaryValues := fun w =>
    if h : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ w then
      ⇑(-R (N (FrameFields.mk e.isFrame w h))) else 0
  have hΦ : ∀ w (h : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ w),
      Φ w = ⇑(-R (N (FrameFields.mk e.isFrame w h))) := fun w h => dif_pos h
  have hneg : ∀ (m : ℕ) (w : PairFields e),
      jetNorm e.toFun m ⇑(-w) = jetNorm e.toFun m ⇑w := fun m w => by
    rw [show -w = (-1 : ℝ) • w by simp, FrameFields.coe_smul,
      jetNorm_const_smul _ m w.contMDiff e.isFrame, abs_neg, abs_one, one_mul]
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ (0 : M → imaginaryValues) := contMDiff_const
  obtain ⟨F, hF, hFr, hfix⟩ := exists_fixedPoint_jetNorm e.isFrame (Φ := Φ)
    (fun w hw => by rw [hΦ w hw]; exact FrameFields.contMDiff _) (N := 3) hr.le
    (by
      rw [hΦ 0 hz, hneg, show FrameFields.mk e.isFrame 0 hz = (0 : PairFields e) from
        FrameFields.ext' (by simp)]
      refine (hCRb _).trans ((mul_le_mul_of_nonneg_left
        (hzb π (hπ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hCR).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)
    (fun w w' hw hw' hwr hwr' => by
      rw [hΦ w hw, hΦ w' hw', ← FrameFields.coe_sub,
        show -R (N (FrameFields.mk e.isFrame w hw)) - -R (N (FrameFields.mk e.isFrame w' hw')) =
          -R (N (FrameFields.mk e.isFrame w hw) - N (FrameFields.mk e.isFrame w' hw')) by
            rw [map_sub]; abel, hneg]
      have hlt : ∀ {z : M → imaginaryValues}, jetNorm e.toFun 3 z ≤ r →
          jetNorm e.toFun 2 z < δ₁ := fun hz' => by
        refine ((jetNorm_mono (by norm_num) _).trans hz').trans_lt ?_
        linarith [min_le_left (δ₁ / 2) (min τ η / (p + 1))]
      refine (hCRb _).trans ((mul_le_mul_of_nonneg_left (hlipb π (hπ.trans_le (min_le_left _ _))
        (FrameFields.mk e.isFrame w hw) (FrameFields.mk e.isFrame w' hw') (by simpa using hlt hwr)
        (by simpa using hlt hwr')) hCR).trans ?_)
      rw [FrameFields.coe_sub, FrameFields.coe_mk, FrameFields.coe_mk]
      have h2 := jetNorm_mono (e := e.toFun) (show 2 ≤ 3 by norm_num) (w - w')
      have h0 := jetNorm_nonneg (e := e.toFun) 2 (w - w')
      calc CR * (1 / (2 * (CR + 1)) * jetNorm e.toFun 2 (w - w'))
          = CR / (CR + 1) * (1 / 2 * jetNorm e.toFun 2 (w - w')) := by field_simp
        _ ≤ 1 * (1 / 2 * jetNorm e.toFun 3 (w - w')) := by
            refine mul_le_mul (div_le_one_of_le₀ (by linarith) (by linarith)) ?_ (by positivity)
              zero_le_one
            linarith
        _ = _ := one_mul _)
    (fun j hj B hB => by
      obtain ⟨C, hC⟩ := hgrow j (by omega) (B + (‖π₀‖ + ‖π‖))
      obtain ⟨CRj, hCRj, hCRjb⟩ := hgain j (by omega)
      refine ⟨CRj * C, fun w hw _ hwB => ?_⟩
      rw [hΦ w hw, hneg]
      refine ((hCRjb _).trans (mul_le_mul_of_nonneg_left (hC π _ ?_ ?_) hCRj)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (jetNorm_nonneg _ _)))
      · linarith [norm_nonneg π₀]
      · rw [FrameFields.coe_mk]; linarith [norm_nonneg π₀, norm_nonneg π])
  set u : PairFields e := FrameFields.mk e.isFrame F hF
  have hu : -R (N u) = u := FrameFields.ext' ((hΦ F hF).symm.trans hfix)
  have heq : extendedHessianEnd hα.1 u + fieldTerm P π hα.1 u = 0 := by
    have h1 : hessianEnd P π₀ hα.1 u = -N u := by
      conv_lhs => rw [← hu]
      rw [map_neg, hTR, hinj _ (hTQ _), sub_zero]
    rw [hessianEnd, LinearMap.add_apply] at h1
    calc extendedHessianEnd hα.1 u + fieldTerm P π hα.1 u
        = (extendedHessianEnd hα.1 u + gradientDerivEnd P π₀ hα.1 u) + N u := by
          simp only [N, sliceRemainder]; abel
      _ = 0 := by rw [h1, neg_add_cancel]
  have hA : IsConnection (α + (toPair u).2) := isConnection_add_snd_toPair hα.1 u
  obtain ⟨hs, hre, hb⟩ := isSmoothPair_toPair u
  have hpair := congrArg toPair heq
  rw [map_zero, toPair_extendedHessianEnd_add_fieldTerm] at hpair
  have hrow : vectorField P π (α + (toPair u).2) + covDeriv e (α + (toPair u).2) (toPair u).1 = 0 :=
    congrArg Prod.snd hpair
  have hcov : covDeriv e (α + (toPair u).2) (toPair u).1 = 0 := by
    refine eq_zero_of_l2Inner_self_eq_zero (e := e)
      (fun a => (contMDiff_covDeriv e hA hs a).continuous) ?_
    have h := l2Inner_vectorField_covDeriv (P := P) (π := π) hA hs hre
    rw [eq_neg_of_add_eq_zero_left hrow] at h
    simpa [l2Inner, integral_neg] using h
  have hcrit : α + (toPair u).2 ∈ criticalSet P π := ⟨hA, by rwa [hcov, add_zero] at hrow⟩
  have hsub : α + (toPair u).2 - α = (toPair u).2 := add_sub_cancel_left _ _
  have hco : covAdjoint e α (α + (toPair u).2 - α) = 0 := by
    rw [hsub]
    have h1 := congrArg Prod.fst hpair
    simpa [extendedHessian] using h1
  have hjet : ∀ a, jetNorm e.toFun 3 ((toPair u).2 a) ≤ min τ η := fun a =>
    (le_of_eq_of_le rfl (jetNorm_clm_le e.isFrame (pr a) 3 hF)).trans <| by
    calc ‖pr a‖ * jetNorm e.toFun 3 F ≤ p * r :=
          mul_le_mul (hp a) hFr (jetNorm_nonneg _ _) ((norm_nonneg _).trans (hp a))
      _ ≤ (p + 1) * (min τ η / (p + 1)) := mul_le_mul (by linarith) (min_le_right _ _) hr.le
          (by positivity)
      _ = min τ η := mul_div_cancel₀ _ (by positivity)
  have hcb := hbound _ hb fun a => (hjet a).trans (min_le_left _ _)
  rw [← hsub] at hcb
  refine ⟨_, hcrit, hopen _ hA ?_, (hslice π (hπ.trans_le ((min_le_right _ _).trans
      (min_le_right _ _))) _ hcrit hco fun w hw a x => (hcb w hw a x).trans
        ((min_le_right _ _).trans (min_le_left _ _))).1, hco,
    fun w hw a x => (hcb w hw a x).trans (min_le_left _ _), fun a => ?_⟩
  · refine (GaugeSpace.dist_point_le hA hα.1 (by positivity) fun a x => ?_).trans_lt
      (half_lt_self hρ)
    exact (norm_le_of_hasCBound hcb a x).trans ((min_le_right _ _).trans (min_le_right _ _))
  · simpa using (hjet a).trans (min_le_right _ _)

end FarTopology.InstantonClosed

end
