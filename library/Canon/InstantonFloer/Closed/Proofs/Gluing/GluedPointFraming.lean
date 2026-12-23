/-
The glued border frames at the glued points.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SolutionPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndSign
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# The glued border frames at the glued points

At a regular solution of index one the operator is onto on the sections of the orientations and
its kernel there is the line of the kernel sections, so every evaluation that does not vanish on
them frames it by one equation.  The kernel vectors at the glued points are near multiples of the
velocity on the window of the trajectory, so the glued border frames there.

* `FarTopology.InstantonClosed.isPathFraming_of_kernel_line`: the framing along a path.
* `FarTopology.InstantonClosed.isPathFraming_of_isIndexOneSolution`: the framing by one equation.
* `FarTopology.InstantonClosed.eventually_isPathFraming_glued_before`,
  `FarTopology.InstantonClosed.eventually_isPathFraming_glued_after`: the glued points.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)

omit hM hπ hπ' hreg in
/-- **The framing by one equation along a path with one line of kernel** between injective
Hessians, whose equation is onto: any evaluation which does not vanish on the line. -/
theorem isPathFraming_of_kernel_line {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA.1 t)) B₀)
    (htop : pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B₀ = ⊤)
    {v : PairPath M} (hv : v ∈ sections e) (hvk : H.linearizedOperator A v = 0)
    (hline : ∀ w ∈ sections e, H.linearizedOperator A w = 0 → ∃ r : ℝ, w = r • v)
    {b : Border (PairPath M) (PairPath M)} (hm : b.m = 0) (hn : b.n = 1)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ evalForms M) (hne : ∀ i, b.Q v i ≠ 0) :
    IsPathFraming e (fun t => H.operatorAt t (A t)) b := by
  obtain ⟨B, C, κ, hκ, hB, hKm, hKp, -, -⟩ :=
    exists_homotopyPath_of_ends H α β hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ
  have hBB : B₀ = B := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (B₀ t).continuous (B t).continuous fun u => by
      rw [hB₀.apply_coe, hB.apply_coe])
  subst hBB
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinjβ
    (endTerm_coe hβ)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα hinjα
    (endTerm_coe hα)
  have hgm' := isEndGap_movingHessian e e isConnection_trivial
    (H.frame_left (-1) (by norm_num)) hgm
  rw [movedTerm_self (endTerm_coe hα)] at hgm'
  have hgp' := isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hD := isMovingOperator_linearizedOperator H hA.1
  have hsec := fun u hu h => hD.mem_sections_of_eq_zero H.smooth_frame hl hr hB hκ hKm hgm'
    (u := u) hu h
  have honto := fun g hg => hD.exists_eq_orientation H.smooth_frame hl hr hB hκ hKp hKm
    hgp' hgm' htop (f := g) hg
  have hlin := isLinearMap_homotopyOperator H hA.1 (orientationSubmodule_le_smoothPaths (e := e))
  have hvo : v ∈ orientationSubmodule e := sectionsSubmodule_le_orientationSubmodule (by
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact hv)
  obtain ⟨m, n, ψ, Q, N⟩ := b
  change m = 0 at hm
  change n = 1 at hn
  subst hm hn
  have hQl := isLinearMap_evalForms (orientationSubmodule e) (hQ 0)
  have hadd : ∀ u ∈ orientationSubmodule e, ∀ w ∈ orientationSubmodule e,
      Q (u + w) 0 = Q u 0 + Q w 0 := fun u hu w hw => hQl.map_add ⟨u, hu⟩ ⟨w, hw⟩
  have hsmul : ∀ (r : ℝ), ∀ u ∈ orientationSubmodule e, Q (r • u) 0 = r * Q u 0 :=
    fun r u hu => hQl.map_smul r ⟨u, hu⟩
  refine ⟨Even.zero, ?_⟩
  rw [pathOperator_operatorAt_zero]
  refine ⟨fun j => j.elim0, fun i => hQ i, fun u hu w hw => funext fun i => ?_,
    fun r u hu => funext fun i => ?_, fun g hg y => ?_⟩
  · rw [Subsingleton.elim i 0]; exact hadd u hu w hw
  · rw [Subsingleton.elim i 0]; exact hsmul r u hu
  · obtain ⟨u₀, hu₀, hDu₀⟩ := honto g hg
    have hvQ : Q v 0 ≠ 0 := hne 0
    set l := (y 0 - Q u₀ 0) / Q v 0
    have hDv : ∀ r : ℝ, H.linearizedOperator A (r • v) = 0 := fun r => by
      rw [show H.linearizedOperator A (r • v) = r • H.linearizedOperator A v from
        hlin.map_smul r ⟨v, hvo⟩, hvk, smul_zero]
    have hu : u₀ + l • v ∈ orientationSubmodule e :=
      Submodule.add_mem _ hu₀ (Submodule.smul_mem _ l hvo)
    have hDu : H.linearizedOperator A (u₀ + l • v) = g := by
      rw [show H.linearizedOperator A (u₀ + l • v) = H.linearizedOperator A u₀ +
        H.linearizedOperator A (l • v) from
          hlin.map_add ⟨u₀, hu₀⟩ ⟨_, Submodule.smul_mem _ l hvo⟩, hDu₀, hDv, add_zero]
    refine ⟨(u₀ + l • v, Fin.elim0), ⟨hu, Prod.ext (by simp [Border.extend, hDu]) ?_⟩, ?_⟩
    · funext i
      rw [Subsingleton.elim i 0]
      show Q (u₀ + l • v) 0 + N.mulVec Fin.elim0 0 = y 0
      rw [show N.mulVec Fin.elim0 0 = 0 by simp [Matrix.mulVec, dotProduct], add_zero]
      rw [hadd u₀ hu₀ _ (Submodule.smul_mem _ l hvo), hsmul l v hvo]
      simp [l, hvQ]
    · rintro ⟨w, p⟩ ⟨hw, hwe⟩
      have hDw : H.linearizedOperator A w = g := by
        simpa [Border.extend] using congrArg Prod.fst hwe
      have hQw : Q w 0 = y 0 := by
        have h : Q w 0 + N.mulVec p 0 = y 0 := congrFun (congrArg Prod.snd hwe) 0
        simpa [Matrix.mulVec, dotProduct] using h
      have hd : w - u₀ ∈ orientationSubmodule e := Submodule.sub_mem _ hw hu₀
      have hD0 : H.linearizedOperator A (w - u₀) = 0 := by
        rw [show H.linearizedOperator A (w - u₀) = H.linearizedOperator A w -
          H.linearizedOperator A u₀ from hlin.map_sub ⟨w, hw⟩ ⟨u₀, hu₀⟩, hDw, hDu₀, sub_self]
      obtain ⟨r, hr⟩ := hline _ (hsec _ hd hD0) hD0
      have hw' : w = u₀ + r • v := by rw [← hr]; abel
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [hw', hadd u₀ hu₀ _ (Submodule.smul_mem _ r hvo), hsmul r v hvo] at hQw
      have hrl : r = l := by rw [eq_div_iff hvQ]; linarith
      rw [hw', hrl]

include hM hπ hπ' hreg in
/-- **The framing by one equation at a solution of index one**: any evaluation which does not
vanish on the kernel sections. -/
theorem isPathFraming_of_isIndexOneSolution {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hone : IsIndexOneSolution H α β A)
    {b : Border (PairPath M) (PairPath M)} (hm : b.m = 0) (hn : b.n = 1)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ evalForms M)
    (hne : ∀ k ∈ sections e, k ≠ 0 → H.linearizedOperator A k = 0 → ∀ i, b.Q k i ≠ 0) :
    IsPathFraming e (fun t => H.operatorAt t (A t)) b := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hflow := hone.1
  obtain ⟨B₀, -, -, hB₀, htop, -, -⟩ :=
    exists_indexOneOrderZero H hM hα hβ hδ hδ' hreg hflow hone
  obtain ⟨-, v, hv, hv0, hvk, hline⟩ := hone
  exact isPathFraming_of_kernel_line ⟨hflow.1, hflow.2.1, hflow.2.2.2⟩ hα.1.1 hβ.1.1
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2 (hπ.2.1 _ hα.1))
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2 (hπ'.2.1 _ hβ.1))
    hB₀ htop hv hvk hline hm hn hQ fun i => hne v hv hv0 hvk i

variable {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

include hM hπ hπ' hreg in
/-- At a point of the moduli space an evaluation framing by one equation. -/
theorem isPathFraming_pathForm (F : moduliSpace H d d' a c)
    {b : Border (PairPath M) (PairPath M)} (hm : b.m = 0) (hn : b.n = 1)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ evalForms M)
    (hne : ∀ k ∈ sections e, k ≠ 0 → H.linearizedOperator (pathForm F.1) k = 0 →
      ∀ i, b.Q k i ≠ 0) :
    IsPathFraming e (fun t => H.operatorAt t (pathForm F.1 t)) b := by
  obtain ⟨B, g, hg, hB, hFB⟩ := F.2
  rw [show pathForm F.1 = B from funext fun t => funext fun i => funext fun x => hFB t x i] at hne ⊢
  exact isPathFraming_of_isIndexOneSolution hM hπ hπ' hreg
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
    ⟨gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' c),
      isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg⟩ hB hm hn hQ hne

variable {E : ℝ → moduliSpace H d d' a c} {x : Border (PairPath M) (PairPath M)}
  (hxm : x.m = 0) (hxn : x.n = 0) {bA : Border (PairPath M) (PairPath M)} (hm : bA.m = 0)
  (hn : bA.n = 1)

include hM hπ hπ' hreg hxm hxn hm hn in
/-- **The glued border frames at the points before**, where the kernel vectors concentrate on the
velocity. -/
theorem eventually_isPathFraming_glued_before {b : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hbA : IsPathFraming e (fun r => hessian P π (A r)) bA)
    (hpos : IsPositiveOn bA (velocity A))
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (-2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (-2 * T + r')).2 i y - l • vectorField P π (A r') i y‖ ≤ ε * |l|) :
    ∀ᶠ T in atTop, IsPathFraming e (fun r => H.operatorAt r (pathForm (E T).1 r))
      (gluedBorder x bA (T - 1 * T, -T - 1 * T)) := by
  let i₀ : Fin bA.n := ⟨0, by omega⟩
  have hvel : velocity A = fun r => ((0 : M → ℍ[ℝ]), vectorField P π (A r)) :=
    funext fun r => Prod.ext rfl (funext fun j => funext fun y => hA.2.1.2.2.1 r j y)
  obtain ⟨R, ε, hε, hsgn⟩ := exists_pos_mul_evalForm (hbA.2.2.1 i₀) (hvel ▸ hpos i₀)
  filter_upwards [hconc R ε hε] with T hT
  obtain ⟨h₁, h₂, h₃⟩ := gluedBorder_row hxm hxn hm hn (T - 1 * T, -T - 1 * T)
  refine isPathFraming_pathForm hM hπ hπ' hreg (E T) h₁ h₂ (fun i => ?_)
    fun k hk hk0 hker i h0 => ?_
  · rw [funext fun u => h₃ u i i₀]
    exact comp_shift_mem_evalForms _ (hbA.2.2.1 i₀)
  · obtain ⟨l, hl, hkl⟩ := hT k hk hk0 hker
    have hlt := hsgn (shift (-(-T - 1 * T)) k) l hl fun s hs y => by
      have hsh : shift (-(-T - 1 * T)) k s = k (-2 * T + s) := by
        simp only [shift]; congr 1; ring
      rw [hsh]
      exact ⟨by simpa using (hkl s hs y).1, (hkl s hs y).2⟩
    rw [h₃ k i i₀] at h0
    rw [h0, mul_zero] at hlt
    exact lt_irrefl _ hlt

include hM hπ hπ' hreg hxm hxn hm hn in
/-- **The glued border frames at the points after**, where the kernel vectors concentrate on the
velocity. -/
theorem eventually_isPathFraming_glued_after {b : IrreducibleCriticalClass P' π'}
    {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' b c)
    (hk₀ : k₀ ∈ gaugeGroup M) (hbA : IsPathFraming e' (fun r => hessian P' π' (A r)) bA)
    (hpos : IsPositiveOn bA (velocity A))
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (2 * T + r')).2 i y -
            l • vectorField P' π' (gaugeTransform e' k₀ (A r')) i y‖ ≤ ε * |l|) :
    ∀ᶠ T in atTop, IsPathFraming e (fun r => H.operatorAt r (pathForm (E T).1 r))
      (gluedBorder ((gaugeBorderEquiv e hk₀).push bA) x (T - -1 * T, -T - -1 * T)) := by
  obtain ⟨hbm, hbn⟩ := (gaugeBorderEquiv e hk₀).push_levels bA
  let i₀ : Fin ((gaugeBorderEquiv e hk₀).push bA).n := ⟨0, by omega⟩
  have hx₂ := (isPathFraming_frame hbA e).gaugeConj_of_covariant hk₀
    (hessian_gaugeConj (P := P') (π := π') hk₀ hA.2.1.1)
  have hq : 0 < ((gaugeBorderEquiv e hk₀).push bA).Q
      (fun r => ((0 : M → ℍ[ℝ]), vectorField P' π' (gaugeTransform e' k₀ (A r)))) i₀ := by
    show 0 < bA.Q (gaugeConj k₀⁻¹ _) _
    rw [show gaugeConj k₀⁻¹
        (fun r => ((0 : M → ℍ[ℝ]), vectorField P' π' (gaugeTransform e' k₀ (A r)))) = velocity A
      from funext fun r => Prod.ext (funext fun y => by simp [gaugeConj, velocity])
        (funext fun j => funext fun y => ?_)]
    · exact hpos _
    · have hne : k₀ y ≠ 0 := fun h0 => by simpa [h0] using hk₀.2 y
      show (k₀⁻¹ y)⁻¹ * vectorField P' π' (gaugeTransform e' k₀ (A r)) j y * k₀⁻¹ y =
        deriv (fun r => A r j y) r
      rw [vectorField_gaugeTransform_apply P' π' (hA.2.1.1 r) hk₀,
        ← inv_eq_star_of_mem_gaugeGroup hk₀, hA.2.1.2.2.1 r j y]
      simp [vectorField, mul_assoc, hne]
  obtain ⟨R, ε, hε, hsgn⟩ := exists_pos_mul_evalForm (hx₂.2.2.1 i₀) hq
  filter_upwards [hconc R ε hε] with T hT
  obtain ⟨h₁, h₂, h₃⟩ :=
    gluedBorder_row_left (hbm.trans hm) (hbn.trans hn) hxm hxn (T - -1 * T, -T - -1 * T)
  refine isPathFraming_pathForm hM hπ hπ' hreg (E T) h₁ h₂ (fun i => ?_)
    fun k hk hk0 hker i h0 => ?_
  · rw [funext fun u => h₃ u i i₀]
    exact comp_shift_mem_evalForms _ (hx₂.2.2.1 i₀)
  · obtain ⟨l, hl, hkl⟩ := hT k hk hk0 hker
    have hlt := hsgn (shift (-(T - -1 * T)) k) l hl fun s hs y => by
      have hsh : shift (-(T - -1 * T)) k s = k (2 * T + s) := by
        simp only [shift]; congr 1; ring
      rw [hsh]
      exact ⟨by simpa using (hkl s hs y).1, (hkl s hs y).2⟩
    rw [h₃ k i i₀] at h0
    rw [h0, mul_zero] at hlt
    exact lt_irrefl _ hlt

end FarTopology.InstantonClosed

end
