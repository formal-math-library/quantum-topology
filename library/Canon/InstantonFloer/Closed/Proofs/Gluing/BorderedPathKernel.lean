/-
The kernel of the linearised operator of a path with ends from a bordered equation in square mean.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionCurve

/-!
# Kernels from bordered equations

Along a path with ends of injective Hessians the linearised equation in square mean, bordered by a
bounded functional and uniquely solvable, gives the operator on the sections of the orientations:
it is onto and its kernel consists of the decaying sections with the bordered kernel as fields.
Its term is as near to that of another path as the paths are uniformly, and the bound of a
bordered equation holds nearby with twice the constant.  So near an injective critical point the
paths have framings without unknowns and equations.

## Main results

* `FarTopology.InstantonClosed.exists_endTermPath`,
  `FarTopology.InstantonClosed.exists_norm_endTermPath_sub_le`: the terms.
* `FarTopology.InstantonClosed.norm_le_of_bordered_near`: the bound nearby.
* `FarTopology.InstantonClosed.exists_kernelMap_of_bordered`: the operator from the equation.
* `FarTopology.InstantonClosed.isPathFraming_two_of_det_ne_zero`: framings by two evaluations.
* `FarTopology.InstantonClosed.exists_radius_endTerm`,
  `FarTopology.InstantonClosed.exists_radius_framing_levelZero`: paths near a point.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Abstract

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The bound of a bordered equation nearby**: twice that of the equation. -/
theorem norm_le_of_bordered_near {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y}
    {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w)
    (hsmall : ‖B' - B‖ * ‖R‖ ≤ 1 / 2) {f v : ℝ →ᵇ H} (hv : IsWeakPath i A B' f v) :
    ‖v‖ ≤ 2 * ‖R‖ * max ‖f‖ ‖Q v‖ := by
  have h : IsWeakPath i A B ⇑(f + mulOp (B - B') v) v := by
    convert hv.change ⇑B using 1
    funext t
    simp
  have he := (hR (f + mulOp (B - B') v, Q v) v).1 ⟨h, rfl⟩
  have hm : ‖mulOp (B - B') v‖ ≤ ‖B' - B‖ * ‖v‖ := by
    rw [norm_sub_rev B' B]
    exact ((mulOp (B - B')).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_mulOp_le _) (norm_nonneg v))
  have hmax : ‖((f + mulOp (B - B') v, Q v) : (ℝ →ᵇ H) × Y)‖ ≤
      max ‖f‖ ‖Q v‖ + ‖B' - B‖ * ‖v‖ := by
    rw [Prod.norm_mk]
    refine max_le ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) hm)) ?_
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have key : ‖v‖ ≤ ‖R‖ * (max ‖f‖ ‖Q v‖ + ‖B' - B‖ * ‖v‖) := by
    conv_lhs => rw [he]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmax (norm_nonneg R))
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg v), norm_nonneg v]

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- **The term of a path with ends** is that of its points and converges to those of the ends. -/
theorem exists_endTermPath (h : IsEndPath e α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, B t = endTerm P π (h.1 t)) ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => extendedHessianEnd isConnection_trivial - hessianEnd P π (h.1 t)) B ∧
      ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t)) ∧
        ∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_ends (P := P) (π := π)
    isConnection_trivial h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  obtain ⟨B, hB, -⟩ := exists_isZeroOrderPath_linearized P π h.1 hdiff
  have hBt : ∀ t, B t = endTerm P π (h.1 t) := fun t => ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (B t).continuous (endTerm P π (h.1 t)).continuous fun u => by
      rw [hB.apply_coe, endTerm_coe, LinearMap.sub_apply])
  have hle : ∀ t {c : Form M} (hc : IsConnection c) (R : ℝ), 0 ≤ R → (∀ u : PairFields e,
      ‖hessianEnd P π (h.1 t) u - hessianEnd P π hc u‖ ≤ R * ‖u‖) →
      ‖B t - endTerm P π hc‖ ≤ R := fun t c hc R hR hle => norm_le_of_forall_coe hR fun u => by
    rw [hBt, sub_apply, endTerm_coe, endTerm_coe, ← Completion.coe_sub, Completion.norm_coe,
      sub_sub_sub_cancel_left, norm_sub_rev]
    exact hle u
  exact ⟨B, hBt, hB, κ, hκ, C, fun t ht => hle t hβ _ (by positivity) (hp t ht),
    fun t ht => hle t hα _ (by positivity) (hm t ht)⟩

variable (P π) in
omit [ConnectedSpace M] in
/-- **Paths which are uniformly near have near terms.** -/
theorem exists_norm_endTermPath_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hA' : ∀ t, IsConnection (A' t))
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {ρ : ℝ},
    (∀ t, B t = endTerm P π (hA t)) → (∀ t, B' t = endTerm P π (hA' t)) → 0 ≤ ρ →
    (∀ t a x, ‖A' t a x - A t a x‖ ≤ ρ) → ‖B' - B‖ ≤ C * ρ := by
  obtain ⟨C, hC, hCle⟩ := exists_norm_hessianEnd_sub_le (P := P) (π := π)
  refine ⟨C, hC, fun {A A'} hA hA' {B B' ρ} hB hB' hρ hn =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
      le_of_forall_pos_le_add fun η hη => ?_⟩
  have hd : 0 < η / (C + 1) := by positivity
  refine (norm_le_of_forall_coe (C := C * (ρ + η / (C + 1))) (by positivity) fun u => ?_).trans ?_
  · rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hB, hB', sub_apply, endTerm_coe,
      endTerm_coe, ← Completion.coe_sub, Completion.norm_coe, sub_sub_sub_cancel_left,
      norm_sub_rev]
    exact hCle (hA t) (hA' t) _ (by positivity)
      (fun a x => (hn t a x).trans (le_add_of_nonneg_right hd.le)) u
  · rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)

variable (P π) in
omit [ConnectedSpace M] in
/-- Injective Hessians give ends with gaps. -/
theorem exists_isEndGap_endTerm {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) :
    ∃ μ, IsEndGap toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      (endTerm P π hc) μ := by
  obtain ⟨μ, -, hg⟩ :=
    exists_isEndGap_hessian isConnection_trivial hc hinj (endTerm_coe (P := P) (π := π) hc)
  exact ⟨μ, hg⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The linearised operator in the fields of a path. -/
theorem linearizedOperator_eq_endTerm (hA : ∀ t, IsConnection (A t)) (u : smoothPaths M) (t : ℝ) :
    linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
      toPair ((extendedHessianEnd isConnection_trivial - hessianEnd P π (hA t) :
          Module.End ℝ (PairFields e)) (smoothField e u t) -
        extendedHessianEnd isConnection_trivial (smoothField e u t)) := by
  simp [linearizedOperator, toPair_hessianEnd, sub_eq_add_neg]

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Y}
  {R : (ℝ →ᵇ Completion (PairFields e)) × Y →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}

/-- The fields of a kernel section solve the homogeneous equation. -/
theorem isWeak_boundedFields_of_kernel (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hB : ∀ t, B t = endTerm P π (h.1 t)) {u : sectionsSubmodule e}
    (hu : linearizedOperator P π A u = 0) :
    IsWeak toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) B
      (0 : ℝ →ᵇ Completion (PairFields e)) (boundedFields isConnection_trivial u) := by
  obtain ⟨B', hB', hK, -⟩ := exists_endTermPath (P := P) (π := π) h hα hβ
  obtain rfl : B' = B := DFunLike.ext _ _ fun t => (hB' t).trans (hB t).symm
  simpa using hK.isWeak_boundedFields isConnection_trivial
    (linearizedOperator_eq_endTerm h.1) (u := u) (f := 0) hu

/-- **The operator from a bordered equation**: the bordered kernel is the fields of decaying
sections in the kernel, all of the kernel decays, and the operator is onto. -/
theorem exists_kernelMap_of_bordered (h : IsEndPath e α β A) {hα : IsConnection α}
    {hβ : IsConnection β} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (v : ℝ →ᵇ Completion (PairFields e)), (IsWeak toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 v ∧ Q v = w.2) ↔ v = R w) :
    (∃ K : Y →ₗ[ℝ] sectionsSubmodule e, ∀ y,
      boundedFields isConnection_trivial (K y) = R (0, y) ∧
        linearizedOperator P π A (K y) = 0) ∧
    (∀ u ∈ orientationSubmodule e, linearizedOperator P π A u = 0 → u ∈ sections e) ∧
    ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      linearizedOperator P π A u = f := by
  obtain ⟨B', hB', hK, κ, hκ, C, hp, hm⟩ := exists_endTermPath (P := P) (π := π) h hα hβ
  obtain rfl : B' = B := DFunLike.ext _ _ fun t => (hB' t).trans (hB t).symm
  obtain ⟨μp, hgp⟩ := exists_isEndGap_endTerm P π hβ hinjβ
  obtain ⟨μm, hgm⟩ := exists_isEndGap_endTerm P π hα hinjα
  have hD := linearizedOperator_eq_endTerm (P := P) (π := π) h.1
  refine ⟨?_, fun u hu h0 => ?_, fun f hf => ?_⟩
  · have hex : ∀ y, ∃ u : sectionsSubmodule e,
        boundedFields isConnection_trivial u = R (0, y) ∧ linearizedOperator P π A u = 0 := by
      intro y
      obtain ⟨u, hu, hDu⟩ := hK.exists_section_of_isWeak isConnection_trivial hD hκ hp hm hgp hgm
        0 (R (0, y)) (by simpa using ((hR (0, y) _).2 rfl).1)
      exact ⟨u, hu, hDu⟩
    choose k hk hk0 using hex
    have hinj := injective_boundedFields (e := e) (isConnection_trivial (M := M))
    exact ⟨{ toFun := k
             map_add' := fun y y' => hinj (by rw [map_add, hk, hk, hk, ← map_add]; simp)
             map_smul' := fun c y => hinj (by
               simp only [RingHom.id_apply]
               rw [map_smul, hk, hk, ← map_smul]
               simp) }, fun y => ⟨hk y, hk0 y⟩⟩
  all_goals
    have hMD := isMovingOperator_const (e := e) hD
    have hgm' := hgm
    rw [← movingHessian_const e (-0)] at hgm'
    have hF : ∀ a b, IsSmoothFamily fun _ : ℝ => fun x => e.transition e x a b := fun a b =>
      (contMDiff_transition e e a b).comp contMDiff_snd
  · exact hMD.mem_sections_of_eq_zero hF (a := 0) (fun _ _ => rfl) (fun _ _ => rfl) hK hκ hm
      hgm' hu h0
  · refine hMD.exists_eq_orientation hF (a := 0) (fun _ _ => rfl) (fun _ _ => rfl) hK hκ hp hm
      (by rwa [movingHessian_const]) hgm' (eq_top_iff.2 fun g _ => ?_) hf
    have := ((hR (g, 0) _).2 rfl).1
    rw [mem_pathRightHandSides]
    exact ⟨_, by rw [funext (movingHessian_const e)]; exact this⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **Two evaluations which separate a plane of kernel vectors frame** an operator which is onto
and has that plane as kernel. -/
theorem isPathFraming_two_of_det_ne_zero {L : ℝ → Pair M → Pair M}
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u)
    (honto : ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
      pathOperator L (fun _ => 0) u = f) {q : Fin 2 → PairPath M → ℝ}
    (hq : ∀ i, q i ∈ evalForms M) {u v : PairPath M} (hu : u ∈ orientationSubmodule e)
    (hv : v ∈ orientationSubmodule e) (hDu : pathOperator L (fun _ => 0) u = 0)
    (hDv : pathOperator L (fun _ => 0) v = 0)
    (hspan : ∀ w ∈ orientationSubmodule e, pathOperator L (fun _ => 0) w = 0 →
      ∃ r s : ℝ, w = r • u + s • v) (hdet : q 0 u * q 1 v - q 1 u * q 0 v ≠ 0) :
    IsPathFraming e L ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩ := by
  have hql : ∀ i, IsLinearMap ℝ fun w : orientationSubmodule e => q i (w : PairPath M) :=
    fun i => isLinearMap_evalForms _ (hq i)
  have hlc : ∀ (w w' : orientationSubmodule e) (r : ℝ) i, q i (w + r • (w' : PairPath M)) =
      q i (w : PairPath M) + r * q i (w' : PairPath M) := fun w w' r i => by
    have h1 := (hql i).map_add w (r • w')
    have h2 := (hql i).map_smul r w'
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul] at h1 h2
    rw [h1, h2]
  have hDl : ∀ (w w' : orientationSubmodule e) (r : ℝ),
      pathOperator L (fun _ => 0) ((w : PairPath M) + r • (w' : PairPath M)) =
        pathOperator L (fun _ => 0) w + r • pathOperator L (fun _ => 0) w' := fun w w' r => by
    have h1 := hlin.map_add w (r • w')
    rw [hlin.map_smul] at h1
    simpa using h1
  set d := q 0 u * q 1 v - q 1 u * q 0 v with hd
  refine ⟨Even.zero, fun j => j.elim0, hq, fun w hw w' hw' => funext fun i =>
      (hql i).map_add ⟨w, hw⟩ ⟨w', hw'⟩,
    fun c w hw => funext fun i => (hql i).map_smul c ⟨w, hw⟩, fun f hf y => ?_⟩
  obtain ⟨u₀, hu₀, hDu₀⟩ := honto f hf
  set z : Fin 2 → ℝ := fun i => y i - q i u₀
  set r := (z 0 * q 1 v - z 1 * q 0 v) / d with hr
  set s := (q 0 u * z 1 - q 1 u * z 0) / d with hs
  set w₁ : orientationSubmodule e := ⟨u₀, hu₀⟩ + r • ⟨u, hu⟩
  set w : orientationSubmodule e := w₁ + s • ⟨v, hv⟩
  have hw : (w : PairPath M) = u₀ + r • u + s • v := rfl
  have hDw : pathOperator L (fun _ => 0) w = f := by
    rw [hw, show u₀ + r • u + s • v = (w₁ : PairPath M) + s • v from rfl, hDl w₁ ⟨v, hv⟩,
      show (w₁ : PairPath M) = u₀ + r • u from rfl, hDl ⟨u₀, hu₀⟩ ⟨u, hu⟩, hDu₀, hDu, hDv]
    simp
  have hQw : ∀ i, q i w = y i := fun i => by
    rw [hw, show u₀ + r • u + s • v = (w₁ : PairPath M) + s • v from rfl, hlc w₁ ⟨v, hv⟩,
      show (w₁ : PairPath M) = u₀ + r • u from rfl, hlc ⟨u₀, hu₀⟩ ⟨u, hu⟩]
    fin_cases i <;> simp only [r, s, z, Fin.zero_eta, Fin.mk_one] <;> field_simp <;> rw [hd] <;>
      ring
  refine ⟨((w : PairPath M), 0), ⟨w.2, Prod.ext (by simp [Border.extend, hDw])
    (funext fun i => by
      show q i w + Matrix.mulVec 0 (0 : Fin 0 → ℝ) i = y i
      simp [hQw])⟩, fun x ⟨hx, hxe⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxe
  simp only [Border.extend, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  have hQx : ∀ i, q i x.1 = y i := fun i => by
    have h3 : q i x.1 + Matrix.mulVec (0 : Matrix (Fin 2) (Fin 0) ℝ) x.2 i = y i := congrFun h2 i
    simpa using h3
  have hxd : x.1 - (w : PairPath M) = x.1 + (-1 : ℝ) • (w : PairPath M) := by
    rw [neg_one_smul, sub_eq_add_neg]
  obtain ⟨a, b, hab⟩ := hspan (x.1 - w) (Submodule.sub_mem _ hx w.2) (by
    rw [hxd, hDl ⟨x.1, hx⟩ w, h1, hDw]; simp)
  have hz : ∀ i, a * q i u + b * q i v = 0 := fun i => by
    have h3 := congrArg (q i) hab
    have h4 : q i (a • u + b • v) = q i (a • u) + b * q i v := hlc (a • ⟨u, hu⟩) ⟨v, hv⟩ b i
    have h5 : q i (a • u) = a * q i u := (hql i).map_smul a ⟨u, hu⟩
    rw [hxd, hlc ⟨x.1, hx⟩ w, h4, h5, hQx, hQw] at h3
    linarith
  have ha : a = 0 := mul_right_cancel₀ hdet
    (by linear_combination q 1 v * hz 0 - q 0 v * hz 1)
  have hb : b = 0 := mul_right_cancel₀ hdet
    (by linear_combination q 0 u * hz 1 - q 1 u * hz 0)
  refine Prod.ext (sub_eq_zero.1 ?_) (Subsingleton.elim _ _)
  rw [hab, ha, hb]
  simp

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The ends of a path are as near to a point as the path is. -/
theorem norm_ends_sub_le {c : Form M} {ρ : ℝ} (h : IsEndPath e α β A)
    (hρ : ∀ t i x, ‖A t i x - c i x‖ ≤ ρ) :
    (∀ i x, ‖α i x - c i x‖ ≤ ρ) ∧ ∀ i x, ‖β i x - c i x‖ ≤ ρ := by
  constructor <;> refine fun i x => le_of_forall_pos_le_add fun η hη => ?_
  · obtain ⟨t, ht⟩ := (eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop h.2.2.1 hη).exists
    have h3 := norm_sub_le_norm_sub_add_norm_sub (α i x) (A t i x) (c i x)
    rw [norm_sub_rev (α i x) (A t i x)] at h3
    linarith [ht i x, hρ t i x]
  · obtain ⟨t, ht⟩ := (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop h.2.2.2 hη).exists
    have h3 := norm_sub_le_norm_sub_add_norm_sub (β i x) (A t i x) (c i x)
    rw [norm_sub_rev (β i x) (A t i x)] at h3
    linarith [ht i x, hρ t i x]

variable (P π) in
omit [ConnectedSpace M] in
/-- **The constant equation at a point with injective Hessian** is uniquely solvable, bordered by
no functional. -/
theorem exists_borderedInverse_endTerm {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ w (v : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
          (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
          (BoundedContinuousFunction.const ℝ (endTerm P π hc)) w.1 v ∧
        (0 : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Fin 0 → ℝ) v = w.2) ↔ v = R w := by
  obtain ⟨μ, hg⟩ := exists_isEndGap_endTerm P π hc hinj
  obtain ⟨G, hG⟩ := hg.exists_end 0 (by simpa using hg.pos)
  rw [zero_smul, add_zero] at hG
  refine ⟨G ∘L ContinuousLinearMap.fst ℝ _ _, fun w v => ⟨fun h => sub_eq_zero.1 ?_, ?_⟩⟩
  · refine hG.eq_zero (v - G w.1) ?_
    show IsWeakPath _ _ _ _ _
    have hsub := IsWeakPath.sub h.1 (hG.isWeak w.1)
    rw [sub_self] at hsub
    exact hsub
  · rintro rfl
    exact ⟨hG.isWeak w.1, Subsingleton.elim _ _⟩

variable (P π) in
omit [ConnectedSpace M] in
/-- The term of a path in a small uniform ball at a point is near the term of the point. -/
theorem exists_radius_norm_endTerm_sub {c : Form M} (hc : IsConnection c) {r : ℝ} (hr : 0 ≤ r) :
    ∃ η > 0, ∀ {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
      {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      (∀ t, B t = endTerm P π (hA t)) → (∀ t i x, ‖A t i x - c i x‖ ≤ η) →
      ‖B - BoundedContinuousFunction.const ℝ (endTerm P π hc)‖ * r ≤ 1 / 2 := by
  obtain ⟨C, hC, hCle⟩ := exists_norm_endTermPath_sub_le P π
  refine ⟨1 / (2 * (C + 1) * (r + 1)), by positivity, fun {A} hA {B} hB hn => ?_⟩
  have h1 := hCle (A := fun _ => c) (A' := A) (fun _ => hc) hA
    (B := BoundedContinuousFunction.const ℝ (endTerm P π hc)) (fun _ => rfl) hB (by positivity) hn
  refine (mul_le_mul h1 (le_add_of_nonneg_right zero_le_one) hr (by positivity)).trans ?_
  field_simp
  linarith

omit [ConnectedSpace M] in
/-- **A Hessian near an equation with a bound has no kernel.** -/
theorem injective_hessianEnd_of_bordered {p : Form M} (hp : IsConnection p)
    {R' : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Fin 0 → ℝ}
    (hR : ∀ w (v : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B w.1 v ∧ Q' v = w.2) ↔ v = R' w)
    (hsmall : ‖BoundedContinuousFunction.const ℝ (endTerm P π hp) - B‖ * ‖R'‖ ≤ 1 / 2) :
    Function.Injective (hessianEnd P π hp) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  set v : ℝ →ᵇ Completion (PairFields e) :=
    BoundedContinuousFunction.const ℝ (u : Completion (PairFields e))
  have hv : IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      (BoundedContinuousFunction.const ℝ (endTerm P π hp)) (0 : ℝ →ᵇ _) v := fun φ t => by
    simp only [v, BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply, inner_zero_left, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, inner_neg_right, endTerm_coe, Completion.inner_coe, hu, sub_zero,
      isSymmetric_extendedHessianEnd (isConnection_trivial (M := M)) u φ]
    exact (hasDerivAt_const t _).congr_deriv (by ring)
  have h0 := norm_le_of_bordered_near hR hsmall hv
  rw [norm_zero, Subsingleton.elim (Q' v) 0, norm_zero, max_self, mul_zero] at h0
  have h1 := DFunLike.congr_fun (norm_le_zero_iff.1 h0) 0
  exact Completion.coe_injective _ (by simpa [v] using h1)

variable (P π) in
omit [ConnectedSpace M] in
/-- **Near a point with injective Hessian** the nearby equations are uniquely solvable and the
Hessians stay injective. -/
theorem exists_radius_endTerm {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) :
    ∃ η > 0, (∀ {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
        {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
        (∀ t, B t = endTerm P π (hA t)) → (∀ t i x, ‖A t i x - c i x‖ ≤ η) →
        ∃ R : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ]
            (ℝ →ᵇ Completion (PairFields e)),
          ∀ w (v : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion (fun _ =>
              -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
              B w.1 v ∧ (0 : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Fin 0 → ℝ) v = w.2) ↔
            v = R w) ∧
      ∀ {p : Form M} (hp : IsConnection p), (∀ i x, ‖p i x - c i x‖ ≤ η) →
        Function.Injective (hessianEnd P π hp) := by
  obtain ⟨R₀, hR₀⟩ := exists_borderedInverse_endTerm P π hc hinj
  obtain ⟨η, hη, hsmall⟩ := exists_radius_norm_endTerm_sub P π hc (norm_nonneg R₀)
  exact ⟨η, hη, fun hA _ hB hn => exists_borderedInverse_near hR₀ (hsmall hA hB hn),
    fun {p} hp hpn => injective_hessianEnd_of_bordered hp hR₀
      (hsmall (fun _ => hp) (fun _ => rfl) fun _ => hpn)⟩

/-- **Paths near a point with injective Hessian have framings without unknowns and
equations.** -/
theorem exists_radius_framing_levelZero (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) :
    ∃ η > 0, ∀ p q A, IsConnection p → IsConnection q → IsEndPath e p q A →
      (∀ t i x, ‖A t i x - β i x‖ ≤ η) →
        ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) b := by
  obtain ⟨η, hη, hnear, hinj'⟩ := exists_radius_endTerm P π hβ hinj
  refine ⟨η, hη, fun p q A hp hq hA hn => ?_⟩
  obtain ⟨B, hB, -⟩ := exists_endTermPath (P := P) (π := π) hA hp hq
  obtain ⟨R, hR⟩ := hnear hA.1 hB hn
  have hends := norm_ends_sub_le hA hn
  obtain ⟨-, hker, honto⟩ :=
    exists_kernelMap_of_bordered hA (hinj' hp hends.1) (hinj' hq hends.2) hB hR
  refine ⟨(⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border (PairPath M) (PairPath M)), rfl, rfl,
    Even.zero, isFraming_of_level_zero rfl rfl fun f hf => ?_⟩
  obtain ⟨u, hu, hDu⟩ := honto f hf
  rw [pathOperator_hessian_zero]
  refine ⟨u, ⟨hu, hDu⟩, fun v ⟨hv, hDv⟩ => sub_eq_zero.1 ?_⟩
  have h0 : linearizedOperator P π A (v - u) = 0 := by
    have h := (isLinearMap_linearizedOperator (P := P) (π := π) hA.1
      orientationSubmodule_le_smoothPaths).map_sub ⟨v, hv⟩ ⟨u, hu⟩
    simp only [Submodule.coe_sub] at h
    rw [h, hDv, hDu, sub_self]
  set d : sectionsSubmodule e := ⟨v - u, (Set.ext_iff.1 coe_sectionsSubmodule _).2
    (hker _ (Submodule.sub_mem _ hv hu) h0)⟩
  have hd : d = 0 := injective_boundedFields isConnection_trivial (by
    rw [map_zero, (hR (0, 0) _).1
      ⟨isWeak_boundedFields_of_kernel hA hp hq hB (u := d) h0, Subsingleton.elim _ _⟩]
    exact map_zero R)
  exact congrArg Subtype.val hd

end FarTopology.InstantonClosed

end
