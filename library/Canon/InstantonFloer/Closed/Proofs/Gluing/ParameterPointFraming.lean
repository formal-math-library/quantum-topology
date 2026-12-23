/-
Borders of the parameter frame at transversely cut out solutions with one line of kernel.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator
import Canon.InstantonFloer.Closed.Proofs.Grading.ParameterValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterOrientation

/-!
# Borders of the parameter at solutions with one line of kernel

An operator with a column of the parameter which reaches every bounded right hand side is onto on
the sections of the orientations with the column, and its kernel there with the parameter consists
of decaying sections.  So where this kernel is one line every border of the parameter with one
equation that does not vanish on the line frames it, and one of the two directions of the line has
sign one.

## Main results

* `FarTopology.InstantonClosed.exists_isPathFraming_parameterBorder`: the framing.
* `FarTopology.InstantonClosed.exists_isParameterSign_one`: the direction of sign one.
* `FarTopology.InstantonClosed.exists_isParameterSign_one_twoGradient`: at a transversely cut out
  solution of two moving perturbations.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

section Column

variable (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ} (hκ : 0 < κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hgp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
  (hgm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
  {col : smoothPaths M} (hcol : (col : PairPath M) ∈ sections e)

include hF hFl hFr hD hK hκ hKm hgm hcol

/-- **The kernel with a decaying column** on the sections of the orientations consists of decaying
sections. -/
theorem mem_sections_of_add_column {u : PairPath M} (hu : u ∈ orientationSubmodule e) {τ : ℝ}
    (h0 : D u + τ • (col : PairPath M) = 0) : u ∈ sections e := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  obtain ⟨r, hr, h⟩ := mem_orientationSections_iff.1
    (coe_orientationSubmodule (e := e) ▸ (show u ∈ (orientationSubmodule e : Set _) from hu))
  obtain ⟨w, hw, -, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK
    (u := ⟨u, orientationSubmodule_le_smoothPaths hu⟩) (h 1 one_pos)
  obtain rfl : w = -(τ • col) := Subtype.ext (by
    rw [← hw]; exact eq_neg_of_add_eq_zero_left h0)
  obtain ⟨δ₀, hδ₀, hb⟩ := mem_sections_iff.1 ((Set.ext_iff.1 coe_sectionsSubmodule _).1
    (Submodule.neg_mem _ (Submodule.smul_mem _ τ ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hcol))))
  obtain ⟨δ, hδ, hle, hxδ⟩ := exists_sections_decay_path_of_decay hAm B.continuous hKm hκ hgm
    hweak hδ₀ (coe_pathPairFields_mem_weightedBounded hF hFl hFr (u := -(τ • col)) hb) hr
    fun η hη => coe_pathPairFields_mem_weightedBounded hF hFl hFr (h η hη)
  obtain ⟨v, hv, -, hvx⟩ := hD.exists_weightedSolution hF hFl hFr hAs hAj
    (exists_eigenScale_movingHessian F) hK (g := -(τ • col))
    (isBddPairPath_exp_smul_of_le (a := -δ₀) (b := δ₀) (a' := -δ) (b' := δ) (neg_le_neg hle) hle
      hb) hxδ hweak
  have hvu : v = ⟨u, orientationSubmodule_le_smoothPaths hu⟩ :=
    injective_pathPairFields (e := e) (F := F)
      (funext fun t => Completion.coe_injective _ (hvx t))
  exact mem_sections_iff.2 ⟨δ, hδ, by rwa [hvu] at hv⟩

variable {cb : ℝ →ᵇ Completion (PairFields e)}
  (hcb : ∀ t, cb t = (pathPairFields e F col t : Completion (PairFields e)))
  (htop : pathRightHandSides toCompletion (movingHessian e F) B ⊔ ℝ ∙ cb = ⊤)

include hKp hgp hcb htop

/-- **Onto with the column** on the sections of the orientations. -/
theorem exists_add_column_eq {f : PairPath M} (hf : f ∈ orientationSubmodule e) :
    ∃ τ : ℝ, ∃ u ∈ orientationSubmodule e, D u + τ • (col : PairPath M) = f := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have hAp : ∀ t, a ≤ t → movingHessian e F t = movingHessian e F a := fun t ht => by
    rw [movingHessian, movingHessian, hFr t ht]
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  have hsm := orientationSubmodule_le_smoothPaths (e := e)
  have hcE : (col : PairPath M) ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  have hmem : ∀ τ : ℝ, f - τ • (col : PairPath M) ∈ orientationSubmodule e := fun τ =>
    Submodule.sub_mem _ hf (Submodule.smul_mem _ τ hcE)
  have heq : ∀ (τ : ℝ) t, (pathPairFields e F ⟨f, hsm hf⟩ t : Completion (PairFields e)) -
      τ • cb t = (pathPairFields e F ⟨_, hsm (hmem τ)⟩ t : Completion (PairFields e)) :=
    fun τ t => by
      rw [hcb, show (⟨_, hsm (hmem τ)⟩ : smoothPaths M) = ⟨f, hsm hf⟩ - τ • col from rfl,
        map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Completion.coe_sub, Completion.coe_smul]
  obtain ⟨τ, x, hw, r, hr, hx⟩ := exists_orientation_solution_column hAp hAm B.continuous hKp hKm
    hκ hgp hgm (f := fun t => (pathPairFields e F ⟨f, hsm hf⟩ t : Completion (PairFields e)))
    (cb := cb) (fun G => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top : G ∈ _)
      obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hz
      obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hy
      exact ⟨τ, v, by rwa [add_sub_cancel_right]⟩)
    fun τ => by
      obtain ⟨ρ, hρ, hb⟩ := mem_orientationSections_iff.1 (coe_orientationSubmodule (e := e) ▸
        (show f - τ • (col : PairPath M) ∈ (orientationSubmodule e : Set _) from hmem τ))
      exact ⟨ρ, hρ, fun η hη => by
        simpa only [heq] using coe_pathPairFields_mem_weightedBounded hF hFl hFr
          (u := ⟨_, hsm (hmem τ)⟩) (hb η hη)⟩
  obtain ⟨u, hDu, -⟩ := hD.exists_orientation_eq hF hFl hFr hAs hAj
    (exists_eigenScale_movingHessian F) hK ⟨_, hmem τ⟩ hr hx (by simpa only [heq] using hw)
  exact ⟨τ, u, u.2, by rw [hDu]; exact sub_add_cancel _ _⟩

/-- **Borders of the parameter frame** where the kernel with the parameter is one line: every
equation which does not vanish on the line. -/
theorem isPathFraming_parameterBorder {L : ℝ → Pair M → Pair M}
    (hL : pathOperator L (fun _ => 0) = D) {Q : PairPath M → Fin 1 → ℝ}
    (hQ : (fun u => Q u 0) ∈ evalForms M) {m : Fin 1 → ℝ} {τ₀ : ℝ} {v₀ : PairPath M}
    (hv₀ : v₀ ∈ sections e) (h0 : D v₀ + τ₀ • (col : PairPath M) = 0)
    (hline : ∀ τ, ∀ u ∈ sections e, D u + τ • (col : PairPath M) = 0 →
      ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v₀)
    (hne : Q v₀ 0 + m 0 * τ₀ ≠ 0) :
    IsPathFraming e L (parameterBorder col Q m) := by
  have hlin := hD.isLinearMap (orientationSubmodule_le_smoothPaths (e := e))
  have hv : v₀ ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  have hcE : (col : PairPath M) ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  have hQl := isLinearMap_evalForms (orientationSubmodule e) hQ
  have hQadd : ∀ u ∈ orientationSubmodule e, ∀ w ∈ orientationSubmodule e,
      Q (u + w) 0 = Q u 0 + Q w 0 := fun u hu w hw => hQl.map_add ⟨u, hu⟩ ⟨w, hw⟩
  have hQsmul : ∀ (r : ℝ), ∀ u ∈ orientationSubmodule e, Q (r • u) 0 = r * Q u 0 :=
    fun r u hu => hQl.map_smul r ⟨u, hu⟩
  refine ⟨even_two, ?_⟩
  rw [hL]
  show Border.IsFraming (⟨2, 2, ![0, (col : PairPath M)], fun u => Fin.cons 0 (Q u),
    Matrix.of (Fin.cons ![1, 0] fun i => ![0, m i])⟩ : Border (PairPath M) (PairPath M)) D
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)
  refine ⟨Fin.forall_fin_two.2 ⟨(orientationSubmodule e).zero_mem, hcE⟩,
    Fin.forall_fin_two.2
      ⟨⟨(0, Classical.arbitrary M), 0, funext fun u => show (0 : ℝ) = _ by simp⟩, hQ⟩,
    fun u hu w hw => funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
    fun r u hu => funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), fun f hf y => ?_⟩
  · show (0 : ℝ) = 0 + 0
    rw [add_zero]
  · exact hQadd u hu w hw
  · show (0 : ℝ) = r * 0
    rw [mul_zero]
  · exact hQsmul r u hu
  obtain ⟨τ₁, u₁, hu₁, hf₁⟩ := exists_add_column_eq hF hFl hFr hD hK hκ hKp hKm hgp hgm hcol hcb
    htop hf
  have hz : ∀ s : ℝ, D (s • v₀) + (s * τ₀) • (col : PairPath M) = 0 := fun s => by
    rw [show D (s • v₀) = s • D v₀ from hlin.map_smul s ⟨v₀, hv⟩, mul_smul, ← smul_add, h0,
      smul_zero]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Q u₁ 0 + m 0 * τ₁ + s * (Q v₀ 0 + m 0 * τ₀) = y 1 :=
    ⟨(y 1 - (Q u₁ 0 + m 0 * τ₁)) / (Q v₀ 0 + m 0 * τ₀), by rw [div_mul_cancel₀ _ hne]; ring⟩
  have hu : u₁ + s • v₀ ∈ orientationSubmodule e :=
    Submodule.add_mem _ hu₁ (Submodule.smul_mem _ s hv)
  refine ⟨(u₁ + s • v₀, ![y 0, τ₁ + s * τ₀]), ⟨hu, ?_⟩, ?_⟩
  · refine (extend_parameterBorder_apply D col Q m _ _).trans
      (Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)))
    · show D (u₁ + s • v₀) + (τ₁ + s * τ₀) • (col : PairPath M) = f
      rw [show D (u₁ + s • v₀) = D u₁ + D (s • v₀) from
        hlin.map_add ⟨u₁, hu₁⟩ ⟨_, Submodule.smul_mem _ s hv⟩, add_smul, add_add_add_comm, hf₁,
        hz, add_zero]
    · show Q (u₁ + s • v₀) 0 + m 0 * (τ₁ + s * τ₀) = y 1
      rw [hQadd u₁ hu₁ _ (Submodule.smul_mem _ s hv), hQsmul s v₀ hv, ← hs]
      ring
  rintro ⟨w, p⟩ ⟨hw, hwe⟩
  have hwe' := (extend_parameterBorder_apply D col Q m w p).symm.trans hwe
  have hDw : D w + p 1 • (col : PairPath M) = f := congrArg Prod.fst hwe'
  have hp0 : p 0 = y 0 := congrFun (congrArg Prod.snd hwe') 0
  have hp1 : Q w 0 + m 0 * p 1 = y 1 := congrFun (congrArg Prod.snd hwe') 1
  have hd : w - u₁ ∈ orientationSubmodule e := Submodule.sub_mem _ hw hu₁
  have hd0 : D (w - u₁) + (p 1 - τ₁) • (col : PairPath M) = 0 := by
    rw [show D (w - u₁) = D w - D u₁ from hlin.map_sub ⟨w, hw⟩ ⟨u₁, hu₁⟩, sub_smul,
      sub_add_sub_comm, hDw, hf₁, sub_self]
  obtain ⟨r, hr₁, hr₂⟩ := hline _ _
    (mem_sections_of_add_column hF hFl hFr hD hK hκ hKm hgm hcol hd hd0) hd0
  have hw' : w = u₁ + r • v₀ := by rw [← hr₂]; abel
  obtain rfl : r = s := by
    rw [hw', hQadd u₁ hu₁ _ (Submodule.smul_mem _ r hv), hQsmul r v₀ hv,
      show p 1 = τ₁ + r * τ₀ by linarith] at hp1
    exact mul_right_cancel₀ hne (by linarith)
  exact Prod.ext hw' (funext (Fin.forall_fin_two.2
    ⟨hp0, show p 1 = τ₁ + r * τ₀ by linarith⟩))

/-- **A border of the parameter frames and is positive on a vector of the line.** -/
theorem exists_isPathFraming_parameterBorder {L : ℝ → Pair M → Pair M}
    (hL : pathOperator L (fun _ => 0) = D) {τ₀ : ℝ} {v₀ : PairPath M} (hv₀ : v₀ ∈ sections e)
    (hne : τ₀ ≠ 0 ∨ v₀ ≠ 0) (h0 : D v₀ + τ₀ • (col : PairPath M) = 0)
    (hline : ∀ τ, ∀ u ∈ sections e, D u + τ • (col : PairPath M) = 0 →
      ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v₀) :
    ∃ (Q : PairPath M → Fin 1 → ℝ) (m : Fin 1 → ℝ),
      IsPathFraming e L (parameterBorder col Q m) ∧ 0 < Q v₀ 0 + m 0 * τ₀ := by
  obtain ⟨Q, m, hQ, hpos⟩ : ∃ (Q : PairPath M → Fin 1 → ℝ) (m : Fin 1 → ℝ),
      (fun u => Q u 0) ∈ evalForms M ∧ 0 < Q v₀ 0 + m 0 * τ₀ := by
    by_cases hv : v₀ = 0
    · refine ⟨fun _ _ => 0, fun _ => τ₀, ⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩,
        ?_⟩
      simpa using mul_self_pos.2 (hne.resolve_right (not_not.2 hv))
    · obtain ⟨q, hq, hqv⟩ := exists_evalForms_pos hv
      exact ⟨fun u _ => q u, fun _ => 0, hq, by simpa using hqv⟩
  exact ⟨Q, m, isPathFraming_parameterBorder hF hFl hFr hD hK hκ hKp hKm hgp hgm hcol hcb htop hL
    hQ hv₀ h0 hline hpos.ne', hpos⟩

/-- **One direction of the line has sign one.** -/
theorem exists_isParameterSign_one {L : ℝ → Pair M → Pair M}
    (hL : pathOperator L (fun _ => 0) = D) {fα fβ : Border (PairPath M) (PairPath M)}
    (hsw : IsSwitchable e L fα fβ) {τ₀ : ℝ} {v₀ : PairPath M} (hv₀ : v₀ ∈ sections e)
    (hne : τ₀ ≠ 0 ∨ v₀ ≠ 0) (h0 : D v₀ + τ₀ • (col : PairPath M) = 0)
    (hline : ∀ τ, ∀ u ∈ sections e, D u + τ • (col : PairPath M) = 0 →
      ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v₀) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ IsParameterSign e L col fα fβ (r * τ₀) (r • v₀) 1 := by
  obtain ⟨Q, m, hb, hpos⟩ := exists_isPathFraming_parameterBorder hF hFl hFr hD hK hκ hKp hKm hgp
    hgm hcol hcb htop hL hv₀ hne h0 hline
  obtain ⟨s, hsu, hs⟩ := hsw.exists_isPathSign hb
  rcases Int.isUnit_iff.1 hsu with rfl | rfl
  · exact ⟨1, .inl rfl, Q, m, hb, by simpa using hpos, by simpa using hs⟩
  have hlin := hD.isLinearMap (orientationSubmodule_le_smoothPaths (e := e))
  have hv : v₀ ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  have hv' : -v₀ ∈ sections e :=
    (Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.neg_mem _
      ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hv₀))
  obtain ⟨Q', m', hb', hpos'⟩ := exists_isPathFraming_parameterBorder hF hFl hFr hD hK hκ hKp
    hKm hgp hgm hcol hcb htop hL (τ₀ := -τ₀) (v₀ := -v₀) hv'
    (by simpa only [ne_eq, neg_eq_zero] using hne)
    (by rw [show D (-v₀) = -D v₀ from hlin.map_neg ⟨v₀, hv⟩, neg_smul, ← neg_add, h0, neg_zero])
    fun τ u hu h => (hline τ u hu h).elim fun r hr => ⟨-r, by simp [hr.1], by simp [hr.2]⟩
  obtain ⟨s', -, hs'⟩ := hsw.exists_isPathSign hb'
  have h1 : IsParameterSign e L col fα fβ (-1 * τ₀) ((-1 : ℝ) • v₀) s' :=
    ⟨Q', m', hb', by simpa [neg_one_smul] using hpos', hs'⟩
  have h := IsParameterSign.eq_sign_mul ⟨Q, m, hb, hpos, hs⟩ h1 hsw hv (by rw [hL]; exact h0)
  rw [sign_neg (by norm_num : (-1 : ℝ) < 0)] at h
  exact ⟨-1, .inr rfl, by simpa [h] using h1⟩

end Column

section TwoGradients

variable {P : PerturbationFamily e} {π : P.Element} {e' : OrientedFrame o}
  {P' : PerturbationFamily e'}

/-- **At a transversely cut out solution of two moving perturbations with one line of kernel with
the parameter one direction of the line has sign one.** -/
theorem exists_isParameterSign_one_twoGradient
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) {η : ℝ → P.Element} {η' : ℝ → P'.Element}
    {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hηπ : ∀ t, a < |t| → η t = π) (hη0 : ∀ t, a < |t| → η' t = 0)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    {A : ℝ → Form M} (hA : IsPathSolution e F G α β A) {col : PairPath M} (hcol : col ∈ sections e)
    (honto : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (pathLinearization e F G A u t + τ • col t).2 = (w t).2)
    {fα fβ : Border (PairPath M) (PairPath M)}
    (hsw : IsSwitchable e (fun t => pathOperatorAt e F G t (A t)) fα fβ) {τ₀ : ℝ} {v₀ : PairPath M}
    (hv₀ : v₀ ∈ sections e) (hne : τ₀ ≠ 0 ∨ v₀ ≠ 0)
    (h0 : pathLinearization e F G A v₀ + τ₀ • col = 0)
    (hline : ∀ τ, ∀ u ∈ sections e, pathLinearization e F G A u + τ • col = 0 →
      ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v₀) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      IsParameterSign e (fun t => pathOperatorAt e F G t (A t)) col fα fβ (r * τ₀) (r • v₀) 1 := by
  obtain ⟨K, B, C, κ, hκ, hB, hKm, hKp, -, -, hD, K', B', hK', hadj⟩ :=
    exists_twoGradientTerm_operator hG hF ha hFe hη hη' hηπ hη0 hA hα.1.1 hβ.1.1
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (le_abs.2 (Or.inr (le_neg.1 ht))), hFe (-a) (by rw [abs_neg]; exact le_abs_self a)]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hgap : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      ∀ t, a ≤ |t| → ∃ μ, IsEndGap toCompletion (movingHessian e F t) (endTerm P π hc) μ :=
    fun hc h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hc
      (injective_hessianEnd_of_isNondegenerate hc h.2 (hnd _ h.1 h.2))
      (endTerm_coe (P := P) (π := π) hc)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-a) (by rw [abs_neg, abs_of_nonneg ha])
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
  have hsym : ∀ {c : Form M} (hc : IsConnection c) p q,
      ⟪endTerm P π hc p, q⟫ = ⟪p, endTerm P π hc q⟫ := fun hc p q => by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_endTerm hc]
  obtain ⟨cb, hcb⟩ := exists_boundedPath_fields hF hl hr
    (u := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol
  have htop := pathRightHandSides_sup_column_eq_top hF ha hl hr hκ hgp hgm hB hKp hKm
    (col := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcb hM (hasChainRule_twoGradient hG F)
    (fun g hg t X hX => twoGradient_gaugeTransform hG hg t hX) hA hD hK' hadj (hsym hβ.1.1)
    (hsym hα.1.1) honto
  exact exists_isParameterSign_one hF hl hr hD hB hκ hKp hKm hgp hgm
    (col := ⟨col, ⟨⟨hcol.1, hcol.2.1⟩, hcol.2.2.1⟩⟩) hcol hcb htop
    (pathOperator_pathOperatorAt_zero F G A) hsw hv₀ hne h0 hline

end TwoGradients

end FarTopology.InstantonClosed

end
