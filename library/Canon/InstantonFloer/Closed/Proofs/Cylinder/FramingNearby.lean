/-
On the sections of the orientations framings stay framings nearby.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.ContinuousFraming
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionModel
import Canon.InstantonFloer.Closed.Proofs.Cylinder.OrientationFredholm

/-!
# Nearby framings on the sections of the orientations

The sections of the orientations decay at some rate late, and an operator whose late end is in a
gap `(0, 2 γ)` may have a kernel at the end, so no single weight gives them.  The right hand sides
of a border decay at a common rate `b` and on the sections of that rate the operators have one
weight.  There framings stay framings nearby.  Where two operators of a family differ by terms
which gain a rate late, a solution for the nearby one is that of the first less one of rate `b`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isFraming_of_sub_mem`: framings from a smaller space.
* `FarTopology.InstantonClosed.Cylinder.mem_weightedBounded_of_gap`: the weights of a gap.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.eventually_isFraming_orientation`: framings
  stay framings.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Algebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {D D' : U → U} {U₀ W : Submodule ℝ U}
  {Q₀ : Set (U → ℝ)} {g : Border U U}

/-- A framing frames on a smaller space which holds the vectors and gains solutions. -/
theorem isFraming_restrict (hle : W ≤ U₀) (hψ : ∀ j, g.ψ j ∈ W)
    (hgain : ∀ u ∈ U₀, D u ∈ W → u ∈ W) (hg : g.IsFraming D U₀ U₀ Q₀) :
    g.IsFraming D W W Q₀ := by
  refine ⟨hψ, hg.2.1, fun u hu v hv => hg.2.2.1 u (hle hu) v (hle hv),
    fun c u hu => hg.2.2.2.1 c u (hle hu), fun f hf y => ?_⟩
  obtain ⟨⟨u, c⟩, ⟨hu, hux⟩, huniq⟩ := hg.2.2.2.2 f (hle hf) y
  refine ⟨(u, c), ⟨hgain u hu ?_, hux⟩, fun x hx => huniq x ⟨hle hx.1, hx.2⟩⟩
  rw [show D u = f - ∑ j, c j • g.ψ j from eq_sub_iff_add_eq.2 (congrArg Prod.fst hux)]
  exact W.sub_mem hf (W.sum_mem fun j _ => W.smul_mem _ (hψ j))

/-- **Framings from a smaller space.**  A border which frames `D` on a space and `D'` on a smaller
one frames `D'` on the space, where the two differ by values in the smaller one and it gains the
solutions of `D'`. -/
theorem isFraming_of_sub_mem (hlin : IsLinearMap ℝ fun u : U₀ => D' u) (hle : W ≤ U₀)
    (hψ : ∀ j, g.ψ j ∈ W) (hdiff : ∀ u ∈ U₀, D' u - D u ∈ W)
    (hgain : ∀ u ∈ U₀, D' u ∈ W → u ∈ W) (hg : g.IsFraming D U₀ U₀ Q₀)
    (hg' : g.IsFraming D' W W Q₀) : g.IsFraming D' U₀ U₀ Q₀ := by
  have hQ : ∀ u ∈ U₀, ∀ v ∈ U₀, g.Q (u - v) = g.Q u - g.Q v := fun u hu v hv => by
    rw [eq_sub_iff_add_eq, ← hg.2.2.1 _ (U₀.sub_mem hu hv) v hv, sub_add_cancel]
  have hD : ∀ u ∈ U₀, ∀ v ∈ U₀, D' (u - v) = D' u - D' v := fun u hu v hv =>
    hlin.map_sub ⟨u, hu⟩ ⟨v, hv⟩
  have hext : ∀ u ∈ U₀, ∀ v ∈ U₀, ∀ c d, Border.extend D' g.ψ g.Q g.M (u - v, c - d) =
      Border.extend D' g.ψ g.Q g.M (u, c) - Border.extend D' g.ψ g.Q g.M (v, d) := by
    intro u hu v hv c d
    refine Prod.ext ?_ ?_
    · simp only [Border.extend, Prod.fst_sub, hD u hu v hv, Pi.sub_apply, sub_smul,
        Finset.sum_sub_distrib]
      abel
    · simp only [Border.extend, Prod.snd_sub, hQ u hu v hv, Matrix.mulVec_sub]
      abel
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, fun f hf y => ?_⟩
  obtain ⟨⟨u₀, c₀⟩, ⟨hu₀, hx₀⟩, -⟩ := hg.2.2.2.2 f hf y
  obtain ⟨⟨u₁, c₁⟩, ⟨hu₁, hx₁⟩, huniq⟩ := hg'.2.2.2.2 _ (hdiff u₀ hu₀) 0
  have hx₀' : Border.extend D' g.ψ g.Q g.M (u₀, c₀) = (f, y) + (D' u₀ - D u₀, 0) := by
    rw [← hx₀]
    refine Prod.ext ?_ ?_
    · simp only [Border.extend, Prod.fst_add]
      abel
    · simp [Border.extend]
  refine ⟨(u₀ - u₁, c₀ - c₁), ⟨U₀.sub_mem hu₀ (hle hu₁), ?_⟩, ?_⟩
  · rw [hext u₀ hu₀ u₁ (hle hu₁), hx₀', hx₁, add_sub_cancel_right]
  rintro ⟨v, d⟩ ⟨hv, hxv⟩
  -- the difference to a further solution has the rate of the smaller space
  have hd : Border.extend D' g.ψ g.Q g.M (u₀ - v, c₀ - d) = (D' u₀ - D u₀, 0) := by
    rw [hext u₀ hu₀ v hv, hx₀', hxv, add_sub_cancel_left]
  have hmem : u₀ - v ∈ W := hgain _ (U₀.sub_mem hu₀ hv) <| by
    rw [show D' (u₀ - v) = (D' u₀ - D u₀) - ∑ j, (c₀ - d) j • g.ψ j from
      eq_sub_iff_add_eq.2 (congrArg Prod.fst hd)]
    exact W.sub_mem (hdiff u₀ hu₀) (W.sum_mem fun j _ => W.smul_mem _ (hψ j))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (huniq (u₀ - v, c₀ - d) ⟨hmem, hd⟩)
  dsimp only at h1 h2
  exact Prod.ext (by simp [← h1]) (by simp [← h2])

end Algebra

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

/-- **The weights of a gap beside zero.**  Where both ends have gaps `(0, 2 γ)`, a solution with
weights of the gaps has those of its right hand side. -/
theorem mem_weightedBounded_of_gap {B : ℝ → H →L[ℝ] H} {Bp Bm : H →L[ℝ] H}
    {γp γm κ K d s c r : ℝ} {f x : ℝ → H} (hκ : 0 < κ) (hB : Continuous B)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * Real.exp (κ * t))
    (hp : IsEndGap i A (Bp - γp • ContinuousLinearMap.id ℝ H) γp)
    (hm : IsEndGap i A (Bm - γm • ContinuousLinearMap.id ℝ H) γm)
    (hd : d ∈ Ioo 0 (2 * γm)) (hc : c ∈ Ioo 0 (2 * γm)) (hs : s ∈ Ioo 0 (2 * γp))
    (hr : r ∈ Ioo 0 (2 * γp)) (hw : IsWeak i A B f x)
    (hx : x ∈ weightedBounded (weightExponent d s))
    (hf : f ∈ weightedBounded (weightExponent c r)) :
    x ∈ weightedBounded (weightExponent c r) := by
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hx
  obtain ⟨hfc, ⟨Dm, hDm⟩, ⟨Dp, hDp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  have habs : ∀ {γ q : ℝ}, q ∈ Ioo 0 (2 * γ) → |q - γ| < γ := fun hq =>
    abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
  exact mem_weightedBounded_weightExponent_iff.2 ⟨hxc,
    exists_norm_le_exp_of_gap_atBot hm hκ hB hw hfc hxc (habs hd) (habs hc) hKm hCm hDm,
    exists_norm_le_exp_of_gap_atTop hp hκ hB hw hfc hxc (habs hs) (habs hr) hKp hCp hDp⟩

variable [CompleteSpace H] {B : ℝ → H →L[ℝ] H} {Bp Bm : H →L[ℝ] H} {γp γm κ K b : ℝ}
  (hκ : 0 < κ) (hB : Continuous B) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * Real.exp (κ * t))
  (hp : IsEndGap i A (Bp - γp • ContinuousLinearMap.id ℝ H) γp)
  (hm : IsEndGap i A (Bm - γm • ContinuousLinearMap.id ℝ H) γm) (hb : 0 < b) (hbγ : b ≤ γp)

include hκ hB hKp hKm hp hm hb hbγ in
/-- With a rate of the late gap and the middle of the early one the weighted range has complements
of finite dimension. -/
theorem exists_weightedComplement_of_gap (T₀ : Submodule ℝ (ℝ → H))
    (hT₀ : T₀ ≤ weightedBounded (weightExponent γm b)) :
    ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧ ∀ f ∈ T₀, ∃! c : Fin n → ℝ,
      f - ∑ j, c j • z j ∈ weightedRange i A B (weightExponent γm b) := by
  obtain ⟨Gp, hGp⟩ := (hp.shrink hb hbγ).exists_end 0 (by simpa using hb)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  exact exists_weightedComplement
    (fun t => ((contDiff_weightExponent γm b).differentiable (by simp) t).hasDerivAt)
    ((contDiff_weightExponent γm b).continuous_deriv (by simp))
    (tendsto_deriv_weightExponent_atTop γm b) (tendsto_deriv_weightExponent_atBot γm b) hB
    (tendsto_atTop_of_norm_sub_le hκ hKp) (tendsto_atBot_of_norm_sub_le hκ hKm) hGp hGm hT₀

omit [CompleteSpace H] in
include hκ hB hKp hKm hp hm hb hbγ in
/-- A solution in these weights has all the early weights of its right hand side. -/
theorem exists_forall_mem_weightedBounded_of_gap {f x : ℝ → H}
    (hf : ∀ j : Ioi (0 : ℝ), f ∈ weightedBounded (weightExponent j.1 b))
    (hx : x ∈ weightedBounded (weightExponent γm b)) (hw : IsWeak i A B f x) :
    ∃ _ : Unit, ∀ j : Ioi (0 : ℝ), x ∈ weightedBounded (weightExponent j.1 b) ∧
      ∃ k : Ioi (0 : ℝ), k.1 ≤ j.1 ∧ b ≤ b := by
  refine ⟨(), fun j => ⟨?_, j, le_rfl, le_rfl⟩⟩
  have hγ := hm.pos
  have hb2 : b ∈ Ioo 0 (2 * γp) := ⟨hb, by linarith [hp.pos]⟩
  have hc : min j.1 γm ∈ Ioo 0 (2 * γm) :=
    ⟨lt_min j.2 hγ, (min_le_right _ _).trans_lt (by linarith)⟩
  exact weightedBounded_weightExponent_mono (min_le_left _ _) le_rfl
    (mem_weightedBounded_of_gap hκ hB hKp hKm hp hm ⟨hγ, by linarith⟩ hc hb2 hb2 hw hx
      (hf ⟨_, hc.1⟩))

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A₀ : Form M}
  {hA₀ : IsConnection A₀}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The sections of the orientations of a rate late. -/
theorem exists_rateSubmodule {b : ℝ} (hb : 0 < b) : ∃ W : Submodule ℝ (PairPath M),
    W ≤ orientationSubmodule e ∧ ∀ u, u ∈ W ↔ ∃ _ : Unit, ∀ η : Ioi (0 : ℝ),
      IsBddPairPath e fun t => Real.exp (weightExponent η.1 b t) • u t := by
  refine ⟨⨅ η : Ioi (0 : ℝ), weightedPaths e η.1 b, fun u hu => ?_, fun u => ?_⟩
  · rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    exact ⟨b, hb, fun η hη => Submodule.mem_iInf _ |>.1 hu ⟨η, hη⟩⟩
  · exact (Submodule.mem_iInf _).trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

namespace IsZeroOrderPath

/-- A solution among the sections of the orientations of a right hand side of rate `b` has it. -/
theorem isBddPairPath_of_gap {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {γp γm κ C b : ℝ}
    {D : PairPath M → PairPath M}
    (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
      (Bp - γp • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γp)
    (hm : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
      (Bm - γm • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γm)
    (hb : b ∈ Ioo 0 (2 * γp)) {u : PairPath M} (hu : u ∈ orientationSubmodule e)
    (hDu : ∀ η, 0 < η → IsBddPairPath e fun t => Real.exp (weightExponent η b t) • D u t)
    (η : ℝ) (hη : 0 < η) :
    IsBddPairPath e fun t => Real.exp (weightExponent η b t) • u t := by
  have hγp := hp.pos
  have hγm := hm.pos
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at hu
  obtain ⟨ρ, hρ, hu⟩ := hu
  set η' := min η γm
  have hη' : η' ∈ Ioo 0 (2 * γm) :=
    ⟨lt_min hη hγm, (min_le_right _ _).trans_lt (by linarith)⟩
  set s := min ρ γp
  have hu' : IsBddPairPath e fun t => Real.exp (weightExponent γm s t) • u t :=
    isBddPairPath_exp_smul_of_le le_rfl (min_le_left _ _) (hu γm hγm)
  set us : smoothPaths M := ⟨u, mem_smoothPaths_of_exp_smul hu'⟩
  set f : smoothPaths M := ⟨D u, mem_smoothPaths_of_exp_smul (hDu η hη)⟩
  have hw := hK.isWeak_smoothField hA₀ hD (u := us) (f := f) hu' rfl
  have hx := mem_weightedBounded_of_gap hκ B.continuous hKp hKm hp hm (d := γm) (c := η')
    ⟨hγm, by linarith⟩ hη' ⟨lt_min hρ hγp, (min_le_right _ _).trans_lt (by linarith)⟩ hb hw
    (coe_smoothField_mem_weightedBounded hA₀ (u := us) hu')
    (coe_smoothField_mem_weightedBounded hA₀ (u := f) (hDu η' hη'.1))
  obtain ⟨v, hv, -, hvx⟩ := hK.exists_weightedSolution hA₀ hD (f := f) (hDu η' hη'.1) hx hw
  rw [show u = (v : PairPath M) from funext fun t => by
    rw [← toPair_smoothField (e := e) v, Completion.coe_injective _ (hvx t),
      toPair_smoothField]]
  exact isBddPairPath_exp_smul_of_le (min_le_left _ _) le_rfl hv

variable {Z : Type*} [TopologicalSpace Z] {K : Z → ℝ → End ℝ (PairFields e)}
  {B : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {γp γm δ : ℝ}
  {D : Z → PairPath M → PairPath M}

/-- **Framings stay framings on the sections of the orientations.**  Let the lifts of the terms
depend continuously on the parameter, the ends have gaps of weights beside zero and the operators
differ by terms which gain the rate `δ` late.  A border which frames one of them frames the nearby
ones. -/
theorem eventually_isFraming_orientation (hK : ∀ z, IsZeroOrderPath hA₀ (K z) (B z))
    (hD : ∀ z (u : smoothPaths M) t, D z u t = timeDeriv (u : PairPath M) t +
      toPair (K z t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hlin : ∀ z, IsLinearMap ℝ fun u : orientationSubmodule e => D z u)
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t x,
          ((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) (Bn z t x) =
            B z t (((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) x))
    (hconv : ∀ z, ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B z t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B z t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
      (Bp - γp • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γp)
    (hm : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
      (Bm - γm • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γm) (hδ : 0 < δ)
    (hdiff : ∀ z z' (u : smoothPaths M) (η r : ℝ),
      IsBddPairPath e (fun t => Real.exp (weightExponent η r t) • (u : PairPath M) t) →
        IsBddPairPath e fun t => Real.exp (weightExponent η (r + δ) t) • (D z' u - D z u) t)
    {z₀ : Z} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (D z₀) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ z in 𝓝 z₀,
      g.IsFraming (D z) (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  have hγp := hp.pos
  have hγm := hm.pos
  -- the common rate of the vectors
  have hrate : ∀ j, ∃ r > 0, ∀ η, 0 < η →
      IsBddPairPath e fun t => Real.exp (weightExponent η r t) • g.ψ j t := fun j =>
    mem_orientationSections_iff.1 ((coe_orientationSubmodule (e := e)).subset (hg.1 j))
  choose r hr hψr using hrate
  obtain ⟨b, ⟨⟨hbr, hbδ⟩, hbγ⟩, hb⟩ :=
    (((eventually_all.2 fun j => eventually_le_nhds (hr j)).and (eventually_le_nhds hδ)).and
      (eventually_le_nhds hγp) |>.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b)).exists
  have hb2 : b ∈ Ioo 0 (2 * γp) := ⟨hb, by linarith⟩
  obtain ⟨W, hle, hWU⟩ := exists_rateSubmodule (e := e) hb
  have hW : ∀ u, u ∈ W ↔
      ∀ η : Ioi (0 : ℝ), IsBddPairPath e fun t => Real.exp (weightExponent η.1 b t) • u t :=
    fun u => (hWU u).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have hψ : ∀ j, g.ψ j ∈ W := fun j => (hW _).2 fun η =>
    isBddPairPath_exp_smul_of_le le_rfl (hbr j) (hψr j η.1 η.2)
  have hgain : ∀ z, ∀ u ∈ orientationSubmodule e, D z u ∈ W → u ∈ W := fun z u hu hDu => by
    obtain ⟨κ, hκ, C, hKp, hKm⟩ := hconv z
    exact (hW u).2 fun η => (hK z).isBddPairPath_of_gap (hD z) hκ hKp hKm hp hm hb2 hu
      (fun η hη => (hW _).1 hDu ⟨η, hη⟩) η.1 η.2
  -- the rate is a weight: there a framing frames nearby
  obtain ⟨κ, hκ, C, hKp, hKm⟩ := hconv z₀
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_isContinuousFraming hA₀ hD hWU (a := γm) (b := b)
    (fun _ => ⟨⟨γm, hγm⟩, le_rfl, le_rfl⟩) hK hlift
    (fun z _ f x hf hx hw => let ⟨_, hκ', _, hKp', hKm'⟩ := hconv z
      exists_forall_mem_weightedBounded_of_gap hκ' (B z).continuous hKp' hKm' hp hm hb hbγ
        hf hx hw)
    (exists_weightedComplement_of_gap hκ (B z₀).continuous hKp hKm hp hm hb hbγ)
    (isFraming_restrict hle hψ (hgain z₀) hg)
  filter_upwards [hV] with z hz
  refine isFraming_of_sub_mem (hlin z) hle hψ (fun u hu => (hW _).2 fun η => ?_) (hgain z) hg
    (hgV.1 z hz)
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at hu
  obtain ⟨ρ, hρ, hu⟩ := hu
  exact isBddPairPath_exp_smul_of_le le_rfl (by linarith)
    (hdiff z₀ z ⟨u, mem_smoothPaths_of_exp_smul (hu η.1 η.2)⟩ η.1 ρ (hu η.1 η.2))

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder

end
