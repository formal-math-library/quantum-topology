/-
A manifold cut along a non-separating sphere as surgery in the product of circle and sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfJoined
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumDescent

/-!
# The descent of a self-joined manifold

A link whose surgery sees the two balls in the standard chart and in the chart of the pole scaled
by `exp (2π)` lies in the shell between the balls, and the two collars differ there by that
dilation.  So the manifold glued along the collars is surgery on the link in the quotient of space
less the origin by the dilation.  Colours and graphs play no part.

## Main results

* `DGGPR.SphereSum.exists_mem_shell`
* `DGGPR.SphereSum.IsSelfJoined.exists_isDilationGluing`
-/

noncomputable section

open Set Function Metric Filter Canon
open Canon.CircleSurgery
open scoped Real Manifold ContDiff Topology

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
  {e : Y.carrier → X.carrier} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → Y.carrier}

/-- Off the origin space is seen in the chart of the second ball, the radius inverted about
`exp (2π)`. -/
lemma periodTurnChart_sphereTurn_smul {v : E3} (hv : 0 < ‖v‖) :
    ‖Canon.sphereTurn ((Real.exp (2 * π))⁻¹ • v)‖ = 4 * Real.exp (2 * π) / ‖v‖ ∧
      periodTurnChart (Canon.sphereTurn ((Real.exp (2 * π))⁻¹ • v)) = toSphereThree v := by
  have hΛ : 0 < Real.exp (2 * π) := Real.exp_pos _
  have hn : ‖Canon.sphereTurn ((Real.exp (2 * π))⁻¹ • v)‖ = 4 * Real.exp (2 * π) / ‖v‖ := by
    rw [norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ.le)]
    field_simp
  refine ⟨hn, ?_⟩
  rw [periodTurnChart_eq (norm_pos_iff.1 (hn.symm ▸ by positivity)), sphereTurn_sphereTurn,
    smul_smul, mul_inv_cancel₀ hΛ.ne', one_smul]

/-- A point of the shell between the two balls that is off the link goes outside both balls. -/
lemma notMem_balls_of_shell (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {v : E3} (h1 : 1 < ‖v‖) (h2 : ‖v‖ < 4 * Real.exp (2 * π)) (hvL : v ∉ L.toLink.image) :
    ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  have hnot : toSphereThree v ∉ L.toLink.sphereImage := fun hm =>
    hvL (toSphereThree_injective.mem_set_image.1 hm)
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
  · rw [← (hk₁ w (h14 hw)).2] at he
    rw [← toSphereThree_injective (hg.exterior_injective (hk₁ w (h14 hw)).1 hnot he)] at h1
    linarith [mem_closedBall_zero_iff.1 hw]
  · rw [← (hk₂ w (h14 hw)).2] at he
    have hq := hg.exterior_injective (hk₂ w (h14 hw)).1 hnot he
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [periodTurnChart, smul_zero, turnChart_zero] at hq
      exact toSphereThree_ne_northPole v hq.symm
    · rw [periodTurnChart_eq hw0] at hq
      have hn := congrArg norm (toSphereThree_injective hq)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sphereTurn] at hn
      rw [← hn, mul_div_assoc', div_lt_iff₀ (norm_pos_iff.2 hw0)] at h2
      nlinarith [mem_closedBall_zero_iff.1 hw, Real.exp_pos (2 * π)]

/-- The two collars in space: the first in the standard chart, the second its dilate. -/
lemma collar_reading
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {u : E3} (hu : u ∈ collarShell) :
    (u ∉ L.toLink.image ∧ ψ (toSphereThree u) = φ₁ u) ∧
      Real.exp (2 * π) • u ∉ L.toLink.image ∧
      ψ (toSphereThree (Real.exp (2 * π) • u)) = φ₂ (Canon.sphereTurn u) := by
  have hu4 : u ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 hu.2.le
  have hst := sphereTurn_mem_collarShell hu
  obtain ⟨h₂, h₂'⟩ := hk₂ _ (mem_closedBall_zero_iff.2 hst.2.le)
  rw [periodTurnChart_eq (norm_pos_iff.1 (zero_lt_one.trans hst.1)), sphereTurn_sphereTurn]
    at h₂ h₂'
  exact ⟨⟨fun hm => (hk₁ u hu4).1 (mem_image_of_mem _ hm), (hk₁ u hu4).2⟩,
    fun hm => h₂ (mem_image_of_mem _ hm), h₂'⟩

/-- A point of the piece off the balls and the new cores is seen in the shell between the balls,
off the link. -/
theorem exists_mem_shell (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {y : Y.carrier} (hy : y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)
    (hσ : ∀ i s, σ i (s, 0) ≠ y) :
    ∃ v : E3, 1 < ‖v‖ ∧ ‖v‖ < 4 * Real.exp (2 * π) ∧ v ∉ L.toLink.image ∧
      ψ (toSphereThree v) = y := by
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, s, hs⟩
  swap
  · exact absurd hs (hσ i s)
  have hqN : q ≠ SphereThree.northPole := fun e' => hy <| .inr
    ⟨0, mem_closedBall_self zero_le_one, by
      rw [← (hk₂ 0 (mem_closedBall_self (by norm_num))).2, e', periodTurnChart, smul_zero,
        turnChart_zero]⟩
  obtain ⟨v, rfl⟩ : ∃ v, toSphereThree v = q := ⟨_, toSphereThree_ofSphereThree hqN⟩
  have h1 : 1 < ‖v‖ := not_le.1 fun hle => hy <| .inl
    ⟨v, mem_closedBall_zero_iff.2 hle, (hk₁ v (h14 (mem_closedBall_zero_iff.2 hle))).2.symm⟩
  refine ⟨v, h1, not_le.1 fun hle => ?_, fun hm => hq ⟨v, hm, rfl⟩, rfl⟩
  obtain ⟨hn, hp⟩ := periodTurnChart_sphereTurn_smul (zero_lt_one.trans h1)
  have hw : Canon.sphereTurn ((Real.exp (2 * π))⁻¹ • v) ∈ closedBall (0 : E3) 1 := by
    rwa [mem_closedBall_zero_iff, hn, div_le_one (zero_lt_one.trans h1)]
  exact hy (.inr ⟨_, hw, by rw [← (hk₂ _ (h14 hw)).2, hp]⟩)

/-- Two points of the shell between the balls with one projection differ by at most one period. -/
private lemma eq_or_eq_smul {v w : E3} (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ < 4 * Real.exp (2 * π))
    (hw1 : 1 < ‖w‖) (hw2 : ‖w‖ < 4 * Real.exp (2 * π)) (h : shellProj v = shellProj w) :
    w = v ∨ w = Real.exp (2 * π) • v ∨ v = Real.exp (2 * π) • w := by
  obtain ⟨k, rfl⟩ := (shellProj_eq_iff (norm_pos_iff.1 (zero_lt_one.trans hv1))
    (norm_pos_iff.1 (zero_lt_one.trans hw1))).1 h
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hw1 hw2
  have hsq : 4 * Real.exp (2 * π) < Real.exp (2 * (2 * π)) := by
    rw [two_mul (2 * π), Real.exp_add]
    nlinarith [seven_lt_exp_two_pi]
  have hk1 : (k : ℝ) < 2 := by
    have : Real.exp (k * (2 * π)) < Real.exp (2 * (2 * π)) := by
      nlinarith [Real.exp_pos ((k : ℝ) * (2 * π))]
    exact lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 this) Real.two_pi_pos.le
  have hk2 : (-2 : ℝ) < k := by
    have h3 : 1 < Real.exp (k * (2 * π)) * Real.exp (2 * (2 * π)) := by
      nlinarith [Real.exp_pos ((k : ℝ) * (2 * π))]
    rw [← Real.exp_add, Real.one_lt_exp_iff, ← add_mul] at h3
    nlinarith [pos_of_mul_pos_left h3 Real.two_pi_pos.le]
  norm_cast at hk1 hk2
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · exact .inr (.inr (by simp [smul_smul, ← Real.exp_add]))
  · exact .inl (by simp)
  · exact .inr (.inl (by simp))

/-- **The descent.** If the piece is surgery on a link that sees the two balls in the standard
chart and the scaled chart of the pole, the manifold glued along the collars is surgery on the link
in the product of circle and sphere, by the gluing followed by the map of the exterior. -/
theorem IsSelfJoined.exists_isDilationGluing (h : IsSelfJoined X Y φ₁ φ₂ e)
    (hg : L.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w) :
    ∃ (τ' : Fin L.numComponents → ℝ × ℂ → E3)
      (σ' : Fin L.numComponents → ℝ × ℂ → X.carrier) (E : CircleTimesSphere → X.carrier),
      L.toLink.HasTubeFramings τ' L.framingNumber ∧
      IsDilationGluing X.orientation L.toLink τ' E σ' ∧
      (∀ i s, σ' i (s, 0) = e (σ i (s, 0)) ∧
        σ i (s, 0) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) ∧
      ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
        ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
          E (shellProj v) = e (ψ (toSphereThree v)) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  have hΛ0 : 0 < Λ := by linarith
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set F := ψ ∘ toSphereThree
  set T : Set E3 := {v | 1 < ‖v‖ ∧ ‖v‖ < 4 * Λ}
  have hcurve := ColouredTriple.norm_curve_mem (L := L) (fun w hw => (hk₁ w hw).1)
    fun w hw => (hk₂ w hw).1
  have hnot : ∀ {v : E3}, v ∉ L.toLink.image → toSphereThree v ∉ L.toLink.sphereImage :=
    fun hv hm => hv (toSphereThree_injective.mem_set_image.1 hm)
  have hnotB : ∀ v ∈ T, v ∉ L.toLink.image → F v ∉ B := fun v hv hvL =>
    notMem_balls_of_shell hg hk₁ hk₂ hv.1 hv.2 hvL
  have hsc : ∀ u : E3, ‖Λ • u‖ = Λ * ‖u‖ := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hΛ0.le]
  -- the two collars in the shell
  have hcollar : ∀ u ∈ collarShell, (u ∈ T ∧ u ∉ L.toLink.image ∧ F u = φ₁ u) ∧
      Λ • u ∈ T ∧ Λ • u ∉ L.toLink.image ∧ F (Λ • u) = φ₂ (Canon.sphereTurn u) := fun u hu => by
    obtain ⟨h₁, h₂⟩ := collar_reading hk₁ hk₂ hu
    refine ⟨⟨⟨hu.1, by nlinarith [hu.2]⟩, h₁⟩, ⟨?_, ?_⟩, h₂⟩ <;> rw [hsc] <;>
      nlinarith [hu.1, hu.2]
  -- the map
  choose rep hrep hπrep using surjective_shellProj
  set E : CircleTimesSphere → X.carrier := fun p => e (F (rep p))
  have hne : ∀ {v : E3}, v ∈ T → v ≠ 0 := fun {v} hv =>
    norm_pos_iff.1 (zero_lt_one.trans hv.1)
  have hrepT : ∀ p, rep p ∈ T := fun p =>
    ⟨by linarith [(hrep p).1], by linarith [(hrep p).2]⟩
  have hkey : ∀ u, u ∈ T → Λ • u ∈ T → e (F (Λ • u)) = e (F u) := fun u hu hu' => by
    have h2 := hu'.2
    rw [hsc] at h2
    obtain ⟨⟨-, -, h1⟩, -, -, h3⟩ := hcollar u ⟨hu.1, by nlinarith⟩
    rw [h1, h3]
    exact (h.turn u ⟨hu.1, by nlinarith⟩).symm
  have hEeq : ∀ v ∈ T, E (shellProj v) = e (F v) := fun v hv => by
    rcases eq_or_eq_smul hv.1 hv.2 (hrepT _).1 (hrepT _).2 (hπrep (shellProj v)).symm with
      e' | e' | e'
    · exact congrArg (e ∘ F) e'
    · show e (F _) = _
      rw [e']
      exact hkey v hv (e' ▸ hrepT _)
    · conv_rhs => rw [e']
      exact (hkey _ (hrepT _) (e' ▸ hv)).symm
  have hZ : ∀ v ∈ T, (shellProj v ∈ shellProj '' L.toLink.image ↔ v ∈ L.toLink.image) := by
    refine fun v hv => ⟨fun ⟨l, hl, hπ⟩ => ?_, mem_image_of_mem _⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hl
    obtain ⟨hl4, hlΛ⟩ := hcurve i s
    rcases eq_or_eq_smul hv.1 hv.2 (by linarith) (by nlinarith) hπ.symm with e' | e' | e'
    · exact mem_iUnion.2 ⟨i, s, e'⟩
    · have := congrArg norm e'
      rw [hsc] at this
      nlinarith [hv.1]
    · have := congrArg norm e'
      rw [hsc] at this
      nlinarith [hv.2]
  have hrepL : ∀ {p}, p ∉ shellProj '' L.toLink.image → rep p ∉ L.toLink.image := fun hp hm =>
    hp ⟨_, hm, hπrep _⟩
  have hlocal : ∀ {p}, p ∉ shellProj '' L.toLink.image →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E p ∧
        PreservesOrientationAt flatOrientation X.orientation E p := fun {p} hp => by
    set v := rep p
    have hvT := hrepT p
    have hvL := hrepL hp
    have hπ := isLocalDiffeomorphAt_shellProj (hne hvT)
    have hF := hg.isLocalDiffeomorphAt_comp_toSphereThree hvL
    have he := h.exterior.isLocalDiffeomorphAt _ (hnotB v hvT hvL)
    have hev : E ∘ shellProj =ᶠ[𝓝 v] e ∘ F := eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hvT) hEeq
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (E ∘ shellProj) v :=
      (hF.comp (hg := he)).congr_of_eventuallyEq hev
    have hEp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E (shellProj v) :=
      IsLocalDiffeomorphAt.of_comp_right hπ h1
    have hsph := L.toLink.isCompact_image.image continuous_toSphereThree
    have hFo : PreservesOrientationAt (standardOrientation 3) Y.orientation F v :=
      (hg.preservesOrientationAt_exterior (hnot hvL) hsph.isClosed).comp
        (preservesOrientationAt_toSphereThree v)
        ((hg.exterior_localDiffeomorph _ (hnot hvL)).mdifferentiableAt (by simp))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    have h2 : PreservesOrientationAt (standardOrientation 3) X.orientation (E ∘ shellProj) v :=
      PreservesOrientationAt.congr ((h.exterior.positive _ (hnotB v hvT hvL)).comp hFo
        (he.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))) hev
    exact hπrep p ▸ ⟨hEp, (preservesOrientationAt_shellProj (hne hvT)).of_comp_right h2
      (hEp.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))⟩
  -- the cores
  have hσF : ∀ i s, ∀ v ∈ T, v ∉ L.toLink.image → σ i (s, 0) ≠ F v := fun i s v _ hv he =>
    hg.core_notMem i s ⟨_, hnot hv, he.symm⟩
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have hσB : ∀ i s, σ i (s, 0) ∉ B := fun i s hm => by
    rcases hm with ⟨w, hw, e'⟩ | ⟨w, hw, e'⟩
    · exact hg.core_notMem i s ⟨_, (hk₁ w (h14 hw)).1, (hk₁ w (h14 hw)).2.trans e'⟩
    · exact hg.core_notMem i s ⟨_, (hk₂ w (h14 hw)).1, (hk₂ w (h14 hw)).2.trans e'⟩
  have hσe : ∀ i s, ∀ p ∉ B, e (σ i (s, 0)) = e p → σ i (s, 0) = p := fun i s p hp he => by
    rcases h.eq_iff _ (hσB i s) p hp he with e' | ⟨u, hu, ⟨e', -⟩ | ⟨-, e'⟩⟩
    · exact e'
    all_goals
      obtain ⟨⟨h1, h1', h1''⟩, h2, h2', h2''⟩ := hcollar u hu
      first
        | exact (hσF i s u h1 h1' (e'.trans h1''.symm)).elim
        | exact (hσF i s _ h2 h2' (e'.trans h2''.symm)).elim
  -- thin tubes
  obtain ⟨τ', σ', hτ', hg', hoff, hcore⟩ := hg.exists_shrink_off hτ
    (C := {v : E3 | ‖v‖ ≤ 4} ∪ {v : E3 | Λ ≤ ‖v‖})
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm))
    fun i s hm => hm.elim (fun h' => by linarith [(hcurve i s).1, show ‖L.curve i s‖ ≤ 4 from h'])
      fun h' => by linarith [(hcurve i s).2, show Λ ≤ ‖L.curve i s‖ from h']
  have hin : ∀ i p, τ' i p ∈ T ∧ τ' i p ∈ periodShell := fun i p => by
    have h4 : 4 < ‖τ' i p‖ := not_le.1 fun h' => hoff i p (.inl h')
    have h5 : ‖τ' i p‖ < Λ := not_le.1 fun h' => hoff i p (.inr h')
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by rw [← hΛdef]; linarith⟩
  have htube : ∀ i (u : ℝ) (w : ℂ), w ≠ 0 → τ' i (u, w) ∉ L.toLink.image := fun i u w hw hm => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    rw [← hg'.tubes.core j s] at hs
    exact hw (hg'.tubes.eq_imp _ _ _ _ hs).2.1.symm
  have hsolid : ∀ i p, σ' i p ∉ B := fun i p => by
    obtain ⟨s, z⟩ := p
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hcore]; exact hσB i s
    · obtain ⟨u, hu⟩ : ∃ u : ℝ, z = (‖z‖ : ℝ) * unitPoint u := by
        refine ⟨Complex.arg z / (2 * π), ?_⟩
        rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hu, hg'.gluing i s u _ (norm_pos_iff.2 hz)]
      exact hnotB _ (hin i _).1 (htube i _ _ (mul_ne_zero
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (Circle.coe_ne_zero _)))
  refine ⟨τ', fun i => e ∘ σ' i, E, hτ', ?_, fun i s =>
    ⟨congrArg e (hcore i s), hσB i s⟩, fun v h1 h2 hvL =>
    ⟨hnotB v ⟨h1, h2⟩ hvL, hEeq v ⟨h1, h2⟩⟩⟩
  refine
    { tubes := hg'.tubes
      tube_mem := fun i p => (hin i p).2
      exterior_localDiffeomorph := fun p hp => (hlocal hp).1
      exterior_injOn := fun p hp q hq hpq => ?_
      exterior_oriented := fun p hp => (hlocal hp).2
      solid_localDiffeomorph := fun i p => (hg'.solid_localDiffeomorph i p).comp
        (hg := h.exterior.isLocalDiffeomorphAt _ (hsolid i p))
      solid_periodic := fun i s z => congrArg e (hg'.solid_periodic i s z)
      gluing := fun i s u a ha => ?_
      core_eq_imp := fun i j s s' hs => ?_
      core_notMem := fun i s hm => ?_
      cover := fun y => ?_ }
  · have hvp := hrepL hp
    have hvq := hrepL hq
    have hFinj : ∀ {a b : E3}, a ∉ L.toLink.image → b ∉ L.toLink.image → F a = F b → a = b :=
      fun ha hb he => toSphereThree_injective (hg.exterior_injective (hnot ha) (hnot hb) he)
    rcases h.eq_iff _ (hnotB _ (hrepT p) hvp) _ (hnotB _ (hrepT q) hvq) hpq with
      e' | ⟨u, hu, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · rw [← hπrep p, hFinj hvp hvq e', hπrep]
    · obtain ⟨⟨-, hu', h1⟩, -, hu'', h2⟩ := hcollar u hu
      rw [← hπrep p, hFinj hvp hu' (e1.trans h1.symm), ← hπrep q,
        hFinj hvq hu'' (e2.trans h2.symm)]
      exact (shellProj_exp_smul u).symm
    · obtain ⟨⟨-, hu', h1⟩, -, hu'', h2⟩ := hcollar u hu
      rw [← hπrep q, hFinj hvq hu' (e1.trans h1.symm), ← hπrep p,
        hFinj hvp hu'' (e2.trans h2.symm)]
      exact shellProj_exp_smul u
  · show e (σ' i _) = _
    rw [hg'.gluing i s u a ha]
    exact (hEeq _ (hin i _).1).symm
  · simp only [comp_apply, hcore] at hs
    exact hg.core_eq_imp i j s s' (hσe i s _ (hσB j s') hs)
  · obtain ⟨p, hp, e'⟩ := hm
    rw [comp_apply, hcore] at e'
    exact hσF i s _ (hrepT p) (hrepL hp) (hσe i s _ (hnotB _ (hrepT p) (hrepL hp)) e'.symm)
  · obtain ⟨p, hpB, rfl⟩ := h.cover.ge (mem_univ y)
    by_cases hc : ∃ i s, σ i (s, 0) = p
    · obtain ⟨i, s, rfl⟩ := hc
      exact .inr ⟨i, s, congrArg e (hcore i s)⟩
    · push Not at hc
      obtain ⟨v, h1, h2, hvL, rfl⟩ := exists_mem_shell hg hk₁ hk₂ hpB hc
      exact .inl ⟨shellProj v, fun hm => hvL ((hZ v ⟨h1, h2⟩).1 hm), hEeq v ⟨h1, h2⟩⟩

end DGGPR.SphereSum

end
