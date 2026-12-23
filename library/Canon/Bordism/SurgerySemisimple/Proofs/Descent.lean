/-
Surgeries on circles descend to punctures.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryPieces
import Canon.Lemmas.HandleCalculus.CircleSurgery
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# Surgeries on circles and punctures

The tubes of a surgery on a circle may be thinned until they miss a given ball, so a puncture of
the surgered bordism is a puncture of the original one surgered on the same circle.

## Main results

* `BordismB.HandleCalculus.IsCircleSurgery.exists_puncture`: surgeries on circles descend to
  punctures.
* `BordismB.HandleCalculus.IsSurgeries.exists_puncture`: so do successions of them.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (squash squash_eq_zero_iff squash_zero norm_squash norm_squash_lt
  squashFactor_pos injective_squash isLocalDiffeomorph_squash preserves_squash thinCircle
  thinSphere exists_circleVector_eq)
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A positive local diffeomorphism into the image of a domain lifts to the domain. -/
private theorem exists_lift {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 3} {P : BordismB M₁ N₁}
    {U : BordismB M₂ N₂} {j : P.carrier → U.carrier} (hj : IsDomain U.orientation P j)
    {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] {o : Manifold.Orientation I X} {F : X → U.carrier}
    (hd : IsLocalDiffeomorph I (𝓡∂ 4) ∞ F) (hi : Injective F) (ho : o.Preserves U.orientation F)
    (hr : range F ⊆ range j) :
    ∃ G : X → P.carrier, (∀ x, j (G x) = F x) ∧ IsLocalDiffeomorph I (𝓡∂ 4) ∞ G ∧ Injective G ∧
      o.Preserves P.orientation G := by
  choose G hG using fun x => hr (mem_range_self x)
  have hGd : ∀ x, IsLocalDiffeomorphAt I (𝓡∂ 4) ∞ G x := fun x => by
    have : Nonempty P.carrier := ⟨G x⟩
    have hjx : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j (G x) :=
      hj.isLocalDiffeomorphAt (by
        rw [hG]
        exact mem_of_superset (hd.isOpen_range.mem_nhds (mem_range_self x)) hr)
    have h1 := Manifold.invFun_eventuallyEq_localInverse hjx hj.1
    rw [hG x] at h1
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := hjx.localInverse ∘ F)
      (IsLocalDiffeomorphAt.comp _ _ (hd x) ?_) ?_
    · have h2 := hjx.localInverse_isLocalDiffeomorphAt
      rwa [hG x] at h2
    · filter_upwards [(hd x).contMDiffAt.continuousAt.eventually h1] with z hz
      exact hz.symm.trans (by rw [← hG z]; exact leftInverse_invFun hj.1 (G z))
  exact ⟨G, hG, hGd, fun x y e => hi (by rw [← hG x, e, hG y]), fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (hj.2.2.2 _)
      ((ho x).congr_of_eventuallyEq (Eventually.of_forall fun z => (hG z).symm))
      (hj.2.1.mdifferentiableAt (by simp)) ((hGd x).contMDiffAt.mdifferentiableAt (by simp))⟩

variable {N : ClosedOrientedManifold 3}

/-- A small ball in a given one and a radius up to which the tube of a circle misses it. -/
private theorem exists_thin_ball {U : BordismB (ClosedOrientedManifold.empty 3) N}
    {i : EuclideanSpace ℝ (Fin 4) → U.carrier} (hi : U.IsBall i)
    {FT : EuclideanSpace ℝ (Fin 3) × Circle → U.carrier}
    (hTd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT) (hTi : Injective FT) :
    ∃ (a : EuclideanSpace ℝ (Fin 4) → U.carrier) (r : ℝ), U.IsBall a ∧ 0 < r ∧
      (∀ u, a u ∉ FT '' {p | p.1 = 0}) ∧ ∀ p, ‖p.1‖ < r → ∀ u, FT p ≠ a u := by
  set C : Set U.carrier := FT '' {p | p.1 = 0}
  have hTmem : ∀ p, FT p ∈ C ↔ p.1 = 0 := fun p => hTi.mem_set_image
  have hC : IsClosed C := by
    have hcore : {p : EuclideanSpace ℝ (Fin 3) × Circle | p.1 = 0} =
        ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
      ext p; simp
    simp only [C, hcore]
    exact ((isCompact_singleton.prod isCompact_univ).image hTd.contMDiff.continuous).isClosed
  obtain ⟨v, hv⟩ : ∃ v, i v ∉ C := by
    by_contra! hall
    obtain ⟨⟨x, θ⟩, hx, he⟩ := hall 0
    have hO : IsOpen ((fun y => FT (y, θ)) ⁻¹' range i) :=
      hi.1.isOpen_range.preimage (hTd.contMDiff.continuous.comp (Continuous.prodMk_left θ))
    have hsub : (fun y => FT (y, θ)) ⁻¹' range i ⊆ {0} := fun y ⟨w, hw⟩ =>
      (hTmem (y, θ)).1 ((show i w = FT (y, θ) from hw) ▸ hall w)
    rw [(subset_singleton_iff_eq.1 hsub).resolve_left
      (nonempty_iff_ne_empty.1 ⟨x, 0, he.symm⟩)] at hO
    exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 3)) hO
  obtain ⟨ρ, hρ, hρC⟩ := Metric.mem_nhds_iff.1
    ((hC.isOpen_compl.preimage hi.1.contMDiff.continuous).mem_nhds hv)
  set K : Set U.carrier := i '' closedBall v (ρ / 2)
  have hK : IsClosed K := ((isCompact_closedBall _ _).image hi.1.contMDiff.continuous).isClosed
  have hKC : ∀ x ∈ K, x ∉ C := by
    rintro _ ⟨w, hw, rfl⟩
    exact hρC (closedBall_subset_ball (by linarith) hw)
  obtain ⟨r, hr, hTK⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p : EuclideanSpace ℝ (Fin 3) × Circle,
      ‖p.1‖ < r → FT p ∉ K := by
    obtain ⟨A, B, hA, -, h0, hB, hAB⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))) isCompact_univ
      (hK.isOpen_compl.preimage hTd.contMDiff.continuous) (fun p hp hpK =>
        hKC _ hpK ((hTmem p).2 hp.1))
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds (singleton_subset_iff.1 h0))
    exact ⟨r, hr, fun p hp => hAB ⟨hrA (by rwa [mem_ball_zero_iff]), hB (mem_univ p.2)⟩⟩
  let t : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun u => v + squash (ρ / 2) u
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  have htd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ t := fun u =>
    IsLocalDiffeomorphAt.comp (g := fun w : EuclideanSpace ℝ (Fin 4) => v + w)
      (f := squash (ρ / 2)) _ _ (isLocalDiffeomorph_squash hρ2 u)
      ((Diffeomorph.mk (Equiv.addLeft v) (contDiff_const.add contDiff_id).contMDiff
        (contDiff_const.add contDiff_id).contMDiff).isLocalDiffeomorph _)
  have hto : ∀ u, (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) t u := fun u => by
    obtain ⟨L, hL, hLo⟩ := preserves_squash (n := 4) hρ2 u
    refine ⟨L, fun w => (hL w).trans ?_, hLo⟩
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_const_add]
    rfl
  have haK : ∀ u, i (t u) ∈ K := fun u => ⟨t u, by
    simpa [t, mem_closedBall, dist_eq_norm] using (norm_squash_lt hρ2 u).le, rfl⟩
  exact ⟨i ∘ t, r, ⟨fun u => IsLocalDiffeomorphAt.comp _ _ (htd u) (hi.1 _),
    hi.2.1.comp fun x y e => injective_squash hρ2 (add_left_cancel e), fun u =>
      Manifold.Orientation.PreservesAt.comp (hi.2.2 _) (hto u)
        ((hi.1 _).contMDiffAt.mdifferentiableAt (by simp))
        ((htd u).contMDiffAt.mdifferentiableAt (by simp))⟩, hr, fun u => hKC _ (haK u),
    fun p hp u e => hTK p hp (e ▸ haK u)⟩

/-- The thinned tube of a circle lifts to a domain which holds its image. -/
private theorem exists_lift_circle {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 3} {P : BordismB M₁ N₁}
    {U : BordismB M₂ N₂} {j : P.carrier → U.carrier} (hj : IsDomain U.orientation P j) {r : ℝ}
    (hr : 0 < r) {FT : EuclideanSpace ℝ (Fin 3) × Circle → U.carrier}
    (hTd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT) (hTi : Injective FT)
    (hTo : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      U.orientation FT) (hrange : range (thinCircle r FT) ⊆ range j) :
    ∃ G : EuclideanSpace ℝ (Fin 3) × Circle → P.carrier, (∀ p, j (G p) = thinCircle r FT p) ∧
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ G ∧ Injective G ∧
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
        P.orientation G :=
  have hsd := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr
  exists_lift hj (F := thinCircle r FT)
    (o := (Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
    (fun p => IsLocalDiffeomorphAt.comp (g := FT) (f := Prod.map (squash r) id) _ _
      ((hsd p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)) (hTd _))
    (hTi.comp ((injective_squash hr).prodMap injective_id))
    (fun p => Manifold.Orientation.PreservesAt.comp (hTo _)
      (Manifold.Orientation.PreservesAt.prodMap (preserves_squash hr p.1)
        (Surface.circleOrientation.preservesAt_id p.2)
        ((hsd p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (hTd.contMDiff.mdifferentiableAt (by simp))
      (((hsd p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
        p.2)).contMDiffAt.mdifferentiableAt (by simp))) hrange

/-- The thinned tube of a sphere lifts to a domain which holds its image. -/
private theorem exists_lift_sphere {M₁ N₁ M₂ N₂ : ClosedOrientedManifold 3} {P : BordismB M₁ N₁}
    {U : BordismB M₂ N₂} {j : P.carrier → U.carrier} (hj : IsDomain U.orientation P j) {r : ℝ}
    (hr : 0 < r) {FP : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      U.carrier}
    (hPd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP) (hPi : Injective FP)
    (hPo : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      U.orientation FP) (hrange : range (thinSphere r FP) ⊆ range j) :
    ∃ G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → P.carrier,
      (∀ q, j (G q) = thinSphere r FP q) ∧
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G ∧ Injective G ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        P.orientation G :=
  have hsd' := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 2)) hr
  exists_lift hj (F := thinSphere r FP)
    (o := (Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
    (fun q => IsLocalDiffeomorphAt.comp (g := FP) (f := Prod.map id (squash r)) _ _
      (((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∞).isLocalDiffeomorph q.1).prodMap (hsd' q.2)) (hPd _))
    (hPi.comp (injective_id.prodMap (injective_squash hr)))
    (fun q => Manifold.Orientation.PreservesAt.comp (hPo _)
      (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id q.1) (preserves_squash hr q.2)
        mdifferentiableAt_id ((hsd' q.2).contMDiffAt.mdifferentiableAt (by simp)))
      (hPd.contMDiff.mdifferentiableAt (by simp))
      ((((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∞).isLocalDiffeomorph q.1).prodMap (hsd' q.2)).contMDiffAt.mdifferentiableAt (by simp)))
    hrange

/-- **Surgery on a circle descends to punctures.** -/
theorem HandleCalculus.IsCircleSurgery.exists_puncture {U V : BordismB
    (ClosedOrientedManifold.empty 3) N}
    [ConnectedSpace U.carrier] {i : EuclideanSpace ℝ (Fin 4) → U.carrier}
    {P : BordismB (ClosedOrientedManifold.sphere 3) N} (hs : HandleCalculus.IsCircleSurgery U V)
    (hP : U.IsPuncture i P) :
    ∃ (k : EuclideanSpace ℝ (Fin 4) → V.carrier)
      (Q : BordismB (ClosedOrientedManifold.sphere 3) N),
      V.IsPuncture k Q ∧ HandleCalculus.IsCircleSurgery P Q := by
  obtain ⟨FT, FP, h, ⟨hTd, hTi, hTo⟩, ⟨hPd, hPi, hPo⟩, hh, hhi, him, htube, -, hhout⟩ := hs
  obtain ⟨a, r, ha, hr, haC, hTK⟩ := exists_thin_ball hP.1 hTd hTi
  set C : Set U.carrier := FT '' {p | p.1 = 0}
  have hTmem : ∀ p, FT p ∈ C ↔ p.1 = 0 := fun p => hTi.mem_set_image
  have hcore : {p : EuclideanSpace ℝ (Fin 3) × Circle | p.1 = 0} =
      ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
    ext p; simp
  have hC : IsClosed C := by
    simp only [C, hcore]
    exact ((isCompact_singleton.prod isCompact_univ).image hTd.contMDiff.continuous).isClosed
  have hc : V.IsBall (h ∘ a) := ⟨fun u => IsLocalDiffeomorphAt.comp _ _ (ha.1 u) (hh _ (haC u)).1,
    fun x y e => ha.2.1 (hhi (haC x) (haC y) e), fun u =>
      Manifold.Orientation.PreservesAt.comp (hh _ (haC u)).2 (ha.2.2 u)
        ((hh _ (haC u)).1.contMDiffAt.mdifferentiableAt (by simp))
        ((ha.1 u).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨P₀, hP₀⟩ := exists_isPuncture (by norm_num) ha
  obtain ⟨Q₀, hQ₀⟩ := exists_isPuncture (by norm_num) hc
  refine ⟨_, Q₀, hQ₀, (?_ : HandleCalculus.IsCircleSurgery P₀ Q₀).of_equiv_left (hP₀.equiv hP)⟩
  obtain ⟨-, j, hj, hjr, hjin, hjout⟩ := hP₀
  obtain ⟨-, u, hu, hur, huin, huout⟩ := hQ₀
  have hmem : ∀ w ∉ C, (w ∈ range j ↔ h w ∈ range u) := fun w hw => by
    rw [hjr, hur, image_comp h a, mem_compl_iff, mem_compl_iff, not_iff_not]
    refine ⟨fun hwb => ⟨w, hwb, rfl⟩, ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    exact ⟨z, hz, hhi (haC z) hw he⟩
  obtain ⟨GT, hGT, hGTd, hGTi, hGTo⟩ := exists_lift_circle hj hr hTd hTi hTo
    (range_subset_iff.2 fun p => by
      rw [hjr]
      rintro ⟨z, -, hz⟩
      exact hTK (squash r p.1, p.2) (norm_squash_lt hr p.1) z hz.symm)
  obtain ⟨GP, hGP, hGPd, hGPi, hGPo⟩ := exists_lift_sphere hu hr hPd hPi hPo
    (range_subset_iff.2 fun q => by
      obtain ⟨s, w⟩ := q
      rcases eq_or_ne w 0 with rfl | hw
      · rw [hur, image_comp h a]
        rintro ⟨_, ⟨z, -, rfl⟩, he⟩
        exact him.subset ⟨a z, haC z, rfl⟩ ⟨(s, 0), rfl, by simp [he, thinSphere, squash_zero]⟩
      set w' := squash r w
      have hw' : w' ≠ 0 := mt (squash_eq_zero_iff hr).1 hw
      obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖w'‖⁻¹ • w')
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')])
      have hb : ‖w'‖ • (s : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        simpa using ⟨hw', ne_zero_of_mem_unit_sphere s⟩
      have hbn : ‖‖w'‖ • (s : EuclideanSpace ℝ (Fin 3))‖ = ‖w'‖ := by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
      have he : h (FT (‖w'‖ • (s : EuclideanSpace ℝ (Fin 3)), θ)) = FP (s, w') := by
        rw [htube _ hb θ, retraction_smul (norm_pos_iff.2 hw') (ne_zero_of_mem_unit_sphere s),
          retraction_coe, hbn, hθ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw'), one_smul]
      show FP (s, w') ∈ range u
      rw [← he]
      refine (hmem _ fun hc => hb ((hTmem _).1 hc)).1 ?_
      rw [hjr]
      rintro ⟨z, -, hz⟩
      exact hTK (_, θ) (hbn.trans_lt (norm_squash_lt hr w)) z hz.symm)
  have hCP : ∀ w, (w ∈ GT '' {p | p.1 = 0} ↔ j w ∈ C) := fun w => by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hGT]
      exact (hTmem _).2 (by simp [show p.1 = 0 from hp, squash_zero])
    · rintro ⟨⟨x, θ⟩, rfl : x = 0, he⟩
      exact ⟨(0, θ), rfl, hj.1 (by rw [hGT, ← he]; simp [thinCircle, squash_zero])⟩
  have hCQ : ∀ y, (y ∈ GP '' {q | q.2 = 0} ↔ u y ∈ FP '' {q | q.2 = 0}) := fun y => by
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      rw [hGP]
      exact ⟨(q.1, 0), rfl, by simp [thinSphere, show q.2 = 0 from hq, squash_zero]⟩
    · rintro ⟨⟨s, w⟩, rfl : w = 0, he⟩
      exact ⟨(s, 0), rfl, hu.1 (by rw [hGP, ← he]; simp [thinSphere, squash_zero])⟩
  have : Nonempty Q₀.carrier := ⟨Q₀.inEnd (ClosedOrientedManifold.nonempty_sphere_carrier 3).some⟩
  let f : P₀.carrier → Q₀.carrier := fun w => invFun u (h (j w))
  have hf : ∀ w, j w ∉ C → u (f w) = h (j w) := fun w hw =>
    invFun_eq ((hmem _ hw).1 (mem_range_self w))
  have hjC : IsOpen {w | j w ∉ C} := hC.isOpen_compl.preimage hj.2.1.continuous
  have hfd : ∀ w, j w ∉ C → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f w := fun w hw =>
    hj.isLocalDiffeomorphAt_lift hu (by
        filter_upwards [hjC.mem_nhds hw] with z hz
        exact hf z hz)
      (hh _ hw).1 (by
        filter_upwards [hC.isOpen_compl.mem_nhds hw] with z hz
        exact hmem z hz)
  refine ⟨GT, GP, f, ⟨hGTd, hGTi, hGTo⟩, ⟨hGPd, hGPi, hGPo⟩, fun w hw => ⟨hfd w (mt (hCP w).2 hw),
    ?_⟩, fun x hx y hy e => hj.1 (hhi (mt (hCP x).2 hx) (mt (hCP y).2 hy) ?_), ?_,
    fun x hx θ => hu.1 ?_, fun z => hu.1 ?_, fun y => hu.1 ?_⟩
  · have hw' : j w ∉ C := mt (hCP w).2 hw
    refine Manifold.Orientation.PreservesAt.of_comp_left (hu.2.2.2 _) ?_
      (hu.2.1.mdifferentiableAt (by simp)) ((hfd w hw').contMDiffAt.mdifferentiableAt (by simp))
    refine (Manifold.Orientation.PreservesAt.comp (hh _ hw').2 (hj.2.2.2 w)
      ((hh _ hw').1.contMDiffAt.mdifferentiableAt (by simp))
      (hj.2.1.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hjC.mem_nhds hw'] with z hz
    exact (hf z hz).symm
  · rw [← hf x (mt (hCP x).2 hx), e, hf y (mt (hCP y).2 hy)]
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩ hc'
      have hw' : j w ∉ C := mt (hCP w).2 hw
      exact him.subset ⟨j w, hw', rfl⟩ (hf w hw' ▸ (hCQ _).1 hc')
    · obtain ⟨x, hx, hxe⟩ := him.symm.subset (show u y ∈ _ from mt (hCQ y).2 hy)
      obtain ⟨w, rfl⟩ := (hmem x hx).2 (hxe ▸ mem_range_self y)
      exact ⟨w, mt (hCP w).1 hx, hu.1 ((hf w hx).trans hxe)⟩
  · have hxs : squash r x ≠ 0 := mt (squash_eq_zero_iff hr).1 hx
    rw [hf _ (by rw [hGT]; exact fun hc => hxs ((hTmem _).1 hc)), hGT, hGP]
    show h (FT (squash r x, θ)) = FP (_, squash r (‖x‖ • circleVector θ))
    rw [htube _ hxs θ, norm_squash hr]
    congr 2
    · exact retraction_smul (squashFactor_pos hr x) hx
    · have : ‖‖x‖ • circleVector θ‖ = ‖x‖ := by
        rw [norm_smul, norm_norm, norm_circleVector, mul_one]
      rw [squash, this, smul_smul]
  · have hz : j (P₀.inEnd z) = a z.1 := hjin z
    exact (hf _ (hz ▸ haC _)).trans ((congrArg h hz).trans (huin z).symm)
  · have hyC : j (P₀.outEnd y) ∉ C := by
      rw [hjout]
      rintro ⟨p, -, hp⟩
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (((hTd p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
        (hp ▸ outEnd_mem_boundary U y)
    rw [hf _ hyC, hjout, huout, hhout]

/-- Successions of surgeries on circles descend to punctures. -/
theorem HandleCalculus.IsSurgeries.exists_puncture :
    ∀ {r : ℕ} {U V : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace U.carrier]
      {i : EuclideanSpace ℝ (Fin 4) → U.carrier}
      {P : BordismB (ClosedOrientedManifold.sphere 3) N},
      HandleCalculus.IsSurgeries r U V → U.IsPuncture i P →
        ∃ (k : EuclideanSpace ℝ (Fin 4) → V.carrier)
          (Q : BordismB (ClosedOrientedManifold.sphere 3) N),
          V.IsPuncture k Q ∧ HandleCalculus.IsSurgeries r P Q
  | 0, U, V, _, i, P, h, hP => by
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix (show U.Equiv V from h)
    exact ⟨φ ∘ i, P, hP.map φ hφ hout, Equiv.refl P⟩
  | _ + 1, _, _, _, _, _, ⟨_, hX, h⟩, hP => by
    have := hX.connectedSpace
    obtain ⟨_, R, hR, hPR⟩ := hX.exists_puncture hP
    obtain ⟨k, Q, hQ, hRQ⟩ := h.exists_puncture hR
    exact ⟨k, Q, hQ, R, hPR, hRQ⟩

end BordismB
