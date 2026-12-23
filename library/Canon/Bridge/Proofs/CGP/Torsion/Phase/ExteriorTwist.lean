/-
The degree on a chain of a field of the exterior twisted along a knot.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorHomologous
import Canon.Bridge.Proofs.CGP.Torsion.Phase.KnotReading
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Twist

/-!
# Twisted fields on a chain in the exterior

Twisting a field of the exterior along a knot raises its degree on a spanning chain of a
component by the linking number of the knot with the component, on one chain with the given
boundary.

## Main results

* `Knot.Tube.SpaceReading.exists_chain_twist`: the change of the degree.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Set Function Metric Filter Canon Canon.FieldDegree Manifold3.IsChargeStructure

namespace Knot.Tube

/-- A point of a boundary torus is not inside the exterior. -/
theorem apply_notMem_interior_exterior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {L : Link (𝓡 3) M n} (T : Tube L) (j : Fin n) (x : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    T j (x, w) ∉ interior T.exterior := fun h => by
  have hc : ContinuousAt (fun r : ℝ => T j (x, (r : ℂ) * w)) 1 :=
    ((T.continuous j).comp (by fun_prop)).continuousAt
  have hmem : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), T j (x, (r : ℂ) * w) ∈ T.exterior :=
    hc.eventually_mem (mem_interior_iff_mem_nhds.1 (by simpa using h))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  set r : ℝ := max 0 (1 - δ / 2)
  have hr : |r - 1| < δ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (max_le zero_le_one (by linarith)))]
    simp only [r]
    rcases max_cases (0 : ℝ) (1 - δ / 2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;> linarith
  refine hball (show dist r 1 < δ from hr) (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, ?_⟩, rfl⟩)
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hw, mul_one,
    Real.norm_of_nonneg (le_max_left _ _)]
  exact max_lt one_pos (by linarith)

namespace SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Twisting raises the degree on a chain by the linking number.** -/
theorem exists_chain_twist
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {k : Fin n → ℤ} (hk : HasLinkingVector L l k) (V : Tube l)
    (hp : ∀ t, l 0 t ≠ S.toDiffeo.symm spherePole)
    {ū uo tw : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hh : HomologousOn (range fun j => collar T j 1) T.exterior ū uo)
    (htw : IsRelativeOn (range fun j => collar T j 1) T.exterior tw)
    (h : IsTwistOn T.exterior V uo tw) {β : ℝ} (hβ : β < 0)
    (hū : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (ū (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * (β : ℂ)))
    (i : Fin n) (c : Fin S.link.numComponents → ℤ)
    {S₀ : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS₀ : S₀ ∈ chainsWithin S.spaceExterior 2)
    (hS₀b : singularBoundary _ 1 S₀ = tubeBoundary g.tubes (S.index i) c (1 / 8)) :
    ∃ Sc ∈ chainsWithin S.spaceExterior 2,
      singularBoundary _ 1 Sc = tubeBoundary g.tubes (S.index i) c (1 / 8) ∧
      HasDegree (degreeClass (fieldPush (S.read tw) 2 Sc) -
        degreeClass (fieldPush (S.read uo) 2 Sc)) (k i) := by
  obtain ⟨C, τ, ε, κ, hε, hκ, hτ, hC, hlt, hread⟩ := S.exists_readKnot V hp
  let ζ : ℂ → ℂ := fun z => (ε : ℂ) * radialShrink κ (conj z)
  have hmap : ∀ j t z, S.spaceMap (τ j (t, z)) = V 0 (-(2 * π * t), ζ z) := fun j t z => by
    rw [spaceMap, hread, Diffeomorph.symm_apply_apply]
  have hclosed : ∀ (t : ℝ) (z : ℂ), V 0 (-(2 * π * t), ζ z) ∈ V.closedTube := fun t z =>
    mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hlt _).le⟩, rfl⟩
  have hint : ∀ j t z, S.spaceMap (τ j (t, z)) ∈ interior T.exterior := fun j t z =>
    hmap j t z ▸ h.1 (hclosed t z)
  have hin : ∀ j t z, ‖z‖ < 1 → τ j (t, z) ∈ S.spaceExterior := fun j t z _ =>
    interior_subset (s := T.exterior) (hint j t z)
  have hrim : ∀ a x j (p : ℝ × ℂ), τ j p ≠ g.rimLoop (S.index i) (1 / 8) a x := by
    intro a x j p e
    obtain ⟨j', b, w, hw, e'⟩ := S.exists_spaceMap_rimLoop g (S.index i) a x
    have hm := hint j p.1 p.2
    rw [show τ j (p.1, p.2) = g.rimLoop (S.index i) (1 / 8) a x from e, e'] at hm
    exact T.apply_notMem_interior_exterior j' b hw hm
  -- the differential of the tube in the coordinates of the tube of the knot
  have hline : ∀ j t z (γ : ℝ → ℝ × ℂ) (δ : ℝ × ℂ) (a : ℝ) (η : ℂ), γ 0 = (t, z) →
      HasDerivAt γ δ 0 → HasDerivAt (fun x => (-(2 * π * (γ x).1), ζ (γ x).2)) (a, η) 0 →
      differential (𝓡 3) (𝓡 3) S.spaceMap (τ j (t, z)) (fderiv ℝ (τ j) (t, z) δ) =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * t), ζ z) (a, η) :
          EuclideanSpace ℝ (Fin 3)) := by
    intro j t z γ δ a η hγ0 hγ hη
    have hτd : HasDerivAt (fun x => τ j (γ x)) (fderiv ℝ (τ j) (t, z) δ) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (hγ0.symm ▸ ((hτ.smooth j).differentiable (by simp)
        (t, z)).hasFDerivAt : HasFDerivAt (τ j) (fderiv ℝ (τ j) (t, z)) (γ 0)) hγ
    have hS : HasMFDerivAt (𝓡 3) (𝓡 3) S.spaceMap (τ j (γ 0))
        (differential (𝓡 3) (𝓡 3) S.spaceMap (τ j (γ 0))) :=
      ((S.isLocalDiffeomorphAt_spaceMap _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hV : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * (γ 0).1), ζ (γ 0).2)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * (γ 0).1), ζ (γ 0).2)) :=
      ((V.contMDiff_self 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 := HasMFDerivAt.comp (0 : ℝ) hS hτd.hasFDerivAt.hasMFDerivAt
    have h2 := HasMFDerivAt.comp (0 : ℝ) hV hη.hasFDerivAt.hasMFDerivAt
    rw [show S.spaceMap ∘ (fun x => τ j (γ x)) =
      (fun q => V 0 q) ∘ fun x => (-(2 * π * (γ x).1), ζ (γ x).2) from
        funext fun x => hmap j (γ x).1 (γ x).2] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    rw [hγ0] at h3
    have h4 : differential (𝓡 3) (𝓡 3) S.spaceMap (τ j (t, z))
        ((1 : ℝ) • fderiv ℝ (τ j) (t, z) δ) = (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
          (-(2 * π * t), ζ z) ((1 : ℝ) • (a, η)) : EuclideanSpace ℝ (Fin 3)) := h3
    rwa [one_smul, one_smul] at h4
  set c₀ : ℝ := (2 * π)⁻¹
  have haxial : ∀ j t z, differential (𝓡 3) (𝓡 3) S.spaceMap (τ j (t, z))
      (fderiv ℝ (τ j) (t, z) (c₀, 0)) = (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
        (-(2 * π * t), ζ z) (-1, 0) : EuclideanSpace ℝ (Fin 3)) := by
    intro j t z
    refine hline j t z (fun x => (t + x * c₀, z)) _ _ _ (by simp)
      (((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₀).const_add t :
        HasDerivAt (fun x : ℝ => t + x * c₀) c₀ 0)).prodMk (hasDerivAt_const _ _)) ?_
    have h1 : HasDerivAt (fun x : ℝ => -(2 * π * (t + x * c₀))) (-1) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const c₀).const_add t).const_mul (2 * π)).neg
      exact this.congr_deriv (by simp only [c₀, one_mul]; field_simp)
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) (ζ z))
  let q : ℂ → ℝ := fun z => 1 + κ * Complex.normSq z
  have hq : ∀ z, 0 < q z := fun z => by
    have := mul_nonneg hκ.le (Complex.normSq_nonneg z)
    simp only [q]
    linarith
  have hradial : ∀ j t z, differential (𝓡 3) (𝓡 3) S.spaceMap (τ j (t, z))
      (fderiv ℝ (τ j) (t, z) (0, z)) = (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
        (-(2 * π * t), ζ z) (0, (((q z)⁻¹ : ℝ) : ℂ) * ζ z) : EuclideanSpace ℝ (Fin 3)) := by
    intro j t z
    refine hline j t z (fun x => (t, z + (x : ℂ) * z)) _ _ _ (by simp)
      ((hasDerivAt_const _ _).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add z)) ?_
    refine (hasDerivAt_const (0 : ℝ) (-(2 * π * t))).prodMk ?_
    have e : ∀ x : ℝ, ζ (z + (x : ℂ) * z) =
        (((1 + x) * √(q z) / √(1 + κ * ((1 + x) ^ 2 * Complex.normSq z)) : ℝ) : ℂ) * ζ z := by
      intro x
      have h1 : conj (z + (x : ℂ) * z) = ((1 + x : ℝ) : ℂ) * conj z := by
        simp [Complex.conj_ofReal]
        ring
      have h2 : √(q z) ≠ 0 := (Real.sqrt_pos.2 (hq z)).ne'
      have h1' : Complex.normSq (z + (x : ℂ) * z) = (1 + x) ^ 2 * Complex.normSq z := by
        rw [show z + (x : ℂ) * z = ((1 + x : ℝ) : ℂ) * z by push_cast; ring, map_mul,
          Complex.normSq_ofReal, sq]
      simp only [ζ, radialShrink, Complex.normSq_conj, h1', Complex.real_smul]
      rw [h1]
      push_cast
      have h2' : ((√(q z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
      field_simp [h2']
      simp only [q] at h2' ⊢
      rw [mul_div_mul_right _ _ h2']
    simp only [e]
    refine HasDerivAt.mul_const (HasDerivAt.ofReal_comp ?_) _
    have hN : HasDerivAt (fun x : ℝ => 1 + κ * ((1 + x) ^ 2 * Complex.normSq z))
        (κ * (2 * Complex.normSq z)) 0 := by
      simpa using (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
        (Complex.normSq z)).const_mul κ).const_add 1
    have hs0 : (1 : ℝ) + κ * ((1 + (0 : ℝ)) ^ 2 * Complex.normSq z) = q z := by simp [q]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const √(q z)).div
      (hN.sqrt (by rw [hs0]; exact (hq z).ne')) (by rw [hs0]; exact (Real.sqrt_pos.2 (hq z)).ne')
    refine hd.congr_deriv ?_
    simp only [id_eq, hs0, Real.sq_sqrt (hq z).le]
    have hs : √(q z) ≠ 0 := (Real.sqrt_pos.2 (hq z)).ne'
    field_simp [(hq z).ne']
    simp only [q]
    rw [Real.sq_sqrt (hq z).le]
    ring
  -- the field turned in the tube of the read knot
  let ρ : ℂ → ℝ := fun z => max 0 (min 1 (3 - 4 * ‖z‖))
  have hρ : ∀ z, ρ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let F : Fin C.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun j p =>
    (Real.cos (π * ρ p.2) - 1) • fderiv ℝ (τ j) p (c₀, 0) +
      Real.sin (π * ρ p.2) • fderiv ℝ (τ j) p (0, p.2)
  have hFper : ∀ j t z, F j (t + 1, z) = F j (t, z) := fun j t z => by
    simp only [F, hτ.fderiv_add_one]
  have hF0 : ∀ j p, 3 / 4 ≤ ‖p.2‖ → F j p = 0 := fun j p hp' => by
    have : ρ p.2 = 0 := by
      show max 0 (min 1 (3 - 4 * ‖p.2‖)) = 0
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [F, this]
  have hFc : ∀ j, Continuous (F j) := fun j => by
    have hd := (hτ.smooth j).continuous_fderiv (by simp)
    exact (((Real.continuous_cos.comp (by fun_prop)).sub continuous_const).smul
      (hd.clm_apply continuous_const)).add ((Real.continuous_sin.comp (by fun_prop)).smul
        (hd.clm_apply (continuous_const.prodMk continuous_snd)))
  set E := Canon.Link.tubeExtend τ F 0
  have hf : ContinuousOn (S.read uo) S.spaceExterior := S.continuousOn_read hh.2.1.1
  set f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => S.read uo y + E y
  have hf' : ContinuousOn f' S.spaceExterior :=
    hf.add (hτ.continuous_tubeExtend hFper hFc hF0).continuousOn
  have hlong : ∀ j t z, S.read uo (τ j (t, z)) = fderiv ℝ (τ j) (t, z) (c₀, 0) := by
    intro j t z
    refine (bijective_differential (S.isLocalDiffeomorphAt_spaceMap (τ j (t, z))) (by simp)).1 ?_
    rw [haxial, S.differential_read]
    exact ((congrArg (fun w => (uo w : EuclideanSpace ℝ (Fin 3))) (hmap j t z)).trans
      ((h.2.1 _ _ (hlt _).le).1.trans (mfderiv_prod_eq_self _ _ _ _)))
  have hf'τ : ∀ j t z, f' (τ j (t, z)) = Real.cos (π * ρ z) • fderiv ℝ (τ j) (t, z) (c₀, 0) +
      Real.sin (π * ρ z) • fderiv ℝ (τ j) (t, z) (0, z) := fun j t z => by
    show S.read uo _ + E _ = _
    rw [hlong, show E (τ j (t, z)) = F j (t, z) from hτ.tubeExtend_apply hFper j (t, z)]
    simp only [F, sub_smul, one_smul]
    abel
  have hoff : ∀ y, (∀ j t z, ‖z‖ ≤ 3 / 4 → y ≠ τ j (t, z)) → f' y = S.read uo y := fun y hy => by
    show S.read uo y + E y = _
    rw [show E y = 0 from ?_, add_zero]
    by_cases hy' : ∃ j p, τ j p = y
    · obtain ⟨j, ⟨t, z⟩, rfl⟩ := hy'
      rw [show E (τ j (t, z)) = F j (t, z) from hτ.tubeExtend_apply hFper j (t, z)]
      exact hF0 j _ (not_lt.1 fun hlt' => hy j t z hlt'.le rfl)
    · push Not at hy'
      exact Canon.Link.tubeExtend_of_notMem hy'
  have hne : ∀ y ∈ S.spaceExterior, S.read uo y ≠ 0 := fun y hy =>
    S.read_ne_zero (hh.2.1.2.1 _ hy)
  have hne' : ∀ y ∈ S.spaceExterior, f' y ≠ 0 := by
    intro y hy
    by_cases hy' : ∀ j t z, ‖z‖ ≤ 3 / 4 → y ≠ τ j (t, z)
    · rw [hoff y hy']
      exact hne y hy
    push Not at hy'
    obtain ⟨j, t, z, -, rfl⟩ := hy'
    rw [hf'τ, ← map_smul, ← map_smul, ← map_add]
    intro h0
    have h1 := (hτ.deriv_bijective j (t, z)).1 (h0.trans (map_zero _).symm)
    simp [Prod.ext_iff, c₀, Real.pi_ne_zero] at h1
    rcases h1 with ⟨h1, h2 | h2⟩
    · have := Real.sin_sq_add_cos_sq (π * ρ z)
      rw [h1, show Real.sin (π * ρ z) = 0 by exact_mod_cast h2] at this
      norm_num at this
    · subst h2
      simp [ρ] at h1
  -- the chain
  have hzc : tubeBoundary g.tubes (S.index i) c (1 / 8) ∈ chainsWithin (S.spaceExterior \
      ⋃ j, τ j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 4))) 1 := by
    rw [g.tubeBoundary_eq_rimSum]
    refine sum_mem fun a _ => zsmul_mem (pushChain_mem _ (B := S.spaceExterior \
      ⋃ j, τ j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 4))) (fun x => ⟨S.rimLoop_mem g _ a x,
      fun hm => ?_⟩) _) _
    obtain ⟨j, p, -, e⟩ := mem_iUnion.1 hm
    exact hrim a x j p e
  have hzC : tubeBoundary g.tubes (S.index i) c (1 / 8) ∈ chainsWithin C.complement 1 :=
    chainsWithin_mono (fun y hy hm => hy.2 (by
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨j, (t, 0), ⟨trivial, Metric.mem_closedBall_self (by norm_num)⟩,
        hτ.core j t⟩)) hzc
  obtain ⟨y, hy⟩ : ∃ y : singularChains C.complement 1,
      pushChain (subtypeInclusion C.complement) 1 y =
        tubeBoundary g.tubes (S.index i) c (1 / 8) :=
    ⟨_, pushChain_chainRestriction hzC⟩
  obtain ⟨Sc, hSc, hScb, hdeg⟩ := exists_hasDegree_twist C hτ hf hf' hne hne' hin
    (c := c₀) (by positivity) (fun j t z _ => hlong j t z)
    (fun j t z _ => by rw [hf'τ, hlong]) (fun y _ => hoff y) y hy hzc hS₀ hS₀b
  refine ⟨Sc, hSc, hScb, ?_⟩
  have hcurve : ∀ (j : Fin C.numComponents) (t : ℝ),
      Canon.toSphereThree (C.curve j t) = S.toDiffeo (l 0 (-(2 * π * t))) := fun j t => by
    rw [← hτ.core, hread, map_zero, radialShrink_zero, mul_zero, V.core]
  rw [S.neg_sum_linkingCocycle_eq hk (fun t => h.1 (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _,
    Metric.mem_closedBall_self zero_le_one⟩, V.core 0 t⟩)) hp hC hcurve i c hy] at hdeg
  -- the segments to the twisted field
  suffices hseg : degreeClass (fieldPush f' 2 Sc) - degreeClass (fieldPush (S.read tw) 2 Sc) = 0 by
    rwa [sub_eq_zero.1 hseg] at hdeg
  have hrtw : ContinuousOn (S.read tw) S.spaceExterior := S.continuousOn_read htw.1
  let cl : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  let H : C(↥S.spaceExterior × ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun r => (1 - cl r.2) • S.read tw r.1 + cl r.2 • f' r.1,
      ((continuous_const.sub (hclc.comp continuous_snd)).smul
        (hrtw.domRestrict.comp continuous_fst)).add
        ((hclc.comp continuous_snd).smul (hf'.domRestrict.comp continuous_fst))⟩
  have htwV : ∀ (x : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (tw (V 0 (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (x, w) (Real.cos (π * ‖w‖),
        ((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := fun x w hw =>
    (h.2.1 x w hw).2.trans (mfderiv_prod_eq_self _ _ _ _)
  have hH : ∀ r, H r ≠ 0 := by
    rintro ⟨⟨y, hy⟩, t⟩ (e : (1 - cl t) • S.read tw y + cl t • f' y = 0)
    have hlam := hcl t
    set lam := cl t
    rcases eq_or_lt_of_le hlam.2 with h1 | h1
    · rw [h1, sub_self, zero_smul, one_smul, zero_add] at e
      exact hne' y hy e
    have hd := congrArg (differential (𝓡 3) (𝓡 3) S.spaceMap y) e
    rw [map_add, map_smul, map_smul, map_zero, S.differential_read] at hd
    by_cases hy' : ∃ j t z, ‖z‖ ≤ 3 / 4 ∧ y = τ j (t, z)
    · obtain ⟨j, t', z, -, rfl⟩ := hy'
      rw [hf'τ, map_add, map_smul, map_smul, haxial, hradial, hmap,
        htwV _ _ (hlt _).le] at hd
      set D := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * t'), ζ z) :
        ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      have hD : Injective D := fun a b hab => V.mfderiv_injective 0 (-(2 * π * t'), ζ z)
        ((mfderiv_prod_eq_self _ _ _ _).trans (hab.trans (mfderiv_prod_eq_self _ _ _ _).symm))
      have hlin : ∀ (r r' : ℝ) (a b : ℝ × ℂ), D (r • a + r' • b) = r • D a + r' • D b :=
        fun r r' a b => (D.map_add _ _).trans
          (congrArg₂ (· + ·) (D.map_smul _ _) (D.map_smul _ _))
      have h0 : (1 - lam) • (Real.cos (π * ‖ζ z‖),
            ((Real.sin (π * ‖ζ z‖) / ‖ζ z‖ : ℝ) : ℂ) * ζ z) +
          lam • (Real.cos (π * ρ z) • ((-1 : ℝ), (0 : ℂ)) +
            Real.sin (π * ρ z) • ((0 : ℝ), (((q z)⁻¹ : ℝ) : ℂ) * ζ z)) = 0 :=
        hD (((hlin _ _ _ _).trans (congrArg₂ (· + ·) rfl
          (congrArg (fun v => lam • v) (hlin _ _ _ _)))).trans (hd.trans (map_zero D).symm))
      rcases eq_or_ne z 0 with rfl | hz
      · have := congrArg Prod.fst h0
        simp [ζ, ρ] at this
      have hζ0 : ζ z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (smul_ne_zero
        (inv_ne_zero (Real.sqrt_pos.2 (by
          have := mul_nonneg hκ.le (Complex.normSq_nonneg (conj z))
          linarith)).ne') (star_ne_zero.2 hz))
      have h2 := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_zero,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← add_mul, ← Complex.ofReal_add,
        mul_eq_zero, hζ0, or_false, Complex.ofReal_eq_zero] at h2
      have hn : 0 < ‖ζ z‖ := norm_pos_iff.2 hζ0
      have hs1 : 0 < Real.sin (π * ‖ζ z‖) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hn) (mul_lt_of_lt_one_right Real.pi_pos (hlt _))
      have hs2 : 0 ≤ Real.sin (π * ρ z) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (hρ z).1) (mul_le_of_le_one_right Real.pi_pos.le (hρ z).2)
      nlinarith [mul_pos (sub_pos.2 h1) (div_pos hs1 hn),
        mul_nonneg hlam.1 (mul_nonneg hs2 (inv_nonneg.2 (hq z).le))]
    push Not at hy'
    rw [hoff y hy', S.differential_read] at hd
    by_cases hV : S.spaceMap y ∈ V.closedTube
    · obtain ⟨j, ⟨x, w⟩, ⟨-, hw⟩, ew⟩ := mem_iUnion.1 hV
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [mem_closedBall_zero_iff] at hw
      rw [← ew, htwV x w hw, (h.2.1 x w hw).1.trans (mfderiv_prod_eq_self _ _ _ _)] at hd
      set D := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (x, w) :
        ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      have hD : Injective D := fun a b hab => V.mfderiv_injective 0 (x, w)
        ((mfderiv_prod_eq_self _ _ _ _).trans (hab.trans (mfderiv_prod_eq_self _ _ _ _).symm))
      have hlin : ∀ (r r' : ℝ) (a b : ℝ × ℂ), D (r • a + r' • b) = r • D a + r' • D b :=
        fun r r' a b => (D.map_add _ _).trans
          (congrArg₂ (· + ·) (D.map_smul _ _) (D.map_smul _ _))
      have h0 : (1 - lam) • (Real.cos (π * ‖w‖), ((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) +
          lam • ((-1 : ℝ), (0 : ℂ)) = 0 :=
        hD ((hlin _ _ _ _).trans (hd.trans (map_zero D).symm))
      rcases eq_or_ne w 0 with rfl | hw0
      · let j₀ : Fin C.numComponents := ⟨0, by omega⟩
        refine hy' j₀ (-(x / (2 * π))) 0 (by norm_num)
          (Canon.toSphereThree_injective (S.toDiffeo.symm.injective ?_))
        show S.spaceMap y = S.spaceMap (τ j₀ (-(x / (2 * π)), 0))
        rw [hmap, ← ew]
        congr 2
        · field_simp
        · simp [ζ]
      rcases eq_or_lt_of_le hw with hw1 | hw1
      · have := congrArg Prod.fst h0
        simp [hw1] at this
        linarith
      have h2 := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.snd_zero,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_eq_zero, hw0, or_false,
        Complex.ofReal_eq_zero] at h2
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hs1 : 0 < Real.sin (π * ‖w‖) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hn) (mul_lt_of_lt_one_right Real.pi_pos hw1)
      rcases h2 with h2 | h2
      · linarith
      · exact (div_pos hs1 hn).ne' h2
    · rw [h.2.2 _ hy hV] at hd
      refine hne y hy ?_
      refine (bijective_differential (S.isLocalDiffeomorphAt_spaceMap y) (by simp)).1 ?_
      refine (S.differential_read uo y).trans ((Eq.trans ?_ hd).trans (map_zero _).symm)
      show (uo (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) =
        (1 - lam) • (uo (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) +
          lam • (uo (S.spaceMap y) : EuclideanSpace ℝ (Fin 3))
      module
  let lo : Option (Fin S.link.numComponents) → C(Circle, ↥S.spaceExterior) := fun a =>
    ⟨fun x => ⟨g.rimLoop (S.index i) (1 / 8) a x, S.rimLoop_mem g _ a x⟩,
      (g.rimLoop (S.index i) (1 / 8) a).continuous.subtype_mk _⟩
  rw [g.degreeClass_sub_eq_rimSum (S.index i) c H hH (f := S.read tw) (f' := f')
    (fun y => show (1 - cl 0) • S.read tw y.1 + cl 0 • f' y.1 = S.read tw y.1 by simp [cl])
    (fun y => show (1 - cl 1) • S.read tw y.1 + cl 1 • f' y.1 = f' y.1 by simp [cl])
    hSc hScb lo (fun _ _ => rfl)]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨F₁, hF₁, hout, h01⟩ := hh.2.2 _ S.pole_mem_exterior
  rw [connectedComponentIn_exterior (T := T) S.pole_mem_exterior] at hF₁ hout h01
  have hR : ∀ y ∈ S.spaceExterior, S.spaceMap y ∈ T.exterior \ {S.toDiffeo.symm spherePole} :=
    fun y hy => ⟨hy, S.spaceMap_ne_pole y⟩
  obtain ⟨G, hG, hGe⟩ := S.exists_readFamily hF₁ (fun t ht => (hout t ht).1) hR
  have hβ0 : rimVec β 0 ≠ 0 := fun hv => by
    have h' := congrArg Complex.re (vec_eq_zero.1 hv).2
    simp at h'
    linarith
  rw [cylinderClass_eq_zero_of_constant (T := g.rimFrame (S.index i)
      (show (0 : ℝ) < 1 / 8 by norm_num) a) (A := G.comp ((lo a).prodMap (ContinuousMap.id ℝ)))
    (g.isFrame_rimFrame _ _ a) (fun r => hG _) hβ0 (fun x => ?_) (fun x t => ?_)
    singularBoundary_circleCycle, smul_zero]
  · refine (hGe (lo a x) 0 ⟨le_rfl, zero_le_one⟩).trans ?_
    rw [S.read_congr (h01 _ (hR _ (lo a x).2)).1]
    exact S.read_rimLoop_of_torus g (S.index i) hs hū a x
  · have hnotτ := hrim a x
    have h1 : f' (lo a x) = S.read uo (lo a x) :=
      hoff _ fun j t z _ e => hnotτ j (t, z) e.symm
    have h2 : S.read tw (lo a x) = S.read uo (lo a x) := by
      refine S.read_congr (h.2.2 _ (lo a x).2 fun hV => ?_)
      obtain ⟨j', b, w, hw, e'⟩ := S.exists_spaceMap_rimLoop g (S.index i) a x
      exact T.apply_notMem_interior_exterior j' b hw (e' ▸ h.1 hV)
    show (1 - cl t) • S.read tw (lo a x) + cl t • f' (lo a x) = G (lo a x, 1)
    rw [h1, h2, ← add_smul, sub_add_cancel, one_smul, hGe (lo a x) 1 ⟨zero_le_one, le_rfl⟩]
    exact (S.read_congr (h01 _ (hR _ (lo a x).2)).2).symm

end SpaceReading

end Knot.Tube
