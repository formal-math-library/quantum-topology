import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Trace
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Two spheres made transverse off the knot

In the tubes the disc over a point of the core and the helicoid which is the trace of a dual disc
are transverse, the winding of the framing being nonzero. Outside, the sphere in the source is
shifted along its collar by `t • χ`, where `χ` vanishes exactly on a tube of radius two and `t` is a
regular value of the height over the old sphere, divided by `χ`, on the dual one.

## Main results

* `Canon.SpherePair.Gluing.exists_transverse_level`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

/-- The round two-sphere. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The model tube with an angle for the circle. -/
private def angleTube {M : Type*} (f : Circle × ℂ → M) (p : ℝ × ℂ) : M := f (Circle.exp p.1, p.2)

private lemma isLocalDiffeomorph_angleTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (angleTube f) := fun p => by
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (Prod.map Circle.exp id) p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (TQFT.isLocalDiffeomorph_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)
  exact h.comp _ _ (hf _)

/-- The height over a sphere meeting all of a tube in discs grows only along the core. -/
private lemma exists_hasFDerivAt_side {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (L : SphereLevel f)
    (hL : ∀ z w, L.side (f (z, w)) = 0 ↔ z ∈ L.points) {p : ℝ × ℂ}
    (hp : Circle.exp p.1 ∈ L.points) :
    ∃ a ≠ (0 : ℝ), HasFDerivAt (fun q => L.side (angleTube f q))
      (a • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG := isLocalDiffeomorph_angleTube hf p
  have h0 : L.side (angleTube f p) = 0 := (hL _ _).2 hp
  obtain ⟨⟨y, s⟩, hys⟩ := L.mem_range_of_side_eq_zero h0
  have hd : DifferentiableAt ℝ (fun q => L.side (angleTube f q)) p :=
    (contMDiffAt_iff_contDiffAt.1 ((L.contMDiffAt_side ⟨_, hys⟩).comp p hG.contMDiffAt))
      |>.differentiableAt hn
  set F := fderiv ℝ (fun q => L.side (angleTube f q)) p
  have hv : ∀ u : ℂ, F (0, u) = 0 := fun u => by
    have h1 : HasFDerivAt (fun v : ℂ => L.side (angleTube f (p.1, v)))
        (F.comp (.inr ℝ ℝ ℂ)) p.2 :=
      HasFDerivAt.comp (f := fun v : ℂ => (p.1, v)) p.2 hd.hasFDerivAt
        (hasFDerivAt_prodMk_right p.1 p.2)
    have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) p.2).congr_of_eventuallyEq
      (.of_forall fun v => (hL _ v).2 hp))
    exact DFunLike.congr_fun h2 u
  have hF : F = F (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℂ := by
    refine ContinuousLinearMap.ext fun ⟨t, u⟩ => ?_
    rw [show ((t, u) : ℝ × ℂ) = t • (1, 0) + (0, u) by simp, map_add, map_smul, hv]
    simp [mul_comm]
  refine ⟨F (1, 0), fun ha => ?_, hF ▸ hd.hasFDerivAt⟩
  -- the height is the parameter along the fibre of the collar
  set γ : ℝ → M := fun t => L.collar (y, s + t)
  have hγ0 : γ 0 = angleTube f p := by simp [γ, hys]
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := L.collar_isLocalDiffeomorph.contMDiff.comp
    (contMDiff_const.prodMk (contDiff_const.add contDiff_id).contMDiff)
  have hk : DifferentiableAt ℝ (hG.localInverse ∘ γ) 0 := by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).differentiableAt hn
    have h2 := hG.localInverse_contMDiffAt
    rw [← hγ0] at h2
    exact h2.comp 0 (hγs 0)
  have hev : (fun q => L.side (angleTube f q)) ∘ (hG.localInverse ∘ γ) =ᶠ[𝓝 0] fun t => s + t := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (angleTube f p)) := hγ0 ▸ hγs.continuous.continuousAt
    filter_upwards [ht.eventually hG.localInverse_eventuallyEq_right] with t ht
    show L.side (angleTube f (hG.localInverse (γ t))) = s + t
    rw [show angleTube f (hG.localInverse (γ t)) = γ t from ht, SphereLevel.side_collar]
  have hp0 : (hG.localInverse ∘ γ) 0 = p := by
    show hG.localInverse (γ 0) = p
    rw [hγ0]
    exact hG.localInverse_left_inv hG.localInverse_mem_target
  have := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hk.hasDerivAt hp0.symm).congr_of_eventuallyEq
    hev.symm |>.unique ((hasDerivAt_id (0 : ℝ)).const_add s)
  rw [show fderiv ℝ (fun q => L.side (angleTube f q)) p = F from rfl, hF, ha] at this
  simp at this

/-- The point of the sphere under a point of the collar. -/
private def foot {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {f : Circle × ℂ → M} (L : SphereLevel f) : M → Sph :=
  haveI : Nonempty Sph := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  Function.extend L.collar Prod.fst fun _ => Classical.arbitrary _

namespace Gluing

variable (S : Gluing)

/-- In the tubes a disc and the helicoid of a dual disc are transverse. -/
private lemma surjective_pair_of_tube {L : SphereLevel S.tube} {Q : SphereLevel S.dualTube}
    (hQ : ∀ z w, Q.side (S.dualTube (z, w)) = 0 ↔ z ∈ Q.points) {θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    {a : ℝ} (ha : a ≠ 0)
    (hL : HasFDerivAt (fun q => L.side (angleTube S.tube q))
      (a • ContinuousLinearMap.fst ℝ ℝ ℂ) (θ, w))
    (hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y)))
      (angleTube S.tube (θ, w)))
    (h0 : Q.side (S.map (angleTube S.tube (θ, w))) = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y)))
      (angleTube S.tube (θ, w))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H : ℝ × ℂ → ℝ × ℝ := fun q =>
    (L.side (angleTube S.tube q), Q.side (S.map (angleTube S.tube q)))
  have hG := (isLocalDiffeomorph_angleTube S.tube_isLocalDiffeomorph) (θ, w)
  have hH : DifferentiableAt ℝ H (θ, w) := mdifferentiableAt_iff_differentiableAt.1
    (hmd.comp (θ, w) (hG.mdifferentiableAt hn))
  -- where the map takes the tube
  have hmap : ∀ x : ℝ, ∀ t : ℝ, S.map (angleTube S.tube (x, w * Complex.exp (t * Complex.I))) =
      angleTube S.dualTube (x - S.framing * (w.arg + t), w * Complex.exp (t * Complex.I)) := by
    intro x t
    have hne : w * Complex.exp (t * Complex.I) ≠ 0 := mul_ne_zero hw (Complex.exp_ne_zero _)
    have harg : Circle.exp (w * Complex.exp (t * Complex.I)).arg = Circle.exp (w.arg + t) := by
      refine Circle.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) ?_)
      rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
        ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (w * Complex.exp (t * Complex.I))]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [angleTube, S.map_tube _ _ hne, harg, angleTube, zpow_neg, ← Circle.exp_intCast_mul,
      ← Circle.exp_neg, ← Circle.exp_add]
    rfl
  have hq : Circle.exp (θ - S.framing * w.arg) ∈ Q.points := by
    have h1 := hmap θ 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h1
    rw [h1] at h0
    exact (hQ _ _).1 h0
  obtain ⟨b, hb, hQd⟩ := exists_hasFDerivAt_side S.dualTube_isLocalDiffeomorph Q hQ
    (p := (θ - S.framing * w.arg, w)) hq
  -- along the core
  have hcore : fderiv ℝ H (θ, w) (1, 0) = (a, b) := by
    have hc : HasDerivAt (fun x : ℝ => (x, w)) ((1 : ℝ), (0 : ℂ)) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ w)
    have h1 := hH.hasFDerivAt.comp_hasDerivAt_of_eq θ hc rfl
    have h2 : HasDerivAt (fun x : ℝ => (L.side (angleTube S.tube (x, w)),
        Q.side (angleTube S.dualTube (x - S.framing * w.arg, w)))) (a, b) θ := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa [Function.comp_def] using hL.comp_hasDerivAt_of_eq θ hc rfl
      · simpa [Function.comp_def] using hQd.comp_hasDerivAt_of_eq θ
          (((hasDerivAt_id θ).sub_const _).prodMk (hasDerivAt_const θ w)) rfl
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun x => Prod.ext rfl ?_))
    have h3 := hmap x 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h3
    exact congrArg Q.side h3
  -- along the meridian
  have hmer : fderiv ℝ H (θ, w) (0, w * Complex.I) = (0, b * -(S.framing : ℝ)) := by
    have hu : HasDerivAt (fun t : ℝ => w * Complex.exp (t * Complex.I)) (w * Complex.I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul w
    have hc : HasDerivAt (fun t : ℝ => (θ, w * Complex.exp (t * Complex.I)))
        ((0 : ℝ), w * Complex.I) 0 := (hasDerivAt_const 0 θ).prodMk hu
    have h1 := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    have h2 : HasDerivAt (fun t : ℝ =>
        (L.side (angleTube S.tube (θ, w * Complex.exp (t * Complex.I))),
        Q.side (angleTube S.dualTube (θ - S.framing * (w.arg + t),
          w * Complex.exp (t * Complex.I))))) ((0 : ℝ), b * -(S.framing : ℝ)) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · simpa [Function.comp_def] using hL.comp_hasDerivAt_of_eq 0 hc (by simp)
      · have hx : HasDerivAt (fun t : ℝ => θ - S.framing * (w.arg + t)) (-(S.framing : ℝ)) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add w.arg).const_mul
            (S.framing : ℝ)).const_sub θ
        simpa [Function.comp_def] using hQd.comp_hasDerivAt_of_eq 0 (hx.prodMk hu) (by simp)
    exact h1.unique (h2.congr_of_eventuallyEq
      (.of_forall fun t => Prod.ext rfl (congrArg Q.side (hmap θ t))))
  have hs : Surjective (fderiv ℝ H (θ, w)) := fun ⟨p, q⟩ => by
    refine ⟨(p / a) • ((1 : ℝ), (0 : ℂ)) +
      ((q - p / a * b) / (b * -(S.framing : ℝ))) • ((0 : ℝ), w * Complex.I), ?_⟩
    have hbn : b * -(S.framing : ℝ) ≠ 0 :=
      mul_ne_zero hb (neg_ne_zero.2 (Int.cast_ne_zero.2 S.framing_ne_zero))
    rw [map_add, map_smul, map_smul, hcore, hmer, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · simp [ha]
    · simp only [smul_eq_mul, div_mul_cancel₀ _ hbn]
      ring
  rw [← mfderiv_eq_fderiv, show H = (fun y => (L.side y, Q.side (S.map y))) ∘ angleTube S.tube
    from rfl, mfderiv_comp _ hmd (hG.mdifferentiableAt hn)] at hs
  exact Surjective.of_comp hs

/-- **Two spheres made transverse.** If two spheres meet all of their tubes in discs, then the one
in the source may be moved by a homeomorphism, keeping its points, to meet the trace of the other
transversally off the knot. -/
theorem exists_transverse_level (L : SphereLevel S.tube) (Q : SphereLevel S.dualTube)
    (hL : ∀ z w, L.side (S.tube (z, w)) = 0 ↔ z ∈ L.points)
    (hQ : ∀ z w, Q.side (S.dualTube (z, w)) = 0 ↔ z ∈ Q.points) :
    ∃ L' : SphereLevel S.tube, L'.points = L.points ∧
      (∃ Ψ : S.source.carrier ≃ₜ S.source.carrier,
        range (fun y => L'.collar (y, 0)) = Ψ '' range fun y => L.collar (y, 0)) ∧
      ∀ x ∉ coreCircle S.tube, L'.side x = 0 → Q.side (S.map x) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L'.side y, Q.side (S.map y))) x) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : CompactSpace Sph := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : Nonempty Sph := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hLc : Continuous fun y => L.collar (y, (0 : ℝ)) :=
    L.collar_isOpenEmbedding.continuous.comp (Continuous.prodMk_left 0)
  -- a function on the sphere vanishing exactly on a wide tube
  set T := S.tube '' (univ ×ˢ closedBall (0 : ℂ) 2)
  set O := S.tube '' (univ ×ˢ ball (0 : ℂ) 2)
  set K₁ := S.tube '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hT : IsClosed T := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    S.tube_isOpenEmbedding.continuous).isClosed
  have hK₁ : IsClosed K₁ := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    S.tube_isOpenEmbedding.continuous).isClosed
  have hO : IsOpen O := S.tube_isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  obtain ⟨χ, hχ, hχr, hχs, -⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) (𝓡 2)
    (hT.isOpen_compl.preimage hLc) (isClosed_empty (X := Sph)) (empty_subset _)
  have hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y => hχr (mem_range_self y)
  have hχ0 : ∀ y, χ y = 0 ↔ L.collar (y, 0) ∈ T := fun y => by
    have := Set.ext_iff.1 hχs y
    rw [mem_support, mem_preimage, mem_compl_iff] at this
    exact not_iff_not.1 this
  obtain ⟨δ, hδ, hoff⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      ∀ y ∈ {y | L.collar (y, 0) ∉ O}, L.collar (y, s) ∉ K₁ := by
    have hK : IsCompact {y | L.collar (y, 0) ∉ O} :=
      (hO.isClosed_compl.preimage hLc).isCompact
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ {y | L.collar (y, 0) ∉ O}, L.collar (y, s) ∉ K₁ := by
      refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
      have hc : Continuous fun q : ℝ × Sph => L.collar (q.2, q.1) :=
        L.collar_isOpenEmbedding.continuous.comp continuous_swap
      exact hc.continuousAt.eventually (hK₁.isOpen_compl.mem_nhds fun h => hy
        (image_mono (prod_mono_right (closedBall_subset_ball one_lt_two)) h))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ, hδ, fun s hs => h (by rwa [dist_zero_right])⟩
  -- the coordinates in the collar
  have hfoot : ∀ q, foot L (L.collar q) = q.1 :=
    L.collar_isOpenEmbedding.injective.extend_apply _ _
  have hfoots : ∀ x ∈ range L.collar, ContMDiffAt (𝓡 3) (𝓡 2) ∞ (foot L) x := by
    rintro _ ⟨q, rfl⟩
    exact (L.collar_isLocalDiffeomorph q).contMDiffAt_comp_iff_o.1
      (contMDiffAt_fst.congr_of_eventuallyEq (.of_forall hfoot))
  -- the dual sphere in the source, and the height over the old sphere divided by the function
  set ρ : Sph × ℝ → S.source.carrier := fun q => S.invMap (Q.collar q)
  set Ω₁ := {u : Sph | Q.collar (u, 0) ∈ (coreCircle S.dualTube)ᶜ}
  set Ω₂ := {u : Sph | u ∈ Ω₁ ∧ ρ (u, 0) ∈ range L.collar ∧ χ (foot L (ρ (u, 0))) ≠ 0}
  have hρ : ∀ u ∈ Ω₁, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ρ (u, 0) := fun u hu =>
    (S.contMDiffAt_invMap hu).comp (u, 0) (Q.collar_isLocalDiffeomorph (u, 0)).contMDiffAt
  have hρ0 : ∀ u ∈ Ω₁, ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun u => ρ (u, 0)) u := fun u hu =>
    ContMDiffAt.comp (g := ρ) (f := fun v : Sph => (v, (0 : ℝ))) u (hρ u hu)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hΩ₂ : IsOpen Ω₂ := isOpen_iff_mem_nhds.2 fun u ⟨hu, hr, hne⟩ => by
    have h1 : ∀ᶠ v in 𝓝 u, v ∈ Ω₁ := (S.symm.isOpen_compl_coreCircle.preimage
      (Q.collar_isOpenEmbedding.continuous.comp (Continuous.prodMk_left 0))).mem_nhds hu
    filter_upwards [h1, (hρ0 u hu).continuousAt.preimage_mem_nhds
      (L.collar_isOpenEmbedding.isOpen_range.mem_nhds hr),
      ((hχ.continuous.continuousAt).comp (ContinuousAt.comp (g := foot L) (f := fun v => ρ (v, 0))
        (hfoots _ hr).continuousAt (hρ0 u hu).continuousAt)).eventually_ne hne] with v hv hv' hv''
    exact ⟨hv, hv', hv''⟩
  set ξ : Sph → ℝ := fun u => χ (foot L (ρ (u, 0)))
  set g : Sph → ℝ := fun u => L.side (ρ (u, 0)) / ξ u
  have hξ : ∀ u ∈ Ω₂, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ ξ u := fun u hu =>
    (hχ _).comp u ((hfoots _ hu.2.1).comp u (hρ0 u hu.1))
  have hg : ∀ u ∈ Ω₂, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g u := fun u hu =>
    ((L.contMDiffAt_side hu.2.1).comp u (hρ0 u hu.1)).div₀ (hξ u hu) hu.2.2
  let U : TopologicalSpace.Opens Sph := ⟨Ω₂, hΩ₂⟩
  have : LocallyCompactSpace U := hΩ₂.locallyCompactSpace
  obtain ⟨t, ⟨ht₀, ht₁⟩, hreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (I := 𝓡 2) (F := U) (fun _ => BoundarylessManifold.isInteriorPoint)
    (f := fun u => g u.1) (fun u => (hg u.1 u.2).comp u contMDiff_subtype_val.contMDiffAt)
    (lt_min hδ one_pos)
  have htχ : ∀ y, |t * χ y| < δ ∧ |t * χ y| < 1 := fun y => by
    have h : |t * χ y| ≤ t := by
      rw [abs_mul, abs_of_pos ht₀, abs_of_nonneg (hχ01 y).1]
      exact mul_le_of_le_one_right ht₀.le (hχ01 y).2
    exact ⟨h.trans_lt (ht₁.trans_le (min_le_left _ _)),
      h.trans_lt (ht₁.trans_le (min_le_right _ _))⟩
  -- the shifted collar
  let τ : (Sph × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sph × ℝ) :=
    { toFun := fun q => (q.1, q.2 + t * χ q.1)
      invFun := fun q => (q.1, q.2 - t * χ q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_snd.add (contMDiff_const.mul (hχ.comp contMDiff_fst)))
      contMDiff_invFun := contMDiff_fst.prodMk
        (contMDiff_snd.sub (contMDiff_const.mul (hχ.comp contMDiff_fst))) }
  have hmid : ∀ y, L.collar (τ (y, 0)) = L.collar (y, t * χ y) := fun y =>
    congrArg L.collar (Prod.ext rfl (zero_add (t * χ y)))
  have htube : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 →
      (S.tube (z, w) ∈ range (fun y => L.collar (τ (y, 0))) ↔ z ∈ L.points) := by
    intro z w hw
    simp only [hmid]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨y, hy⟩
      by_cases hyO : L.collar (y, 0) ∈ O
      · have h0 : χ y = 0 :=
          (hχ0 y).2 (image_mono (prod_mono_right ball_subset_closedBall) hyO)
        rw [show (fun y => L.collar (y, t * χ y)) y = L.collar (y, t * χ y) from rfl, h0,
          mul_zero] at hy
        exact (L.tube_mem_middle_iff z w hw).1 ⟨y, hy⟩
      · exact absurd ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, hy.symm⟩
          (hoff _ (htχ y).1 y hyO)
    · obtain ⟨y, hy⟩ := (L.tube_mem_middle_iff z w hw).2 hz
      have h0 : χ y = 0 := (hχ0 y).2
        ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw.trans one_le_two)⟩, hy.symm⟩
      exact ⟨y, by simp only [h0, mul_zero]; exact hy⟩
  let L' : SphereLevel S.tube :=
    { collar := L.collar ∘ τ
      collar_isOpenEmbedding := L.collar_isOpenEmbedding.comp τ.toHomeomorph.isOpenEmbedding
      collar_isLocalDiffeomorph := fun q =>
        (τ.isLocalDiffeomorph q).comp _ _ (L.collar_isLocalDiffeomorph _)
      points := L.points
      one_lt_card_points := L.one_lt_card_points
      tube_mem_middle_iff := htube }
  have hside : ∀ x ∈ range L.collar, L'.side x = L.side x - t * χ (foot L x) := by
    rintro _ ⟨q, rfl⟩
    rw [hfoot, SphereLevel.side_collar]
    have := L'.side_collar (q.1, q.2 - t * χ q.1)
    rwa [show L'.collar (q.1, q.2 - t * χ q.1) = L.collar q from
      congrArg L.collar (Prod.ext rfl (sub_add_cancel q.2 (t * χ q.1)))] at this
  refine ⟨L', rfl, ?_, fun x hx hx0 hxQ => ?_⟩
  · -- a homeomorphism carrying the old sphere to the new one
    set φ : Sph × ℝ → Sph × ℝ := fun q => (q.1, q.2 + t * χ q.1 * max 0 (1 - |q.2|))
    have hmono : ∀ y, StrictMono fun s : ℝ => s + t * χ y * max 0 (1 - |s|) := fun y a b hab => by
      have h3 : |max 0 (1 - |a|) - max 0 (1 - |b|)| ≤ b - a := by
        rw [max_comm 0, max_comm 0]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [show 1 - |a| - (1 - |b|) = |b| - |a| by ring]
        exact (abs_abs_sub_abs_le_abs_sub b a).trans_eq (abs_of_pos (sub_pos.2 hab))
      have h4 : |t * χ y * (max 0 (1 - |a|) - max 0 (1 - |b|))| < b - a := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_lt
          (mul_lt_of_lt_one_left (sub_pos.2 hab) (htχ y).2)
      show a + _ < b + _
      linarith [abs_lt.1 h4]
    have hfix : ∀ y s, 1 ≤ |s| → φ (y, s) = (y, s) := fun y s hs => by
      simp [φ, max_eq_left (sub_nonpos.2 hs)]
    have hφc : Continuous φ :=
      continuous_fst.prodMk (continuous_snd.add ((continuous_const.mul
        (hχ.continuous.comp continuous_fst)).mul (continuous_const.max
          (continuous_const.sub continuous_snd.abs))))
    have hφb : Bijective φ := by
      refine ⟨fun p q h => ?_, fun ⟨y, s⟩ => ?_⟩
      · have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
        have h2 := congrArg Prod.snd h
        simp only [φ, h1] at h2
        exact Prod.ext h1 ((hmono q.1).injective h2)
      · have hc : Continuous fun s : ℝ => s + t * χ y * max 0 (1 - |s|) := by fun_prop
        obtain ⟨r, hr⟩ := hc.surjective (tendsto_id.congr' (by
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
            simp [max_eq_left (sub_nonpos.2 (hr.trans (le_abs_self r)))]))
          (tendsto_id.congr' (by
            filter_upwards [eventually_le_atBot (-1 : ℝ)] with r hr
            simp [max_eq_left (sub_nonpos.2 ((le_neg.1 hr).trans (neg_le_abs r)))])) s
        exact ⟨(y, r), Prod.ext rfl hr⟩
    obtain ⟨Ψ, hΨ⟩ := Manifold3.exists_homeomorph_extend L.collar_isOpenEmbedding hφc hφb
      (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun q hq => by
        refine hfix q.1 q.2 (le_of_lt (lt_of_not_ge fun h => hq ⟨trivial, abs_le.1 h⟩))
    refine ⟨Ψ, ?_⟩
    rw [← range_comp]
    refine congrArg range (funext fun y => ?_)
    show L.collar (τ (y, 0)) = Ψ (L.collar (y, 0))
    rw [hmid, hΨ]
    simp [φ]
  -- transversality
  obtain ⟨y, hxy⟩ := (L'.side_eq_zero_iff x).1 hx0
  replace hxy : x = L.collar (y, t * χ y) := hxy.symm.trans (hmid y)
  have hxL : L'.collar (y, 0) = x := (hmid y).trans hxy.symm
  have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (L'.side z, Q.side (S.map z))) x :=
    ((L'.contMDiffAt_side (hxL ▸ mem_range_self _)).prodMk_space
      (SpherePair.Gluing.contMDiffAt_side_map Q ⟨hx, Q.mem_range_of_side_eq_zero hxQ⟩)
        ).mdifferentiableAt hn
  by_cases hy : χ y = 0
  · obtain ⟨⟨z, w⟩, -, hzw⟩ := (hχ0 y).1 hy
    have hxy₀ : x = L.collar (y, 0) := by rw [hxy, hy, mul_zero]
    rw [← hxy₀] at hzw
    have hw : w ≠ 0 := fun h => hx ⟨z, by rw [← h]; exact hzw⟩
    have hxT : angleTube S.tube (Complex.arg (z : ℂ), w) = x := by
      rw [angleTube, Circle.exp_arg]; exact hzw
    have hz : z ∈ L.points := (hL z w).1 ((L.side_eq_zero_iff _).2 ⟨y, hxy₀.symm.trans hzw.symm⟩)
    obtain ⟨a, ha, hd⟩ := exists_hasFDerivAt_side S.tube_isLocalDiffeomorph L hL
      (p := (Complex.arg (z : ℂ), w)) (by rwa [Circle.exp_arg])
    have hG := (isLocalDiffeomorph_angleTube S.tube_isLocalDiffeomorph) (Complex.arg (z : ℂ), w)
    set h : ℝ × ℂ → ℝ := fun q => χ (foot L (angleTube S.tube q))
    have hxr : x ∈ range L.collar := ⟨_, hxy.symm⟩
    have hh : DifferentiableAt ℝ h (Complex.arg (z : ℂ), w) :=
      (contMDiffAt_iff_contDiffAt.1 (((hχ _).comp _ (hxT ▸ hfoots x hxr)).comp
        (Complex.arg (z : ℂ), w) hG.contMDiffAt)).differentiableAt hn
    have hh0 : fderiv ℝ h (Complex.arg (z : ℂ), w) = 0 :=
      IsLocalMin.fderiv_eq_zero (.of_forall fun q => by
        show χ (foot L (angleTube S.tube _)) ≤ _
        rw [hxT, hxy₀, hfoot, hy]
        exact (hχ01 _).1)
    have hd' : HasFDerivAt (fun q => L'.side (angleTube S.tube q))
        (a • ContinuousLinearMap.fst ℝ ℝ ℂ) (Complex.arg (z : ℂ), w) := by
      have h1 := hd.sub ((hh0 ▸ hh.hasFDerivAt).const_mul t)
      simp only [smul_zero, sub_zero] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hG.contMDiffAt.continuousAt.preimage_mem_nhds
        (L.collar_isOpenEmbedding.isOpen_range.mem_nhds (hxT.symm ▸ hxr))] with q hq
      exact hside _ hq
    rw [← hxT] at hmd hxQ ⊢
    exact S.surjective_pair_of_tube hQ hw ha hd' hmd hxQ
  · obtain ⟨u, hu⟩ := (Q.side_eq_zero_iff _).1 hxQ
    have hu₁ : u ∈ Ω₁ := by
      show Q.collar (u, 0) ∈ (coreCircle S.dualTube)ᶜ
      rw [show Q.collar (u, 0) = S.map x from hu]
      exact S.image_map.subset (mem_image_of_mem _ hx)
    have hρu : ρ (u, 0) = x := by
      show S.invMap (Q.collar (u, 0)) = x
      rw [show Q.collar (u, 0) = S.map x from hu, S.invMap_map hx]
    have hfx : foot L x = y := by rw [hxy, hfoot]
    have hu₂ : u ∈ Ω₂ := ⟨hu₁, hρu ▸ ⟨_, hxy.symm⟩, by rwa [hρu, hfx]⟩
    have hgu : g u = t := by
      simp only [g, ξ, hρu, hfx]
      rw [hxy, SphereLevel.side_collar]
      field_simp
    have hgd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g u ≠ 0 := fun h0 => by
      refine hreg ⟨u, hu₂⟩ hgu ?_
      have hc := mfderiv_comp (⟨u, hu₂⟩ : U) (g := g) ((hg u hu₂).mdifferentiableAt hn)
        (contMDiff_subtype_val (n := ∞).contMDiffAt.mdifferentiableAt hn)
      rw [show (fun v : U => g v.1) = g ∘ Subtype.val from rfl, hc, h0]
      exact ContinuousLinearMap.zero_comp _
    set P := fun z => (L'.side z, Q.side (S.map z))
    set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P x
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g u
    set R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) (𝓡 3) (fun v => ρ (v, 0)) u
    have hA : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P (ρ (u, 0)) A := by
      rw [hρu]
      exact hmd.hasMFDerivAt
    -- along the dual sphere
    have hφ : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun v => L'.side (ρ (v, 0))) u (ξ u • D) := by
      have h1 := (((hξ u hu₂).mdifferentiableAt hn).hasMFDerivAt.mul
        ((((hg u hu₂).mdifferentiableAt hn).hasMFDerivAt).sub (hasMFDerivAt_const t u)))
      refine (h1.congr_mfderiv ?_).congr_of_eventuallyEq ?_
      · refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 2)) => ?_
        show ξ u * (D v - 0) + (g u - t) * _ = ξ u * D v
        rw [hgu, sub_self, zero_mul, add_zero, sub_zero]
      · filter_upwards [hΩ₂.mem_nhds hu₂] with v hv
        rw [Pi.mul_apply, Pi.sub_apply, hside _ hv.2.1]
        simp only [g, ξ, mul_sub, mul_div_cancel₀ _ hv.2.2]
        ring
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! hall
      exact hgd (ContinuousLinearMap.ext hall)
    have hPρ : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), Q.side (S.map (ρ q)) = q.2 := by
      filter_upwards [(Q.collar_isOpenEmbedding.continuous.continuousAt).preimage_mem_nhds
        (S.symm.isOpen_compl_coreCircle.mem_nhds hu₁)] with q hq
      rw [show S.map (ρ q) = Q.collar q from S.map_invMap hq, SphereLevel.side_collar]
    have h10 : A (R v) = (ξ u * D v, (0 : ℝ)) := by
      have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (P ∘ fun v => ρ (v, 0)) u (A.comp R) :=
        hA.comp u ((hρ0 u hu₁).mdifferentiableAt hn).hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (P ∘ fun v => ρ (v, 0)) u
          ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ξ u • D)) := by
        refine ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp u hφ).congr_of_eventuallyEq ?_
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto u).eventually hPρ]
          with v hv
        exact Prod.ext rfl hv
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
    -- along the fibre of the dual collar
    obtain ⟨e, he⟩ : ∃ e, (A e).2 = 1 := by
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => ρ (u, r)) 0 :=
        (ContMDiffAt.comp (g := ρ) (f := fun r : ℝ => (u, r)) (0 : ℝ) (hρ u hu₁)
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt hn
      have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.comp (0 : ℝ)
        (HasMFDerivAt.comp (f := fun r => ρ (u, r)) (0 : ℝ) hA hγ.hasMFDerivAt)
      have h2 := h1.congr_of_eventuallyEq (f₁ := id) (by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually hPρ]
          with r hr using hr.symm)
      exact ⟨_, DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_id 0)) (1 : ℝ)⟩
    rintro ⟨p, q⟩
    refine ⟨q • e + ((p - q * (A e).1) / (ξ u * D v)) • R v, ?_⟩
    show A (q • e + ((p - q * (A e).1) / (ξ u * D v)) • R v) = (p, q)
    rw [map_add, map_smul, map_smul, h10]
    refine Prod.ext ?_ ?_
    · show q * (A e).1 + (p - q * (A e).1) / (ξ u * D v) * (ξ u * D v) = p
      rw [div_mul_cancel₀ _ (mul_ne_zero hu₂.2.2 hv)]
      ring
    · show q * (A e).2 + _ * 0 = q
      rw [he]
      ring

end Gluing

end Canon.SpherePair

end
