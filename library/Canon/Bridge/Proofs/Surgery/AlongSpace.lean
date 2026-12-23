/-
Surgery along some solid tori of a tube, with the others as a framed link, seen in space.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.AlongExchange
import Canon.Bridge.Proofs.Surgery.Sphere
import Canon.Bridge.Proofs.Surgery.TubeRadii
import Canon.Lemmas.Knot.TubeCone
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# A surgery presentation of a banded link, seen in space

Let surgery along the first solid tori of a tube in the 3-sphere give a manifold, and let the
surgery map carry the other solid tori onto a tube in it. After an isotopy of the link into space
this is a surgery gluing on a link in space which carries the radii of the other solid tori there
to the radii of the tube in the manifold.

## Main definitions and results

* `Knot.Tube.radiusLink`: the cores of a tube framed by the radii, a framed link of period one.
* `WRT.IsSurgeryAlong.exists_spaceGluing`: the presentation in space.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The radius from a core of a tube, carried into the manifold. -/
def radiusBand (T : Tube L) (i : Fin n) (t : ℝ) : TangentBundle (𝓡 3) M :=
  tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.periodOne i) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩

/-- The cores of a tube with the radii: a framed link whose circles have period one. -/
def radiusLink (T : Tube L) : Canon.FramedLink (𝓡 3) M where
  numComponents := n
  band := T.radiusBand
  isFramedLinkBand :=
    { smooth := fun i => by
        have h : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
            fun t : ℝ => ((t, (0 : ℂ)), ((0 : ℝ), (1 : ℂ))) :=
          (contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const
        rw [chartedSpaceSelf_prod] at h
        have hs := (T.isTubeSystem_periodOne.isLocalDiffeomorph i).contMDiff
        exact (hs.contMDiff_tangentMap le_rfl).comp
          ((contMDiff_tangentBundleModelSpaceHomeomorph_symm
            (I := 𝓘(ℝ, ℝ × ℂ)) (n := ∞)).comp h)
      periodic := fun i t => by
        have hshift : T.periodOne i ∘ (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) = T.periodOne i :=
          funext fun p => by
            obtain ⟨a, b⟩ := p
            simp [periodOne, mul_add, T.periodic]
        have hd : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
            (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) (t, 0) =
            ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
          rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
        unfold radiusBand
        conv_rhs => rw [← hshift]
        refine Eq.trans ?_ (tangentMap_comp_at _
          ((T.isTubeSystem_periodOne.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
          (differentiableAt_id.add_const ((1 : ℝ), (0 : ℂ))).mdifferentiableAt).symm
        refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
        · show ((t + 1 : ℝ), (0 : ℂ)) = (t, 0) + (1, 0)
          simp
        · exact (congrArg (fun A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => A ((0 : ℝ), (1 : ℂ))) hd).symm
      injective := fun i j s t h => by
        obtain ⟨rfl, -, k, hk⟩ := T.isTubeSystem_periodOne.eq_imp i j _ _ h
        exact ⟨rfl, k, hk⟩
      independent := fun i t => by
        have hb := T.isTubeSystem_periodOne.isLocalDiffeomorph i (t, 0)
        set D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.periodOne i) (t, 0) with hD
        have hinj : Injective D := (Canon.bijective_differential hb (by simp)).1
        have hv : Canon.curveVelocity (𝓡 3) (fun u => (T.radiusBand i u).proj) t = D (1, 0) := by
          have hcomp := mfderiv_comp (f := fun u : ℝ => (u, (0 : ℂ))) t
            (hb.mdifferentiableAt (by simp))
            (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt
          show mfderiv 𝓘(ℝ) (𝓡 3) (T.periodOne i ∘ fun u : ℝ => (u, (0 : ℂ))) t (1 : ℝ) = _
          rw [hcomp, mfderiv_eq_fderiv]
          show D (fderiv ℝ (fun u : ℝ => (u, (0 : ℂ))) t 1) = D (1, 0)
          have hu : HasFDerivAt (fun u : ℝ => (u, (0 : ℂ)))
              ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
            (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
          rw [hu.fderiv]
          simp
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        rw [hv] at hab
        have h0 : D (a, (b : ℂ)) = 0 := by
          rw [show ((a : ℝ), (b : ℂ)) = a • ((1 : ℝ), (0 : ℂ)) + b • ((0 : ℝ), (1 : ℂ)) by simp,
            map_add, map_smul, map_smul]
          exact hab
        rw [← map_zero D] at h0
        have := hinj h0
        simp only [Prod.mk_eq_zero, Complex.ofReal_eq_zero] at this
        exact this }

/-- In space the radius link is the link with the radii as its fields. -/
theorem radiusBand_eq_toSpatial {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : Tube K)
    (i : Fin n) : S.radiusBand i = S.toSpatial.toFramedLink.band i := by
  funext t
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show S i (2 * π * t, 0) = K i (2 * π * t)
    exact S.core i _
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.periodOne i) (t, 0) _ = _
    rw [mfderiv_eq_fderiv]
    rfl

end Knot.Tube

namespace WRT

open Canon

variable {n k : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
  {T : Knot.Tube L} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K' : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K'}

/-- Surgery along the first solid tori of a tube, with its map carrying the others onto a tube
`TK`, gives, for every link of space isotopic to the link, a gluing on its first components in
space which carries the radii of the others onto those of `TK`. -/
theorem IsSurgeryAlong.exists_spaceGluing
    (h : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g)
    (hTK : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w))
    {Ks : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + k)} (hiso : L.IsotopicB Ks.toSphere) :
    ∃ (S : Knot.Tube Ks) (ψ : SphereThree → M) (σ : Fin n → ℝ × ℂ → M),
      (∀ i, (S.corePair i).linkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1) ∧
      (S.sublink (Fin.castAddEmb k)).toSpatial.toLink.IsSurgeryGluing o.toOther
        (S.sublink (Fin.castAddEmb k)).toPeriodOne ψ σ ∧
      ∀ j t, TK.radiusBand j t =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (S.radiusBand (Fin.natAdd n j) t) := by
  obtain ⟨σ₀, ψ₀, g₀, hψ₀⟩ := h.exists_isSurgeryExchange
  obtain ⟨Φ, s, hs, S, hΦ, hS, hlk⟩ := T.exists_toSphere_of_isotopicB hiso
  set T₀ := T.sublink (Fin.castAddEmb k) with hT₀
  -- thinning of one tube
  let R : Fin (n + k) → ℝ × ℂ → ℝ × ℂ := fun i p => (p.1, Knot.radialShrink (s i) p.2)
  have hR : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (R i) := fun i p => by
    have hc : ContDiff ℝ ∞ (R i) := contDiff_fst.prodMk (Knot.contDiff_radialShrink
      (g := fun _ : ℝ × ℂ => s i) contDiff_const contDiff_snd fun _ => hs i)
    have hinj := Knot.fderiv_prod_radialShrink_injective (hs i) p
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hc.contMDiff y) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (R i) p).toLinearMap)).1 hinj⟩
  have hSp : ∀ i p, toSphereThree (S.toPeriodOne i p) = Φ (T.periodOne i (R i p)) := fun i p => by
    rw [Knot.toSphereThree_eq_stereoInv]
    exact hS i (2 * π * p.1, p.2)
  let σ : Fin n → ℝ × ℂ → M := fun i => σ₀ i ∘ R (Fin.castAdd k i)
  let ψ : SphereThree → M := ψ₀ ∘ Φ.symm
  set τ : Fin n → ℝ × ℂ → SphereThree :=
    fun i p => toSphereThree ((S.sublink (Fin.castAddEmb k)).toPeriodOne i p) with hτ
  have hτ' : ∀ i p, τ i p = Φ (T₀.periodOne i (R (Fin.castAdd k i) p)) := fun i p => hSp _ p
  have hcτ : tubeCores τ = Φ '' tubeCores T₀.periodOne := by
    simp only [tubeCores, image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    rw [hτ', comp_apply]
    simp [R]
  have hcσ : tubeCores σ = tubeCores σ₀ :=
    iUnion_congr fun i => congrArg range (funext fun t => by simp [σ, R])
  have hΦo : ∀ x, PreservesOrientationAt (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) Φ.symm x := fun x => by
    have h' := (Manifold.Orientation.sphereOrientation_preservesAt_iff_other _ _ x).1
      (hΦ.diffeomorph_symm x)
    rwa [Manifold.toOther_sphereOrientation] at h'
  have hmem : ∀ x, x ∉ tubeCores τ → Φ.symm x ∉ tubeCores T₀.periodOne := fun x hx hm =>
    hx (hcτ ▸ ⟨_, hm, Φ.apply_symm_apply x⟩)
  have hsys := (S.sublink (Fin.castAddEmb k)).isOpenTubeFamily_toPeriodOne
  have hex : IsSurgeryExchange (ManifoldOrientation.sphere 3) o.toOther τ σ ψ := by
    refine ⟨hsys.isTubeSystem_toSphereThree,
      ⟨fun i p => (hR _ p).comp _ _ (g₀.target_tubes.isLocalDiffeomorph i _),
        fun i t z => g₀.target_tubes.periodic i t _, fun i j p q e => ?_⟩,
      fun x hx => (Φ.symm.isLocalDiffeomorph x).comp _ _
        (g₀.isLocalDiffeomorphAt _ (hmem x hx)),
      fun a ha b hb hab => Φ.symm.injective (g₀.injOn (hmem a ha) (hmem b hb) hab), ?_,
      fun x hx => PreservesOrientationAt.comp (g := ψ₀) (f := Φ.symm)
        (g₀.preservesOrientation _ (hmem x hx)) (hΦo x)
        ((g₀.isLocalDiffeomorphAt _ (hmem x hx)).mdifferentiableAt (by simp))
        (Φ.symm.mdifferentiable (by simp) x),
      fun i t u r hr => ?_⟩
    · obtain ⟨rfl, hw, hk⟩ := g₀.target_tubes.eq_imp i j _ _ e
      exact ⟨rfl, Knot.radialShrink_injective (hs _) hw, hk⟩
    · rw [hcσ, ← g₀.image_compl, hcτ, ← image_compl_eq (f := ⇑Φ) Φ.bijective, image_image]
      exact image_congr fun x _ => congrArg ψ₀ (Φ.symm_apply_apply x)
    · have hshr : ∀ v : ℝ, Knot.radialShrink (s (Fin.castAdd k i)) (r * unitPoint v) =
          ((r / √(1 + s (Fin.castAdd k i) * r ^ 2) : ℝ) : ℂ) * unitPoint v := fun v => by
        have hn : Complex.normSq ((r : ℂ) * unitPoint v) = r ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        rw [Knot.radialShrink, hn, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_eq_div]
      show σ₀ i (t, Knot.radialShrink _ ((r : ℂ) * unitPoint u)) =
        ψ₀ (Φ.symm (τ i (u, (r : ℂ) * unitPoint t)))
      rw [hτ', Φ.symm_apply_apply, hshr]
      show σ₀ i _ = ψ₀ (T₀.periodOne i (u, Knot.radialShrink _ _))
      rw [hshr]
      refine g₀.exchange i t u _ (div_pos hr (Real.sqrt_pos.2 ?_))
      have := mul_nonneg (hs (Fin.castAdd k i)) (sq_nonneg r)
      linarith
  refine ⟨S, ψ, σ, hlk, hsys.isSurgeryGluing_of_isSurgeryExchange hex, fun j t => ?_⟩
  -- the radii
  have hev : TK.periodOne j =ᶠ[𝓝 (t, (0 : ℂ))] ψ₀ ∘ T.periodOne (Fin.natAdd n j) := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖((t : ℝ), (0 : ℂ)).2‖ < (1 : ℝ) by simp)] with p hp
    have hp' : p.2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_lt hp)
    show TK j (2 * π * p.1, p.2) = ψ₀ (T (Fin.natAdd n j) (2 * π * p.1, p.2))
    rw [hψ₀, hTK j _ _ hp']
    intro i q hq
    have := (T.injective (s := q.1) (w := q.2) hq).1
    simp [Fin.ext_iff] at this
    omega
  have hψd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ₀ (T.periodOne (Fin.natAdd n j) (t, 0)) :=
    g₀.isLocalDiffeomorphAt _ fun hm => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
      have := (T.injective hu).1
      simp [Fin.ext_iff] at this
      omega
  have hTd := (T.isTubeSystem_periodOne.isLocalDiffeomorph (Fin.natAdd n j))
  have hSd := (S.isTubeSystem_periodOne.isLocalDiffeomorph (Fin.natAdd n j))
  have hcomp : ψ₀ ∘ T.periodOne (Fin.natAdd n j) ∘ R (Fin.natAdd n j) =
      (ψ ∘ toSphereThree) ∘ S.periodOne (Fin.natAdd n j) := funext fun p => by
    show ψ₀ _ = ψ₀ (Φ.symm (toSphereThree (S.toPeriodOne _ p)))
    rw [hSp, Φ.symm_apply_apply]
    rfl
  have hψS : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (S.periodOne (Fin.natAdd n j) (t, 0)) := by
    refine MDifferentiableAt.comp _ ?_ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    refine MDifferentiableAt.comp _ ?_ (Φ.symm.mdifferentiable (by simp) _)
    rw [show toSphereThree (S.periodOne (Fin.natAdd n j) (t, 0)) = _ from hSp _ _,
      Φ.symm_apply_apply]
    simpa [R] using hψd.mdifferentiableAt (by simp)
  unfold Knot.Tube.radiusBand
  rw [← tangentMap_comp_at _ hψS ((hSd _).mdifferentiableAt (by simp)), ← hcomp]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show TK.periodOne j (t, 0) = ψ₀ (T.periodOne _ (R _ (t, 0)))
    rw [hev.eq_of_nhds]
    simp [R]
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (TK.periodOne j) (t, 0) _ =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((ψ₀ ∘ T.periodOne (Fin.natAdd n j)) ∘ R _) (t, 0) _
    have hR0 : R (Fin.natAdd n j) (t, 0) = (t, 0) := by simp [R]
    have hRd : HasFDerivAt (R (Fin.natAdd n j)) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, 0) := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((t : ℝ), (0 : ℂ)))).prodMk
        ((Knot.hasFDerivAt_radialShrink_zero _).comp ((t : ℝ), (0 : ℂ))
          hasFDerivAt_snd)).congr_fderiv ?_
      ext v <;> simp
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ψ₀ ∘ T.periodOne (Fin.natAdd n j))
        (R (Fin.natAdd n j) (t, 0)) := by
      rw [hR0]
      exact (hψd.mdifferentiableAt (by simp)).comp _ ((hTd _).mdifferentiableAt (by simp))
    rw [mfderiv_comp _ hfd hRd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hRd.fderiv,
      hev.mfderiv_eq]
    rw [hR0]
    rfl

end WRT
