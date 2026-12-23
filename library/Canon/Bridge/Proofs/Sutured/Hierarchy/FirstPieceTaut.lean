/-
The exterior of a knot cut along a surface of least genus is taut.
-/
import Canon.Bridge.Proofs.Knot.SurfaceOfLevel
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.TubePush
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# The first piece of a knot is taut

A tube of a knot has a parallel `f (z, w)` of the knot through each point `w` of its discs. A
diffeomorphism of the discs that moves the centre to `w` extends to the sphere and carries the
knot to the parallel. So a surface bounded by the parallel comes from one bounded by the knot, and
has no greater Euler characteristic than a Seifert surface of least genus.

## Main results

* `Canon.exists_parametrization_parallel`: the sphere without a point, parametrized so that the
  knot becomes a parallel.
* `Canon.eulerCharacteristic_component_le`: the bound for levels bounded by the image of a knot.
* `Canon.Sutured.IsSurfaceExterior.hasEulerChar_rPlus`: the exterior is bounded by a torus.
* `Canon.Sutured.IsSurfaceExterior.isTaut_cut`: the first piece is taut.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A Seifert surface of a knot is a surface of some type `(k, 1)`, and `k` is its genus. -/
theorem SeifertSurface.exists_isSurfaceOfType {K : Knot} (F : SeifertSurface K.1) :
    ∃ k : ℕ, F.HasGenus k ∧ IsSurfaceOfType k 1 F.carrier := by
  have := isCompact_iff_compactSpace.1 F.isCompact
  have := isConnected_iff_connectedSpace.1 F.isConnected
  have hmem : ∀ t, K.curve t ∈ F.carrier := fun t =>
    F.image_subset ((Knot.image_eq_range K).ge ⟨t, rfl⟩)
  have hB : manifoldBoundary 2 F.carrier = range fun t => (⟨K.curve t, hmem t⟩ : F.carrier) := by
    ext x
    rw [F.mem_manifoldBoundary_carrier_iff, Knot.image_eq_range]
    exact exists_congr fun t => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hc := hB ▸ isConnected_range (K.contDiff_curve.continuous.subtype_mk hmem)
  obtain ⟨k, b, hk, -⟩ :=
    F.isOrientableManifold_carrier.exists_isSurfaceOfType (Classical.arbitrary F.carrier)
  obtain rfl := hk.eq_one_of_isPreconnected hc.nonempty hc.isPreconnected
  exact ⟨k, fun x => by rw [show K.1.numComponents = 1 from K.2]; exact hk.firstHomology x, hk⟩

/-- A part `{h ≥ 0, g = 0}` of a regular level whose transversal edge is the image of a knot of
genus `n` under a parametrization of a part of the sphere: its component at the edge has Euler
characteristic at most that of a surface of type `(n, 1)`. -/
theorem eulerCharacteristic_component_le {K : Knot} {n : ℕ} (hn : K.1.HasSeifertGenus n)
    {ψ : EuclideanSpace ℝ (Fin 3) → SphereThree} (hψ : IsEmbedding ψ)
    (hψs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ψ)
    (hψd : ∀ v, Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ψ v))
    {h g : SphereThree → ℝ} (hr : {y | 0 ≤ h y} ⊆ range ψ)
    (hK : ψ '' K.1.image = {y | h y = 0 ∧ g y = 0})
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ y, 0 ≤ h y → g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0)
    (htr : ∀ y, h y = 0 → g y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (h z, g z)) y))
    {x : SphereThree} (hx : h x = 0 ∧ g x = 0) :
    eulerCharacteristic (connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} x) ≤
      surfaceEulerChar n 1 := by
  -- the differential of the pair of functions, read through the parametrization
  have hpair := fun v => hasMFDerivAt_iff_hasFDerivAt.1
    (((hh.prodMk_space hg).mdifferentiableAt (x := ψ v) (by simp)).hasMFDerivAt.comp v
      (hψs.mdifferentiableAt (x := v) (by simp)).hasMFDerivAt)
  have hreg' : ∀ v, 0 ≤ h (ψ v) → g (ψ v) = 0 → fderiv ℝ (g ∘ ψ) v ≠ 0 := fun v h1 h2 e => by
    refine hreg _ h1 h2 (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨u, rfl⟩ := hψd v w
    rw [← mfderiv_comp_apply v (hg.mdifferentiableAt (by simp)) (hψs.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, e]
    rfl
  have htr' : ∀ v, h (ψ v) = 0 → g (ψ v) = 0 →
      Surjective fun u => (fderiv ℝ (h ∘ ψ) v u, fderiv ℝ (g ∘ ψ) v u) := fun v h1 h2 q => by
    obtain ⟨w, rfl⟩ := htr _ h1 h2 q
    obtain ⟨u, rfl⟩ := hψd v w
    exact ⟨u, Prod.ext congr($((hpair v).fst.fderiv) u) congr($((hpair v).snd.fderiv) u)⟩
  have hcl : IsClosed {y | 0 ≤ h y ∧ g y = 0} :=
    (isClosed_le continuous_const hh.continuous).inter (isClosed_eq hg.continuous continuous_const)
  have himage : ψ '' (ψ ⁻¹' {y | 0 ≤ h y ∧ g y = 0}) = {y | 0 ≤ h y ∧ g y = 0} :=
    image_preimage_eq_of_subset fun y hy => hr hy.1
  obtain ⟨v, hv, rfl⟩ := hK.ge hx
  obtain ⟨t, rfl⟩ := (Knot.image_eq_range K).le hv
  obtain ⟨F, hF⟩ := SeifertSurface.exists_carrier_eq_component (K := K) (h := h ∘ ψ) (g := g ∘ ψ)
    (contMDiff_iff_contDiff.1 (hg.comp hψs)) (contMDiff_iff_contDiff.1 (hh.comp hψs))
    (hψ.isCompact_iff.2 (himage ▸ hcl.isCompact))
    (by rw [← preimage_image_eq K.1.image hψ.injective, hK]; rfl) hreg' htr' t
  obtain ⟨k, hk, hkt⟩ := F.exists_isSurfaceOfType
  have e : ψ '' F.carrier = connectedComponentIn {y | 0 ≤ h y ∧ g y = 0} (ψ (K.curve t)) := by
    rw [hF, ← himage]
    exact hψ.image_connectedComponentIn ⟨hx.1.ge, hx.2⟩
  refine ((hkt.hasEulerChar one_pos).of_homeomorph
    ((hψ.homeomorphImage _).trans (.setCongr e))).eulerCharacteristic_eq.trans_le ?_
  have hle : n ≤ k := hn.2 ⟨F, hk⟩
  unfold surfaceEulerChar
  omega

/-- For each point `w` of the discs of a tube `f` of a knot and each point `p` off the parallel of
the knot through `w`, the sphere without `p` has a parametrization that carries the knot to that
parallel. -/
theorem exists_parametrization_parallel {K : Knot} {f : Circle × ℂ → SphereThree}
    (hf : IsOrientedTube (ManifoldOrientation.sphere 3) K.1.sphereImage f) (w : ℂ)
    {p : SphereThree} (hp : p ∉ range fun z => f (z, w)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → SphereThree, IsEmbedding ψ ∧ range ψ = {p}ᶜ ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ψ ∧
      (∀ v, Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ψ v)) ∧
      ψ '' K.1.image = range fun z => f (z, w) := by
  -- the discs are moved so that their centre goes to `w`
  obtain ⟨D, hD, hDfix, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (isOpen_ball (x := (0 : ℂ)) (ε := ‖w‖ + 1))
    (convex_ball _ _).isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_ball_self (by positivity)) (b := w) (by simp)
  let T := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr D
  obtain ⟨Φ, -, hΦ, -⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) (g := fun _ => T)
    hf.isOpenEmbedding hf.isLocalDiffeomorph.contMDiff
    (fun q => (hf.isLocalDiffeomorph q).bijective_mfderiv (by simp))
    (T.contMDiff.comp contMDiff_snd) (fun _ => T.bijective)
    (fun _ q => (T.mfderivToContinuousLinearEquiv (by simp) q).bijective)
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (‖w‖ + 1)))
    fun _ q hq => Prod.ext rfl (hDfix q.2 fun h => hq ⟨trivial, ball_subset_closedBall h⟩)
  have hcore : Φ 0 '' K.1.sphereImage = range fun z => f (z, w) := by
    rw [← hf.range_core, ← range_comp]
    exact congrArg range (funext fun z => (hΦ 0 _).trans (congrArg (fun u => f (z, u)) hD))
  -- the pole is moved to the point that goes to `p`
  have := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨N, hN, hNfix, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 3)
    K.1.isClosed_sphereImage.isOpen_compl (isPreconnected_iff_preconnectedSpace.2 inferInstance)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) K.1.northPole_notMem_sphereImage
    (b := (Φ 0).symm p) fun h => hp (hcore.le ⟨_, h, (Φ 0).apply_symm_apply p⟩)
  let G := N.trans (Φ 0)
  have hG : G SphereThree.northPole = p :=
    (congrArg (Φ 0) hN).trans ((Φ 0).apply_symm_apply p)
  refine ⟨G ∘ toSphereThree, ?_, ?_, G.contMDiff.comp contMDiff_toSphereThree, fun v => ?_, ?_⟩
  · exact G.toHomeomorph.isEmbedding.comp isOpenEmbedding_toSphereThree.isEmbedding
  · rw [range_comp, range_toSphereThree, image_compl_eq (f := G) G.bijective, image_singleton, hG]
  · rw [mfderiv_comp v (G.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))]
    exact (G.mfderivToContinuousLinearEquiv (by simp) _).surjective.comp
      (LinearMap.surjective_of_injective (f := ContinuousLinearMap.toLinearMap
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) (𝓡 3) toSphereThree v)) (mfderiv_toSphereThree_injective v))
  · rw [image_comp, ← hcore]
    exact image_congr fun y hy => congrArg (Φ 0) (hNfix y fun h => h hy)

namespace Sutured

/-- The whole edge of the exterior of a knot is `R₊`; it is a torus. -/
theorem IsSurfaceExterior.hasEulerChar_rPlus {K : Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) : HasEulerChar E.rPlus 0 := by
  obtain ⟨hf, -⟩ := hX.isSeifertFramedTube
  have hemb : IsEmbedding fun q : Circle × Circle => toSphereThree (τ (q.1, (q.2 : ℂ))) :=
    hf.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hrange : range (fun q : Circle × Circle => toSphereThree (τ (q.1, (q.2 : ℂ)))) =
      E.rPlus := by
    refine subset_antisymm (range_subset_iff.2 fun q => ⟨?_, ?_⟩) fun x hx => ?_
    · rw [hX.height_tube _ _ ((Circle.norm_coe _).trans_lt one_lt_two), Circle.norm_coe]
      norm_num
    · rw [hX.sign_eq]
      norm_num
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := not_not.1 fun h => absurd (hX.one_le_height x h)
        (by rw [hx.1]; norm_num)
      have h1 := (hX.height_tube z w (mem_ball_zero_iff.1 hw)).symm.trans hx.1
      exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg w])⟩), rfl⟩
  have : PathConnectedSpace (FlatTorus.Space 2) :=
    inferInstanceAs (PathConnectedSpace (Fin 2 → UnitAddCircle))
  obtain ⟨e⟩ := nonempty_firstHomology_of_flatTorus_homeomorph (.refl (FlatTorus.Space 2))
    fun _ => 0
  exact (hasEulerChar_closedSurface (FlatTorus.orientation 2) e).of_homeomorph
    ((circleProdHomeomorph.trans hemb.toHomeomorph).trans (.setCongr hrange))

/-- The exterior of a knot cut along a Seifert surface of least genus is taut, if its one suture is
a parallel of the knot and the spheres in it bound balls. -/
theorem IsSurfaceExterior.isTaut_cut {K : Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) {n : ℕ} (hn : K.1.HasSeifertGenus n) (hF : F.HasGenus n)
    {ε : ℝ} {P : Piece SphereThree} (hε : E.IsAdmissibleWidth φ ε)
    (hP : P.height = E.cutHeight φ ε)
    (hsign : ∀ x ∈ P.edge,
      (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧ (P.sign x = 0 ↔ E.cutSign φ x = 0))
    {w : ℂ} (hw : P.sutures = range fun z => toSphereThree (τ (z, w)))
    (hball : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) : P.IsTaut := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hf, -⟩ := hX.isSeifertFramedTube
  -- each part of the edge has the Euler characteristic of the surface
  have hsheet : eulerCharacteristic (E.sheet φ) = surfaceEulerChar n 1 :=
    have ⟨e⟩ := hX.nonempty_homeomorph_sheet
    (((F.isSurfaceOfType_carrier K.2 hF).hasEulerChar one_pos).of_homeomorph
      e.symm).eulerCharacteristic_eq
  have hcut := hε.eulerCharacteristic_cut hX.isSheet (ManifoldOrientation.sphere 3)
  have : IsEmpty E.rMinus := ⟨fun x => absurd x.2.2 (by rw [hX.sign_eq]; norm_num)⟩
  rw [hX.hasEulerChar_rPlus.eulerCharacteristic_eq,
    (hasEulerChar_of_isEmpty (X := E.rMinus)).eulerCharacteristic_eq, zero_add, hsheet, ← hP]
    at hcut
  have hplus : P.rPlus = {z | P.height z = 0 ∧ 0 ≤ E.cutSign φ z} := Set.ext fun x =>
    and_congr_right fun hx => by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hsign x hx).1, eq_comm, (hsign x hx).2, eq_comm]
  have hminus : P.rMinus = {z | P.height z = 0 ∧ E.cutSign φ z ≤ 0} := Set.ext fun x =>
    and_congr_right fun hx => by rw [← not_lt, (hsign x hx).1, not_lt]
  rw [← hplus, ← hminus] at hcut
  refine ⟨hball, hcut.1.trans hcut.2.symm, fun g hg => hcut.1.ge.trans' ?_⟩
  -- the knot becomes the suture in the sphere without a point of the tube
  have hneg : P.height (toSphereThree (τ (1, 0))) < 0 := by
    have hE : E.height (toSphereThree (τ (1, 0))) ≤ 0 := by simp [hX.height_tube 1 0]
    exact hP ▸ not_le.1 fun h => hE.not_gt (E.cutHeight_nonneg_subset hε.1 h).1
  obtain ⟨ψ, hψ, hr, hψs, hψd, hK⟩ := exists_parametrization_parallel hf w
    fun h => hneg.ne (hw.ge h).1
  have hzero : P.sutures = {x | P.height x = 0 ∧ g x = 0} :=
    Set.ext fun x => and_congr_right fun hx => (hg.zero_iff x hx).symm
  have hx : toSphereThree (τ (1, w)) ∈ P.sutures := hw.ge ⟨1, rfl⟩
  refine hg.eulerCharacteristic_le_of_component isOrientableManifold_sphere
    (hw ▸ isPreconnected_range (hf.isOpenEmbedding.continuous.comp (by fun_prop))) hx
    (eulerCharacteristic_component_le hn hψ hψs hψd (fun y hy => hr.ge ?_) (hK.trans ?_)
      P.isCompactSide.contMDiff hg.contMDiff hg.regular hg.transverse (hzero.le hx))
  · rintro rfl
    exact hneg.not_ge hy
  · exact hw.symm.trans hzero

end Sutured

end Canon
