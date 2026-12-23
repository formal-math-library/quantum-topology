/-
Removing components in tubes together with their meridians.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.Families
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.Followed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.Radial
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Pairs of a component and its meridian

A closed component framed along a tube and a meridian circle of it framed away from it are removed
by the moves, when the tube lies in the box off the rest of the tangle: the slam-dunk is a surgery
of the sphere on itself along the pair which is the identity off the tube.

Route: the main lemma for the tangle beside the pair.

## Main results

* `FiniteTypeFoundations.RelativeKirby.eqvGen_of_pair`
* `FiniteTypeFoundations.RelativeKirby.eqvGen_of_pairs`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree unitPoint squeeze ManifoldOrientation)
open Canon.Link (tubeVector onSolidTorus tubeCover)
open Canon.Link.IsOpenTubeFamily (sphereTube)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m k : ℕ}

/-- The velocity of a curve run either way. -/
theorem exists_deriv_negParam (b : Bool) (g : ℝ → E) (t : ℝ) :
    ∃ e : ℝ, e ≠ 0 ∧
      deriv (fun t => g (TangleB.negParam b t)) t = e • deriv g (TangleB.negParam b t) := by
  cases b
  · exact ⟨1, one_ne_zero, by simp [TangleB.negParam]⟩
  · refine ⟨-1, by norm_num, ?_⟩
    show deriv (fun t => g (-t)) t = (-1 : ℝ) • deriv g (-t)
    rw [deriv_comp_neg, neg_one_smul]

/-- Two rescalings of one transversal are related. -/
theorem IsPositiveMultiple.of_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {u v w : V} {c : ℝ}
    (hc : 0 < c) (h : IsPositiveMultiple u v w) : IsPositiveMultiple u (c • v) w := by
  obtain ⟨c', d, hc', rfl⟩ := h
  exact ⟨c' / c, d, div_pos hc' hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

/-- A positive tube about a component, read in the sphere, is an oriented tube: the coordinate
frame of the solid torus goes to the frame of the tube, the first vector shortened. -/
theorem isOrientedTube_sphereTube {T : Canon.Link} {τ : Fin T.numComponents → ℝ × ℂ → E}
    (hτ : T.IsOpenTubeFamily τ) (i : Fin T.numComponents)
    (hp : ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (τ i) p) :
    Canon.IsOrientedTube (ManifoldOrientation.sphere 3) (Canon.coreCircle (sphereTube τ i))
      (sphereTube τ i) := by
  let B : E →L[ℝ] ℝ × ℂ := (((2 * π)⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ ℂ)).comp (Canon.UnknotTube.splitEquiv : E →L[ℝ] ℝ × ℂ)
  have hB : ∀ v, B v = ((2 * π)⁻¹ * v 0, ⟨v 1, v 2⟩) := fun v => rfl
  have hfun : sphereTube τ i ∘ Canon.solidTorusCoord = (toSphereThree ∘ τ i) ∘ B := by
    funext v
    refine congrArg toSphereThree
      (Eq.trans ?_ (Canon.Link.onSolidTorus_tubeCover (hτ.periodic i) (B v)))
    refine congrArg (onSolidTorus (τ i)) (Prod.ext ?_ rfl)
    show Circle.exp (v 0) = Circle.exp (2 * π * ((2 * π)⁻¹ * v 0))
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) p := fun p =>
    ((hτ.smooth i).differentiable (by simp) p).mdifferentiableAt
  have hs : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree x := fun x =>
    (Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp)
  refine ⟨hτ.isOpenEmbedding_sphereTube i, hτ.isLocalDiffeomorph_sphereTube i, rfl, fun v => ?_⟩
  obtain ⟨h, hv⟩ := (Canon.preservesOrientationAt_toSphereThree _).comp (hp (B v)) (hs _) (hd _)
  refine ⟨finrank_euclideanSpace_fin, ?_⟩
  have hD : ∀ x, Canon.differential (𝓡 3) (𝓡 3) (sphereTube τ i ∘ Canon.solidTorusCoord) v x =
      Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (toSphereThree ∘ τ i) (B v) (B x) := fun x => by
    rw [hfun, Canon.differential_comp ((hs _).comp _ (hd _)) B.mdifferentiableAt]
    exact congrArg (Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (toSphereThree ∘ τ i) (B v))
      (DFunLike.congr_fun (B.hasMFDerivAt (x := v)).mfderiv x)
  have hB' : ∀ j : Fin 3, B (EuclideanSpace.single j 1) =
      (![(2 * π)⁻¹, 1, 1] j : ℝ) • Canon.SolidTorus.coverBasis j := fun j => by
    rw [hB]
    fin_cases j <;> simp [Canon.SolidTorus.coverBasis, Complex.ext_iff]
  have hw := (hv fun j =>
    B (EuclideanSpace.single (Fin.cast Canon.SolidTorus.finrank_cover j) 1)).1 ?_
  · rw [show (toSphereThree ∘ τ i) (B v) = _ from (congrFun hfun v).symm] at hw
    refine (congrArg (Canon.IsPositiveFrame _) (funext fun j => ?_)).mp hw
    rw [hD]
    rfl
  · refine (Canon.Basis.isPositiveFrame_orientation _).2 ?_
    simp only [hB']
    rw [AlternatingMap.map_smul_univ]
    refine smul_pos (Finset.prod_pos fun j _ => ?_) (zero_lt_one.trans_eq ?_)
    · generalize Fin.cast Canon.SolidTorus.finrank_cover j = j
      fin_cases j <;> simp [Real.pi_pos]
    · refine (Module.Basis.det_self _).symm.trans (congrArg _ (funext fun j => ?_))
      exact Module.Basis.reindex_apply _ _ _

/-- In a positive tube the slam-dunk is a surgery of the sphere on the core and a meridian, framed
by multiples of the transversals, that is the identity off the tube. -/
theorem exists_pairGluing {T : Canon.Link} {τ : Fin T.numComponents → ℝ × ℂ → E}
    (hτ : T.IsOpenTubeFamily τ) (i : Fin T.numComponents)
    (hp : ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (τ i) p) :
    ∃ (D : SpatialFramedLink) (e : Fin 2 ≃ Fin D.numComponents) (ψ : SphereThree → SphereThree)
      (K : Set SphereThree) (c₀ c₁ : ℝ),
      D.IsGluedBy (ManifoldOrientation.sphere 3) ψ ∧ 0 < c₀ ∧ 0 < c₁ ∧ IsClosed K ∧
      K ⊆ toSphereThree '' range (τ i) ∧ (∀ q ∉ K, ψ q = q ∧ q ∉ D.toLink.sphereImage) ∧
      (∀ t, D.curve (e 0) t = τ i (t, 0) ∧ D.framing (e 0) t = c₀ • tubeVector τ i t) ∧
      ∀ t, D.curve (e 1) t = τ i (0, unitPoint t) ∧
        D.framing (e 1) t = c₁ • fderiv ℝ (τ i) (0, unitPoint t) (0, unitPoint t) := by
  have hsys : Canon.IsTubeSystem τ := hτ.isTubeSystem
  have hΦ := isOrientedTube_sphereTube hτ i hp
  obtain ⟨R, ψ, hψ, hfix⟩ := Canon.SlamDunk.exists_isFramedSurgeryGluing hΦ
  let F : Fin 2 → Circle × ℂ → E :=
    fun b => onSolidTorus (τ i) ∘ Canon.SlamDunk.pairTube (finTwoEquiv b)
  let θ : Fin 2 → ℝ × ℂ → E := fun b => F b ∘ tubeCover
  have hθ : Canon.IsTubeSystem θ := Canon.isTubeSystem_comp_tubeCover
    (fun b q => (Canon.SlamDunk.isLocalDiffeomorph_pairTube _ q).comp _ _
      (hsys.isLocalDiffeomorph_onSolidTorus i _))
    (fun b => (hsys.injective_onSolidTorus i).comp (Canon.SlamDunk.injective_pairTube _))
    fun x y p q e => by_contra fun hxy =>
      disjoint_left.1 (hψ.link.disjoint (finTwoEquiv.injective.ne hxy))
        (⟨p, congrArg toSphereThree e⟩ : _ ∈ range _) ⟨q, rfl⟩
  have g := hθ.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange
    (hψ.reindex finTwoEquiv).isSurgeryExchange
  have hon : ∀ q, onSolidTorus (τ i) (tubeCover q) = τ i q :=
    Canon.Link.onSolidTorus_tubeCover (hτ.periodic i)
  have hq : ∀ z, Canon.BorromeanTubes.squeeze (1 / 4) z = squeeze (1 / 4) z := fun z =>
    (Canon.squeeze_eq_borromeanTubes_squeeze (by norm_num) z).symm
  have hθ0 : θ 0 = fun q => τ i (q.1, squeeze (1 / 4) q.2) := funext fun q => by
    refine Eq.trans ?_ (hon _)
    exact congrArg (onSolidTorus (τ i)) (Prod.ext rfl (hq q.2))
  have hθ1 : ∀ t z, θ 1 (t, z) = τ i (Complex.arg (1 + squeeze (1 / 4) (conj z)) / (2 * π),
      (‖1 + squeeze (1 / 4) (conj z)‖ : ℂ) * unitPoint t) := fun t z => by
    refine Eq.trans ?_ (hon _)
    refine congrArg (onSolidTorus (τ i)) (Prod.ext ?_ ?_)
    · show Circle.exp _ = Circle.exp (_ * (_ / _))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hq]
      rfl
    · rw [← hq]
      rfl
  -- along the rays through the longitude
  have hray : ∀ t (y : ℝ),
      θ 1 (t, (y : ℂ)) = τ i (0, ((1 + squeezeRadius (1 / 4) y : ℝ) : ℂ) * unitPoint t) := by
    intro t y
    have hs : squeeze (1 / 4) (y : ℂ) = (squeezeRadius (1 / 4) y : ℂ) := by
      simpa [unitPoint] using squeeze_ofReal_mul (δ := 1 / 4) (by norm_num) y 0
    have hlt : |squeezeRadius (1 / 4) y| < 1 / 4 := by
      have := Canon.norm_squeeze_lt (δ := 1 / 4) (by norm_num) (y : ℂ)
      rwa [hs, Complex.norm_real] at this
    have hnn : (0 : ℝ) ≤ 1 + squeezeRadius (1 / 4) y := by linarith [(abs_lt.1 hlt).1]
    rw [hθ1, Complex.conj_ofReal, hs, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.arg_ofReal_of_nonneg hnn, zero_div, Complex.norm_real, Real.norm_of_nonneg hnn]
  let D : SpatialFramedLink :=
    ⟨hθ.coreLink, tubeVector (L := hθ.coreLink) θ, hθ.isOpenTubeFamily.isFraming_tubeVector⟩
  have hg : D.IsGluedBy (ManifoldOrientation.sphere 3) ψ :=
    ⟨θ, _, Canon.Link.hasTubeFramings_of_hasPushOffLinking hθ.isOpenTubeFamily
      fun b => D.hasPushOffLinking_framingNumber b, g⟩
  obtain ⟨c₀, hc₀, h₀⟩ := exists_radial_squeeze (hτ.smooth i) (δ := 1 / 4) (by norm_num) 0
  obtain ⟨c₁, hc₁, h₁⟩ := exists_hasDerivAt_squeezeRadius (δ := 1 / 4) (by norm_num) 0
  set K₀ : Set SphereThree := sphereTube τ i '' {q | ‖q.2‖ ≤ R}
  have hK₀ : IsClosed K₀ := by
    rw [show K₀ = sphereTube τ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) R) from
      congrArg (sphereTube τ i '' ·) (by ext q; simp)]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      hΦ.isOpenEmbedding.continuous).isClosed
  refine ⟨D, Equiv.refl _, ψ, K₀ ∪ D.toLink.sphereImage, c₀, c₁, hg, hc₀, hc₁,
    hK₀.union D.toLink.isClosed_sphereImage, ?_,
    fun q hq' => ⟨hfix q fun h => hq' (.inl h), fun h => hq' (.inr h)⟩,
    fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro q (⟨p, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, mem_range_self _, rfl⟩
    · obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_image_of_mem _ ⟨_, rfl⟩
  · show θ 0 (t, 0) = _
    simp [hθ0, Canon.squeeze_zero]
  · show fderiv ℝ (θ 0) (t, 0) (0, 1) = _
    rw [hθ0]
    simpa [squeezeRadius, unitPoint, tubeVector] using h₀ t 0
  · show θ 1 (t, 0) = _
    simpa [squeezeRadius] using hray t 0
  · show fderiv ℝ (θ 1) (t, 0) (0, 1) = _
    have e1 := hasDerivAt_radial (f := θ 1) (z := (1 : ℂ)) (s := t)
      (((hθ.contDiff 1).differentiable (by simp)) _) (hasDerivAt_id' (0 : ℝ))
    have e2 := hasDerivAt_radial (f := τ i) (z := unitPoint t) (s := 0)
      ((hτ.smooth i).differentiable (by simp) _) (h₁.const_add 1)
    have e : (fun y : ℝ => θ 1 (t, (y : ℂ) * 1)) = fun y =>
        τ i (0, ((1 + squeezeRadius (1 / 4) y : ℝ) : ℂ) * unitPoint t) :=
      funext fun y => by rw [mul_one, hray]
    have e3 := e2.deriv
    rw [← e, e1.deriv] at e3
    simpa [squeezeRadius] using e3

/-- The transversal of a conjugated tube. -/
theorem fderiv_conjDisc {f : ℝ × ℂ → E} (hf : ContDiff ℝ ∞ f) (p v : ℝ × ℂ) :
    fderiv ℝ (fun p : ℝ × ℂ => f (p.1, conj p.2)) p v =
      fderiv ℝ f (p.1, conj p.2) (v.1, conj v.2) :=
  congrArg (fun L : ℝ × ℂ →L[ℝ] E => L v) ((hf.differentiable (by simp) _).hasFDerivAt.comp p
    (Canon.discReflection : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ).hasFDerivAt).fderiv

/-- **A component framed along its tube and a meridian framed away from it are removed by the
moves.** -/
theorem eqvGen_of_pair {T : Canon.Link} {τ : Fin T.numComponents → ℝ × ℂ → E}
    (hτ : T.IsOpenTubeFamily τ) (i : Fin T.numComponents) {R : FramedTangleB a m}
    (hR : ∀ p, spaceEquiv.symm (τ i p) ∈ TangleB.openBox R.width R.height ∧
      spaceEquiv.symm (τ i p) ∉ R.carrier)
    {N : FramedTangleB a k} (e : Fin m ⊕ Fin 2 ≃ Fin k) (b : Bool)
    (hw : N.width = R.width) (hh : N.height = R.height)
    (harc : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, N.arc l t = R.arc l t ∧ N.arcFrame l t = R.arcFrame l t)
    (hold : ∀ j t, N.circle (e (.inl j)) t = R.circle j t ∧
      N.circleFrame (e (.inl j)) t = R.circleFrame j t)
    (hcore : ∀ t, spaceEquiv (N.circle (e (.inr 0)) t) = τ i (t, 0) ∧
      IsPositiveMultiple (deriv (fun t => τ i (t, 0)) t) (tubeVector τ i t)
        (spaceEquiv (N.circleFrame (e (.inr 0)) t)))
    (hmer : ∀ t, spaceEquiv (N.circle (e (.inr 1)) (TangleB.negParam b t)) = τ i (0, unitPoint t) ∧
      IsPositiveMultiple (deriv (fun t => τ i (0, unitPoint t)) t)
        (fderiv ℝ (τ i) (0, unitPoint t) (0, unitPoint t))
        (spaceEquiv (N.circleFrame (e (.inr 1)) (TangleB.negParam b t)))) :
    Relation.EqvGen TangleMove ⟨k, N⟩ ⟨m, R⟩ := by
  -- a negative tube is conjugated and the meridian run backwards
  rcases hτ.preservesOrientationAt_of_tubeSign i with ⟨-, hp⟩ | ⟨-, hn⟩
  · exact key hτ i hp hR e b hw hh harc hold hcore hmer
  classical
  let τ' : Fin T.numComponents → ℝ × ℂ → E := fun j p => τ j (p.1, conj p.2)
  have h' : T.IsOpenTubeFamily τ' := by simpa using hτ.conjDiscs fun _ => true
  have hp' : ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (τ' i) p := fun p => by
    have h1 := Canon.preservesOrientationAt_neg_neg_iff.2 (hn (Canon.discReflection p))
    rw [neg_neg] at h1
    exact Canon.PreservesOrientationAt.comp (g := τ i) (f := Canon.discReflection) h1
      (Canon.preservesOrientationAt_neg_cover Canon.det_discReflection_neg p)
      ((hτ.smooth i).differentiable (by simp) _).mdifferentiableAt
      (Canon.discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hu : ∀ t, conj (unitPoint t) = unitPoint (-t) := fun t => by
    rw [unitPoint, unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]
  refine key h' i hp' (fun p => hR _) e (!b) hw hh harc hold (fun t => ?_) fun t => ?_
  · simpa [τ', tubeVector, fderiv_conjDisc (hτ.smooth i)] using hcore t
  · have hneg : TangleB.negParam (!b) t = TangleB.negParam b (-t) := by
      cases b <;> simp [TangleB.negParam]
    obtain ⟨hc, hf⟩ := hmer (-t)
    rw [hneg]
    refine ⟨by simpa [τ', hu] using hc, ?_⟩
    have hd : deriv (fun t => τ' i (0, unitPoint t)) t =
        (-1 : ℝ) • deriv (fun t => τ i (0, unitPoint t)) (-t) := by
      simp only [τ', hu]
      rw [deriv_comp_neg (f := fun t => τ i (0, unitPoint t)), neg_one_smul]
    rw [hd, fderiv_conjDisc (hτ.smooth i), hu]
    exact hf.smul_velocity (by norm_num)
where
  /-- The removal when the tube is positive. -/
  key {T : Canon.Link} {τ : Fin T.numComponents → ℝ × ℂ → E}
      (hτ : T.IsOpenTubeFamily τ) (i : Fin T.numComponents)
      (hp : ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
        (Canon.standardOrientation 3) (τ i) p) {R : FramedTangleB a m}
      (hR : ∀ p, spaceEquiv.symm (τ i p) ∈ TangleB.openBox R.width R.height ∧
        spaceEquiv.symm (τ i p) ∉ R.carrier)
      {N : FramedTangleB a k} (e : Fin m ⊕ Fin 2 ≃ Fin k) (b : Bool)
      (hw : N.width = R.width) (hh : N.height = R.height)
      (harc : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, N.arc l t = R.arc l t ∧
        N.arcFrame l t = R.arcFrame l t)
      (hold : ∀ j t, N.circle (e (.inl j)) t = R.circle j t ∧
        N.circleFrame (e (.inl j)) t = R.circleFrame j t)
      (hcore : ∀ t, spaceEquiv (N.circle (e (.inr 0)) t) = τ i (t, 0) ∧
        IsPositiveMultiple (deriv (fun t => τ i (t, 0)) t) (tubeVector τ i t)
          (spaceEquiv (N.circleFrame (e (.inr 0)) t)))
      (hmer : ∀ t,
        spaceEquiv (N.circle (e (.inr 1)) (TangleB.negParam b t)) = τ i (0, unitPoint t) ∧
        IsPositiveMultiple (deriv (fun t => τ i (0, unitPoint t)) t)
          (fderiv ℝ (τ i) (0, unitPoint t) (0, unitPoint t))
          (spaceEquiv (N.circleFrame (e (.inr 1)) (TangleB.negParam b t)))) :
      Relation.EqvGen TangleMove ⟨k, N⟩ ⟨m, R⟩ := by
    obtain ⟨D, eD, ψ, K, c₀, c₁, hg, hc₀, hc₁, hK, hKsub, hKfix, hD0, hD1⟩ :=
      exists_pairGluing hτ i hp
    have hoff : ∀ p, (p ∉ TangleB.openBox R.width R.height ∨ p ∈ R.carrier) →
        boxSphere p ∉ K := fun p hp' hm => by
      obtain ⟨_, ⟨q, rfl⟩, e1⟩ := hKsub hm
      have e2 : τ i q = spaceEquiv p := Canon.toSphereThree_injective e1
      have h2 := hR q
      rw [e2, spaceEquiv.symm_apply_apply] at h2
      exact hp'.elim (fun h => h h2.1) h2.2
    have hext : ∀ᶠ q in 𝓝ˢ (boxExterior R.width R.height),
        q ∉ D.toLink.sphereImage ∧ ψ q = q := by
      refine eventually_nhdsSet_iff_exists.2 ⟨Kᶜ, hK.isOpen_compl, fun q hq hm => ?_,
        fun q hq => ⟨(hKfix q hq).2, (hKfix q hq).1⟩⟩
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hKsub hm
      exact hq ⟨spaceEquiv.symm (τ i p), (hR p).1, by simp [boxSphere]⟩
    have hu : ∀ᶠ p in 𝓝ˢ R.carrier, ContDiffAt ℝ ∞ spaceEquiv p ∧
        spaceEquiv p ∉ D.toLink.image ∧ ψ (toSphereThree (spaceEquiv p)) = boxSphere p := by
      refine eventually_nhdsSet_iff_exists.2 ⟨boxSphere ⁻¹' Kᶜ,
        hK.isOpen_compl.preimage (boxSphere_spec 0).2.2.1, fun p hp' => hoff p (.inr hp'),
        fun p hp' => ⟨spaceEquiv.contDiff.contDiffAt,
          fun hm => (hKfix _ hp').2 (mem_image_of_mem _ hm), (hKfix _ hp').1⟩⟩
    obtain ⟨S, ⟨hSw, hSh, hSa, hSc, hSl⟩, hS⟩ := exists_normalForm_eqvGen hg hext hu
    have hid : ∀ p v : ℝ × ℝ × ℝ,
        fderiv ℝ (readBox (Diffeomorph.refl (𝓡 3) SphereThree ∞) ∘ ⇑spaceEquiv) p v = v :=
      fun p v => by
        rw [show readBox (Diffeomorph.refl (𝓡 3) SphereThree ∞) ∘ ⇑spaceEquiv = id by
          rw [readBox_refl]; exact funext spaceEquiv.symm_apply_apply, fderiv_id]
        rfl
    simp only [hid] at hSa hSc
    simp only [readBox_refl, spaceEquiv.symm_apply_apply, ContinuousLinearEquiv.fderiv,
      ContinuousLinearEquiv.coe_coe] at hSa hSc hSl
    let e' : Fin (m + D.numComponents) ≃ Fin k :=
      finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr eD.symm).trans e)
    have he : ∀ j, e' (Fin.castAdd _ j) = e (.inl j) := fun j => by simp [e']
    have he' : ∀ x, e' (Fin.natAdd m (eD x)) = e (.inr x) := fun x => by simp [e']
    let r : Fin (m + D.numComponents) → Bool :=
      Fin.addCases (fun _ => false) fun l => decide (l = eD 1) && b
    have hr0 : r (Fin.natAdd m (eD 0)) = false := by simp [r]
    have hr1 : r (Fin.natAdd m (eD 1)) = b := by simp [r]
    have hcurve : ∀ j t, N.circle (e' j) t = S.circle j (TangleB.negParam (r j) t) := by
      intro j t
      induction j using Fin.addCases with
      | left j =>
        rw [he, (hold j t).1, show r (Fin.castAdd _ j) = false by simp [r], (hSc j _).1]
        rfl
      | right l =>
        obtain ⟨x, rfl⟩ := eD.surjective l
        rw [he', (hSl (eD x) _).1]
        refine spaceEquiv.injective ?_
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl
        · rw [hr0, (hD0 _).1]
          exact (hcore t).1
        · rw [hr1, (hD1 _).1, ← (hmer _).1, TangleB.negParam_negParam]
    refine (Relation.EqvGen.symm _ _ (.rel _ _ (tangleMove_of_framings e' r
      (hw.trans hSw.symm) (hh.trans hSh.symm) (fun l t ht => ⟨?_, ?_⟩) hcurve
      fun j => ?_))).trans _ _ _ hS
    · rw [(harc l t ht).1, (hSa l t ht).1]
    · rw [(harc l t ht).2, (hSa l t ht).2]
      exact IsPositiveMultiple.refl _ _
    have hS' := isFraming_circle S j (r j)
    have hN : Canon.IsFraming (fun t => spaceEquiv (S.circle j (TangleB.negParam (r j) t)))
        fun t => spaceEquiv (N.circleFrame (e' j) t) := by
      simpa [hcurve, TangleB.negParam] using isFraming_circle N (e' j) false
    refine areFramingsHomotopic_of_multiple hS' hN fun t => ?_
    induction j using Fin.addCases with
    | left j =>
      rw [he, (hold j t).2, show r (Fin.castAdd _ j) = false by simp [r]]
      simp only [TangleB.negParam, Bool.false_eq_true, if_false, (hSc j t).2]
      exact IsPositiveMultiple.refl _ _
    | right l =>
      obtain ⟨x, rfl⟩ := eD.surjective l
      simp only [(hSl (eD x) _).1, (hSl (eD x) _).2, ContinuousLinearEquiv.apply_symm_apply, he']
      rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl
      · simp only [hr0, TangleB.negParam, Bool.false_eq_true, if_false,
          (hD0 _).1, (hD0 _).2]
        exact (hcore t).2.of_smul hc₀
      · obtain ⟨ε, hε, hdt⟩ := exists_deriv_negParam b (fun t => τ i (0, unitPoint t)) t
        simp only [hr1, (hD1 _).1, (hD1 _).2, hdt]
        have h := ((hmer (TangleB.negParam b t)).2.of_smul hc₁).smul_velocity hε
        rwa [TangleB.negParam_negParam] at h

/-- **Components in disjoint tubes off the rest and meridians of theirs are removed by the
moves.** -/
theorem eqvGen_of_pairs {T : Canon.Link} {τ : Fin T.numComponents → ℝ × ℂ → E}
    (hτ : T.IsOpenTubeFamily τ) {n : ℕ} (ι : Fin n → Fin T.numComponents) (hι : Injective ι)
    {R : FramedTangleB a m}
    (hR : ∀ j p, spaceEquiv.symm (τ (ι j) p) ∈ TangleB.openBox R.width R.height ∧
      spaceEquiv.symm (τ (ι j) p) ∉ R.carrier)
    {N : FramedTangleB a k} (e : Fin m ⊕ (Fin n ⊕ Fin n) ≃ Fin k)
    (hw : N.width = R.width) (hh : N.height = R.height)
    (harc : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, N.arc l t = R.arc l t ∧ N.arcFrame l t = R.arcFrame l t)
    (hold : ∀ j t, N.circle (e (.inl j)) t = R.circle j t ∧
      N.circleFrame (e (.inl j)) t = R.circleFrame j t)
    (hcore : ∀ j t, spaceEquiv (N.circle (e (.inr (.inl j))) t) = τ (ι j) (t, 0) ∧
      IsPositiveMultiple (deriv (fun t => τ (ι j) (t, 0)) t) (tubeVector τ (ι j) t)
        (spaceEquiv (N.circleFrame (e (.inr (.inl j))) t)))
    (hmer : ∀ j t, spaceEquiv (N.circle (e (.inr (.inr j))) t) = τ (ι j) (0, unitPoint t) ∧
      IsPositiveMultiple (deriv (fun t => τ (ι j) (0, unitPoint t)) t)
        (fderiv ℝ (τ (ι j)) (0, unitPoint t) (0, unitPoint t))
        (spaceEquiv (N.circleFrame (e (.inr (.inr j))) t))) :
    Relation.EqvGen TangleMove ⟨k, N⟩ ⟨m, R⟩ := by
  induction n generalizing k with
  | zero =>
    let e₀ : Fin m ≃ Fin k := (Equiv.sumEmpty _ _).symm.trans e
    exact .symm _ _ (.rel _ _ (tangleMove_of_eq e₀ hw hh harc fun j t => hold j t))
  | succ n ih =>
    let e₁ : Fin m ⊕ (Fin n ⊕ Fin n) ≃ Fin (m + (n + n)) :=
      ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
    let f : Fin (m + (n + n)) ↪ Fin k := ⟨fun x =>
        e ((e₁.symm x).map id (Sum.map Fin.succ Fin.succ)),
      e.injective.comp (((injective_id).sumMap
        ((Fin.succ_injective n).sumMap (Fin.succ_injective n))).comp e₁.symm.injective)⟩
    have hf : ∀ x, f (e₁ x) = e (x.map id (Sum.map Fin.succ Fin.succ)) := fun x => by simp [f]
    let R₁ := selectCircles N f
    have hbij : Bijective (Sum.elim f ![e (.inr (.inl 0)), e (.inr (.inr 0))]) := by
      refine ⟨f.injective.sumElim ?_ ?_, fun x => ?_⟩
      · intro x y h
        fin_cases x <;> fin_cases y <;> first | rfl | exact absurd (e.injective h) (by simp)
      · intro x y h
        obtain ⟨x, rfl⟩ := e₁.surjective x
        rw [hf] at h
        fin_cases y <;> have h' := e.injective h <;> revert h' <;>
          rcases x with j | j | j <;> simp [Fin.succ_ne_zero]
      · obtain ⟨(j | j | j), rfl⟩ := e.surjective x
        · exact ⟨.inl (e₁ (.inl j)), hf _⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          exacts [⟨.inr 0, rfl⟩, ⟨.inl (e₁ (.inr (.inl j))), hf _⟩]
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          exacts [⟨.inr 1, rfl⟩, ⟨.inl (e₁ (.inr (.inr j))), hf _⟩]
    have hc : ∀ j t,
        R₁.circle j t = N.circle (f j) t ∧ R₁.circleFrame j t = N.circleFrame (f j) t :=
      fun _ _ => ⟨rfl, rfl⟩
    refine (eqvGen_of_pair hτ (ι 0) (R := R₁) (fun p => ⟨?_, ?_⟩) (Equiv.ofBijective _ hbij) false
      rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (hcore 0) (hmer 0)).trans _ _ _ ?_
    · show _ ∈ TangleB.openBox N.width N.height
      rw [hw, hh]
      exact (hR 0 p).1
    · rintro (hm | hm)
      · obtain ⟨l, t, ht, e'⟩ := mem_iUnion.1 hm
        refine (hR 0 p).2 (.inl (mem_iUnion.2 ⟨l, t, ht, ?_⟩))
        rw [← (harc l t ht).1]
        exact e'
      · obtain ⟨x, t, e'⟩ := mem_iUnion.1 hm
        obtain ⟨x, rfl⟩ := e₁.surjective x
        rw [show R₁.circle (e₁ x) t = N.circle (f (e₁ x)) t from rfl, hf] at e'
        rcases x with j | j | j
        · exact (hR 0 p).2 (.inr (mem_iUnion.2 ⟨j, t, (hold j t).1.symm.trans e'⟩))
        · refine Fin.succ_ne_zero j (hι (hτ.eq_imp _ _ (t, 0) p ?_).1)
          rw [← (hcore j.succ t).1]
          exact (congrArg spaceEquiv e').trans (spaceEquiv.apply_symm_apply _)
        · refine Fin.succ_ne_zero j (hι (hτ.eq_imp _ _ (0, unitPoint t) p ?_).1)
          rw [← (hmer j.succ t).1]
          exact (congrArg spaceEquiv e').trans (spaceEquiv.apply_symm_apply _)
    · refine ih (fun j => ι j.succ) (hι.comp (Fin.succ_injective n)) (fun j p => hR j.succ p)
        (N := R₁) e₁ hw hh harc (fun j t => ?_) (fun j t => ?_) fun j t => ?_
      · rw [(hc _ t).1, (hc _ t).2, hf]
        exact hold j t
      · rw [(hc _ t).1, (hc _ t).2, hf]
        exact hcore j.succ t
      · rw [(hc _ t).1, (hc _ t).2, hf]
        exact hmer j.succ t

end FiniteTypeFoundations.RelativeKirby

end
