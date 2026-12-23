/-
An adequate perturbation scheme with maps of all large Euler characteristics.
-/
import Canon.Geometry.SkeinCount.Scheme.Proofs.DiscreteFamily
import Canon.Geometry.SkeinCount.Scheme.Proofs.ZeroSection
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SkeinCount.CurveUnion
import Canon.Lemmas.SkeinCount.EmptyCurve
import Canon.Lemmas.SkeinCount.FlatChain
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.Magnetic.Area
import Canon.Lemmas.SkeinCount.ReversedCurve
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Adequate schemes without a bound on the Euler characteristic

Outside the hole of a magnetic term there are spheres of positive area, and reversed they have
negative area.  Any number of such pairs has the class zero.  So an adequate perturbation scheme can
have a map with any number of components at each parameter.

## Main result

* `SkeinsOnBranes.exists_isAdequate_infinite`: such a scheme.
-/

open AlgebraicTopology Set SkeinsOnBranes Module Filter Topology
open ContactCurves.SkeinScheme FurtherProofs.OoguriVafa StatementNotions.CurveArea
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SkeinsOnBranes

namespace ManySpheres

attribute [local instance] SphereSurface.charts SphereSurface.surface

/-- A bump on the unit disc. -/
def bump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem pairing_eq (z : Fin 3 → ℂ) : Magnetic.pairing ![0, 1, 0] z = z 1 := by
  rw [Magnetic.pairing_apply]
  simp [Fin.sum_univ_three]

/-- The magnetic term over the unit disc in the plane of the second coordinate. -/
def magnet : MagneticTerm where
  normal := ![0, 1, 0]
  normal_ne_zero h := by simpa using congrFun h 1
  side := Complex.imCLM.comp (ContinuousLinearMap.proj 0)
  zone := Ioi 1
  isOpen_zone := isOpen_Ioi
  density := bump
  contDiff_density := bump.contDiff
  density_nonneg _ := bump.nonneg
  hole := Metric.closedBall 0 1
  isClosed_hole := Metric.isClosed_closedBall
  density_eq_zero _ hz := bump.zero_of_le_dist (not_le.1 hz).le
  chainMap_notMem w _ h := by
    have h1 : (1 : ℝ) ≤ (Flat.chainMap w 0).im := closure_minimal Ioi_subset_Ici_self isClosed_Ici h
    rw [(Flat.im_chainMap w).1] at h1
    norm_num at h1

/-- Three-space in the imaginary part of the first coordinate and the second coordinate. -/
def place : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℂ :=
  ContinuousLinearMap.pi ![
    (Complex.I / 2) • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2),
    (2 : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)), 0]

theorem place_apply (v : Fin 3 → ℝ) :
    place v = ![Complex.I / 2 * v 2, 2 * (v 0 + Complex.I * v 1), 0] := by
  ext i
  fin_cases i <;> simp [place, mul_add]

/-- A sphere about the edge of the magnetic term. -/
def sphere (c : ℝ) (z : OnePoint ℂ) : Fin 3 → ℂ :=
  place (SkeinCount.sphereVector z) + ![c + Complex.I, 0, 0]

theorem sphere_apply (c : ℝ) (z : OnePoint ℂ) : sphere c z =
    ![c + (1 + SkeinCount.sphereVector z 2 / 2 : ℝ) * Complex.I,
      2 * (SkeinCount.sphereVector z 0 + Complex.I * SkeinCount.sphereVector z 1), 0] := by
  rw [sphere, place_apply]
  ext i
  fin_cases i <;> simp
  ring

theorem injective_place : Function.Injective place := fun v w h => by
  rw [place_apply, place_apply] at h
  have h0 := congrArg Complex.im (congrFun h 0)
  have h1 := congrFun h 1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp at h0 h2 h3
  ext i
  fin_cases i
  exacts [h2, h3, h0]

theorem contMDiff_sphere (c : ℝ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (sphere c) :=
  (place.contDiff.contMDiff.comp contMDiff_sphereVector).add contMDiff_const

theorem hasMFDerivAt_sphere (c : ℝ) (p : OnePoint ℂ) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (sphere c) p
      (place.comp (mvfderiv (𝓡∂ 2) SkeinCount.sphereVector p)) :=
  (place.hasFDerivAt.add_const ![c + Complex.I, 0, 0]).hasMFDerivAt.comp p
    (contMDiff_sphereVector.mdifferentiable (by simp) p).hasMFDerivAt

theorem injective_mfderiv_sphere (c : ℝ) (p : OnePoint ℂ) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (sphere c) p) := by
  rw [(hasMFDerivAt_sphere c p).mfderiv]
  exact injective_place.comp (injective_mvfderiv_sphereVector p)

/-- The spheres miss the hole. -/
theorem sphere_mem_space (c : ℝ) (z : OnePoint ℂ) : sphere c z ∈ magnet.space := by
  rw [MagneticTerm.mem_space]
  intro h h'
  have h1 : (sphere c z 0).im = 1 := by
    have : magnet.side (sphere c z) ∈ frontier (Ioi (1 : ℝ)) := h
    rwa [frontier_Ioi] at this
  have h2 : ‖sphere c z 1‖ ≤ 1 := by
    have : Magnetic.pairing ![0, 1, 0] (sphere c z) ∈ Metric.closedBall (0 : ℂ) 1 := h'
    rwa [pairing_eq, mem_closedBall_zero_iff] at this
  have h3 := (SkeinCount.sphereVector_mem z).1.1
  rw [sphere_apply] at h1 h2
  have h4 := pow_le_one₀ (norm_nonneg _) h2 (n := 2)
  rw [Complex.sq_norm, Complex.normSq_apply] at h4
  simp [dotProduct, Fin.sum_univ_three] at h1 h3 h4
  rw [h1] at h3
  nlinarith

/-- The sphere as a closed curve outside the hole. -/
abbrev curve (c : ℝ) : NodalMap (Fin 3 → ℂ) magnet.space :=
  magnet.lift (sphereCurve (contMDiff_sphere c)) (sphere_mem_space c)

/-- The magnetic term along a sphere is positive over the disc and zero elsewhere. -/
theorem flux_sphere (c : ℝ) (p : OnePoint ℂ) : ∃ r : ℝ, 0 < r ∧
    magnet.flux ![(sphereCurve (contMDiff_sphere c)).partialDeriv p 1,
      (sphereCurve (contMDiff_sphere c)).partialDeriv p 0] =
        r * SkeinCount.sphereVector p 2 := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ := mvfderiv (𝓡∂ 2) SkeinCount.sphereVector p
  have hD (k) : (sphereCurve (contMDiff_sphere c)).partialDeriv p k =
      place (D (EuclideanSpace.single k 1)) :=
    DFunLike.congr_fun (hasMFDerivAt_sphere c p).mfderiv (EuclideanSpace.single k (1 : ℝ))
  have ht : SkeinCount.turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [SkeinCount.turn]
  have h0 : D (EuclideanSpace.single 0 1) =
      SkeinCount.sphereVector p ⨯₃ D (EuclideanSpace.single 1 1) :=
    ht ▸ mvfderiv_sphereVector_turn p _
  have hv : SkeinCount.sphereVector p ⬝ᵥ D (EuclideanSpace.single 1 1) = 0 :=
    dotProduct_mvfderiv contMDiff_sphereVector
      (fun q => (SkeinCount.sphereVector_mem q).1.1) p _
  have hne : D (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
    have := injective_mvfderiv_sphereVector p (h.trans (map_zero D).symm)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
  rw [hD, hD, h0]
  set v := SkeinCount.sphereVector p
  set w := D (EuclideanSpace.single 1 1)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨4 * (w ⬝ᵥ w), mul_pos four_pos (Finset.sum_pos' (fun i _ => mul_self_nonneg (w i))
    ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩), ?_⟩
  rw [MagneticTerm.flux_apply, show Magnetic.pairing magnet.normal = Magnetic.pairing ![0, 1, 0]
    from rfl, pairing_eq, pairing_eq, place_apply, place_apply, Manifold.FlatKahlerPlane.area_apply]
  simp [cross_apply, dotProduct, Fin.sum_univ_three] at hv ⊢
  linear_combination (-4 * w 2) * hv

/-- The spheres have positive area. -/
theorem componentArea_curve_pos (c : ℝ) (p : OnePoint ℂ) :
    0 < (curve c).componentArea magnet.symplectic p := by
  have : ConnectedSpace (sphereCurve (contMDiff_sphere c)).carrier :=
    inferInstanceAs (ConnectedSpace (OnePoint ℂ))
  refine MagneticTerm.componentArea_lift_pos (u := sphereCurve (contMDiff_sphere c))
    (hu := sphere_mem_space c) (fun q hq => ?_) (fun q => ?_) ⟨OnePoint.infty, ?_⟩ p
  · rw [SphereSurface.boundary_eq_empty] at hq
    exact hq.elim
  · obtain ⟨r, hr, h⟩ := flux_sphere c q
    rw [h, MagneticTerm.factor]
    split_ifs with hz
    · have hz' : 1 < (sphere c q 0).im := hz
      rw [sphere_apply] at hz'
      simp at hz'
      exact mul_nonneg (magnet.density_nonneg _) (mul_pos hr hz').le
    · rw [zero_mul]
  · obtain ⟨r, hr, h⟩ := flux_sphere c OnePoint.infty
    have hinf : SkeinCount.sphereVector OnePoint.infty = ![0, 0, 1] := rfl
    have hz : magnet.side (sphere c OnePoint.infty) ∈ magnet.zone := by
      show 1 < (sphere c OnePoint.infty 0).im
      rw [sphere_apply, hinf]
      simp
    have hd : Magnetic.pairing magnet.normal (sphere c OnePoint.infty) = 0 := by
      refine (pairing_eq _).trans ?_
      rw [sphere_apply, hinf]
      simp
    have h1 : magnet.factor (sphere c OnePoint.infty) = 1 := by
      rw [MagneticTerm.factor, if_pos hz, hd]
      exact bump.one_of_mem_closedBall (by simp [bump])
    rw [h, hinf]
    show 0 < magnet.factor (sphere c OnePoint.infty) * (r * 1)
    rw [h1]
    simpa using hr

/-- The spheres have one class. -/
theorem hasClass_curve (c : ℝ) : (curve c).HasClass magnet.brane 0
    (magnet.brane.absoluteClass 0 (JHolomorphic.sphereClass (curve 0).toFun)) := by
  let g (c : ℝ) : C(OnePoint ℂ, magnet.space) := ⟨_, (curve c).contMDiff_toFun.continuous⟩
  have h (c) : SphereDegree.push (g c) (mapsTo_empty _ ∅) SphereDegree.fundamental =
    JHolomorphic.sphereClass (curve c).toFun := JHolomorphic.map_sphereClass (g c)
  have hc : Continuous fun q : OnePoint ℂ × unitInterval => sphere (q.2 * c) q.1 :=
    (place.continuous.comp (SkeinCount.continuous_sphereVector.comp continuous_fst)).add
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have h1 : JHolomorphic.sphereClass (curve 0).toFun =
      JHolomorphic.sphereClass (curve c).toFun := by
    rw [← h, ← h]
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ?_) SphereDegree.fundamental
    exact relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ _) (mapsTo_empty _ _)
      (⟨fun q => ⟨sphere (q.2 * c) q.1, sphere_mem_space _ _⟩, hc.subtype_mk _⟩ :
        C(OnePoint ℂ × unitInterval, magnet.space))
      (fun x => Subtype.ext (congrArg (sphere · x) (zero_mul c)))
      (fun x => Subtype.ext (congrArg (sphere · x) (one_mul c))) (fun x hx => hx.elim) 2
  rw [h1]
  exact hasClass_sphereCurve (curve c).contMDiff_toFun magnet.brane.toBraneFamily 0

/-- The area is determined by the class. -/
theorem exists_area_hom : ∃ a : magnet.brane.RelativeClass →+ ℝ,
    ∀ (u : NodalMap (Fin 3 → ℂ) magnet.space) (A : magnet.brane.RelativeClass),
      u.HasClass magnet.brane 0 A → u.area magnet.symplectic = a A := by
  classical
  refine exists_area_hom_of_retraction (ι := Subtype.val) (U := magnet.space)
    (r := fun z => if h : z ∈ magnet.space then ⟨z, h⟩ else ⟨_, sphere_mem_space 0 OnePoint.infty⟩)
    contMDiff_subtype_val magnet.space.isOpen (fun z hz => ?_) (fun x => x.2) (fun x => dif_pos x.2)
    (κ := id) (O := univ) (ρ := id) contMDiff_id isOpen_univ contMDiffOn_id (fun _ => trivial)
    (fun _ => rfl) magnet.brane.toBraneFamily 0
  refine ((ContMDiffAt.subtypeVal_comp_iff _ _ z).1
    (contMDiffAt_id.congr_of_eventuallyEq ?_)).contMDiffWithinAt
  filter_upwards [magnet.space.isOpen.mem_nhds hz] with y hy
  exact congrArg Subtype.val (dif_pos hy)

/-- The map is made of spheres over `I`, and it has the class `A` and the Euler characteristic
`n`. -/
structure IsPart (u : NodalMap (Fin 3 → ℂ) magnet.space) (I : Set ℝ)
    (A : magnet.brane.RelativeClass) (n : ℤ) : Prop where
  isEmbedded : u.IsEmbedded
  isTransverse : u.IsTransverse magnet.brane.toBraneFamily 0
  re_mem : ∀ p, ((u.toFun p).1 0).re ∈ I
  hasClass : u.HasClass magnet.brane 0 A
  componentArea_ne_zero : ∀ p, u.componentArea magnet.symplectic p ≠ 0
  smoothedEuler_eq : u.smoothedEuler = n

/-- Spheres over disjoint sets. -/
theorem IsPart.union {u v : NodalMap (Fin 3 → ℂ) magnet.space} {I J : Set ℝ}
    {A A' : magnet.brane.RelativeClass} {n m : ℤ} (hu : IsPart u I A n) (hv : IsPart v J A' m)
    (h : Disjoint I J) : IsPart (u.union v) (I ∪ J) (A + A') (n + m) where
  isEmbedded := by
    refine ⟨rfl, hu.isEmbedded.2.1.sumElim hv.isEmbedded.2.1 fun p q hpq =>
      h.ne_of_mem (hu.re_mem p) (hv.re_mem q) (congrArg (fun x => (x.1 0).re) hpq), fun p => ?_⟩
    rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (u.union v).toFun p = _ from
      NodalMap.mfderiv_union u v p]
    rcases p with p | p
    exacts [hu.isEmbedded.2.2 p, hv.isEmbedded.2.2 p]
  isTransverse := hu.isTransverse.union hv.isTransverse
  re_mem p := p.rec (fun p => .inl (hu.re_mem p)) fun p => .inr (hv.re_mem p)
  hasClass := hu.hasClass.union hv.hasClass
  componentArea_ne_zero p := by
    rw [NodalMap.componentArea_union]
    exact p.rec hu.componentArea_ne_zero hv.componentArea_ne_zero
  smoothedEuler_eq := by
    obtain ⟨k, hk⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) u.carrier
    obtain ⟨l, hl⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) v.carrier
    have h1 := ((hk.mono (le_max_left k l)).sum (hl.mono (le_max_right k l))).2
    rw [← hu.smoothedEuler_eq, ← hv.smoothedEuler_eq, NodalMap.smoothedEuler,
      NodalMap.smoothedEuler, NodalMap.smoothedEuler, hu.isEmbedded.1, hv.isEmbedded.1]
    simpa using h1

/-- A closed curve off the chain is transverse to the brane. -/
theorem isTransverse_of_boundary_eq_empty {u : NodalMap (Fin 3 → ℂ) magnet.space}
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) (h : ∀ p, 0 < ((u.toFun p).1 0).im) :
    u.IsTransverse magnet.brane.toBraneFamily 0 := by
  refine ⟨hu ▸ mapsTo_empty _ _, fun p hp => absurd hp.1 (hu ▸ notMem_empty p),
    fun p _ => ⟨fun ⟨x, hx⟩ => ?_, fun w hw => ?_⟩⟩
  · have h1 : Flat.real x 0 = (u.toFun p).1 0 := congrArg (fun x => x.1 0) hx
    exact (h p).ne' (h1 ▸ Flat.mem_range_real.1 (mem_range_self x) 0)
  · have h1 : (u.toFun p).1 0 = Flat.chainMap w 0 := congrArg (fun x => x.1 0) hw
    exact absurd (h1 ▸ (Flat.im_chainMap w).1) (h p).ne'

theorem im_sphere_pos (c : ℝ) (p : OnePoint ℂ) : 0 < (sphere c p 0).im := by
  have h := (SkeinCount.sphereVector_mem p).1.1
  simp [dotProduct, Fin.sum_univ_three] at h
  rw [sphere_apply]
  simp
  nlinarith [mul_self_nonneg (SkeinCount.sphereVector p 0),
    mul_self_nonneg (SkeinCount.sphereVector p 1)]

theorem re_sphere (c : ℝ) (p : OnePoint ℂ) : (sphere c p 0).re = c := by
  rw [sphere_apply]
  simp

theorem smoothedEuler_curve (c : ℝ) : (curve c).smoothedEuler = 2 := by
  refine (sub_zero _).trans ((eulerCharacteristic_eq_of_homeomorph (X := OnePoint ℂ)
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp))).trans ?_)
  rw [eulerCharacteristic_unitSphere]
  norm_num

/-- The class of a sphere. -/
abbrev sphereClass : magnet.brane.RelativeClass :=
  magnet.brane.absoluteClass 0 (JHolomorphic.sphereClass (curve 0).toFun)

theorem isPart_curve (c : ℝ) : IsPart (curve c) {c} sphereClass 2 where
  isEmbedded := by
    refine MagneticTerm.isEmbedded_lift ⟨rfl, fun p q h => ?_, injective_mfderiv_sphere c⟩
    exact SkeinCount.bijective_sphereVector.1
      (Subtype.ext (Prod.ext (injective_place (add_right_cancel h)) rfl))
  isTransverse := isTransverse_of_boundary_eq_empty SphereSurface.boundary_eq_empty
    (im_sphere_pos c)
  re_mem := re_sphere c
  hasClass := hasClass_curve c
  componentArea_ne_zero p := (componentArea_curve_pos c p).ne'
  smoothedEuler_eq := smoothedEuler_curve c

/-- The reverse of a sphere has the negative class. -/
theorem isPart_reverse (c : ℝ) : IsPart (curve c).reverse {c} (-sphereClass) 2 where
  isEmbedded := (isPart_curve c).isEmbedded.reverse
  isTransverse := isTransverse_of_boundary_eq_empty
    (eq_empty_of_forall_notMem (NodalMap.mapsTo_boundary_reverse (u := curve c) (L := ∅)
      (SphereSurface.boundary_eq_empty ▸ mapsTo_empty _ _)))
    (im_sphere_pos c)
  re_mem := re_sphere c
  hasClass := (hasClass_curve c).reverse
  componentArea_ne_zero p := by
    obtain ⟨a, ha⟩ := exists_area_hom
    have : ConnectedSpace (curve c).carrier := inferInstanceAs (ConnectedSpace (OnePoint ℂ))
    have : ConnectedSpace (curve c).reverse.carrier := inferInstanceAs (ConnectedSpace (OnePoint ℂ))
    have h1 : (curve c).reverse.area magnet.symplectic = -(curve c).area magnet.symplectic :=
      (ha _ _ (hasClass_curve c).reverse).trans
        ((map_neg a _).trans (congrArg _ (ha _ _ (hasClass_curve c)).symm))
    rw [NodalMap.componentArea_eq_area, h1, neg_ne_zero]
    exact (NodalMap.componentArea_eq_area (u := curve c) p).symm.trans_ne
      (componentArea_curve_pos c p).ne'
  smoothedEuler_eq := smoothedEuler_curve c

theorem isPart_empty : IsPart (.empty _ _) ∅ 0 0 where
  isEmbedded := isEmbedded_empty
  isTransverse := isTransverse_empty _ _
  re_mem p := p.elim
  hasClass := (isCurveAt_empty magnet.brane 0).2
  componentArea_ne_zero p := p.elim
  smoothedEuler_eq := smoothedEuler_empty

theorem IsPart.mono {u : NodalMap (Fin 3 → ℂ) magnet.space} {I J : Set ℝ}
    {A : magnet.brane.RelativeClass} {n : ℤ} (hu : IsPart u I A n) (h : I ⊆ J) : IsPart u J A n :=
  { hu with re_mem := fun p => h (hu.re_mem p) }

/-- Any number of pairs of spheres. -/
theorem exists_isPart (n : ℕ) : ∃ u, IsPart u (Iio (2 * n)) 0 (4 * n) := by
  induction n with
  | zero => exact ⟨_, isPart_empty.mono (empty_subset _)⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    have h1 := (isPart_curve (2 * n)).union (isPart_reverse (2 * n + 1)) (by simp)
    have h2 := hu.union h1 (by simp)
    rw [add_neg_cancel, add_zero] at h2
    refine ⟨_, (show (4 * n + (2 + 2) : ℤ) = 4 * (n + 1 : ℕ) by push_cast; ring) ▸ h2.mono ?_⟩
    push_cast
    rintro x (hx | rfl | rfl)
    · exact hx.out.trans (by linarith)
    · show (2 * n : ℝ) < _
      linarith
    · show (2 * n + 1 : ℝ) < _
      linarith

end ManySpheres

open ManySpheres

/-- **Adequacy does not bound the Euler characteristic**: there is an adequate perturbation scheme
with infinitely many maps above each Euler characteristic, none of them with a component of area
zero. -/
theorem exists_isAdequate_infinite : ∃ S : PerturbationScheme.{1} magnet.brane 0,
    S.IsAdequate univ (fun _ _ => 1) ∧ ∀ l,
      (∀ u ∈ S.moduli l, ∀ p, (S.curve u).componentArea magnet.symplectic p ≠ 0) ∧
      ∀ n : ℤ, {u ∈ S.moduli l | n ≤ (S.curve u).smoothedEuler}.Infinite := by
  choose u hu using exists_isPart
  have hcurve (n) : (u n).IsCurveAt magnet.brane.toBraneFamily 0 0 :=
    ⟨⟨{ u n with
        mapsTo_boundary := (hu n).isTransverse.1
        mapsTo_elliptic := fun p hp => absurd hp ((hu n).isEmbedded.1 ▸ Finset.notMem_empty _)
        isStable := fun p hp => absurd hp ((hu n).componentArea_ne_zero p) }, rfl⟩, (hu n).hasClass⟩
  have hinj {n m} (h : (u n).smoothedEuler = (u m).smoothedEuler) : n = m := by
    rw [(hu n).smoothedEuler_eq, (hu m).smoothedEuler_eq] at h
    omega
  let D : CurveFamily magnet.brane 0 :=
    { Label := ℕ
      curve := u
      eq_of_isomorphic := fun n m h => hinj h.smoothedEuler_eq
      hasCurveTopology := hasCurveTopology_of_discreteTopology _
      Param := Unit
      pathConnected := inferInstance
      time := fun _ => 0
      continuous_time := continuous_const
      moduli := fun _ => univ
      isCurveAt := fun n => ⟨0, hcurve n⟩
      isCurveAt_time := fun _ n _ => hcurve n }
  have : DiscreteTopology D.Label := inferInstanceAs (DiscreteTopology ℕ)
  refine ⟨D.scheme, D.isAdequate_of_discreteTopology (fun _ => rfl)
    (fun _ n => ⟨(hu n).isEmbedded, (hu n).isTransverse⟩) fun p => Subsingleton.finite ?_,
    fun l => ⟨?_, fun n => ?_⟩⟩
  · exact fun n hn m hm => hinj (congrArg Prod.fst (hn.trans hm.symm))
  · rintro _ ⟨n, -, rfl⟩
    show ∀ p, (D.map (D.point n)).componentArea magnet.symplectic p ≠ 0
    rw [D.map_point]
    exact (hu n).componentArea_ne_zero
  · refine ((Ici_infinite n.toNat).image D.point_injective.injOn).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨mem_image_of_mem _ (mem_univ m), ?_⟩
    show n ≤ (D.map (D.point m)).smoothedEuler
    rw [D.map_point]
    have h1 := hm.out
    exact (hu m).smoothedEuler_eq.ge.trans' (by omega)

end SkeinsOnBranes
