/-
Tests for tubes, meridians and longitudes.
-/
import Canon.Knot.Peripheral
import Canon.Knot.Tame
import Canon.Lemmas.Knot.SolidTorusTwist
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.HeisenbergFibre
import Canon.Lemmas.Knot.TorusKnotLongitude
import Canon.Lemmas.Knot.TubeCoreComplement
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold3.TubeSolidTorus

/-!
# Tests for tubes, meridians and longitudes

* `Knot.IsTube`: the subsets of the 3-sphere with a tube are the tame knots; in a space charted on Euclidean
  `3`-space, such as the 3-sphere, a tube is an embedding of the solid torus with core the knot,
  as in the source; the standard tube of the great circle of the 3-sphere; a tube determines its
  knot, which is an embedded circle that does not fill the space; a tube maps the open solid
  torus of every radius onto a neighbourhood of the knot; a finite-dimensional real normed space
  with a tube has dimension `3`, so the solid torus in a hyperplane of Euclidean `4`-space is not
  a tube; constant maps are not tubes.
* `Knot.IsTube.boundaryTorus`: it is an embedded torus, disjoint from the rest of the tube; for
  the standard tube it is the torus `x₂² + x₃² = 1 / 4`.
* `Knot.IsTube.meridian`, `Knot.IsTube.longitude`: the loops that represent the meridian and the
  parallel; the meridian circle is simple and essential on the boundary torus, and the mirrored
  tube has the inverse meridian; the meridian bounds a disc of the tube, and the parallel of the identity tube of the
  solid torus does not; they commute and meet in one point, and the curve on the boundary torus
  that winds `a` times along the knot and `b` times around it has the class
  `parallel ^ a * meridian ^ b`;
  these two classes generate the image of the fundamental group of the boundary torus;
  the longitude is homologically trivial, it is characterised by this, and it does not change
  when the tube is twisted around the knot.
* The solid tori around the right-handed trefoil: they are tubes, the meridian links the knot
  once and has infinite order, the longitude is the parallel unwound by its linking number with
  the knot, and it is not trivial in the knot group.
* Tubes in the 3-sphere, smooth or not: the abelianised knot group is infinite cyclic, generated
  by the class of the meridian; exactly one product `parallel * meridian ^ n` is homologically
  trivial, so the longitude is never the default, and it is the product with that exponent.
* Smooth knots in the 3-sphere: the solid torus of a smooth tube is a tube; its longitude is the
  parallel unwound by the framing number of the tube, and it is the parallel exactly for the
  zero-framed tubes of `Knot.Tube.IsZeroFramed`; the meridian of a tube that preserves orientation
  has linking number `+1` with the knot, that of any other tube `-1`.
* A knot outside the 3-sphere, the fibre of the Heisenberg nilmanifold over the centre of the
  base torus: the longitude of the round tube is the parallel times the meridian, and it is
  neither trivial nor the parallel.
* The complement of a knot with a tube in a Hausdorff 3-manifold: it is homeomorphic to the
  interior of the exterior of the knot, the complement of the open tube of half the thickness.
-/

namespace Knot

open Topology Metric
open scoped unitInterval

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-! ### Tubes -/

/-- Property. In the 3-sphere the subsets with a tube are the tame knots (`Knot.IsTame`): a set
is tame exactly when it has a tube, and every tube of it is a compact neighbourhood of it. -/
theorem isTame_iff_exists_isTube (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTame K ↔ ∃ ν, IsTube K ν ∧ IsCompact (Set.range ν) ∧ Set.range ν ∈ 𝓝ˢ K :=
  ⟨fun ⟨ν, h⟩ => ⟨ν, h, isCompact_range h.1.continuous, h.2.2⟩, fun ⟨ν, h, _⟩ => ⟨ν, h⟩⟩

/-- Property (the source's form). In a space charted on Euclidean `3`-space, such as the
3-sphere, a tube of `K` is an embedding of the solid torus that maps the core circle onto `K`:
there its image is a neighbourhood of `K` by invariance of domain. -/
theorem isTube_iff_isEmbedding [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsTube K ν ↔ IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => IsTube.of_isEmbedding h.1 h.2⟩

/-- Property. In a Hausdorff space charted on Euclidean `3`-space every continuous injective map
of the solid torus is a tube of the image of its core circle. -/
theorem isTube_of_continuous_of_injective [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hc : Continuous ν)
    (hi : Function.Injective ν) : IsTube (ν '' {p | (p.2 : ℂ) = 0}) ν :=
  IsTube.of_isEmbedding (hc.isClosedEmbedding hi).isEmbedding rfl

/-- Example. The standard tube `(z, w) ↦ (√(1 - |w|² / 4) z, w / 2)` is a tube of the great
circle `x₂ = x₃ = 0` of the 3-sphere. -/
theorem isTube_sphereTube : IsTube Sphere3.greatCircle sphereTube :=
  IsTube.of_isEmbedding (continuous_sphereTube.isClosedEmbedding injective_sphereTube).isEmbedding
    image_sphereTube_core

/-- Example. The identity of the solid torus is a tube of its core circle. -/
theorem isTube_id_core :
    IsTube ({p | (p.2 : ℂ) = 0} : Set (Circle × Metric.closedBall (0 : ℂ) 1)) id :=
  ⟨IsEmbedding.id, Set.image_id _, by rw [Set.range_id]; exact Filter.univ_mem⟩

/-- Property. The image of a tube of `K` is a neighbourhood of `K`, and so is the image of the
open solid torus `|w| < r` of every radius `r > 0`: a tube is a tubular neighbourhood. -/
theorem IsTube.image_lt_mem_nhdsSet (h : IsTube K ν) {r : ℝ} (hr : 0 < r) :
    Set.range ν ∈ 𝓝ˢ K ∧ ν '' {p | ‖(p.2 : ℂ)‖ < r} ∈ 𝓝ˢ K := by
  refine ⟨h.2.2, h.image_mem_nhdsSet ?_⟩
  have ho : IsOpen {p : Circle × Metric.closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  refine ho.mem_nhdsSet.2 fun p hp => ?_
  have hp' : (p.2 : ℂ) = 0 := hp
  show ‖(p.2 : ℂ)‖ < r
  rw [hp', norm_zero]
  exact hr

/-- Property. A finite-dimensional real normed space that contains a knot with a tube has
dimension `3`: a tube is a neighbourhood of the knot. -/
theorem IsTube.finrank_eq_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {ν : Circle × Metric.closedBall (0 : ℂ) 1 → E}
    (h : IsTube K ν) : Module.finrank ℝ E = 3 := by
  refine le_antisymm (finrank_le_three_of_interior_range_nonempty h.1
    ⟨ν (1, 0), mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 h.2.2 _ ?_)⟩)
    (three_le_finrank_of_continuous_of_injective h.1.continuous h.1.injective)
  rw [← h.2.1]
  exact ⟨(1, 0), rfl, rfl⟩

/-- Non-example. The standard solid torus of Euclidean `3`-space, placed in the hyperplane
`ℝ³ × {0}` of the `4`-dimensional space `ℝ³ × ℝ`, is an embedded solid torus, but it is not a
tube of any set: it is not a neighbourhood of its core circle. -/
theorem not_isTube_standardTube_hyperplane (K : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    IsEmbedding (fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (standardTube p, (0 : ℝ))) ∧
      ¬ IsTube K fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (standardTube p, (0 : ℝ)) := by
  refine ⟨((continuous_standardTube.prodMk continuous_const).isClosedEmbedding fun p q hpq =>
    injective_standardTube (congrArg Prod.fst hpq)).isEmbedding, fun h => ?_⟩
  have h4 := h.finrank_eq_three
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at h4
  omega

/-- Property. The core parametrisation `z ↦ ν (z, 0)` of a tube of `K` has image `K`. -/
theorem IsTube.range_core (h : IsTube K ν) : Set.range (fun z : Circle => ν (z, 0)) = K := by
  rw [← h.2.1]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, rfl⟩
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = 0 := Subtype.ext hw
    exact ⟨z, by rw [hw']⟩

/-- Property. The core parametrisation `z ↦ ν (z, 0)` of a tube is an embedding of the circle:
a knot with a tube is an embedded circle. -/
theorem IsTube.isEmbedding_core (h : IsTube K ν) : IsEmbedding fun z : Circle => ν (z, 0) := by
  have h1 : IsEmbedding fun z : Circle => (z, (0 : Metric.closedBall (0 : ℂ) 1)) :=
    isEmbedding_prodMkLeft 0
  exact h.1.comp h1

/-- Property. A tube determines its knot. -/
theorem IsTube.eq_of_isTube (h : IsTube K ν) {K' : Set M} (h' : IsTube K' ν) : K = K' :=
  h.2.1.symm.trans h'.2.1

/-- Property. A knot with a tube is compact. -/
theorem IsTube.isCompact (h : IsTube K ν) : IsCompact K := by
  rw [← h.range_core]
  exact isCompact_range h.isEmbedding_core.continuous

/-- Property. An open embedding of the ambient space into another space, for instance a
homeomorphism, carries a tube of `K` to a tube of the image of `K`. -/
theorem IsTube.comp_isOpenEmbedding (h : IsTube K ν) {f : M → N} (hf : IsOpenEmbedding f) :
    IsTube (f '' K) (f ∘ ν) := by
  refine ⟨hf.isEmbedding.comp h.1, by rw [Set.image_comp, h.2.1], ?_⟩
  obtain ⟨O, hO, hKO, hOr⟩ := mem_nhdsSet_iff_exists.1 h.2.2
  refine mem_nhdsSet_iff_exists.2 ⟨f '' O, hf.isOpenMap _ hO, Set.image_mono hKO, ?_⟩
  rw [Set.range_comp]
  exact Set.image_mono hOr

/-- Non-example. A constant map is not a tube of any set. -/
theorem not_isTube_const (K : Set M) (x : M) :
    ¬ IsTube K fun _ : Circle × Metric.closedBall (0 : ℂ) 1 => x := by
  intro h
  have h1 : ((1 : Circle), (0 : Metric.closedBall (0 : ℂ) 1)) = ((-1 : Circle), 0) :=
    h.1.injective rfl
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg (fun p => (p.1 : ℂ)) h1
  norm_num at h2

/-- Non-example. No map is a tube of the empty set. -/
theorem not_isTube_empty : ¬ IsTube (∅ : Set M) ν := by
  intro h
  have h1 : ν (1, 0) ∈ (∅ : Set M) := by
    rw [← h.2.1]
    exact ⟨(1, 0), rfl, rfl⟩
  exact h1

/-- Non-example. No map is a tube of the whole space: the boundary of the tube lies off the
knot. -/
theorem not_isTube_univ : ¬ IsTube (Set.univ : Set M) ν := fun h =>
  h.torus_notMem (1, 1) (Set.mem_univ _)

/-- Non-example. The standard tube of the great circle `x₂ = x₃ = 0` is not a tube of the great
circle `x₀ = x₁ = 0`. -/
theorem not_isTube_sphereTube_other :
    ¬ IsTube {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} sphereTube := by
  intro h
  have h1 := h.eq_of_isTube isTube_sphereTube
  have h2 : sphereTube (1, 0) ∈ Sphere3.greatCircle := by
    rw [← isTube_sphereTube.2.1]
    exact ⟨(1, 0), rfl, rfl⟩
  rw [← h1] at h2
  have h3 : (sphereTube (1, 0)).1 0 = 0 := h2.1
  simp [sphereTube, tubeRadius] at h3

/-! ### The boundary torus -/

/-- Value. The boundary torus of a tube `ν` at `(z, w)` is the point `ν (z, w)`. -/
theorem IsTube.coe_boundaryTorus (h : IsTube K ν) (p : Circle × Circle) :
    (h.boundaryTorus p : M) =
      ν (p.1, ⟨(p.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe p.2).le⟩) :=
  rfl

/-- Property. The boundary torus of a tube is injective: it is an embedded torus. -/
theorem IsTube.injective_boundaryTorus (h : IsTube K ν) : Function.Injective h.boundaryTorus := by
  intro p q hpq
  have h1 : ν (torusInclusion p) = ν (torusInclusion q) := congrArg Subtype.val hpq
  have h2 := h.1.injective h1
  have h3 : p.1 = q.1 := congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 1 => x.1) h2
  have h4 : (p.2 : ℂ) = (q.2 : ℂ) :=
    congrArg (fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h2
  exact Prod.ext h3 (Circle.ext h4)

/-- Property. The boundary torus is disjoint from the image of the open solid torus. -/
theorem IsTube.boundaryTorus_ne (h : IsTube K ν) (p : Circle × Circle)
    (q : Circle × Metric.closedBall (0 : ℂ) 1) (hq : ‖(q.2 : ℂ)‖ < 1) :
    (h.boundaryTorus p : M) ≠ ν q := by
  intro h1
  have h2 : torusInclusion p = q := h.1.injective h1
  have h3 : ‖(q.2 : ℂ)‖ = 1 := by
    rw [← h2]
    exact Circle.norm_coe p.2
  linarith

/-- Example. The boundary torus of the standard tube of the great circle lies on the torus
`x₂² + x₃² = 1 / 4` of the 3-sphere, and its last two coordinates are those of `w / 2`. -/
theorem boundaryTorus_sphereTube (h : IsTube Sphere3.greatCircle sphereTube)
    (p : Circle × Circle) :
    (h.boundaryTorus p).1.1 2 = (p.2 : ℂ).re / 2 ∧
      (h.boundaryTorus p).1.1 3 = (p.2 : ℂ).im / 2 ∧
      (h.boundaryTorus p).1.1 2 ^ 2 + (h.boundaryTorus p).1.1 3 ^ 2 = 1 / 4 := by
  have h2 : (h.boundaryTorus p).1.1 2 = (p.2 : ℂ).re / 2 := by
    simp [IsTube.boundaryTorus, torusInclusion, sphereTube]
  have h3 : (h.boundaryTorus p).1.1 3 = (p.2 : ℂ).im / 2 := by
    simp [IsTube.boundaryTorus, torusInclusion, sphereTube]
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3]
  have hc := circle_re_sq_add_im_sq p.2
  nlinarith

/-- Example. The projection of the complement of the great circle to the circle (the direction
of the last two coordinates) sends the point `(z, w)` of the boundary torus of the standard tube
to `w`. -/
theorem toCircle_boundaryTorus_sphereTube (h : IsTube Sphere3.greatCircle sphereTube)
    (p : Circle × Circle) : Sphere3.toCircle (h.boundaryTorus p) = p.2 :=
  toCircle_eq_of_coe_eq_sphereTube _ p.1 p.2 rfl

/-! ### Meridian, parallel and longitude -/

/-- Value. The meridian of a tube `ν` at `(z, w)` is the class of every loop of the knot
complement with the values `ν (z, w * exp (2πt))`. -/
theorem IsTube.meridian_eq_of_forall (h : IsTube K ν) (p : Circle × Circle)
    (γ : Path (h.boundaryTorus p) (h.boundaryTorus p))
    (hγ : ∀ t : I, γ t = h.boundaryTorus (p.1, p.2 * Circle.exp (2 * Real.pi * t))) :
    h.meridian p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have e : γ = (torusMeridianLoop p).map h.boundaryTorus.continuous := by
    ext t
    exact congrArg Subtype.val (hγ t)
  rw [e]
  rfl

/-- Value. The parallel of a tube `ν` at `(z, w)` is the class of every loop of the knot
complement with the values `ν (z * exp (2πt), w)`. -/
theorem IsTube.parallel_eq_of_forall (h : IsTube K ν) (p : Circle × Circle)
    (γ : Path (h.boundaryTorus p) (h.boundaryTorus p))
    (hγ : ∀ t : I, γ t = h.boundaryTorus (p.1 * Circle.exp (2 * Real.pi * t), p.2)) :
    h.parallel p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have e : γ = (torusParallelLoop p).map h.boundaryTorus.continuous := by
    ext t
    exact congrArg Subtype.val (hγ t)
  rw [e]
  rfl

/-- Property. The meridian of a tube bounds the meridian disc `ν ({z} × D²)` of the tube: its
image in the fundamental group of the ambient space is trivial. -/
theorem IsTube.map_subtypeVal_meridian (h : IsTube K ν) (p : Circle × Circle) :
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (h.boundaryTorus p)
      (h.meridian p) = 1 := by
  let g : C(closedBall (0 : ℂ) 1, M) := ⟨fun v => ν (p.1, v), h.1.continuous.comp (by fun_prop)⟩
  let c : Path (torusInclusion p).2 (torusInclusion p).2 :=
    ((torusMeridianLoop p).map torusInclusion.continuous).map continuous_snd
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have e : FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (h.boundaryTorus p)
      (h.meridian p) = FundamentalGroup.map g _
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) := rfl
  rw [e, Subsingleton.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) 1, map_one]
  rfl

/-- Property. The circle that represents the meridian is a simple closed curve on the boundary
torus: the loop `t ↦ ν (z, w * exp (2πt))` takes no value twice for `0 ≤ t < 1`. -/
theorem IsTube.injOn_meridianCircle (h : IsTube K ν) (p : Circle × Circle) :
    Set.InjOn (fun t : ℝ => h.boundaryTorus (p.1, p.2 * Circle.exp (2 * Real.pi * t)))
      (Set.Ico 0 1) := by
  intro s hs t ht e
  obtain ⟨-, e2⟩ := Prod.ext_iff.1 (h.injective_boundaryTorus e)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel e2)
  have hm' : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h1 : m = 0 := by
    rcases hs with ⟨hs0, hs1⟩
    rcases ht with ⟨ht0, ht1⟩
    have h2 : (m : ℝ) < 1 := by linarith
    have h3 : (-1 : ℝ) < m := by linarith
    have h2' : m < 1 := by exact_mod_cast h2
    have h3' : -1 < m := by exact_mod_cast h3
    omega
  simpa [h1] using hm'

/-- Property. The meridian circle is essential on the boundary torus: no power of its class in
the fundamental group of the torus is trivial, except the zeroth. -/
theorem torusMeridianLoop_zpow_eq_one_iff (p : Circle × Circle) (n : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop p)) ^ n = 1 ↔
      n = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1, zpow_zero]⟩
  have key : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop p)))) =
        Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff
      ((torusMeridianLoop p).map continuous_snd)
      ⟨fun t => Complex.arg p.2 + 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) 1).2 ?_
    · show Circle.exp (Complex.arg p.2 + 2 * Real.pi * t) = p.2 * Circle.exp (2 * Real.pi * t)
      rw [Circle.exp_add, Circle.exp_arg]
    · simp
  have h2 := congrArg (fun a => Circle.fundamentalGroupEquiv _
    (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ a)) h1
  simp only [map_zpow, map_one, key] at h2
  simpa [← ofAdd_zsmul] using congrArg Multiplicative.toAdd h2

/-- Property (either orientation). Reflecting the disc factor of a tube reverses its meridian: a
loop with the values of the meridian loop of the mirrored tube `(z, v) ↦ ν (z, conj v)` at
`(z, w⁻¹)` has the class `(meridian)⁻¹` of the tube at `(z, w)`. -/
theorem IsTube.inv_meridian_eq_of_forall_mirror (h : IsTube K ν) (p : Circle × Circle)
    {ν' : Circle × closedBall (0 : ℂ) 1 → M} (h' : IsTube K ν')
    (hν : ∀ z (v v' : closedBall (0 : ℂ) 1), (v' : ℂ) = (starRingEnd ℂ) v → ν' (z, v) = ν (z, v'))
    (γ : Path (h.boundaryTorus p) (h.boundaryTorus p))
    (hγ : ∀ t : I, γ t = h'.boundaryTorus (p.1, p.2⁻¹ * Circle.exp (2 * Real.pi * t))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = (h.meridian p)⁻¹ := by
  have key := FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.boundaryTorus)
    h.boundaryTorus.continuous p.1 p.2 0 (-1)
    ((torusParallelLoop p).map h.boundaryTorus.continuous)
    ((torusMeridianLoop p).map h.boundaryTorus.continuous) γ (fun _ => rfl) (fun _ => rfl)
    fun t => (hγ t).trans (Subtype.ext ?_)
  · rw [zpow_zero, one_mul, zpow_neg_one] at key
    exact key
  · have e : ν' (torusInclusion (p.1, p.2⁻¹ * Circle.exp (2 * Real.pi * t))) =
        ν (torusInclusion (p.1, p.2 * (Circle.exp (2 * Real.pi * t))⁻¹)) :=
      hν _ _ _ (by
        show ((p.2 * (Circle.exp (2 * Real.pi * t))⁻¹ : Circle) : ℂ) = (starRingEnd ℂ)
          ((p.2⁻¹ * Circle.exp (2 * Real.pi * t) : Circle) : ℂ)
        rw [← Circle.coe_inv_eq_conj, mul_inv_rev, inv_inv, mul_comm])
    refine e.trans (congrArg (fun q => ν (torusInclusion q)) ?_)
    simp

/-- Property. The meridian and the parallel of a tube commute: they lie on a torus. -/
theorem IsTube.commute_meridian_parallel (h : IsTube K ν) (p : Circle × Circle) :
    Commute (h.meridian p) (h.parallel p) :=
  (FundamentalGroup.torus_commute (f := h.boundaryTorus) h.boundaryTorus.continuous p.1 p.2
    ((torusParallelLoop p).map h.boundaryTorus.continuous)
    ((torusMeridianLoop p).map h.boundaryTorus.continuous) (fun _ => rfl) (fun _ => rfl)).symm

/-- Property (curves on the boundary torus). The loop on the boundary torus of a tube that winds
`a` times along the knot and `b` times around it, with the values
`ν (z * exp (2πat), w * exp (2πbt))`, has the class `parallel ^ a * meridian ^ b`. -/
theorem IsTube.fromPath_eq_parallel_zpow_mul_meridian_zpow (h : IsTube K ν)
    (p : Circle × Circle) (a b : ℤ) (γ : Path (h.boundaryTorus p) (h.boundaryTorus p))
    (hγ : ∀ t : I, γ t = h.boundaryTorus (p.1 * Circle.exp (2 * Real.pi * (a * t)),
      p.2 * Circle.exp (2 * Real.pi * (b * t)))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      h.parallel p ^ a * h.meridian p ^ b :=
  FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.boundaryTorus) h.boundaryTorus.continuous
    p.1 p.2 a b ((torusParallelLoop p).map h.boundaryTorus.continuous)
    ((torusMeridianLoop p).map h.boundaryTorus.continuous) γ (fun _ => rfl) (fun _ => rfl) hγ

/-- Property. The parallel circle and the meridian circle through a point of the boundary torus
meet in that point only. -/
theorem IsTube.boundaryTorus_parallel_eq_meridian_iff (h : IsTube K ν) (p : Circle × Circle)
    (z w : Circle) :
    h.boundaryTorus (p.1 * z, p.2) = h.boundaryTorus (p.1, p.2 * w) ↔ z = 1 ∧ w = 1 := by
  constructor
  · intro e
    have e' := h.injective_boundaryTorus e
    simp only [Prod.mk.injEq] at e'
    exact ⟨mul_eq_left.1 e'.1, mul_eq_left.1 e'.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Property. The parallel and the meridian of a tube generate the image of the fundamental
group of its boundary torus in the knot group: the class of every loop on the boundary torus is
`parallel ^ a * meridian ^ b` for some integers `a` and `b`. -/
theorem IsTube.exists_map_boundaryTorus_eq_parallel_zpow_mul_meridian_zpow (h : IsTube K ν)
    (p : Circle × Circle) (α : FundamentalGroup (Circle × Circle) p) :
    ∃ a b : ℤ, FundamentalGroup.map h.boundaryTorus p α = h.parallel p ^ a * h.meridian p ^ b := by
  obtain ⟨a, b, rfl⟩ := FundamentalGroup.torus_exists_eq_zpow_mul_zpow p.1 p.2
    (torusParallelLoop p) (torusMeridianLoop p) (fun _ => rfl) (fun _ => rfl) α
  exact ⟨a, b, by rw [map_mul, map_zpow, map_zpow]; rfl⟩

/-- Property. The classes of the loops on the boundary torus of a tube form the subgroup of the
knot group generated by the parallel and the meridian. -/
theorem IsTube.range_map_boundaryTorus (h : IsTube K ν) (p : Circle × Circle) :
    (FundamentalGroup.map h.boundaryTorus p).range =
      Subgroup.closure {h.parallel p, h.meridian p} := by
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    obtain ⟨a, b, e⟩ := h.exists_map_boundaryTorus_eq_parallel_zpow_mul_meridian_zpow p α
    rw [e]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) a)
      (zpow_mem (Subgroup.subset_closure (by simp)) b)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Property. The longitude of a tube is trivial in the abelianised knot group. -/
theorem IsTube.abelianization_longitude (h : IsTube K ν) (p : Circle × Circle) :
    Abelianization.of (h.longitude p) = 1 := by
  unfold IsTube.longitude
  split_ifs with hn
  · exact Classical.choose_spec hn.exists
  · exact map_one _

/-- Property. If `n` is the only integer for which `parallel * meridian ^ n` is trivial in the
abelianised knot group, then the longitude is `parallel * meridian ^ n`. -/
theorem IsTube.longitude_eq_of_unique (h : IsTube K ν) (p : Circle × Circle) (n : ℤ)
    (hn : Abelianization.of (h.parallel p * h.meridian p ^ n) = 1)
    (hu : ∀ m : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ m) = 1 → m = n) :
    h.longitude p = h.parallel p * h.meridian p ^ n := by
  have hex : ∃! m : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ m) = 1 := ⟨n, hn, hu⟩
  unfold IsTube.longitude
  rw [dif_pos hex, hu _ (Classical.choose_spec hex.exists)]

/-- Property. If no integer `n`, or more than one, makes `parallel * meridian ^ n` trivial in
the abelianised knot group, the longitude is `1`. -/
theorem IsTube.longitude_eq_one_of_not_unique (h : IsTube K ν) (p : Circle × Circle)
    (hn : ¬ ∃! m : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ m) = 1) :
    h.longitude p = 1 := by
  unfold IsTube.longitude
  rw [dif_neg hn]

/-- Property. The meridian and the longitude of a tube commute. -/
theorem IsTube.commute_meridian_longitude (h : IsTube K ν) (p : Circle × Circle) :
    Commute (h.meridian p) (h.longitude p) := by
  unfold IsTube.longitude
  split_ifs with hn
  · exact (h.commute_meridian_parallel p).mul_right (Commute.zpow_right (Commute.refl _) _)
  · exact Commute.one_right _

/-- Property. If a map of the knot complement to the circle winds `k` times along the meridian
circle `t ↦ ν (z, w * exp t)`, then it sends the meridian to the class `k` of the circle. -/
theorem IsTube.fundamentalGroupEquiv_map_meridian (h : IsTube K ν) (p : Circle × Circle)
    (π : C(↥Kᶜ, Circle)) (a : ℝ) (k : ℤ)
    (hπ : ∀ t : ℝ, π (h.boundaryTorus (p.1, p.2 * Circle.exp t)) = Circle.exp (a + k * t)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π _ (h.meridian p)) =
      Multiplicative.ofAdd k := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((torusMeridianLoop p).map h.boundaryTorus.continuous).map π.continuous)
    ⟨fun t => a + k * (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) k).2 ?_
  · exact (hπ (2 * Real.pi * t)).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring

/-- Property. If a map of the knot complement to the circle winds `k` times along the parallel
circle `t ↦ ν (z * exp t, w)`, then it sends the parallel to the class `k` of the circle. -/
theorem IsTube.fundamentalGroupEquiv_map_parallel (h : IsTube K ν) (p : Circle × Circle)
    (π : C(↥Kᶜ, Circle)) (a : ℝ) (k : ℤ)
    (hπ : ∀ t : ℝ, π (h.boundaryTorus (p.1 * Circle.exp t, p.2)) = Circle.exp (a + k * t)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map π _ (h.parallel p)) =
      Multiplicative.ofAdd k := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((torusParallelLoop p).map h.boundaryTorus.continuous).map π.continuous)
    ⟨fun t => a + k * (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) k).2 ?_
  · exact (hπ (2 * Real.pi * t)).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring

/-- Non-example. The parallel of a tube need not bound a disc: for the identity tube of the solid
torus, the image of the parallel in the fundamental group of the solid torus is not trivial. -/
theorem parallel_id_core_ne_one
    (h : IsTube ({p | (p.2 : ℂ) = 0} : Set (Circle × closedBall (0 : ℂ) 1)) id)
    (p : Circle × Circle) :
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (h.boundaryTorus p)
      (h.parallel p) ≠ 1 := by
  intro h1
  let π : C(↥({p | (p.2 : ℂ) = 0} : Set (Circle × closedBall (0 : ℂ) 1))ᶜ, Circle) :=
    ⟨fun x => x.1.1, by fun_prop⟩
  have key := h.fundamentalGroupEquiv_map_parallel p π (Complex.arg p.1) 1 fun t => by
    show p.1 * Circle.exp t = Circle.exp (Complex.arg p.1 + ((1 : ℤ) : ℝ) * t)
    rw [Int.cast_one, one_mul, Circle.exp_add, Circle.exp_arg]
  have e : FundamentalGroup.map π _ (h.parallel p) =
      FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ (h.parallel p)) :=
    FundamentalGroup.map_comp_apply ⟨Prod.fst, continuous_fst⟩
      ⟨Subtype.val, continuous_subtype_val⟩ _ _
  rw [e, h1, map_one, map_one] at key
  exact absurd (congrArg Multiplicative.toAdd key) (by decide)

/-- Property. When the abelianised knot group is infinite cyclic and generated by the class of
the meridian, the longitude is the parallel times the power of the meridian that cancels the
class of the parallel: `longitude = parallel * meridian ^ (-c)`, where `c` is the class of the
parallel (its linking number with the knot). -/
theorem IsTube.longitude_eq_of_mulEquiv (h : IsTube K ν) (p : Circle × Circle)
    (e : Abelianization (FundamentalGroup ↥Kᶜ (h.boundaryTorus p)) ≃* Multiplicative ℤ)
    (he : e (Abelianization.of (h.meridian p)) = Multiplicative.ofAdd 1) :
    h.longitude p = h.parallel p *
      h.meridian p ^ (-(Multiplicative.toAdd (e (Abelianization.of (h.parallel p))))) := by
  have key : ∀ m : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ m) = 1 ↔
      m = -(Multiplicative.toAdd (e (Abelianization.of (h.parallel p)))) := by
    intro m
    rw [← e.map_eq_one_iff, map_mul, map_mul, map_zpow, map_zpow, he, ← ofAdd_zsmul,
      ← ofAdd_toAdd (e (Abelianization.of (h.parallel p))), ← ofAdd_add, ofAdd_eq_one,
      toAdd_ofAdd, smul_eq_mul, mul_one]
    constructor <;> intro h1 <;> omega
  exact h.longitude_eq_of_unique p _ ((key _).2 rfl) fun m hm => (key m).1 hm

/-! ### The standard tube of the great circle of the 3-sphere

The group of the great circle (the unknot) is infinite cyclic; the isomorphism
`Sphere3.fundamentalGroupGreatCircleCompl` is induced by the projection `Sphere3.toCircle`. -/

/-- Value. The meridian of the standard tube of the great circle is the generator `1` of the
infinite cyclic group of the unknot: it winds once, counterclockwise, around the knot. -/
theorem meridian_sphereTube (h : IsTube Sphere3.greatCircle sphereTube) (p : Circle × Circle) :
    Sphere3.fundamentalGroupGreatCircleCompl _ (h.meridian p) = Multiplicative.ofAdd 1 := by
  have key := h.fundamentalGroupEquiv_map_meridian p Sphere3.toCircle (Complex.arg p.2) 1
    fun t => by
      rw [toCircle_boundaryTorus_sphereTube, Circle.exp_add, Circle.exp_arg]
      simp
  exact key

/-- Value. The parallel of the standard tube of the great circle is trivial in the group of the
unknot. -/
theorem parallel_sphereTube (h : IsTube Sphere3.greatCircle sphereTube) (p : Circle × Circle) :
    h.parallel p = 1 := by
  have key := h.fundamentalGroupEquiv_map_parallel p Sphere3.toCircle (Complex.arg p.2) 0
    fun t => by
      rw [toCircle_boundaryTorus_sphereTube, Circle.exp_add, Circle.exp_arg]
      simp
  have key' : Sphere3.fundamentalGroupGreatCircleCompl _ (h.parallel p) = 1 := key
  exact (MulEquiv.map_eq_one_iff _).1 key'

/-- Non-example. The meridian of the standard tube of the great circle is not trivial, and it is
not the inverse of the generator: the direction of the meridian matters. -/
theorem meridian_sphereTube_ne (h : IsTube Sphere3.greatCircle sphereTube)
    (p : Circle × Circle) :
    h.meridian p ≠ 1 ∧
      Sphere3.fundamentalGroupGreatCircleCompl _ (h.meridian p) ≠ Multiplicative.ofAdd (-1) := by
  constructor
  · intro h1
    have h2 := meridian_sphereTube h p
    rw [h1, map_one] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
  · rw [meridian_sphereTube h p]
    intro h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- Value. The longitude of the standard tube of the great circle is trivial: the unknot has
trivial longitude. -/
theorem longitude_sphereTube (h : IsTube Sphere3.greatCircle sphereTube) (p : Circle × Circle) :
    h.longitude p = 1 := by
  have hm := meridian_sphereTube h p
  have hp := parallel_sphereTube h p
  rw [h.longitude_eq_of_unique p 0 (by rw [hp, zpow_zero, mul_one, map_one]), hp, zpow_zero,
    mul_one]
  intro m hm1
  have h1 : Abelianization.lift (Sphere3.fundamentalGroupGreatCircleCompl
      (h.boundaryTorus p)).toMonoidHom (Abelianization.of (h.parallel p * h.meridian p ^ m)) =
      1 := by
    rw [hm1, map_one]
  rw [Abelianization.lift_apply_of, hp, one_mul, map_zpow] at h1
  have h2 : (Sphere3.fundamentalGroupGreatCircleCompl (h.boundaryTorus p)) (h.meridian p) ^ m =
      1 := h1
  rw [hm, ← ofAdd_zsmul, ofAdd_eq_one] at h2
  simpa using h2

/-! ### Twisting the tube -/

/-- Property. Twisting a tube of `K` around the knot gives a tube of `K`: a knot has tubes of
every framing. -/
theorem IsTube.twist (h : IsTube K ν) (k : ℤ) : IsTube K (ν ∘ solidTorusTwist k) :=
  h.comp_of_surjective (isEmbedding_solidTorusTwist k) (surjective_solidTorusTwist k)
    (image_solidTorusTwist_core k)

/-- Property. The meridian of the twisted tube at `(z, w)` is the meridian of the tube at
`(z, z ^ k * w)`. -/
theorem IsTube.meridian_twist (h : IsTube K ν) (k : ℤ) (p : Circle × Circle) :
    (h.twist k).meridian p = h.meridian (p.1, p.1 ^ k * p.2) := by
  refine (h.meridian_eq_of_forall (p.1, p.1 ^ k * p.2)
    ((torusMeridianLoop p).map (h.twist k).boundaryTorus.continuous) fun t => ?_).symm
  refine Subtype.ext (congrArg ν (Prod.ext rfl (Subtype.ext ?_)))
  show ((p.1 ^ k : Circle) : ℂ) * ((p.2 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ) =
    ((p.1 ^ k * p.2 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ)
  simp only [Circle.coe_mul]
  ring

/-- Property. The parallel of the twisted tube at `(z, w)` is the parallel of the tube at
`(z, z ^ k * w)` times the `k`-th power of its meridian: the twist adds `k` meridians to the
parallel. -/
theorem IsTube.parallel_twist (h : IsTube K ν) (k : ℤ) (p : Circle × Circle) :
    (h.twist k).parallel p =
      h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ k := by
  have key := FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.boundaryTorus)
    h.boundaryTorus.continuous p.1 (p.1 ^ k * p.2) 1 k
    ((torusParallelLoop (p.1, p.1 ^ k * p.2)).map h.boundaryTorus.continuous)
    ((torusMeridianLoop (p.1, p.1 ^ k * p.2)).map h.boundaryTorus.continuous)
    ((torusParallelLoop p).map (h.twist k).boundaryTorus.continuous)
    (fun _ => rfl) (fun _ => rfl) (fun t => ?_)
  · rw [zpow_one] at key
    exact key
  · refine Subtype.ext (congrArg ν (Prod.ext ?_ (Subtype.ext ?_)))
    · show p.1 * Circle.exp (2 * Real.pi * t) = p.1 * Circle.exp (2 * Real.pi * (((1 : ℤ) : ℝ) * t))
      simp
    · show (((p.1 * Circle.exp (2 * Real.pi * t)) ^ k : Circle) : ℂ) * (p.2 : ℂ) =
        ((p.1 ^ k * p.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * t)) : Circle) : ℂ)
      have e : Circle.exp (2 * Real.pi * ((k : ℝ) * t)) = Circle.exp (2 * Real.pi * t) ^ k := by
        rw [← Circle.exp_intCast_mul]
        congr 1
        ring
      rw [e, mul_zpow]
      simp only [Circle.coe_mul]
      ring

/-- Property. The longitude does not see the twisting of the tube: the longitude of the twisted
tube at `(z, w)` is the longitude of the tube at `(z, z ^ k * w)`, although the parallels differ
by `k` meridians. -/
theorem IsTube.longitude_twist (h : IsTube K ν) (k : ℤ) (p : Circle × Circle) :
    (h.twist k).longitude p = h.longitude (p.1, p.1 ^ k * p.2) := by
  have hm := h.meridian_twist k p
  have hp := h.parallel_twist k p
  have key : ∀ m : ℤ, (h.twist k).parallel p * (h.twist k).meridian p ^ m =
      h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ (k + m) := by
    intro m
    have e1 : (h.twist k).parallel p * (h.twist k).meridian p ^ m =
        h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ k *
          h.meridian (p.1, p.1 ^ k * p.2) ^ m :=
      congrArg₂ (fun a b => a * b ^ m) hp hm
    exact e1.trans (by rw [mul_assoc, ← zpow_add])
  have ab : ∀ m : ℤ,
      Abelianization.of ((h.twist k).parallel p * (h.twist k).meridian p ^ m) = 1 ↔
        Abelianization.of
          (h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ (k + m)) = 1 := by
    intro m
    have e := congrArg Abelianization.of (key m)
    exact ⟨fun h1 => e.symm.trans h1, fun h1 => e.trans h1⟩
  by_cases hn : ∃! n : ℤ, Abelianization.of
      (h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ n) = 1
  · obtain ⟨n, hn1, hn2⟩ := hn
    have e1 := h.longitude_eq_of_unique (p.1, p.1 ^ k * p.2) n hn1 hn2
    have e2 := (h.twist k).longitude_eq_of_unique p (n - k)
      ((ab _).2 (by rw [add_sub_cancel]; exact hn1))
      (fun m hm1 => by have := hn2 _ ((ab m).1 hm1); omega)
    have e3 := key (n - k)
    rw [add_sub_cancel] at e3
    exact e2.trans (e3.trans e1.symm)
  · have e1 := h.longitude_eq_one_of_not_unique _ hn
    have e2 := (h.twist k).longitude_eq_one_of_not_unique p fun hex => hn (by
      obtain ⟨m, hm1, hm2⟩ := hex
      exact ⟨k + m, (ab m).1 hm1, fun n hn1 => by
        have := hm2 (n - k) ((ab _).2 (by rw [add_sub_cancel]; exact hn1))
        omega⟩)
    exact e2.trans e1.symm

/-- Value. The parallel of the `k` times twisted standard tube of the great circle is the `k`-th
power of the generator of the group of the unknot: the twisted tube has framing `k`. -/
theorem parallel_twist_sphereTube (k : ℤ)
    (hk : IsTube Sphere3.greatCircle (sphereTube ∘ solidTorusTwist k)) (p : Circle × Circle) :
    Sphere3.fundamentalGroupGreatCircleCompl _ (hk.parallel p) = Multiplicative.ofAdd k := by
  have h : IsTube Sphere3.greatCircle sphereTube := isTube_sphereTube
  have e := congrArg (Sphere3.fundamentalGroupGreatCircleCompl (h.boundaryTorus
    (p.1, p.1 ^ k * p.2))) (h.parallel_twist k p)
  refine e.trans ?_
  rw [parallel_sphereTube, one_mul, map_zpow, meridian_sphereTube, ← ofAdd_zsmul]
  simp

/-- Value. The meridian of every twisted standard tube of the great circle is the generator `1`
of the group of the unknot. -/
theorem meridian_twist_sphereTube (k : ℤ)
    (hk : IsTube Sphere3.greatCircle (sphereTube ∘ solidTorusTwist k)) (p : Circle × Circle) :
    Sphere3.fundamentalGroupGreatCircleCompl _ (hk.meridian p) = Multiplicative.ofAdd 1 := by
  have h : IsTube Sphere3.greatCircle sphereTube := isTube_sphereTube
  have e := congrArg (Sphere3.fundamentalGroupGreatCircleCompl (h.boundaryTorus
    (p.1, p.1 ^ k * p.2))) (h.meridian_twist k p)
  exact e.trans (meridian_sphereTube h _)

/-- Value. The longitude of every twisted standard tube of the great circle is trivial, although
its parallel is not when `k ≠ 0`: the longitude does not depend on the framing of the tube. -/
theorem longitude_twist_sphereTube (k : ℤ)
    (hk : IsTube Sphere3.greatCircle (sphereTube ∘ solidTorusTwist k)) (p : Circle × Circle) :
    hk.longitude p = 1 ∧ (k ≠ 0 → hk.parallel p ≠ 1) := by
  have h : IsTube Sphere3.greatCircle sphereTube := isTube_sphereTube
  constructor
  · exact (h.longitude_twist k p).trans (longitude_sphereTube h _)
  · intro hk0 h1
    have h2 := parallel_twist_sphereTube k hk p
    rw [h1, map_one] at h2
    exact hk0 (by simpa using congrArg Multiplicative.toAdd h2.symm)

/-! ### The solid tori around the right-handed trefoil

The trefoil `T(2, 3)` is the curve `t ↦ (e^{3it}, e^{2it}) / √2` on the Clifford torus of the
3-sphere.  Its group is not commutative, and the longitude of a tube of the trefoil is in general
neither the parallel nor trivial: it is the parallel corrected by its linking number with the
knot, which is `6` for the Clifford torus. -/

/-- The disc coordinate `ζ = e^{ikt} w / (28 √(1 + |w|²))` of the `k` times twisted solid torus
around the trefoil: its real part is the displacement along the Clifford torus, its imaginary
part the displacement across it. -/
noncomputable def trefoilBend (k : ℤ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((k : ℂ) * t * Complex.I) * w / ((28 * √(1 + ‖w‖ ^ 2) : ℝ) : ℂ)

/-- The `k` times twisted solid torus around the right-handed trefoil, in the coordinates of
`ℝ⁴ = ℂ²`: the point `(cos (π/4 - Im ζ) e^{i(3t - 2 Re ζ)}, sin (π/4 - Im ζ) e^{i(2t + 3 Re ζ)})`
with `ζ = trefoilBend k t w`.  For `w = 0` it is the point `(e^{3it}, e^{2it}) / √2` of the
trefoil; for `k = 0` the parallel `w = 1` is a push-off of the trefoil inside the Clifford
torus. -/
noncomputable def trefoilTubeFun (k : ℤ) (t : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (Real.pi / 4 - (trefoilBend k t w).im) *
      Real.cos (3 * t - 2 * (trefoilBend k t w).re),
    Real.cos (Real.pi / 4 - (trefoilBend k t w).im) *
      Real.sin (3 * t - 2 * (trefoilBend k t w).re),
    Real.sin (Real.pi / 4 - (trefoilBend k t w).im) *
      Real.cos (2 * t + 3 * (trefoilBend k t w).re),
    Real.sin (Real.pi / 4 - (trefoilBend k t w).im) *
      Real.sin (2 * t + 3 * (trefoilBend k t w).re)]

/-- A map of the solid torus given by `trefoilTubeFun k` is the solid torus around the trefoil
of the lemma file. -/
theorem eq_solidTorus_of_trefoilTubeFun {k : ℤ}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w) :
    ν = TorusKnotTube.solidTorus 2 3 (by decide) k :=
  TorusKnotTube.eq_solidTorus_of_forall_exp 2 3 _ k fun t w =>
    (hν t w).trans (TorusKnotTube.coe_solidTorus_two_three_exp _ k t w _ rfl).symm

/-- Example (the tubular neighbourhood of the right-handed trefoil of Clay–Rolfsen, Figure 1 of
Chapter 5). For every `k`, the map `(e^{it}, w) ↦ trefoilTubeFun k t w` of the solid torus into
the 3-sphere is a tube of the trefoil `T(2, 3)`. -/
theorem exists_isTube_trefoil (k : ℤ) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
        ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w) ∧
        IsTube (torusKnot 2 3 (by decide)).carrier ν :=
  ⟨TorusKnotTube.solidTorus 2 3 (by decide) k,
    fun t w => TorusKnotTube.coe_solidTorus_two_three_exp _ k t w _ rfl,
    IsTube.of_isEmbedding (TorusKnotTube.isEmbedding_solidTorus 2 3 _ k)
      (TorusKnotTube.image_solidTorus_core 2 3 _ k)⟩

/-- Value. The boundary torus of the `k` times twisted tube of the trefoil consists of the
points `trefoilTubeFun k t w` with `|w| = 1`. -/
theorem coe_boundaryTorus_trefoil (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) (t : ℝ) (w : Circle) :
    (((h.boundaryTorus (Circle.exp t, w) : ↥(torusKnot 2 3 (by decide)).carrierᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      trefoilTubeFun k t w :=
  hν t _

/-- Value (the linking numbers with the trefoil). There is a homomorphism from the group of the
trefoil to the integers that takes the value `1` on the meridian and `6 + k` on the parallel of
the `k` times twisted tube: the meridian links the knot once, and the parallel of the tube along
the Clifford torus links it `6 = 2 · 3` times. -/
theorem exists_monoidHom_meridian_parallel_trefoil (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) :
    ∃ Φ : FundamentalGroup _ (h.boundaryTorus (1, 1)) →* Multiplicative ℤ,
      Φ (h.meridian (1, 1)) = Multiplicative.ofAdd 1 ∧
        Φ (h.parallel (1, 1)) = Multiplicative.ofAdd (6 + k) := by
  obtain rfl := eq_solidTorus_of_trefoilTubeFun hν
  obtain ⟨Φ, hm, hp⟩ := TorusKnotTube.exists_monoidHom_meridian_parallel (k := k) rfl
    ((torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous)
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous) (fun _ => rfl) (fun _ => rfl)
  exact ⟨Φ, hm, hp.trans (by norm_num)⟩

/-- Property. The meridian of a tube of the trefoil has infinite order in the knot group. -/
theorem meridian_trefoil_zpow_eq_one_iff (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) (n : ℤ) :
    h.meridian (1, 1) ^ n = 1 ↔ n = 0 := by
  obtain rfl := eq_solidTorus_of_trefoilTubeFun hν
  exact TorusKnotTube.meridian_zpow_eq_one_iff (k := k) rfl
    ((torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous) (fun _ => rfl) n

/-- Value (the preferred longitude of the right-handed trefoil, Clay–Rolfsen, Figure 1 of
Chapter 5). The longitude of the `k` times twisted tube of the trefoil is
`parallel * meridian ^ (-(6 + k))`: the parallel, unwound `6 + k` times around the knot. -/
theorem longitude_trefoil (k : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun k t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) :
    h.longitude (1, 1) = h.parallel (1, 1) * h.meridian (1, 1) ^ (-(6 + k)) := by
  obtain rfl := eq_solidTorus_of_trefoilTubeFun hν
  have key := TorusKnotTube.abelianization_parallel_mul_meridian_zpow_eq_one_iff (k := k) rfl
    ((torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous)
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous) (fun _ => rfl) (fun _ => rfl)
  refine h.longitude_eq_of_unique (1, 1) _ ((key _).2 (by norm_num)) fun m hm => ?_
  exact ((key m).1 hm).trans (by norm_num)

/-- Value. For the tube of the trefoil along the Clifford torus (`k = 0`) the longitude is
`parallel * meridian ^ (-6)`, and it is not the parallel. -/
theorem longitude_trefoil_ne_parallel
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun 0 t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) :
    h.longitude (1, 1) = h.parallel (1, 1) * h.meridian (1, 1) ^ (-6 : ℤ) ∧
      h.longitude (1, 1) ≠ h.parallel (1, 1) := by
  have h1 : h.longitude (1, 1) = h.parallel (1, 1) * h.meridian (1, 1) ^ (-6 : ℤ) := by
    rw [longitude_trefoil 0 ν hν h]
    norm_num
  refine ⟨h1, fun h2 => ?_⟩
  have h3 : h.meridian (1, 1) ^ (-6 : ℤ) = 1 :=
    mul_left_cancel ((h1.symm.trans h2).trans (mul_one _).symm)
  have h4 := (meridian_trefoil_zpow_eq_one_iff 0 ν hν h (-6)).1 h3
  omega

/-- Value. For the tube of the trefoil twisted `-6` times the longitude is the parallel, and it
is not trivial in the knot group: the trefoil is knotted, while the longitude of the unknot is
trivial (`longitude_sphereTube`). -/
theorem longitude_trefoil_ne_one
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = trefoilTubeFun (-6) t w)
    (h : IsTube (torusKnot 2 3 (by decide)).carrier ν) :
    h.longitude (1, 1) = h.parallel (1, 1) ∧ h.longitude (1, 1) ≠ 1 := by
  have h1 : h.longitude (1, 1) = h.parallel (1, 1) := by
    rw [longitude_trefoil (-6) ν hν h]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1]
  obtain rfl := eq_solidTorus_of_trefoilTubeFun hν
  exact TorusKnotTube.parallel_two_three_ne_one (k := -6) rfl
    ((torusParallelLoop (1, 1)).map h.boundaryTorus.continuous) (fun _ => rfl)

/-! ### Tubes in the 3-sphere

For every tube in the 3-sphere, smooth or not, the class of the meridian generates the
abelianised knot group and has infinite order there: the first homology of the complement of a
tame knot is infinite cyclic.  So exactly one product `parallel * meridian ^ n` is homologically
trivial, and the longitude is never the default. -/

/-- Property (the first homology of a knot complement). For a tube in the 3-sphere, every class
of the abelianised knot group is a power of the class of the meridian, with exactly one exponent:
the abelianised knot group is infinite cyclic, generated by the meridian. -/
theorem IsTube.existsUnique_abelianization_eq_meridian_zpow
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube K ν) (p : Circle × Circle)
    (a : Abelianization (FundamentalGroup ↥Kᶜ (h.boundaryTorus p))) :
    ∃! k : ℤ, a = Abelianization.of (h.meridian p) ^ k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hmem : a ∈ Subgroup.zpowers (Abelianization.of (h.meridian p)) := by
    rw [h.zpowers_abelianization_meridian p]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  exact ⟨k, hk.symm, fun m hm =>
    h.zpow_abelianization_meridian_injective p (hm.symm.trans hk.symm)⟩

/-- Property (the longitude of a knot in the 3-sphere). For every tube in the 3-sphere and every
point of the torus there is exactly one integer `n` for which `parallel * meridian ^ n` is
trivial in the abelianised knot group: the longitude of a tube in the 3-sphere is never the
default. -/
theorem IsTube.existsUnique_abelianization_parallel_mul_meridian_zpow
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube K ν) (p : Circle × Circle) :
    ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨n, hn⟩ := h.exists_abelianization_parallel_mul_meridian_zpow p
  refine ⟨n, hn, fun m hm => ?_⟩
  have h1 : Abelianization.of (h.meridian p) ^ m = Abelianization.of (h.meridian p) ^ n := by
    rw [map_mul, map_zpow] at hn hm
    exact mul_left_cancel (hm.trans hn.symm)
  exact h.zpow_abelianization_meridian_injective p h1

/-- Property (the longitude of a knot in the 3-sphere). For a tube in the 3-sphere, the longitude
is the product `parallel * meridian ^ n` exactly for the integer `n` that makes this product
trivial in the abelianised knot group. -/
theorem IsTube.longitude_eq_parallel_mul_meridian_zpow_iff
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube K ν) (p : Circle × Circle) (n : ℤ) :
    h.longitude p = h.parallel p * h.meridian p ^ n ↔
      Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 := by
  constructor
  · intro e
    rw [← e]
    exact h.abelianization_longitude p
  · intro hn
    obtain ⟨m, -, hu⟩ := h.existsUnique_abelianization_parallel_mul_meridian_zpow p
    exact h.longitude_eq_of_unique p n hn fun k hk => (hu k hk).trans (hu n hn).symm

/-! ### Smooth knots in the 3-sphere

A smooth tube `T` of a smooth knot gives the solid torus `(z, w) ↦ T (arg z, w)`.  The integer
`n` for which `parallel * meridian ^ n` is homologically trivial is minus the framing number of
`T`, the number of meridians to which the parallel of `T` is homologous. -/

open scoped Manifold

/-- Existence. The solid torus `(z, w) ↦ T (arg z, w)` of a tube `T` of a smooth knot in a
Hausdorff 3-manifold is a tube of the image of the knot. -/
theorem isTube_tube_arg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K) :
    IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) :=
  Manifold3.isTube_tubeSolidTorus T

/-- Property (the longitude of a knot in the 3-sphere). Let `T` be a tube of a smooth knot in the
3-sphere whose parallel is homologous to `a` meridians in the knot complement. For the solid
torus `(z, w) ↦ T (arg z, w)`, the integer `n` for which `parallel * meridian ^ n` is trivial in
the abelianised knot group is `-a` and no other. -/
theorem abelianization_parallel_mul_meridian_zpow_eq_one_iff_of_hasFraming
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (h : IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) {a : ℤ} (ha : T.HasFraming 0 a) (n : ℤ) :
    Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) = 1 ↔ n = -a := by
  have key : ∀ (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : S = K.carrier)
      (h : IsTube S (fun p : Circle × closedBall (0 : ℂ) 1 =>
        T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))),
      Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) = 1 ↔ n = -a := by
    intro S hS h
    obtain rfl : S = Set.range (K 0) := hS.trans (Link.carrier_eq_range_zero _)
    have hb : h.boundaryTorus (1, 1) = T.framingBase 0 := by
      apply Subtype.ext
      change T 0 (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T 0 (0, 1)
      rw [Circle.coe_one, Complex.arg_one]
    have hμ : (T.meridianLoop 0).cast hb hb =
        (torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      change T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
        T 0 (Complex.arg ((1 : Circle) : ℂ),
          (((1 : Circle) * Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
      rw [one_mul, Circle.coe_one, Complex.arg_one, Circle.coe_exp]
      push_cast
      rfl
    have hl : (T.parallelLoop 0).cast hb hb =
        (torusParallelLoop (1, 1)).map h.boundaryTorus.continuous := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      change T 0 (2 * Real.pi * s, 1) =
        T 0 (Complex.arg (((1 : Circle) * Circle.exp (2 * Real.pi * s) : Circle) : ℂ),
          ((1 : Circle) : ℂ))
      rw [one_mul, T.apply_arg_exp, Circle.coe_one]
    have hfr : Abelianization.of (h.parallel (1, 1)) =
        Abelianization.of (h.meridian (1, 1)) ^ a := by
      have := (Tube.abelianization_eq_zpow_cast_iff hb (T.parallelLoop 0) (T.meridianLoop 0) a).2 ha
      rw [hl, hμ] at this
      exact this
    have hinj := T.abelianization_meridian_zpow_injective_sphere 0
      ((torusMeridianLoop (1, 1)).map h.boundaryTorus.continuous) (fun s => by
        rw [← hμ]
        rfl)
    have hpow : Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) =
        Abelianization.of (h.meridian (1, 1)) ^ (a + n) := by
      rw [map_mul, map_zpow, hfr, zpow_add]
    rw [hpow]
    constructor
    · intro h1
      have h2 : a + n = 0 := hinj (show _ ^ (a + n) = _ ^ (0 : ℤ) by
        rw [zpow_zero]
        exact h1)
      omega
    · rintro rfl
      rw [add_neg_cancel, zpow_zero]
  exact key _ rfl h

/-- Convention check (the right-hand rule). Let `T` be a tube of a smooth knot `K` in the
3-sphere that preserves orientation, and let `P` consist of `K` and the circle
`θ ↦ T (0, e^{iθ})`.  Their linking number is `1`, and a loop that runs once along the second
component from its point at `θ = 0` has the class of the meridian of the solid torus
`(z, w) ↦ T (arg z, w)`. -/
theorem meridian_eq_and_sphereLinkingNumber_eq_one_of_preservesOrientation
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, P 0 t = K 0 t) (h1 : ∀ t, P 1 t = T 0 (0, Complex.exp (t * Complex.I)))
    (γ : Path (h.boundaryTorus (1, 1)) (h.boundaryTorus (1, 1)))
    (hγ : ∀ s : I, (γ s).1 = P 1 (2 * Real.pi * s)) :
    P.sphereLinkingNumber 0 1 = 1 ∧
      h.meridian (1, 1) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hP : P = T.meridianPair 0 := by
    refine Link.ext fun j t => ?_
    revert j
    exact Fin.forall_fin_two.2 ⟨h0 t, h1 t⟩
  refine ⟨?_, h.meridian_eq_of_forall (1, 1) γ fun s => Subtype.ext ?_⟩
  · rw [hP]
    exact T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair.1 hT 0
  · refine (hγ s).trans ((h1 _).trans ?_)
    show _ = T 0 (Complex.arg ((1 : Circle) : ℂ),
      (((1 : Circle) * Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
    rw [one_mul, Circle.coe_one, Complex.arg_one, Circle.coe_exp]

/-- Convention check (the sense of a reversed tube). For a tube `T` of a smooth knot `K` in the
3-sphere that does not preserve orientation, the pair of `K` and the circle `θ ↦ T (0, e^{iθ})`
has linking number `-1`, and a loop that runs once along that circle still has the class of the
meridian: the sense of the meridian is that of the disc factor, whichever way the tube is
oriented. -/
theorem meridian_eq_and_sphereLinkingNumber_eq_neg_one_of_not_preservesOrientation
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : ¬ T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, P 0 t = K 0 t) (h1 : ∀ t, P 1 t = T 0 (0, Complex.exp (t * Complex.I)))
    (γ : Path (h.boundaryTorus (1, 1)) (h.boundaryTorus (1, 1)))
    (hγ : ∀ s : I, (γ s).1 = P 1 (2 * Real.pi * s)) :
    P.sphereLinkingNumber 0 1 = -1 ∧
      h.meridian (1, 1) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hP : P = T.meridianPair 0 := by
    refine Link.ext fun j t => ?_
    revert j
    exact Fin.forall_fin_two.2 ⟨h0 t, h1 t⟩
  refine ⟨?_, h.meridian_eq_of_forall (1, 1) γ fun s => Subtype.ext ?_⟩
  · obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber 0
    rw [hP, hm]
    refine hε.resolve_left fun he => hT
      (T.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair.2 fun i => ?_)
    rw [Subsingleton.elim i 0, hm, he]
  · refine (hγ s).trans ((h1 _).trans ?_)
    show _ = T 0 (Complex.arg ((1 : Circle) : ℂ),
      (((1 : Circle) * Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
    rw [one_mul, Circle.coe_one, Complex.arg_one, Circle.coe_exp]

/-- Value. If the parallel of a tube `T` of a smooth knot in the 3-sphere is homologous to `a`
meridians in the knot complement, the longitude of the solid torus `(z, w) ↦ T (arg z, w)` is
the parallel unwound `a` times: `parallel * meridian ^ (-a)`. -/
theorem longitude_eq_of_hasFraming
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (h : IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) {a : ℤ} (ha : T.HasFraming 0 a) :
    h.longitude (1, 1) = h.parallel (1, 1) * h.meridian (1, 1) ^ (-a) :=
  h.longitude_eq_of_unique (1, 1) (-a)
    ((abelianization_parallel_mul_meridian_zpow_eq_one_iff_of_hasFraming T h ha _).2 rfl)
    fun m hm => (abelianization_parallel_mul_meridian_zpow_eq_one_iff_of_hasFraming T h ha m).1 hm

/-- Property. A tube `T` of a smooth knot in the 3-sphere is zero-framed exactly if the parallel
of the solid torus `(z, w) ↦ T (arg z, w)` is its longitude. -/
theorem longitude_eq_parallel_iff_isZeroFramed
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (h : IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    h.longitude (1, 1) = h.parallel (1, 1) ↔ T.IsZeroFramed := by
  rw [T.isZeroFramed_iff_forall_hasFraming_zero, Fin.forall_fin_one]
  obtain ⟨a, ha, -⟩ := T.existsUnique_hasFraming_sphere 0
  constructor
  · intro hl
    have h1 : Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ (0 : ℤ)) = 1 := by
      rw [zpow_zero, mul_one, ← hl]
      exact h.abelianization_longitude (1, 1)
    have h0 := (abelianization_parallel_mul_meridian_zpow_eq_one_iff_of_hasFraming T h ha 0).1 h1
    obtain rfl : a = 0 := by omega
    exact ha
  · intro h0
    rw [longitude_eq_of_hasFraming T h h0, neg_zero, zpow_zero, mul_one]

/-! ### A knot outside the 3-sphere: the fibre of the Heisenberg nilmanifold

The Heisenberg nilmanifold is a circle bundle over the torus; its fibre over the centre of the
base torus is a knot in a closed 3-manifold whose group is the product of a free group of rank
two and an infinite cyclic group.  For the round tube around this fibre the parallel is not the
longitude. -/

/-- Example. The round tube `(u, w) ↦ [1 / 2 + Re w / 4, 1 / 2 + Im w / 4, arg u / 2π]` around the
fibre of the Heisenberg nilmanifold over the centre of the base torus is a tube of this fibre. -/
theorem isTube_heisenbergFibreTube :
    IsTube HeisenbergNilmanifold.fibre HeisenbergNilmanifold.fibreTube :=
  HeisenbergNilmanifold.isTube_fibreTube

/-- Value. The longitude of the round tube around the fibre of the Heisenberg nilmanifold is the
parallel times the meridian: this product is a commutator in the group of the fibre, and no other
product `parallel * meridian ^ m` is trivial in the abelianised group. -/
theorem longitude_heisenbergFibreTube
    (h : IsTube HeisenbergNilmanifold.fibre HeisenbergNilmanifold.fibreTube)
    (p : Circle × Circle) : h.longitude p = h.parallel p * h.meridian p := by
  have key := HeisenbergNilmanifold.abelianization_parallel_mul_meridian_zpow_eq_one_iff h p
  have h1 := h.longitude_eq_of_unique p 1 ((key 1).2 rfl) fun m hm => (key m).1 hm
  rwa [zpow_one] at h1

/-- Value. The longitude of the round tube around the fibre of the Heisenberg nilmanifold is not
the unit of the group of the fibre: it maps to the class of the fibre in the fundamental group
of the nilmanifold, which is not trivial. -/
theorem longitude_heisenbergFibreTube_ne_one
    (h : IsTube HeisenbergNilmanifold.fibre HeisenbergNilmanifold.fibreTube)
    (p : Circle × Circle) : h.longitude p ≠ 1 := by
  rw [longitude_heisenbergFibreTube]
  exact HeisenbergNilmanifold.parallel_mul_meridian_ne_one h p

/-- Value. The longitude of the round tube around the fibre of the Heisenberg nilmanifold is not
the parallel: the meridian is not the unit of the group of the fibre. -/
theorem longitude_heisenbergFibreTube_ne_parallel
    (h : IsTube HeisenbergNilmanifold.fibre HeisenbergNilmanifold.fibreTube)
    (p : Circle × Circle) : h.longitude p ≠ h.parallel p := by
  rw [longitude_heisenbergFibreTube]
  intro h1
  exact HeisenbergNilmanifold.meridian_ne_one h p (mul_eq_left.1 h1)

/-- Property. In a Hausdorff space charted on Euclidean `3`-space, such as the `3`-sphere, the
complement of a knot with a tube is homeomorphic to the interior of an exterior of the knot, the
complement of the open solid torus of half the thickness of the tube. -/
theorem IsTube.nonempty_homeomorph_compl_interior_exterior [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : IsTube K ν) :
    Nonempty (↥Kᶜ ≃ₜ ↥(interior (ν '' {p | ‖(p.2 : ℂ)‖ < 1 / 2})ᶜ)) := by
  have key := TubeCore.nonempty_homeomorph_compl_core_interior_compl_half h.1.continuous
    h.1.injective
  rwa [h.2.1] at key

end Knot
