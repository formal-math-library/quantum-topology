/-
Tests of the equivalence of oriented knots by homeomorphisms of the 3-sphere.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Topology.Knot.Invariant.Symmetry
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.TameKnot.Sanity
import Canon.Manifold.OrientedHomeomorphic.Sanity
import Canon.Lemmas.Knot.OrientedEquivalenceLink
import Canon.Lemmas.Knot.GreatCircleMirror
import Canon.Lemmas.Knot.MirrorReflection
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.WildKnot
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.ConeExtension
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests of the equivalence of oriented knots

* A tame oriented knot is an embedded circle with tame image: the great circle is one; a constant
  map, the circle run twice and a wild embedded circle are not; an ambiently isotopic polygon is
  enough, the image has a tube, and tameness is unchanged by reversal and by every homeomorphism
  of the sphere.
* Carrying orientation: identities, composites, inverses, rotations of the parametrisation; the
  great circle is not carried to its reverse by the identity, although the image is the same.
* Equivalence is an equivalence relation that keeps injectivity and carries images to images; it
  commutes with reversal; the great circle is equivalent to its reverse by a half turn; some map
  of the circle is not equivalent to its mirror, so the orientation of the sphere is read.
* For one component it is the equivalence of oriented links by periodic curves, up to the form in
  which preserving the orientation of the sphere is said; the two forms agree on linear isometries.
* Reversal and reversed mirroring are involutions; the reversed mirror image has its coordinates
  computed, is the inverse of the mirror image of a knot of 3-space under the stereographic
  projection, respects equivalence, and is equivalent to the image under every
  orientation-reversing homeomorphism, run backwards.
-/


namespace Knot

noncomputable section

open Metric Topology
open scoped Manifold

/-- The coordinates of the great circle. -/
theorem coe_greatCircleCurve (z : Circle) :
    (SphereKnot.greatCircle z : EuclideanSpace ℝ (Fin 4)) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0] :=
  rfl

/-- The great circle is the curve at the core of the standard tube. -/
theorem greatCircle_eq_sphereTubeCore (z : Circle) :
    SphereKnot.greatCircle z = SphereTube.greatCircle 0 (Complex.arg (z : ℂ)) := by
  refine Subtype.ext ?_
  rw [← (SphereTube.tube 0).core 0]
  show _ = SphereTube.tubeFun 0 (Complex.arg (z : ℂ), 0)
  rw [SphereTube.tubeFun_zero, coe_greatCircleCurve, ← Complex.exp_ofReal_mul_I_re,
    ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_arg]

/-- The great circle is continuous and injective, so an embedding. -/
theorem isEmbedding_greatCircleCurve : IsEmbedding SphereKnot.greatCircle := by
  have hc : Continuous SphereKnot.greatCircle := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    simp only [Function.comp_def, coe_greatCircleCurve]
    fun_prop
  refine (hc.isClosedEmbedding fun a b h => ?_).isEmbedding
  have h' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    ((x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1)) h
  simp [coe_greatCircleCurve] at h'
  exact Circle.ext (Complex.ext h'.1 h'.2)

/-! ### Tameness -/

/-- An embedded circle whose image is ambient isotopic to a polygon is a tame oriented knot. -/
theorem IsTameKnot.isTameCurve {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hk : IsEmbedding k) (h : IsTameKnot (Set.range k)) : IsTameCurve k := by
  obtain ⟨P, hP, f, -, -, hf⟩ := h
  exact ⟨hk, P, hP, f 1, hf⟩

/-- Example. The great circle is a tame oriented knot. -/
theorem isTameCurve_greatCircleCurve : IsTameCurve SphereKnot.greatCircle := by
  refine IsTameKnot.isTameCurve isEmbedding_greatCircleCurve ?_
  have h : Set.range SphereKnot.greatCircle = SphereTube.greatCircle.carrier := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact Link.mem_carrier.2 ⟨0, _, (greatCircle_eq_sphereTubeCore z).symm⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨Circle.exp t, ?_⟩
      rw [greatCircle_eq_sphereTubeCore, ← (SphereTube.tube 0).core 0, ← (SphereTube.tube 0).core 0,
        Tube.apply_arg_exp]
  rw [h]
  exact isTameKnot_greatCircle

/-- Non-example. A constant map is not a tame oriented knot. -/
theorem not_isTameCurve_const (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTameCurve fun _ => c := by
  intro h
  have h1 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (h.1.injective rfl)
  norm_num at h1

/-- Non-example. The great circle run twice has the image of a tame knot and is not one. -/
theorem not_isTameCurve_twice : ¬ IsTameCurve fun z => SphereKnot.greatCircle (z * z) := by
  intro h
  have h1 : (1 : Circle) = -1 := h.1.injective (by simp)
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

/-- The image of a tame oriented knot has a tube: the polygon has one, and a homeomorphism of the
sphere carries a tube to a tube. -/
theorem isTame_range_of_isTameCurve {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameCurve k) : IsTame (Set.range k) := by
  obtain ⟨-, P, hP, f, hf⟩ := h
  obtain ⟨ν, hν, hcore, -⟩ := hP.isTameKnot_image_stereoInv.isTame
  refine IsTame.of_isEmbedding (f.symm.isEmbedding.comp hν) ?_
  rw [Set.image_comp, hcore, ← hf, Set.image_image]
  simp

/-- Non-example. A wild embedded circle is not a tame oriented knot. -/
theorem exists_isEmbedding_not_tameCurve :
    ∃ k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding k ∧ ¬ IsTameCurve k := by
  obtain ⟨k, hk, hwild⟩ := exists_isEmbedding_circle_not_isTame
  exact ⟨k, hk, fun h => hwild (isTame_range_of_isTameCurve h)⟩

/-- The image of a tame oriented knot under any homeomorphism of the sphere is one: the
orientation of the sphere does not matter. -/
theorem IsTameCurve.homeomorph_comp {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameCurve k)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTameCurve (f ∘ k) := by
  obtain ⟨hk, P, hP, g, hg⟩ := h
  refine ⟨f.isEmbedding.comp hk, P, hP, f.symm.trans g, ?_⟩
  rw [Set.range_comp, ← hg, Set.image_image]
  simp

variable {M : Type*}

/-- Reversing twice gives the knot back. -/
theorem reverseCurve_reverseCurve (k : Circle → M) : reverseCurve (reverseCurve k) = k :=
  funext fun z => congrArg k (inv_inv z)

/-- Reversal keeps the image. -/
theorem range_reverseCurve (k : Circle → M) : Set.range (reverseCurve k) = Set.range k :=
  (Equiv.inv Circle).surjective.range_comp k

variable [TopologicalSpace M]

/-- The reverse of a tame oriented knot is one. -/
theorem IsTameCurve.reverseCurve {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameCurve k) : IsTameCurve (reverseCurve k) := by
  refine ⟨h.1.comp (Homeomorph.inv Circle).isEmbedding, ?_⟩
  rw [range_reverseCurve]
  exact h.2

/-- The range of the reversed mirror image is the mirror image of the range. -/
theorem range_reversedMirror (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Set.range (reversedMirror k) = mirrorReflection '' Set.range k := by
  rw [reversedMirror, Set.range_comp, range_reverseCurve]

/-- Value. The reversed mirror image has at `z` the point of the knot at the conjugate of `z`, with
the coordinate of index two negated and the other three unchanged. -/
theorem reversedMirror_coord (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (z : Circle)
    (i : Fin 4) :
    (reversedMirror k z : EuclideanSpace ℝ (Fin 4)) i =
      if i = 2 then -(k z⁻¹ : EuclideanSpace ℝ (Fin 4)) i else
        (k z⁻¹ : EuclideanSpace ℝ (Fin 4)) i :=
  mirrorReflection_apply (k z⁻¹) i

/-- The reversed mirror image passes the mirrored points of the knot in the opposite order: at the
conjugate parameter it is the mirror of the point of the knot. -/
theorem reversedMirror_apply_conj (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (z : Circle) : reversedMirror k z⁻¹ = mirrorReflection (k z) :=
  congrArg (fun w => mirrorReflection (k w)) (inv_inv z)

/-- The reversed mirror image of the reversed mirror image is the knot itself. -/
theorem reversedMirror_reversedMirror (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    reversedMirror (reversedMirror k) = k := by
  funext z
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [reversedMirror_coord, reversedMirror_coord, inv_inv]
  split <;> simp

/-- Reversed mirroring keeps tameness. -/
theorem IsTameCurve.reversedMirror {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameCurve k) : IsTameCurve (reversedMirror k) :=
  h.reverseCurve.homeomorph_comp mirrorReflection

/-- Link with the symmetries of knots of 3-space: under the inverse stereographic projection the
reversed mirror image is the inverse of the mirror image in the plane `z = 0`. -/
theorem reversedMirror_stereoInv (k : ParametrizedKnot) :
    reversedMirror (stereoInv ∘ k) = stereoInv ∘ k.mirror.inverse := by
  funext z
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [reversedMirror_coord]
  show _ = (stereoInv (ParametrizedKnot.mirrorMap (k z⁻¹)) : EuclideanSpace ℝ (Fin 4)) i
  have hn : ∀ x : EuclideanSpace ℝ (Fin 3), ‖ParametrizedKnot.mirrorMap x‖ = ‖x‖ := fun x => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, ParametrizedKnot.mirrorMap,
      two_mul]
  simp only [Function.comp_apply, stereoInv_apply, hn]
  fin_cases i <;> simp [ParametrizedKnot.mirrorMap, two_mul] <;> ring

/-- The identity carries every knot to itself. -/
theorem CarriesOrientation.refl (k : Circle → M) :
    CarriesOrientation (Homeomorph.refl M) k k :=
  ⟨Homeomorph.refl Circle, ContinuousMap.Homotopic.refl _, fun _ => rfl⟩

/-- Composites carry orientations. -/
theorem CarriesOrientation.trans {h h' : M ≃ₜ M} {k k' k'' : Circle → M}
    (a : CarriesOrientation h k k') (b : CarriesOrientation h' k' k'') :
    CarriesOrientation (h.trans h') k k'' := by
  obtain ⟨φ, hφ, e⟩ := a
  obtain ⟨ψ, hψ, e'⟩ := b
  exact ⟨φ.trans ψ, hψ.comp hφ, fun z => by simp [e, e']⟩

/-- Inverses carry orientations. -/
theorem CarriesOrientation.symm {h : M ≃ₜ M} {k k' : Circle → M}
    (a : CarriesOrientation h k k') : CarriesOrientation h.symm k' k := by
  obtain ⟨φ, hφ, e⟩ := a
  refine ⟨φ.symm, ?_, fun z => ?_⟩
  · have h1 : ((φ.symm : C(Circle, Circle)).comp (φ : C(Circle, Circle))).Homotopic
        ((φ.symm : C(Circle, Circle)).comp (ContinuousMap.id Circle)) :=
      (ContinuousMap.Homotopic.refl _).comp hφ
    have h2 : (φ.symm : C(Circle, Circle)).comp (φ : C(Circle, Circle)) =
        ContinuousMap.id Circle := ContinuousMap.ext φ.symm_apply_apply
    rw [h2, ContinuousMap.comp_id] at h1
    exact h1.symm
  · apply h.injective
    rw [Homeomorph.apply_symm_apply, e, Homeomorph.apply_symm_apply]

/-- The image is carried onto the image. -/
theorem CarriesOrientation.image_range {h : M ≃ₜ M} {k k' : Circle → M}
    (a : CarriesOrientation h k k') : h '' Set.range k = Set.range k' := by
  obtain ⟨φ, -, e⟩ := a
  rw [← Set.range_comp, show ⇑h ∘ k = k' ∘ φ from funext e]
  exact φ.surjective.range_comp k'

/-- Rotating the parameter does not change the oriented knot. -/
theorem carriesOrientation_mul_left (k : Circle → M) (c : Circle) :
    CarriesOrientation (Homeomorph.refl M) (fun z => k (c * z)) k := by
  refine ⟨Homeomorph.mulLeft c, ⟨?_⟩, fun z => rfl⟩
  exact
    { toFun := fun x => Circle.exp ((1 - (x.1 : ℝ)) * Complex.arg (c : ℂ)) * x.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [Circle.exp_arg]
      map_one_left := fun z => by simp }

/-- Non-example. The identity of the sphere maps the great circle onto itself and does not carry
it to its reverse. -/
theorem not_carriesOrientation_greatCircle_reverse :
    ¬ CarriesOrientation (Homeomorph.refl _) SphereKnot.greatCircle
      (reverseCurve SphereKnot.greatCircle) := by
  rintro ⟨φ, hφ, e⟩
  have e' : (φ : C(Circle, Circle)) = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    ext z
    have h : z = (φ z)⁻¹ := isEmbedding_greatCircleCurve.injective (e z)
    have h' : φ z = z⁻¹ := by rw [← inv_inv (φ z), ← h]
    simp [h']
  have d := Circle.degree_eq_of_homotopic hφ
  rw [e', Circle.degree_zpow, Circle.degree_id] at d
  norm_num at d

/-! ### Equivalence -/

section Sphere

variable {k k' k'' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Equivalence is reflexive. -/
theorem HomeomorphEquivalent.refl (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HomeomorphEquivalent k k :=
  ⟨_, Manifold.Orientation.homeomorphPreserves_refl _, CarriesOrientation.refl k⟩

/-- Equivalence is symmetric. -/
theorem HomeomorphEquivalent.symm (h : HomeomorphEquivalent k k') : HomeomorphEquivalent k' k := by
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f.symm, hf.symm, hc.symm⟩

/-- Equivalence is transitive. -/
theorem HomeomorphEquivalent.trans (h : HomeomorphEquivalent k k')
    (h' : HomeomorphEquivalent k' k'') : HomeomorphEquivalent k k'' := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨g, hg, hd⟩ := h'
  exact ⟨f.trans g, hf.trans hg, hc.trans hd⟩

/-- A knot equivalent to an injective one is injective: the parametrisations correspond, not just
the images. -/
theorem HomeomorphEquivalent.injective (h : HomeomorphEquivalent k k')
    (hk : Function.Injective k) : Function.Injective k' := by
  obtain ⟨f, -, φ, -, e⟩ := h
  intro a b hab
  have h1 : f (k (φ.symm a)) = f (k (φ.symm b)) := by simp [e, hab]
  exact φ.symm.injective (hk (f.injective h1))

/-- Equivalent knots are coarsely equivalent as sets. -/
theorem HomeomorphEquivalent.coarseEquivalent (h : HomeomorphEquivalent k k') :
    CoarseEquivalent (Set.range k) (Set.range k') := by
  obtain ⟨f, -, hc⟩ := h
  exact ⟨f, hc.image_range⟩

/-- Non-example. The great circle is not equivalent to itself run twice, though the image is the
same. -/
theorem not_homeomorphEquivalent_twice :
    ¬ HomeomorphEquivalent SphereKnot.greatCircle fun z => SphereKnot.greatCircle (z * z) := by
  intro h
  have h1 : (1 : Circle) = -1 := h.injective isEmbedding_greatCircleCurve.injective (by simp)
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

/-- Reversal respects equivalence. -/
theorem HomeomorphEquivalent.reverseCurve (h : HomeomorphEquivalent k k') :
    HomeomorphEquivalent (reverseCurve k) (reverseCurve k') := by
  obtain ⟨f, hf, φ, hφ, e⟩ := h
  refine ⟨f, hf, ((Homeomorph.inv Circle).trans φ).trans (Homeomorph.inv Circle), ?_, fun z => ?_⟩
  · have h1 := ((ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle))).comp
      (hφ.comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))))
    have h2 : (Homeomorph.inv Circle : C(Circle, Circle)).comp ((ContinuousMap.id Circle).comp
        (Homeomorph.inv Circle : C(Circle, Circle))) = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z => inv_inv z
    rw [h2] at h1
    exact h1
  · show f (k z⁻¹) = k' ((φ z⁻¹)⁻¹)⁻¹
    rw [inv_inv, e]

/-- Example. The great circle is equivalent to its reverse, by a half turn of the sphere. -/
theorem homeomorphEquivalent_greatCircle_reverse :
    HomeomorphEquivalent SphereKnot.greatCircle (reverseCurve SphereKnot.greatCircle) := by
  let d : Fin 4 → (ℝ ≃ₗᵢ[ℝ] ℝ) :=
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ,
      LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ]
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrRight 2 d
  have hA : LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)) = 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_four, A, d, LinearMap.toMatrix_apply]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [A, d, LinearMap.toMatrix_apply]
  obtain ⟨f, hf, hp⟩ := Manifold.Orientation.exists_homeomorphPreserves_sphereOrientation 3 A
    (by rw [hA]; exact one_pos)
  refine ⟨f, hp, Homeomorph.refl Circle, ContinuousMap.Homotopic.refl _, fun z => Subtype.ext ?_⟩
  rw [hf, Homeomorph.refl_apply, id, reverseCurve, coe_greatCircleCurve, coe_greatCircleCurve]
  ext i
  fin_cases i <;> simp [A, d]

/-- Non-example. The orientation of the sphere is read: there are an orientation-reversing
homeomorphism `ρ` and a map `k` of the circle (with countable dense image, its fibres of
different sizes) that is not equivalent to `ρ ∘ k`. -/
theorem exists_not_homeomorphEquivalent_comp :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).HomeomorphPreserves (-Manifold.sphereOrientation 3) ρ ∧
        ¬ HomeomorphEquivalent k (ρ ∘ k) := by
  classical
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h
    norm_num at h2⟩
  have : Infinite Circle := Set.infinite_univ_iff.1
    (isPreconnected_univ.infinite_of_nontrivial Set.nontrivial_univ)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨SphereKnot.greatCircle 1⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1)
  have : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isEmbedding_greatCircleCurve.injective.nontrivial
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ConnectedSpace.mk inferInstance
  obtain ⟨ρ, hρ⟩ := Manifold.Orientation.exists_homeomorphPreserves_neg_sphereOrientation 3
  let x : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    TopologicalSpace.denseSeq _
  -- the first occurrence of each point of the sequence
  let first : ℕ → ℕ := fun n => Nat.find (p := fun j => x j = x n) ⟨n, rfl⟩
  have hfirst : ∀ n, x (first n) = x n := fun n => Nat.find_spec (p := fun j => x j = x n) _
  let e : (Σ n : ℕ, Fin (n + 1)) ↪ Circle :=
    (Encodable.encode' _).trans (Infinite.natEmbedding Circle)
  let num : Circle → ℕ := fun z =>
    if hz : ∃ s : Σ n : ℕ, Fin (n + 1), e s = z ∧ first s.1 = s.1 then hz.choose.1 + 1 else 0
  let k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    if num z = 0 then x 0 else x (num z - 1)
  refine ⟨k, ρ, hρ, ?_⟩
  have hnum : ∀ s : Σ n : ℕ, Fin (n + 1), first s.1 = s.1 → num (e s) = s.1 + 1 := fun s hs => by
    have hz : ∃ t : Σ n : ℕ, Fin (n + 1), e t = e s ∧ first t.1 = t.1 := ⟨s, rfl, hs⟩
    simp only [num, dif_pos hz]
    rw [e.injective hz.choose_spec.1]
  -- a point of the sequence other than the first has a finite fibre, of size its first index + 1
  have hfib : ∀ n, x n ≠ x 0 → k ⁻¹' {x n} = Set.range fun i => e ⟨first n, i⟩ := by
    intro n hn
    have hidem : first (first n) = first n := by
      refine le_antisymm (Nat.find_min' _ rfl) (Nat.find_min' _ ?_)
      show x (first (first n)) = x n
      rw [hfirst, hfirst]
    ext z
    constructor
    · intro hz
      have hz' : k z = x n := hz
      by_cases h0 : num z = 0
      · exact absurd (by simpa [k, h0] using hz'.symm) hn
      · have hz0 : ∃ t : Σ n : ℕ, Fin (n + 1), e t = z ∧ first t.1 = t.1 := by
          by_contra hc
          exact h0 (dif_neg hc)
        obtain ⟨⟨m, i⟩, rfl, hm⟩ := hz0
        have hxm : x m = x n := by
          have : num (e ⟨m, i⟩) = m + 1 := hnum ⟨m, i⟩ hm
          simpa [k, this] using hz'
        have hmn : m = first n := by
          change first m = m at hm
          rw [← hm]
          refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
          · show x (first n) = x m
            rw [hfirst, hxm]
          · show x (first m) = x n
            rw [hfirst, hxm]
        subst hmn
        exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      show k (e ⟨first n, i⟩) = x n
      have : num (e ⟨first n, i⟩) = first n + 1 := hnum ⟨first n, i⟩ hidem
      simp [k, this, hfirst]
  have hinf : (k ⁻¹' {x 0}).Infinite ∨ ∀ y, y ∈ Set.range x → y = x 0 ∨
      (k ⁻¹' {y}).Finite := Or.inr fun y ⟨n, hn⟩ => by
    by_cases h : x n = x 0
    · exact Or.inl (hn ▸ h)
    · exact Or.inr (by rw [← hn, hfib n h]; exact Set.finite_range _)
  rintro ⟨h, hh, φ, -, hφ⟩
  -- `g = ρ⁻¹ ∘ h` keeps the fibres, so it fixes a dense set
  let g := h.trans ρ.symm
  have hg : ∀ z, g (k z) = k (φ z) := fun z => by simp [g, hφ]
  have hpre : ∀ y, k ⁻¹' {g y} = φ '' (k ⁻¹' {y}) := by
    intro y
    ext z
    constructor
    · intro hz
      refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
      show k (φ.symm z) = y
      apply g.injective
      rw [hg, φ.apply_symm_apply]
      exact hz
    · rintro ⟨w, hw, rfl⟩
      show k (φ w) = g y
      rw [← hg, show k w = y from hw]
  have hk : ∀ z, ∃ n, k z = x n := fun z => by
    by_cases h0 : num z = 0
    · exact ⟨0, by simp [k, h0]⟩
    · exact ⟨num z - 1, by simp [k, h0]⟩
  have hfix : ∀ n, x n ≠ x 0 → g (x n) ≠ x 0 → g (x n) = x n := by
    intro n hn hgn
    obtain ⟨m, hm⟩ : ∃ m, g (x n) = x m := by
      obtain ⟨m, hm⟩ := hk (φ (e ⟨first n, 0⟩))
      refine ⟨m, ?_⟩
      rw [← hm, ← hg]
      congr 1
      have := (Set.ext_iff.1 (hfib n hn) (e ⟨first n, 0⟩)).2 ⟨0, rfl⟩
      exact this.symm
    have hc : Nat.card (k ⁻¹' {g (x n)}) = Nat.card (k ⁻¹' {x n}) := by
      rw [hpre, Nat.card_image_of_injective φ.injective]
    rw [hm, hfib m (hm ▸ hgn), hfib n hn] at hc
    have card : ∀ j, Nat.card (Set.range fun i => e ⟨first j, i⟩) = first j + 1 := fun j => by
      rw [Nat.card_range_of_injective fun a b hab => by simpa using e.injective hab,
        Nat.card_fin]
    rw [card, card] at hc
    rw [hm, ← hfirst m, show first m = first n by omega, hfirst]
  have hdense : Dense (Set.range x \ {x 0, g.symm (x 0)}) :=
    (TopologicalSpace.denseRange_denseSeq _).sdiff_finite ((Set.finite_singleton _).insert _)
  have hgid : (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) = id :=
    Continuous.ext_on hdense g.continuous continuous_id (by
      rintro y ⟨⟨n, rfl⟩, hy⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      exact hfix n hy.1 fun hc => hy.2 (by rw [← hc, g.symm_apply_apply]))
  have hhρ : h = ρ := Homeomorph.ext fun y => by
    have := congrFun hgid y
    simpa [g, Homeomorph.symm_apply_eq] using this
  exact hh.not_neg (hhρ ▸ hρ)

/-- For knots the equivalence of oriented links asks for a homeomorphism of local degree one that
carries the circle maps onto one another with their orientations. -/
theorem orientedLinkEquivalent_singleton
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ t, K 0 t = a (Circle.exp t)) (hK' : ∀ t, K' 0 t = b (Circle.exp t)) :
    OrientedLinkEquivalent K K' ↔ ∃ g, PreservesSphereOrientation g ∧ CarriesOrientation g a b :=
  orientedLinkEquivalent_comp_exp_iff hK hK'

/-- On the restrictions of linear isometries the two forms of preserving the orientation of the
sphere agree. -/
theorem homeomorphPreserves_iff_preservesSphereOrientation_of_linear
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hA : ∀ x, (g x : EuclideanSpace ℝ (Fin 4)) = A x) :
    (Manifold.sphereOrientation 3).HomeomorphPreserves (Manifold.sphereOrientation 3) g ↔
      PreservesSphereOrientation g := by
  have hne : (interior (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).Nonempty :=
    ⟨SphereKnot.greatCircle 1, by simp⟩
  rw [Manifold.Orientation.homeomorphPreserves_sphereOrientation_iff 3 A g hA,
    PreservesSphereOrientation, Sphere.isOrientationPreserving_iff_det_eq_one A hne fun p => hA p.1]
  have h1 : |LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))| = 1 := by
    obtain ⟨l, -, hl⟩ := A.reflections_generate_dim
    rw [hl]
    clear hl
    induction l with
    | nil =>
      show |LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)| = 1
      rw [LinearMap.det_id, abs_one]
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      have e : ∀ B C : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
          ((B * C).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
            (B.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) *
              (C.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := fun B C => rfl
      rw [e, map_mul, abs_mul, ih, mul_one]
      exact (congrArg abs (Submodule.det_reflection _)).trans (by simp)
  constructor <;> intro h
  · rwa [abs_of_pos h] at h1
  · rw [h]; exact one_pos


/-- The images of a knot under two orientation-reversing homeomorphisms, run backwards, are
equivalent. -/
theorem homeomorphEquivalent_comp_reverseCurve
    {r r' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hr : (Manifold.sphereOrientation 3).HomeomorphPreserves (-Manifold.sphereOrientation 3) r)
    (hr' : (Manifold.sphereOrientation 3).HomeomorphPreserves (-Manifold.sphereOrientation 3) r')
    (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HomeomorphEquivalent (r ∘ Knot.reverseCurve k) (r' ∘ Knot.reverseCurve k) := by
  refine ⟨r.symm.trans r', ?_, Homeomorph.refl Circle, ContinuousMap.Homotopic.refl _,
    fun z => by simp⟩
  have hnn : -(-Manifold.sphereOrientation 3) = Manifold.sphereOrientation 3 :=
    Manifold.Orientation.ext fun x => (show -(-((Manifold.sphereOrientation 3).toFun x)) = _ from
      @neg_neg (Module.Ray ℝ ((TangentSpace (𝓡 3) x) [⋀^(Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 3))))]→ₗ[ℝ] ℝ)) _ _)
  have h := (hr.symm.trans hr').neg
  rwa [hnn] at h

/-- The source's notion. The mirror reverses the orientation of the sphere, and the reversed
mirror image is equivalent to the image of the knot under every orientation-reversing
homeomorphism, run backwards. -/
theorem reversedMirror_wellDefined :
    (Manifold.sphereOrientation 3).HomeomorphPreserves (-Manifold.sphereOrientation 3)
        mirrorReflection ∧
      ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.sphereOrientation 3).HomeomorphPreserves (-Manifold.sphereOrientation 3) r →
        ∀ k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          HomeomorphEquivalent (r ∘ Knot.reverseCurve k) (reversedMirror k) :=
  ⟨homeomorphPreserves_neg_mirrorReflection, fun _ hr k =>
    homeomorphEquivalent_comp_reverseCurve hr homeomorphPreserves_neg_mirrorReflection k⟩

/-- Example. The mirror fixes the great circle point by point, so it turns it round: the reversed
mirror image is the circle run backwards, and the identity does not carry the circle to it. -/
theorem reversedMirror_greatCircle :
    reversedMirror SphereKnot.greatCircle = Knot.reverseCurve SphereKnot.greatCircle ∧
      ¬ CarriesOrientation (Homeomorph.refl _) SphereKnot.greatCircle
        (reversedMirror SphereKnot.greatCircle) := by
  have h : reversedMirror SphereKnot.greatCircle = Knot.reverseCurve SphereKnot.greatCircle := by
    funext z
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [reversedMirror_coord]
    show _ = (SphereKnot.greatCircle z⁻¹ : EuclideanSpace ℝ (Fin 4)) i
    rw [coe_greatCircleCurve]
    fin_cases i <;> simp
  exact ⟨h, h ▸ not_carriesOrientation_greatCircle_reverse⟩

/-- Example. The great circle is amphicheiral: it is equivalent to its reversed mirror image. -/
theorem homeomorphEquivalent_greatCircle_reversedMirror :
    HomeomorphEquivalent SphereKnot.greatCircle (reversedMirror SphereKnot.greatCircle) := by
  rw [reversedMirror_greatCircle.1]
  exact homeomorphEquivalent_greatCircle_reverse

/-- Non-example. The mirroring is not trivial: some map of the circle is not equivalent to the
reversed mirror image of its reverse, which is its plain mirror image. -/
theorem exists_not_homeomorphEquivalent_reversedMirror :
    ∃ k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ¬ HomeomorphEquivalent k (reversedMirror (Knot.reverseCurve k)) := by
  obtain ⟨k, ρ, hρ, hk⟩ := exists_not_homeomorphEquivalent_comp
  refine ⟨k, fun h => hk (h.trans ?_)⟩
  have h' := homeomorphEquivalent_comp_reverseCurve homeomorphPreserves_neg_mirrorReflection hρ
    (Knot.reverseCurve k)
  rw [reverseCurve_reverseCurve] at h'
  rwa [Knot.reversedMirror, reverseCurve_reverseCurve]

/-- Reversed mirroring respects equivalence. -/
theorem HomeomorphEquivalent.reversedMirror (h : HomeomorphEquivalent k k') :
    HomeomorphEquivalent (reversedMirror k) (reversedMirror k') := by
  obtain ⟨f, hf, φ, hφ, e⟩ := h.reverseCurve
  refine ⟨(mirrorReflection.symm.trans f).trans mirrorReflection, ?_, φ, hφ, fun z => by
    simp [Knot.reversedMirror, e]⟩
  have hm := homeomorphPreserves_neg_mirrorReflection
  have h1 := ((hm.symm.trans hf).trans hm).neg
  have hnn : -(-Manifold.sphereOrientation 3) = Manifold.sphereOrientation 3 :=
    Manifold.Orientation.ext fun x => (show -(-((Manifold.sphereOrientation 3).toFun x)) = _ from
      @neg_neg (Module.Ray ℝ ((TangentSpace (𝓡 3) x) [⋀^(Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 3))))]→ₗ[ℝ] ℝ)) _ _)
  rwa [hnn] at h1

/-- Non-example. The direction of the curve is read: a map of the circle that tells a point, the
open quarter after it and the rest apart is not equivalent to its reverse, though the two have
the same image. -/
theorem exists_not_homeomorphEquivalent_reverseCurve :
    ∃ k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ¬ HomeomorphEquivalent k (reverseCurve k) := by
  classical
  have hpi := Real.pi_pos
  have heq : ∀ {s t : ℝ}, Circle.exp s = Circle.exp t → s - t < 2 * Real.pi →
      -(2 * Real.pi) < s - t → s = t := by
    intro s t h h1 h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h3 : (m : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < m := by nlinarith
    have h5 : m = 0 := by
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    simpa [h5] using hm
  let B : Set Circle := Circle.exp '' Set.Ioo 0 (Real.pi / 2)
  have hB : IsOpen B := Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo
  have hone : ∀ t, 0 < t → t < 2 * Real.pi → Circle.exp t ≠ 1 := fun t h1 h2 h => by
    rw [← Circle.exp_zero] at h
    exact h1.ne' (heq h (by linarith) (by linarith))
  have hBone : ∀ z ∈ B, z ≠ 1 := by
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    exact hone t h1 (by linarith)
  let P : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => SphereKnot.greatCircle (Circle.exp t)
  have hP : ∀ {s t : ℝ}, P s = P t → s - t < 2 * Real.pi → -(2 * Real.pi) < s - t → s = t :=
    fun h => heq (isEmbedding_greatCircleCurve.injective h)
  let k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    if z = 1 then P 0 else if z ∈ B then P (Real.pi / 2) else P Real.pi
  have kA : ∀ z, k z = P 0 → z = 1 := fun z hz => by
    by_contra h
    simp only [k, if_neg h] at hz
    split_ifs at hz <;> linarith [hP hz (by linarith) (by linarith)]
  have kB : ∀ z, k z = P (Real.pi / 2) ↔ z ∈ B := fun z => by
    refine ⟨fun hz => ?_, fun hz => by simp [k, hBone z hz, hz]⟩
    by_contra h
    simp only [k, if_neg h] at hz
    split_ifs at hz <;> linarith [hP hz (by linarith) (by linarith)]
  have kC : ∀ t, Real.pi / 2 ≤ t → t < 2 * Real.pi → k (Circle.exp t) = P Real.pi := by
    intro t h1 h2
    have hn : Circle.exp t ∉ B := by
      rintro ⟨s, ⟨hs1, hs2⟩, hs⟩
      linarith [heq hs (by linarith) (by linarith)]
    simp [k, hone t (by linarith) h2, hn]
  refine ⟨k, ?_⟩
  rintro ⟨h, -, φ, hφ, e⟩
  let ψ : Circle ≃ₜ Circle := φ.trans (Homeomorph.inv Circle)
  have he : ∀ z, h (k z) = k (ψ z) := e
  -- the point with a fibre of one element is kept
  have h1 : ψ 1 = 1 := by
    by_contra hne
    obtain ⟨w, hw, hkw⟩ : ∃ w, w ≠ ψ 1 ∧ k w = k (ψ 1) := by
      by_cases hb : ψ 1 ∈ B
      · by_cases hq : ψ 1 = Circle.exp (Real.pi / 4)
        · refine ⟨Circle.exp (Real.pi / 8), fun hc => ?_, ?_⟩
          · linarith [heq (hc.trans hq) (by linarith) (by linarith)]
          · rw [(kB _).2 hb, (kB _).2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩]
        · refine ⟨Circle.exp (Real.pi / 4), Ne.symm hq, ?_⟩
          rw [(kB _).2 hb, (kB _).2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩]
      · have hk : k (ψ 1) = P Real.pi := by simp [k, hne, hb]
        by_cases hq : ψ 1 = Circle.exp Real.pi
        · refine ⟨Circle.exp (Real.pi / 2), fun hc => ?_, by rw [hk, kC _ le_rfl (by linarith)]⟩
          linarith [heq (hc.trans hq) (by linarith) (by linarith)]
        · exact ⟨Circle.exp Real.pi, Ne.symm hq,
            by rw [hk, kC _ (by linarith) (by linarith)]⟩
    have hh : h (k (ψ.symm w)) = h (k 1) := by rw [he, he, ψ.apply_symm_apply, hkw]
    have hkey : ψ.symm w = 1 := kA _ ((h.injective hh).trans (by simp [k]))
    exact hw (by rw [← hkey, ψ.apply_symm_apply])
  -- the open quarter goes to the open quarter, the rest having an open side only
  have hfib : ∀ z, z ∈ B → ψ z ∈ B := by
    intro z hz
    have hne : ψ z ≠ 1 := fun hc => hBone z hz (ψ.injective (hc.trans h1.symm))
    by_contra hn
    have hzC : h (P (Real.pi / 2)) = P Real.pi := by
      rw [← (kB z).2 hz, he]
      simp [k, hne, hn]
    have himg : ψ '' B = {w | k w = P Real.pi} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (he x).symm.trans (by rw [(kB x).2 hx, hzC])
      · intro hw
        refine ⟨ψ.symm w, (kB _).1 (h.injective ?_), ψ.apply_symm_apply w⟩
        rw [he, ψ.apply_symm_apply, hzC]
        exact hw
    have hopen : IsOpen (Circle.exp ⁻¹' {w | k w = P Real.pi}) :=
      (himg ▸ ψ.isOpenMap _ hB).preimage Circle.exp.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (Real.pi / 2) (kC _ le_rfl (by linarith))
    let t := Real.pi / 2 - min (ε / 2) (Real.pi / 4)
    have hm : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by linarith) (by linarith)
    have ht : t ∈ Metric.ball (Real.pi / 2) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> simp only [t] <;> linarith [min_le_left (ε / 2) (Real.pi / 4)]
    have h2 : k (Circle.exp t) = P (Real.pi / 2) := (kB _).2 ⟨t, ⟨by
      simp only [t]; linarith [min_le_right (ε / 2) (Real.pi / 4)], by
      simp only [t]; linarith⟩, rfl⟩
    linarith [hP (h2.symm.trans (hball ht)) (by linarith) (by linarith)]
  -- so a lift of the degree one map starts downwards and must come back through a whole turn
  obtain ⟨F, hF⟩ := Circle.exists_lift (φ : C(Circle, Circle))
  have hφ1 : φ 1 = 1 := inv_eq_one.1 h1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, F 0 = 0 + m * (2 * Real.pi) := by
    refine Circle.exp_eq_exp.1 ?_
    rw [hF, Circle.exp_zero]
    exact hφ1
  let G : ℝ → ℝ := fun t => F t - m * (2 * Real.pi)
  have hG : ∀ t, Circle.exp (G t) = φ (Circle.exp t) := fun t => by
    have := hF t
    simp only [G]
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    exact this
  have hGc : Continuous G := by fun_prop
  have hG0 : G 0 = 0 := by simp [G, hm]
  have hG2 : G (2 * Real.pi) = 2 * Real.pi := by
    have h2 := Circle.lift_add_two_pi (f := (φ : C(Circle, Circle))) hGc hG 0
    rw [Circle.degree_eq_of_homotopic hφ, Circle.degree_id, hG0] at h2
    simpa using h2
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuous_iff.1 hGc 0 (Real.pi / 2) (by linarith)
  let t := min (δ / 2) (Real.pi / 4)
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ Real.pi / 4 := min_le_right _ _
  have hGt : G t < 0 := by
    have hb := hfib _ ⟨t, ⟨ht0, by linarith⟩, rfl⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hb
    have hsG : Circle.exp s = Circle.exp (-G t) := by
      rw [Circle.exp_neg, hG]
      exact hs
    have hd : |G t| < Real.pi / 2 := by
      have := hsmall t (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
        linarith [min_le_left (δ / 2) (Real.pi / 4)])
      rwa [Real.dist_eq, hG0, sub_zero] at this
    have hd' := abs_lt.1 hd
    linarith [heq hsG (by linarith) (by linarith)]
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (show t ≤ 2 * Real.pi by linarith)
    hGc.continuousOn (show (0 : ℝ) ∈ Set.Icc (G t) (G (2 * Real.pi)) from
      ⟨hGt.le, by rw [hG2]; linarith⟩)
  have hu2 : u < 2 * Real.pi := lt_of_le_of_ne hu.2 fun hc => by
    rw [hc, hG2] at hu0
    linarith
  refine hone u (by linarith [hu.1]) hu2 (φ.injective ?_)
  rw [hφ1, ← hG u, hu0, Circle.exp_zero]

end Sphere

end

end Knot
