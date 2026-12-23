/-
Tests for the `1/m` surgeries on a knot and for the Dehn fillings of the exterior of a knot of
the 3-sphere.
-/
import Canon.DehnSurgery.Knot
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Knot.Framing.Sanity
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.Lemmas.Manifold3.TrefoilSurgerySign

/-!
# Tests for surgery on a knot along its preferred longitude

* `1/m` surgeries: for `m = 0` the manifold comes back; on the great circle of the 3-sphere
  every `1/m` surgery is the 3-sphere with its orientation, and nothing else up to
  orientation-preserving diffeomorphism; the result is unique up to orientation-preserving
  diffeomorphism and closed; on a knot of an integral homology sphere, any one, it is an
  integral homology sphere again, and it exists for every `m` along every zero-framed tube
  which preserves the orientation; on a knot of the 3-sphere it exists for every `m` and is an
  integral homology sphere; on the trefoil the `1/1` surgery is a homology sphere which is not
  simply connected; its fundamental group has a non-trivial homomorphism to the permutations of
  five points, that of the `1/(-1)` surgery has none, so the sign of the coefficient matters; the
  tube has to be zero-framed: along the tube of the trefoil with framing `1` no `1/1` surgery is a
  homology sphere.
* Dehn fillings: the slope `1/0` gives the 3-sphere; the fillings of the exterior of the great
  circle are the lens spaces `L(p, q)`, the 3-sphere for `p = 1` and `S¹ × S²` for the slope
  `0/1`; slopes are coprime pairs, and `(p, q)` and `(-p, -q)` give the same fillings; the first
  homology of `E_K(p/q)` is cyclic of order `|p|`, so the filling is an integral homology sphere
  exactly for `p = ±1`; the filling of slope `1/1` of the trefoil is not homeomorphic to the
  3-sphere, and its fundamental group distinguishes it from the filling of slope `1/(-1)`; the
  filling exists for every knot and every slope and is unique up to diffeomorphism; its fundamental
  group is the group of the knot modulo the slope.
-/

namespace DehnSurgery.KnotSanity

universe u

open scoped Manifold ContDiff

open Manifold3 Manifold3.OrientedSurgerySanity

/-! ### `1/m` surgeries -/

section Reciprocal

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']

/-- The `1/m` surgery is the oriented Dehn surgery with the coefficient `1/m` along a zero-framed
tube. -/
theorem isReciprocalSurgery_iff (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (m : ℤ) (oN : Manifold.Orientation (𝓡 3) N) :
    IsReciprocalSurgery oY T m oN ↔
      T.IsZeroFramed ∧ IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => m) oN :=
  Iff.rfl

/-- Value. For `m = 0` the slope is the meridian, and the surgery gives the oriented manifold
back, for every zero-framed tube which preserves the orientation. -/
theorem isReciprocalSurgery_zero (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation oY) :
    IsReciprocalSurgery oY T 0 oY :=
  ⟨h0, trivial_surgery oY T hT⟩

/-- Property. The tube of a `1/m` surgery preserves the orientation: its meridian has linking
number `+1` with the knot. -/
theorem preservesOrientation_of_isReciprocalSurgery {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {m : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsReciprocalSurgery oY T m oN) : T.PreservesOrientation oY :=
  h.2.2.1

/-- Property. The `1/m` surgery is well defined up to orientation-preserving diffeomorphism: two
oriented manifolds which are `1/m` surgeries along the same tube are related by a diffeomorphism
which preserves the orientations. -/
theorem exists_diffeomorph_of_isReciprocalSurgery {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {m : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    {oN' : Manifold.Orientation (𝓡 3) N'} (h : IsReciprocalSurgery oY T m oN)
    (h' : IsReciprocalSurgery oY T m oN') :
    ∃ φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' φ :=
  exists_diffeomorph_of_isOrientedDehnSurgery h.2 h'.2

/-- Property. An oriented manifold which receives an orientation-preserving diffeomorphism from
a `1/m` surgery is a `1/m` surgery. -/
theorem isReciprocalSurgery_of_diffeomorph {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {m : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    {oN' : Manifold.Orientation (𝓡 3) N'} (h : IsReciprocalSurgery oY T m oN)
    (φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') (hφ : oN.Preserves oN' φ) : IsReciprocalSurgery oY T m oN' :=
  ⟨h.1, isOrientedDehnSurgery_of_diffeomorph h.2 φ hφ⟩

/-- Property. A `1/m` surgery on a closed manifold is closed. -/
theorem compactSpace_of_isReciprocalSurgery [CompactSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {m : ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsReciprocalSurgery oY T m oN) : CompactSpace N :=
  compactSpace_of_isOrientedDehnSurgery h.2

/-- The source's setting. A `1/m` surgery on a knot of an integral homology sphere, any one and
not only the 3-sphere, is an integral homology sphere again: the meridian generates the first
homology of the complement of the knot, and the slope `μ + m λ` kills its class. -/
theorem isIntegralHomologySphere_of_isReciprocalSurgery_of_isIntegralHomologySphere
    (hY : IsIntegralHomologySphere (𝓡 3) Y) {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {m : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsReciprocalSurgery oY T m oN) : IsIntegralHomologySphere (𝓡 3) N :=
  h.2.isIntegralHomologySphere_of_isIntegralHomologySphere hY h.1 (Or.inl rfl)

/-- The source's setting. Around a knot of an oriented integral homology sphere, along every
zero-framed tube which preserves the orientation, the `1/m` surgery exists for every integer
`m`, and it is an integral homology sphere. -/
theorem exists_isReciprocalSurgery_of_isIntegralHomologySphere
    (hY : IsIntegralHomologySphere (𝓡 3) Y) (oY : Manifold.Orientation (𝓡 3) Y)
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation oY) (m : ℤ) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W)
      (_ : IsManifold (𝓡 3) ∞ W) (oW : Manifold.Orientation (𝓡 3) W),
      IsReciprocalSurgery oY T m oW ∧ IsIntegralHomologySphere (𝓡 3) W := by
  obtain ⟨W, _, _, _, _, oW, hs, hW⟩ :=
    exists_isOrientedDehnSurgery_of_isIntegralHomologySphere hY oY T h0 hT m
  exact ⟨W, inferInstance, inferInstance, inferInstance, oW, ⟨h0, hs⟩, hW⟩

end Reciprocal

/-- Example. For every integer `m` the `1/m` surgery on the great circle of the 3-sphere, the
unknot, is the 3-sphere with its orientation. -/
theorem isReciprocalSurgery_unknot (m : ℤ) :
    IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) m
      (Manifold.sphereOrientation 3) :=
  ⟨Knot.SphereTube.isZeroFramed_tube_zero, unknot_surgery_sphere m⟩

/-- Example. The `1/2` surgery on the great circle of the 3-sphere is the 3-sphere. -/
theorem isReciprocalSurgery_unknot_two :
    IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 2
      (Manifold.sphereOrientation 3) :=
  isReciprocalSurgery_unknot 2

/-- Value. The `1/m` surgeries on the great circle of the 3-sphere are exactly the oriented
3-manifolds which receive an orientation-preserving diffeomorphism from the 3-sphere. -/
theorem isReciprocalSurgery_unknot_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (m : ℤ)
    (oN : Manifold.Orientation (𝓡 3) N) :
    IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) m oN ↔
      ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        (Manifold.sphereOrientation 3).Preserves oN φ := by
  rw [isReciprocalSurgery_iff, unknot_surgery_sphere_iff]
  exact and_iff_right Knot.SphereTube.isZeroFramed_tube_zero

/-- Non-example. Euclidean 3-space, with any orientation, is not a `1/m` surgery on a knot of the
3-sphere. -/
theorem not_isReciprocalSurgery_euclideanSpace
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (m : ℤ) (oM : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsReciprocalSurgery (Manifold.sphereOrientation 3) T m oM := fun h =>
  not_isOrientedDehnSurgery_euclideanSpace oM h.2

/-- The source's case. A `1/m` surgery on a knot of the 3-sphere, an integral homology sphere,
is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isReciprocalSurgery {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {m : ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsReciprocalSurgery (Manifold.sphereOrientation 3) T m oN) :
    IsIntegralHomologySphere (𝓡 3) N :=
  (h.2.isIntegralHomologySphere_iff_of_isZeroFramed h.1).2 (Or.inl rfl)

/-- The source's case. Every knot of the 3-sphere has a tubular neighbourhood along which the
`1/m` surgery exists, for every integer `m`, as a closed oriented 3-manifold. -/
theorem exists_isReciprocalSurgery_sphere
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ) :
    ∃ (T : Knot.Tube K) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      CompactSpace N ∧ IsReciprocalSurgery (Manifold.sphereOrientation 3) T m oN := by
  obtain ⟨T, N, _, _, _, oN, hl, hN, h⟩ :=
    exists_isOrientedDehnSurgery_sphere_preferred_longitude K (fun _ => 1) (fun _ => m)
      fun _ => isCoprime_one_left
  refine ⟨T, N, inferInstance, inferInstance, inferInstance, oN, hN, ?_, h⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact hl 0 _ (T.parallelLoop 0) fun s => rfl

/-- Value. The `1/1` surgery on the trefoil `T(2, 3)` of the 3-sphere, along its zero-framed
tube, exists; it is an integral homology sphere which is not simply connected, so it is not
homeomorphic to the 3-sphere, while the `1/1` surgery on the great circle is the 3-sphere. -/
theorem exists_isReciprocalSurgery_trefoil (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.TorusKnotTube.tube 2 3 h (-6)) 1
          oN ∧
        IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N ∧
        IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH, hsc, hne⟩ :=
    exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h
  exact ⟨N, inferInstance, inferInstance, inferInstance, oN,
    ⟨Knot.TorusKnotTube.isZeroFramed_tube 2 3 h, hs⟩, hH, hsc, hne⟩

/-- Value. The sign of the coefficient matters. The fundamental group of the `1/1` surgery on the
trefoil `T(2, 3)` has a non-trivial homomorphism to the permutations of five points, and that of
the `1/(-1)` surgery has none. -/
theorem monoidHom_perm_of_isReciprocalSurgery_trefoil (h : Int.gcd 2 3 = 1) {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N) (x : N) :
    (IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.TorusKnotTube.tube 2 3 h (-6)) 1 oN →
        ∃ ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5), ψ ≠ 1) ∧
      (IsReciprocalSurgery (Manifold.sphereOrientation 3) (Knot.TorusKnotTube.tube 2 3 h (-6)) (-1)
          oN → ∀ ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5), ψ = 1) :=
  ⟨fun hN => hN.2.exists_monoidHom_perm_ne_one h x, fun hN => hN.2.monoidHom_perm_eq_one h x⟩

/-- The longitude matters. Along the tube of the trefoil `T(2, 3)` with framing `1`, which is
not zero-framed, the oriented Dehn surgery with the coefficient `1/1` exists, but it is not a
`1/1` surgery, and it is not an integral homology sphere: its first homology has order `2`. -/
theorem exists_isOrientedDehnSurgery_trefoil_not_isReciprocalSurgery (h : Int.gcd 2 3 = 1) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.TorusKnotTube.tube 2 3 h (-5))
          (fun _ => 1) (fun _ => 1) N.orientation ∧
        ¬ IsReciprocalSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h (-5)) 1 N.orientation ∧
        ¬ IsIntegralHomologySphere (𝓡 3) N.carrier := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩
    (Knot.TorusKnotTube.tube 2 3 h (-5)) (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h _)
    (p := fun _ => 1) (q := fun _ => 1) fun _ => isCoprime_one_left
  have hZ : ¬ IsIntegralHomologySphere (𝓡 3) N.carrier := fun hH => by
    have := (hN.isIntegralHomologySphere_torusKnot_iff).1 hH
    omega
  exact ⟨N, hN, fun hR => hZ (isIntegralHomologySphere_of_isReciprocalSurgery hR), hZ⟩

/-! ### Dehn fillings of the exterior of a knot of the 3-sphere -/

section Filling

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']

/-- The Dehn filling of slope `p/q` is the oriented Dehn surgery on the 3-sphere with the
coefficient `p/q` along a zero-framed tube, with the orientation forgotten. -/
theorem isKnotFilling_iff (T : Knot.Tube K) (p q : ℤ) :
    IsKnotFilling T p q N ↔ T.IsZeroFramed ∧ ∃ oN : Manifold.Orientation (𝓡 3) N,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oN :=
  Iff.rfl

/-- Link with the `1/m` surgeries: a `1/m` surgery on a knot of the 3-sphere is the Dehn filling
of slope `1/m` of its exterior. -/
theorem isKnotFilling_of_isReciprocalSurgery {T : Knot.Tube K} {m : ℤ}
    {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsReciprocalSurgery (Manifold.sphereOrientation 3) T m oN) : IsKnotFilling T 1 m N :=
  ⟨h.1, oN, h.2⟩

/-- Value. The Dehn filling of slope `1/0`, the slope of the meridian, is the 3-sphere. -/
theorem isKnotFilling_one_zero (T : Knot.Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsKnotFilling T 1 0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨h0, _, trivial_surgery _ T hT⟩

/-- Property. Slopes are pairs of coprime integers: there is no filling for another pair. -/
theorem isCoprime_of_isKnotFilling {T : Knot.Tube K} {p q : ℤ} (h : IsKnotFilling T p q N) :
    IsCoprime p q := by
  obtain ⟨-, oN, h⟩ := h
  exact isCoprime_of_isOrientedDehnSurgery h 0

/-- Property. A slope has no direction: the pairs `(p, q)` and `(-p, -q)` give the same
fillings. -/
theorem isKnotFilling_neg {T : Knot.Tube K} {p q : ℤ} (h : IsKnotFilling T p q N) :
    IsKnotFilling T (-p) (-q) N := by
  obtain ⟨h0, oN, h⟩ := h
  exact ⟨h0, oN, isOrientedDehnSurgery_neg h⟩

/-- Property. The filling is well defined up to diffeomorphism: two fillings of the same slope
of the exterior of the same tube are diffeomorphic. -/
theorem nonempty_diffeomorph_of_isKnotFilling {T : Knot.Tube K} {p q : ℤ}
    (h : IsKnotFilling T p q N) (h' : IsKnotFilling T p q N') :
    Nonempty (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') := by
  obtain ⟨-, oN, h⟩ := h
  obtain ⟨-, oN', h'⟩ := h'
  obtain ⟨φ, -⟩ := exists_diffeomorph_of_isOrientedDehnSurgery h h'
  exact ⟨φ⟩

/-- Property. A Dehn filling of the exterior of a knot is a closed manifold. -/
theorem compactSpace_of_isKnotFilling {T : Knot.Tube K} {p q : ℤ} (h : IsKnotFilling T p q N) :
    CompactSpace N := by
  obtain ⟨-, oN, h⟩ := h
  exact compactSpace_of_isOrientedDehnSurgery h

/-- Value. The first homology group of `E_K(p/q)` is cyclic of order `|p|`, and infinite cyclic
for `p = 0`, whatever the knot is. -/
theorem nonempty_homologyOne_addEquiv_of_isKnotFilling {T : Knot.Tube K} {p q : ℤ}
    (h : IsKnotFilling T p q N) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)) ≃+ ZMod p.natAbs) := by
  obtain ⟨h0, oN, h⟩ := h
  exact nonempty_homologyOne_addEquiv_of_surgery_zeroFramed h h0

/-- Property. The Dehn filling `E_K(p/q)` is an integral homology sphere exactly when `p = 1` or
`p = -1`: the fillings of slope `1/n` are the homology spheres. -/
theorem isIntegralHomologySphere_iff_of_isKnotFilling {T : Knot.Tube K} {p q : ℤ}
    (h : IsKnotFilling T p q N) : IsIntegralHomologySphere (𝓡 3) N ↔ p = 1 ∨ p = -1 := by
  obtain ⟨h0, oN, h⟩ := h
  exact isIntegralHomologySphere_iff_of_surgery_zeroFramed h h0

end Filling

/-- Example. Every Dehn filling of slope `1/q` of the exterior of the great circle of the
3-sphere, the unknot, is the 3-sphere. -/
theorem isKnotFilling_unknot_one (q : ℤ) :
    IsKnotFilling (Knot.SphereTube.tube 0) 1 q (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isKnotFilling_of_isReciprocalSurgery (isReciprocalSurgery_unknot q)

/-- Example. The Dehn filling of slope `1/0` of the exterior of the great circle of the 3-sphere
is the 3-sphere. -/
theorem isKnotFilling_unknot_one_zero :
    IsKnotFilling (Knot.SphereTube.tube 0) 1 0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isKnotFilling_unknot_one 0

/-- Value. The Dehn filling of slope `p/q`, `p ≥ 1`, of the exterior of the great circle of the
3-sphere is the lens space `L(p, q)`. -/
theorem nonempty_homeomorph_lensSpace_of_isKnotFilling_unknot {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (p : ℕ) (hp : 0 < p)
    (q : ℤ) (h : IsKnotFilling (Knot.SphereTube.tube 0) (p : ℤ) q N) :
    Nonempty (Manifold3.LensSpace p q ≃ₜ N) := by
  obtain ⟨-, oN, h⟩ := h
  exact nonempty_homeomorph_lensSpace_of_surgery_unknot p hp q h

/-- Value. The Dehn filling of slope `0/1` of the exterior of the great circle of the 3-sphere
is `S¹ × S²`. -/
theorem nonempty_homeomorph_of_isKnotFilling_unknot_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : IsKnotFilling (Knot.SphereTube.tube 0) 0 1 N) :
    Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N) := by
  obtain ⟨-, oN, h⟩ := h
  exact nonempty_homeomorph_of_zero_surgery_unknot h

/-- Non-example. The 3-sphere is not the Dehn filling of slope `0/1` of the exterior of a knot,
whatever the knot and its tubular neighbourhood are: the slopes `1/0` and `0/1` are not
interchangeable. -/
theorem not_isKnotFilling_zero_one_sphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    ¬ IsKnotFilling T 0 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h => by
  have h1 := (isIntegralHomologySphere_iff_of_isKnotFilling h).1
    isIntegralHomologySphere_unitSphere
  omega

/-- Example. The Dehn filling of slope `1/1` of the exterior of the trefoil `T(2, 3)`, for its
zero-framed tube, exists; it is an integral homology sphere which is not homeomorphic to the
3-sphere. -/
theorem exists_isKnotFilling_trefoil (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N),
      IsKnotFilling (Knot.TorusKnotTube.tube 2 3 h (-6)) 1 1 N ∧
        IsIntegralHomologySphere (𝓡 3) N ∧
        IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, _, _, _, oN, hs, hH, -, hne⟩ := exists_isReciprocalSurgery_trefoil h
  exact ⟨N, inferInstance, inferInstance, inferInstance,
    isKnotFilling_of_isReciprocalSurgery hs, hH, hne⟩

/-- Value. The sign of the slope matters. The fundamental group of the filling of slope `1/1` of the
exterior of the trefoil `T(2, 3)` has a non-trivial homomorphism to the permutations of five points,
and that of the filling of slope `1/(-1)` has none. -/
theorem monoidHom_perm_of_isKnotFilling_trefoil (h : Int.gcd 2 3 = 1) {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (x : N) :
    (IsKnotFilling (Knot.TorusKnotTube.tube 2 3 h (-6)) 1 1 N →
        ∃ ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5), ψ ≠ 1) ∧
      (IsKnotFilling (Knot.TorusKnotTube.tube 2 3 h (-6)) 1 (-1) N →
        ∀ ψ : FundamentalGroup N x →* Equiv.Perm (Fin 5), ψ = 1) :=
  ⟨fun ⟨_, _, hN⟩ => hN.exists_monoidHom_perm_ne_one h x,
    fun ⟨_, _, hN⟩ => hN.monoidHom_perm_eq_one h x⟩

/-- Existence. For every knot of the 3-sphere and every pair of coprime integers `p`, `q` there
are a tubular neighbourhood of the knot and a closed 3-manifold which is the Dehn filling of
slope `p/q` of its exterior. -/
theorem exists_isKnotFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p q : ℤ)
    (hpq : IsCoprime p q) :
    ∃ (T : Knot.Tube K) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
      CompactSpace N ∧ IsKnotFilling T p q N := by
  obtain ⟨T, N, _, _, _, oN, hl, hN, h⟩ :=
    exists_isOrientedDehnSurgery_sphere_preferred_longitude K (fun _ => p) (fun _ => q)
      fun _ => hpq
  refine ⟨T, N, inferInstance, inferInstance, inferInstance, hN, ?_, oN, h⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact hl 0 _ (T.parallelLoop 0) fun s => rfl

/-- Property. The fundamental group of a Dehn filling: if `c` is a loop of the knot complement
which runs along the slope, `c t = T (2π q t, e^{2π i p t})`, then the fundamental group of
`E_K(p/q)`, at some base point, is the group of the knot modulo the normal closure of the class
of `c`. -/
theorem exists_fundamentalGroup_mulEquiv_of_isKnotFilling {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    [PathConnectedSpace K.complement] {p q : ℤ} (h : IsKnotFilling T p q N) {y : K.complement}
    (c : Path y y)
    (hc : ∀ t : unitInterval, (c t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (q * (2 * Real.pi * t), Complex.exp (p * (2 * Real.pi * t) * Complex.I))) :
    ∃ x : N, Nonempty (FundamentalGroup N x ≃* FundamentalGroup K.complement y ⧸
      Subgroup.normalClosure {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)}) := by
  obtain ⟨-, oN, h⟩ := h
  exact exists_fundamentalGroup_mulEquiv_quotient_slope h c hc

end DehnSurgery.KnotSanity
