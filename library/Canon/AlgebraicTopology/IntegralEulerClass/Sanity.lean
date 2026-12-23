/-
Tests for the Euler class of an oriented real vector bundle.
-/
import Canon.AlgebraicTopology.IntegralEulerClass
import Canon.Lemmas.FurtherTheory.EuclideanCube
import Canon.Lemmas.RelativeCohomology.BundleHomeomorph
import Canon.Lemmas.RelativeCohomology.ClopenCover
import Canon.Lemmas.RelativeCohomology.DegreeZero
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Canon.Lemmas.RelativeCohomology.SectionWithoutZeros
import Canon.Lemmas.RelativeCohomology.SphereLineBundle
import Canon.Lemmas.RelativeCohomology.SphereLineSection
import Canon.Lemmas.RelativeCohomology.ThomClassExamples
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for `Bundle.IsIntegralEulerClass`

* The generator determined by an orientation: for the standard orientation of `ℝ^n` the class with
  the value `1` on the cube `[-1, 1]^n`, which is `(-1)^(n(n+1)/2) e_n`, and no other class, in
  every rank; an orientation of a vector space determines at most one generator, whatever
  isomorphism is taken; in rank `2` the generator takes the value `1` on the square around the
  origin; in rank `1` it is `-e_1`, and `e_1` for the opposite orientation; in rank `0` it is the
  unit class.  In every rank `n + 1 > 0`, the generator determined by the opposite orientation is
  the opposite of the generator.
* At most one class is the Euler class.  When `u` is a Thom class and the only one, the Euler
  class is the pull-back of `u` along the zero section, and no other class.  Orientations
  without a Thom class have no Euler class.  A bundle with a section without zeros has Euler
  class zero.
* Naturality: when a bundle and its pull-back along a map of the bases, with the same
  orientations of the fibres, both have an Euler class, the Euler class of the pull-back is the
  pull-back of the Euler class, `e(g^* ξ) = g^* e(ξ)`.
* Reversing the orientations of the fibres changes the sign of the Thom class and of the Euler
  class, in every rank `n + 1 > 0`.  In odd rank, `e(ξ) + e(ξ) = 0`.
* The trivial bundle with fibre `ℝ^n`, in every rank: the pull-back of the generator of the
  standard orientation along the fibre coordinate is a Thom class; over a point it is the only
  one, and for `n > 0` the Euler class is zero, and zero only; the source's description of the
  Thom class and of the Euler class.
* The trivial line bundle over a path-connected base, with the standard orientations: the step
  class of the fibre coordinate is the only Thom class, it is not zero, and the Euler class is
  zero, and zero only; with the opposite orientations the Thom class is the opposite of the step
  class and the Euler class is zero again; with orientations that do not fit together there is no
  Thom class and no Euler class.
* The bundle of rank `0` over a path-connected base: the Euler class is the unit class, which is
  not zero; the zero class is not the Euler class.  Over every base the unit class is the only
  Thom class and the Euler class.
* Two lines: a class that restricts to zero on one fibre is not a Thom class, also when it
  restricts to the generator on the other fibre; with the standard orientations the step class of
  the fibre coordinate is the only Thom class, and the Euler class is zero, and zero only.
* **The sign in even rank.** The Euler class of the tautological complex line bundle over the
  Riemann sphere, with the complex orientations, takes the value `-1` on every cycle that covers
  `0` once counterclockwise, and there are such cycles.
* The tautological complex line bundle over the Riemann sphere, with the complex orientations of
  its fibres, is a plane bundle with an Euler class `e` of order other than one and two: it has
  exactly one Thom class, `e + e ≠ 0`, the Euler class is not `-e`, and `-e` is the Euler class
  for the conjugate orientations.
-/

namespace Bundle

universe v

open AlgebraicTopology AlgebraicTopology.relativeCohomology

section Generator

/-- **The standard orientation.**  The class `(-1)^(n(n+1)/2) e_n` is a generator determined by the
standard orientation of `ℝ^n`. -/
theorem isIntegralEulerClass_isOrientationGenerator_euclideanGenerator (n : ℕ) :
    IsOrientationGenerator n (Pi.basisFun ℝ (Fin n)).orientation
      ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n) :=
  ⟨ContinuousLinearEquiv.refl ℝ (Fin n → ℝ),
    congrFun (congrArg DFunLike.coe (Orientation.map_refl (Fin n))) _,
    (LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ _ n fun _ hx => hx) _).symm⟩

/-- **Every rank.**  The generator of `H^n(ℝ^n, ℝ^n ∖ 0; ℤ)` determined by the standard
orientation is `(-1)^(n(n+1)/2) e_n`, and no other class: a linear isomorphism of `ℝ^n` that
preserves the orientation has positive determinant, and the matrices of positive determinant form a
path-connected set, so it is homotopic to the identity through maps of the pair. -/
theorem isIntegralEulerClass_isOrientationGenerator_iff (n : ℕ)
    (c : relativeCohomology ℤ (Fin n → ℝ) ℤ ({0}ᶜ : Set (Fin n → ℝ)) n) :
    IsOrientationGenerator n (Pi.basisFun ℝ (Fin n)).orientation c ↔
      c = (-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact map_eq_self_of_map_orientation_eq ℤ ℤ n n φ _ hφ _
  · rintro rfl
    exact isIntegralEulerClass_isOrientationGenerator_euclideanGenerator n

/-- **The value on the cube.**  In every rank the generator determined by the standard orientation
of `ℝ^n` is the class of `H^n(ℝ^n, ℝ^n ∖ 0; ℤ)` with the value `1` on the cube `[-1, 1]^n` with its
usual orientation, and no other class. -/
theorem isIntegralEulerClass_isOrientationGenerator_iff_cube (n : ℕ)
    (c : relativeCohomology ℤ (Fin n → ℝ) ℤ ({0}ᶜ : Set (Fin n → ℝ)) n) :
    IsOrientationGenerator n (Pi.basisFun ℝ (Fin n)).orientation c ↔
      evalChain ℤ ℤ (FurtherTheory.cubeChain (ContinuousMap.id (Fin n → ℝ)))
        (FurtherTheory.singularChainBoundary_cubeChain_id_mem n) c = 1 := by
  have hs : (-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ (n * (n + 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [isIntegralEulerClass_isOrientationGenerator_iff]
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_euclideanGenerator ℤ n c
  rw [map_smul, FurtherTheory.evalChain_euclideanGenerator_cubeChain, smul_eq_mul]
  constructor
  · intro h
    rw [(existsUnique_eq_smul_euclideanGenerator ℤ n _).unique rfl h, hs]
  · intro h
    have hr := congrArg (· * (-1 : ℤ) ^ (n * (n + 1) / 2)) h
    simp only [mul_assoc, hs, mul_one, one_mul] at hr
    rw [hr]

/-- **Rank one.**  The generator of `H^1(ℝ^1, ℝ^1 ∖ 0; ℤ)` determined by the standard orientation
is `-e_1`, which takes the value `1` on the paths from negative to positive numbers, and no other
class. -/
theorem isIntegralEulerClass_isOrientationGenerator_one_iff
    (c : relativeCohomology ℤ (Fin 1 → ℝ) ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    IsOrientationGenerator 1 (Pi.basisFun ℝ (Fin 1)).orientation c ↔
      c = -euclideanGenerator ℤ 1 := by
  rw [isIntegralEulerClass_isOrientationGenerator_iff, show 1 * (1 + 1) / 2 = 1 from rfl, pow_one,
    neg_one_smul]

/-- **Rank zero.**  The generator of `H^0(ℝ^0; ℤ)` determined by the standard orientation is the
unit class `e_0`, and no other class. -/
theorem isIntegralEulerClass_isOrientationGenerator_zero_iff
    (c : relativeCohomology ℤ (Fin 0 → ℝ) ℤ ({0}ᶜ : Set (Fin 0 → ℝ)) 0) :
    IsOrientationGenerator 0 (Pi.basisFun ℝ (Fin 0)).orientation c ↔
      c = euclideanGenerator ℤ 0 := by
  rw [isIntegralEulerClass_isOrientationGenerator_iff, zero_mul, Nat.zero_div, pow_zero, one_smul]

/-- **The generator does not depend on the isomorphism.**  An orientation of a real vector
space `V` determines at most one generator of `H^n(V, V ∖ 0; ℤ)`, in every rank: two linear
isomorphisms `V → ℝ^n` that carry the orientation to the standard one pull every class back to the
same class. -/
theorem isIntegralEulerClass_isOrientationGenerator_unique {V : Type} [AddCommMonoid V]
    [Module ℝ V] [TopologicalSpace V] (n : ℕ) (o : Orientation ℝ V (Fin n))
    {c c' : relativeCohomology ℤ V ℤ ({0}ᶜ : Set V) n} (h : IsOrientationGenerator n o c)
    (h' : IsOrientationGenerator n o c') : c = c' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  exact map_eq_map_of_map_orientation_eq ℤ ℤ n n φ ψ o (hφ.trans hψ.symm) _

/-- **Rank two.**  The generator determined by the standard orientation of `ℝ^2` takes the
value `1` on the square with vertices `(±1, ±1)`: the chain of the affine triangle with the
vertices `(-1, -1)`, `(1, -1)`, `(1, 1)` minus the affine triangle with the vertices `(-1, -1)`,
`(-1, 1)`, `(1, 1)`, whose boundary runs counterclockwise around the origin. -/
theorem isIntegralEulerClass_isOrientationGenerator_two_square
    {c : relativeCohomology ℤ (Fin (1 + 1) → ℝ) ℤ ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) (1 + 1)}
    (h : IsOrientationGenerator (1 + 1) (Pi.basisFun ℝ (Fin (1 + 1))).orientation c) :
    evalChain ℤ ℤ
      (Finsupp.single (SingularSimplex.tri planeToEuclidean (-1, -1) (1, -1) (1, 1)) 1 -
        Finsupp.single (SingularSimplex.tri planeToEuclidean (-1, -1) (-1, 1) (1, 1)) 1)
      singularChainBoundary_squareChain_planeToEuclidean_mem c = 1 := by
  rw [(isIntegralEulerClass_isOrientationGenerator_iff (1 + 1) c).1 h, map_smul]
  exact (congrArg _ (evalChain_euclideanGenerator_two ℤ)).trans (by norm_num)

/-- **The opposite orientation gives the opposite generator**, in every rank `n + 1 > 0`.  A
class is the generator determined by the opposite of an orientation `o` of `V` exactly when its
opposite is the generator determined by `o`: the reflection of `ℝ^(n+1)` in the last coordinate
reverses the orientations and pulls `e_(n+1)` back to `-e_(n+1)`. -/
theorem isIntegralEulerClass_isOrientationGenerator_neg_iff {V : Type} [AddCommMonoid V]
    [Module ℝ V] [TopologicalSpace V] (n : ℕ) (o : Orientation ℝ V (Fin (n + 1)))
    (c : relativeCohomology ℤ V ℤ ({0}ᶜ : Set V) (n + 1)) :
    IsOrientationGenerator (n + 1) (-o) c ↔ IsOrientationGenerator (n + 1) o (-c) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨φ.trans (reflectLast n), ?_, ?_⟩
    · rw [map_trans_reflectLast_orientation, ← Orientation.map_neg', hφ]
    · rw [map_smul, map_smul, map_trans_reflectLast_euclideanGenerator, smul_neg]
  · rintro ⟨φ, hφ, hc⟩
    refine ⟨φ.trans (reflectLast n), ?_, ?_⟩
    · rw [map_trans_reflectLast_orientation, Orientation.map_neg', hφ]
      exact neg_neg (Pi.basisFun ℝ (Fin (n + 1))).orientation
    · rw [map_smul, map_trans_reflectLast_euclideanGenerator, smul_neg, ← map_smul, ← hc, neg_neg]

/-- **The opposite orientation in rank one.**  The generator of `H^1(ℝ^1, ℝ^1 ∖ 0; ℤ)` determined
by the opposite of the standard orientation is `e_1`, and no other class. -/
theorem isIntegralEulerClass_isOrientationGenerator_one_neg_iff
    (c : relativeCohomology ℤ (Fin 1 → ℝ) ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    IsOrientationGenerator 1 (-(Pi.basisFun ℝ (Fin 1)).orientation) c ↔
      c = euclideanGenerator ℤ 1 := by
  rw [isIntegralEulerClass_isOrientationGenerator_neg_iff,
    isIntegralEulerClass_isOrientationGenerator_one_iff, neg_inj]

end Generator

section General

variable {B : Type} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin n))

/-- **At most one class.**  Two classes that are the Euler class of a bundle with given
orientations are equal: the projection induces an injective map in cohomology. -/
theorem isIntegralEulerClass_unique {e e' : relativeCohomology ℤ B ℤ ∅ n}
    (h : IsIntegralEulerClass n F E o e) (h' : IsIntegralEulerClass n F E o e') : e = e' := by
  obtain ⟨u, -, huniq, he⟩ := h
  obtain ⟨u', hu', -, he'⟩ := h'
  rw [huniq u' hu'] at he'
  rw [← map_zeroSectionMap_map_projection F E ℤ n e, he, ← he',
    map_zeroSectionMap_map_projection]

/-- **The Euler class is the pull-back of the Thom class along the zero section.**  If `u` is a
Thom class of the bundle and the only one, a class is the Euler class exactly when it is
`s^* u`, for the zero section `s : B → E`. -/
theorem isIntegralEulerClass_iff_eq_map_zeroSectionMap
    {u : relativeCohomology ℤ (TotalSpace F E) ℤ (deletedSpace F E) n}
    (hu : IsIntegralThomClass n F E o u)
    (huniq : ∀ v, IsIntegralThomClass n F E o v → v = u) (e : relativeCohomology ℤ B ℤ ∅ n) :
    IsIntegralEulerClass n F E o e ↔
      e = map ℤ ℤ n (zeroSectionMap F E) (Set.mapsTo_empty _ _) u := by
  have key : map ℤ ℤ n (zeroSectionMap F E) (Set.mapsTo_empty _ _) u =
      map ℤ ℤ n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
        (map ℤ ℤ n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u) := by
    rw [map_map ℤ ℤ n _ _ _ _ _ (Set.mapsTo_empty _ _)]
    rfl
  constructor
  · rintro ⟨u', hu', -, he⟩
    rw [huniq u' hu'] at he
    rw [key, ← he, map_zeroSectionMap_map_projection]
  · rintro rfl
    refine ⟨u, hu, huniq, ?_⟩
    rw [key, map_projection_map_zeroSectionMap]

/-- **A Thom class is needed.**  Orientations of the fibres without a Thom class have no Euler
class. -/
theorem not_isIntegralEulerClass_of_not_exists (h : ¬ ∃ u, IsIntegralThomClass n F E o u)
    (e : relativeCohomology ℤ B ℤ ∅ n) : ¬ IsIntegralEulerClass n F E o e :=
  fun ⟨u, hu, _⟩ => h ⟨u, hu⟩

/-- **A bundle with a section without zeros has Euler class zero.**  If `σ` is a continuous
section of the bundle that takes no zero value, the Euler class of the bundle, for any
orientations of its fibres, is zero: the zero section is homotopic to `σ` through the sections
`t • σ`, the section `σ` factors through the deleted space, and the Thom class, a class of the
total space relative to the deleted space, restricts to zero there. -/
theorem isIntegralEulerClass_eq_zero_of_section (σ : C(B, TotalSpace F E))
    (hσ : ∀ b, (σ b).proj = b) (hσ0 : ∀ b, σ b ∈ deletedSpace F E)
    {e : relativeCohomology ℤ B ℤ ∅ n} (h : IsIntegralEulerClass n F E o e) : e = 0 := by
  obtain ⟨u, -, -, he⟩ := h
  rw [← map_zeroSectionMap_map_projection F E ℤ n e, he,
    map_zeroSectionMap_eq_map_section F E ℤ n σ hσ, map_section_map_id_eq_zero F E ℤ n σ hσ0]

end General

section Naturality

variable {B : Type} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin n))

/-- **Naturality.**  Let `g : B' → B` be a continuous map and `g^* ξ` the pull-back over `B'` of
a bundle `ξ` over `B`, with the orientations of the fibres of `ξ`.  If both bundles have an
Euler class, the Euler class of the pull-back is the pull-back of the Euler class:
`e(g^* ξ) = g^* e(ξ)`. -/
theorem isIntegralEulerClass_pullback {B' : Type} [TopologicalSpace B'] (g : C(B', B))
    {e : relativeCohomology ℤ B ℤ ∅ n} {e' : relativeCohomology ℤ B' ℤ ∅ n}
    (h : IsIntegralEulerClass n F E o e)
    (h' : IsIntegralEulerClass n F ((g : B' → B) *ᵖ E) (fun b => o (g b)) e') :
    e' = map ℤ ℤ n g (Set.mapsTo_empty _ _) e := by
  obtain ⟨u, hu, -, he⟩ := h
  obtain ⟨u', -, huniq', he'⟩ := h'
  set L : C(TotalSpace F ((g : B' → B) *ᵖ E), TotalSpace F E) :=
    ⟨Pullback.lift g, Pullback.continuous_lift F E g⟩ with hLdef
  have hL : Set.MapsTo L (deletedSpace F ((g : B' → B) *ᵖ E)) (deletedSpace F E) :=
    fun _ hx => hx
  have hthom : IsIntegralThomClass n F ((g : B' → B) *ᵖ E) (fun b => o (g b))
      (map ℤ ℤ n L hL u) := by
    intro b
    have key := map_map ℤ ℤ n L (fiberInclusion F ((g : B' → B) *ᵖ E) b) hL
      (mapsTo_fiberInclusion F ((g : B' → B) *ᵖ E) b) u (mapsTo_fiberInclusion F E (g b))
    rw [key]
    exact hu (g b)
  have hu' : map ℤ ℤ n L hL u = u' := huniq' _ hthom
  have hπ : map ℤ ℤ n (projection F ((g : B' → B) *ᵖ E)) (Set.mapsTo_empty _ _) e' =
      map ℤ ℤ n (projection F ((g : B' → B) *ᵖ E)) (Set.mapsTo_empty _ _)
        (map ℤ ℤ n g (Set.mapsTo_empty _ _) e) := by
    have h1 : map ℤ ℤ n (projection F ((g : B' → B) *ᵖ E)) (Set.mapsTo_empty _ _)
        (map ℤ ℤ n g (Set.mapsTo_empty _ _) e) =
        map ℤ ℤ n L (Set.mapsTo_empty _ _)
          (map ℤ ℤ n (projection F E) (Set.mapsTo_empty _ _) e) :=
      (map_map ℤ ℤ n g (projection F ((g : B' → B) *ᵖ E)) (Set.mapsTo_empty _ _)
        (Set.mapsTo_empty _ _) e (Set.mapsTo_empty _ _)).trans
        (map_map ℤ ℤ n (projection F E) L (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) e
          (Set.mapsTo_empty _ _)).symm
    rw [h1, he, he', ← hu',
      map_map ℤ ℤ n L (ContinuousMap.id _) hL (Set.mapsTo_empty _ _) u (Set.mapsTo_empty _ _),
      map_map ℤ ℤ n (ContinuousMap.id _) L (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) u
        (Set.mapsTo_empty _ _)]
    rfl
  have h2 := congrArg
    (map ℤ ℤ n (zeroSectionMap F ((g : B' → B) *ᵖ E)) (Set.mapsTo_empty _ _)) hπ
  rwa [map_zeroSectionMap_map_projection, map_zeroSectionMap_map_projection] at h2

end Naturality

section Reversal

variable {B : Type} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin (n + 1)))

/-- **Reversing the orientation changes the sign of the Thom class**, in every rank
`n + 1 > 0`: a class is a Thom class for the opposite orientations of the fibres exactly when
its opposite is a Thom class for the given orientations. -/
theorem isIntegralEulerClass_isIntegralThomClass_neg_iff
    (u : relativeCohomology ℤ (TotalSpace F E) ℤ (deletedSpace F E) (n + 1)) :
    IsIntegralThomClass (n + 1) F E (fun b => -o b) u ↔
      IsIntegralThomClass (n + 1) F E o (-u) := by
  refine forall_congr' fun b => ?_
  rw [isIntegralEulerClass_isOrientationGenerator_neg_iff, map_neg]

/-- **Reversing the orientation changes the sign of the Euler class**, in every rank
`n + 1 > 0`: a class is the Euler class of the bundle with the opposite orientations of the
fibres exactly when its opposite is the Euler class of the bundle with the given orientations. -/
theorem isIntegralEulerClass_neg_iff (e : relativeCohomology ℤ B ℤ ∅ (n + 1)) :
    IsIntegralEulerClass (n + 1) F E (fun b => -o b) e ↔
      IsIntegralEulerClass (n + 1) F E o (-e) := by
  constructor
  · rintro ⟨u, hu, huniq, he⟩
    refine ⟨-u, (isIntegralEulerClass_isIntegralThomClass_neg_iff n F E o u).1 hu,
      fun v hv => ?_, ?_⟩
    · rw [← huniq (-v) ((isIntegralEulerClass_isIntegralThomClass_neg_iff n F E o (-v)).2
        (by rwa [neg_neg])), neg_neg]
    · rw [map_neg, map_neg, he]
  · rintro ⟨u, hu, huniq, he⟩
    refine ⟨-u, (isIntegralEulerClass_isIntegralThomClass_neg_iff n F E o (-u)).2
      (by rwa [neg_neg]), fun v hv => ?_, ?_⟩
    · rw [← huniq (-v) ((isIntegralEulerClass_isIntegralThomClass_neg_iff n F E o v).1 hv),
        neg_neg]
    · rw [map_neg, ← he, map_neg, neg_neg]

end Reversal

section OddRank

variable {B : Type} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] (o : ∀ b, Orientation ℝ (E b) (Fin n))

/-- **In odd rank the Euler class has order at most two**: `e(ξ) + e(ξ) = 0` for a bundle of odd
rank.  The fibrewise multiplication by `-1` reverses the orientation of every fibre, so it pulls
the Thom class `u` back to `-u`; it fixes the zero section, along which `u` pulls back to
`e(ξ)`. -/
theorem isIntegralEulerClass_add_self_eq_zero_of_odd (hn : Odd n)
    {e : relativeCohomology ℤ B ℤ ∅ n} (h : IsIntegralEulerClass n F E o e) : e + e = 0 := by
  obtain ⟨u, hu, huniq, he0⟩ := h
  have he := (isIntegralEulerClass_iff_eq_map_zeroSectionMap n F E o hu huniq e).1
    ⟨u, hu, huniq, he0⟩
  have hthom : IsIntegralThomClass n F E o
      (-map ℤ ℤ n (fiberNeg F E) (mapsTo_fiberNeg F E) u) := fun b => by
    obtain ⟨φ, hφ, hc⟩ := hu b
    have hk : Set.MapsTo ((fiberNeg F E).comp (fiberInclusion F E b)) ({0}ᶜ : Set (E b))
        (deletedSpace F E) := (mapsTo_fiberNeg F E).comp (mapsTo_fiberInclusion F E b)
    have h1 := map_map ℤ ℤ n (fiberNeg F E) (fiberInclusion F E b) (mapsTo_fiberNeg F E)
      (mapsTo_fiberInclusion F E b) u hk
    have hv : ∀ v : E b, ((fiberNeg F E).comp (fiberInclusion F E b)) v =
        fiberInclusion F E b (φ.symm (-φ v)) := fun v => by
      change (⟨b, (-1 : ℝ) • v⟩ : TotalSpace F E) = ⟨b, φ.symm (-φ v)⟩
      rw [← neg_one_smul ℝ (φ v), ← map_smul, φ.symm_apply_apply]
    have hs : (-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ (n * (n + 1) / 2) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h2 := map_eq_neg_map_of_odd ℤ hn φ (fiberInclusion F E b)
      ((fiberNeg F E).comp (fiberInclusion F E b)) (mapsTo_fiberInclusion F E b) hk hv
      ((-1 : ℤ) ^ (n * (n + 1) / 2) • u) (by rw [map_smul, hc, map_smul, smul_smul, hs, one_smul])
    refine ⟨φ, hφ, ?_⟩
    rw [map_smul, eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at h2
    rw [map_neg, h1, map_smul, h2, smul_neg, smul_smul, hs, one_smul]
  have h1 := huniq _ hthom
  have h2 := map_map ℤ ℤ n (fiberNeg F E) (zeroSectionMap F E) (mapsTo_fiberNeg F E)
    (Set.mapsTo_empty _ _) u (Set.mapsTo_empty _ _)
  have key : ∀ (f g : C(B, TotalSpace F E)) (_ : f = g)
      (hf : Set.MapsTo f (∅ : Set B) (deletedSpace F E))
      (hg : Set.MapsTo g (∅ : Set B) (deletedSpace F E)),
      map ℤ ℤ n f hf u = map ℤ ℤ n g hg u := by
    rintro f g rfl hf hg
    rfl
  rw [key _ _ (fiberNeg_comp_zeroSectionMap F E) _ (Set.mapsTo_empty _ _), ← he,
    neg_eq_iff_eq_neg.1 h1, map_neg, ← he] at h2
  exact (congrArg (· + e) h2.symm).trans (neg_add_cancel e)

end OddRank

section TrivialBundle

variable (B : Type) [TopologicalSpace B] (n : ℕ)

/-- **A Thom class of the trivial bundle of every rank.**  With the standard orientation of every
fibre, the pull-back of `(-1)^(n(n+1)/2) e_n` along the fibre coordinate `B × ℝ^n → ℝ^n` is a Thom
class of the trivial bundle with fibre `ℝ^n`. -/
theorem isIntegralEulerClass_isIntegralThomClass_trivial :
    IsIntegralThomClass n (Fin n → ℝ) (Trivial B (Fin n → ℝ))
      (fun _ => (Pi.basisFun ℝ (Fin n)).orientation)
      (map ℤ ℤ n (trivialCoordinate n B) (mapsTo_trivialCoordinate n B)
        ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n)) := fun b =>
  (isIntegralEulerClass_isOrientationGenerator_iff n _).2
    (map_fiberInclusion_map_trivialCoordinate ℤ ℤ n n B b _)

/-- **Example: the Thom class of `ℝ^n` over a point**, in every rank.  With the standard
orientation of the fibre, the pull-back of `(-1)^(n(n+1)/2) e_n` along the fibre coordinate is a
Thom class of the trivial bundle with fibre `ℝ^n` over a point, and the only one. -/
theorem isIntegralEulerClass_isIntegralThomClass_trivial_point_iff
    (u : relativeCohomology ℤ (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) ℤ
      (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) n) :
    IsIntegralThomClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) u ↔
      u = map ℤ ℤ n (trivialCoordinate n Unit) (mapsTo_trivialCoordinate n Unit)
        ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n) := by
  rw [← map_fiberInclusion_eq_iff_of_unit ℤ ℤ n n u
    ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n)]
  exact ⟨fun h => (isIntegralEulerClass_isOrientationGenerator_iff n _).1 (h ()),
    fun h _ => (isIntegralEulerClass_isOrientationGenerator_iff n _).2 h⟩

/-- **Example: the Euler class of `ℝ^n` over a point is zero**, in every rank `n > 0`.  With the
standard orientation of the fibre, the trivial bundle with fibre `ℝ^n` over a point has a Thom
class, and only one, and a constant section without zeros: the zero class is its Euler class,
and no other class. -/
theorem isIntegralEulerClass_trivial_point_iff (hn : 0 < n)
    (e : relativeCohomology ℤ Unit ℤ ∅ n) :
    IsIntegralEulerClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) e ↔ e = 0 := by
  have hzero : ∀ e' : relativeCohomology ℤ Unit ℤ ∅ n,
      IsIntegralEulerClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) e' → e' = 0 := by
    intro e' he'
    refine isIntegralEulerClass_eq_zero_of_section n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) _
      ⟨fun _ => ⟨(), fun _ => 1⟩, continuous_of_discreteTopology⟩ (fun _ => rfl) (fun _ h => ?_)
      he'
    exact one_ne_zero (congrFun h ⟨0, hn⟩)
  have hiff := isIntegralEulerClass_iff_eq_map_zeroSectionMap n (Fin n → ℝ)
    (Trivial Unit (Fin n → ℝ)) (fun _ => (Pi.basisFun ℝ (Fin n)).orientation)
    ((isIntegralEulerClass_isIntegralThomClass_trivial_point_iff n _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_trivial_point_iff n v).1 hv)
  constructor
  · exact hzero e
  · rintro rfl
    have h1 := (hiff _).2 rfl
    rwa [hzero _ h1] at h1

/-- **The source's description, for `ℝ^n` over a point**, in every rank.  With the standard
orientation of the fibre, a class `u` is a Thom class and the projection pulls a class `x` back
to `u|E` if and only if `u` is the pull-back of the generator `(-1)^(n(n+1)/2) e_n` along the fibre
coordinate and `x` is the Euler class. -/
theorem isIntegralEulerClass_trivial_point_iff_thomClass
    (u : relativeCohomology ℤ (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) ℤ
      (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) n)
    (x : relativeCohomology ℤ Unit ℤ ∅ n) :
    (IsIntegralThomClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) u ∧
      map ℤ ℤ n (projection (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) (Set.mapsTo_empty _ _) x =
        map ℤ ℤ n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u) ↔
      u = map ℤ ℤ n (trivialCoordinate n Unit) (mapsTo_trivialCoordinate n Unit)
          ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n) ∧
        IsIntegralEulerClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
          (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) x := by
  have huniq : ∀ v, IsIntegralThomClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))
      (fun _ => (Pi.basisFun ℝ (Fin n)).orientation) v →
      v = map ℤ ℤ n (trivialCoordinate n Unit) (mapsTo_trivialCoordinate n Unit)
        ((-1 : ℤ) ^ (n * (n + 1) / 2) • euclideanGenerator ℤ n) :=
    fun v hv => (isIntegralEulerClass_isIntegralThomClass_trivial_point_iff n v).1 hv
  constructor
  · rintro ⟨hu, hx⟩
    obtain rfl := huniq u hu
    exact ⟨rfl, _, hu, huniq, hx⟩
  · rintro ⟨rfl, v, hv, -, hx⟩
    rw [huniq v hv] at hx
    exact ⟨(isIntegralEulerClass_isIntegralThomClass_trivial_point_iff n _).2 rfl, hx⟩

end TrivialBundle

section TrivialLine

variable (B : Type) [TopologicalSpace B]

/-- **Example.**  For the trivial line bundle over a path-connected base with the standard
orientation of every fibre, the step class of the fibre coordinate is a Thom class, and the only
one: it takes the value `1` on the paths of a fibre from negative to positive numbers. -/
theorem isIntegralEulerClass_isIntegralThomClass_trivialLine_iff [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) u ↔ u = trivialLineClass B ℤ :=
  (forall_congr' fun _ => isIntegralEulerClass_isOrientationGenerator_one_iff _).trans
    (forall_map_fiberInclusion_eq_neg_iff B u)

/-- **Reversing the orientation changes the sign of the Thom class.**  With the opposite of the
standard orientation on every fibre, the Thom class of the trivial line bundle over a
path-connected base is the opposite of the step class of the fibre coordinate, and no other
class. -/
theorem isIntegralEulerClass_isIntegralThomClass_trivialLine_neg_iff [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
        (fun _ => -(Pi.basisFun ℝ (Fin 1)).orientation) u ↔ u = -trivialLineClass B ℤ :=
  (forall_congr' fun _ => isIntegralEulerClass_isOrientationGenerator_one_neg_iff _).trans
    (forall_map_fiberInclusion_eq_iff B u)

/-- The step class of the fibre coordinate of the trivial line bundle over a path-connected
base, its Thom class, is not zero. -/
theorem isIntegralEulerClass_trivialLineClass_ne_zero [PathConnectedSpace B] :
    trivialLineClass B ℤ ≠ 0 := fun h =>
  one_ne_zero ((smul_trivialLineClass_eq_zero_iff B 1).1 (by rw [one_smul, h]))

/-- The pull-back of the step class of the fibre coordinate along the zero section is zero. -/
theorem isIntegralEulerClass_map_zeroSectionMap_trivialLineClass :
    map ℤ ℤ 1 (zeroSectionMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (Set.mapsTo_empty _ _)
      (trivialLineClass B ℤ) = 0 := by
  have hc : Continuous ((fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0) ∘
      zeroSectionMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :=
    (continuous_trivialLineCoordinate B).comp (zeroSectionMap _ _).continuous
  have hS : ∀ b ∈ (∅ : Set B),
      ((fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0) ∘
        zeroSectionMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) b ≠ 0 :=
    fun _ hb => absurd hb (Set.notMem_empty _)
  rw [trivialLineClass, map_stepClass ℤ _ _ _ _ hc hS]
  exact stepClass_eq_zero_of_eq_empty ℤ hc hS rfl

/-- **Example: the Euler class of the trivial line bundle is zero.**  Over a path-connected
base, with the standard orientation of every fibre, the zero class is the Euler class of the
trivial line bundle, and no other class: the Thom class, the step class of the fibre coordinate,
is not zero, and its pull-back along the zero section is. -/
theorem isIntegralEulerClass_trivialLine_iff [PathConnectedSpace B]
    (e : relativeCohomology ℤ B ℤ ∅ 1) :
    IsIntegralEulerClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) e ↔ e = 0 := by
  rw [isIntegralEulerClass_iff_eq_map_zeroSectionMap 1 _ _ _
    ((isIntegralEulerClass_isIntegralThomClass_trivialLine_iff B _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_trivialLine_iff B v).1 hv),
    isIntegralEulerClass_map_zeroSectionMap_trivialLineClass]

/-- **The source's description, for the trivial line bundle.**  Over a path-connected base, with
the standard orientation of every fibre, a class `u` is a Thom class and the projection pulls a
class `x` back to `u|E` if and only if `u` is the step class of the fibre coordinate and `x` is the
Euler class. -/
theorem isIntegralEulerClass_trivialLine_iff_thomClass [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1)
    (x : relativeCohomology ℤ B ℤ ∅ 1) :
    (IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) u ∧
      map ℤ ℤ 1 (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (Set.mapsTo_empty _ _) x =
        map ℤ ℤ 1 (ContinuousMap.id _) (Set.mapsTo_empty _ _) u) ↔
      u = trivialLineClass B ℤ ∧
        IsIntegralEulerClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
          (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) x := by
  have huniq : ∀ v, IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
      (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) v → v = trivialLineClass B ℤ :=
    fun v hv => (isIntegralEulerClass_isIntegralThomClass_trivialLine_iff B v).1 hv
  constructor
  · rintro ⟨hu, hx⟩
    obtain rfl := huniq u hu
    exact ⟨rfl, _, hu, huniq, hx⟩
  · rintro ⟨rfl, v, hv, -, hx⟩
    rw [huniq v hv] at hx
    exact ⟨(isIntegralEulerClass_isIntegralThomClass_trivialLine_iff B _).2 rfl, hx⟩

/-- **The opposite orientations.**  With the opposite of the standard orientation on every fibre
of the trivial line bundle over a path-connected base, the Euler class is zero again: it is the
opposite of the pull-back of the step class of the fibre coordinate. -/
theorem isIntegralEulerClass_trivialLine_neg_iff [PathConnectedSpace B]
    (e : relativeCohomology ℤ B ℤ ∅ 1) :
    IsIntegralEulerClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
        (fun _ => -(Pi.basisFun ℝ (Fin 1)).orientation) e ↔ e = 0 := by
  rw [isIntegralEulerClass_iff_eq_map_zeroSectionMap 1 _ _ _
    ((isIntegralEulerClass_isIntegralThomClass_trivialLine_neg_iff B _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_trivialLine_neg_iff B v).1 hv),
    map_neg, isIntegralEulerClass_map_zeroSectionMap_trivialLineClass, neg_zero]

/-- **Orientations that do not fit together.**  If the fibres of the trivial line bundle over a
path-connected base carry the standard orientation over one point and its opposite over another,
there is no Thom class, and no class is the Euler class. -/
theorem not_isIntegralEulerClass_trivialLine_of_not_coherent [PathConnectedSpace B]
    (o : B → Orientation ℝ (Fin 1 → ℝ) (Fin 1)) {b₀ b₁ : B}
    (h₀ : o b₀ = (Pi.basisFun ℝ (Fin 1)).orientation)
    (h₁ : o b₁ = -(Pi.basisFun ℝ (Fin 1)).orientation) (e : relativeCohomology ℤ B ℤ ∅ 1) :
    ¬ IsIntegralEulerClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) o e := by
  refine not_isIntegralEulerClass_of_not_exists 1 _ _ o ?_ e
  rintro ⟨u, hu⟩
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_trivialLineClass B ℤ u
  have e₀ := hu b₀
  have e₁ := hu b₁
  rw [h₀] at e₀
  rw [h₁] at e₁
  have e₀' := (isIntegralEulerClass_isOrientationGenerator_one_iff _).1 e₀
  have e₁' := (isIntegralEulerClass_isOrientationGenerator_one_neg_iff _).1 e₁
  rw [map_smul, map_fiberInclusion_trivialLineClass,
    stepClass_apply_zero_eq_neg_euclideanGenerator_one, smul_neg, ← neg_smul] at e₀' e₁'
  rw [← neg_one_smul ℤ (euclideanGenerator ℤ 1), smul_euclideanGenerator_one_eq_iff] at e₀'
  rw [← one_smul ℤ (euclideanGenerator ℤ 1), smul_smul, mul_one,
    smul_euclideanGenerator_one_eq_iff] at e₁'
  omega

end TrivialLine

section RankZero

variable (B : Type) [TopologicalSpace B]

/-- For the bundle of rank `0` over a path-connected base with the standard orientation of every
fibre, the unit class is a Thom class, and the only one. -/
theorem isIntegralEulerClass_isIntegralThomClass_rankZero_iff [PathConnectedSpace B]
    (u : relativeCohomology ℤ (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) ℤ
      (deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) 0) :
    IsIntegralThomClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 0)).orientation) u ↔
      u = unitClass ℤ (deletedSpace_trivial_fin_zero B) :=
  (forall_congr' fun _ => isIntegralEulerClass_isOrientationGenerator_zero_iff _).trans
    (forall_map_fiberInclusion_eq_iff_zero B u)

/-- **The Euler class of the bundle of rank `0` is the unit class**, over a path-connected
base, and no other class. -/
theorem isIntegralEulerClass_rankZero_iff [PathConnectedSpace B]
    (e : relativeCohomology ℤ B ℤ ∅ 0) :
    IsIntegralEulerClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 0)).orientation) e ↔ e = unitClass ℤ rfl := by
  rw [isIntegralEulerClass_iff_eq_map_zeroSectionMap 0 _ _ _
    ((isIntegralEulerClass_isIntegralThomClass_rankZero_iff B _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_rankZero_iff B v).1 hv),
    map_unitClass ℤ _ _ rfl (deletedSpace_trivial_fin_zero B)]

/-- The zero class is not the Euler class of the bundle of rank `0` over a path-connected base:
the unit class is not zero. -/
theorem not_isIntegralEulerClass_rankZero_zero [PathConnectedSpace B] :
    ¬ IsIntegralEulerClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))
      (fun _ => (Pi.basisFun ℝ (Fin 0)).orientation) 0 := by
  have : Nonempty B := PathConnectedSpace.nonempty
  rw [isIntegralEulerClass_rankZero_iff, ← one_smul ℤ (unitClass ℤ rfl)]
  exact fun h => one_ne_zero ((smul_unitClass_eq_zero_iff ℤ rfl 1).1 h.symm)

/-- **Every base.**  For the bundle of rank `0` over any base, with the standard orientation of
every fibre, the unit class is a Thom class, and the only one: a class of degree `0` is
determined by its values at the points. -/
theorem isIntegralEulerClass_isIntegralThomClass_rankZero_iff_unitClass
    (u : relativeCohomology ℤ (TotalSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) ℤ
      (deletedSpace (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))) 0) :
    IsIntegralThomClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 0)).orientation) u ↔
      u = unitClass ℤ (deletedSpace_trivial_fin_zero B) :=
  (forall_congr' fun _ => isIntegralEulerClass_isOrientationGenerator_zero_iff _).trans
    (forall_map_fiberInclusion_eq_iff_unitClass B u)

/-- **The Euler class of the bundle of rank `0` is the unit class, over every base**, and no
other class: the stated value in the rank `0`, outside the source's range. -/
theorem isIntegralEulerClass_rankZero_iff_unitClass (e : relativeCohomology ℤ B ℤ ∅ 0) :
    IsIntegralEulerClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 0)).orientation) e ↔ e = unitClass ℤ rfl := by
  rw [isIntegralEulerClass_iff_eq_map_zeroSectionMap 0 _ _ _
    ((isIntegralEulerClass_isIntegralThomClass_rankZero_iff_unitClass B _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_rankZero_iff_unitClass B v).1 hv),
    map_unitClass ℤ _ _ rfl (deletedSpace_trivial_fin_zero B)]

end RankZero

section TwoLines

/-- On the first of the two lines, the class of the two lines restricts to the generator determined
by the standard orientation. -/
theorem isIntegralEulerClass_isOrientationGenerator_twoLinesClass :
    IsOrientationGenerator 1 (Pi.basisFun ℝ (Fin 1)).orientation
      (map ℤ ℤ 1 (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) false)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) false)
        (twoLinesClass ℤ)) :=
  (isIntegralEulerClass_isOrientationGenerator_one_iff _).2 (by
    rw [map_fiberInclusion_false_twoLinesClass, stepClass_apply_zero_eq_neg_euclideanGenerator_one])

/-- **One fibre is not enough.**  The class of the two lines restricts to the generator determined
by the standard orientation on the first line, and to zero on the second line: it is not a Thom
class. -/
theorem isIntegralEulerClass_not_isIntegralThomClass_twoLinesClass :
    ¬ IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))
      (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) (twoLinesClass ℤ) := by
  intro h
  have h1 := (isIntegralEulerClass_isOrientationGenerator_one_iff _).1 (h true)
  rw [map_fiberInclusion_true_twoLinesClass] at h1
  exact euclideanGenerator_one_ne_zero_int (neg_eq_zero.1 h1.symm)

/-- **Two lines.**  Over a base of two points, with the standard orientation of both lines, the step
class of the fibre coordinate is the only Thom class of the trivial line bundle: a class is
determined by its restrictions to the two lines. -/
theorem isIntegralEulerClass_isIntegralThomClass_twoLines_iff
    (u : relativeCohomology ℤ (TotalSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) ℤ
      (deletedSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) 1) :
    IsIntegralThomClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) u ↔ u = trivialLineClass Bool ℤ := by
  have key : ∀ b : Bool, map ℤ ℤ 1 (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b)
      (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b)
      (trivialLineClass Bool ℤ) = -euclideanGenerator ℤ 1 := fun b => by
    rw [map_fiberInclusion_trivialLineClass, stepClass_apply_zero_eq_neg_euclideanGenerator_one]
  constructor
  · intro hu
    exact eq_of_forall_map_fiberInclusion_eq ℤ ℤ (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) 1
      fun b => ((isIntegralEulerClass_isOrientationGenerator_one_iff _).1 (hu b)).trans (key b).symm
  · rintro rfl b
    exact (isIntegralEulerClass_isOrientationGenerator_one_iff _).2 (key b)

/-- **Example: two lines.**  Over a base of two points, with the standard orientation of both
lines, the zero class is the Euler class of the trivial line bundle, and no other class. -/
theorem isIntegralEulerClass_twoLines_iff (e : relativeCohomology ℤ Bool ℤ ∅ 1) :
    IsIntegralEulerClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))
        (fun _ => (Pi.basisFun ℝ (Fin 1)).orientation) e ↔ e = 0 := by
  rw [isIntegralEulerClass_iff_eq_map_zeroSectionMap 1 _ _ _
    ((isIntegralEulerClass_isIntegralThomClass_twoLines_iff _).2 rfl)
    (fun v hv => (isIntegralEulerClass_isIntegralThomClass_twoLines_iff v).1 hv),
    isIntegralEulerClass_map_zeroSectionMap_trivialLineClass]

end TwoLines

section SphereLine

/-- The coordinates of `ℂ` in the basis `1, i` carry the complex orientation to the standard one
of `ℝ^2`. -/
theorem isIntegralEulerClass_complex_orientation :
    Orientation.map (Fin 2) Complex.basisOneI.equivFunL.toLinearEquiv
      (Complex.basisOneI.orientation : Orientation ℝ ℂ (Fin 2)) =
      (Pi.basisFun ℝ (Fin 2)).orientation := by
  refine (Complex.basisOneI.orientation_map
    Complex.basisOneI.equivFunL.toLinearEquiv).symm.trans (congrArg Module.Basis.orientation ?_)
  refine Module.Basis.eq_of_apply_eq fun i => ?_
  ext j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.equivFunL]

/-- **A nonzero Euler class.**  The tautological complex line bundle over the Riemann sphere,
seen as a real plane bundle with the complex orientations, has a Thom class and only one.  Its
Euler class `e` pulls back along the projection to the restriction of the Thom class; `e` and
`e + e` are not zero, so the Euler class is not `-e`; and `-e` is the Euler class for the
opposite orientations, those of the conjugate bundle. -/
theorem isIntegralEulerClass_sphereLine :
    ∃ e : relativeCohomology ℤ (OnePoint ℂ) ℤ ∅ 2,
      IsIntegralEulerClass 2 ℂ sphereLine.Fiber sphereLineOrientation e ∧ e ≠ 0 ∧ e + e ≠ 0 ∧
        ¬ IsIntegralEulerClass 2 ℂ sphereLine.Fiber sphereLineOrientation (-e) ∧
        IsIntegralEulerClass 2 ℂ sphereLine.Fiber (fun b => -sphereLineOrientation b) (-e) ∧
        ∀ u, IsIntegralThomClass 2 ℂ sphereLine.Fiber sphereLineOrientation u →
          map ℤ ℤ 2 (projection ℂ sphereLine.Fiber) (Set.mapsTo_empty _ _) e =
            map ℤ ℤ 2 (ContinuousMap.id _) (Set.mapsTo_empty _ _) u := by
  let φ : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL
  let g : relativeCohomology ℤ (Fin 2 → ℝ) ℤ ({0}ᶜ : Set (Fin 2 → ℝ)) 2 :=
    (-1 : ℤ) ^ (2 * (2 + 1) / 2) • euclideanGenerator ℤ 2
  let c : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2 :=
    map ℤ ℤ 2 (⟨φ, φ.continuous⟩ : C(ℂ, Fin 2 → ℝ)) φ.mapsTo_compl_zero g
  have hc : c + c ≠ 0 := fun h => by
    have hback : map ℤ ℤ 2 (⟨φ.symm, φ.symm.continuous⟩ : C(Fin 2 → ℝ, ℂ))
        φ.symm.mapsTo_compl_zero c = g :=
      AlgebraicTopology.relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 2
        (⟨φ, φ.continuous⟩ : C(ℂ, Fin 2 → ℝ)) (⟨φ.symm, φ.symm.continuous⟩ : C(Fin 2 → ℝ, ℂ))
        φ.mapsTo_compl_zero φ.symm.mapsTo_compl_zero
        (ContinuousMap.ext fun v => φ.apply_symm_apply v) _
    have h' := congrArg (map ℤ ℤ 2 (⟨φ.symm, φ.symm.continuous⟩ : C(Fin 2 → ℝ, ℂ))
      φ.symm.mapsTo_compl_zero) h
    rw [map_add, map_zero, hback] at h'
    have h2 := congrArg (evalChain ℤ ℤ (squareChain planeToEuclidean)
      singularChainBoundary_squareChain_planeToEuclidean_mem) h'
    rw [map_add, map_zero, map_smul, evalChain_euclideanGenerator_two ℤ] at h2
    norm_num at h2
  obtain ⟨u, hu, huniq, hne⟩ := sphereLine_thomClass c
  have hthom : IsIntegralThomClass 2 ℂ sphereLine.Fiber sphereLineOrientation u := fun b =>
    ⟨φ, isIntegralEulerClass_complex_orientation, hu b⟩
  have huniq' : ∀ v, IsIntegralThomClass 2 ℂ sphereLine.Fiber sphereLineOrientation v → v = u :=
    fun v hv => huniq v (isIntegralEulerClass_isOrientationGenerator_unique 2
      (Complex.basisOneI.orientation : Orientation ℝ ℂ (Fin 2)) (hv _)
      ⟨φ, isIntegralEulerClass_complex_orientation, rfl⟩)
  obtain ⟨e, rfl⟩ : ∃ e, e = map ℤ ℤ 2 (zeroSectionMap ℂ sphereLine.Fiber)
      (Set.mapsTo_empty _ _) u := ⟨_, rfl⟩
  have he := (isIntegralEulerClass_iff_eq_map_zeroSectionMap 2 ℂ sphereLine.Fiber
    sphereLineOrientation hthom huniq' _).2 rfl
  obtain ⟨w, hw, -, hwe⟩ := id he
  rw [huniq' w hw] at hwe
  refine ⟨_, he, ?_, ?_, ?_, ?_, fun v hv => by rw [huniq' v hv]; exact hwe⟩
  · intro h0
    rw [h0, map_zero] at hwe
    exact hne hc (by rw [map_add, ← hwe, add_zero])
  · intro h0
    exact hne hc (by rw [map_add, ← hwe, ← map_add, h0, map_zero])
  · intro hneg
    refine hne hc ?_
    have h0 := isIntegralEulerClass_unique 2 ℂ sphereLine.Fiber sphereLineOrientation he hneg
    rw [map_add, ← hwe, ← map_add, add_eq_zero_iff_eq_neg.2 h0, map_zero]
  · exact (isIntegralEulerClass_neg_iff 1 ℂ sphereLine.Fiber sphereLineOrientation _).2
      (by rwa [neg_neg])

/-- **The sign in even rank: the Euler number of the tautological bundle is `-1`.**  The Euler
class of the tautological line bundle over the Riemann sphere, with the complex orientations of
its fibres, takes the value `-1` on every cycle which near `0` is the square around `0` run
counterclockwise: the fundamental cycles of the sphere for its complex orientation. -/
theorem isIntegralEulerClass_sphereLine_evalChain {e : relativeCohomology ℤ (OnePoint ℂ) ℤ ∅ 2}
    (he : IsIntegralEulerClass 2 ℂ sphereLine.Fiber sphereLineOrientation e)
    {z : singularChain (OnePoint ℂ) 2} (hz : singularChainBoundary (OnePoint ℂ) 2 z = 0)
    (h : HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z) :
    evalChain ℤ ℤ z (by rw [hz]; exact Submodule.zero_mem _) e = -1 := by
  obtain ⟨u, hu, huniq, -⟩ := id he
  let φ : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL
  let g : relativeCohomology ℤ (Fin 2 → ℝ) ℤ ({0}ᶜ : Set (Fin 2 → ℝ)) 2 :=
    (-1 : ℤ) ^ (2 * (2 + 1) / 2) • euclideanGenerator ℤ 2
  let c : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2 :=
    map ℤ ℤ 2 (⟨φ, φ.continuous⟩ : C(ℂ, Fin 2 → ℝ)) φ.mapsTo_compl_zero g
  let conj : C(ℂ, ℂ) := ⟨starRingEnd ℂ, Complex.continuous_conj⟩
  have hconj : Set.MapsTo conj ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := fun _ hx h0 =>
    hx ((map_eq_zero (starRingEnd ℂ)).1 h0)
  let i₀ : C(ℂ, TotalSpace ℂ sphereLine.Fiber) :=
    fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ)
  have hi₀ : Set.MapsTo i₀ ({0}ᶜ : Set ℂ) (deletedSpace ℂ sphereLine.Fiber) :=
    mapsTo_fiberInclusion ℂ sphereLine.Fiber _
  have hu0 : map ℤ ℤ 2 i₀ hi₀ u = c :=
    isIntegralEulerClass_isOrientationGenerator_unique 2
      (Complex.basisOneI.orientation : Orientation ℝ ℂ (Fin 2)) (hu _)
      ⟨φ, isIntegralEulerClass_complex_orientation, rfl⟩
  -- along the section the Thom class is the opposite of the generator near `0`
  have hloc : map ℤ ℤ 2 sphereFinite mapsTo_sphereFinite
      (map ℤ ℤ 2 sphereSection mapsTo_sphereSection u) = -c := by
    have hm : Set.MapsTo (sphereSection.comp sphereFinite) ({0}ᶜ : Set ℂ)
        (deletedSpace ℂ sphereLine.Fiber) := mapsTo_sphereSection.comp mapsTo_sphereFinite
    have hf : Set.MapsTo (i₀.comp conj) ({0}ᶜ : Set ℂ) (deletedSpace ℂ sphereLine.Fiber) :=
      hi₀.comp hconj
    have hq : ∀ (t : unitInterval) (x : ℂ),
        ((1 + (1 - (t : ℝ)) * Complex.normSq x : ℝ) : ℂ) ≠ 0 := fun t x =>
      Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (sub_nonneg.2 t.2.2) (Complex.normSq_nonneg x))).ne'
    let H : C(unitInterval × ℂ, TotalSpace ℂ sphereLine.Fiber) :=
      sphereLineChartZero.comp ⟨fun p => (((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2,
          (starRingEnd ℂ) p.2 / ((1 + (1 - (p.1 : ℝ)) * Complex.normSq p.2 : ℝ) : ℂ)),
        (((Complex.continuous_ofReal.comp (continuous_const.sub
            (continuous_subtype_val.comp continuous_fst))).mul continuous_snd).prodMk
          ((Complex.continuous_conj.comp continuous_snd).div
            (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_const.sub
              (continuous_subtype_val.comp continuous_fst)).mul
                (Complex.continuous_normSq.comp continuous_snd))))
            fun p => hq p.1 p.2))⟩
    have e1 := map_eq_of_homotopy ℤ ℤ 2 (f := sphereSection.comp sphereFinite)
      (g := i₀.comp conj) hm hf H
      (fun x => by
        change sphereLineChartZero (((1 - (0 : ℝ) : ℝ) : ℂ) * x, _ /
            ((1 + (1 - (0 : ℝ)) * Complex.normSq x : ℝ) : ℂ)) =
          sphereLineChartZero (x, _)
        rw [sub_zero, Complex.ofReal_one, one_mul, one_mul])
      (fun x => by
        change sphereLineChartZero (((1 - (1 : ℝ) : ℝ) : ℂ) * x, _ /
            ((1 + (1 - (1 : ℝ)) * Complex.normSq x : ℝ) : ℂ)) = _
        rw [sub_self, Complex.ofReal_zero, zero_mul, zero_mul, add_zero, Complex.ofReal_one,
          div_one, sphereLineChartZero_apply]
        rfl)
      (fun t x hx => by
        change sphereLineChartZero _ ∈ _
        rw [sphereLineChartZero_apply]
        exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hx) (hq t x))
    rw [map_map ℤ ℤ 2 _ _ _ _ u hm, e1, ← map_map ℤ ℤ 2 i₀ conj hi₀ hconj u hf]
    refine Eq.trans (congrArg _ hu0) ?_
    have hc : Set.MapsTo ((⟨φ, φ.continuous⟩ : C(ℂ, Fin 2 → ℝ)).comp conj) ({0}ᶜ : Set ℂ)
        ({0}ᶜ : Set (Fin 2 → ℝ)) := φ.mapsTo_compl_zero.comp hconj
    refine (map_map ℤ ℤ 2 _ _ _ _ g hc).trans ?_
    refine Eq.trans ?_ (((map_smul _ _ _).trans (congrArg _
      (map_trans_reflectLast_euclideanGenerator ℤ 1 φ))).trans ((smul_neg _ _).trans
        (congrArg Neg.neg (map_smul _ _ _).symm)))
    refine LinearMap.congr_fun (map_congr ℤ ℤ 2 hc (φ.trans (reflectLast 1)).mapsTo_compl_zero
      (ContinuousMap.ext fun x => ?_)) _
    change φ ((starRingEnd ℂ) x) = reflectLast 1 (φ x)
    funext i
    rw [reflectLast_apply]
    fin_cases i <;> simp [φ, Module.Basis.equivFunL, Complex.coe_basisOneI_repr]
  -- the Euler class comes from the pull-back of the Thom class along the section
  have hid : e = map ℤ ℤ 2 (ContinuousMap.id (OnePoint ℂ)) (Set.mapsTo_empty _ _)
      (map ℤ ℤ 2 sphereSection mapsTo_sphereSection u) := by
    have h1 := (isIntegralEulerClass_iff_eq_map_zeroSectionMap 2 ℂ sphereLine.Fiber
      sphereLineOrientation hu huniq e).1 he
    rw [h1, map_map ℤ ℤ 2 sphereSection _ _ _ u (Set.mapsTo_empty _ _)]
    refine Eq.trans (map_map ℤ ℤ 2 (ContinuousMap.id (TotalSpace ℂ sphereLine.Fiber))
      (zeroSectionMap ℂ sphereLine.Fiber) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) u
      (Set.mapsTo_empty _ _)).symm ?_
    rw [map_zeroSectionMap_eq_map_section ℂ sphereLine.Fiber ℤ 2 sphereSection sphereSection_proj]
    exact map_map ℤ ℤ 2 (ContinuousMap.id (TotalSpace ℂ sphereLine.Fiber)) sphereSection
      (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) u (Set.mapsTo_empty _ _)
  rw [hid, evalChain_map_id_of_homologousRel singularChainBoundary_sphereSquare_mem _ h]
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _
    (map ℤ ℤ 2 sphereSection mapsTo_sphereSection u)
  rw [← hψ, evalChain_mk, sphereSquare, ← linearCombination_singularCochainMap_squareChain ℤ]
  have hev : evalChain ℤ ℤ (squareChain planeToComplex)
      singularChainBoundary_squareChain_planeToComplex_mem c = 1 := by
    obtain ⟨χ, hχ⟩ := Submodule.Quotient.mk_surjective _ (euclideanGenerator ℤ (1 + 1))
    have h1 := evalChain_euclideanGenerator_two ℤ
    rw [← hχ, evalChain_mk] at h1
    change evalChain ℤ ℤ _ _ (map ℤ ℤ (1 + 1) _ _
      ((-1 : ℤ) ^ (2 * (2 + 1) / 2) • euclideanGenerator ℤ (1 + 1))) = 1
    rw [map_smul, map_smul, ← hχ, map_mk, evalChain_mk]
    refine Eq.trans (congrArg _ ?_) (by norm_num : (-1 : ℤ) ^ (2 * (2 + 1) / 2) • (-1 : ℤ) = 1)
    refine (linearCombination_singularCochainMap_squareChain ℤ _ _ χ.1).trans ?_
    refine Eq.trans (congrArg (fun g => Finsupp.linearCombination ℤ (χ.1) (squareChain g)) ?_) h1
    refine ContinuousMap.ext fun p => funext fun i => ?_
    fin_cases i <;>
      simp [φ, planeToComplex, planeToEuclidean, Module.Basis.equivFunL,
        Complex.coe_basisOneI_repr, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im]
  have h2 := congrArg (evalChain ℤ ℤ (squareChain planeToComplex)
    singularChainBoundary_squareChain_planeToComplex_mem) hloc
  rw [map_neg, hev, ← hψ, map_mk, evalChain_mk] at h2
  exact h2

/-- Cycles that cover `0` once counterclockwise exist, so the last test is not empty. -/
theorem isIntegralEulerClass_exists_sphere_cycle :
    ∃ z : singularChain (OnePoint ℂ) 2, singularChainBoundary (OnePoint ℂ) 2 z = 0 ∧
      HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z :=
  exists_cycle_homologousRel_sphereSquare

end SphereLine

end Bundle
