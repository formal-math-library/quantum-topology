import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Knot.TubePuncture
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.DiagonalQuotientCover
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.SingularHomology.AcyclicUnion
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Lemmas.SingularHomology.HurewiczCyclic
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.Topology.LowSpheres
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.LensSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Tests for spaces with the homology of a point or of a sphere

Examples, non-examples, computed values and first properties of
`AlgebraicTopology.HasHomologyOfPoint` and `AlgebraicTopology.HasHomologyOfSphere`.

The values in degree zero come from the path components, those in degree one from the Hurewicz
theorem, and the homology of the spheres from the Mayer–Vietoris sequence.  Complements of knots
in the `3`-sphere have the homology of the circle, and the complement of the trefoil does not
have the homotopy type of a sphere: the notion is about homology alone.  A space covered by two
homology circles that meet in a homology torus is a homology `3`-sphere as soon as its first
homology vanishes; so the lens spaces `L(p, 1)`, among them real projective `3`-space, are
rational homology spheres, though not integral ones, and a surgery on a knot of the `3`-sphere
with trivial first homology is an integral homology sphere in every degree.  The surgery with
coefficient `1` on the trefoil, a surgery description of the Poincaré homology sphere, is thus
an integral homology `3`-sphere that is not simply connected; and the complement of a point in
it has the integral homology of a point without being simply connected, let alone
contractible.  When a space with the homology of a point is covered by two open subsets, one of
which has the homology of a point, the other one has the homology of the overlap.  The last
section links `HasHomologyOfSphere ℤ 3` with `Manifold3.IsIntegralHomologySphere`, the form of
the notion for closed `3`-manifolds that asks for a trivial first homology group.
-/

namespace AlgebraicTopology

universe u v

open CategoryTheory TensorProduct

section Helper

variable (R : Type v) [CommRing R]

/-- The helper `singularHomology` is Mathlib's singular homology functor with coefficients in
the module `R`, evaluated at the space. -/
theorem singularHomology_eq (n : ℕ) (X : Type u) [TopologicalSpace X] :
    singularHomology R n X =
      ((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X) :=
  rfl

/-- Value: `H_0(X; R) ≅ R` for a path-connected space. -/
theorem singularHomology_zero_of_pathConnectedSpace (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : Nonempty (singularHomology R 0 X ≃ₗ[R] R) :=
  ⟨(singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of R (ULift.{u} R)) X).trans
    ULift.moduleEquiv⟩

/-- Value: `H_n(X; R) = 0` for a contractible space and `n > 0`. -/
theorem subsingleton_singularHomology_of_contractible {n : ℕ} (hn : n ≠ 0) (X : Type u)
    [TopologicalSpace X] [ContractibleSpace X] : Subsingleton (singularHomology R n X) :=
  subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of R (ULift.{u} R)) hn X

/-- Value: `H_0(X; R)` is free on the set of points of a totally disconnected space `X`. -/
theorem singularHomology_zero_of_totallyDisconnectedSpace (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : Nonempty (singularHomology R 0 X ≃ₗ[R] (X →₀ R)) :=
  ⟨(singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of R (ULift.{u} R)) X).trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)⟩

/-- Property: an isomorphism between the zeroth homology modules of two spaces, over a
nontrivial ring, forces a bijection between their sets of path components. -/
theorem nonempty_zerothHomotopy_equiv [Nontrivial R] {X : Type u} [TopologicalSpace X]
    {Y : Type} [TopologicalSpace Y] (e : singularHomology R 0 X ≃ₗ[R] singularHomology R 0 Y) :
    Nonempty (ZerothHomotopy X ≃ ZerothHomotopy Y) :=
  nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    (A := ModuleCat.of R (ULift.{u} R)) (B := ModuleCat.of R (ULift.{0} R))
    ULift.moduleEquiv ULift.moduleEquiv e

/-- Value (Hurewicz): for a path-connected space, `H_1(X; R) ≅ R ⊗ π₁(X, x)ᵃᵇ`. -/
theorem singularHomology_one_of_pathConnectedSpace {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    Nonempty (singularHomology R 1 X ≃ₗ[R]
      R ⊗[ℤ] Additive (Abelianization (FundamentalGroup X x))) :=
  ⟨(Hurewicz.hurewiczIso X (A₀ := ModuleCat.of R (ULift.{u} R)) ULift.moduleEquiv
    x).toLinearEquiv.symm⟩

/-- Value (Hurewicz): for a path-connected space, `H_1(X; ℤ)` vanishes exactly when the
abelianised fundamental group does. -/
theorem subsingleton_singularHomology_one_iff {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    Subsingleton (singularHomology ℤ 1 X) ↔
      Subsingleton (Abelianization (FundamentalGroup X x)) := by
  obtain ⟨e⟩ := singularHomology_one_of_pathConnectedSpace ℤ x
  exact ((e.trans (TensorProduct.lid ℤ _)).toEquiv.trans Additive.toMul).subsingleton_congr

/-- Value: `H_1(X; R) = 0` for a simply connected space. -/
theorem subsingleton_singularHomology_one_of_simplyConnectedSpace (X : Type u)
    [TopologicalSpace X] [SimplyConnectedSpace X] : Subsingleton (singularHomology R 1 X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := singularHomology_one_of_pathConnectedSpace R x
  have := FundamentalGroup.subsingleton_abelianization_of_simplyConnectedSpace x
  have : Subsingleton (Additive (Abelianization (FundamentalGroup X x))) :=
    Additive.toMul.subsingleton
  exact e.toEquiv.subsingleton

/-- Value: `H_1(S^d; R) = 0` for `d ≥ 2`. -/
theorem subsingleton_singularHomology_one_sphere {d : ℕ} (hd : 2 ≤ d) :
    Subsingleton
      (singularHomology R 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  have := EuclideanSpace.simplyConnectedSpace_sphere hd
  subsingleton_singularHomology_one_of_simplyConnectedSpace R _

/-- Value: `H_1(S^1; R) ≅ R` for the unit circle of the complex plane. -/
theorem singularHomology_one_circle : Nonempty (singularHomology R 1 Circle ≃ₗ[R] R) := by
  obtain ⟨e⟩ := singularHomology_one_of_pathConnectedSpace R (1 : Circle)
  have e₁ : Additive (Abelianization (FundamentalGroup Circle 1)) ≃+ ℤ :=
    (MulEquiv.toAdditive ((Circle.fundamentalGroupEquiv 1).abelianizationCongr.trans
      (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm)).trans
      (AddEquiv.additiveMultiplicative ℤ)
  exact ⟨(e.trans (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
    e₁.toIntLinearEquiv)).trans (TensorProduct.AlgebraTensorModule.rid ℤ R R)⟩

/-- Value: `H_1(S^1; R) ≅ R` for the unit sphere of the Euclidean plane. -/
theorem singularHomology_one_sphere_one :
    Nonempty (singularHomology R 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
      ≃ₗ[R] R) := by
  obtain ⟨e⟩ := singularHomology_one_circle R
  exact ⟨(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 1
    Circle.homeomorphSphere).symm.trans e⟩

/-- Value: `H_d(S^d; R) ≅ R` for `d ≥ 1`. -/
theorem singularHomology_sphere_self {d : ℕ} (hd : d ≠ 0) :
    Nonempty (singularHomology R d (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      ≃ₗ[R] R) :=
  (nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of R (ULift.{0} R)) hd).map
    fun e => e.trans ULift.moduleEquiv

/-- Value: `H_0(S^d; R) ≅ R` for `d ≥ 1`. -/
theorem singularHomology_zero_sphere {d : ℕ} (hd : d ≠ 0) :
    Nonempty (singularHomology R 0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      ≃ₗ[R] R) :=
  (nonempty_singularHomology_zero_sphere_linearEquiv (ModuleCat.of R (ULift.{0} R)) hd).map
    fun e => e.trans ULift.moduleEquiv

/-- Value: `H_k(S^d; R) = 0` for `k` other than `0` and `d`. -/
theorem singularHomology_sphere_of_ne {k d : ℕ} (hk : k ≠ 0) (hkd : k ≠ d) :
    Subsingleton
      (singularHomology R k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  subsingleton_singularHomology_sphere hk hkd

end Helper

section Point

variable (R : Type v) [CommRing R]

/-- Value: a space has the homology of a point exactly when `H_0 ≅ R` and `H_n = 0` for
`n > 0`. -/
theorem hasHomologyOfPoint_iff (X : Type u) [TopologicalSpace X] :
    HasHomologyOfPoint R X ↔
      Nonempty (singularHomology R 0 X ≃ₗ[R] R) ∧
        ∀ n : ℕ, n ≠ 0 → Subsingleton (singularHomology R n X) := by
  obtain ⟨e₀⟩ := singularHomology_zero_of_pathConnectedSpace R Unit
  constructor
  · intro h
    refine ⟨⟨(h 0).some.trans e₀⟩, fun n hn => ?_⟩
    have := subsingleton_singularHomology_of_contractible R hn Unit
    exact (h n).some.toEquiv.subsingleton
  · rintro ⟨⟨e⟩, h⟩ n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨e.trans e₀.symm⟩
    · have := h n hn
      have := subsingleton_singularHomology_of_contractible R hn Unit
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Example: every contractible space has the homology of a point. -/
theorem hasHomologyOfPoint_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : HasHomologyOfPoint R X :=
  (hasHomologyOfPoint_iff R X).2 ⟨singularHomology_zero_of_pathConnectedSpace R X,
    fun _ hn => subsingleton_singularHomology_of_contractible R hn X⟩

/-- Example: the closed unit ball of Euclidean `n`-space, the model homology `n`-ball. -/
theorem hasHomologyOfPoint_closedBall (n : ℕ) :
    HasHomologyOfPoint R (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  haveI := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    (Metric.nonempty_closedBall.2 zero_le_one)
  hasHomologyOfPoint_of_contractibleSpace R _

/-- The notion of the source: a space has the homology of a point exactly when it has the
homology of the closed `d`-ball, degree by degree; an integral homology `4`-ball is a compact
`4`-manifold with `H_n(X; ℤ) ≅ H_n(D^4; ℤ)` for all `n`. -/
theorem hasHomologyOfPoint_iff_closedBall (d : ℕ) (X : Type u) [TopologicalSpace X] :
    HasHomologyOfPoint R X ↔ ∀ n : ℕ, Nonempty (singularHomology R n X ≃ₗ[R]
      singularHomology R n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  ⟨fun h n => ⟨(h n).some.trans (hasHomologyOfPoint_closedBall R d n).some.symm⟩,
    fun h n => ⟨(h n).some.trans (hasHomologyOfPoint_closedBall R d n).some⟩⟩

/-- Example: Euclidean space itself. -/
theorem hasHomologyOfPoint_euclideanSpace (n : ℕ) :
    HasHomologyOfPoint R (EuclideanSpace ℝ (Fin n)) :=
  hasHomologyOfPoint_of_contractibleSpace R _

/-- Property: the condition is invariant under homotopy equivalence. -/
theorem HasHomologyOfPoint.of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (h : HasHomologyOfPoint R X) :
    HasHomologyOfPoint R Y := fun n =>
  ⟨(singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R (ULift.{u} R)) n e).symm.trans
    (h n).some⟩

/-- Property: the condition is invariant under homeomorphism. -/
theorem hasHomologyOfPoint_congr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasHomologyOfPoint R X ↔ HasHomologyOfPoint R Y :=
  ⟨HasHomologyOfPoint.of_homotopyEquiv R e.toHomotopyEquiv,
    HasHomologyOfPoint.of_homotopyEquiv R e.symm.toHomotopyEquiv⟩

/-- Property: over a nontrivial ring, a space with the homology of a point is path-connected;
in particular it is not empty. -/
theorem HasHomologyOfPoint.pathConnectedSpace [Nontrivial R] {X : Type u} [TopologicalSpace X]
    (h : HasHomologyOfPoint R X) : PathConnectedSpace X := by
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv R (h 0).some
  have hu := pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace Unit)
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩

/-- Non-example: the empty space. -/
theorem not_hasHomologyOfPoint_empty [Nontrivial R] : ¬ HasHomologyOfPoint R Empty := fun h =>
  (HasHomologyOfPoint.pathConnectedSpace R h).nonempty.elim Empty.elim

/-- Non-example: the discrete two-point space. -/
theorem not_hasHomologyOfPoint_bool [Nontrivial R] : ¬ HasHomologyOfPoint R Bool := fun h => by
  have := HasHomologyOfPoint.pathConnectedSpace R h
  exact Bool.false_ne_true ((isPreconnected_univ (α := Bool)).subsingleton
    (Set.mem_univ false) (Set.mem_univ true))

/-- Non-example: a disjoint union of two non-empty spaces, such as two closed balls. -/
theorem not_hasHomologyOfPoint_sum [Nontrivial R] (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] [Nonempty Y] : ¬ HasHomologyOfPoint R (X ⊕ Y) := fun h => by
  have := HasHomologyOfPoint.pathConnectedSpace R h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hcl : IsClopen (Set.range (Sum.inl : X → X ⊕ Y)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have huniv := (isClopen_iff.1 hcl).resolve_left (Set.range_nonempty _).ne_empty
  have : Sum.inr y ∈ Set.range (Sum.inl : X → X ⊕ Y) := huniv ▸ Set.mem_univ _
  obtain ⟨x', hx'⟩ := this
  exact Sum.inl_ne_inr hx'

/-- Property: the fundamental group of a space with the integral homology of a point is
perfect, that is, its abelianisation is trivial. -/
theorem HasHomologyOfPoint.subsingleton_abelianization {X : Type u} [TopologicalSpace X]
    (h : HasHomologyOfPoint ℤ X) (x : X) :
    Subsingleton (Abelianization (FundamentalGroup X x)) := by
  have := HasHomologyOfPoint.pathConnectedSpace ℤ h
  exact (subsingleton_singularHomology_one_iff x).1
    (((hasHomologyOfPoint_iff ℤ X).1 h).2 1 one_ne_zero)

/-- Non-example: the circle, a connected space with `H_1 ≅ R ≠ 0`. -/
theorem not_hasHomologyOfPoint_circle [Nontrivial R] : ¬ HasHomologyOfPoint R Circle :=
  fun h => by
  obtain ⟨e⟩ := singularHomology_one_circle R
  have := ((hasHomologyOfPoint_iff R Circle).1 h).2 1 one_ne_zero
  exact zero_ne_one (α := R) (e.symm.injective (Subsingleton.elim _ _))

/-- Degenerate case: over the zero ring every space has the homology of a point, which is why
the properties above ask for a nontrivial ring. -/
theorem hasHomologyOfPoint_of_subsingleton [Subsingleton R] (X : Type u) [TopologicalSpace X] :
    HasHomologyOfPoint R X := fun n =>
  haveI : Subsingleton (singularHomology R n X) := Module.subsingleton R _
  haveI : Subsingleton (singularHomology R n Unit) := Module.subsingleton R _
  ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Example: the complement of an embedded arc in the `n`-sphere has the homology of a point.
The arc is the image of an injective path; no tameness is assumed. -/
theorem hasHomologyOfPoint_arcCompl {n : ℕ}
    (γ : C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hγ : Function.Injective γ) : HasHomologyOfPoint R ↥(Set.range γ)ᶜ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact hasHomologyOfPoint_of_subsingleton R _
  · have : Nontrivial (ModuleCat.of R (ULift.{0} R)) := inferInstanceAs (Nontrivial (ULift.{0} R))
    have h := SingularHomology.isAcyclic_compl_range_arc_of_homeomorph_sphere
      (ModuleCat.of R (ULift.{0} R)) (Homeomorph.refl _) γ hγ
    have := h.pathConnectedSpace
    exact (hasHomologyOfPoint_iff R _).2 ⟨singularHomology_zero_of_pathConnectedSpace R _,
      fun i hi => ModuleCat.subsingleton_of_isZero (h.2 i hi)⟩

end Point

section Sphere

variable (R : Type v) [CommRing R]

/-- Example: the standard sphere. -/
theorem hasHomologyOfSphere_sphere (d : ℕ) :
    HasHomologyOfSphere R d (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  fun _ => ⟨LinearEquiv.refl R _⟩

/-- Property: the condition is invariant under homotopy equivalence. -/
theorem HasHomologyOfSphere.of_homotopyEquiv {d : ℕ} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (h : HasHomologyOfSphere R d X) :
    HasHomologyOfSphere R d Y := fun n =>
  ⟨(singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of R (ULift.{u} R)) n e).symm.trans
    (h n).some⟩

/-- Property: the condition is invariant under homeomorphism. -/
theorem hasHomologyOfSphere_congr {d : ℕ} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : HasHomologyOfSphere R d X ↔ HasHomologyOfSphere R d Y :=
  ⟨HasHomologyOfSphere.of_homotopyEquiv R e.toHomotopyEquiv,
    HasHomologyOfSphere.of_homotopyEquiv R e.symm.toHomotopyEquiv⟩

/-- Example: the discrete two-point space has the homology of the `0`-sphere. -/
theorem hasHomologyOfSphere_zero_bool : HasHomologyOfSphere R 0 Bool :=
  (hasHomologyOfSphere_congr R (EuclideanSpace.sphereZeroHomeomorphBool
    ⟨EuclideanSpace.single 0 1, by simp⟩)).1 (hasHomologyOfSphere_sphere R 0)

/-- Value: the homology of the `0`-sphere is free of rank two in degree zero and vanishes in
positive degrees. -/
theorem hasHomologyOfSphere_zero_iff (X : Type u) [TopologicalSpace X] :
    HasHomologyOfSphere R 0 X ↔
      Nonempty (singularHomology R 0 X ≃ₗ[R] (Bool →₀ R)) ∧
        ∀ n : ℕ, n ≠ 0 → Subsingleton (singularHomology R n X) := by
  have eS : ∀ n : ℕ, singularHomology R n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)
      ≃ₗ[R] singularHomology R n Bool := fun n =>
    singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) n
      (EuclideanSpace.sphereZeroHomeomorphBool ⟨EuclideanSpace.single 0 1, by simp⟩)
  obtain ⟨e₀⟩ := singularHomology_zero_of_totallyDisconnectedSpace R Bool
  have hs : ∀ n : ℕ, n ≠ 0 → Subsingleton (singularHomology R n Bool) := fun n hn =>
    subsingleton_singularHomology_of_totallyDisconnectedSpace
      (ModuleCat.of R (ULift.{0} R)) hn Bool
  constructor
  · intro h
    refine ⟨⟨((h 0).some.trans (eS 0)).trans e₀⟩, fun n hn => ?_⟩
    have := hs n hn
    exact ((h n).some.trans (eS n)).toEquiv.subsingleton
  · rintro ⟨⟨e⟩, h⟩ n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨(e.trans e₀.symm).trans (eS 0).symm⟩
    · have := h n hn
      have := hs n hn
      have := (eS n).toEquiv.subsingleton
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Property: over a nontrivial ring, a space with the homology of a sphere of positive
dimension is path-connected. -/
theorem HasHomologyOfSphere.pathConnectedSpace [Nontrivial R] {d : ℕ} (hd : d ≠ 0) {X : Type u}
    [TopologicalSpace X] (h : HasHomologyOfSphere R d X) : PathConnectedSpace X := by
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv R (h 0).some
  have hS : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d + 1)
  have hu := pathConnectedSpace_iff_zerothHomotopy.1 hS
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩

/-- Non-example: the empty space has the homology of no sphere. -/
theorem not_hasHomologyOfSphere_empty [Nontrivial R] (d : ℕ) :
    ¬ HasHomologyOfSphere R d Empty := fun h => by
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv R (h 0).some
  have x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨y, -⟩ := ZerothHomotopy.mk_surjective (e.symm (ZerothHomotopy.mk x))
  exact y.elim

/-- Non-example: the discrete two-point space does not have the homology of a sphere of
positive dimension. -/
theorem not_hasHomologyOfSphere_bool [Nontrivial R] {d : ℕ} (hd : d ≠ 0) :
    ¬ HasHomologyOfSphere R d Bool := fun h => by
  have := HasHomologyOfSphere.pathConnectedSpace R hd h
  exact Bool.false_ne_true ((isPreconnected_univ (α := Bool)).subsingleton
    (Set.mem_univ false) (Set.mem_univ true))

/-- Non-example: a space with the homology of a point does not have the homology of the
`0`-sphere; for instance a point, a ball, a contractible space. -/
theorem not_hasHomologyOfSphere_zero_of_hasHomologyOfPoint [Nontrivial R] {X : Type u}
    [TopologicalSpace X] (hX : HasHomologyOfPoint R X) : ¬ HasHomologyOfSphere R 0 X := fun h => by
  obtain ⟨e₁⟩ := ((hasHomologyOfPoint_iff R X).1 hX).1
  obtain ⟨e₂⟩ := ((hasHomologyOfSphere_zero_iff R X).1 h).1
  have := (e₂.symm.trans e₁).finrank_eq
  rw [Module.finrank_finsupp_self, Module.finrank_self] at this
  simp at this

/-- Value: for `d ≥ 1`, a space has the homology of the `d`-sphere exactly when `H_0 ≅ R`,
`H_d ≅ R` and all other homology modules vanish. -/
theorem hasHomologyOfSphere_iff {d : ℕ} (hd : d ≠ 0) (X : Type u) [TopologicalSpace X] :
    HasHomologyOfSphere R d X ↔
      Nonempty (singularHomology R 0 X ≃ₗ[R] R) ∧ Nonempty (singularHomology R d X ≃ₗ[R] R) ∧
        ∀ n : ℕ, n ≠ 0 → n ≠ d → Subsingleton (singularHomology R n X) := by
  obtain ⟨e₀⟩ := singularHomology_zero_sphere R hd
  obtain ⟨e₁⟩ := singularHomology_sphere_self R hd
  constructor
  · intro h
    refine ⟨⟨(h 0).some.trans e₀⟩, ⟨(h d).some.trans e₁⟩, fun n hn hnd => ?_⟩
    have := singularHomology_sphere_of_ne R hn hnd
    exact (h n).some.toEquiv.subsingleton
  · rintro ⟨⟨f₀⟩, ⟨f₁⟩, h⟩ n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨f₀.trans e₀.symm⟩
    rcases eq_or_ne n d with rfl | hnd
    · exact ⟨f₁.trans e₁.symm⟩
    · have := h n hn hnd
      have := singularHomology_sphere_of_ne R hn hnd
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The notion of the sources: a space has the integral homology of the `3`-sphere exactly when
`H_0 ≅ ℤ`, `H_1 = 0`, `H_2 = 0`, `H_3 ≅ ℤ` and `H_n = 0` for `n ≥ 4`. -/
theorem hasHomologyOfSphere_int_three_iff (X : Type u) [TopologicalSpace X] :
    HasHomologyOfSphere ℤ 3 X ↔
      Nonempty (singularHomology ℤ 0 X ≃ₗ[ℤ] ℤ) ∧ Subsingleton (singularHomology ℤ 1 X) ∧
        Subsingleton (singularHomology ℤ 2 X) ∧ Nonempty (singularHomology ℤ 3 X ≃ₗ[ℤ] ℤ) ∧
          ∀ n : ℕ, 4 ≤ n → Subsingleton (singularHomology ℤ n X) := by
  rw [hasHomologyOfSphere_iff ℤ (by norm_num : 3 ≠ 0)]
  constructor
  · rintro ⟨h₀, h₃, h⟩
    exact ⟨h₀, h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num), h₃,
      fun n hn => h n (by omega) (by omega)⟩
  · rintro ⟨h₀, h₁, h₂, h₃, h⟩
    refine ⟨h₀, h₃, fun n hn hn3 => ?_⟩
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n
      · exact absurd rfl hn
      · exact h₁
      · exact h₂
      · exact absurd rfl hn3
    · exact h n hge

/-- Example: punctured Euclidean space `ℝ^(d+1) ∖ {0}` has the homology of the `d`-sphere,
though it is not compact. -/
theorem hasHomologyOfSphere_compl_zero (d : ℕ) :
    HasHomologyOfSphere R d ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨e⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere
    (F := EuclideanSpace ℝ (Fin (d + 1)))
  exact HasHomologyOfSphere.of_homotopyEquiv R e.symm (hasHomologyOfSphere_sphere R d)

/-- Non-example: a space with the homology of a point does not have the homology of a sphere
of any dimension; for instance a point, a closed ball, Euclidean space. -/
theorem not_hasHomologyOfSphere_of_hasHomologyOfPoint [Nontrivial R] (d : ℕ) {X : Type u}
    [TopologicalSpace X] (hX : HasHomologyOfPoint R X) : ¬ HasHomologyOfSphere R d X :=
  fun h => by
  rcases eq_or_ne d 0 with rfl | hd
  · exact not_hasHomologyOfSphere_zero_of_hasHomologyOfPoint R hX h
  · obtain ⟨e⟩ := ((hasHomologyOfSphere_iff R hd X).1 h).2.1
    have := ((hasHomologyOfPoint_iff R X).1 hX).2 d hd
    exact zero_ne_one (α := R) (e.symm.injective (Subsingleton.elim _ _))

/-- Non-example: the sphere `S^d` does not have the homology of a point. -/
theorem not_hasHomologyOfPoint_sphere [Nontrivial R] (d : ℕ) :
    ¬ HasHomologyOfPoint R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := fun h =>
  not_hasHomologyOfSphere_of_hasHomologyOfPoint R d h (hasHomologyOfSphere_sphere R d)

/-- Property: over a nontrivial ring the dimension is determined by the homology: a space
cannot have the homology of spheres of two different dimensions. -/
theorem HasHomologyOfSphere.dimension_unique [Nontrivial R] {d d' : ℕ} {X : Type u}
    [TopologicalSpace X] (h : HasHomologyOfSphere R d X) (h' : HasHomologyOfSphere R d' X) :
    d = d' := by
  have key : ∀ {a b : ℕ}, HasHomologyOfSphere R a X → HasHomologyOfSphere R b X → a ≠ 0 →
      a ≠ b → False := by
    intro a b ha hb ha0 hab
    obtain ⟨e⟩ := ((hasHomologyOfSphere_iff R ha0 X).1 ha).2.1
    have : Subsingleton (singularHomology R a X) := by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact ((hasHomologyOfSphere_zero_iff R X).1 hb).2 a ha0
      · exact ((hasHomologyOfSphere_iff R hb0 X).1 hb).2.2 a ha0 hab
    exact zero_ne_one (α := R) (e.symm.injective (Subsingleton.elim _ _))
  by_contra hne
  rcases eq_or_ne d 0 with rfl | hd
  · exact key h' h (fun h0 => hne h0.symm) (fun h0 => hne h0.symm)
  · exact key h h' hd hne

/-- Non-example: the sphere `S^d'` does not have the homology of the sphere `S^d` when
`d ≠ d'`; in particular `S^2` and `S^4` do not have the homology of `S^3`. -/
theorem not_hasHomologyOfSphere_sphere_of_ne [Nontrivial R] {d d' : ℕ} (hdd : d ≠ d') :
    ¬ HasHomologyOfSphere R d (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1) :=
  fun h => hdd (HasHomologyOfSphere.dimension_unique R h (hasHomologyOfSphere_sphere R d'))

/-- Value: a space with the homology of the circle has `H_1 ≅ R`. -/
theorem HasHomologyOfSphere.singularHomology_one {X : Type u} [TopologicalSpace X]
    (h : HasHomologyOfSphere R 1 X) : Nonempty (singularHomology R 1 X ≃ₗ[R] R) :=
  ⟨(h 1).some.trans (singularHomology_one_sphere_one R).some⟩

/-- Example: the unit circle of the complex plane has the homology of the `1`-sphere. -/
theorem hasHomologyOfSphere_one_circle : HasHomologyOfSphere R 1 Circle :=
  (hasHomologyOfSphere_congr R Circle.homeomorphSphere).2 (hasHomologyOfSphere_sphere R 1)

/-- Example: the solid torus `D^2 × S^1` has the homology of the circle. -/
theorem hasHomologyOfSphere_one_solidTorus :
    HasHomologyOfSphere R 1 (Metric.closedBall (0 : ℂ) 1 × Circle) := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    (Metric.nonempty_closedBall.2 zero_le_one)
  obtain ⟨e⟩ := ContractibleSpace.hequiv (Metric.closedBall (0 : ℂ) 1) Unit
  exact HasHomologyOfSphere.of_homotopyEquiv R
    ((e.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans
      (Homeomorph.punitProd Circle).toHomotopyEquiv).symm (hasHomologyOfSphere_one_circle R)

/-- Example: the complement of the unknot in the `3`-sphere, here the great circle
`{x | x 2 = 0 ∧ x 3 = 0}`, has the homology of the circle. -/
theorem hasHomologyOfSphere_one_greatCircleCompl :
    HasHomologyOfSphere R 1 ↥(Sphere3.greatCircleᶜ) :=
  HasHomologyOfSphere.of_homotopyEquiv R Sphere3.greatCircleComplHomotopyEquiv.symm
    (hasHomologyOfSphere_one_circle R)

/-- Value: a space with the homology of a sphere of dimension at least two has `H_1 = 0`. -/
theorem HasHomologyOfSphere.subsingleton_singularHomology_one {d : ℕ} (hd : 2 ≤ d) {X : Type u}
    [TopologicalSpace X] (h : HasHomologyOfSphere R d X) :
    Subsingleton (singularHomology R 1 X) :=
  have := subsingleton_singularHomology_one_sphere R hd
  (h 1).some.toEquiv.subsingleton

/-- Non-example: the circle does not have the homology of a sphere of dimension at least two,
and a sphere of dimension at least two does not have the homology of the circle. -/
theorem not_hasHomologyOfSphere_circle [Nontrivial R] {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasHomologyOfSphere R d Circle ∧
      ¬ HasHomologyOfSphere R 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := singularHomology_one_circle R
    have := HasHomologyOfSphere.subsingleton_singularHomology_one R hd h
    exact zero_ne_one (α := R) (e.symm.injective (Subsingleton.elim _ _))
  · obtain ⟨e⟩ := HasHomologyOfSphere.singularHomology_one R h
    have := subsingleton_singularHomology_one_sphere R hd
    exact zero_ne_one (α := R) (e.symm.injective (Subsingleton.elim _ _))

/-- Property: the fundamental group of a space with the integral homology of a sphere of
dimension at least two is perfect; for `d = 3` this is the familiar fact that the fundamental
group of an integral homology `3`-sphere has trivial abelianisation. -/
theorem HasHomologyOfSphere.subsingleton_abelianization {d : ℕ} (hd : 2 ≤ d) {X : Type u}
    [TopologicalSpace X] (h : HasHomologyOfSphere ℤ d X) (x : X) :
    Subsingleton (Abelianization (FundamentalGroup X x)) := by
  have := HasHomologyOfSphere.pathConnectedSpace ℤ (by omega : d ≠ 0) h
  exact (subsingleton_singularHomology_one_iff x).1
    (HasHomologyOfSphere.subsingleton_singularHomology_one ℤ hd h)

/-- Non-example: `S^1 × S^2` is a closed connected `3`-manifold that is not an integral
homology `3`-sphere, its first homology being infinite cyclic. -/
theorem not_hasHomologyOfSphere_circle_prod_sphere :
    ¬ HasHomologyOfSphere ℤ 3 (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  fun h =>
  FundamentalGroup.not_subsingleton_abelianization_circle_prod (1 : Circle)
    (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (HasHomologyOfSphere.subsingleton_abelianization (by norm_num) h _)

/-- Non-example: the lens space `L(p, q)` with `p ≥ 2`, a closed `3`-manifold covered by the
`3`-sphere, does not have the integral homology of the `3`-sphere: its first homology group is
cyclic of order `p`.  For `p = 2` this is real projective `3`-space. -/
theorem not_hasHomologyOfSphere_int_lensSpace (p : ℕ) (hp : 2 ≤ p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) : ¬ HasHomologyOfSphere ℤ 3 (Manifold3.LensSpace p q) :=
  fun h => by
  obtain ⟨e⟩ := Hurewicz.nonempty_homologyOne_linearEquiv_zmod_of_cyclic
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (f := Manifold3.LensSpace.mk p q) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p (by omega)) (by omega) hpq
    (fun x y => Quotient.eq (r := Manifold3.lensSetoid p q))
  have e' : singularHomology ℤ 1 (Manifold3.LensSpace p q) ≃ₗ[ℤ] ZMod p := e
  have : Subsingleton (singularHomology ℤ 1 (Manifold3.LensSpace p q)) :=
    HasHomologyOfSphere.subsingleton_singularHomology_one ℤ (by norm_num) h
  have : Fact (1 < p) := ⟨by omega⟩
  exact zero_ne_one (α := ZMod p) (e'.symm.injective (Subsingleton.elim _ _))

end Sphere

section KnotComplement

variable (R : Type v) [CommRing R]

/-- Example (Alexander duality): the complement of an embedded `k`-sphere in the `n`-sphere has
the homology of the sphere of dimension `m = n - k - 1`, for `k ≥ 1` and `m ≥ 1`.  The embedded
sphere is the image of an injective continuous map; no tameness is assumed. -/
theorem hasHomologyOfSphere_sphereCompl {k m n : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0)
    (hn : m + k + 1 = n)
    (γ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hγ : Function.Injective γ) : HasHomologyOfSphere R m ↥(Set.range γ)ᶜ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro i
    have : Subsingleton (singularHomology R i ↥(Set.range γ)ᶜ) := Module.subsingleton R _
    have : Subsingleton (singularHomology R i
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := Module.subsingleton R _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have : Nontrivial (ModuleCat.of R (ULift.{0} R)) := inferInstanceAs (Nontrivial (ULift.{0} R))
    have := isPathConnected_iff_pathConnectedSpace.1
      (SingularHomology.isPathConnected_compl_range_sphere_of_homeomorph_sphere
        (Homeomorph.refl _) hk (by omega : k + 2 ≤ n) γ hγ)
    refine (hasHomologyOfSphere_iff R hm _).2
      ⟨singularHomology_zero_of_pathConnectedSpace R _, ?_, fun i hi him => ?_⟩
    · exact (SingularHomology.nonempty_singularHomology_compl_range_sphere_linearEquiv
        (ModuleCat.of R (ULift.{0} R)) (Homeomorph.refl _) γ hγ hm hn).map
          fun f => f.trans ULift.moduleEquiv
    · exact SingularHomology.subsingleton_singularHomology_compl_range_sphere
        (ModuleCat.of R (ULift.{0} R)) (Homeomorph.refl _) γ hγ hi (by omega)

/-- Example (Alexander duality): the complement of a knot in a topological `3`-sphere has the
homology of the circle.  The knot is the image of an injective continuous map from the circle;
no tameness is assumed. -/
theorem hasHomologyOfSphere_one_knotCompl {S : Type}
    [TopologicalSpace S] (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (γ : C(Circle, S)) (hγ : Function.Injective γ) :
    HasHomologyOfSphere R 1 ↥(Set.range γ)ᶜ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro i
    have : Subsingleton (singularHomology R i ↥(Set.range γ)ᶜ) := Module.subsingleton R _
    have : Subsingleton (singularHomology R i
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)) := Module.subsingleton R _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have : Nontrivial (ModuleCat.of R (ULift.{0} R)) := inferInstanceAs (Nontrivial (ULift.{0} R))
    have e' : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := e
    have := isPathConnected_iff_pathConnectedSpace.1
      (SingularHomology.isPathConnected_compl_range_circle_of_homeomorph_sphere e' le_rfl γ hγ)
    refine (hasHomologyOfSphere_iff R one_ne_zero _).2
      ⟨singularHomology_zero_of_pathConnectedSpace R _, ?_, fun i hi hi1 => ?_⟩
    · exact (SingularHomology.nonempty_singularHomology_compl_range_circle_linearEquiv
        (ModuleCat.of R (ULift.{0} R)) e' γ hγ one_ne_zero rfl).map
          fun f => f.trans ULift.moduleEquiv
    · exact SingularHomology.subsingleton_singularHomology_compl_range_circle
        (ModuleCat.of R (ULift.{0} R)) e' γ hγ hi (by omega)

/-- Example: the complement of the trefoil knot `s ↦ (s², s³) / √2` in the `3`-sphere has the
homology of the circle. -/
theorem hasHomologyOfSphere_one_trefoilCompl :
    HasHomologyOfSphere R 1 ↥(Set.range Knot.SphereTrefoil.curve)ᶜ := by
  have hc : Continuous Knot.SphereTrefoil.curve :=
    Continuous.subtype_mk (Knot.SphereTrefoil.continuous_pt (by fun_prop) (by fun_prop)) _
  have hi : Function.Injective Knot.SphereTrefoil.curve := by
    intro s t h
    have h1 : (s : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
      rw [← Knot.SphereTrefoil.zOne_curve, ← Knot.SphereTrefoil.zOne_curve, h]
    have h2 : (s : ℂ) ^ 3 = (t : ℂ) ^ 3 := by
      rw [← Knot.SphereTrefoil.zTwo_curve, ← Knot.SphereTrefoil.zTwo_curve, h]
    have h3 : (s : ℂ) * (t : ℂ) ^ 2 = (t : ℂ) * (t : ℂ) ^ 2 := by
      calc (s : ℂ) * (t : ℂ) ^ 2 = (s : ℂ) ^ 3 := by rw [← h1]; ring
        _ = (t : ℂ) * (t : ℂ) ^ 2 := by rw [h2]; ring
    exact Circle.ext (mul_right_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero t)) h3)
  exact hasHomologyOfSphere_one_knotCompl R (Homeomorph.refl _) ⟨Knot.SphereTrefoil.curve, hc⟩ hi

/-- A space with the homology of a sphere need not have the homotopy type of a sphere: the
complement of the trefoil knot, which has the homology of the circle, is not homotopy equivalent
to the sphere of any dimension.  Its fundamental group is not commutative. -/
theorem isEmpty_homotopyEquiv_trefoilCompl_sphere (d : ℕ) :
    IsEmpty (ContinuousMap.HomotopyEquiv ↥(Set.range Knot.SphereTrefoil.curve)ᶜ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  refine ⟨fun e => ?_⟩
  have hd : 1 = d := HasHomologyOfSphere.dimension_unique ℤ (hasHomologyOfSphere_one_trefoilCompl ℤ)
    (HasHomologyOfSphere.of_homotopyEquiv ℤ e.symm (hasHomologyOfSphere_sphere ℤ d))
  subst hd
  obtain ⟨x, p, q, hpq⟩ := Knot.SphereTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  let e' : ContinuousMap.HomotopyEquiv ↥(Set.range Knot.SphereTrefoil.curve)ᶜ Circle :=
    e.trans Circle.homeomorphSphere.symm.toHomotopyEquiv
  let φ := (FundamentalGroup.mulEquivOfHomotopyEquiv e' x).trans
    (Circle.fundamentalGroupEquiv (e' x))
  exact hpq (φ.injective (by rw [map_mul, map_mul, mul_comm]))

end KnotComplement

section Cover

open CategoryTheory.Limits

variable (R : Type v) [CommRing R]

/-- Property (Mayer–Vietoris): a path-connected space with vanishing first homology that is the
union of two open subsets with the homology of the circle, meeting in a subset with the homology
of the torus, has the homology of the `3`-sphere.  This is how a closed `3`-manifold of Heegaard
genus one, or a surgery on a knot of the `3`-sphere, is recognised as a homology sphere. -/
theorem hasHomologyOfSphere_three_of_cover {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (h₁U : HasHomologyOfSphere R 1 U) (h₁V : HasHomologyOfSphere R 1 V)
    (hW₁ : Nonempty (singularHomology R 1 ↥(U ∩ V) ≃ₗ[R] R × R))
    (hW₂ : Nonempty (singularHomology R 2 ↥(U ∩ V) ≃ₗ[R] R))
    (hW : ∀ n, 3 ≤ n → Subsingleton (singularHomology R n ↥(U ∩ V)))
    (hX : Subsingleton (singularHomology R 1 X)) : HasHomologyOfSphere R 3 X := by
  have hcov : interior U ∪ interior V = Set.univ := by rw [hU.interior_eq, hV.interior_eq, hUV]
  have zU : ∀ n, 2 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of U)) := fun n hn =>
    have : Subsingleton (singularHomology R n U) :=
      ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁U).2.2 n (by omega) (by omega)
    ModuleCat.isZero_of_subsingleton (singularHomology R n U)
  have zV : ∀ n, 2 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of V)) := fun n hn =>
    have : Subsingleton (singularHomology R n V) :=
      ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁V).2.2 n (by omega) (by omega)
    ModuleCat.isZero_of_subsingleton (singularHomology R n V)
  have zW : ∀ n, 3 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of ↥(U ∩ V))) := fun n hn =>
    have := hW n hn
    ModuleCat.isZero_of_subsingleton (singularHomology R n ↥(U ∩ V))
  refine (hasHomologyOfSphere_iff R (by norm_num : 3 ≠ 0) X).2
    ⟨singularHomology_zero_of_pathConnectedSpace R X, ?_, fun n hn hn3 => ?_⟩
  · have := SingularHomology.isIso_mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) U V hcov 2
      (zU 2 le_rfl) (zV 2 le_rfl) (zU 3 (by norm_num)) (zV 3 (by norm_num))
    exact ⟨((asIso (SingularHomology.mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) U V hcov
      2)).toLinearEquiv).trans hW₂.some⟩
  · rcases (by omega : n = 1 ∨ n = 2 ∨ 4 ≤ n) with rfl | rfl | h4
    · exact hX
    · have hmono := SingularHomology.mono_mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) U V hcov 1
        (zU 2 le_rfl) (zV 2 le_rfl)
      have hX0 : IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :=
        ModuleCat.isZero_of_subsingleton (singularHomology R 1 X)
      let S₁ := ShortComplex.mk _ _
        (SingularHomology.mayerVietorisδ_comp_lift (ModuleCat.of R (ULift.{u} R)) U V hcov 1)
      have hepi : Epi S₁.g :=
        (SingularHomology.mayerVietoris_exact₂ (ModuleCat.of R (ULift.{u} R)) U V hcov 1).epi_f
          (hX0.eq_of_tgt _ _)
      have hsurj : Function.Surjective S₁.g.hom := (ModuleCat.epi_iff_surjective _).1 hepi
      obtain ⟨a₀⟩ := hW₁
      let a : S₁.X₂ ≃ₗ[R] R × R := a₀
      obtain ⟨eU⟩ := ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁U).2.1
      obtain ⟨eV⟩ := ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁V).2.1
      let b : S₁.X₃ ≃ₗ[R] R × R :=
        (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans (LinearEquiv.prodCongr eU eV)
      have hinj : Function.Injective (b.toLinearMap ∘ₗ S₁.g.hom ∘ₗ a.symm.toLinearMap) :=
        OrzechProperty.injective_of_surjective_endomorphism _
          (b.surjective.comp (hsurj.comp a.symm.surjective))
      have hmono' : Mono S₁.g := by
        rw [ModuleCat.mono_iff_injective]
        intro x y hxy
        apply a.injective
        apply hinj
        change b (S₁.g.hom (a.symm (a x))) = b (S₁.g.hom (a.symm (a y)))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact congrArg b hxy
      have : Mono S₁.f := hmono
      have hδ : S₁.f = 0 := by
        rw [← cancel_mono S₁.g, zero_comp]
        exact S₁.zero
      have hz : IsZero S₁.X₁ := IsZero.of_mono_eq_zero S₁.f hδ
      exact ModuleCat.subsingleton_of_isZero hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := SingularHomology.mono_mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) U V hcov m
        (zU (m + 1) (by omega)) (zV (m + 1) (by omega))
      have hz : IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) (m + 1)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :=
        (zW m (by omega)).of_mono
          (SingularHomology.mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) U V hcov m)
      exact ModuleCat.subsingleton_of_isZero hz

/-- Property (Mayer–Vietoris): if a space with the homology of the `3`-sphere is the union of
two open subsets with the homology of the circle, then their intersection has the homology of
the torus: `H_1 ≅ R²`, `H_2 ≅ R` and `H_n = 0` for `n ≥ 3`.  Such are the two solid tori of a
Heegaard splitting of genus one, and a knot complement with a tubular neighbourhood of the
knot. -/
theorem HasHomologyOfSphere.inter_of_cover {X : Type u} [TopologicalSpace X]
    (hX : HasHomologyOfSphere R 3 X) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) (h₁A : HasHomologyOfSphere R 1 A)
    (h₁B : HasHomologyOfSphere R 1 B) :
    Nonempty (singularHomology R 1 ↥(A ∩ B) ≃ₗ[R] R × R) ∧
      Nonempty (singularHomology R 2 ↥(A ∩ B) ≃ₗ[R] R) ∧
        ∀ n, 3 ≤ n → Subsingleton (singularHomology R n ↥(A ∩ B)) := by
  have hcov : interior A ∪ interior B = Set.univ := by rw [hA.interior_eq, hB.interior_eq, hAB]
  have zA : ∀ n, 2 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of A)) := fun n hn =>
    have : Subsingleton (singularHomology R n A) :=
      ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁A).2.2 n (by omega) (by omega)
    ModuleCat.isZero_of_subsingleton (singularHomology R n A)
  have zB : ∀ n, 2 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of B)) := fun n hn =>
    have : Subsingleton (singularHomology R n B) :=
      ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁B).2.2 n (by omega) (by omega)
    ModuleCat.isZero_of_subsingleton (singularHomology R n B)
  have zX : ∀ n, n ≠ 0 → n ≠ 3 → IsZero (((singularHomologyFunctor (ModuleCat.{max u v} R)
      n).obj (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) := fun n hn hn3 =>
    have : Subsingleton (singularHomology R n X) :=
      ((hasHomologyOfSphere_iff R (by norm_num : 3 ≠ 0) _).1 hX).2.2 n hn hn3
    ModuleCat.isZero_of_subsingleton (singularHomology R n X)
  obtain ⟨eA⟩ := ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁A).2.1
  obtain ⟨eB⟩ := ((hasHomologyOfSphere_iff R one_ne_zero _).1 h₁B).2.1
  obtain ⟨eX⟩ := ((hasHomologyOfSphere_iff R (by norm_num : 3 ≠ 0) _).1 hX).2.1
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · let S₁ := ShortComplex.mk _ _
      (SingularHomology.mayerVietorisδ_comp_lift (ModuleCat.of R (ULift.{u} R)) A B hcov 1)
    have hm : Mono S₁.g :=
      (SingularHomology.mayerVietoris_exact₁ (ModuleCat.of R (ULift.{u} R)) A B hcov 1).mono_g
        ((zX 2 (by norm_num) (by norm_num)).eq_of_src _ _)
    have he : Epi S₁.g :=
      (SingularHomology.mayerVietoris_exact₂ (ModuleCat.of R (ULift.{u} R)) A B hcov 1).epi_f
        ((zX 1 (by norm_num) (by norm_num)).eq_of_tgt _ _)
    have : IsIso S₁.g := isIso_of_mono_of_epi _
    exact ⟨((asIso S₁.g ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
      (LinearEquiv.prodCongr eA eB)⟩
  · have := SingularHomology.isIso_mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) A B hcov 2
      (zA 2 le_rfl) (zB 2 le_rfl) (zA 3 (by norm_num)) (zB 3 (by norm_num))
    exact ⟨((asIso (SingularHomology.mayerVietorisδ (ModuleCat.of R (ULift.{u} R)) A B hcov
      2)).toLinearEquiv).symm.trans eX⟩
  · let S₁ := ShortComplex.mk _ _
      (SingularHomology.mayerVietorisδ_comp_lift (ModuleCat.of R (ULift.{u} R)) A B hcov n)
    have hm : Mono S₁.g :=
      (SingularHomology.mayerVietoris_exact₁ (ModuleCat.of R (ULift.{u} R)) A B hcov n).mono_g
        ((zX (n + 1) (by omega) (by omega)).eq_of_src _ _)
    have hz : IsZero S₁.X₂ :=
      ((biprod_isZero_iff _ _).2 ⟨zA n (by omega), zB n (by omega)⟩).of_mono S₁.g
    exact ModuleCat.subsingleton_of_isZero hz

end Cover

section Exterior

variable (R : Type v) [CommRing R]

/-- Property (Mayer–Vietoris): if a space with the homology of a point is the union of two open
subsets `A` and `B`, and `B` has the homology of a point, then the inclusion of `A ∩ B` into `A`
induces a bijection on homology in every degree.  This is the Mayer–Vietoris form of the
excision argument for the exterior of a disc in a homology ball, where `B` is a tubular
neighbourhood of the disc and `A` is its exterior. -/
theorem HasHomologyOfPoint.bijective_map_inter_of_cover {X : Type u} [TopologicalSpace X]
    (hX : HasHomologyOfPoint R X) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) (hB' : HasHomologyOfPoint R ↥B) (n : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).map
        (SingularHomology.subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A))).hom := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h1 : Subsingleton (singularHomology R n ↥(A ∩ B)) := Module.subsingleton R _
    have h2 : Subsingleton (singularHomology R n ↥A) := Module.subsingleton R _
    exact ⟨fun x y _ => @Subsingleton.elim _ h1 x y, fun y => ⟨0, @Subsingleton.elim _ h2 _ _⟩⟩
  have hcov : interior A ∪ interior B = Set.univ := by rw [hA.interior_eq, hB.interior_eq, hAB]
  have hXp := HasHomologyOfPoint.pathConnectedSpace R hX
  have hBp := HasHomologyOfPoint.pathConnectedSpace R hB'
  refine SingularHomology.bijective_map_subspaceInclusion_of_bijective
    (ModuleCat.of R (ULift.{u} R)) hcov n ?_ ?_
  · have := ((hasHomologyOfPoint_iff R X).1 hX).2 (n + 1) n.succ_ne_zero
    exact ModuleCat.isZero_of_subsingleton (singularHomology R (n + 1) X)
  · rcases eq_or_ne n 0 with rfl | hn
    · have := isIso_singularHomologyFunctor_zero_map (SingularHomology.subspaceι B)
        (ModuleCat.of R (ULift.{u} R))
      exact ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
        (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
    · have h1 := ((hasHomologyOfPoint_iff R _).1 hB').2 n hn
      have h2 := ((hasHomologyOfPoint_iff R X).1 hX).2 n hn
      exact ⟨fun x y _ => @Subsingleton.elim _ h1 x y, fun y => ⟨0, @Subsingleton.elim _ h2 _ _⟩⟩

/-- Property: under the same hypotheses, if the overlap `A ∩ B` has the homology of the
`d`-sphere, so has `A`.  For `d = 1` the piece `A` has the homology of the circle as soon as
the overlap has, as the exterior of a disc has the homology of the meridian circle. -/
theorem HasHomologyOfPoint.hasHomologyOfSphere_of_cover {d : ℕ} {X : Type u}
    [TopologicalSpace X] (hX : HasHomologyOfPoint R X) {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = Set.univ) (hB' : HasHomologyOfPoint R ↥B)
    (hW : HasHomologyOfSphere R d ↥(A ∩ B)) : HasHomologyOfSphere R d ↥A := fun n =>
  ⟨(LinearEquiv.ofBijective _
    (HasHomologyOfPoint.bijective_map_inter_of_cover R hX hA hB hAB hB' n)).symm.trans
      (hW n).some⟩

end Exterior

section Lens

/-- Example: the lens space `L(p, 1)`, for `p ≥ 1`, has the `R`-homology of the `3`-sphere for
every commutative ring `R` in which `p` is invertible: the rational numbers, the real numbers,
the integers modulo a number prime to `p`. -/
theorem hasHomologyOfSphere_lensSpace_of_isUnit (R : Type) [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (hpR : IsUnit (p : R)) : HasHomologyOfSphere R 3 (Manifold3.LensSpace p 1) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro i
    have : Subsingleton (singularHomology R i (Manifold3.LensSpace p 1)) :=
      Module.subsingleton R _
    have : Subsingleton (singularHomology R i
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) := Module.subsingleton R _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  have : Nontrivial (ModuleCat.of R (ULift.{0} R)) := inferInstanceAs (Nontrivial (ULift.{0} R))
  have hf : Topology.IsQuotientMap (Manifold3.LensSpace.mk p 1) := isQuotientMap_quotient_mk'
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp
  have hfib : ∀ x y, Manifold3.LensSpace.mk p 1 x = Manifold3.LensSpace.mk p 1 y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * Real.pi / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * Real.pi / p) ^ ((1 : ℤ) * k) : Circle) *
            (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x y => Quotient.eq (r := Manifold3.lensSetoid p 1)
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eW⟩⟩ :=
    Manifold3.ComplexSphere.exists_cover_of_diagonal hf hζ hp
      (by simpa only [one_mul] using hfib)
  have := Manifold3.ComplexSphere.simplyConnectedSpace
  have : PathConnectedSpace (Manifold3.LensSpace p 1) :=
    hf.surjective.pathConnectedSpace hf.continuous
  obtain ⟨γ, hγ, hr⟩ := Manifold3.ComplexSphere.exists_setOf_coord_zero_ne_eq_compl_range
  obtain ⟨e⟩ := Manifold3.ComplexSphere.nonempty_homeomorph_real_sphere
  have hA : HasHomologyOfSphere R 1 ↥{x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} :=
    (hasHomologyOfSphere_congr R (Homeomorph.setCongr hr)).2
      (hasHomologyOfSphere_one_knotCompl R e γ hγ)
  refine hasHomologyOfSphere_three_of_cover R hU hV hUV ((hasHomologyOfSphere_congr R eU).2 hA)
    ((hasHomologyOfSphere_congr R eV).2 hA) ?_ ?_ (fun n hn => ?_) ?_
  · obtain ⟨l⟩ := Manifold3.ComplexSphere.nonempty_singularHomology_one_setOf_coord_ne_linearEquiv
      (ModuleCat.of R (ULift.{0} R))
    exact ⟨((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 1 eW).trans
      l).trans (LinearEquiv.prodCongr ULift.moduleEquiv ULift.moduleEquiv)⟩
  · obtain ⟨l⟩ := Manifold3.ComplexSphere.nonempty_singularHomology_two_setOf_coord_ne_linearEquiv
      (ModuleCat.of R (ULift.{0} R))
    exact ⟨((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 2 eW).trans
      l).trans ULift.moduleEquiv⟩
  · have := Manifold3.ComplexSphere.subsingleton_singularHomology_setOf_coord_ne
      (ModuleCat.of R (ULift.{0} R)) hn
    exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) n
      eW).toEquiv.subsingleton
  · obtain ⟨l⟩ := Hurewicz.nonempty_homologyOne_linearEquiv_of_cyclic
      (A₀ := ModuleCat.of R (ULift.{0} R)) ULift.moduleEquiv hf hζ (Nat.pos_of_ne_zero hp)
      isCoprime_one_right hfib
    obtain ⟨u, hu⟩ := hpR
    have h0 : ∀ z : R ⊗[ℤ] ZMod p, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul r m =>
        have hr : r = (p : ℤ) • ((↑u⁻¹ : R) * r) := by
          rw [zsmul_eq_mul, Int.cast_natCast, ← hu, Units.mul_inv_cancel_left]
        rw [hr, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    have : Subsingleton (R ⊗[ℤ] ZMod p) := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
    exact l.toEquiv.subsingleton

/-- Example: the lens space `L(p, 1)`, for `p ≥ 1`, is a rational homology `3`-sphere, and a
real one.  For `p = 2` it is real projective `3`-space.  For `p ≥ 2` it is not an integral
homology sphere (`not_hasHomologyOfSphere_int_lensSpace`): the coefficient ring matters. -/
theorem hasHomologyOfSphere_rat_lensSpace (p : ℕ) (hp : p ≠ 0) :
    HasHomologyOfSphere ℚ 3 (Manifold3.LensSpace p 1) ∧
      HasHomologyOfSphere ℝ 3 (Manifold3.LensSpace p 1) :=
  ⟨hasHomologyOfSphere_lensSpace_of_isUnit ℚ p hp (Nat.cast_ne_zero.2 hp).isUnit,
    hasHomologyOfSphere_lensSpace_of_isUnit ℝ p hp (Nat.cast_ne_zero.2 hp).isUnit⟩

/-- Non-example: real projective `3`-space `L(2, 1)` does not have the homology of the
`3`-sphere with coefficients in `ℤ/2`, its first homology with these coefficients being a
line. -/
theorem not_hasHomologyOfSphere_zmod_two_lensSpace :
    ¬ HasHomologyOfSphere (ZMod 2) 3 (Manifold3.LensSpace 2 1) := fun h => by
  have hne := Hurewicz.finrank_homologyOne_zmod_two_of_cyclic_ne_zero
    (A₀ := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv
    (f := Manifold3.LensSpace.mk 2 1) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div 2 (by norm_num)) isCoprime_one_right
    (fun x y => Quotient.eq (r := Manifold3.lensSetoid 2 1))
  have : Subsingleton (singularHomology (ZMod 2) 1 (Manifold3.LensSpace 2 1)) :=
    HasHomologyOfSphere.subsingleton_singularHomology_one (ZMod 2) (by norm_num) h
  exact hne (Module.finrank_zero_of_subsingleton
    (M := singularHomology (ZMod 2) 1 (Manifold3.LensSpace 2 1)))

/-- A rational homology sphere need not have the homotopy type of a sphere: a lens space
`L(p, q)` with `p ≥ 2`, such as real projective `3`-space `L(2, 1)`, is not homotopy equivalent
to the `3`-sphere, its first integral homology group being cyclic of order `p`. -/
theorem isEmpty_homotopyEquiv_lensSpace_sphere (p : ℕ) (hp : 2 ≤ p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    IsEmpty (ContinuousMap.HomotopyEquiv (Manifold3.LensSpace p q)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
  ⟨fun e => not_hasHomologyOfSphere_int_lensSpace p hp q hpq
    (HasHomologyOfSphere.of_homotopyEquiv ℤ e.symm (hasHomologyOfSphere_sphere ℤ 3))⟩

end Lens

section Surgery

open scoped Manifold ContDiff

variable (R : Type v) [CommRing R]

/-- Example: Dehn surgery on a knot of the `3`-sphere.  Let `N` be obtained by an oriented Dehn
surgery along a tube of a knot in a `3`-manifold `Y` homeomorphic to the `3`-sphere.  If `N` is
path-connected and its first homology with coefficients in `R` vanishes, then `N` has the
`R`-homology of the `3`-sphere in every degree.  The complement of the knot and the new solid
torus are homology circles, and they meet as the complement of the knot meets the old solid
torus. -/
theorem hasHomologyOfSphere_three_of_isOrientedDehnSurgery {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (e₀ : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    {T : Knot.Tube K} {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery oY T p q oN) [PathConnectedSpace N]
    (hN : Subsingleton (singularHomology R 1 N)) : HasHomologyOfSphere R 3 N := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hh : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  -- the knot is an embedded circle, with complement `A`; the old solid torus is `B`
  obtain ⟨γ, hγ, hγr⟩ := (K.periodic 0).exists_circle_map (K.contMDiff 0).continuous
    fun s t hst => (K.injective hst).2
  have hKc : (K.complement : Set Y) = (Set.range γ)ᶜ := by
    rw [Knot.Tube.coe_complement_eq_compl_range K, hγr]
  have hA : HasHomologyOfSphere R 1 ↥(Set.range γ)ᶜ := hasHomologyOfSphere_one_knotCompl R e₀ γ hγ
  have hB : HasHomologyOfSphere R 1 ↥(Set.range (T 0)) := by
    obtain ⟨c⟩ := T.nonempty_homotopyEquiv_range_circle 0
    exact HasHomologyOfSphere.of_homotopyEquiv R c.symm (hasHomologyOfSphere_one_circle R)
  have hAB : (Set.range γ)ᶜ ∪ Set.range (T 0) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ Set.range γ
    · rw [hγr] at hy
      obtain ⟨t, rfl⟩ := hy
      exact Or.inr ⟨(t, 0), T.core 0 t⟩
    · exact Or.inl hy
  obtain ⟨⟨t₁⟩, ⟨t₂⟩, t₃⟩ := HasHomologyOfSphere.inter_of_cover R
    ((hasHomologyOfSphere_congr R e₀).2 (hasHomologyOfSphere_sphere R 3))
    (hKc ▸ K.complement.isOpen) (T.isOpenMap 0).isOpen_range hAB hA hB
  -- the two pieces of the new manifold
  have hV' : Set.range (h 0) = Set.range (T' 0) := by
    congr 1
    funext x
    exact (hT' 0 x).symm
  have hUV : Set.range e ∪ Set.range (h 0) = Set.univ := by
    rw [← hcov]
    congr 1
    ext m
    simp only [Set.mem_iUnion]
    exact ⟨fun hm => ⟨0, hm⟩, fun ⟨i, hm⟩ => by rwa [Subsingleton.elim i 0] at hm⟩
  have h₁U : HasHomologyOfSphere R 1 ↥(Set.range e) :=
    (hasHomologyOfSphere_congr R
      (he.isEmbedding.toHomeomorph.symm.trans (Homeomorph.setCongr hKc))).2 hA
  have h₁V : HasHomologyOfSphere R 1 ↥(Set.range (h 0)) := by
    obtain ⟨c⟩ := T'.nonempty_homotopyEquiv_range_circle 0
    exact HasHomologyOfSphere.of_homotopyEquiv R
      ((Homeomorph.setCongr hV').toHomotopyEquiv.trans c).symm (hasHomologyOfSphere_one_circle R)
  -- their intersection is the image of `A ∩ B`
  have hmem : ∀ x : ↥((Set.range γ)ᶜ ∩ Set.range (T 0)), (x : Y) ∈ K.complement := fun x => by
    have : (x : Y) ∈ (K.complement : Set Y) := (Set.ext_iff.1 hKc _).2 x.2.1
    exact this
  let g : ↥((Set.range γ)ᶜ ∩ Set.range (T 0)) → N := fun x => e ⟨x, hmem x⟩
  have hg : Topology.IsEmbedding g :=
    he.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ hmem)
  have hrg : Set.range g = Set.range e ∩ Set.range (h 0) := by
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      obtain ⟨⟨t', w'⟩, hx⟩ := x.2.2
      have hw' : w' ≠ 0 := by
        rintro rfl
        exact x.2.1 ((Set.ext_iff.1 hγr _).2 ⟨t', by rw [← T.core 0 t', hx]⟩)
      obtain ⟨u, φ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw'
      have hd : (s 0 : ℝ) * p 0 - q 0 * r 0 = 1 := by exact_mod_cast hdet 0
      refine ⟨(p 0 * t' - q 0 * φ, Complex.exp ((u : ℂ) + ((s 0 * φ - r 0 * t' : ℝ) : ℂ) *
        Complex.I)), (hglue 0 ⟨x, hmem x⟩ (p 0 * t' - q 0 * φ) u (s 0 * φ - r 0 * t') ?_).symm⟩
      have h1 : (q 0 : ℝ) * (s 0 * φ - r 0 * t') + s 0 * (p 0 * t' - q 0 * φ) = t' := by
        linear_combination t' * hd
      have h2 : (p 0 : ℝ) * (s 0 * φ - r 0 * t') + r 0 * (p 0 * t' - q 0 * φ) = φ := by
        linear_combination φ * hd
      change (x : Y) = _
      rw [h1, h2, hx]
    · rintro ⟨⟨y, rfl⟩, ⟨⟨t, w⟩, hm⟩⟩
      have hw : w ≠ 0 := by
        rintro rfl
        exact Manifold3.SurgeryData.core_notMem_range he.isInducing hh hglue 0 t ⟨y, hm.symm⟩
      obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
      have hy : y = Manifold3.SurgeryData.gluePoint T 0 (p 0) (q 0) (r 0) (s 0) t u θ :=
        he.injective (hm.symm.trans (Manifold3.SurgeryData.apply_exp hglue 0 t u θ))
      have hyA : (y : Y) ∈ (Set.range γ)ᶜ := by
        have : (y : Y) ∈ (K.complement : Set Y) := y.2
        rwa [hKc] at this
      have hyB : (y : Y) ∈ Set.range (T 0) := by
        rw [hy, Manifold3.SurgeryData.coe_gluePoint]
        exact ⟨_, rfl⟩
      exact ⟨⟨y, hyA, hyB⟩, rfl⟩
  have eW : ↥((Set.range γ)ᶜ ∩ Set.range (T 0)) ≃ₜ ↥(Set.range e ∩ Set.range (h 0)) :=
    hg.toHomeomorph.trans (Homeomorph.setCongr hrg)
  refine hasHomologyOfSphere_three_of_cover R he.isOpen_range
    (by rw [hV']; exact (T'.isOpenMap 0).isOpen_range) hUV h₁U h₁V ?_ ?_ (fun n hn => ?_) hN
  · exact ⟨(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 1
      eW).symm.trans t₁⟩
  · exact ⟨(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 2
      eW).symm.trans t₂⟩
  · exact @Equiv.subsingleton _ _ (singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of R (ULift.{0} R)) n eW).symm.toEquiv (t₃ n hn)

/-- Link with `Manifold3.IsIntegralHomologySphere`, converse for surgeries on knots: a
`3`-manifold obtained by Dehn surgery on a knot of the `3`-sphere that is an integral homology
sphere in the sense of that definition, which asks for a trivial first homology group, has the
integral homology of the `3`-sphere in every degree. -/
theorem hasHomologyOfSphere_of_isIntegralHomologySphere_of_isOrientedDehnSurgery {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oN)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N) : HasHomologyOfSphere ℤ 3 N := by
  have : ConnectedSpace N := hN.2.2.2.2.1
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  exact hasHomologyOfSphere_three_of_isOrientedDehnSurgery ℤ (Homeomorph.refl _) hs
    hN.2.2.2.2.2

/-- Example: an integral homology `3`-sphere that is not a sphere.  The surgery with
coefficient `1` on the trefoil `T(2, 3)` of the `3`-sphere, measured in the zero-framed tube of
the knot, a surgery description of the Poincaré homology sphere `Σ(2, 3, 5)`, is a closed
`3`-manifold with the integral homology of the `3`-sphere in every degree.  It is not simply
connected, so it is not homotopy equivalent to the `3`-sphere. -/
theorem exists_hasHomologyOfSphere_three_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1) oN ∧
        CompactSpace N ∧ BoundarylessManifold (𝓡 3) N ∧ HasHomologyOfSphere ℤ 3 N ∧
          ¬ SimplyConnectedSpace N ∧
            IsEmpty (ContinuousMap.HomotopyEquiv N
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH, hns, -⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, oN, hs, hH.2.2.1,
    hH.2.2.2.1, hasHomologyOfSphere_of_isIntegralHomologySphere_of_isOrientedDehnSurgery hs hH,
    hns, ⟨fun c => hns c.simplyConnectedSpace⟩⟩

end Surgery

section Puncture

open scoped Manifold ContDiff

open CategoryTheory.Limits

variable (R : Type v) [CommRing R]

/-- Example: the punctured complex plane has the homology of the circle. -/
theorem hasHomologyOfSphere_one_compl_zero_complex :
    HasHomologyOfSphere R 1 ↥({0}ᶜ : Set ℂ) := by
  obtain ⟨c⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := ℂ)
  exact HasHomologyOfSphere.of_homotopyEquiv R
    (c.trans (Metric.sphereHomeomorphOfLinearIsometryEquiv
      Complex.orthonormalBasisOneI.repr).toHomotopyEquiv).symm (hasHomologyOfSphere_sphere R 1)

/-- Property (Mayer–Vietoris): let a `3`-manifold `N` with the homology of the `3`-sphere be the
union of an open subset `E` with the homology of the circle and of an open solid torus, the
image of a tube `T`, whose core is the complement of `E`.  Then the complement of a point of
the core has the homology of a point: it is the union of `E` and of a slab of the solid torus,
a ball, and the meridian of the slab generates the first homology of `E`. -/
theorem hasHomologyOfPoint_compl_core_point {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {K : Knot.Link (𝓡 3) N 1} (T : Knot.Tube K)
    {E : Set N} (hE : IsOpen E) (hET : E ∪ Set.range (T 0) = Set.univ)
    (hmem : ∀ t w, T 0 (t, w) ∈ E ↔ w ≠ 0) (h₁E : HasHomologyOfSphere R 1 ↥E)
    (h₃ : HasHomologyOfSphere R 3 N) : HasHomologyOfPoint R ↥({T 0 (0, 0)}ᶜ : Set N) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact hasHomologyOfPoint_of_subsingleton R _
  have hpi := Real.pi_pos
  set G : ModuleCat.{v} R := ModuleCat.of R (ULift.{0} R) with hG
  -- the slab `V'` of the solid torus `V`, and its part `U ∩ V'` off the core
  set D₁ : Set (ℝ × ℂ) := Set.Ioo 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℂ) with hD₁
  set D₂ : Set (ℝ × ℂ) := Set.Ioo 0 (2 * Real.pi) ×ˢ ({0}ᶜ : Set ℂ) with hD₂
  have hD₁o : IsOpen D₁ := isOpen_Ioo.prod isOpen_univ
  have hD₂o : IsOpen D₂ := isOpen_Ioo.prod isOpen_compl_singleton
  have hD₂₁ : D₂ ⊆ D₁ := Set.prod_mono subset_rfl (Set.subset_univ _)
  have hab : 2 * Real.pi - 0 ≤ 2 * Real.pi := by linarith
  have hV : IsOpen (Set.range (T 0)) := (T.isOpenMap 0).isOpen_range
  have hV' : IsOpen (T 0 '' D₁) := T.isOpenMap 0 _ hD₁o
  have hV'V : T 0 '' D₁ ⊆ Set.range (T 0) := Set.image_subset_range _ _
  have hW : E ∩ T 0 '' D₁ = T 0 '' D₂ := by
    ext x
    constructor
    · rintro ⟨hx, ⟨t, w⟩, hp, rfl⟩
      exact ⟨(t, w), ⟨hp.1, (hmem t w).1 hx⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, hp, rfl⟩
      exact ⟨(hmem t w).2 hp.2, (t, w), hD₂₁ hp, rfl⟩
  -- the homology of the pieces
  have hV'pt : HasHomologyOfPoint R ↥(T 0 '' D₁) := by
    have : ContractibleSpace ↥D₁ :=
      ((convex_Ioo 0 (2 * Real.pi)).prod convex_univ).contractibleSpace
        ⟨(Real.pi, 0), ⟨⟨hpi, by linarith⟩, trivial⟩⟩
    exact (hasHomologyOfPoint_congr R (T.imageHomeomorph 0 hab hD₁o subset_rfl)).1
      (hasHomologyOfPoint_of_contractibleSpace R _)
  have hC : HasHomologyOfSphere R 1 ↥({0}ᶜ : Set ℂ) := hasHomologyOfSphere_one_compl_zero_complex R
  have hW₁ : HasHomologyOfSphere R 1 ↥(E ∩ T 0 '' D₁) := by
    have : ContractibleSpace ↥(Set.Ioo 0 (2 * Real.pi)) :=
      (convex_Ioo 0 (2 * Real.pi)).contractibleSpace ⟨Real.pi, hpi, by linarith⟩
    obtain ⟨c⟩ := ContractibleSpace.hequiv ↥(Set.Ioo 0 (2 * Real.pi)) Unit
    have e : ↥D₂ ≃ₜ ↥(E ∩ T 0 '' D₁) :=
      (T.imageHomeomorph 0 hab hD₂o hD₂₁).trans (Homeomorph.setCongr hW.symm)
    exact HasHomologyOfSphere.of_homotopyEquiv R
      ((((Homeomorph.Set.prod _ _).toHomotopyEquiv.trans
        (c.prodCongr (ContinuousMap.HomotopyEquiv.refl _))).trans
          (Homeomorph.punitProd _).toHomotopyEquiv).symm.trans e.toHomotopyEquiv) hC
  have hV₁ : HasHomologyOfSphere R 1 ↥(Set.range (T 0)) := by
    obtain ⟨c⟩ := T.nonempty_homotopyEquiv_range_circle 0
    exact HasHomologyOfSphere.of_homotopyEquiv R c.symm (hasHomologyOfSphere_one_circle R)
  obtain ⟨-, ⟨eU⟩, zU⟩ := (hasHomologyOfSphere_iff R one_ne_zero _).1 h₁E
  obtain ⟨-, ⟨eV⟩, -⟩ := (hasHomologyOfSphere_iff R one_ne_zero _).1 hV₁
  obtain ⟨-, ⟨eC⟩, -⟩ := (hasHomologyOfSphere_iff R one_ne_zero _).1 hC
  obtain ⟨-, ⟨eW⟩, zW⟩ := (hasHomologyOfSphere_iff R one_ne_zero _).1 hW₁
  obtain ⟨-, -, zN⟩ := (hasHomologyOfSphere_iff R (by norm_num : 3 ≠ 0) _).1 h₃
  have zV' := ((hasHomologyOfPoint_iff R _).1 hV'pt).2
  have : PathConnectedSpace ↥(E ∩ T 0 '' D₁) :=
    HasHomologyOfSphere.pathConnectedSpace R one_ne_zero hW₁
  -- the meridian circles of the slab, and the disc coordinate
  let s : C(↥({0}ᶜ : Set ℂ), ↥(E ∩ T 0 '' D₁)) :=
    ⟨fun w => ⟨T 0 (Real.pi, w), (hmem _ _).2 w.2,
      (Real.pi, w), ⟨⟨hpi, by linarith⟩, trivial⟩, rfl⟩,
      ((T.continuous 0).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hr : ∀ x : ↥(E ∩ Set.range (T 0)), T.discCoord 0 ⟨x.1, x.2.2⟩ ∈ ({0}ᶜ : Set ℂ) := by
    rintro ⟨x, hx, ⟨t, w⟩, rfl⟩
    have h := T.discCoord_rangeMap 0 (t, w)
    rw [Knot.Tube.rangeMap] at h
    rw [Set.mem_compl_iff, Set.mem_singleton_iff, h]
    exact (hmem t w).1 hx
  let r : C(↥(E ∩ Set.range (T 0)), ↥({0}ᶜ : Set ℂ)) :=
    ⟨fun x => ⟨T.discCoord 0 ⟨x.1, x.2.2⟩, hr x⟩,
      ((T.continuous_discCoord 0).comp
        (continuous_inclusion (Set.inter_subset_right : E ∩ Set.range (T 0) ⊆ _))).subtype_mk _⟩
  have hrs : ∀ c, r ⟨(s c : N), (s c).2.1, hV'V (s c).2.2⟩ = c := fun c =>
    Subtype.ext (T.discCoord_rangeMap 0 (Real.pi, c))
  -- the two Mayer-Vietoris arguments
  have z : ∀ (n : ℕ) (X : Type) [TopologicalSpace X], Subsingleton (singularHomology R n X) →
      IsZero (((singularHomologyFunctor (ModuleCat.{v} R) n).obj G).obj (TopCat.of X)) :=
    fun n X _ _ => ModuleCat.isZero_of_subsingleton (singularHomology R n X)
  have hφ := SingularHomology.surjective_map_subspaceInclusion_of_isZero G hE hV hET hV'V
    (z 1 N (zN 1 one_ne_zero (by norm_num))) (z 2 N (zN 2 (by norm_num) (by norm_num)))
    (z 1 _ (zV' 1 one_ne_zero)) eU eV eC s r hrs
  have key := SingularHomology.isZero_union_of_surjective_map_subspaceInclusion G hE hV'
    (fun n hn => z n _ (zU n (by omega) (by omega))) (fun n hn => z n _ (zV' n (by omega)))
    (fun n hn => z n _ (zW n (by omega) (by omega))) eU eW hφ
  -- the union of `E` and the slab is the complement of the point
  have hX : E ∪ T 0 '' D₁ = ({T 0 (0, 0)}ᶜ : Set N) := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hx | ⟨⟨t, w⟩, hp, rfl⟩) h0
      · rw [h0] at hx
        exact (hmem 0 0).1 hx rfl
      · obtain ⟨-, -, k, hk⟩ := T.apply_eq_iff.1 h0
        have ht : 0 < t ∧ t < 2 * Real.pi := hp.1
        have h1 : (0 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [ht.1]
        have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
        have h3 : (0 : ℝ) < k := lt_of_mul_lt_mul_right h1 (by positivity)
        have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
        have h5 : 0 < k := by exact_mod_cast h3
        have h6 : k < 1 := by exact_mod_cast h4
        omega
    · intro hx
      by_contra hcon
      rw [not_or] at hcon
      have hxV : x ∈ Set.range (T 0) := by
        have : x ∈ E ∪ Set.range (T 0) := hET ▸ Set.mem_univ x
        exact this.resolve_left hcon.1
      obtain ⟨⟨t, w⟩, rfl⟩ := hxV
      have hw : w = 0 := by
        by_contra hw
        exact hcon.1 ((hmem t w).2 hw)
      subst hw
      have e1 : T 0 (t, 0) = T 0 (t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), 0) := by
        rw [← T.apply_add_int_mul 0 (t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi))
          ⌊t / (2 * Real.pi)⌋ 0, sub_add_cancel]
      have h0 : 0 ≤ t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1
          (Int.floor_le (t / (2 * Real.pi)))
        linarith
      have h1 : t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) < 2 * Real.pi := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1
          (Int.lt_floor_add_one (t / (2 * Real.pi)))
        linarith
      rcases h0.eq_or_lt with h | h
      · exact hx (by rw [e1, ← h])
      · exact hcon.2 ⟨(_, 0), ⟨⟨h, h1⟩, trivial⟩, e1.symm⟩
  have hpc : PathConnectedSpace ↥(E ∪ T 0 '' D₁) := by
    have h1 : IsPathConnected E := isPathConnected_iff_pathConnectedSpace.2
      (HasHomologyOfSphere.pathConnectedSpace R one_ne_zero h₁E)
    have h2 : IsPathConnected (T 0 '' D₁) := isPathConnected_iff_pathConnectedSpace.2
      (HasHomologyOfPoint.pathConnectedSpace R hV'pt)
    exact isPathConnected_iff_pathConnectedSpace.1
      (h1.union h2 ⟨(s ⟨1, one_ne_zero⟩ : N), (s ⟨1, one_ne_zero⟩).2.1, (s ⟨1, one_ne_zero⟩).2.2⟩)
  refine (hasHomologyOfPoint_congr R (Homeomorph.setCongr hX)).1 ((hasHomologyOfPoint_iff R _).2
    ⟨singularHomology_zero_of_pathConnectedSpace R _, fun n hn => ?_⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ModuleCat.subsingleton_of_isZero (key m)

/-- Example: the complement of a point in a homology sphere obtained by surgery.  Let `N` be
obtained by an oriented Dehn surgery along a tube of a knot in a `3`-manifold homeomorphic to
the `3`-sphere, path-connected and with vanishing first homology with coefficients in `R`, so
that `N` has the `R`-homology of the `3`-sphere.  Then the complement of a point of the core of
the new solid torus has the `R`-homology of a point; and if this complement is simply
connected, so is `N`. -/
theorem exists_hasHomologyOfPoint_compl_singleton_of_isOrientedDehnSurgery {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (e₀ : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    {T : Knot.Tube K} {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery oY T p q oN) [PathConnectedSpace N]
    (hN : Subsingleton (singularHomology R 1 N)) :
    ∃ x : N, HasHomologyOfPoint R ↥({x}ᶜ : Set N) ∧
      (SimplyConnectedSpace ↥({x}ᶜ : Set N) → SimplyConnectedSpace N) := by
  have h₃ := hasHomologyOfSphere_three_of_isOrientedDehnSurgery R e₀ hs hN
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hh : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  -- the complement of the knot is a homology circle
  obtain ⟨γ, hγ, hγr⟩ := (K.periodic 0).exists_circle_map (K.contMDiff 0).continuous
    fun s t hst => (K.injective hst).2
  have hKc : (K.complement : Set Y) = (Set.range γ)ᶜ := by
    rw [Knot.Tube.coe_complement_eq_compl_range K, hγr]
  have h₁U : HasHomologyOfSphere R 1 ↥(Set.range e) :=
    (hasHomologyOfSphere_congr R
      (he.isEmbedding.toHomeomorph.symm.trans (Homeomorph.setCongr hKc))).2
      (hasHomologyOfSphere_one_knotCompl R e₀ γ hγ)
  -- its image misses exactly the core of the new solid torus
  have hmem : ∀ t w, T' 0 (t, w) ∈ Set.range e ↔ w ≠ 0 := by
    intro t w
    rw [hT' 0]
    constructor
    · rintro hm rfl
      exact Manifold3.SurgeryData.core_notMem_range he.isInducing hh hglue 0 t hm
    · intro hw
      obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
      exact ⟨_, (Manifold3.SurgeryData.apply_exp hglue 0 t u θ).symm⟩
  have hUV : Set.range e ∪ Set.range (T' 0) = Set.univ := by
    have hV' : Set.range (T' 0) = Set.range (h 0) := by
      congr 1
      funext x
      exact hT' 0 x
    rw [hV', ← hcov]
    congr 1
    ext m
    simp only [Set.mem_iUnion]
    exact ⟨fun hm => ⟨0, hm⟩, fun ⟨i, hm⟩ => by rwa [Subsingleton.elim i 0] at hm⟩
  exact ⟨T' 0 (0, 0), hasHomologyOfPoint_compl_core_point R T' he.isOpen_range hUV hmem h₁U h₃,
    T'.simplyConnectedSpace_of_compl_core_point 0⟩

/-- Example: a space with the integral homology of a point that is not contractible.  Let `N`
be the closed `3`-manifold obtained by the surgery with coefficient `1` on the trefoil
`T(2, 3)` of the `3`-sphere, measured in the zero-framed tube of the knot, a surgery description
of the Poincaré homology sphere `Σ(2, 3, 5)`.  The complement of a point of `N` has the integral
homology of a point in every degree, but it is not simply connected, so it is not
contractible. -/
theorem exists_hasHomologyOfPoint_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (x : N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1) oN ∧
        CompactSpace N ∧ HasHomologyOfPoint ℤ ↥({x}ᶜ : Set N) ∧
          ¬ SimplyConnectedSpace ↥({x}ᶜ : Set N) ∧ ¬ ContractibleSpace ↥({x}ᶜ : Set N) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH, hns, -⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h
  have : ConnectedSpace N := hH.2.2.2.2.1
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  obtain ⟨x, hx, hx'⟩ := exists_hasHomologyOfPoint_compl_singleton_of_isOrientedDehnSurgery ℤ
    (Homeomorph.refl _) hs hH.2.2.2.2.2
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, oN, x, hs, hH.2.2.1, hx,
    fun hsc => hns (hx' hsc), fun hc => hns (hx' inferInstance)⟩

end Puncture

section Link

open scoped Manifold

/-- Link with `Manifold3.IsIntegralHomologySphere`: a closed `3`-manifold with the integral
homology of the `3`-sphere is an integral homology sphere in the sense of that definition,
which asks for a closed connected `3`-manifold with trivial first homology. -/
theorem HasHomologyOfSphere.isIntegralHomologySphere {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] (h3 : Module.finrank ℝ E = 3) [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] (h : HasHomologyOfSphere ℤ 3 M) :
    Manifold3.IsIntegralHomologySphere I M :=
  have := HasHomologyOfSphere.pathConnectedSpace ℤ (by norm_num : 3 ≠ 0) h
  ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    HasHomologyOfSphere.subsingleton_singularHomology_one ℤ (by norm_num) h⟩

/-- Link with `Manifold3.IsIntegralHomologySphere`, converse in low degrees: an integral
homology sphere in the sense of that definition has the homology of the `3`-sphere in degrees
zero and one.  (In the remaining degrees the converse is Poincaré duality.) -/
theorem singularHomology_of_isIntegralHomologySphere {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] (h : Manifold3.IsIntegralHomologySphere I M) :
    ∀ n ≤ 1, Nonempty (singularHomology ℤ n M ≃ₗ[ℤ]
      singularHomology ℤ n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) := by
  have := h.2.2.2.2.1
  have hM : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have hS : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    HasHomologyOfSphere.pathConnectedSpace ℤ (by norm_num : 3 ≠ 0)
      (hasHomologyOfSphere_sphere ℤ 3)
  intro n hn
  interval_cases n
  · exact ⟨(singularHomology_zero_of_pathConnectedSpace ℤ M).some.trans
      (singularHomology_zero_of_pathConnectedSpace ℤ _).some.symm⟩
  · have : Subsingleton (singularHomology ℤ 1 M) := h.2.2.2.2.2
    have := subsingleton_singularHomology_one_sphere ℤ (d := 3) (by norm_num)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Link

end AlgebraicTopology
