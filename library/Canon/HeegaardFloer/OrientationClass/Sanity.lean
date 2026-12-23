import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircle
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleBigons
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the difference of two systems of orientations

* A homomorphism from the maps to the circle to `{1, -1}` takes the same value on homotopic maps,
  so it is a homomorphism on `H¹(M; ℤ)`.
* On the diagram of genus zero of the sphere some periodic class with a dual map has a framed
  operator, and there two systems of difference one orient it alike.
* Differences compose, and systems that are equivalent have difference one.
* A difference reverses the compared classes where it is `-1`, and then the systems are not
  equivalent.
* On the diagram of genus one of `S² × S¹` with two generators two systems have exactly one
  difference, every homomorphism is the difference from a given system, and the equivalent systems
  are those with difference one: for every basepoint, also for one in a bigon, where only classes
  of domain zero avoid it.
-/

namespace HeegaardFloer.OrientationClassSanity

open scoped Manifold ContDiff
open Set

/-- A map to the circle that lifts to the line is a square, so it goes to one. -/
theorem map_exp_eq_one {X : Type*} [TopologicalSpace X] (δ : C(X, Circle) →* ℤˣ) (f : C(X, ℝ)) :
    δ (Circle.exp.comp f) = 1 := by
  have h : Circle.exp.comp f =
      Circle.exp.comp ((1 / 2 : ℝ) • f) * Circle.exp.comp ((1 / 2 : ℝ) • f) := by
    ext x
    simp [← Circle.exp_add]
    congr 1
    ring
  rw [h, map_mul, Int.units_mul_self]

/-- A homomorphism to `{1, -1}` takes the same value on homotopic maps. -/
theorem map_eq_of_homotopic {X : Type*} [TopologicalSpace X] (δ : C(X, Circle) →* ℤˣ)
    {θ θ' : C(X, Circle)} (h : θ.Homotopic θ') : δ θ = δ θ' := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × X, Circle) := ⟨fun a => H a * (θ a.2)⁻¹, by fun_prop⟩
  have h0 : ∀ a : X, K (0, a) = Circle.exp ((0 : C(X, ℝ)) a) := fun a => by
    simp [K]
  let L := Circle.isCoveringMap_exp.liftHomotopy K 0 h0
  let f : C(X, ℝ) := L.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X))
  have hf : θ' * θ⁻¹ = Circle.exp.comp f := by
    ext x
    have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K 0 h0) (1, x)
    simpa [f, L, K] using (congrArg Subtype.val this).symm
  have := map_exp_eq_one δ f
  rw [← hf, map_mul, map_inv] at this
  exact (mul_inv_eq_one.1 this).symm

/-- Example: on the diagram of genus zero of the sphere some periodic class with domain zero and
constant dual map has a framed operator; two systems with difference one orient it alike. -/
theorem exists_hasOrientationDifference_sphereDiagram :
    ∃ (or : SphereDiagram.analyticDiagram.Orientations)
      (x : SphereDiagram.analyticDiagram.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ SphereDiagram.analyticDiagram.lower))
        (torus (Set.range ∘ SphereDiagram.analyticDiagram.upper))
        (x : SphereDiagram.analyticDiagram.SymProduct) x)
      (J : SphereDiagram.analyticDiagram.StructurePath)
      (r : StripRep (SphereDiagram.analyticDiagram.genus + 1 - 1)
        SphereDiagram.analyticDiagram.SymProduct)
      (b : StripBorder (SphereDiagram.analyticDiagram.genus + 1 - 1))
      (θ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, Circle)),
      HasClassMultiplicity SymmetricProductSpace.mk
          (Set.range ∘ SphereDiagram.analyticDiagram.lower)
          (Set.range ∘ SphereDiagram.analyticDiagram.upper)
          SphereDiagram.analyticDiagram.basepoint φ 0 ∧
      (∀ p : SphereDiagram.analyticDiagram.Surface,
        p ∉ (⋃ i, Set.range (SphereDiagram.analyticDiagram.lower i)) ∪
            ⋃ i, Set.range (SphereDiagram.analyticDiagram.upper i) →
        HasClassMultiplicity SymmetricProductSpace.mk
          (Set.range ∘ SphereDiagram.analyticDiagram.lower)
          (Set.range ∘ SphereDiagram.analyticDiagram.upper) p φ 0) ∧
      HasChernPairing.IsDual SphereDiagram.analyticDiagram.lowerBody
        SphereDiagram.analyticDiagram.upperBody
        (fun i => SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.lower i)
        (fun i => SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.upper i)
        (fun _ => 0) (fun y => (θ y : ℂ)) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk SphereDiagram.analyticDiagram.nearDiagonal
          SphereDiagram.analyticDiagram.metric J ∧ r.IsOver φ ∧
      b.IsFraming (r.operator J) (stripSections (SphereDiagram.analyticDiagram.genus + 1 - 1))
          (stripTargets (SphereDiagram.analyticDiagram.genus + 1 - 1))
          (stripForms (SphereDiagram.analyticDiagram.genus + 1 - 1)) ∧
      AnalyticDiagram.HasOrientationDifference or or Set.univ 1 := by
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let x : SphereDiagram.analyticDiagram.Generator :=
    ⟨SymmetricProductSpace.mk fun k => k.elim0,
      ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
      fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩
  let J : SphereDiagram.analyticDiagram.StructurePath := fun _ _ =>
    ContinuousLinearMap.id ℝ (Fin 0 → ℂ)
  obtain ⟨φ, r, b, hr, hb⟩ := PointOrientation.exists_isFraming_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl x J
  obtain ⟨or⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  have hm : ∀ p : SphereDiagram.analyticDiagram.Surface, HasClassMultiplicity
      SymmetricProductSpace.mk (Set.range ∘ SphereDiagram.analyticDiagram.lower)
      (Set.range ∘ SphereDiagram.analyticDiagram.upper) p φ 0 := fun p => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
    exact ⟨u, hu, rfl, ∅, 0,
      fun z _ => ⟨fun ⟨_, _, k, _⟩ => k.elim0, fun h => absurd h (by simp)⟩,
      fun z h => absurd h (by simp), by simp⟩
  refine ⟨or, x, φ, J, r, b, 1, hm _, fun p _ => hm p, ?_,
    PointOrientation.isNearlySymmetricPathFor_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _ J, hr, hb,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ => 0, fun _ => 0,
    ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    continuousOn_const, continuousOn_const, fun _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {G : Set D.Generator}

/-- Differences multiply. -/
theorem hasOrientationDifference_mul {or or' or'' : D.Orientations} {δ δ' : C(M, Circle) →* ℤˣ}
    (h : AnalyticDiagram.HasOrientationDifference or or' G δ)
    (h' : AnalyticDiagram.HasOrientationDifference or' or'' G δ') :
    AnalyticDiagram.HasOrientationDifference or or'' G (δ' * δ) :=
  fun x hx φ P θ h0 h1 h2 J h3 r h4 b h5 => by
    rw [h' x hx φ P θ h0 h1 h2 J h3 r h4 b h5, h x hx φ P θ h0 h1 h2 J h3 r h4 b h5,
      MonoidHom.mul_apply, Units.val_mul, mul_assoc]

/-- The difference of a system with itself is one on every class that is met. -/
theorem apply_eq_one_of_self {or : D.Orientations} {δ : C(M, Circle) →* ℤˣ}
    (h : AnalyticDiagram.HasOrientationDifference or or G δ) {x : D.Generator} (hx : x ∈ G)
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x} {J : D.StructurePath}
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} {b : StripBorder (D.genus + 1 - 1)}
    {P : M → ℤ} {θ : C(M, Circle)}
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ 0)
    (h1 : ∀ p : D.Surface, p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ i, Set.range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        p φ (P (D.inclusion p)))
    (h2 : HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P fun y => (θ y : ℂ))
    (h3 : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (h4 : r.IsOver φ)
    (h5 : b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1))) :
    δ θ = 1 := by
  have e := h x hx φ P θ (Or.inl h0) h1 h2 J h3 r h4 b h5
  rcases Int.units_eq_one_or (δ θ) with d | d
  · exact d
  · rcases or.sign_eq_one_or φ J r b h3 h4 h5 with s | s <;> simp [d, s] at e

/-- Equivalent systems have difference one. -/
theorem hasOrientationDifference_one_of_areEquivalent {or or' : D.Orientations}
    (h : D.AreEquivalent or or' G) :
    AnalyticDiagram.HasOrientationDifference or or' G 1 :=
  fun x hx φ _ θ h0 _ _ J h3 r h4 b h5 => by
    rw [MonoidHom.one_apply, Units.val_one, one_mul]
    exact (h x hx φ J r b h0 h3 h4 h5).symm

/-- Where `δ θ = -1` the second system reverses the compared class: every periodic one, and in
genus one every class at the generator. -/
theorem sign_eq_neg_of_compared {or or' : D.Orientations}
    {δ : C(M, Circle) →* ℤˣ} (h : AnalyticDiagram.HasOrientationDifference or or' G δ)
    {x : D.Generator} (hx : x ∈ G)
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x} {J : D.StructurePath}
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} {b : StripBorder (D.genus + 1 - 1)}
    {P : M → ℤ} {θ : C(M, Circle)} (hδ : δ θ = -1) (h0 : D.IsComparedClass x φ)
    (h1 : ∀ p : D.Surface, p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ i, Set.range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        p φ (P (D.inclusion p)))
    (h2 : HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P fun y => (θ y : ℂ))
    (h3 : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (h4 : r.IsOver φ)
    (h5 : b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1))) :
    CoherentOrientation.sign or' φ J r b = -CoherentOrientation.sign or φ J r b := by
  rw [h x hx φ P θ h0 h1 h2 J h3 r h4 b h5, hδ, Units.val_neg, Units.val_one, neg_one_mul]

/-- Systems whose difference is `-1` on the dual map of a framed periodic class are not
equivalent: equivalence is not the trivial relation wherever such a pair exists. -/
theorem not_areEquivalent_of_difference {or or' : D.Orientations}
    {δ : C(M, Circle) →* ℤˣ} (h : AnalyticDiagram.HasOrientationDifference or or' G δ)
    {x : D.Generator} (hx : x ∈ G)
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x} {J : D.StructurePath}
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} {b : StripBorder (D.genus + 1 - 1)}
    {P : M → ℤ} {θ : C(M, Circle)} (hδ : δ θ = -1) (h0 : D.IsComparedClass x φ)
    (h1 : ∀ p : D.Surface, p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ i, Set.range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        p φ (P (D.inclusion p)))
    (h2 : HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P fun y => (θ y : ℂ))
    (h3 : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (h4 : r.IsOver φ)
    (h5 : b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1))) :
    ¬ D.AreEquivalent or or' G := by
  intro he
  have e := he x hx φ J r b h0 h3 h4 h5
  rw [sign_eq_neg_of_compared h hx hδ h0 h1 h2 h3 h4 h5] at e
  rcases CoherentOrientation.sign_eq_one_or or φ J r b h3 h4 h5 with s | s <;> omega

/-- A difference is realised: twisting by a character that is `δ θ` on each class with a map `θ`
dual to its domain gives a system of difference `δ`. -/
theorem hasOrientationDifference_twist (or : D.Orientations) (δ : C(M, Circle) →* ℤˣ)
    (χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y → ℤˣ) (hglue hsphere)
    (hδ : ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) (x : D.SymProduct) x) (P : M → ℤ) (θ : C(M, Circle)),
      (∀ p : D.Surface, p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ i, Set.range (D.upper i) →
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          p φ (P (D.inclusion p))) →
      HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) P (fun y => (θ y : ℂ)) → χ φ = δ θ) :
    AnalyticDiagram.HasOrientationDifference or
      (FloerAnalysis.Orientation.twist or χ hglue hsphere) G δ :=
  fun x hx φ P θ _ h1 h2 J _ r _ b _ =>
    congrArg (fun k : ℤˣ => (k : ℤ) * CoherentOrientation.sign or φ J r b) (hδ x hx φ P θ h1 h2)

section SphereCircle

open FloerAnalysis FurtherTheory.OrientationSystems

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **Two systems have exactly one difference** on the diagram of genus one of `S² × S¹` with two
generators, for every basepoint off the curves. -/
theorem existsUnique_sphereCircle {z : AngleTorus} (hz)
    (or or' : (SphereCircleFinger.diagram (z := z) hz).Orientations) :
    ∃! δ : C(SphereCircleModel.Space, Circle) →* ℤˣ,
      AnalyticDiagram.HasOrientationDifference or or' univ δ :=
  (SphereCircle.nonempty_generator_and_diskClass hz).1.elim fun x =>
    SphereCircle.existsUnique_hasOrientationDifference ⟨x, mem_univ x⟩ or or'

/-- **Every homomorphism is the difference from a given system** there. -/
theorem exists_sphereCircle {z : AngleTorus} (hz)
    (or : (SphereCircleFinger.diagram (z := z) hz).Orientations)
    (δ : C(SphereCircleModel.Space, Circle) →* ℤˣ) :
    ∃ or', AnalyticDiagram.HasOrientationDifference or or' univ δ :=
  SphereCircle.exists_hasOrientationDifference or univ δ

/-- **A difference that is not one**: on a diagram of `S² × S¹` two systems have a difference that
is `-1` at a map dual to a domain. -/
theorem exists_difference_eq_neg_one :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (or or' : D.Orientations)
      (δ : C(SphereCircleModel.Space, Circle) →* ℤˣ) (P : SphereCircleModel.Space → ℤ)
      (θ : C(SphereCircleModel.Space, Circle)), 0 < D.genus ∧ Nonempty D.Generator ∧
      HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) P (fun y => (θ y : ℂ)) ∧
      δ θ = -1 ∧ AnalyticDiagram.HasOrientationDifference or or' univ δ := by
  have hz := SphereCircleFinger.inclusion_torusBasepoint_mem
  obtain ⟨or⟩ := (SphereCircle.diagram hz).nonempty_orientations
  obtain ⟨or', h⟩ := exists_sphereCircle hz or (SphereCircle.signHom (-1))
  refine ⟨SphereCircle.diagram hz, or, or', _, SphereCircleFinger.bigons, SphereCircle.projection,
    SphereCircle.genus_pos hz, (SphereCircle.nonempty_generator_and_diskClass hz).1, ?_,
    SphereCircle.signHom_projection _, h⟩
  rw [(SphereCircle.inclusion_comp_curves hz).1, (SphereCircle.inclusion_comp_curves hz).2]
  have hd : Circle.degree (SphereCircle.projection.comp SphereCircle.fibre) = 1 := Circle.degree_id
  exact SphereCircle.isDual_iff.2 ⟨0, fun y _ => by rw [hd, one_mul, zero_add]⟩

/-- **The basepoint in a bigon**: `S² × S¹` has a diagram on which every class from a generator to
itself that avoids the basepoint has domain zero, and yet two systems have exactly one
difference. -/
theorem exists_existsUnique_difference :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation, 0 < D.genus ∧
      (∀ (x : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) x),
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ 0 →
        ∀ p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i), HasClassMultiplicity
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ 0) ∧
      ∀ or or' : D.Orientations, ∃! δ, AnalyticDiagram.HasOrientationDifference or or' univ δ := by
  have hz := SphereCircleFinger.inclusion_bigonBasepoint_mem
  refine ⟨SphereCircle.diagram hz, SphereCircle.genus_pos hz, fun x φ h p hp => ?_,
    existsUnique_sphereCircle hz⟩
  obtain ⟨m, hm⟩ := SphereCircle.exists_isDomain_mul hz φ
  have h0 : 0 = m * -1 := by
    rw [← SphereCircleFinger.bigons_bigonPoint.2, ← SphereCircleFinger.inclusion_bigonBasepoint]
    exact (hm _ basepoint_mem 0).1 h
  obtain rfl : m = 0 := by omega
  refine (hm p ?_ 0).2 (zero_mul _).symm
  simpa [offCurves, curveUnion] using hp

/-- The homomorphisms for `S² × S¹` are two, by their value at the projection to the circle. -/
theorem existsUnique_hom_sphereCircle (ε : ℤˣ) :
    ∃! δ : C(SphereCircleModel.Space, Circle) →* ℤˣ, δ ⟨Prod.snd, continuous_snd⟩ = ε :=
  ⟨SphereCircle.signHom ε, SphereCircle.signHom_projection ε, fun δ h => by
    rw [SphereCircle.eq_signHom δ]
    exact congrArg SphereCircle.signHom h⟩

/-- **Equivalent systems are those with difference one** there; so a system whose difference from
another is `-1` at the projection is not equivalent to it. -/
theorem areEquivalent_iff_sphereCircle {z : AngleTorus} (hz)
    (or or' : (SphereCircleFinger.diagram (z := z) hz).Orientations) :
    (SphereCircleFinger.diagram hz).AreEquivalent or or' univ ↔
      AnalyticDiagram.HasOrientationDifference or or' univ 1 :=
  (SphereCircle.nonempty_generator_and_diskClass hz).1.elim fun x =>
    SphereCircle.areEquivalent_iff ⟨x, mem_univ x⟩

/-- All generators there are those of one `Spin^c` structure. -/
theorem exists_spinGenerators_sphereCircle {z : AngleTorus} (hz) :
    ∃ s, (SphereCircleFinger.diagram (z := z) hz).spinGenerators s = univ :=
  SphereCircle.exists_spinGenerators_eq_univ hz

end SphereCircle

end HeegaardFloer.OrientationClassSanity
