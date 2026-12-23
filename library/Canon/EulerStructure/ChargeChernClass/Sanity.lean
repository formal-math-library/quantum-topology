import Canon.EulerStructure.Charge.Sanity
import Canon.EulerStructure.ChargeChernClass
import Canon.EulerStructure.Opposite.Sanity
import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianRelations
import Canon.Lemmas.FurtherTheory.ChargeChern.RegionClass
import Canon.Lemmas.FurtherTheory.ChargeChern.SurgeryFormula
import Canon.Lemmas.FurtherTheory.ChargeChern.ZeroSurgeryEuler
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Models.FurtherTheory.ChargeChern.SolidTorusClasses

/-!
# Tests for the Chern class of an Euler structure

* On every 3-manifold bounded by tori the opposite structure has the opposite class, a twist along
  a knot adds twice the class of the knot, and the class does not see the orientation.  First
  homology acts as a group, and a twist changes nothing on the boundary.
* The thickened torus has a structure with the class `0`.  The 2-torus and Euclidean space have no
  Chern classes.
* The solid torus, Turaev's Example 1.4: the core generates first homology, which acts on the
  structures freely and transitively.  Every structure has exactly one class, an odd multiple of the
  core, and each of these is the class of one structure.  A field that runs against the core has the
  class opposite to it.
* On a closed 3-manifold the class carries the structure of `-w` to that of `w`, along tubes of
  knots.  It is the Chern class of `Manifold3.IsChargeStructure.HasChernClassOn` for the region that
  is the whole manifold.
* On the 3-sphere every structure has the class `0` alone, however it is presented.
* On `S¹ × S²` first homology acts freely and transitively.  Every structure, presented or not, has
  exactly one class, the classes are the even ones, each of one structure, and some `c` is a class
  where `-c` and `0` are none.
* Turaev's formula (1.5.c) for surgery on a link in any closed 3-manifold: the class of the glued
  structure is that of the structure of the exterior less the cores of the solid tori.
* Surgery on a framed link of the 3-sphere with any number of components: the structure of the
  charge `k` has the class `∑ k_j t_j - ∑ h_j` of the meridians `t_j` and the cores `h_j`, which is
  `∑ (k_j - 1) t_j`.  So `2 - k` gives the opposite class, and charges with the same image in the
  homology of the manifold have a class in common.
* Surgery on the unknot framed by `m`: the meridian has the order `|m|`, and the charges `1` and
  `-1` give the classes `0` and `-2 t`.
* Surgery on the unknot framed by `0`, the manifold `S¹ × S²`: the structure of the charge `k` has
  the class `(k - 1) t` and no other.  So it vanishes for `k = 1` alone and is even, the angle
  around the unknot takes the value `k - 1` on it, and `2 - k` is the charge of the opposite.  The
  class `m t` carries the structure of the charge `k` to that of `k + 2 m`.
-/

noncomputable section

namespace Manifold3.ChargeChernClassSanity

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology

open IsChargeStructure Manifold3.UnknotSurgery
open FurtherTheory.IsEulerChernClass (HomologyAction IsTwist)
open Knot.SphereTube (wCoord)

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace.MetrizableSpace M] [SmoothEulerStructure.HasTorusBoundary I M]
  {o o' : Manifold.Orientation I M} {σ : SmoothEulerStructure I M}
  {c g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- Property. Both orientations give the same class. -/
theorem isEulerChernClass_orientation_iff :
    FurtherTheory.IsEulerChernClass o σ c ↔ FurtherTheory.IsEulerChernClass o' σ c :=
  Iff.rfl

/-- Property. The identity `c (σ⁻¹) = c (σ)⁻¹`, for manifolds bounded by tori. -/
theorem isEulerChernClass_conj (h : FurtherTheory.IsEulerChernClass o σ c) :
    FurtherTheory.IsEulerChernClass o σ.conj (-c) :=
  h.conj

/-- Property. The identity `c (h σ) = h² c (σ)`, for manifolds bounded by tori: a twist along a
knot adds twice the class of the knot. -/
theorem isEulerChernClass_twist {V : ℝ × ℂ → M} {γ : C(stdSimplex ℝ (Fin 2), M)}
    {u v : ∀ x : M, TangentSpace I x} {hu : SmoothEulerStructure.IsRelativeVectorField I u}
    (hv : SmoothEulerStructure.IsRelativeVectorField I v)
    (hγ : ∀ s, γ s = V (2 * Real.pi * (s : Fin 2 → ℝ) 1, 0))
    (hg : cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = g)
    (huv : IsTwist V u v)
    (h : FurtherTheory.IsEulerChernClass o (SmoothEulerStructure.mk u hu) c) :
    FurtherTheory.IsEulerChernClass o (SmoothEulerStructure.mk v hv) (c + (2 : ℤ) • g) :=
  h.add_two_smul (.of_isTwist hu hv hγ hg huv)

omit [FiniteDimensional ℝ E] [SmoothEulerStructure.HasTorusBoundary I M] in
/-- Property. First homology acts as a group: `0` fixes every structure, sums act one after the
other and the opposite class leads back. -/
theorem homologyAction_group {s t r : SmoothEulerStructure I M} :
    HomologyAction 0 s s ∧ (HomologyAction c s t → HomologyAction g t r →
      HomologyAction (c + g) s r) ∧ (HomologyAction c s t → HomologyAction (-c) t s) :=
  ⟨.zero s, fun h h' => h.trans h', fun h => h.symm⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace.MetrizableSpace M]
  [SmoothEulerStructure.HasTorusBoundary I M] in
/-- Property. A twist changes nothing on the boundary tori. -/
theorem isTwist_eqOn_boundary {V : ℝ × ℂ → M} {u v : ∀ x : M, TangentSpace I x}
    (huv : IsTwist V u v) : ∀ x ∈ I.boundary M, v x = u x := fun x hx =>
  huv.2.2 x fun p _ e => huv.1.notMem_boundary p (e ▸ hx)

/-- Failing example. The structures of the 2-torus have no Chern class, though some are their own
opposites: the dimension is two. -/
theorem not_isEulerChernClass_torus
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (τ : SmoothEulerStructure ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    ¬ FurtherTheory.IsEulerChernClass oT τ c := fun h => by
  have h1 := h.1.2
  rw [Module.finrank_prod, finrank_euclideanSpace_fin] at h1
  omega

/-- Failing example. The structures of Euclidean space have no Chern class: it is not compact. -/
theorem not_isEulerChernClass_euclideanSpace
    (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (τ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) :
    ¬ FurtherTheory.IsEulerChernClass oE τ c := fun h =>
  not_compactSpace_iff.2 inferInstance h.1.1

end General

section ThickenedTorus

attribute [local instance] SmoothEulerStructure.hasTorusBoundary_thickenedTorus

/-- Example. On the thickened torus `T² × [0, 1]`, a manifold bounded by two tori, the field
`(∂/∂x₀, (2 t - 1) ∂/∂t)` has the Chern class `0`. -/
theorem isEulerChernClass_thickenedTorus
    (oT : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 1)) (Manifold.FlatTorus 2 × unitInterval)) :
    FurtherTheory.IsEulerChernClass oT (SmoothEulerStructure.mk _
      (SmoothEulerStructure.isRelativeVectorField_cylinderField
        (SmoothEulerStructure.isRelativeVectorField_torusFrame (0 : Fin 2)))) 0 := by
  refine ⟨⟨inferInstance, by simp⟩, ?_⟩
  rw [SmoothEulerStructure.conj_mk_cylinderField_torusFrame]
  exact .zero _

end ThickenedTorus

section SolidTorus

open FurtherTheory.SolidTorusModel

attribute [local instance] SmoothEulerStructure.hasTorusBoundary_solidTorus

variable (oZ : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 2)) (Circle × Manifold.ClosedBall 2))
  {κ : C(stdSimplex ℝ (Fin 2), Circle × Manifold.ClosedBall 2)}
  (hκ : ∀ s, κ s = (Circle.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1), .mk 0 (by simp)))

include hκ

/-- Value. First homology of the solid torus is generated by the class of the core, freely. -/
theorem existsUnique_zsmul_core (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Manifold.ClosedBall 2))) :
    ∃! m : ℤ, c = m • cycleClass ℤ (singularChainComplexB ℤ (Circle × Manifold.ClosedBall 2)) 1
      (singularChainComplexB.ofSimplex ℤ 1 κ) := by
  obtain rfl : κ = longitude (.mk 0 (by simp)) := ContinuousMap.ext hκ
  exact existsUnique_zsmul_longitudeClass _ c

/-- Example. The solid torus, a manifold bounded by one torus: the field that runs against the core
there and outwards on the boundary has the class opposite to that of the core. -/
theorem exists_isEulerChernClass_neg_core :
    ∃ (u : ∀ x : Circle × Manifold.ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u),
      (∀ z : Circle, u (z, .mk 0 (by simp)) = (-Surface.circleTangent z, 0)) ∧
      FurtherTheory.IsEulerChernClass oZ (SmoothEulerStructure.mk u hu)
        (-cycleClass ℤ (singularChainComplexB ℤ (Circle × Manifold.ClosedBall 2)) 1
          (singularChainComplexB.ofSimplex ℤ 1 κ)) := by
  obtain rfl : κ = longitude (.mk 0 (by simp)) := ContinuousMap.ext hκ
  refine ⟨_, isRelativeVectorField_standardField (by norm_num), fun z => ?_,
    isEulerChernClass_standard_neg_one oZ _⟩
  refine Prod.ext ?_ ((ContinuousLinearEquiv.map_eq_zero_iff _).2 (smul_zero _))
  show (-1 * (1 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) : ℝ) • Surface.circleTangent z = _
  rw [norm_zero, zero_pow two_ne_zero, sub_zero, mul_one]
  exact neg_one_smul ℝ (Surface.circleTangent z)

/-- Value. The Chern classes of the solid torus are odd: every structure has exactly one class, and
it is an odd multiple of the class of the core. -/
theorem exists_isEulerChernClass_iff_eq_odd
    (τ : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × Manifold.ClosedBall 2)) :
    ∃ m : ℤ, ∀ c, FurtherTheory.IsEulerChernClass oZ τ c ↔
      c = (2 * m + 1) • cycleClass ℤ (singularChainComplexB ℤ (Circle × Manifold.ClosedBall 2)) 1
        (singularChainComplexB.ofSimplex ℤ 1 κ) := by
  obtain rfl : κ = longitude (.mk 0 (by simp)) := ContinuousMap.ext hκ
  obtain ⟨c, hc, h⟩ := existsUnique_isEulerChernClass (o := oZ) τ
  obtain ⟨m, rfl⟩ := exists_eq_odd_zsmul (.mk 0 (by simp)) hc
  exact ⟨m, fun c' => ⟨h c', fun e => (congrArg _ e).mpr hc⟩⟩

/-- Value. Every odd multiple of the class of the core is the Chern class of exactly one structure
of the solid torus. -/
theorem existsUnique_isEulerChernClass_odd (m : ℤ) : ∃! τ, FurtherTheory.IsEulerChernClass oZ τ
    ((2 * m + 1) • cycleClass ℤ (singularChainComplexB ℤ (Circle × Manifold.ClosedBall 2)) 1
      (singularChainComplexB.ofSimplex ℤ 1 κ)) := by
  obtain rfl : κ = longitude (.mk 0 (by simp)) := ContinuousMap.ext hκ
  exact FurtherTheory.SolidTorusModel.existsUnique_isEulerChernClass_odd _ m

omit hκ in
/-- Property. First homology acts on the structures of the solid torus freely and transitively:
every class carries a structure to exactly one, and exactly one class carries it to a given one. -/
theorem existsUnique_homologyAction_solidTorus
    (s : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × Manifold.ClosedBall 2)) :
    (∀ g, ∃! t, HomologyAction g s t) ∧
      ∀ t, ∃! g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Manifold.ClosedBall 2)),
          HomologyAction g s t := by
  refine ⟨fun g => FurtherTheory.SolidTorusModel.existsUnique_homologyAction g s, fun t => ?_⟩
  obtain ⟨g, hg⟩ := exists_homologyAction s t
  exact ⟨g, hg, fun g' h => eq_of_homologyAction h hg⟩

end SolidTorus

section Closed

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {σ : SmoothEulerStructure (𝓡 3) M}
  {c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- Property. On a 3-manifold without boundary the twists are those of
`Manifold3.IsChargeStructure.IsTwistOn` along the knots with a tube, on the region which is the
whole manifold. -/
theorem isTwist_iff_isTwistOn {l : Knot.Link (𝓡 3) M 1} (V : Knot.Tube l)
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} : IsTwist (V 0) u v ↔ IsTwistOn univ V u v :=
  FurtherTheory.IsEulerChernClass.isTwist_tube_iff V

/-- Property. On a closed 3-manifold the class of the structure of `w` carries the structure of
`-w` to it. -/
theorem isEulerChernClass_mk_iff [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {w : ∀ x : M, TangentSpace (𝓡 3) x} (hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w) :
    FurtherTheory.IsEulerChernClass o (SmoothEulerStructure.mk w hw) c ↔
      HomologyAction c (SmoothEulerStructure.mk (fun x => -w x) hw.neg)
        (SmoothEulerStructure.mk w hw) :=
  FurtherTheory.ChargeChern.isEulerChernClass_mk_iff hw

/-- Property. The relative Chern class `Manifold3.IsChargeStructure.HasChernClassOn` of the region
which is the whole manifold is the Chern class. -/
theorem isEulerChernClass_of_hasChernClassOn [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {l : Knot.Link (𝓡 3) M 1} {V : Knot.Tube l}
    {γ : C(stdSimplex ℝ (Fin 2), M)} {w : ∀ x : M, TangentSpace (𝓡 3) x}
    (hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w)
    (hγ : ∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) (h : HasChernClassOn ∅ univ V w) :
    FurtherTheory.IsEulerChernClass o (SmoothEulerStructure.mk w hw)
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ)) :=
  FurtherTheory.ChargeChern.isEulerChernClass_of_hasChernClassOn hw hγ h

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}

/-- Property. All presentations of a structure, on links of any number of components with any
framings, give the same classes. -/
theorem IsChargeChernClass.of_presentation (h : IsChargeChernClass o Tb φ k σ c) {n' : ℕ}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} {Tb' : Knot.Tube L'}
    {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k' : Fin n' → ℤ}
    (h' : IsChargeStructure o' Tb' φ' k' σ) : IsChargeChernClass o' Tb' φ' k' σ c :=
  ⟨h', h.2⟩

/-- The punctured solid tori of a tube miss the link. -/
theorem tube_mem_complement (j : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Tb j (t, w) ∈ L.complement := by
  rw [Knot.Link.mem_complement]
  intro i s h
  rw [← Tb.core] at h
  exact hw (Tb.injective h).2.1.symm

/-- The meridian of a component as a singular simplex of the manifold obtained by surgery. -/
theorem exists_meridianSimplex (h : IsChargeStructure o Tb φ k σ) :
    ∃ μ : Fin n → C(stdSimplex ℝ (Fin 2), M), ∀ j s,
      μ j s = φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))) := by
  obtain ⟨-, -, H, r, s, he, -⟩ := h.1
  have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 2) =>
      φ (Tb j (0, Complex.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1 * Complex.I))) := fun j =>
    he.continuous.comp (f := fun x : stdSimplex ℝ (Fin 2) =>
      (⟨_, tube_mem_complement j 0 (Complex.exp_ne_zero
        (2 * Real.pi * ((x : Fin 2 → ℝ) 1 : ℂ) * Complex.I))⟩ : L.complement))
      (((Tb.contMDiff j).continuous.comp (continuous_const.prodMk (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_apply 1).comp continuous_subtype_val))).mul continuous_const)))).subtype_mk
            _)
  exact ⟨fun j => ⟨_, hc j⟩, fun _ _ => rfl⟩

/-- Failing example. Euclidean space has no Chern class of a charge: it is not a surgery. -/
theorem not_isChargeChernClass_euclideanSpace
    {oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)}
    (τ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) :
    ¬ IsChargeChernClass oE Tb ψ k τ c :=
  fun h => not_isChargeStructure_euclideanSpace τ h.1

end Closed

section Sphere

/-- The first homology of the 3-sphere vanishes. -/
theorem eq_zero_sphere (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    c = 0 :=
  @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_sphere (C := ModuleCat.{0} ℤ)
      (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 1) (d := 3) one_ne_zero (by norm_num))) c 0

/-- Value. Every structure of the 3-sphere has the Chern class `0` and no other. -/
theorem isEulerChernClass_sphere_iff
    (σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    FurtherTheory.IsEulerChernClass (Manifold.sphereOrientation 3) σ c ↔ c = 0 := by
  refine ⟨fun _ => eq_zero_sphere c, ?_⟩
  rintro rfl
  rw [FurtherTheory.ChargeChern.isEulerChernClass_iff, SmoothEulerStructure.sphere_eq σ.conj σ]
  exact .zero σ

/-- Property. Every presentation of a structure of the 3-sphere, on any link with any framing,
gives the class `0` and no other. -/
theorem isChargeChernClass_sphere_iff {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {k : Fin n → ℤ} {σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsChargeStructure (Manifold.sphereOrientation 3) Tb φ k σ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    IsChargeChernClass (Manifold.sphereOrientation 3) Tb φ k σ c ↔ c = 0 :=
  ⟨fun ⟨_, _, hc⟩ => (isEulerChernClass_sphere_iff σ c).1 hc,
    fun hc => ⟨h, inferInstance, (isEulerChernClass_sphere_iff σ c).2 hc⟩⟩

/-- Example. The 3-sphere presented by the empty link, with the class `0`. -/
theorem isChargeChernClass_emptyLink (k : Fin 0 → ℤ) :
    IsChargeChernClass (Manifold.sphereOrientation 3) CGP.emptyTube id k
      (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) 0 :=
  (isChargeChernClass_sphere_iff (isChargeStructure_sphere k) 0).2 rfl

/-- Example. The 3-sphere presented by the unknot framed by `-1` with the charges `1` and `-1`, with
the class `0`. -/
theorem isChargeChernClass_unknot_neg_one (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeChernClass (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      UnknotSurgery.unknotTwist (fun _ => k)
      (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) 0 :=
  (isChargeChernClass_sphere_iff (isChargeStructure_unknot k hk) 0).2 rfl

end Sphere

section Surgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k k' : Fin n → ℤ}
  {σ σ' : SmoothEulerStructure (𝓡 3) M}

/-- Value. Turaev's formula (1.5.c), for framed links with any number of components: the structure
of the charge `k` has the Chern class `∑ (k_j - 1) t_j`, for the meridian classes `t_j`. -/
theorem isChargeChernClass_sum_meridians (h : IsChargeStructure o Tb φ k σ)
    (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    IsChargeChernClass o Tb φ k σ (∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ j))) :=
  FurtherTheory.ChargeChern.isChargeChernClass_sum h fun j s => (hμ j s).trans (by
    rw [Circle.coe_exp]
    push_cast
    rfl)

/-- Property. The formula (1.5.c) in its first form: the solid tori glued in have cores `K_j` whose
classes `h_j` are the images of the meridian classes `t_j`, and the image `∑ k_j t_j` of the class
of the exterior less `∑ h_j` is a Chern class. -/
theorem exists_isChargeChernClass_exterior_sub_cores (h : IsChargeStructure o Tb φ k σ) :
    ∃ (K : Knot.Link (𝓡 3) M n) (Tb' : Knot.Tube K), IsDirectedTube Tb φ Tb' ∧
      ∃ μ core : Fin n → C(stdSimplex ℝ (Fin 2), M),
        (∀ j s, μ j s =
          φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) ∧
        (∀ j s, core j s = K j (2 * Real.pi * (s : Fin 2 → ℝ) 1)) ∧
        (∀ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 (μ j)) =
          cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 (core j))) ∧
        IsChargeChernClass o Tb φ k σ
          ((∑ j, k j • cycleClass ℤ (singularChainComplexB ℤ M) 1
              (singularChainComplexB.ofSimplex ℤ 1 (μ j))) -
            ∑ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
              (singularChainComplexB.ofSimplex ℤ 1 (core j))) := by
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h
  have hc := isChargeChernClass_sum_meridians h μ hμ
  obtain ⟨-, -, -, K, Tb', -, -, -, -, -, hT, -⟩ := h
  let core : Fin n → C(stdSimplex ℝ (Fin 2), M) := fun j =>
    ⟨fun s => K j (2 * Real.pi * (s : Fin 2 → ℝ) 1), (K.contMDiff j).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  have hcore := fun j => FurtherTheory.ChargeChern.cycleClass_core_eq_meridian hT (j := j)
    (μ := μ j) (κ := core j) (fun s => (hμ j s).trans (by
      rw [Circle.coe_exp]
      push_cast
      rfl)) fun _ => rfl
  refine ⟨K, Tb', hT, μ, core, hμ, fun _ _ => rfl, hcore, ?_⟩
  have e : (∑ j, k j • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j))) -
      ∑ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (core j)) =
      ∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcore j, sub_zsmul, one_zsmul]
    exact sub_eq_add_neg _ _
  rw [e]
  exact hc

/-- Property. The charges `k` and `2 - k` of a framed link with any number of components give
opposite Chern classes. -/
theorem exists_isChargeChernClass_two_sub (h : IsChargeStructure o Tb φ k σ)
    (h' : IsChargeStructure o Tb φ (fun j => 2 - k j) σ') :
    ∃ c, IsChargeChernClass o Tb φ k σ c ∧
      IsChargeChernClass o Tb φ (fun j => 2 - k j) σ' (-c) := by
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h
  have e : ∀ {G : Type} [AddCommGroup G] (m : Fin n → G),
      ∑ j, (2 - k j - 1) • m j = -∑ j, (k j - 1) • m j := fun m => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_zsmul, neg_sub, sub_right_comm, show (2 : ℤ) - 1 = 1 from rfl]
  exact ⟨_, isChargeChernClass_sum_meridians h μ hμ,
    (congrArg (IsChargeChernClass o Tb φ (fun j => 2 - k j) σ') (e _)).mp
      (isChargeChernClass_sum_meridians h' μ hμ)⟩

/-- Property. The formula (1.5.c) for links in any closed 3-manifold `Y`, where `T'` are the solid
tori glued in, directed by the meridians, with the cores `K_j`: a structure `u` of the exterior with
the class of a knot `l`, glued with the distinguished structures of the solid tori, has the class of
`l` less those of the cores. -/
theorem isEulerChernClass_of_isGluedField [TopologicalSpace.MetrizableSpace M] {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {J : Knot.Link (𝓡 3) Y n} {T : Knot.Tube J} {ψ : Y → M}
    (hψ : IsSurgeryMap oY T 0 1 o ψ) {K : Knot.Link (𝓡 3) M n} {T' : Knot.Tube K}
    {s : Fin n → ℤ}
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      ψ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l} {u : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hu : HasChernClassOn (range fun i => collar T i 1) T.exterior V u)
    {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : ∀ y ∈ T.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y))
    (hu₁ : ∀ j, IsDistinguishedField T' j u₁) (hG : IsGluedField T' u₀ u₁ G)
    (hG' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G)
    {γ : C(stdSimplex ℝ (Fin 2), M)} {core : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = ψ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)))
    (hcore : ∀ j x, core j x = K j (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    FurtherTheory.IsEulerChernClass o (SmoothEulerStructure.mk G hG')
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) -
        ∑ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 (core j))) := by
  have := hψ.compactSpace_and_metrizableSpace.1
  exact (isEulerChernClass_mk_iff hG').2 (FurtherTheory.ChargeChern.homologyAction_of_isGluedField
    hψ hs hu hu₀ hu₁ hG hG' hγ hcore)

/-- Property. The class depends on the charge only through its image in the homology of `M`: charges
that differ by a combination of the rows of the linking matrix have a class in common. -/
theorem exists_isChargeChernClass_of_sub_eq_vecMul (h : IsChargeStructure o Tb φ k σ)
    (h' : IsChargeStructure o Tb φ k' σ') (v : Fin n → ℤ)
    (hv : k' - k = Matrix.vecMul v
      (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1)) :
    ∃ c, IsChargeChernClass o Tb φ k σ c ∧ IsChargeChernClass o Tb φ k' σ' c := by
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h
  have h0 := (FurtherTheory.ChargeChern.sum_smul_meridian_eq_zero_iff h.1 (μ := μ)
    (fun j s => (hμ j s).trans (by
      rw [Circle.coe_exp]
      push_cast
      rfl)) (k' - k)).2 ⟨v, hv⟩
  refine ⟨_, isChargeChernClass_sum_meridians h μ hμ, ?_⟩
  have e : ∀ {G : Type} [AddCommGroup G] (m : Fin n → G), ∑ j, (k' - k) j • m j = 0 →
      ∑ j, (k' j - 1) • m j = ∑ j, (k j - 1) • m j := fun m hm => by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, sub_sub_sub_cancel_right, Pi.sub_apply]
  exact (congrArg (IsChargeChernClass o Tb φ k' σ') (e _ h0)).mp
    (isChargeChernClass_sum_meridians h' μ hμ)

end Surgery

section LensSpace

open Knot.SphereTube (tube)

/-- Value. Surgery on the unknot framed by `m`, a lens space for `m ≠ 0`: the meridian `μ` has the
order `|m|` in first homology, and the charges `1` and `-1` present structures with the classes `0`
and `-2 μ`. -/
theorem exists_isChargeChernClass_lensSpace (m : ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (τ₁ τ₂ : SmoothEulerStructure (𝓡 3) N)
      (μ : C(stdSimplex ℝ (Fin 2), N)),
      (∀ s, μ s = ψ (tube m 0 (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) ∧
      (∀ a : ℤ, a • cycleClass ℤ (singularChainComplexB ℤ N) 1
        (singularChainComplexB.ofSimplex ℤ 1 μ) = 0 ↔ m ∣ a) ∧
      IsChargeChernClass oN (tube m) ψ (fun _ => 1) τ₁ 0 ∧
      IsChargeChernClass oN (tube m) ψ (fun _ => -1) τ₂
        ((-2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ N) 1
          (singularChainComplexB.ofSimplex ℤ 1 μ)) := by
  obtain ⟨N, i₁, i₂, i₃, oN, hN⟩ := exists_isOrientedDehnSurgery_sphere (tube m)
    (fun i => Knot.SphereTube.preserves_sphereOrientation m i) (p := 0) (q := 1)
    fun _ => isCoprime_one_right
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 oN).1 hN
  obtain ⟨τ₁, h₁⟩ := UnknotCharge.exists_isChargeStructure_zero_one hψ
  obtain ⟨v, hv, -, h₂⟩ := UnknotCharge.exists_isChargeStructure_zero_neg_one hψ
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h₁
  have e : ∀ {G : Type} [AddCommGroup G] (g : Fin 1 → G) (a b : ℤ),
      ∑ j, (a - b) • g j = (a - b) • g 0 := fun g a b => Fin.sum_univ_one _
  refine ⟨N, i₁, i₂, i₃, oN, ψ, τ₁, SmoothEulerStructure.mk v hv, μ 0, hμ 0, fun a => ?_,
    (congrArg (IsChargeChernClass oN (tube m) ψ _ τ₁) ((e _ 1 1).trans (zero_zsmul _))).mp
      (isChargeChernClass_sum_meridians h₁ μ hμ),
    (congrArg (IsChargeChernClass oN (tube m) ψ _ _) (e _ (-1) 1)).mp
      (isChargeChernClass_sum_meridians h₂ μ hμ)⟩
  have h := FurtherTheory.ChargeChern.sum_smul_meridian_eq_zero_iff hψ (μ := μ)
    (fun j s => (hμ j s).trans (by
      rw [Circle.coe_exp]
      push_cast
      rfl)) fun _ => a - 0
  rw [← sub_zero a]
  refine (Eq.congr_left (e _ a 0)).symm.trans (h.trans
    ⟨fun ⟨v, hv⟩ => ⟨v 0, ?_⟩, fun ⟨b, hb⟩ => ⟨fun _ => b, funext fun i => ?_⟩⟩)
  · simpa [Matrix.vecMul, dotProduct, Knot.SphereTube.sphereLinkingNumber_corePair_tube,
      mul_comm] using congrFun hv 0
  · simpa [Matrix.vecMul, dotProduct, Knot.SphereTube.sphereLinkingNumber_corePair_tube,
      Subsingleton.elim i 0, mul_comm] using hb

end LensSpace

section ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Value. On the surgery on the unknot `z₂ = 0` framed by `0` the class of the angle of `z₂`
takes the value `k - 1` on the Chern class of the structure of the charge `k`. -/
theorem exists_hom_apply_eq_sub_one
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ) :
    ∃ (f : C(M, Circle))
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ),
      (∀ y ∈ Knot.SphereTube.greatCircle.complement,
        (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4)))) ∧
      IsWindingHom (fun x => (f x : ℂ)) α ∧
      ∀ (k : Fin 1 → ℤ) (σ : SmoothEulerStructure (𝓡 3) M) c,
        IsChargeChernClass o (Knot.SphereTube.tube 0) φ k σ c → α c = k 0 - 1 := by
  have := hφ.compactSpace_and_metrizableSpace.2
  obtain ⟨f, α, hf, hα⟩ := FurtherTheory.ChargeChern.exists_angle hφ
  obtain ⟨D, -, -, hD, hk⟩ :=
    FurtherTheory.ChargeChern.exists_degree_isEulerChernClass_iff hφ hf hα
  refine ⟨f, α, hf, hα, fun k σ c ⟨h, _, hc⟩ => ?_⟩
  have h1 := (hD o σ c).1 hc
  have h2 := hk k σ h
  omega

/-- Value. Turaev's formula (1.5.c) on the surgery on the unknot framed by `0`: the structure of
the charge `k` has the Chern class `(k - 1) μ`, for the meridian `μ`, and no other. -/
theorem isChargeChernClass_iff_of_unknot_zero {k : Fin 1 → ℤ}
    {σ : SmoothEulerStructure (𝓡 3) M}
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ)
    (μ : Fin 1 → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s = φ (Knot.SphereTube.tube 0 j
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    IsChargeChernClass o (Knot.SphereTube.tube 0) φ k σ c ↔
      c = (k 0 - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ 0)) := by
  have := h.1.compactSpace_and_metrizableSpace.2
  obtain ⟨f, α, hf, hα, hv⟩ := exists_hom_apply_eq_sub_one h.1
  obtain ⟨c₀, hc₀, -⟩ :=
    FurtherTheory.ChargeChern.existsUnique_isEulerChernClass_zeroSurgery h.1 o σ
  have hμα : α ((k 0 - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ 0))) = k 0 - 1 :=
    (map_zsmul α (k 0 - 1) _).trans ((congrArg _ (ZeroSurgery.windingHom_meridian hf hα 1
      (μ := μ 0) fun s => by rw [hμ, Int.cast_one, mul_one])).trans (mul_one _))
  have hinj := FurtherTheory.ChargeChern.windingHom_injective h.1 hf hα (hμ 0)
  refine ⟨fun hc => hinj ((hv k σ c hc).trans hμα.symm), ?_⟩
  rintro rfl
  rw [← hinj ((hv k σ c₀ ⟨h, this, hc₀⟩).trans hμα.symm)]
  exact ⟨h, this, hc₀⟩

/-- Property. Every structure of a charge on the unknot framed by `0` has exactly one Chern
class. -/
theorem existsUnique_isChargeChernClass {k : Fin 1 → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ) :
    ∃! c, IsChargeChernClass o (Knot.SphereTube.tube 0) φ k σ c := by
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h
  exact ⟨_, (isChargeChernClass_iff_of_unknot_zero h μ hμ _).2 rfl,
    fun c hc => (isChargeChernClass_iff_of_unknot_zero h μ hμ c).1 hc⟩

/-- Value. Some manifold, `S¹ × S²`, has a structure whose Chern class is `-2` times a class on
which a map to the circle winds once; so the class is not zero and its sign is seen. -/
theorem exists_isChargeChernClass_neg_two :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (τ : SmoothEulerStructure (𝓡 3) N)
      (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
      (f : C(N, Circle))
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ ℤ),
      IsChargeChernClass oN (Knot.SphereTube.tube 0) ψ (fun _ => -1) τ c ∧
      (∀ y ∈ Knot.SphereTube.greatCircle.complement,
        (f (ψ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4)))) ∧
      IsWindingHom (fun x => (f x : ℂ)) α ∧ α c = -2 ∧ c ≠ 0 := by
  obtain ⟨N, i₁, i₂, i₃, oN, ψ, τ, hτ, -⟩ := exists_isChargeStructure_infiniteCyclic
  obtain ⟨f, α, hf, hα, hv⟩ := exists_hom_apply_eq_sub_one hτ.1
  obtain ⟨c, hc, -⟩ := existsUnique_isChargeChernClass hτ
  have h : α c = -2 := hv _ _ c hc
  exact ⟨N, i₁, i₂, i₃, oN, ψ, τ, c, f, α, hc, hf, hα, h, fun h0 => by
    rw [h0, map_zero] at h; exact absurd h (by norm_num)⟩

/-- Value. The class is `0` for the charge `1` and for no other, and it is even. -/
theorem isChargeChernClass_zero_iff_and_even {k : Fin 1 → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (h : IsChargeChernClass o (Knot.SphereTube.tube 0) φ k σ c) :
    (c = 0 ↔ k 0 = 1) ∧ ∃ e, c = (2 : ℤ) • e := by
  obtain ⟨μ, hμ⟩ := exists_meridianSimplex h.1
  have hc := (isChargeChernClass_iff_of_unknot_zero h.1 μ hμ c).1 h
  obtain ⟨d, hd⟩ : (2 : ℤ) ∣ k 0 - 1 := by simpa using h.1.2.1 0
  refine ⟨⟨fun h0 => ?_, fun h1 => ?_⟩, d • _,
    hc.trans ((congrArg (· • _) hd).trans (mul_zsmul ..))⟩
  · obtain ⟨f, α, -, -, hv⟩ := exists_hom_apply_eq_sub_one h.1.1
    have := hv k σ c h
    rw [h0, map_zero] at this
    omega
  · rw [hc, h1, sub_self]
    exact zero_zsmul _

/-- Property. The identity `(e^M_k)⁻¹ = e^M_{2 - k}` on the surgery on the unknot framed by `0`: the
charge `2 - k` presents the opposite structure, whose class is the opposite one. -/
theorem eq_conj_and_isChargeChernClass_neg [TopologicalSpace.MetrizableSpace M]
    {k k' : Fin 1 → ℤ} (hk : k 0 + k' 0 = 2)
    {σ σ' : SmoothEulerStructure (𝓡 3) M} {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (h : IsChargeChernClass o (Knot.SphereTube.tube 0) φ k σ c)
    (h' : IsChargeStructure o (Knot.SphereTube.tube 0) φ k' σ') :
    σ' = σ.conj ∧ IsChargeChernClass o (Knot.SphereTube.tube 0) φ k' σ' (-c) := by
  obtain ⟨h, _, hc⟩ := h
  have e := (h.eq_conj_iff_of_unknot_zero h').2 hk
  exact ⟨e, h', inferInstance, e ▸ hc.conj⟩

/-- Property. On the surgery on the unknot framed by `0` every structure has exactly one Chern
class, with no presentation of it given. -/
theorem existsUnique_isEulerChernClass [TopologicalSpace.MetrizableSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ)
    (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃! c, FurtherTheory.IsEulerChernClass o σ c :=
  FurtherTheory.ChargeChern.existsUnique_isEulerChernClass_zeroSurgery hφ o σ

/-- Property. On the surgery on the unknot framed by `0` the action of first homology is free and
transitive, so the quotient of two structures is one class. -/
theorem existsUnique_homologyAction [TopologicalSpace.MetrizableSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ)
    (σ τ : SmoothEulerStructure (𝓡 3) M) : ∃! c, HomologyAction c σ τ :=
  FurtherTheory.ChargeChern.existsUnique_homologyAction_zeroSurgery hφ σ τ

/-- Property. The law `e^M_{k'} = t^m e^M_k` for `k' - k = 2 m`, on the surgery on the unknot framed
by `0`: for no other `m` does the class `m t` of the meridian carry one structure to the other. -/
theorem homologyAction_zsmul_meridian_iff {k k' : Fin 1 → ℤ} {σ σ' : SmoothEulerStructure (𝓡 3) M}
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ)
    (h' : IsChargeStructure o (Knot.SphereTube.tube 0) φ k' σ')
    (μ : Fin 1 → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s = φ (Knot.SphereTube.tube 0 j
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) (m : ℤ) :
    HomologyAction (m • cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ 0))) σ σ' ↔ k' 0 - k 0 = 2 * m := by
  have := h.1.compactSpace_and_metrizableSpace.2
  obtain ⟨f, α, hf, hα⟩ := FurtherTheory.ChargeChern.exists_angle h.1
  obtain ⟨D, -, hD, -, hk⟩ :=
    FurtherTheory.ChargeChern.exists_degree_isEulerChernClass_iff h.1 hf hα
  have hμα : α (m • cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ 0))) = m :=
    (map_zsmul α m _).trans ((congrArg _ (ZeroSurgery.windingHom_meridian hf hα 1
      (μ := μ 0) fun s => by rw [hμ, Int.cast_one, mul_one])).trans (mul_one _))
  have h1 := hk k σ h
  have h2 := hk k' σ' h'
  refine (hD _ σ σ').trans ⟨fun e => ?_, fun e => hμα.trans ?_⟩
  · have := hμα.symm.trans e
    omega
  · omega

/-- Value. The Chern classes of the structures of the surgery on the unknot framed by `0` are the
even classes, and each is the class of exactly one structure. -/
theorem existsUnique_isEulerChernClass_two_zsmul [TopologicalSpace.MetrizableSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃! σ, FurtherTheory.IsEulerChernClass o σ ((2 : ℤ) • e) :=
  FurtherTheory.ChargeChern.existsUnique_isEulerChernClass_two_zsmul hφ o e

/-- Counterexample. On `S¹ × S²` some structure has a Chern class `c` with `-c` and `0` no
Chern classes of it: the sign of the quotient is seen without any presentation. -/
theorem exists_isEulerChernClass_not_neg :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : TopologicalSpace.MetrizableSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (τ : SmoothEulerStructure (𝓡 3) N)
      (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      FurtherTheory.IsEulerChernClass oN τ c ∧ ¬ FurtherTheory.IsEulerChernClass oN τ (-c) ∧
        ¬ FurtherTheory.IsEulerChernClass oN τ 0 := by
  obtain ⟨N, i₁, i₂, i₃, oN, ψ, τ, c, f, α, ⟨hc, i₄, hc'⟩, hf, hα, h2, h0⟩ :=
    exists_isChargeChernClass_neg_two
  have hu := existsUnique_isEulerChernClass hc.1 τ
  refine ⟨N, i₁, i₄, i₂, i₃, oN, τ, c, hc', fun hn => ?_, fun hz => h0 (hu.unique hc' hz)⟩
  have e := congrArg α (hu.unique hn hc')
  rw [map_neg, h2] at e
  exact absurd e (by norm_num)

end ZeroSurgery

end Manifold3.ChargeChernClassSanity

end
