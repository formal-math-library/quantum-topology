/-
Tests for universal coverings given with their groups of covering transformations.
-/
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Hyperbolic.UniversalCovering
import Canon.Lemmas.Covering.OrbitSpace
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Topology.UniversalCover
import Canon.Topology.UniversalCoveringSpace
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for universal coverings

* The projection of a universal covering is a covering map onto the base whose fibres are the
  orbits of the group, the group acts freely, and the base point of the covering space lies over
  that of the base (`UniversalCovering.isCoveringMap_proj`, `surjective_proj`,
  `proj_eq_proj_iff`, `eq_one_of_smul_eq`, `proj_basePoint`).
* The group is the group of all covering transformations
  (`UniversalCovering.existsUnique_smul_eq_of_proj_comp_eq`) and the opposite of the fundamental
  group of the base, a loop that lifts to a path from `p` to `γ • p` corresponding to `γ`
  (`UniversalCovering.exists_fundamentalGroup_mulEquiv`,
  `UniversalCovering.nonempty_fundamentalGroup_base_mulEquiv`).
* The universal covering in the usual sense: the projection is a covering map from a simply
  connected space that maps base point to base point (`UniversalCovering.isUniversalCovering_proj`,
  `UniversalCovering.exists_universalCoveringSpace`), and over a path-connected, locally
  path-connected base every such covering map is the projection of a universal covering, its
  group being the group of covering transformations
  (`UniversalCovering.exists_proj_comp_eq_of_isUniversalCovering`). Every point of the covering
  space can be taken as its base point (`UniversalCovering.exists_basePoint_eq`).
* The universal property over a locally path-connected base: every covering space with a point
  over the base point receives exactly one map of covering spaces that respects the base points
  (`UniversalCovering.existsUnique_continuousMap_comp_eq`).
* Uniqueness: two universal coverings of a locally path-connected space are related by a
  homeomorphism over the base that carries the action of one group to that of the other
  (`UniversalCovering.exists_homeomorph_proj_comp_eq`), by exactly one that respects the base
  points when these lie over the same point
  (`UniversalCovering.existsUnique_homeomorph_proj_comp_eq`), and the groups of two universal
  coverings of any space are isomorphic (`UniversalCovering.nonempty_Γ_mulEquiv`).
* Which spaces have one: a path-connected, locally path-connected, semi-locally simply connected
  space has one with any given base point (`UniversalCovering.exists_base_eq`); a space with a
  universal covering is path-connected, so the space of two points has none
  (`UniversalCovering.isEmpty_bool`); the group is trivial exactly for the simply connected
  spaces, which are their own universal coverings
  (`UniversalCovering.exists_subsingleton_iff_simplyConnectedSpace`).
* Hyperbolic 3-space over a complete hyperbolic manifold: the projection is that of the
  structure, the base point is `(0, 1)` and any other point would do, the covering
  transformations are the elements of its group, and every universal covering of the manifold is
  isomorphic to this one (`CompleteStructure.universalCovering_proj`,
  `CompleteStructure.isCoveringMap_universalCovering_proj`,
  `CompleteStructure.universalCovering_basePoint`,
  `CompleteStructure.exists_universalCovering_basePoint_eq`,
  `CompleteStructure.existsUnique_universalCovering_Γ_of_proj_comp_eq`,
  `CompleteStructure.exists_homeomorph_universalCovering`); paths lift uniquely, and the group
  moves every point by a positive distance (`CompleteStructure.existsUnique_universalCovering_path_lift`,
  `CompleteStructure.exists_pos_le_dist_universalCovering_smul`).
* The developing map: a complete structure given by an atlas develops its universal cover
  homeomorphically onto `H³` over the manifold, with the holonomy group as covering transformations
  (`DevelopingPair.IsComplete.exists_universalCovering`).
* The substance of this covering: about every point a ball is evenly covered, mapped injectively
  with disjoint translates (`CompleteStructure.exists_evenlyCovered_ball`); the orbit map of a
  group of isometries is such a covering exactly when the group acts freely and properly
  discontinuously (`CompleteStructure.isQuotientCoveringMap_quotientMk_iff`), which the rotation
  of order two does not (`CompleteStructure.not_isQuotientCoveringMap_rotation`); the base point
  is fixed by `SU(2)` (`CompleteStructure.smul_universalCovering_basePoint`).
* The model of a rank one cusp: the group of covering transformations is infinite cyclic, for
  every universal covering, and the model is not simply connected
  (`nonempty_mulEquiv_rankOneModel_universalCovering`, `nonempty_mulEquiv_int_of_rankOneModel`,
  `not_simplyConnectedSpace_rankOneModel`).
* The real line over the circle, with the translations by the integers
  (`exists_universalCovering_addCircle`, `nonempty_mulEquiv_int_of_addCircle`,
  `not_simplyConnectedSpace_addCircle`).
* The complex plane over the punctured plane, with the exponential map as projection and the
  translations by the multiples of `2πi` (`exists_universalCovering_exp`,
  `not_simplyConnectedSpace_puncturedPlane`).
-/

namespace Hyperbolic

open Topology Set

universe u v w

namespace UniversalCovering

variable {X : Type u} [TopologicalSpace X] (C : UniversalCovering.{u, v} X)

/-! ### The covering projection -/

/-- The projection of a universal covering is a quotient covering map for the action of its
group: the base is the orbit space, and the group acts by covering transformations. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap C.proj C.Γ :=
  C.isQuotientCoveringMap.homeomorph_comp C.homeomorph.symm

/-- The projection of a universal covering is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap C.proj :=
  C.isQuotientCoveringMap_proj.isCoveringMap

/-- The projection of a universal covering is onto. -/
theorem surjective_proj : Function.Surjective C.proj :=
  C.isQuotientCoveringMap_proj.surjective

/-- The projection of a universal covering is invariant under the covering transformations. -/
theorem proj_smul (γ : C.Γ) (p : C.E) : C.proj (γ • p) = C.proj p :=
  C.isQuotientCoveringMap_proj.map_smul γ

/-- The fibres of the projection of a universal covering are the orbits of its group: two points
have the same image exactly when a covering transformation maps one to the other. -/
theorem proj_eq_proj_iff {p q : C.E} : C.proj p = C.proj q ↔ ∃ γ : C.Γ, γ • q = p :=
  C.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit

/-- The group of a universal covering acts freely: only the identity fixes a point. -/
theorem eq_one_of_smul_eq {γ : C.Γ} {p : C.E} (h : γ • p = p) : γ = 1 := by
  have := C.isQuotientCoveringMap_proj.isCancelSMul
  exact IsCancelSMul.right_cancel γ 1 p (by rw [h, one_smul])

/-- The homeomorphism of a universal covering sends the image of a point of the covering space
to its orbit. -/
theorem homeomorph_proj (p : C.E) : C.homeomorph (C.proj p) = Quotient.mk _ p :=
  C.homeomorph.apply_symm_apply _

/-- The base point of the covering space of a universal covering lies over the base point of the
base. -/
theorem proj_basePoint : C.proj C.basePoint = C.base :=
  C.homeomorph.symm_apply_eq.2 C.homeomorph_base.symm

/-! ### The group of covering transformations -/

/-- The group of a universal covering is the group of all covering transformations: every
homeomorphism of the covering space onto itself that commutes with the projection is the action
of exactly one element of the group. -/
theorem existsUnique_smul_eq_of_proj_comp_eq (f : C.E ≃ₜ C.E) (hf : C.proj ∘ f = C.proj) :
    ∃! γ : C.Γ, ∀ p, f p = γ • p := by
  have := C.simplyConnectedSpace
  obtain ⟨p₀⟩ := (inferInstance : Nonempty C.E)
  obtain ⟨γ, hγ⟩ := C.proj_eq_proj_iff.1 (congrFun hf p₀)
  have hc := C.isQuotientCoveringMap_proj.toContinuousConstSMul
  have key : (f : C.E → C.E) = fun p => γ • p := by
    refine C.isCoveringMap_proj.eq_of_comp_eq f.continuous (continuous_const_smul γ) ?_ p₀
      hγ.symm
    funext p
    exact (congrFun hf p).trans (C.proj_smul γ p).symm
  refine ⟨γ, fun p => congrFun key p, fun γ' hγ' => ?_⟩
  have h1 : (γ⁻¹ * γ') • p₀ = p₀ := by
    rw [mul_smul, ← hγ' p₀, congrFun key p₀, inv_smul_smul]
  have h2 := C.eq_one_of_smul_eq h1
  rw [inv_mul_eq_one] at h2
  exact h2.symm

/-- The group of a universal covering is the fundamental group of the base: the fundamental
group of `X` at the image of a point `p` of the covering space is isomorphic to the opposite
group of `Γ`, and the class of a loop that is the image of a path from `p` to `γ • p` corresponds
to `γ`. (The opposite group appears because a product of loop classes is read in the other order
than a composite of covering transformations.) -/
theorem exists_fundamentalGroup_mulEquiv (p : C.E) :
    ∃ Φ : FundamentalGroup X (C.proj p) ≃* C.Γᵐᵒᵖ,
      ∀ (γ : C.Γ) (a : Path p (γ • p)) (ℓ : Path (C.proj p) (C.proj p)),
        (∀ t, ℓ t = C.proj (a t)) → Φ (FundamentalGroup.fromPath ⟦ℓ⟧) = MulOpposite.op γ := by
  have := C.simplyConnectedSpace
  have hp := C.isQuotientCoveringMap_proj
  refine ⟨hp.fundamentalGroupEquiv ⟨p, rfl⟩, fun γ a ℓ h => ?_⟩
  refine (hp.fundamentalGroupToMulOpposite_apply_eq_Iff (e := ⟨p, rfl⟩)).2 ?_
  exact (hp.isCoveringMap.monodromy_mk_eq_of_forall_eq ⟨p, rfl⟩ a ℓ h).symm

/-- The fundamental group of the base of a universal covering at its base point is isomorphic to
the opposite group of the group of covering transformations. -/
theorem nonempty_fundamentalGroup_base_mulEquiv :
    Nonempty (FundamentalGroup X C.base ≃* C.Γᵐᵒᵖ) := by
  obtain ⟨Φ, -⟩ := C.exists_fundamentalGroup_mulEquiv C.basePoint
  rw [C.proj_basePoint] at Φ
  exact ⟨Φ⟩

/-! ### The universal covering as a covering map from a simply connected space -/

/-- The projection of a universal covering, with its base points, is a universal covering of the
pointed base in the usual sense: a covering map from a simply connected space that maps the base
point to the base point. -/
theorem isUniversalCovering_proj : IsUniversalCovering C.proj C.basePoint C.base :=
  ⟨C.isCoveringMap_proj, C.simplyConnectedSpace, C.proj_basePoint⟩

/-- A universal covering gives a universal covering space of its pointed base, in the sense of a
covering space with simply connected total space and a base point: the total space is the
covering space, the projection is the covering projection and the base point is the base
point. -/
theorem exists_universalCoveringSpace :
    ∃ (U : UniversalCoveringSpace.{u, v} X C.base) (f : C.E ≃ₜ U.Total),
      U.proj ∘ f = C.proj ∧ f C.basePoint = U.basePoint :=
  ⟨{ Total := C.E
     proj := C.proj
     isCoveringMap := C.isCoveringMap_proj
     basePoint := C.basePoint
     isUniversalCovering := C.isUniversalCovering_proj }, Homeomorph.refl C.E, rfl, rfl⟩

/-- Every point `q` of the covering space of a universal covering can be taken as its base
point: the same covering space, group and projection, with `q` over its image as base points,
form a universal covering. -/
theorem exists_basePoint_eq (q : C.E) :
    ∃ (C' : UniversalCovering.{u, v} X) (f : C.E ≃ₜ C'.E), C'.proj ∘ f = C.proj ∧
      f q = C'.basePoint ∧ C'.base = C.proj q ∧
      ∀ γ : C.Γ, ∃ γ' : C'.Γ, ∀ p, f (γ • p) = γ' • f p :=
  ⟨{ C with
     base := C.proj q
     basePoint := q
     homeomorph_base := C.homeomorph_proj q }, Homeomorph.refl C.E, rfl, rfl, rfl,
    fun γ => ⟨γ, fun _ => rfl⟩⟩

/-- Over a path-connected, locally path-connected space `X`, every covering map `π : E → X` from
a simply connected space is the projection of a universal covering of `X`: its covering space is
`E` and its group is the group of the covering transformations of `π`, the homeomorphisms of `E`
that commute with `π`. -/
theorem exists_proj_comp_eq_of_isUniversalCovering [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {E : Type v} [TopologicalSpace E] {π : E → X} {e₀ : E} {x₀ : X}
    (h : IsUniversalCovering π e₀ x₀) :
    ∃ (C : UniversalCovering.{u, v} X) (f : E ≃ₜ C.E),
      C.proj ∘ f = π ∧ f e₀ = C.basePoint ∧ C.base = x₀ := by
  obtain ⟨hπ, hsc, rfl⟩ := h
  have := hπ.locallyPathConnectedSpace
  let D : Subgroup (E ≃ₜ E) :=
    { carrier := {φ | π ∘ φ = π}
      mul_mem' := fun {a b} ha hb => by
        funext x
        exact (congrFun ha (b x)).trans (congrFun hb x)
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        funext x
        have := congrFun ha (a.symm x)
        simpa using this.symm }
  let act : MulAction D E :=
    { smul := fun φ p => (φ : E ≃ₜ E) p
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hq : IsQuotientCoveringMap π D := by
    refine (isQuotientCoveringMap_iff_isCoveringMap_and π D).2
      ⟨hπ, hπ.surjective_of_pathConnectedSpace, ⟨fun φ => (φ : E ≃ₜ E).continuous⟩,
        ⟨fun φ ψ p hp => ?_⟩, ?_⟩
    · refine Subtype.ext (Homeomorph.ext fun a => ?_)
      refine congrFun (hπ.eq_of_comp_eq φ.1.continuous ψ.1.continuous ?_ p hp) a
      exact φ.2.trans ψ.2.symm
    · intro e₁ e₂
      constructor
      · intro he
        obtain ⟨k, hk, hk₀⟩ := hπ.exists_homeomorph_of_simplyConnected hπ e₂ e₁ he.symm
        exact ⟨⟨k, hk⟩, hk₀⟩
      · rintro ⟨φ, rfl⟩
        exact congrFun φ.2 e₂
  exact ⟨⟨E, D, hq.homeomorphQuotient, hq.quotientMk, hsc, π e₀, e₀,
    hq.homeomorphQuotient_apply e₀⟩, Homeomorph.refl E, rfl, rfl, rfl⟩

/-! ### The universal property -/

/-- The universal property of a universal covering of a locally path-connected space: for every
covering map `π : Y → X` and every point `y` of `Y` over the base point of `X` there is exactly
one map of covering spaces from the covering space to `Y`, that is, one continuous map that
commutes with the projections, that maps the base point to `y`. -/
theorem existsUnique_continuousMap_comp_eq [LocallyPathConnectedSpace X] {Y : Type w}
    [TopologicalSpace Y] {π : Y → X} (hπ : IsCoveringMap π) (y : Y) (hy : π y = C.base) :
    ∃! α : C(C.E, Y), π ∘ α = C.proj ∧ α C.basePoint = y := by
  have := C.simplyConnectedSpace
  have := C.isCoveringMap_proj.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ := hπ.existsUnique_continuousMap_lifts
    ⟨C.proj, C.isCoveringMap_proj.continuous⟩ C.basePoint y (hy.trans C.proj_basePoint.symm)
  exact ⟨F, ⟨hF, hF0⟩, fun G hG => huniq G ⟨hG.2, hG.1⟩⟩

/-! ### Uniqueness -/

/-- Two universal coverings of a locally path-connected space are isomorphic: for points `p` and
`p'` of the two covering spaces over the same point of `X` there is a homeomorphism `f` between
the covering spaces that commutes with the projections, maps `p` to `p'`, and carries each
covering transformation of the first to a covering transformation of the second. -/
theorem exists_homeomorph_proj_comp_eq [LocallyPathConnectedSpace X]
    (C' : UniversalCovering.{u, w} X) (p : C.E) (p' : C'.E) (h : C.proj p = C'.proj p') :
    ∃ f : C.E ≃ₜ C'.E, C'.proj ∘ f = C.proj ∧ f p = p' ∧
      ∀ γ : C.Γ, ∃ γ' : C'.Γ, ∀ q, f (γ • q) = γ' • f q := by
  have := C.simplyConnectedSpace
  have := C'.simplyConnectedSpace
  have := C.isCoveringMap_proj.locallyPathConnectedSpace
  have := C'.isCoveringMap_proj.locallyPathConnectedSpace
  obtain ⟨f, hf, hf₀⟩ := C.isCoveringMap_proj.exists_homeomorph_of_simplyConnected
    C'.isCoveringMap_proj p p' h
  refine ⟨f, hf, hf₀, fun γ => ?_⟩
  have hc := C.isQuotientCoveringMap_proj.toContinuousConstSMul
  let g : C'.E ≃ₜ C'.E := (f.symm.trans (Homeomorph.smul γ)).trans f
  have hg : C'.proj ∘ g = C'.proj := by
    funext q
    have h1 : C'.proj (f (γ • f.symm q)) = C.proj (γ • f.symm q) := congrFun hf _
    have h2 : C.proj (f.symm q) = C'.proj q := by
      rw [← congrFun hf (f.symm q)]
      simp
    exact h1.trans ((C.proj_smul γ _).trans h2)
  obtain ⟨γ', hγ', -⟩ := C'.existsUnique_smul_eq_of_proj_comp_eq g hg
  refine ⟨γ', fun q => ?_⟩
  have := hγ' (f q)
  simpa [g] using this

/-- Two universal coverings of a locally path-connected space with the same base point are
isomorphic by exactly one isomorphism of pointed covering spaces: exactly one homeomorphism
between the covering spaces commutes with the projections and maps base point to base point. -/
theorem existsUnique_homeomorph_proj_comp_eq [LocallyPathConnectedSpace X]
    (C' : UniversalCovering.{u, w} X) (h : C.base = C'.base) :
    ∃! f : C.E ≃ₜ C'.E, C'.proj ∘ f = C.proj ∧ f C.basePoint = C'.basePoint := by
  obtain ⟨f, hf, hf₀, -⟩ := C.exists_homeomorph_proj_comp_eq C' C.basePoint C'.basePoint
    (C.proj_basePoint.trans (h.trans C'.proj_basePoint.symm))
  have := C.simplyConnectedSpace
  refine ⟨f, ⟨hf, hf₀⟩, fun g hg => Homeomorph.ext fun p => ?_⟩
  exact congrFun (C'.isCoveringMap_proj.eq_of_comp_eq g.continuous f.continuous
    (hg.1.trans hf.symm) C.basePoint (hg.2.trans hf₀.symm)) p

/-- The groups of covering transformations of two universal coverings of one space are
isomorphic: both are the opposite of its fundamental group. -/
theorem nonempty_Γ_mulEquiv (C' : UniversalCovering.{u, w} X) : Nonempty (C.Γ ≃* C'.Γ) := by
  have := C.simplyConnectedSpace
  obtain ⟨q₀⟩ := (inferInstance : Nonempty C.E)
  obtain ⟨p₀, hp₀⟩ := C'.surjective_proj (C.proj q₀)
  obtain ⟨Φ, -⟩ := C.exists_fundamentalGroup_mulEquiv q₀
  obtain ⟨Ψ, -⟩ := C'.exists_fundamentalGroup_mulEquiv p₀
  rw [hp₀] at Ψ
  exact ⟨MulEquiv.op.symm (Φ.symm.trans Ψ)⟩

/-! ### Spaces with and without a universal covering -/

/-- Existence: a path-connected, locally path-connected and semi-locally simply connected space
has a universal covering with any given point as base point. -/
theorem exists_base_eq {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (x : X) :
    ∃ C : UniversalCovering.{u, u} X, C.base = x := by
  obtain ⟨E, tE, p, hp, hsurj, hsc⟩ := hX.exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨e₀, he₀⟩ := hsurj x
  obtain ⟨C, -, -, -, hC⟩ := exists_proj_comp_eq_of_isUniversalCovering
    (π := p) (e₀ := e₀) (x₀ := x) ⟨hp, hsc, he₀⟩
  exact ⟨C, hC⟩

include C in
/-- A space with a universal covering is path-connected: it is the image of a simply connected
space. -/
theorem pathConnectedSpace : PathConnectedSpace X := by
  have := C.simplyConnectedSpace
  exact C.surjective_proj.pathConnectedSpace C.isCoveringMap_proj.continuous

/-- A disconnected space has no universal covering: the space of two points has none. -/
theorem isEmpty_bool : IsEmpty (UniversalCovering.{0, v} Bool) := by
  refine ⟨fun C => ?_⟩
  have := C.pathConnectedSpace
  have h : IsPreconnected (univ : Set Bool) := isPreconnected_univ
  exact Bool.noConfusion (h.subsingleton (mem_univ true) (mem_univ false))

/-- A space is simply connected exactly when it has a universal covering with trivial group of
covering transformations; the space is then its own universal covering, and a space that is not
simply connected is not. -/
theorem exists_subsingleton_iff_simplyConnectedSpace :
    (∃ C : UniversalCovering.{u, u} X, Subsingleton C.Γ) ↔ SimplyConnectedSpace X := by
  constructor
  · rintro ⟨C, hC⟩
    have hinj : Function.Injective C.proj := fun p q h => by
      obtain ⟨γ, hγ⟩ := C.proj_eq_proj_iff.1 h
      rw [← hγ, Subsingleton.elim γ 1, one_smul]
    have hh : IsHomeomorph C.proj :=
      ⟨C.isCoveringMap_proj.continuous, C.isCoveringMap_proj.isOpenMap, hinj, C.surjective_proj⟩
    have := C.simplyConnectedSpace
    exact (hh.homeomorph C.proj).symm.toHomotopyEquiv.simplyConnectedSpace
  · intro h
    have hq : IsQuotientCoveringMap (id : X → X) PUnit.{u + 1} :=
      { toIsQuotientMap := IsQuotientMap.id
        continuous_const_smul := fun _ => continuous_id
        apply_eq_iff_mem_orbit := ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        disjoint := fun _ => ⟨univ, Filter.univ_mem, fun _ _ => Subsingleton.elim _ _⟩ }
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    exact ⟨⟨X, PUnit.{u + 1}, hq.homeomorphQuotient, hq.quotientMk, h, x₀, x₀,
      hq.homeomorphQuotient_apply x₀⟩, inferInstance⟩

end UniversalCovering

/-! ### Hyperbolic 3-space over a complete hyperbolic manifold -/

namespace CompleteStructure

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)

/-- The covering projection of `H³` as the universal covering of a space with a complete
hyperbolic structure is the projection of the structure. -/
theorem universalCovering_proj : S.universalCovering.proj = S.proj :=
  rfl

/-- The projection of `H³` onto a space with a complete hyperbolic structure is a covering
projection: every point of the space has an evenly covered neighbourhood. -/
theorem isCoveringMap_universalCovering_proj : IsCoveringMap S.universalCovering.proj :=
  S.universalCovering.isCoveringMap_proj

/-- The base point of `H³` as the universal covering of a space with a complete hyperbolic
structure is the point `(0, 1)`. -/
theorem universalCovering_basePoint :
    S.universalCovering.basePoint = UpperHalfSpace.mk 0 1 one_pos :=
  rfl

/-- The base point of a space with a complete hyperbolic structure, as the base of the universal
covering by `H³`, is the image of the point `(0, 1)`. -/
theorem universalCovering_base :
    S.universalCovering.base = S.proj (UpperHalfSpace.mk 0 1 one_pos) :=
  rfl

/-- The choice of the base point `(0, 1)` is immaterial: every point `p` of `H³` is the base
point of a universal covering of the space with the same covering space `H³`, the same
projection and the same covering transformations. -/
theorem exists_universalCovering_basePoint_eq (p : UpperHalfSpace) :
    ∃ (C : UniversalCovering.{u, 0} X) (f : UpperHalfSpace ≃ₜ C.E), C.proj ∘ f = S.proj ∧
      f p = C.basePoint ∧ C.base = S.proj p ∧
      ∀ γ : S.universalCovering.Γ, ∃ γ' : C.Γ, ∀ q,
        f ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) = γ' • f q :=
  S.universalCovering.exists_basePoint_eq p

/-- The covering transformations of `H³` over a space with a complete hyperbolic structure act as
the isometries of the group of the structure. -/
theorem universalCovering_smul (γ : S.universalCovering.Γ) (p : S.universalCovering.E) :
    γ • p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p :=
  rfl

/-- The covering transformations of `H³` over a space with a complete hyperbolic structure are
the elements of the group of the structure: every homeomorphism of `H³` onto itself that commutes
with the projection is exactly one isometry of the group. -/
theorem existsUnique_universalCovering_Γ_of_proj_comp_eq (f : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hf : S.proj ∘ f = S.proj) :
    ∃! γ : S.universalCovering.Γ, ∀ p, f p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p :=
  S.universalCovering.existsUnique_smul_eq_of_proj_comp_eq f hf

/-- Hyperbolic 3-space is the universal cover of a space with a complete hyperbolic structure:
the projection is a covering map from a simply connected space, and any point `p` of `H³` may be
taken as base point over its image. -/
theorem isUniversalCovering_universalCovering_proj (p : UpperHalfSpace) :
    IsUniversalCovering S.universalCovering.proj p (S.proj p) :=
  ⟨S.universalCovering.isCoveringMap_proj, S.universalCovering.simplyConnectedSpace, rfl⟩

/-- Paths lift to hyperbolic 3-space: a path in a space with a complete hyperbolic structure has
exactly one lift with a given first point over its first point. -/
theorem existsUnique_universalCovering_path_lift (γ : C(unitInterval, X)) (p : UpperHalfSpace)
    (hp : γ 0 = S.universalCovering.proj p) :
    ∃! f : C(unitInterval, UpperHalfSpace), S.universalCovering.proj ∘ f = γ ∧ f 0 = p := by
  have hc : IsCoveringMap S.universalCovering.proj := S.isCoveringMap_universalCovering_proj
  exact ⟨hc.liftPath γ p hp, ⟨hc.liftPath_lifts γ p hp, hc.liftPath_zero γ p hp⟩,
    fun f hf => (hc.eq_liftPath_iff' hp).2 hf⟩

/-- The group of covering transformations is discrete: near any point `p` of `H³` the elements
other than `1` move `p` by at least a fixed positive distance. -/
theorem exists_pos_le_dist_universalCovering_smul (p : UpperHalfSpace) :
    ∃ r > 0, ∀ γ : S.universalCovering.Γ, γ ≠ 1 →
      r ≤ dist p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) := by
  obtain ⟨U, hU, h⟩ := S.universalCovering.isQuotientCoveringMap.disjoint p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun γ hγ => not_lt.1 fun hlt => hγ (h γ ?_)⟩
  exact ⟨(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p, ⟨p, mem_of_mem_nhds hU, rfl⟩,
    hrU (Metric.mem_ball'.2 hlt)⟩

/-- The fundamental group of a space with a complete hyperbolic structure is the opposite of the
group of the structure. -/
theorem nonempty_fundamentalGroup_mulEquiv_universalCovering_Γ (p : UpperHalfSpace) :
    Nonempty (FundamentalGroup X (S.proj p) ≃* (S.universalCovering.Γ)ᵐᵒᵖ) :=
  (S.universalCovering.exists_fundamentalGroup_mulEquiv p).elim fun Φ _ => ⟨Φ⟩

/-- The base point is the centre of the half-space model as seen from the matrices: every matrix
of `SU(2)` fixes it. -/
theorem smul_universalCovering_basePoint (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1) :
    g • S.universalCovering.basePoint = S.universalCovering.basePoint := by
  have hone : HalfSpaceAux.herm 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
  have h := herm_smul_point g (UpperHalfSpace.mk 0 1 one_pos)
  rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, hone, Matrix.mul_one, hg, ← hone] at h
  obtain ⟨hz, ht⟩ :=
    HalfSpaceAux.herm_inj (g • UpperHalfSpace.mk 0 1 one_pos).t_pos.ne' one_ne_zero h
  exact UpperHalfSpace.ext hz ht

/-- **Evenly covered balls.** Every point of `H³` is the centre of a ball that the projection
maps injectively and whose translates by distinct covering transformations are disjoint, the
preimage of its image being the union of these translates. -/
theorem exists_evenlyCovered_ball (p : UpperHalfSpace) :
    ∃ r > 0, InjOn S.universalCovering.proj (Metric.ball p r) ∧
      Pairwise (fun γ δ : S.universalCovering.Γ => Disjoint
        ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' Metric.ball p r)
        ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' Metric.ball p r)) ∧
      S.universalCovering.proj ⁻¹' (S.universalCovering.proj '' Metric.ball p r) =
        ⋃ γ : S.universalCovering.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' Metric.ball p r := by
  obtain ⟨r, hr, hrγ⟩ := S.exists_pos_le_dist_universalCovering_smul p
  have key : ∀ (γ : S.universalCovering.Γ) (x y : UpperHalfSpace), dist x p < r / 2 →
      dist y p < r / 2 → (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x = y → γ = 1 := by
    intro γ x y hx hy hxy
    by_contra hne
    have h1 := hrγ γ hne
    have h2 := dist_triangle p y ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)
    rw [← hxy, IsometryEquiv.dist_eq, hxy, dist_comm p y] at h2
    linarith
  refine ⟨r / 2, half_pos hr, fun x hx y hy hxy => ?_, fun γ δ hne => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := S.universalCovering.proj_eq_proj_iff.1 hxy
    rw [← hγ, key γ y x hy hx hγ, one_smul]
  · change Disjoint _ _
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have e : ((δ⁻¹ * γ : S.universalCovering.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) x = y :=
      ((congrArg (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm hyx).symm).trans
        (IsometryEquiv.symm_apply_apply _ y)
    exact hne (inv_mul_eq_one.1 (key _ x y hx hy e)).symm
  · ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨γ, hγ⟩ := S.universalCovering.proj_eq_proj_iff.1 hxy.symm
      exact ⟨γ, x, hx, hγ⟩
    · rintro ⟨γ, x, hx, rfl⟩
      exact ⟨x, hx, (S.universalCovering.proj_smul γ x).symm⟩

/-- **Proposition 5.10 of the source, both ways.** The orbit map of a group of isometries of
`H³` is a covering map with this group as covering transformations exactly when the group acts
freely and properly discontinuously; the converse bounds by compactness the number of translates
that meet a closed ball. -/
theorem isQuotientCoveringMap_quotientMk_iff (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G UpperHalfSpace)) G ↔
      (∀ g ∈ G, ∀ p : UpperHalfSpace, g p = p → g = 1) ∧
        ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ G ∧
          (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  constructor
  · intro hG
    have hfree : ∀ g : G, ∀ p, g.1 p = p → g = 1 := fun g p hgp => by
      have := hG.isCancelSMul
      refine IsCancelSMul.right_cancel g 1 p ?_
      rw [one_smul]
      exact hgp
    refine ⟨fun g hg p hp => congrArg Subtype.val (hfree ⟨g, hg⟩ p hp), fun c R => ?_⟩
    have hdisp : ∀ x : UpperHalfSpace, ∃ r > 0, ∀ g : G, dist x (g.1 x) < r → g = 1 := by
      intro x
      obtain ⟨U, hU, h⟩ := hG.disjoint x
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨r, hr, fun g hg => h g
        ⟨g.1 x, ⟨x, mem_of_mem_nhds hU, rfl⟩, hrU (Metric.mem_ball'.2 hg)⟩⟩
    choose r hr hrg using hdisp
    obtain ⟨t, ht⟩ := (isCompact_closedBall c R).elim_finite_subcover
      (fun x => Metric.ball x (r x / 4)) (fun x => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by linarith [hr x])⟩)
    let A : UpperHalfSpace × UpperHalfSpace → Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun x =>
      {g | g ∈ G ∧ ∃ p, dist p x.1 < r x.1 / 4 ∧ dist (g p) x.2 < r x.2 / 4}
    refine ((t ×ˢ t).finite_toSet.biUnion (t := A) fun x _ => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro g ⟨hg, p, hp, hgp⟩ g' ⟨hg', q, hq, hgq⟩
      obtain ⟨i, j⟩ := x
      dsimp only at hp hgp hq hgq
      have hb : dist (g i) (g' i) < r i / 2 + r j / 2 := by
        have h1 := dist_triangle4 (g i) (g p) (g' q) (g' i)
        have h2 := dist_triangle (g p) j (g' q)
        rw [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq, dist_comm i p] at h1
        rw [dist_comm j (g' q)] at h2
        linarith
      rcases le_total (r j) (r i) with hij | hij
      · have h1 : dist i ((g'⁻¹ * g) i) = dist (g' i) (g i) := by
          rw [← g'.dist_eq i ((g'⁻¹ * g) i)]
          exact congrArg _ (g'.apply_symm_apply (g i))
        have h2 : (⟨g'⁻¹ * g, G.mul_mem (G.inv_mem hg') hg⟩ : G) = 1 := hrg i _ (by
          change dist i ((g'⁻¹ * g) i) < _
          rw [h1, dist_comm]
          linarith)
        exact (inv_mul_eq_one.1 (congrArg Subtype.val h2)).symm
      · have hb' : dist j ((g' * g⁻¹) j) < r i / 2 + r j / 2 := by
          have h3 := g.symm.dist_eq j (g p)
          rw [IsometryEquiv.symm_apply_apply] at h3
          have h1 := dist_triangle4 j (g' q) (g' p) ((g' * g⁻¹) j)
          change dist j (g' (g.symm j)) ≤
            dist j (g' q) + dist (g' q) (g' p) + dist (g' p) (g' (g.symm j)) at h1
          rw [g'.dist_eq q p, g'.dist_eq p (g.symm j), dist_comm p (g.symm j), h3,
            dist_comm j (g p), dist_comm j (g' q)] at h1
          have h5 := dist_triangle q i p
          rw [dist_comm i p] at h5
          change dist j (g' (g.symm j)) < _
          linarith
        have h2 : (⟨g' * g⁻¹, G.mul_mem hg' (G.inv_mem hg)⟩ : G) = 1 := hrg j _ (by
          change dist j ((g' * g⁻¹) j) < _
          linarith)
        exact (mul_inv_eq_one.1 (congrArg Subtype.val h2)).symm
    · rintro g ⟨hg, _, ⟨p, hp, rfl⟩, hgp⟩
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 (ht hgp)
      exact mem_biUnion (x := (i, j)) (Finset.mem_product.2 ⟨hi, hj⟩) ⟨hg, p, hpi, hpj⟩
  · rintro ⟨h1, h2⟩
    exact (⟨G, h1, h2, Homeomorph.refl _⟩ :
      CompleteStructure (MulAction.orbitRel.Quotient G UpperHalfSpace)).universalCovering
        |>.isQuotientCoveringMap

/-- **Non-example.** The rotation of order two about the vertical geodesic through `(0, 1)`
fixes this point, so `H³` is not the universal cover of its orbit space: the orbit map is not a
covering map with this group of covering transformations. -/
theorem not_isQuotientCoveringMap_rotation :
    ¬ IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel
        (Subgroup.zpowers (moebius ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩))
        UpperHalfSpace))
      (Subgroup.zpowers (moebius ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩)) := by
  rw [isQuotientCoveringMap_quotientMk_iff]
  rintro ⟨hfree, -⟩
  set g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩
  have hfix : moebius g (UpperHalfSpace.mk 0 1 one_pos) = UpperHalfSpace.mk 0 1 one_pos := by
    refine UpperHalfSpace.ext ?_ ?_
    · change (g • UpperHalfSpace.mk 0 1 one_pos).z = _
      rw [smul_z_eq]
      simp [g]
    · change (g • UpperHalfSpace.mk 0 1 one_pos).t = _
      rw [smul_t_eq]
      simp [g]
  have hone := hfree _ (Subgroup.mem_zpowers _) _ hfix
  have h1 := congrArg (fun e : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
    (e (UpperHalfSpace.mk 1 1 one_pos)).z) hone
  change (g • UpperHalfSpace.mk 1 1 one_pos).z = (1 : ℂ) at h1
  rw [smul_z_eq] at h1
  simp [g] at h1
  norm_num at h1

/-- Every universal covering of a space with a complete hyperbolic structure is isomorphic to
hyperbolic 3-space with the group of the structure: there is a homeomorphism from its covering
space onto `H³` that commutes with the projections and carries each covering transformation to
an isometry of the group. -/
theorem exists_homeomorph_universalCovering (C : UniversalCovering.{u, v} X) :
    ∃ f : C.E ≃ₜ UpperHalfSpace, S.proj ∘ f = C.proj ∧
      ∀ γ : C.Γ, ∃ γ' : S.universalCovering.Γ, ∀ q,
        f (γ • q) = (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f q) := by
  have : LocallyPathConnectedSpace X :=
    S.proj_isQuotientCoveringMap.toIsQuotientMap.locallyPathConnectedSpace
  have := C.simplyConnectedSpace
  obtain ⟨q₀⟩ := (inferInstance : Nonempty C.E)
  obtain ⟨p₀, hp₀⟩ := S.universalCovering.surjective_proj (C.proj q₀)
  obtain ⟨f, hf, -, hγ⟩ := C.exists_homeomorph_proj_comp_eq S.universalCovering q₀ p₀ hp₀.symm
  exact ⟨f, hf, hγ⟩

end CompleteStructure

/-- **The developing map.** For a hyperbolic structure on `X`, given by an atlas with a developing
map on some universal cover, that is complete, the developing map is a homeomorphism onto `H³`
over `X`, carrying the covering transformations to their holonomies: `H³` is then the universal
covering of `X` and the holonomy group its group of covering transformations. -/
theorem DevelopingPair.IsComplete.exists_universalCovering {X : Type u} [TopologicalSpace X]
    {E : Type v} [TopologicalSpace E] {Γ : Type w} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {P : DevelopingPair e} (h : P.IsComplete) :
    ∃ (S : CompleteStructure X) (f : E ≃ₜ UpperHalfSpace), S.Γ = P.hol.range ∧ ⇑f = P.dev ∧
      (∀ p, S.universalCovering.proj (f p) = e.symm (Quotient.mk _ p)) ∧
      Function.Injective P.hol :=
  ⟨h.completeStructure, h.devHomeomorph, h.Γ_completeStructure, rfl,
    h.proj_completeStructure_dev, h.injective_hol⟩

/-! ### The model of a rank one cusp -/

/-- The group of covering transformations of `H³` over the model of a rank one cusp, the orbit
space of `H³` by the translations by the integers, is infinite cyclic. -/
theorem nonempty_mulEquiv_rankOneModel_universalCovering :
    Nonempty (rankOneModel.universalCovering.Γ ≃* Multiplicative ℤ) := by
  let f : Multiplicative ℤ →* Subgroup.zpowers (translation 1) :=
    (zpowersHom _ (translation 1)).rangeRestrict
  have hf : Function.Bijective f := by
    refine ⟨fun m n h => ?_, (zpowersHom _ (translation 1)).rangeRestrict_surjective⟩
    have h1 : translation 1 ^ m.toAdd = translation 1 ^ n.toAdd := congrArg Subtype.val h
    rw [translation_zpow, translation_zpow] at h1
    have h2 := congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (g (UpperHalfSpace.mk 0 1 one_pos)).z) h1
    have h3 : ((m.toAdd : ℤ) : ℂ) = (n.toAdd : ℤ) := by simpa [translation] using h2
    exact Multiplicative.toAdd.injective (by exact_mod_cast h3)
  exact ⟨(MulEquiv.ofBijective f hf).symm⟩

/-- Every universal covering of the model of a rank one cusp has an infinite cyclic group of
covering transformations. -/
theorem nonempty_mulEquiv_int_of_rankOneModel
    (C : UniversalCovering.{0, v}
      (MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace)) :
    Nonempty (C.Γ ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := C.nonempty_Γ_mulEquiv rankOneModel.universalCovering
  obtain ⟨e'⟩ := nonempty_mulEquiv_rankOneModel_universalCovering
  exact ⟨e.trans e'⟩

/-- The model of a rank one cusp is not simply connected, so it is not its own universal
covering: none of its universal coverings has a trivial group of covering transformations. -/
theorem not_simplyConnectedSpace_rankOneModel :
    ¬ SimplyConnectedSpace
      (MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace) := by
  rw [← UniversalCovering.exists_subsingleton_iff_simplyConnectedSpace]
  rintro ⟨C, hC⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_int_of_rankOneModel C
  have h := e.symm.injective (Subsingleton.elim (e.symm (Multiplicative.ofAdd 1)) (e.symm 1))
  simp at h

/-! ### The real line over the circle -/

/-- The real line is a universal covering of the circle `ℝ/ℤ`, with the quotient map as
projection and with an infinite cyclic group of covering transformations, the translations by
the integers. -/
theorem exists_universalCovering_addCircle :
    ∃ (C : UniversalCovering.{0, 0} (AddCircle (1 : ℝ))) (f : ℝ ≃ₜ C.E),
      (∀ t : ℝ, C.proj (f t) = (t : AddCircle (1 : ℝ))) ∧ f 0 = C.basePoint ∧
        Nonempty (C.Γ ≃* Multiplicative ℤ) := by
  have hq := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative
  let g : ℤ →+ AddSubgroup.zmultiples (1 : ℝ) := (zmultiplesHom ℝ (1 : ℝ)).rangeRestrict
  have hg : Function.Bijective g := by
    refine ⟨fun m n h => ?_, (zmultiplesHom ℝ (1 : ℝ)).rangeRestrict_surjective⟩
    have h1 : m • (1 : ℝ) = n • (1 : ℝ) := congrArg Subtype.val h
    simpa using h1
  exact ⟨⟨ℝ, Multiplicative (AddSubgroup.zmultiples (1 : ℝ)), hq.homeomorphQuotient,
    hq.quotientMk, inferInstance, ((0 : ℝ) : AddCircle (1 : ℝ)), 0,
    hq.homeomorphQuotient_apply 0⟩, Homeomorph.refl ℝ, fun t => rfl, rfl,
    ⟨(AddEquiv.toMultiplicative (AddEquiv.ofBijective g hg)).symm⟩⟩

/-- Every universal covering of the circle has an infinite cyclic group of covering
transformations. -/
theorem nonempty_mulEquiv_int_of_addCircle (C : UniversalCovering.{0, v} (AddCircle (1 : ℝ))) :
    Nonempty (C.Γ ≃* Multiplicative ℤ) := by
  obtain ⟨C', -, -, -, ⟨e'⟩⟩ := exists_universalCovering_addCircle
  obtain ⟨e⟩ := C.nonempty_Γ_mulEquiv C'
  exact ⟨e.trans e'⟩

/-- The circle is not simply connected, so it is not its own universal covering. -/
theorem not_simplyConnectedSpace_addCircle : ¬ SimplyConnectedSpace (AddCircle (1 : ℝ)) := by
  rw [← UniversalCovering.exists_subsingleton_iff_simplyConnectedSpace]
  rintro ⟨C, hC⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_int_of_addCircle C
  have h := e.symm.injective (Subsingleton.elim (e.symm (Multiplicative.ofAdd 1)) (e.symm 1))
  simp at h

/-! ### The complex plane over the punctured plane -/

/-- The complex plane is a universal covering of the punctured plane, with the exponential map
as projection, the point `0` over the point `1` as base points, and an infinite cyclic group of
covering transformations, the translations by the integer multiples of `2πi`. -/
theorem exists_universalCovering_exp :
    ∃ (C : UniversalCovering.{0, 0} {z : ℂ // z ≠ 0}) (f : ℂ ≃ₜ C.E),
      (∀ z : ℂ, (C.proj (f z) : ℂ) = Complex.exp z) ∧ f 0 = C.basePoint ∧
        (C.base : ℂ) = 1 ∧ Nonempty (C.Γ ≃* Multiplicative ℤ) := by
  have hq := Complex.isAddQuotientCoveringMap_exp.toMultiplicative
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let g : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi * Complex.I : ℂ) :=
    (zmultiplesHom ℂ (2 * Real.pi * Complex.I : ℂ)).rangeRestrict
  have hg : Function.Bijective g := by
    refine ⟨fun m n h => ?_,
      (zmultiplesHom ℂ (2 * Real.pi * Complex.I : ℂ)).rangeRestrict_surjective⟩
    have h1 : m • (2 * Real.pi * Complex.I : ℂ) = n • (2 * Real.pi * Complex.I : ℂ) :=
      congrArg Subtype.val h
    simpa [hne] using h1
  exact ⟨⟨ℂ, Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I : ℂ)),
    hq.homeomorphQuotient, hq.quotientMk, inferInstance, ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩,
    0, hq.homeomorphQuotient_apply 0⟩, Homeomorph.refl ℂ, fun z => rfl, rfl, Complex.exp_zero,
    ⟨(AddEquiv.toMultiplicative (AddEquiv.ofBijective g hg)).symm⟩⟩

/-- The punctured plane is not simply connected, so it is not its own universal covering: the
group of covering transformations of each of its universal coverings is infinite cyclic. -/
theorem not_simplyConnectedSpace_puncturedPlane : ¬ SimplyConnectedSpace {z : ℂ // z ≠ 0} := by
  rw [← UniversalCovering.exists_subsingleton_iff_simplyConnectedSpace]
  rintro ⟨C, hC⟩
  obtain ⟨C', -, -, -, -, ⟨e'⟩⟩ := exists_universalCovering_exp
  obtain ⟨e⟩ := C.nonempty_Γ_mulEquiv C'
  have h := (e.trans e').symm.injective
    (Subsingleton.elim ((e.trans e').symm (Multiplicative.ofAdd 1)) ((e.trans e').symm 1))
  simp at h

end Hyperbolic
