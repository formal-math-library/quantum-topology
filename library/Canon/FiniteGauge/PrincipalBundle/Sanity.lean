/-
Tests for principal bundles with discrete structure group and their morphisms.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `FiniteGauge.PrincipalBundleB` and `FiniteGauge.PrincipalBundleB.Hom`

* General properties: the projection is a surjective covering map constant on orbits, the action
  is free and simply transitive on fibres, every fibre has as many points as the group.  The
  covering is regular, and when the total space is connected its deck transformations are the
  translations by the group.
* The source's form of the notion: a free action of a finite group on a Hausdorff space, with
  quotient the base, is a principal bundle.
* Examples: the trivial bundle; the connected double cover of the circle, which is not
  trivial; the source's universal bundle of orthonormal families labelled by the group.
* Non-examples: a homeomorphism onto the base, and the squaring map of the complex plane, which
  is branched at the origin.
* Morphisms: every morphism is an isomorphism; a bundle is trivial exactly when it has a
  continuous section; translations by central elements are the only translations that are
  morphisms.
* Smoothness: between bundles over a manifold whose projections are local diffeomorphisms, the
  morphisms are exactly the smooth maps that commute with the action and the projections, as
  in the source; a free action of a finite group by smooth maps on a manifold gives such a
  bundle over the orbit manifold.
* Classification: over a connected manifold, bundles up to isomorphism are the homomorphisms
  from the fundamental group to the structure group up to conjugation, through the holonomy;
  they are finitely many when the manifold is compact and the group finite.  The same
  finiteness holds over a compact manifold with several components.  Bundles with a
  base point are classified by the holonomy itself, without automorphisms.  Over the circle
  there are as many bundles as conjugacy classes of the group: two for the group with two
  elements.  The universal covering of a connected manifold is a principal bundle for its
  fundamental group: a bundle with identity holonomy and simply connected total space.
* Every bundle over a disjoint union of two spaces is the disjoint union of two bundles.
* Comparison with `IsPrincipalBundle` and its bundled form `PrincipalBundleB`, the principal
  bundles for a topological group given by equivariant local trivialisations: for the discrete
  topology on the group the two notions agree.
-/

namespace FiniteGauge

universe u v w

namespace PrincipalBundleB

open CategoryTheory MulOpposite Topology

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (P Q : PrincipalBundleB Γ X)

/-- The projection is constant on the orbits of the structure group. -/
theorem proj_smul (g : Γᵐᵒᵖ) (p : P.TotalSpace) : P.proj (g • p) = P.proj p :=
  P.isQuotientCoveringMap.map_smul g

/-- The structure group acts freely. -/
theorem smul_eq_self_iff (g : Γᵐᵒᵖ) (p : P.TotalSpace) : g • p = p ↔ g = 1 :=
  ⟨fun h => P.isQuotientCoveringMap.eq_one_of_smul_eq h, fun h => by rw [h, one_smul]⟩

/-- The structure group acts simply transitively on each fibre. -/
theorem existsUnique_smul_eq {p q : P.TotalSpace} (h : P.proj p = P.proj q) :
    ∃! g : Γᵐᵒᵖ, g • p = q := by
  obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp h.symm
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h1 : (g⁻¹ * g') • p = p := by rw [mul_smul, hg', ← hg, inv_smul_smul]
  have h2 := (P.smul_eq_self_iff _ _).mp h1
  exact (inv_mul_eq_one.mp h2).symm

/-- The projection of a principal bundle is onto. -/
theorem surjective_proj : Function.Surjective P.proj :=
  P.isQuotientCoveringMap.surjective

/-- The projection of a principal bundle is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap P.proj :=
  P.isQuotientCoveringMap.isCoveringMap

/-- The projection of a principal bundle is an open map. -/
theorem isOpenMap_proj : IsOpenMap P.proj :=
  P.isQuotientCoveringMap.isCoveringMap.isOpenMap

/-- Every fibre of a principal `Γ`-bundle has as many points as `Γ`. -/
theorem card_fiber_eq_card (x : X) : Nat.card (P.proj ⁻¹' {x}) = Nat.card Γ := by
  obtain ⟨p, hp⟩ := P.surjective_proj x
  exact (Nat.card_congr (P.isQuotientCoveringMap.fiberEquivGroup ⟨p, hp⟩)).trans
    (Nat.card_congr opEquiv.symm)

/-- A principal bundle is a regular covering: any two points of one fibre are exchanged by a
homeomorphism of the total space over the base, the translation by a group element.  So a
covering that is not regular is not a principal bundle, for any group and any action. -/
theorem exists_homeomorph_apply_eq {p q : P.TotalSpace} (h : P.proj p = P.proj q) :
    ∃ φ : P.TotalSpace ≃ₜ P.TotalSpace, (∀ e, P.proj (φ e) = P.proj e) ∧ φ p = q := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨g, hg, -⟩ := P.existsUnique_smul_eq h
  exact ⟨Homeomorph.smul g, fun e => P.proj_smul g e, hg⟩

/-- When the total space is connected, the deck transformations of the covering are exactly the
translations by the elements of the structure group: each continuous map of the total space
over the base is the translation by exactly one group element. -/
theorem existsUnique_eq_smul_of_proj_comp_eq [ConnectedSpace P.TotalSpace]
    (φ : P.TotalSpace → P.TotalSpace) (hφ : Continuous φ) (hφp : ∀ e, P.proj (φ e) = P.proj e) :
    ∃! g : Γᵐᵒᵖ, ∀ e, φ e = g • e := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨p⟩ := (inferInstance : Nonempty P.TotalSpace)
  obtain ⟨g, hg, hg'⟩ := P.existsUnique_smul_eq (hφp p).symm
  refine ⟨g, fun e => congrFun (P.isCoveringMap_proj.eq_of_comp_eq hφ (continuous_const_smul g)
    (funext fun e => (hφp e).trans (P.proj_smul g e).symm) p hg.symm) e, fun g' h' => ?_⟩
  exact hg' g' (h' p).symm

/-- Non-example: over a non-empty base and for a non-trivial finite group, the projection of a
principal bundle is never injective.  So a homeomorphism onto the base, with any action, is no
principal bundle. -/
theorem not_injective_proj [Finite Γ] [Nontrivial Γ] [Nonempty X] :
    ¬ Function.Injective P.proj := by
  intro hinj
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : Nat.card (P.proj ⁻¹' {x}) ≤ 1 := by
    have : Subsingleton (P.proj ⁻¹' {x}) :=
      ⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩
    exact Finite.card_le_one_iff_subsingleton.mpr this
  rw [P.card_fiber_eq_card x] at h1
  exact absurd h1 (not_le.mpr Finite.one_lt_card)

/-- Non-example: the squaring map of the complex plane, a cover branched at the origin, is not
the projection of a principal bundle for a non-trivial finite group, whatever the action and
the topology upstairs: its fibre over `0` is a single point. -/
theorem not_exists_proj_eq_sq (Γ : Type v) [Group Γ] [Finite Γ] [Nontrivial Γ] :
    ¬ ∃ (P : PrincipalBundleB Γ ℂ) (h : P.TotalSpace ≃ ℂ), ∀ e, P.proj e = h e ^ 2 := by
  rintro ⟨P, h, hP⟩
  have h1 : Nat.card (P.proj ⁻¹' {0}) ≤ 1 := by
    have : Subsingleton (P.proj ⁻¹' {0}) := by
      refine ⟨fun a b => Subtype.ext (h.injective ?_)⟩
      have ha : h a ^ 2 = 0 := (hP a).symm.trans a.2
      have hb : h b ^ 2 = 0 := (hP b).symm.trans b.2
      rw [pow_eq_zero_iff two_ne_zero] at ha hb
      rw [ha, hb]
    exact Finite.card_le_one_iff_subsingleton.mpr this
  rw [P.card_fiber_eq_card 0] at h1
  exact absurd h1 (not_le.mpr Finite.one_lt_card)

/-- The source's form of the notion gives a principal bundle: a finite group `Γ` acting freely
and continuously from the right on a Hausdorff space `E`, and a quotient map `q` from `E` to
`X` whose fibres are the orbits. -/
abbrev ofFreeAction [Finite Γ] (E : Type (max u v)) [TopologicalSpace E] [T2Space E]
    [MulAction Γᵐᵒᵖ E] [ContinuousConstSMul Γᵐᵒᵖ E] (q : E → X) (hq : IsQuotientMap q)
    (horbit : ∀ {e₁ e₂ : E}, q e₁ = q e₂ ↔ e₁ ∈ MulAction.orbit Γᵐᵒᵖ e₂)
    (hfree : ∀ (g : Γᵐᵒᵖ) (e : E), g • e = e → g = 1) : PrincipalBundleB Γ X where
  TotalSpace := E
  proj := q
  isQuotientCoveringMap :=
    have : Finite Γᵐᵒᵖ := Finite.of_equiv Γ opEquiv
    IsQuotientCoveringMap.of_free_finite hq horbit hfree

/-- Conversely, every principal bundle has the source's form: its projection is a quotient map
whose fibres are the orbits of a free action by homeomorphisms. -/
theorem isQuotientMap_and_orbit_and_free :
    IsQuotientMap P.proj ∧ (∀ g : Γᵐᵒᵖ, Continuous fun p : P.TotalSpace => g • p) ∧
      (∀ p q : P.TotalSpace, P.proj p = P.proj q ↔ p ∈ MulAction.orbit Γᵐᵒᵖ q) ∧
      ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), g • p = p → g = 1 :=
  ⟨P.isQuotientCoveringMap.toIsQuotientMap,
    P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul,
    fun _ _ => P.isQuotientCoveringMap.apply_eq_iff_mem_orbit,
    fun g p h => (P.smul_eq_self_iff g p).mp h⟩

end General

section Morphisms

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {P Q R : PrincipalBundleB Γ X}

/-- The identity morphism is the identity map. -/
theorem id_toFun (P : PrincipalBundleB Γ X) : Hom.toFun (𝟙 P) = id :=
  rfl

/-- Morphisms compose as maps, the first applied first. -/
theorem comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) :
    Hom.toFun (f ≫ g) = Hom.toFun g ∘ Hom.toFun f :=
  rfl

/-- A morphism of principal bundles is a bijection of total spaces. -/
theorem hom_bijective (f : P ⟶ Q) : Function.Bijective (Hom.toFun f) :=
  P.isQuotientCoveringMap.bijective_of_equivariant Q.isQuotientCoveringMap f.map_smul'
    f.proj_toFun

/-- A morphism of principal bundles is a homeomorphism of total spaces. -/
theorem hom_isHomeomorph (f : P ⟶ Q) : IsHomeomorph (Hom.toFun f) :=
  P.isQuotientCoveringMap.isHomeomorph_of_equivariant Q.isQuotientCoveringMap
    f.continuous_toFun f.map_smul' f.proj_toFun

/-- Every morphism of principal bundles has an inverse: the category is a groupoid. -/
theorem hom_isIso (f : P ⟶ Q) : IsIso f :=
  isIso_hom f

/-- Isomorphic bundles have isomorphic groups of automorphisms. -/
theorem nonempty_aut_mulEquiv_of_iso (e : P ≅ Q) : Nonempty (Aut P ≃* Aut Q) :=
  ⟨e.conjAut⟩

/-- Two morphisms that agree at a point agree over the whole connected component of the base
that contains the image of this point. -/
theorem hom_apply_eq_of_proj_mem_connectedComponent (f g : P ⟶ Q) {p : P.TotalSpace}
    (h : Hom.toFun f p = Hom.toFun g p) {q : P.TotalSpace}
    (hq : P.proj q ∈ connectedComponent (P.proj p)) : Hom.toFun f q = Hom.toFun g q :=
  hom_apply_eq_of_mem_connectedComponent f g h hq

/-- Over a connected base, two morphisms that agree at one point are equal. -/
theorem hom_eq_of_apply_eq [PreconnectedSpace X] (f g : P ⟶ Q) (p : P.TotalSpace)
    (h : Hom.toFun f p = Hom.toFun g p) : f = g :=
  Hom.ext (funext fun _ => hom_apply_eq_of_mem_connectedComponent f g h
    (PreconnectedSpace.connectedComponent_eq_univ (P.proj p) ▸ Set.mem_univ _))

end Morphisms

section Smooth

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (n : WithTop ℕ∞) {Γ : Type v} [Group Γ]

/-- The source's morphisms are smooth maps.  Over a manifold `X`, when the total spaces of two
bundles are manifolds and the projections are local diffeomorphisms, every morphism of bundles
is smooth: near each point it is the projection of the first bundle followed by a local
inverse of the projection of the second. -/
theorem hom_contMDiff {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {P Q : PrincipalBundleB Γ X} [ChartedSpace H P.TotalSpace] [ChartedSpace H Q.TotalSpace]
    (hP : IsLocalDiffeomorph I I n P.proj) (hQ : IsLocalDiffeomorph I I n Q.proj) (f : P ⟶ Q) :
    ContMDiff I I n (Hom.toFun f) := by
  intro p
  obtain ⟨Φ, hΦ, hΦeq⟩ := hQ (Hom.toFun f p)
  have hnear : ∀ᶠ e in 𝓝 p, Hom.toFun f e ∈ Φ.source :=
    f.continuous_toFun.continuousAt (Φ.open_source.mem_nhds hΦ)
  have hproj : ∀ e, Hom.toFun f e ∈ Φ.source → Φ (Hom.toFun f e) = P.proj e := fun e he =>
    (hΦeq he).symm.trans (f.proj_toFun e)
  have heq : Hom.toFun f =ᶠ[𝓝 p] fun e => Φ.symm (P.proj e) := by
    filter_upwards [hnear] with e he
    rw [← hproj e he]
    exact (Φ.left_inv he).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have h2 : ContMDiffAt I I n Φ.symm (P.proj p) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hproj p hΦ ▸ Φ.map_source hΦ))
  exact h2.comp p (hP.contMDiff p)

/-- The source's morphisms, given back: between bundles over a manifold whose projections are
local diffeomorphisms, a map of total spaces that commutes with the action and with the
projections is a morphism exactly when it is smooth. -/
theorem exists_hom_toFun_eq_iff_contMDiff {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {P Q : PrincipalBundleB Γ X} [ChartedSpace H P.TotalSpace] [ChartedSpace H Q.TotalSpace]
    (hP : IsLocalDiffeomorph I I n P.proj) (hQ : IsLocalDiffeomorph I I n Q.proj)
    (f : P.TotalSpace → Q.TotalSpace)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), f (g • p) = g • f p)
    (hproj : ∀ p : P.TotalSpace, Q.proj (f p) = P.proj p) :
    (∃ φ : P ⟶ Q, Hom.toFun φ = f) ↔ ContMDiff I I n f :=
  ⟨fun ⟨φ, hφ⟩ => hφ ▸ hom_contMDiff I n hP hQ φ,
    fun hf => ⟨⟨f, hf.continuous, hsmul, hproj⟩, rfl⟩⟩

/-- The opposite of a finite group is finite. -/
local instance finite_mulOpposite [Finite Γ] : Finite Γᵐᵒᵖ :=
  Finite.of_equiv Γ opEquiv

/-- The two tests above apply to the source's bundles: when a finite group acts freely from the
right, by `C^n` maps, on a Hausdorff, locally compact `C^n` manifold `M`, the orbit space is a
`C^n` manifold and the projection of the bundle `M` over it is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ofFreeAction_proj [Finite Γ] (M : Type (max u v))
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [ChartedSpace H M]
    [IsManifold I n M] [MulAction Γᵐᵒᵖ M] [ContinuousConstSMul Γᵐᵒᵖ M] [IsCancelSMul Γᵐᵒᵖ M]
    (hsmul : ∀ g : Γᵐᵒᵖ, ContMDiff I I n fun m : M => g • m) :
    IsManifold I n (MulAction.orbitRel.Quotient Γᵐᵒᵖ M) ∧
      IsLocalDiffeomorph I I n
        (ofFreeAction (Γ := Γ) M (Quotient.mk (MulAction.orbitRel Γᵐᵒᵖ M))
          isQuotientMap_quotient_mk' Quotient.eq''
          fun _ _ h => IsCancelSMul.eq_one_of_smul h).proj :=
  ⟨MulAction.isManifold_orbitRelQuotient hsmul, MulAction.isLocalDiffeomorph_quotientMk hsmul⟩

end Smooth

section Trivial

variable (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X]

/-- The trivial principal `Γ`-bundle over `X`: the product `X × Γ`, with `Γ` discrete, with
`Γ` acting by right multiplication on the second factor and projecting to the first. -/
def trivial : PrincipalBundleB Γ X :=
  @PrincipalBundleB.mk Γ _ X _ (X × Γ) (@instTopologicalSpaceProd X Γ _ ⊥)
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)

variable {Γ X}

/-- The projection of the trivial bundle is the first coordinate. -/
theorem trivial_proj (p : X × Γ) : (trivial Γ X).proj p = p.1 :=
  rfl

/-- The group acts on the trivial bundle by right multiplication on the second coordinate. -/
theorem trivial_smul (g : Γ) (p : X × Γ) :
    (op g • (show (trivial Γ X).TotalSpace from p) : (trivial Γ X).TotalSpace) =
      ((p.1, p.2 * g) : X × Γ) :=
  rfl

/-- A principal bundle is isomorphic to the trivial one exactly when it has a continuous
section. -/
theorem nonempty_iso_trivial_iff (P : PrincipalBundleB Γ X) :
    Nonempty (P ≅ trivial Γ X) ↔
      ∃ s : X → P.TotalSpace, Continuous s ∧ ∀ x, P.proj (s x) = x := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  constructor
  · rintro ⟨e⟩
    refine ⟨fun x => Hom.toFun e.inv ((x, 1) : X × Γ), ?_, fun x => ?_⟩
    · exact (Hom.continuous_toFun e.inv).comp (continuous_id.prodMk continuous_const)
    · exact Hom.proj_toFun e.inv _
  · rintro ⟨s, hs, hsx⟩
    let f : trivial Γ X ⟶ P :=
      { toFun := fun p : X × Γ => op p.2 • s p.1
        continuous_toFun :=
          continuous_prod_of_discrete_right.mpr fun g =>
            (P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul (op g)).comp hs
        map_smul' := fun a p => by
          change op ((show X × Γ from p).2 * a.unop) • s (show X × Γ from p).1 = _
          rw [op_mul, mul_smul, op_unop]
        proj_toFun := fun p => by
          rw [proj_smul, hsx]
          rfl }
    have := hom_isIso f
    exact ⟨(asIso f).symm⟩

/-- Left multiplication by an element of `Γ` is an automorphism of the trivial bundle. -/
def trivialLeftMul (γ : Γ) : trivial Γ X ⟶ trivial Γ X where
  toFun := fun p : X × Γ => ((p.1, γ * p.2) : X × Γ)
  continuous_toFun := by
    let _ : TopologicalSpace Γ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    exact continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun h : Γ => γ * h)).comp continuous_snd)
  map_smul' := fun a (p : X × Γ) =>
    Prod.ext rfl (show γ * (p.2 * a.unop) = γ * p.2 * a.unop from (mul_assoc γ p.2 a.unop).symm)
  proj_toFun := fun _ => rfl

/-- Non-example: right multiplication by `g` on the trivial bundle over a non-empty base is a
morphism only when `g` is central. -/
theorem exists_hom_eq_smul_iff [Nonempty X] (g : Γ) :
    (∃ f : trivial Γ X ⟶ trivial Γ X, ∀ p, Hom.toFun f p = op g • p) ↔
      g ∈ Subgroup.center Γ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [Subgroup.mem_center_iff]
    intro h
    have h1 := f.map_smul' (op h) (show (trivial Γ X).TotalSpace from ((x, 1) : X × Γ))
    rw [hf, hf] at h1
    have h2 : (1 * h) * g = (1 * g) * h := congrArg (fun q : X × Γ => q.2) h1
    simpa using h2
  · intro hg
    refine ⟨trivialLeftMul g, fun p => ?_⟩
    exact Prod.ext rfl ((Subgroup.mem_center_iff.mp hg (show X × Γ from p).2).symm)

/-- Non-example: exchanging the two points of a two-point base is continuous and commutes with
the group, but is not a morphism of the trivial bundle, since it does not cover the identity. -/
theorem not_exists_hom_swap :
    ¬ ∃ f : trivial Γ Bool ⟶ trivial Γ Bool,
        ∀ p : Bool × Γ, Hom.toFun f p = ((!p.1, p.2) : Bool × Γ) := by
  rintro ⟨f, hf⟩
  have h := f.proj_toFun (show (trivial Γ Bool).TotalSpace from ((true, 1) : Bool × Γ))
  rw [hf] at h
  exact Bool.false_ne_true h

end Trivial

section Circle

/-- The group of the double cover of the circle `ℝ/ℤ`: the kernel of doubling, written
multiplicatively.  Its two elements are the classes of `0` and `1/2`. -/
abbrev CircleTwoTorsion : Type :=
  Multiplicative (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) 2).ker

/-- The class of `1/2`, the non-trivial element of `CircleTwoTorsion`. -/
noncomputable def circleHalf : CircleTwoTorsion :=
  Multiplicative.ofAdd ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← AddCircle.coe_nsmul,
      AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩⟩

/-- The class of `1/2` is not the neutral element. -/
theorem circleHalf_ne_one : circleHalf ≠ 1 := by
  intro h
  have h1 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    congrArg (fun t : CircleTwoTorsion => ((Multiplicative.toAdd t : _) : AddCircle (1 : ℝ))) h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 * (n : ℝ)) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    exact_mod_cast this
  omega

/-- `CircleTwoTorsion` has exactly two elements. -/
theorem card_circleTwoTorsion : Nat.card CircleTwoTorsion = 2 := by
  have hall : ∀ t : CircleTwoTorsion, t = 1 ∨ t = circleHalf := by
    intro t
    obtain ⟨⟨x, hx⟩, rfl⟩ := Multiplicative.ofAdd.surjective t
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← AddCircle.coe_nsmul,
        AddCircle.coe_eq_zero_iff] at hx
      obtain ⟨n, hn⟩ := hx
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        apply congrArg Multiplicative.ofAdd
        apply Subtype.ext
        change (r : AddCircle (1 : ℝ)) = 0
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨m, by push_cast at hn ⊢; rw [zsmul_eq_mul, mul_one]; linarith⟩
      · right
        apply congrArg Multiplicative.ofAdd
        apply Subtype.ext
        change (r : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨m, by push_cast at hn ⊢; rw [zsmul_eq_mul, mul_one]; linarith⟩
  have huniv : (Set.univ : Set CircleTwoTorsion) = {1, circleHalf} :=
    Set.eq_univ_iff_forall.mpr (fun t => by simpa using hall t) |>.symm
  rw [← Nat.card_univ, huniv, Nat.card_coe_set_eq,
    Set.ncard_pair circleHalf_ne_one.symm]

/-- The connected double cover of the circle `ℝ/ℤ`: the circle itself, projecting by
`x ↦ 2 • x`, with the two-element group `CircleTwoTorsion` acting by translation. -/
noncomputable def circleDoubleCover : PrincipalBundleB CircleTwoTorsion (AddCircle (1 : ℝ)) :=
  @PrincipalBundleB.mk CircleTwoTorsion _ (AddCircle (1 : ℝ)) _ (AddCircle (1 : ℝ)) _
    (MulAction.compHom (AddCircle (1 : ℝ))
      (MulOpposite.opMulEquiv (M := CircleTwoTorsion)).symm.toMonoidHom)
    (fun x => 2 • x)
    ((AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ)
      2).toMultiplicative.comp_mulEquiv _)

/-- The double cover projects by doubling. -/
theorem circleDoubleCover_proj (x : AddCircle (1 : ℝ)) : circleDoubleCover.proj x = 2 • x :=
  rfl

/-- The non-trivial element of the group acts on the double cover by the half turn. -/
theorem circleDoubleCover_smul (x : AddCircle (1 : ℝ)) :
    (op circleHalf • (show circleDoubleCover.TotalSpace from x) : circleDoubleCover.TotalSpace) =
      (((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x : AddCircle (1 : ℝ)) :=
  rfl

/-- The double cover of the circle is not isomorphic to the trivial bundle. -/
theorem circleDoubleCover_not_trivial :
    ¬ Nonempty (circleDoubleCover ≅ trivial CircleTwoTorsion (AddCircle (1 : ℝ))) := by
  rintro ⟨e⟩
  let _ : TopologicalSpace CircleTwoTorsion := ⊥
  have : DiscreteTopology CircleTwoTorsion := ⟨rfl⟩
  let f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) × CircleTwoTorsion := Hom.toFun e.hom
  have hf : Continuous f := Hom.continuous_toFun e.hom
  have hfs : Function.Surjective f := (hom_bijective e.hom).surjective
  let S : Set (AddCircle (1 : ℝ)) := f ⁻¹' (Prod.snd ⁻¹' {1})
  have hS : IsClopen S :=
    ⟨(isClosed_discrete _).preimage (continuous_snd.comp hf),
      (isOpen_discrete _).preimage (continuous_snd.comp hf)⟩
  obtain ⟨a, ha⟩ := hfs (0, 1)
  obtain ⟨b, hb⟩ := hfs (0, circleHalf)
  have hSuniv : S = Set.univ :=
    (isClopen_iff.mp hS).resolve_left (Set.Nonempty.ne_empty ⟨a, by simp [S, ha]⟩)
  have hbS : b ∈ S := hSuniv ▸ Set.mem_univ b
  have : circleHalf = 1 := by simpa [S, hb] using hbS
  exact circleHalf_ne_one this

/-- Hence doubling on the circle has no continuous section: there is no continuous choice of
half of a point of `ℝ/ℤ`. -/
theorem not_exists_continuous_half :
    ¬ ∃ s : AddCircle (1 : ℝ) → AddCircle (1 : ℝ), Continuous s ∧ ∀ x, 2 • s x = x :=
  fun h =>
  circleDoubleCover_not_trivial ((nonempty_iso_trivial_iff circleDoubleCover).mpr h)

end Circle

section Stiefel

variable (Γ : Type v) [Group Γ] (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The group `Γ` acts from the right on the orthonormal families of vectors of `H` labelled by
the elements of `Γ`, by permuting the labels: `(f · g) h = f (g h)`. -/
@[implicit_reducible] def orthonormalMulAction :
    MulAction Γᵐᵒᵖ {f : Γ → H // Orthonormal ℂ f} where
  smul g f := ⟨fun h => f.1 (unop g * h), f.2.comp _ (mul_right_injective (unop g))⟩
  one_smul f := Subtype.ext (funext fun h => congrArg f.1 (one_mul h))
  mul_smul g g' f := Subtype.ext (funext fun h => congrArg f.1 (mul_assoc (unop g') (unop g) h))

/-- The space of orbits of the orthonormal families labelled by `Γ` under the permutations of
the labels by `Γ`. -/
abbrev OrthonormalOrbit : Type (max v w) :=
  @MulAction.orbitRel.Quotient Γᵐᵒᵖ {f : Γ → H // Orthonormal ℂ f} _ (orthonormalMulAction Γ H)

/-- The source's example, the universal bundle: for a finite group `Γ` and a complex inner
product space `H`, the space of orthonormal families in `H` labelled by `Γ`, on which `Γ` acts
freely by permuting the labels, is a principal `Γ`-bundle over its space of orbits.  The source
takes for `H` a separable Hilbert space of infinite dimension. -/
def stiefel [Finite Γ] : PrincipalBundleB Γ (OrthonormalOrbit Γ H) :=
  letI := orthonormalMulAction Γ H
  haveI : ContinuousConstSMul Γᵐᵒᵖ {f : Γ → H // Orthonormal ℂ f} :=
    ⟨fun g => continuous_induced_rng.mpr
      (continuous_pi fun h => (continuous_apply (unop g * h)).comp continuous_subtype_val)⟩
  ofFreeAction {f : Γ → H // Orthonormal ℂ f} Quotient.mk'' isQuotientMap_quotient_mk'
    Quotient.eq'' fun g f hg => by
      have h1 : f.1 (unop g * 1) = f.1 1 := congrFun (congrArg Subtype.val hg) 1
      have h2 := f.2.linearIndependent.injective h1
      rw [mul_one] at h2
      exact unop_injective h2

variable {Γ H}

/-- In the universal bundle the group permutes the labels of an orthonormal family. -/
theorem stiefel_smul [Finite Γ] (g : Γ) (f : {f : Γ → H // Orthonormal ℂ f}) (h : Γ) :
    ((op g • (show (stiefel Γ H).TotalSpace from f) : (stiefel Γ H).TotalSpace) :
      {f : Γ → H // Orthonormal ℂ f}).1 h = f.1 (g * h) :=
  rfl

/-- Two orthonormal families lie over the same point of the base of the universal bundle exactly
when they differ by a permutation of the labels coming from the group. -/
theorem stiefel_proj_eq_iff [Finite Γ] (f f' : {f : Γ → H // Orthonormal ℂ f}) :
    (stiefel Γ H).proj f = (stiefel Γ H).proj f' ↔ ∃ g : Γ, ∀ h, f.1 h = f'.1 (g * h) := by
  let _ := orthonormalMulAction Γ H
  change (Quotient.mk'' f : OrthonormalOrbit Γ H) = Quotient.mk'' f' ↔ _
  rw [Quotient.eq'']
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨unop g, fun h => (congrFun (congrArg Subtype.val hg) h).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨op g, Subtype.ext (funext fun h => (hg h).symm)⟩

/-- For the Hilbert space of square-summable sequences the universal bundle is not empty. -/
theorem nonempty_stiefel_totalSpace (Γ : Type v) [Group Γ] [Finite Γ] :
    Nonempty (stiefel Γ (lp (fun _ : ℕ => ℂ) 2)).TotalSpace := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact ⟨(⟨fun g => b (e g), b.orthonormal.comp _ (Fin.val_injective.comp e.injective)⟩ :
    {f : Γ → lp (fun _ : ℕ => ℂ) 2 // Orthonormal ℂ f})⟩

end Stiefel

section Classification

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The holonomy of a bundle at a point `e` of the fibre over `x` sends the class of a loop at
`x` to the group element which carries `e` to the end point of the lift of the loop that starts
at `e`.  The action being free, this determines the holonomy. -/
theorem op_holonomy_smul_eq_monodromy (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    op (P.holonomy e γ) • (e : P.TotalSpace) =
      P.isQuotientCoveringMap.isCoveringMap.monodromy γ e :=
  P.op_holonomy_smul e γ

/-- Over a connected, locally path-connected base, two principal bundles are isomorphic exactly
when their holonomies, at points of the fibres over one base point, are conjugate. -/
theorem isIsomorphic_iff_holonomy_conj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P Q : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    IsIsomorphic P Q ↔ ∃ g : Γ, ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ :=
  P.isIsomorphic_iff_conj Q e e'

/-- Bundles with a base point.  Over a connected, locally path-connected base, a morphism
carrying a point `e` of one bundle to a point `e'` of another, over the same base point, exists
exactly when the holonomies at `e` and at `e'` are equal, and then there is only one. -/
theorem existsUnique_hom_apply_eq_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P Q : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    (∃! f : P ⟶ Q, Hom.toFun f e = e') ↔ P.holonomy e = Q.holonomy e' := by
  constructor
  · rintro ⟨f, hf, -⟩
    rw [← holonomy_eq_of_hom f e]
    congr 1
    exact Subtype.ext hf
  · intro h
    have H : P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e =
        Q.isQuotientCoveringMap.fundamentalGroupToMulOpposite e' := by
      ext γ
      rw [← op_op_holonomy, ← op_op_holonomy, h]
    obtain ⟨φ, hφ, hφp, hφG, hφe⟩ :=
      P.isQuotientCoveringMap.exists_equivariant_map Q.isQuotientCoveringMap e e' H
    exact ⟨⟨φ, hφ, hφG, hφp⟩, hφe,
      fun g hg => hom_eq_of_apply_eq g _ e (hg.trans hφe.symm)⟩

/-- Over a connected manifold, every homomorphism from the fundamental group to `Γ` is the
holonomy of a principal `Γ`-bundle. -/
theorem exists_holonomy_eq_of_chartedSpace (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {x : X} (β : FundamentalGroup X x →* Γ) :
    ∃ (P : PrincipalBundleB Γ X) (e : P.proj ⁻¹' {x}), P.holonomy e = β := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact exists_holonomy_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) X) β

/-- The universal covering as a principal bundle.  Over a connected manifold `X` with base
point `x` there is a principal bundle whose group is the fundamental group of `X` at `x`, whose
holonomy is the identity of that group, and whose total space is simply connected. -/
theorem exists_holonomy_eq_id_and_simplyConnectedSpace (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    ∃ (P : PrincipalBundleB (FundamentalGroup X x) X) (e : P.proj ⁻¹' {x}),
      P.holonomy e = MonoidHom.id (FundamentalGroup X x) ∧
        SimplyConnectedSpace P.TotalSpace := by
  obtain ⟨P, e, he⟩ :=
    exists_holonomy_eq_of_chartedSpace n (MonoidHom.id (FundamentalGroup X x))
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ⟨P, e, he, P.isQuotientCoveringMap.simplyConnectedSpace_of_bijective e ?_⟩
  have h : ∀ γ, P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e γ = op (op γ) :=
    fun γ => by rw [← op_op_holonomy, he, MonoidHom.id_apply]
  exact ⟨fun a b hab => op_injective (op_injective ((h a).symm.trans (hab.trans (h b)))),
    fun c => ⟨c.unop.unop, h _⟩⟩

/-- Over a connected, locally path-connected base, the automorphisms of a bundle are as many as
the elements of the structure group that commute with its holonomy. -/
theorem card_aut_eq_card_centralizer [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Nat.card (Aut P) = Nat.card (Subgroup.centralizer (Set.range (P.holonomy e))) :=
  P.card_aut e

/-- Over a compact manifold, connected or not, and for a finite group, there are finitely many
isomorphism classes of principal bundles. -/
theorem finite_isoClasses (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :=
  finite_isoClass_of_compactSpace Γ n X

/-- Over a compact manifold, and for a finite group, there are finitely many morphisms between
two principal bundles: a morphism is determined by its value at one point over each of the
finitely many connected components. -/
theorem finite_hom_of_compactSpace [Finite Γ] (n : ℕ) [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (P Q : PrincipalBundleB Γ X) : Finite (P ⟶ Q) :=
  have := ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) X
  finite_hom P Q

/-- The isomorphism classes of principal `Γ`-bundles over the circle correspond to the
conjugacy classes of `Γ`: there are as many of the ones as of the others. -/
theorem card_isoClasses_circle (Γ : Type v) [Group Γ] :
    Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle))) =
      Nat.card (ConjClasses Γ) :=
  card_isoClass_circle Γ

/-- There are exactly two principal bundles over the circle with the group of two elements, up
to isomorphism: the trivial one and the connected double cover. -/
theorem card_isoClasses_circle_zmod_two :
    Nat.card (Quotient (isIsomorphicSetoid
      (PrincipalBundleB (Multiplicative (ZMod 2)) Circle))) = 2 := by
  rw [card_isoClasses_circle,
    ← Nat.card_congr (ConjClasses.mkEquiv (α := Multiplicative (ZMod 2))),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end Classification

section Sum

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The disjoint union of two bundles projects by the two projections. -/
theorem sum_proj (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y) :
    (P.sum Q).proj = Sum.map P.proj Q.proj :=
  rfl

/-- Every principal bundle over a disjoint union of two spaces is isomorphic to the disjoint
union of a bundle over the one and a bundle over the other. -/
theorem exists_isIsomorphic_sum (R : PrincipalBundleB Γ (X ⊕ Y)) :
    ∃ (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y), IsIsomorphic (P.sum Q) R := by
  obtain ⟨P, Q, hPQ⟩ := exists_hom_sum R
  exact ⟨P, Q, isIsomorphic_iff_nonempty_hom.mpr hPQ⟩

/-- Two disjoint unions of bundles are isomorphic exactly when their parts are. -/
theorem isIsomorphic_sum_iff {P P' : PrincipalBundleB Γ X} {Q Q' : PrincipalBundleB Γ Y} :
    IsIsomorphic (P.sum Q) (P'.sum Q') ↔ IsIsomorphic P P' ∧ IsIsomorphic Q Q' := by
  simp only [isIsomorphic_iff_nonempty_hom]
  exact ⟨fun ⟨h⟩ => ⟨⟨((Equiv.ofBijective _ sumHom_bijective).symm h).1⟩,
      ⟨((Equiv.ofBijective _ sumHom_bijective).symm h).2⟩⟩,
    fun ⟨⟨f⟩, ⟨g⟩⟩ => ⟨sumHom f g⟩⟩

end Sum

section LocallyTrivial

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- A principal bundle with discrete structure group is a principal bundle in the sense of
`IsPrincipalBundle`, for the opposite group with the discrete topology: every point of the base
has a neighbourhood over which the bundle is the product with the group, the action being
multiplication on the group. -/
theorem isPrincipalBundle_proj (P : PrincipalBundleB Γ X) :
    @IsPrincipalBundle Γᵐᵒᵖ _ ⊥ P.TotalSpace X _ _ _ P.proj := by
  let _ : TopologicalSpace Γᵐᵒᵖ := ⊥
  have : DiscreteTopology Γᵐᵒᵖ := ⟨rfl⟩
  exact P.isQuotientCoveringMap.isPrincipalBundle

/-- Conversely, a principal bundle in the sense of `IsPrincipalBundle`, for the opposite group
with the discrete topology, is a principal bundle with discrete structure group. -/
def ofIsPrincipalBundle (E : Type (max u v)) [TopologicalSpace E] [MulAction Γᵐᵒᵖ E] (p : E → X)
    (h : @IsPrincipalBundle Γᵐᵒᵖ _ ⊥ E X _ _ _ p) : PrincipalBundleB Γ X where
  TotalSpace := E
  proj := p
  isQuotientCoveringMap := by
    let _ : TopologicalSpace Γᵐᵒᵖ := ⊥
    have : DiscreteTopology Γᵐᵒᵖ := ⟨rfl⟩
    exact h.isQuotientCoveringMap

/-- The two notions agree: for the discrete topology on the group, a map is a principal bundle
in the sense of `IsPrincipalBundle` exactly when it satisfies the law of a principal bundle with
discrete structure group. -/
theorem isPrincipalBundle_iff_isQuotientCoveringMap {E : Type*} [TopologicalSpace E]
    [MulAction Γᵐᵒᵖ E] (p : E → X) :
    @IsPrincipalBundle Γᵐᵒᵖ _ ⊥ E X _ _ _ p ↔ IsQuotientCoveringMap p Γᵐᵒᵖ := by
  let _ : TopologicalSpace Γᵐᵒᵖ := ⊥
  have : DiscreteTopology Γᵐᵒᵖ := ⟨rfl⟩
  exact _root_.isPrincipalBundle_iff_isQuotientCoveringMap

/-- **The bundled notions agree.**  The principal bundles with discrete structure group `Γ` are
the principal bundles in the sense of `PrincipalBundleB` (a group with a topology, equivariant
local trivialisations) for the opposite group with the discrete topology, the total space taken
in the same universe: the correspondence keeps the total space, the action and the projection. -/
def equivPrincipalBundle [TopologicalSpace Γᵐᵒᵖ] [DiscreteTopology Γᵐᵒᵖ] :
    PrincipalBundleB Γ X ≃ _root_.PrincipalBundleB.{v, u, max u v} Γᵐᵒᵖ X where
  toFun P :=
    { TotalSpace := P.TotalSpace
      proj := P.proj
      isPrincipalBundle := P.isQuotientCoveringMap.isPrincipalBundle }
  invFun Q :=
    { TotalSpace := Q.TotalSpace
      proj := Q.proj
      isQuotientCoveringMap := Q.isPrincipalBundle.isQuotientCoveringMap }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with `PrincipalBundleB` keeps the projection. -/
theorem equivPrincipalBundle_proj [TopologicalSpace Γᵐᵒᵖ] [DiscreteTopology Γᵐᵒᵖ]
    (P : PrincipalBundleB Γ X) (p : P.TotalSpace) :
    (equivPrincipalBundle P).proj p = P.proj p :=
  rfl

/-- The correspondence with `PrincipalBundleB` keeps the total space and the action of the
group on it. -/
theorem equivPrincipalBundle_smul [TopologicalSpace Γᵐᵒᵖ] [DiscreteTopology Γᵐᵒᵖ]
    (P : PrincipalBundleB Γ X) (g : Γᵐᵒᵖ) (p : (equivPrincipalBundle P).TotalSpace) :
    g • p = (g • (p : P.TotalSpace) : P.TotalSpace) :=
  rfl

end LocallyTrivial

end PrincipalBundleB

end FiniteGauge
