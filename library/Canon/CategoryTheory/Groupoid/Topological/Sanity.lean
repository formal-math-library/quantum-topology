import Canon.CategoryTheory.Groupoid.Topological
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Constructions
import Mathlib.CategoryTheory.Action
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

universe u v

open CategoryTheory Topology Manifold ContDiff Simplicial Opposite Limits

namespace CategoryTheory.Sanity

attribute [local instance] CategoryTheory.SingleObj.topologicalSpace
  CategoryTheory.SingleObj.topologicalSpaceArrow

attribute [local instance] CategoryTheory.nerveTopology

section IndiscreteArrows

local instance : TopologicalSpace (Discrete Bool) := ⊥
local instance : TopologicalSpace (Arrow (Discrete Bool)) := ⊤

/-- `Discrete Bool` with discrete objects and indiscrete arrows is not a topological groupoid: the
source map is not continuous. Catalogue: ht-def-topological-groupoid. -/
theorem not_isTopologicalGroupoid_indiscreteArrows : ¬ IsTopologicalGroupoid (Discrete Bool) :=
  fun h ↦ by
  have ho := h.continuous_left.isOpen_preimage {(⟨true⟩ : Discrete Bool)}
    (by exact @isOpen_discrete _ ⊥ ⟨rfl⟩ _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
  · exact (Set.ext_iff.1 h0 (Arrow.mk (𝟙 (⟨true⟩ : Discrete Bool)))).1
      (Set.mem_preimage.2 (Set.mem_singleton _))
  · have hm := (Set.ext_iff.1 h0 (Arrow.mk (𝟙 (⟨false⟩ : Discrete Bool)))).2 trivial
    exact Bool.false_ne_true
      (congrArg Discrete.as (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hm)))

end IndiscreteArrows

/-- For a topological groupoid `C`, `x ↦ mk₀ x : X₀ → (nerve C)₀` is continuous.
Catalogue: ht-def-topological-groupoid. -/
theorem continuous_mk₀_nerveTopology (C : Type u) [Groupoid.{u} C] [TopologicalSpace C]
    [TopologicalSpace (Arrow C)] [IsTopologicalGroupoid C] :
    Continuous[inferInstance, nerveTopology C 0] fun x : C ↦ ComposableArrows.mk₀ x :=
  continuous_induced_rng.2 (continuous_pi fun _ ↦ IsTopologicalGroupoid.continuous_id)

/-- The arrow `σ₀ → σ₁` of a `1`-simplex of the nerve depends continuously on the simplex.
Catalogue: ht-def-topological-groupoid. -/
theorem continuous_map'_nerveTopology_one (C : Type u) [Category.{u} C]
    [TopologicalSpace (Arrow C)] :
    Continuous[nerveTopology C 1, inferInstance] fun σ : ComposableArrows C 1 ↦
      Arrow.mk (σ.map' 0 1) := by
  have hm : Continuous[nerveTopology C 1, inferInstance] fun (σ : ComposableArrows C 1)
      (q : {q : Fin (1 + 1) × Fin (1 + 1) // q.1 ≤ q.2}) ↦ Arrow.mk (σ.map (homOfLE q.2)) :=
    continuous_induced_dom
  exact (continuous_apply (⟨(0, 1), by decide⟩ : {p : Fin (1 + 1) × Fin (1 + 1) // p.1 ≤ p.2})).comp
    hm

/-- The source and target maps of the mapping groupoid `Map(Y, X)` are continuous.
Catalogue: ht-def-topological-groupoid. -/
theorem continuous_left_right_mappingGroupoid (Y X : Type u) [Groupoid.{u} Y]
    [TopologicalSpace Y] [TopologicalSpace (Arrow Y)] [Groupoid.{u} X] [TopologicalSpace X]
    [TopologicalSpace (Arrow X)] [IsTopologicalGroupoid X] :
    (Continuous fun a : Arrow (MappingGroupoid Y X) ↦ a.left) ∧
      Continuous fun a : Arrow (MappingGroupoid Y X) ↦ a.right := by
  have hm : Continuous fun a : Arrow (MappingGroupoid Y X) ↦ (a.left, a.right,
      (⟨fun y ↦ Arrow.mk ((MappingGroupoid.Hom.natTrans a.hom).app y),
        MappingGroupoid.Hom.continuous_app a.hom⟩ : C(Y, Arrow X))) := continuous_induced_dom
  exact ⟨continuous_fst.comp hm, (continuous_fst.comp continuous_snd).comp hm⟩

section Discontinuous

local instance : TopologicalSpace (Discrete Bool) := ⊤
local instance : TopologicalSpace (Arrow (Discrete Bool)) := ⊤

/-- The constant functor `Discrete Bool ⥤ (ℤ/2 ⇉ *)` (indiscrete source), as an object
of `Map`. -/
def constObj : MappingGroupoid (Discrete Bool) (SingleObj (Multiplicative (ZMod 2))) :=
  ⟨(Functor.const _).obj (SingleObj.star _), continuous_top,
    continuous_induced_rng.2 (by
      exact (continuous_const : Continuous fun _ : Arrow (Discrete Bool) ↦
        (1 : Multiplicative (ZMod 2))))⟩

/-- A natural transformation with components `1` at `true` and the generator at `false` from the
indiscrete `Discrete Bool` to the discrete `ℤ/2` is not a morphism of `Map`.
Catalogue: ht-def-topological-groupoid. -/
theorem not_exists_hom_discontinuous :
    ¬ ∃ α : MappingGroupoid.Hom constObj constObj,
      α.natTrans.app ⟨true⟩ = (1 : Multiplicative (ZMod 2)) ∧
        α.natTrans.app ⟨false⟩ = Multiplicative.ofAdd 1 := by
  rintro ⟨α, h1, h2⟩
  have hc : Continuous ((fun f : Arrow (SingleObj (Multiplicative (ZMod 2))) ↦
      (f.hom : Multiplicative (ZMod 2))) ∘ fun y : Discrete Bool ↦ Arrow.mk (α.natTrans.app y)) :=
    continuous_induced_rng.1 α.continuous_app
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rcases (TopologicalSpace.isOpen_top_iff _).1
    (hc.isOpen_preimage {(1 : Multiplicative (ZMod 2))}
      (by exact @isOpen_discrete _ ⊥ ⟨rfl⟩ _)) with h0 | h0
  · exact (Set.ext_iff.1 h0 (⟨true⟩ : Discrete Bool)).1
      (Set.mem_preimage.2 (Set.mem_singleton_iff.2 h1))
  · have hm := (Set.ext_iff.1 h0 (⟨false⟩ : Discrete Bool)).2 trivial
    exact hne (h2.symm.trans (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hm)))

end Discontinuous

section Empty

variable [TopologicalSpace (Discrete PEmpty.{u + 1})]
  [TopologicalSpace (Arrow (Discrete PEmpty.{u + 1}))]

/-- The degenerate case: the empty groupoid, with any topologies, is a topological groupoid, and
`Map(∅, X)` has exactly one object (the empty functor).
Catalogue: ht-def-topological-groupoid. -/
theorem isTopologicalGroupoid_empty_and_unique_mappingGroupoid (X : Type u) [Groupoid.{u} X]
    [TopologicalSpace X] [TopologicalSpace (Arrow X)] :
    IsTopologicalGroupoid (Discrete PEmpty.{u + 1}) ∧
      Nonempty (Unique (MappingGroupoid (Discrete PEmpty.{u + 1}) X)) := by
  have : IsEmpty (Arrow (Discrete PEmpty.{u + 1})) := ⟨fun f ↦ f.left.as.elim⟩
  refine ⟨⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
    continuous_of_discreteTopology, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩, ⟨⟨⟨⟨Functor.empty X, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩⟩, fun F ↦ ?_⟩⟩⟩
  obtain ⟨F, _, _⟩ := F
  obtain rfl : F = Functor.empty X := Functor.ext (fun x ↦ x.as.elim) (fun x ↦ x.as.elim)
  rfl

end Empty

/-- The circle group `U(1)` (compact, with its `1`-dimensional Lie group structure) as an object
of `OrbGpd`: the source's `G ⇉ *` for `G = U(1)` (Gepner–Meier, Definition B.1).
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
noncomputable def circleOrbGpd : OrbGpd.{0} :=
  ⟨Circle, ⟨1, inferInstance, LieGroup.of_le (n := ⊤) le_top⟩⟩

/-- `U(1) ⇉ *` is a topological groupoid: one point, morphism space the circle group.
Catalogue: ht-def-topological-groupoid. -/
theorem isTopologicalGroupoid_circle : IsTopologicalGroupoid (SingleObj Circle) :=
  inferInstance

/-- `U(1) ⇉ *` as an object of the 2-category `TopGpd`: object space a point, morphism space the
circle group `U(1)` with its topology (Gepner–Meier, §2, p. 6 and Definition B.1, `G ⇉ *`).
Catalogue: ht-def-topological-groupoid. -/
noncomputable def circleTopGpd : TopGpd.{0, 0} :=
  ⟨SingleObj Circle⟩

/-- The squaring homomorphism `z ↦ z²` of `U(1)` as an object (a continuous enriched functor
`U(1) ⇉ * → U(1) ⇉ *`) of `Map(U(1) ⇉ *, U(1) ⇉ *) = OrbGpd.Map U(1) U(1)`.
Catalogue: ht-def-topological-groupoid. -/
noncomputable def squareObj : MappingGroupoid (SingleObj Circle) (SingleObj Circle) :=
  ⟨(powMonoidHom 2 : Circle →* Circle).toFunctor, continuous_top,
    continuous_induced_rng.2 (by
      have hc : Continuous fun f : Arrow (SingleObj Circle) ↦ (f.hom : Circle) :=
        continuous_induced_dom
      exact hc.pow 2)⟩

/-- The morphism `z ↦ z²` ⟶ `z ↦ z²` of `Map(U(1) ⇉ *, U(1) ⇉ *)` given by the element
`exp(iπ) = -1` of `U(1)` (conjugation by it fixes the homomorphism, `U(1)` being abelian): a
non-identity automorphism in the conjugation groupoid.
Catalogue: ht-def-topological-groupoid. -/
noncomputable def squareAut : MappingGroupoid.Hom squareObj squareObj :=
  ⟨{ app _ := (Circle.exp Real.pi : Circle)
     naturality _ _ f := by
       rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]
       exact mul_comm (Circle.exp Real.pi) _ },
    continuous_induced_rng.2 (by
      exact (continuous_const : Continuous fun _ : SingleObj Circle ↦ Circle.exp Real.pi))⟩

/-- `squareAut` is not the identity: its component is `exp(iπ) ≠ 1`.
Catalogue: ht-def-topological-groupoid. -/
theorem squareAut_app_ne_one :
    (squareAut.natTrans.app (SingleObj.star Circle) : Circle) ≠ 1 :=
  Circle.exp_pi_ne_one

/-- `U(1) ⇉ *` is a topological groupoid: one point, morphism space the circle group `U(1)` (a
non-trivial compact topological group, so the arrow space is not a subsingleton). The same
witness as `isTopologicalGroupoid_circle`.
Catalogue: ht-def-topological-groupoid. -/
theorem isTopGpd_circle : IsTopologicalGroupoid (SingleObj Circle) :=
  isTopologicalGroupoid_circle

/-- The circle group `U(1)` is an object of `OrbGpd`.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
theorem exists_orbGpd_circle : ∃ G : OrbGpd.{0}, G.carrier = Circle :=
  ⟨⟨Circle, ⟨1, inferInstance, LieGroup.of_le (n := ⊤) le_top⟩⟩, rfl⟩

/-- The degenerate case: the trivial group, a `0`-dimensional compact Lie group (`n = 0`, charts
to the one-point space `ℝ⁰`), is an object of `OrbGpd`.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
theorem exists_orbGpd_unit : ∃ G : OrbGpd.{0}, G.carrier = Unit :=
  ⟨⟨Unit, ⟨0, ChartedSpace.ofDiscreteTopology, by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit := ChartedSpace.ofDiscreteTopology
    have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Unit)
    exact { contMDiff_mul := contMDiff_of_subsingleton
            contMDiff_inv := contMDiff_of_subsingleton }⟩⟩, rfl⟩

/-- No object of `OrbGpd` is homeomorphic to `ℤ` (a Lie group that is not compact).
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
theorem isEmpty_homeomorph_int (G : OrbGpd.{0}) : IsEmpty (G.carrier ≃ₜ ℤ) :=
  ⟨fun e ↦ by
    have := e.compactSpace
    exact noncompact_univ ℤ isCompact_univ⟩

/-- The trivial homomorphism `H → G` as a vertex of `Map(H ⇉ *, G ⇉ *)`. -/
def trivialObj (H G : OrbGpd.{u}) : OrbGpd.Map H G :=
  ⟨(Functor.const _).obj (SingleObj.star _), continuous_top,
    continuous_induced_rng.2 (by
      exact (continuous_const : Continuous fun _ : Arrow (SingleObj H.carrier) ↦
        (1 : G.carrier)))⟩

/-- Every mapping space `Map_{Orb'}(H, G)` is nonempty: it contains the point `|1, *|` of the
trivial homomorphism.
Catalogue: ht-def-gepner-henriques-global-orbit-category. -/
theorem nonempty_mappingSpace (H G : OrbGpd.{u}) :
    Nonempty (GepnerHenriquesOrbitCategory.mappingSpace H G) := by
  have : Nonempty (SimplexCategory.toTop.{u}.obj ⦋0⦌) :=
    ⟨⟨Classical.arbitrary (SimplexCategory.toTop₀.obj ⦋0⦌)⟩⟩
  exact ⟨coend.ι ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙ nerveSpace (OrbGpd.Map H G))) ⟨0⟩
    (ComposableArrows.mk₀ (trivialObj H G),
      Classical.arbitrary (SimplexCategory.toTop.{u}.obj ⦋0⦌))⟩

/-- The indiscrete space of propositions (every map into it is continuous). -/
def indiscreteProp : TopCat.{u} := @TopCat.of (ULift.{u} Prop) ⊤

/-- A point of `Δⁿ` is a vertex (some barycentric coordinate is `1`). -/
def IsVertex {n : SimplexCategory} (t : SimplexCategory.toTop₀.obj n) : Prop :=
  ∃ i, (show stdSimplex ℝ (Fin (n.len + 1)) from t) i = 1

/-- An injective (face) map of simplices preserves and reflects being a vertex. -/
theorem exists_map_eq_one_iff {m n : ℕ} (g : Fin m → Fin n) (hg : Function.Injective g)
    (t : stdSimplex ℝ (Fin m)) : (∃ i, stdSimplex.map g t i = 1) ↔ ∃ i, t i = 1 := by
  classical
  have key : ∀ k, stdSimplex.map g t (g k) = t k := fun k ↦ by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single k (fun b hb hbk ↦ absurd (hg (Finset.mem_filter.1 hb).2) hbk)
      (fun hk ↦ (hk (by simp)).elim)]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : ∃ k, g k = i
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, (key k).symm.trans hi⟩
    · push Not at h
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_zero (fun b hb ↦ absurd (Finset.mem_filter.1 hb).2 (h b))] at hi
      exact absurd hi zero_ne_one
  · rintro ⟨k, hk⟩
    exact ⟨g k, (key k).trans hk⟩

/-- Every mapping space `Map_{Orb'}(H, G)` has two distinct points: the vertex of the trivial
homomorphism and the midpoint of its identity `1`-simplex. The realization is fat: for
`H = G = e` the thin realization of the point `Map(e, e)` would be a point, while the fat one
keeps the nondegenerate `1`-simplex (the points are told apart by ⸢is a vertex⸣, which face
maps preserve and degeneracies do not).
Catalogue: ht-def-gepner-henriques-global-orbit-category. -/
theorem nontrivial_mappingSpace (H G : OrbGpd.{u}) :
    Nontrivial (GepnerHenriquesOrbitCategory.mappingSpace H G) := by
  let F := (SimplexCategory.realizationBifunctor.{u} SemiSimplexCategory.toSimplexCategory).obj
    (SemiSimplexCategory.toSimplexCategory.op ⋙ nerveSpace (OrbGpd.Map H G))
  let v : ∀ j, (F.obj (op j)).obj j ⟶ indiscreteProp.{u} := fun j ↦
    TopCat.ofHom (Y := indiscreteProp.{u}) ⟨fun p ↦ ⟨IsVertex p.2.down⟩, continuous_top⟩
  have hv : ∀ ⦃i j : SemiSimplexCategory⦄ (g : i ⟶ j),
      (F.map g.op).app i ≫ v i = (F.obj (op j)).map g ≫ v j := fun i j g ↦ by
    ext p
    exact congrArg ULift.up (propext (exists_map_eq_one_iff _
      (SimplexCategory.mono_iff_injective.1
        (inferInstance : Mono (SemiSimplexCategory.toSimplexCategory.map g))) _).symm)
  let x₀ : SimplexCategory.toTop₀.obj ⦋0⦌ := show stdSimplex ℝ (Fin 1) from stdSimplex.vertex 0
  let x₁ : SimplexCategory.toTop₀.obj ⦋1⦌ := show stdSimplex ℝ (Fin 2) from
    ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp only [Fin.sum_univ_two]; norm_num⟩
  have h₀ : IsVertex x₀ := ⟨0, by simp [x₀]⟩
  have h₁ : ¬ IsVertex x₁ := by
    rintro ⟨i, hi⟩
    change (1 / 2 : ℝ) = 1 at hi
    norm_num at hi
  have e : ∀ j x, coend.desc v hv (coend.ι F j x) = v j x := fun j x ↦ by
    rw [← ConcreteCategory.comp_apply, coend.ι_desc]
  refine ⟨coend.ι F ⟨0⟩ (ComposableArrows.mk₀ (trivialObj H G), ⟨x₀⟩),
    coend.ι F ⟨1⟩ (ComposableArrows.mk₁ (𝟙 (trivialObj H G)), ⟨x₁⟩), fun h ↦ h₁ ?_⟩
  have h' : IsVertex x₀ = IsVertex x₁ :=
    congrArg ULift.down ((e _ _).symm.trans ((congrArg _ h).trans (e _ _)))
  exact h'.mp h₀

/-- A subgroup as an object of `Orbit'(G)`. -/
abbrev obj {G : Type u} [Group G] (H : Subgroup G) : CosetOrbitCategory G := H

/-- For nontrivial `G` there is no morphism `G ⟶ e` in `Orbit'(G)` (no `G`-map `G/G → G`).
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
theorem isEmpty_hom_top_bot (G : Type u) [Group G] [Nontrivial G] :
    IsEmpty (obj (⊤ : Subgroup G) ⟶ obj ⊥) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := x.2 g (Subgroup.mem_top g)
  rw [← QuotientGroup.out_eq' x.1, MulAction.Quotient.smul_mk, smul_eq_mul,
    QuotientGroup.eq] at this
  have h1 : (g * x.1.out)⁻¹ * x.1.out = 1 := Subgroup.mem_bot.1 this
  exact hg (by
    rw [show g = x.1.out * ((g * x.1.out)⁻¹ * x.1.out)⁻¹ * x.1.out⁻¹ by group, h1]
    group)

/-- The composite of `uK : H ⟶ K` and `vL : K ⟶ L` in `Orbit'(G)` is `uvL`.
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
theorem val_comp_mk {G : Type u} [Group G] {H K L : CosetOrbitCategory G} (u v : G)
    (hu : ∀ h ∈ H.subgroup, h • (u : G ⧸ K.subgroup) = u)
    (hv : ∀ k ∈ K.subgroup, k • (v : G ⧸ L.subgroup) = v) :
    Subtype.val (p := fun x : G ⧸ L.subgroup ↦ ∀ h ∈ H.subgroup, h • x = x)
      (CategoryStruct.comp (X := H) (Y := K) (Z := L) (Subtype.mk _ hu) (Subtype.mk _ hv)) =
      ((u * v : G) : G ⧸ L.subgroup) := by
  show (u : G ⧸ K.subgroup).out • (v : G ⧸ L.subgroup) = _
  obtain ⟨k, hk, e⟩ : ∃ k ∈ K.subgroup, (u : G ⧸ K.subgroup).out = u * k :=
    ⟨u⁻¹ * (u : G ⧸ K.subgroup).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm,
      by group⟩
  rw [e, mul_smul, hv k hk, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Every coset `x ∈ G ⧸ K` is a morphism `e ⟶ K` out of the trivial subgroup.
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
theorem exists_hom_bot {G : Type u} [Group G] (K : CosetOrbitCategory G) (x : G ⧸ K.subgroup) :
    ∃ f : obj (⊥ : Subgroup G) ⟶ K, Subtype.val f = x :=
  ⟨Subtype.mk x fun h hh ↦ by rw [Subgroup.mem_bot.1 hh, one_smul], rfl⟩

section Laws

variable {C : Type u} [Groupoid.{v} C] [TopologicalSpace C] [TopologicalSpace (Arrow C)]
  [IsTopologicalGroupoid C]

/-- Inversion is a homeomorphism of the space of morphisms. -/
noncomputable def invHomeomorph : Arrow C ≃ₜ Arrow C where
  toFun f := Arrow.mk (Groupoid.inv f.hom)
  invFun f := Arrow.mk (Groupoid.inv f.hom)
  left_inv f := by simp [Groupoid.inv_eq_inv]
  right_inv f := by simp [Groupoid.inv_eq_inv]
  continuous_toFun := IsTopologicalGroupoid.continuous_inv
  continuous_invFun := IsTopologicalGroupoid.continuous_inv

/-- Inversion exchanges source and target, and is a homeomorphism of the space of morphisms. -/
theorem exists_homeomorph_inv :
    ∃ e : Arrow C ≃ₜ Arrow C, ∀ f, (e f).left = f.right ∧ (e f).right = f.left :=
  ⟨invHomeomorph, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The space of objects sits in the space of morphisms by the identities. -/
theorem isEmbedding_id : IsEmbedding fun x : C ↦ Arrow.mk (𝟙 x) :=
  .of_leftInverse (f := fun f : Arrow C ↦ f.left) (fun _ ↦ rfl)
    IsTopologicalGroupoid.continuous_left IsTopologicalGroupoid.continuous_id

end Laws

section ActionGroupoid

variable (G X : Type u) [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]

/-- An arrow of the action groupoid `X//G` as the pair of the group element and its source. -/
def actionPair (f : @Arrow (ActionCategory G X) Groupoid.toCategory) : G × X :=
  (f.hom.val, f.left.back)

/-- The objects of `X//G` with the topology of `X`. -/
@[instance_reducible]
def actionTopology : TopologicalSpace (ActionCategory G X) :=
  .induced ActionCategory.back inferInstance

/-- The arrows of `X//G` with the topology of `G × X`. -/
@[instance_reducible]
def actionArrowTopology : TopologicalSpace (@Arrow (ActionCategory G X) Groupoid.toCategory) :=
  .induced (actionPair G X) inferInstance

attribute [local instance] actionTopology actionArrowTopology

/-- The action groupoid `X//G` of a continuous action of a topological group is a topological
groupoid: objects `X`, morphisms `G × X`. -/
theorem isTopologicalGroupoid_action [IsTopologicalGroup G] [ContinuousSMul G X] :
    IsTopologicalGroupoid (ActionCategory G X) := by
  have hp : Continuous (actionPair G X) := continuous_induced_dom
  have ht : ∀ f : @Arrow (ActionCategory G X) Groupoid.toCategory,
      f.right.back = (actionPair G X f).1 • (actionPair G X f).2 := fun f ↦ f.hom.property.symm
  refine ⟨continuous_induced_rng.2 hp.snd,
    continuous_induced_rng.2 ((hp.fst.smul hp.snd).congr fun f ↦ (ht f).symm),
    continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_⟩
  · exact ((continuous_const (y := (1 : G))).prodMk continuous_induced_dom).congr fun _ ↦ rfl
  · exact (hp.fst.inv.prodMk (hp.fst.smul hp.snd)).congr fun f ↦ Prod.ext rfl (ht f).symm
  · have h₁ := hp.comp (continuous_fst.comp (continuous_subtype_val (p := fun p :
      @Arrow (ActionCategory G X) Groupoid.toCategory ×
        @Arrow (ActionCategory G X) Groupoid.toCategory => p.1.right = p.2.left)))
    have h₂ := hp.comp (continuous_snd.comp (continuous_subtype_val (p := fun p :
      @Arrow (ActionCategory G X) Groupoid.toCategory ×
        @Arrow (ActionCategory G X) Groupoid.toCategory => p.1.right = p.2.left)))
    refine ((h₂.fst.mul h₁.fst).prodMk h₁.snd).congr ?_
    rintro ⟨⟨⟨a, b, f⟩, ⟨b', c, g⟩⟩, h⟩
    obtain rfl : b = b' := h
    refine Prod.ext ?_ rfl
    change _ = (g.val * 1 * f.val : G)
    rw [mul_one]
    rfl

end ActionGroupoid

attribute [local instance] actionTopology actionArrowTopology in
/-- The circle acting on itself by translation, as an object of `TopGpd`: its space of objects is
the circle, which is not discrete. -/
theorem exists_topGpd_not_discrete_objects :
    ∃ A : TopGpd.{0, 0}, ¬ DiscreteTopology A.carrier := by
  refine ⟨@TopologicalGroupoid.mk (ActionCategory Circle Circle) _ _ _
    (isTopologicalGroupoid_action Circle Circle), fun h ↦ ?_⟩
  have hc : Continuous fun z : Circle ↦ ActionCategory.objEquiv Circle Circle z :=
    continuous_induced_rng.2 (continuous_id.congr fun _ ↦ rfl)
  have : DiscreteTopology Circle :=
    DiscreteTopology.of_continuous_injective hc (Equiv.injective _)
  have hsub := PreconnectedSpace.trivial_of_discrete (X := Circle)
  exact Circle.exp_pi_ne_one (Subsingleton.elim _ _)

/-- The `1`-morphisms of `TopGpd` are continuous functors composed as functors: squaring the
circle twice gives the fourth power, and squaring has an automorphism other than the identity. -/
theorem circleTopGpd_square :
    (∀ z : Circle, @id Circle ((MappingGroupoid.toFunctor (@CategoryStruct.comp TopGpd.{0, 0} _
      circleTopGpd circleTopGpd circleTopGpd squareObj squareObj)).map
      (show SingleObj.star Circle ⟶ SingleObj.star Circle from z)) = z ^ 4) ∧
      ∃ α : MappingGroupoid.Hom squareObj squareObj, α.natTrans ≠ 𝟙 _ := by
  refine ⟨fun z ↦ ?_, squareAut, fun h ↦ squareAut_app_ne_one ?_⟩
  · change (z ^ 2) ^ 2 = z ^ 4
    rw [← pow_mul]
  · rw [h]
    rfl

section TwoCategory

/-- Some functor has an automorphism other than the identity in `TopGpd`: squaring the circle. -/
theorem exists_topGpd_aut_ne_id :
    ∃ (A : TopGpd.{0, 0}) (F : A ⟶ A) (α : F ⟶ F), α ≠ 𝟙 F :=
  ⟨circleTopGpd, squareObj, squareAut, fun h ↦ squareAut_app_ne_one (by rw [h]; rfl)⟩

/-- The constant functor at an object `x`, a `1`-morphism of `TopGpd`. -/
def constHom (A B : TopGpd.{0, 0}) (x : B.carrier) : A ⟶ B :=
  ⟨(Functor.const _).obj x, continuous_const, by
    exact (continuous_const : Continuous fun _ : Arrow A.carrier ↦ Arrow.mk (𝟙 x))⟩

/-- A natural transformation with continuous components is a `2`-isomorphism. -/
def isoOfHom {A B : TopGpd.{0, 0}} {F G : A ⟶ B} (α : MappingGroupoid.Hom F G) : F ≅ G :=
  (Groupoid.isoEquivHom (C := MappingGroupoid A.carrier B.carrier) F G).symm α

/-- The one-point groupoid represents the objects: the `1`-morphisms from it to `A` are the
objects of `A`. -/
theorem exists_topGpd_point :
    ∃ P : TopGpd.{0, 0}, ∀ A : TopGpd.{0, 0}, Nonempty ((P ⟶ A) ≃ A.carrier) := by
  refine ⟨⟨SingleObj PUnit⟩, fun A ↦ ⟨{
    toFun F := (MappingGroupoid.toFunctor F).obj (SingleObj.star PUnit.{1})
    invFun x := constHom _ _ x
    left_inv := ?_
    right_inv _ := rfl }⟩⟩
  rintro ⟨F, h, h'⟩
  have : (Functor.const (SingleObj PUnit)).obj (F.obj (SingleObj.star PUnit.{1})) = F :=
    Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
      obtain rfl : f = 𝟙 x := rfl
      simp
  simp only [constHom]
  congr

attribute [local instance] actionTopology actionArrowTopology

/-- A topological group acting on itself by translation is equivalent to a point in `TopGpd`. -/
theorem nonempty_equivalence_translation (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Nonempty (Bicategory.Equivalence
      (@TopologicalGroupoid.mk (ActionCategory G G) _ _ _ (isTopologicalGroupoid_action G G) :
        TopGpd.{0, 0})
      ⟨SingleObj PUnit⟩) := by
  refine ⟨.mkOfAdjointifyCounit (f := constHom _ _ (SingleObj.star PUnit.{1}))
    (g := constHom _ _ (ActionCategory.objEquiv G G 1))
    (isoOfHom ⟨⟨fun x ↦ ⟨x.back⁻¹, inv_mul_cancel x.back⟩, fun x y f ↦ Subtype.ext ?_⟩,
      continuous_induced_rng.2 ?_⟩)
    (isoOfHom ⟨⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ rfl⟩, continuous_induced_rng.2 continuous_const⟩)⟩
  · have h : f.val * x.back = y.back := f.property
    change y.back⁻¹ * f.val = 1 * x.back⁻¹
    rw [← h]
    group
  · have h : Continuous (ActionCategory.back : ActionCategory G G → G) := continuous_induced_dom
    exact (h.inv.prodMk h).congr fun _ ↦ rfl

/-- There is no continuous logarithm on the circle. -/
theorem not_exists_continuous_log :
    ¬ ∃ f : Circle → ℝ, Continuous f ∧ ∀ z, Circle.exp (f z) * z = 1 := by
  rintro ⟨f, hf, h⟩
  have hw : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hg : Continuous fun z ↦ f (Circle.exp Real.pi * z) :=
    hf.comp (continuous_const.mul continuous_id)
  obtain ⟨z, hz⟩ : ∃ z, f z = f (Circle.exp Real.pi * z) := by
    rcases le_total (f 1) (f (Circle.exp Real.pi * 1)) with h1 | h1
    · exact intermediate_value_univ₂ (a := 1) (b := Circle.exp Real.pi) hf hg h1
        (by simpa [hw] using h1)
    · exact intermediate_value_univ₂ (a := Circle.exp Real.pi) (b := 1) hf hg
        (by simpa [hw] using h1) h1
  have h2 := h (Circle.exp Real.pi * z)
  rw [← hz, mul_left_comm, h z, mul_one] at h2
  exact Circle.exp_pi_ne_one h2

/-- The rotations of the circle, as an action of the real line. -/
noncomputable local instance : MulAction (Multiplicative ℝ) Circle where
  smul t z := Circle.exp t.toAdd * z
  one_smul z := by
    change Circle.exp 0 * z = z
    rw [Circle.exp_zero, one_mul]
  mul_smul s t z := by
    change Circle.exp (s.toAdd + t.toAdd) * z = Circle.exp s.toAdd * (Circle.exp t.toAdd * z)
    rw [Circle.exp_add, mul_assoc]

local instance : ContinuousSMul (Multiplicative ℝ) Circle :=
  ⟨(Circle.exp.continuous.comp continuous_fst).mul continuous_snd⟩

/-- A continuous map of the objects of a groupoid with only identities, as a `1`-morphism
of `TopGpd`. -/
def ofContinuousObj {A B : TopGpd.{0, 0}} (hA : ∀ {x y : A.carrier}, (x ⟶ y) → x = y)
    (f : A.carrier → B.carrier) (hf : Continuous f) : A ⟶ B where
  toFunctor :=
    { obj := f
      map g := eqToHom (congrArg f (hA g))
      map_comp _ _ := (eqToHom_trans _ _).symm }
  continuous_obj := hf
  continuous_mapArrow := by
    have h : Continuous fun g : Arrow A.carrier ↦ Arrow.mk (𝟙 (f g.left)) :=
      IsTopologicalGroupoid.continuous_id.comp (hf.comp IsTopologicalGroupoid.continuous_left)
    refine h.congr ?_
    rintro ⟨x, y, g⟩
    obtain rfl : x = y := hA g
    rfl

/-- The `2`-morphisms of `TopGpd` are continuous: with the real line rotating the circle, the
identity of the circle and a constant are isomorphic as functors, but not in `TopGpd`, as there is
no continuous logarithm. -/
theorem exists_topGpd_iso_functors_not_iso :
    ∃ (A B : TopGpd.{0, 0}) (F G : A ⟶ B),
      Nonempty (MappingGroupoid.toFunctor F ≅ MappingGroupoid.toFunctor G) ∧ IsEmpty (F ≅ G) := by
  let A : TopGpd.{0, 0} := @TopologicalGroupoid.mk
    (ActionCategory (⊥ : Subgroup Circle) Circle) _ _ _ (isTopologicalGroupoid_action _ _)
  let B : TopGpd.{0, 0} := @TopologicalGroupoid.mk
    (ActionCategory (Multiplicative ℝ) Circle) _ _ _ (isTopologicalGroupoid_action _ _)
  have hA {x y : A.carrier} (f : x ⟶ y) : x = y := by
    have h : f.val.val * ActionCategory.back x = ActionCategory.back y := f.property
    rw [Subgroup.mem_bot.1 f.val.property, one_mul] at h
    exact (ActionCategory.objEquiv _ _).symm.injective h
  let F : A ⟶ B := ofContinuousObj hA
    (fun x ↦ ActionCategory.objEquiv (Multiplicative ℝ) Circle (ActionCategory.back x))
    (continuous_induced_rng.2 continuous_induced_dom)
  refine ⟨A, B, F, constHom A B (ActionCategory.objEquiv _ _ 1), ⟨?_⟩, ⟨fun α ↦ ?_⟩⟩
  · choose t ht using fun z : Circle ↦ Circle.exp_surjective z⁻¹
    refine NatIso.ofComponents (fun x ↦ Groupoid.isoEquivHom _ _ |>.symm
      ⟨Multiplicative.ofAdd (t (ActionCategory.back x)), ?_⟩) fun {x y} f ↦ ?_
    · change Circle.exp (t (ActionCategory.back x)) * ActionCategory.back x = 1
      rw [ht, inv_mul_cancel]
    · obtain rfl : x = y := hA f
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine not_exists_continuous_log ⟨fun z ↦ Multiplicative.toAdd
      (actionPair _ _ (Arrow.mk (α.hom.natTrans.app (ActionCategory.objEquiv _ _ z)))).1, ?_,
      fun z ↦ (α.hom.natTrans.app (ActionCategory.objEquiv _ _ z)).property⟩
    have hz : Continuous fun z : Circle ↦ ActionCategory.objEquiv (⊥ : Subgroup Circle) Circle z :=
      continuous_induced_rng.2 continuous_id
    have hp : Continuous (actionPair (Multiplicative ℝ) Circle) := continuous_induced_dom
    exact hp.fst.comp (α.hom.continuous_app.comp hz)

end TwoCategory

section InverseDiscontinuous

/-- A copy of `ℤ`, written multiplicatively, for an unusual topology. -/
def UpperInt : Type := Multiplicative ℤ

noncomputable local instance : CommGroup UpperInt := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The integer of an element of `UpperInt`. -/
def upperToInt (m : UpperInt) : ℤ := Multiplicative.toAdd m

noncomputable local instance : TopologicalSpace UpperInt := .induced upperToInt (Topology.upperSet ℤ)

/-- Non-example failing only continuity of inversion: on `ℤ` with the up-sets open, addition is
continuous and negation is not, so `ℤ ⇉ *` is no topological groupoid. -/
theorem not_isTopologicalGroupoid_upperInt :
    ¬ IsTopologicalGroupoid (SingleObj UpperInt) := fun h ↦ by
  have hm : Continuous fun m : UpperInt ↦
      (Arrow.mk (show SingleObj.star UpperInt ⟶ SingleObj.star UpperInt from m)) :=
    continuous_induced_rng.2 (continuous_id.congr fun _ ↦ rfl)
  have hf : Continuous fun f : Arrow (SingleObj UpperInt) ↦ @id UpperInt f.hom :=
    continuous_induced_dom
  have hi : Continuous fun m : UpperInt ↦ m⁻¹ :=
    (hf.comp (h.continuous_inv.comp hm)).congr fun _ ↦ rfl
  have ho : IsOpen (upperToInt ⁻¹' Set.Ici (0 : ℤ)) :=
    ⟨_, isUpperSet_Ici (0 : ℤ), rfl⟩
  obtain ⟨U, hU, e⟩ := ho.preimage hi
  have hU' : IsUpperSet U := hU
  have key : ∀ a : ℤ, a ∈ U ↔ 0 ≤ -a := fun a ↦ Set.ext_iff.1 e (Multiplicative.ofAdd a)
  have h0 : (0 : ℤ) ∈ U := (key 0).2 (by norm_num)
  have h1 := (key 1).1 (hU' zero_le_one h0)
  norm_num at h1

/-- Continuity of multiplication does not suffice: some group with continuous multiplication
gives no topological groupoid. -/
theorem exists_continuousMul_not_isTopologicalGroupoid :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      ContinuousMul G ∧ ¬ IsTopologicalGroupoid (SingleObj G) := by
  refine ⟨UpperInt, inferInstance, inferInstance, ⟨?_⟩, not_isTopologicalGroupoid_upperInt⟩
  let _ : TopologicalSpace ℤ := Topology.upperSet ℤ
  refine continuous_induced_rng.2 ⟨fun U hU ↦ ?_⟩
  rw [isOpen_prod_iff]
  intro a b hab
  refine ⟨upperToInt ⁻¹' Set.Ici (upperToInt a), upperToInt ⁻¹' Set.Ici (upperToInt b),
    ⟨_, isUpperSet_Ici _, rfl⟩, ⟨_, isUpperSet_Ici _, rfl⟩, le_refl (upperToInt a),
    le_refl (upperToInt b), fun x hx ↦ ?_⟩
  exact (show IsUpperSet U from hU)
    (show upperToInt a + upperToInt b ≤ upperToInt x.1 + upperToInt x.2 from
      add_le_add hx.1 hx.2) hab

end InverseDiscontinuous

section CompositionDiscontinuous

/-- A copy of `ℤ`, written multiplicatively, for an unusual topology. -/
def CofiniteInt : Type := Multiplicative ℤ

noncomputable local instance : CommGroup CofiniteInt :=
  inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The point of the cofinite space of an element of `CofiniteInt`. -/
def toCofinite (m : CofiniteInt) : CofiniteTopology ℤ := CofiniteTopology.of (Multiplicative.toAdd m)

/-- The element of `CofiniteInt` of a point of the cofinite space. -/
def ofCofinite (a : CofiniteTopology ℤ) : CofiniteInt :=
  Multiplicative.ofAdd (CofiniteTopology.of.symm a)

local instance : TopologicalSpace CofiniteInt := .induced toCofinite inferInstance

/-- Non-example failing only continuity of composition: on `ℤ` with the cofinite topology negation
is continuous and addition is not jointly continuous, so `ℤ ⇉ *` is no topological groupoid. -/
theorem not_isTopologicalGroupoid_cofiniteInt :
    ¬ IsTopologicalGroupoid (SingleObj CofiniteInt) := fun h ↦ by
  let g : CofiniteTopology ℤ → Arrow (SingleObj CofiniteInt) := fun a ↦
    Arrow.mk (show SingleObj.star CofiniteInt ⟶ SingleObj.star CofiniteInt from ofCofinite a)
  have hm : Continuous g :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_id.congr fun _ ↦ rfl))
  have hf₀ : Continuous fun f : Arrow (SingleObj CofiniteInt) ↦ @id CofiniteInt f.hom :=
    continuous_induced_dom
  have hf : Continuous fun f : Arrow (SingleObj CofiniteInt) ↦
      toCofinite (@id CofiniteInt f.hom) :=
    (continuous_induced_dom (f := toCofinite)).comp hf₀
  have hc : Continuous fun p : CofiniteTopology ℤ × CofiniteTopology ℤ ↦
      toCofinite (ofCofinite p.2 * ofCofinite p.1) :=
    (hf.comp (h.continuous_comp.comp (((hm.comp continuous_fst).prodMk
      (hm.comp continuous_snd)).subtype_mk fun _ ↦ rfl))).congr fun p ↦ by
        show toCofinite (ofCofinite p.2 * 1 * ofCofinite p.1) = _
        rw [mul_one]
  have hs : IsOpen ({CofiniteTopology.of (0 : ℤ)}ᶜ : Set (CofiniteTopology ℤ)) :=
    (CofiniteTopology.isOpen_iff'.2 (Or.inr (by simp)))
  obtain ⟨u, v, hu, hv, h1, h0, huv⟩ := isOpen_prod_iff.1 (hs.preimage hc)
    (CofiniteTopology.of 1) (CofiniteTopology.of 0) (fun e ↦ by
      have e' : (0 : ℤ) + 1 = 0 := CofiniteTopology.of.injective e
      norm_num at e')
  have fu := (CofiniteTopology.isOpen_iff.1 hu) ⟨_, h1⟩
  have fv := (CofiniteTopology.isOpen_iff.1 hv) ⟨_, h0⟩
  have hbad : ((fun a : ℤ ↦ CofiniteTopology.of a) ⁻¹' uᶜ ∪
      (fun a : ℤ ↦ CofiniteTopology.of (-a)) ⁻¹' vᶜ).Finite :=
    (fu.preimage (CofiniteTopology.of.injective.injOn)).union
      (fv.preimage (fun a _ b _ e ↦ neg_injective (CofiniteTopology.of.injective e)))
  obtain ⟨a, ha⟩ := hbad.exists_notMem
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at ha
  exact huv (Set.mk_mem_prod ha.1 ha.2) (congrArg CofiniteTopology.of (neg_add_cancel a))

end CompositionDiscontinuous

section IdentitiesDiscontinuous

local instance : TopologicalSpace (Discrete Bool) := ⊤
local instance : TopologicalSpace (Arrow (Discrete Bool)) := ⊥

/-- Non-example failing only continuity of the identities: morphisms discrete, objects
indiscrete. -/
theorem not_isTopologicalGroupoid_discreteArrows :
    ¬ IsTopologicalGroupoid (Discrete Bool) := fun h ↦ by
  have : DiscreteTopology (Arrow (Discrete Bool)) := ⟨rfl⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1
    (h.continuous_id.isOpen_preimage {Arrow.mk (𝟙 (⟨true⟩ : Discrete Bool))}
      (isOpen_discrete _)) with h0 | h0
  · exact (Set.ext_iff.1 h0 (⟨true⟩ : Discrete Bool)).1 rfl
  · have hm := (Set.ext_iff.1 h0 (⟨false⟩ : Discrete Bool)).2 trivial
    exact Bool.false_ne_true (congrArg Discrete.as
      (congrArg (fun f : Arrow (Discrete Bool) ↦ f.left) (Set.mem_singleton_iff.1 hm)))

end IdentitiesDiscontinuous

end CategoryTheory.Sanity

namespace SSet.Quasicategory.Sanity

/-- The identity of a quasi-category is a quotient functor. Catalogue: ht-def-quotient-functor. -/
theorem isQuotientFunctor_id (X : SSet.{u}) [X.Quasicategory] : IsQuotientFunctor (𝟙 X) := by
  refine ⟨fun y ↦ ⟨y, Edge.id y, ?_⟩, fun s t e ↦ ⟨e, Or.inl ⟨Edge.CompStruct.compId e⟩⟩⟩
  show CategoryTheory.IsIso (Truncated.HomotopyCategory.homMk (Edge.id y).toTruncated)
  rw [Edge.toTruncated_id]
  convert (inferInstance : CategoryTheory.IsIso
    (𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) y)))
  exact Truncated.HomotopyCategory.homMk_id _

/-- The fold map `N(Discrete Bool) → N(Discrete Unit)` is essentially surjective but not a
quotient functor: the identity of `*` does not lift to an edge `true → false`.
Catalogue: ht-def-quotient-functor. -/
theorem not_isQuotientFunctor_fold :
    ¬ IsQuotientFunctor (nerveMap (Discrete.functor fun _ : Bool ↦ (⟨()⟩ : Discrete Unit))) := by
  rintro ⟨-, h⟩
  set f := nerveMap (Discrete.functor fun _ : Bool ↦ (⟨()⟩ : Discrete Unit))
  have hst : f.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨false⟩ : Discrete Bool)) =
      f.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨true⟩ : Discrete Bool)) :=
    ComposableArrows.ext₀ (Discrete.ext (Subsingleton.elim _ _))
  obtain ⟨d, -⟩ := h (ComposableArrows.mk₀ (⟨true⟩ : Discrete Bool))
    (ComposableArrows.mk₀ (⟨false⟩ : Discrete Bool)) (hst ▸ Edge.id _)
  have h0 : d.edge.obj 0 = ⟨true⟩ :=
    congrArg (fun σ : ComposableArrows (Discrete Bool) 0 ↦ σ.obj 0) d.src_eq
  have h1 : d.edge.obj 1 = ⟨false⟩ :=
    congrArg (fun σ : ComposableArrows (Discrete Bool) 0 ↦ σ.obj 0) d.tgt_eq
  exact Bool.false_ne_true (congrArg Discrete.as (h0.symm.trans
    ((Discrete.ext (Discrete.eq_of_hom (d.edge.map (homOfLE (by decide))))).trans h1))).symm

/-- `N(∅) → N(*)` is not a quotient functor (not essentially surjective), although every edge
lifts vacuously. Catalogue: ht-def-quotient-functor. -/
theorem not_isQuotientFunctor_empty :
    ¬ IsQuotientFunctor (nerveMap (Discrete.functor fun x : PEmpty.{1} ↦
      (x.elim : Discrete Unit))) := by
  rintro ⟨h, -⟩
  obtain ⟨x, -⟩ := h (ComposableArrows.mk₀ (⟨()⟩ : Discrete Unit))
  exact (x.obj 0).as.elim

/-- Every vertex of a quasi-category is isomorphic to itself (the degenerate edge). -/
theorem isIsomorphic_self {X : SSet.{u}} [X.Quasicategory] (y : X _⦋0⦌) : IsIsomorphic y y := by
  refine ⟨Edge.id y, ?_⟩
  show CategoryTheory.IsIso (Truncated.HomotopyCategory.homMk (Edge.id y).toTruncated)
  rw [Edge.toTruncated_id]
  convert (inferInstance : CategoryTheory.IsIso
    (𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) y)))
  exact Truncated.HomotopyCategory.homMk_id _

/-- The nerve of a functor that is surjective on objects and full is a quotient
functor. -/
theorem isQuotientFunctor_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.Full] (hF : Function.Surjective F.obj) :
    IsQuotientFunctor (nerveMap F) := by
  refine ⟨fun y ↦ ?_, fun s t e ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨a, rfl⟩ := hF b
    exact ⟨nerveEquiv.symm a, (nerveMap_app_mk₀ F a) ▸ isIsomorphic_self _⟩
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective t
    let ψ : a ⟶ b := F.preimage (nerve.homEquiv e)
    refine ⟨nerve.edgeMk ψ, ?_⟩
    have : (nerve.edgeMk ψ).map (nerveMap F) = e := nerve.homEquiv.injective
      ((nerve.homEquiv_edgeMk_map_nerveMap ψ F).trans (F.map_preimage _))
    exact this ▸ Or.inl ⟨Edge.CompStruct.compId _⟩

/-- The category of Kan complexes (a full subcategory of `SSet`). -/
abbrev KanCx : Type 1 := ObjectProperty.FullSubcategory fun X : SSet.{0} ↦ SSet.KanComplex X

/-- Homotopy of maps of Kan complexes. -/
def kanHomRel : HomRel KanCx := fun _ _ f g ↦ Nonempty (SSet.Homotopy f.hom g.hom)

/-- The projection from the category of Kan complexes to its homotopy
category (the homotopy category of spaces), identifying homotopic maps, is a quotient functor.
Catalogue: ht-def-quotient-functor. -/
theorem isQuotientFunctor_kanComplex_homotopy :
    IsQuotientFunctor (nerveMap (Quotient.functor kanHomRel)) :=
  isQuotientFunctor_nerveMap _ fun X ↦ ⟨X.as, rfl⟩

end SSet.Quasicategory.Sanity
