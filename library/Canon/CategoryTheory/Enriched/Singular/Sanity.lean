import Canon.CategoryTheory.Enriched.Singular
import Canon.Lemmas.CategoryTheory.MonoidTopEnriched
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.CompactOpen

/-!
# Tests for `SingularSimplicialCategory.enrichedCategory` and `TopEnrichedDiagram.sing`

Simplices of a singular simplicial set `Sing(X)` are read as continuous maps on the standard
simplex, through Mathlib's `TopCat.toSSetObjEquiv`. The tests give the morphisms, composition
and identities of `Sing(C)`, the formula for `Sing(F)` on simplices, the form of the source with
mapping spaces in the compact-open topology, and the multiplication of the real line as an
example in which a path of morphisms acts by a path of maps.
-/

namespace CategoryTheory.TopEnrichedDiagram.SingSanity

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The comparison `Sing(X) × Sing(Y) → Sing(X × Y)` on simplices: a pair of continuous maps
`a`, `b` on the standard simplex goes to `z ↦ (a z, b z)`. -/
theorem toSSetObjEquiv_μ_apply (X Y : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (p : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y).obj n)
    (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (X ⊗ Y).toSSetObjEquiv n ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n p) z =
      (X.toSSetObjEquiv n p.1 z, Y.toSSetObjEquiv n p.2 z) := by
  have h := TopCat.toSSet_μ_app_down X Y n p
  change ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n p).down.hom (ULift.up z) = _
  rw [h]
  rfl

section SingularCategory

variable {C : Type u} [EnrichedCategory TopCat.{v} C]

/-- The simplicial set of morphisms of `Sing(C)` from `c` to `d` is `Sing(Map_C(c, d))`. -/
theorem hom_eq (c d : SingularSimplicialCategory C) :
    EnrichedCategory.Hom (V := SSet.{v}) c d =
      TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d) :=
  rfl

/-- The enrichment of `Sing(C)` is the one that Mathlib's change of enrichment along the lax
monoidal singular functor gives on `TransportEnrichment TopCat.toSSet C`, the same type `C`
under another name. -/
theorem enrichedCategory_eq_transportEnrichment :
    SingularSimplicialCategory.enrichedCategory C =
      (inferInstance : EnrichedCategory SSet.{v} (TransportEnrichment TopCat.toSSet.{v} C)) :=
  rfl

/-- Composition in `Sing(C)`: simplices `σ : |Δⁿ| → Map_C(c, d)` and `τ : |Δⁿ| → Map_C(d, e)`
compose to the simplex `z ↦ σ z ≫ τ z` of `Map_C(c, e)`. -/
theorem eComp_apply (c d e : SingularSimplicialCategory C) (n : SimplexCategoryᵒᵖ)
    (p : (EnrichedCategory.Hom (V := SSet.{v}) c d ⊗
      EnrichedCategory.Hom (V := SSet.{v}) d e).obj n)
    (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c e).toSSetObjEquiv n
        ((eComp SSet.{v} c d e).app n p) z =
      (eComp TopCat.{v} (C := C) c d e).hom
        ((EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d).toSSetObjEquiv n p.1 z,
          (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e).toSSetObjEquiv n p.2 z) :=
  congrArg (eComp TopCat.{v} (C := C) c d e).hom
    (toSSetObjEquiv_μ_apply (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d)
      (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e) n p z)

/-- Identities of `Sing(C)`: in every dimension the identity of `c` is the constant simplex at
the identity of `c` in `Map_C(c, c)`. -/
theorem eId_apply (c : SingularSimplicialCategory C) (n : SimplexCategoryᵒᵖ)
    (p : (𝟙_ SSet.{v}).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c c).toSSetObjEquiv n
        ((eId SSet.{v} c).app n p) z = (eId TopCat.{v} (C := C) c).hom PUnit.unit :=
  rfl

/-- Composition of vertices of `Sing(C)` is composition of morphisms of `C`. -/
theorem eComp_vertex (c d e : SingularSimplicialCategory C)
    (g : (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d : TopCat.{v}))
    (f : (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e : TopCat.{v})) :
    TopCat.toSSetObj₀Equiv ((eComp SSet.{v} c d e).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm g, TopCat.toSSetObj₀Equiv.symm f)) =
      (eComp TopCat.{v} (C := C) c d e).hom (g, f) := by
  rw [TopCat.toSSetObj₀Equiv_apply]
  exact eComp_apply c d e (op ⦋0⦌)
    (TopCat.toSSetObj₀Equiv.symm g, TopCat.toSSetObj₀Equiv.symm f) default

/-- The ends of an edge of a singular simplicial set: the face `δ 1` is its value at the vertex
`0` of the standard `1`-simplex, the face `δ 0` its value at the vertex `1`. -/
theorem toSSetObj₀Equiv_δ (X : TopCat.{v}) (x : TopCat.toSSet.obj X _⦋1⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 x) =
        X.toSSetObjEquiv (op ⦋1⦌) x (stdSimplex.vertex 0) ∧
      TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 x) =
        X.toSSetObjEquiv (op ⦋1⦌) x (stdSimplex.vertex 1) := by
  have key : ∀ i : Fin 2, TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ i x) =
      X.toSSetObjEquiv (op ⦋1⦌) x (stdSimplex.vertex (i.succAbove 0)) := fun i => by
    have h := TopCat.toSSetObjEquiv_δ_apply x i (stdSimplex.vertex 0)
    rw [stdSimplex.map_vertex] at h
    rw [← h, TopCat.toSSetObj₀Equiv_apply]
    congr 1
    exact Subsingleton.elim _ _
  exact ⟨key 1, key 0⟩

/-- A path of morphisms of `C` with distinct ends gives an edge with distinct ends in the
simplicial set of morphisms of `Sing(C)`: the morphisms of `Sing(C)` see the topology of the
spaces of morphisms of `C`. -/
theorem exists_edge_of_path (c d : C)
    (γ : C(stdSimplex ℝ (Fin 2), (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v})))
    (h : γ (stdSimplex.vertex 0) ≠ γ (stdSimplex.vertex 1)) :
    ∃ σ : (EnrichedCategory.Hom (V := SSet.{v}) (C := SingularSimplicialCategory C) c d :
        SSet.{v}) _⦋1⦌,
      (EnrichedCategory.Hom (V := SSet.{v}) (C := SingularSimplicialCategory C) c d :
          SSet.{v}).δ 1 σ ≠
        (EnrichedCategory.Hom (V := SSet.{v}) (C := SingularSimplicialCategory C) c d :
          SSet.{v}).δ 0 σ := by
  refine ⟨((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv (op ⦋1⦌)).symm γ,
    fun hσ => h ?_⟩
  have h1 := (toSSetObj₀Equiv_δ (EnrichedCategory.Hom (V := TopCat.{v}) c d)
    (((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv (op ⦋1⦌)).symm γ))
  rw [Equiv.apply_symm_apply] at h1
  exact h1.1.symm.trans ((congrArg TopCat.toSSetObj₀Equiv hσ).trans h1.2)

end SingularCategory

section SingularFunctor

variable {C : Type u} [EnrichedCategory TopCat.{v} C] (F : TopEnrichedDiagram.{v} C)

/-- `Sing(F)` sends the object `c` to `Sing(F c)`. -/
theorem sing_obj (c : C) : F.sing.obj c = TopCat.toSSet.obj (F.obj c) :=
  rfl

/-- The formula for `Sing(F)` on morphisms: the `n`-simplex `σ : |Δⁿ| → Map_C(c, d)` sends an
`m`-simplex `x : |Δᵐ| → F c`, over `θ : [m] → [n]`, to the simplex `z ↦ σ (θ z) · x z` of
`F d`. -/
theorem sing_map_apply (c d : C) (n m : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d)).obj n) (θ : n ⟶ m)
    (x : (TopCat.toSSet.obj (F.obj c)).obj m) (z : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    (F.obj d).toSSetObjEquiv m (((F.sing.map c d).app n σ).app m θ x) z =
      (F.act c d).hom
        ((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ
            (stdSimplex.map θ.unop z),
          (F.obj c).toSSetObjEquiv m x z) :=
  congrArg (F.act c d).hom
    (toSSetObjEquiv_μ_apply (EnrichedCategory.Hom (V := TopCat.{v}) c d) (F.obj c) m
      ((TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d)).map θ σ, x) z)

/-- Every path of morphisms of `C` acts through `Sing(F)`: for a continuous map
`γ : |Δ¹| → Map_C(c, d)` there is an edge `σ` of the simplicial set of morphisms of `Sing(C)`
from `c` to `d` which `Sing(F)` sends to the map taking an edge `x` of `Sing(F c)` to the edge
`z ↦ γ z · x z` of `Sing(F d)`. -/
theorem exists_sing_map_of_path (c d : C)
    (γ : C(stdSimplex ℝ (Fin 2), (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v})))
    (x : TopCat.toSSet.obj (F.obj c) _⦋1⦌) :
    ∃ σ : (EnrichedCategory.Hom (V := SSet.{v}) (C := SingularSimplicialCategory C) c d :
        SSet.{v}) _⦋1⦌,
      ∀ z : stdSimplex ℝ (Fin 2),
        (F.obj d).toSSetObjEquiv (op ⦋1⦌)
            (((F.sing.map c d).app (op ⦋1⦌) σ).app (op ⦋1⦌) (𝟙 _) x) z =
          (F.act c d).hom (γ z, (F.obj c).toSSetObjEquiv (op ⦋1⦌) x z) := by
  refine ⟨((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv (op ⦋1⦌)).symm γ,
    fun z => ?_⟩
  rw [sing_map_apply]
  congr 2
  rw [Equiv.apply_symm_apply]
  congr 1
  exact stdSimplex.map_id_apply z

/-- The continuous map `F c → F d`, `y ↦ φ · y`, of a morphism `φ` of `C`. -/
def actOf (c d : C) (φ : (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v})) :
    F.obj c ⟶ F.obj d :=
  TopCat.ofHom ⟨fun y => (F.act c d).hom (φ, y),
    (F.act c d).hom.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩

/-- On vertices, `Sing(F)` is the singular functor applied to the maps of `F`: the vertex of
`Sing(Map_C(c, d))` at a morphism `φ` acts on `Sing(F c)`, in every dimension, by composition
with the continuous map `y ↦ φ · y`. -/
theorem sing_map_vertex (c d : C) (φ : (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}))
    (m : SimplexCategoryᵒᵖ) (θ : op ⦋0⦌ ⟶ m) (x : (TopCat.toSSet.obj (F.obj c)).obj m) :
    ((F.sing.map c d).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm φ)).app m θ x =
      (TopCat.toSSet.map (actOf F c d φ)).app m x := by
  apply ((F.obj d).toSSetObjEquiv m).injective
  ext z
  rw [sing_map_apply]
  rfl

end SingularFunctor

section CompactOpen

variable {C : Type u} [EnrichedCategory TopCat.{v} C]

/-- The form of the source: the action of a topological functor in action form curries to
continuous maps `κ : Map_C(c, d) → C(F c, F d)` into the spaces of continuous maps with the
compact-open topology, and `Sing(F)` sends simplices `σ : |Δⁿ| → Map_C(c, d)` and
`x : |Δⁿ| → F c` to the simplex `z ↦ κ (σ z) (x z)`. -/
theorem exists_curry_sing_map_apply (F : TopEnrichedDiagram.{v} C) :
    ∃ κ : ∀ c d : C,
        C((EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}), C(F.obj c, F.obj d)),
      (∀ (c d : C) (φ : (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v})) (y : F.obj c),
        κ c d φ y = (F.act c d).hom (φ, y)) ∧
      ∀ (c d : C) (n : SimplexCategoryᵒᵖ)
        (σ : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d)).obj n)
        (x : (TopCat.toSSet.obj (F.obj c)).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))),
        (F.obj d).toSSetObjEquiv n (((F.sing.map c d).app n σ).app n (𝟙 n) x) z =
          κ c d ((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ z)
            ((F.obj c).toSSetObjEquiv n x z) := by
  refine ⟨fun c d => (F.act c d).hom.curry, fun _ _ _ _ => rfl, fun c d n σ x z => ?_⟩
  rw [sing_map_apply]
  change (F.act c d).hom (_, _) = (F.act c d).hom (_, _)
  congr 2
  exact congrArg _ (stdSimplex.map_id_apply z)

/-- A topological functor in the form of the source, with locally compact values: spaces `X c`
and continuous maps `κ : Map_C(c, d) → C(X c, X d)` into the spaces of continuous maps with the
compact-open topology, which send identities to identities and composites to composites, give a
topological functor in action form. -/
def ofCurried (X : C → TopCat.{v}) [∀ c, LocallyCompactSpace (X c)]
    (κ : ∀ c d : C, C((EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}), C(X c, X d)))
    (hid : ∀ (c : C) (y : X c), κ c c ((eId TopCat.{v} c).hom PUnit.unit) y = y)
    (hcomp : ∀ (c d e : C) (g : (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}))
      (f : (EnrichedCategory.Hom (V := TopCat.{v}) d e : TopCat.{v})) (y : X c),
      κ c e ((eComp TopCat.{v} c d e).hom (g, f)) y = κ d e f (κ c d g y)) :
    TopEnrichedDiagram.{v} C where
  obj := X
  act c d := TopCat.ofHom (κ c d).uncurry
  act_id c := by
    ext ⟨⟨⟩, y⟩
    exact hid c y
  act_comp c d e := by
    ext ⟨⟨g, f⟩, y⟩
    exact hcomp c d e g f y

/-- `Sing` of a topological functor given in the form of the source: the simplices
`σ : |Δⁿ| → Map_C(c, d)` and `x : |Δⁿ| → X c` go to the simplex `z ↦ κ (σ z) (x z)` of `X d`. -/
theorem sing_ofCurried_map_apply (X : C → TopCat.{v}) [∀ c, LocallyCompactSpace (X c)]
    (κ : ∀ c d : C, C((EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}), C(X c, X d)))
    (hid : ∀ (c : C) (y : X c), κ c c ((eId TopCat.{v} c).hom PUnit.unit) y = y)
    (hcomp : ∀ (c d e : C) (g : (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v}))
      (f : (EnrichedCategory.Hom (V := TopCat.{v}) d e : TopCat.{v})) (y : X c),
      κ c e ((eComp TopCat.{v} c d e).hom (g, f)) y = κ d e f (κ c d g y))
    (c d : C) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d)).obj n)
    (x : (TopCat.toSSet.obj (X c)).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (X d).toSSetObjEquiv n ((((ofCurried X κ hid hcomp).sing.map c d).app n σ).app n (𝟙 n) x) z =
      κ c d ((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ z)
        ((X c).toSSetObjEquiv n x z) := by
  refine (sing_map_apply (ofCurried X κ hid hcomp) c d n n σ (𝟙 n) x z).trans ?_
  change κ c d _ _ = κ c d _ _
  congr 2
  exact congrArg ((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ)
    (stdSimplex.map_id_apply z)

end CompactOpen

section Discrete

variable {C : Type u} [EnrichedCategory TopCat.{v} C]

/-- If the space of morphisms `Map_C(c, d)` is discrete, every simplex of the simplicial set of
morphisms of `Sing(C)` from `c` to `d` is constant: the standard simplex is connected. -/
theorem toSSetObjEquiv_hom_eq_of_discreteTopology (c d : C)
    [DiscreteTopology (EnrichedCategory.Hom (V := TopCat.{v}) c d : TopCat.{v})]
    (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{v}) c d)).obj n)
    (z z' : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ z =
      (EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ z' :=
  haveI : PreconnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  PreconnectedSpace.constant inferInstance
    ((EnrichedCategory.Hom (V := TopCat.{v}) c d).toSSetObjEquiv n σ).continuous

end Discrete

section Real

/-- The multiplicative monoid of the real numbers acting on the real line by multiplication, as
a topological functor on its one-object topological category. -/
def realMul : TopEnrichedDiagram.{0} (TopSingleObj ℝ) where
  obj _ := TopCat.of ℝ
  act _ _ := TopCat.ofHom ⟨fun p : ℝ × ℝ => p.1 * p.2, by fun_prop⟩
  act_id _ := by
    ext ⟨_, (x : ℝ)⟩
    exact one_mul x
  act_comp _ _ _ := by
    ext ⟨⟨(g : ℝ), (f : ℝ)⟩, (x : ℝ)⟩
    exact mul_assoc f g x

/-- The straight path from `0` to `1` in the real line, as an edge of its singular simplicial
set: the barycentric coordinate of the vertex `1` of the standard `1`-simplex. -/
noncomputable def unitEdge : TopCat.toSSet.obj (TopCat.of ℝ) _⦋1⦌ :=
  ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun z : stdSimplex ℝ (Fin 2) => z.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The constant edge at a real number. -/
noncomputable def constEdge (r : ℝ) : TopCat.toSSet.obj (TopCat.of ℝ) _⦋1⦌ :=
  ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)).symm (ContinuousMap.const _ r)

/-- In the example, the path of multipliers from `0` to `1` acts on the constant edge at `r` by
the straight path from `0` to `r`: at the point `z` of the standard `1`-simplex its value is
`z₁ * r`. -/
theorem sing_realMul_unitEdge_apply (r : ℝ) (z : stdSimplex ℝ (Fin 2)) :
    (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)
        (((realMul.sing.map TopSingleObj.star TopSingleObj.star).app (op ⦋1⦌) unitEdge).app
          (op ⦋1⦌) (𝟙 _) (constEdge r)) z = z.1 1 * r := by
  refine (sing_map_apply realMul TopSingleObj.star TopSingleObj.star (op ⦋1⦌) (op ⦋1⦌)
    unitEdge (𝟙 _) (constEdge r) z).trans ?_
  change ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) unitEdge (stdSimplex.map _ z) : ℝ) *
    ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) (constEdge r) z : ℝ) = _
  rw [unitEdge, constEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (stdSimplex.map id z).1 1 * r = _
  rw [stdSimplex.map_id_apply]

/-- The edge of the example starts at `0`. -/
theorem sing_realMul_unitEdge_vertex_zero (r : ℝ) :
    (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)
        (((realMul.sing.map TopSingleObj.star TopSingleObj.star).app (op ⦋1⦌) unitEdge).app
          (op ⦋1⦌) (𝟙 _) (constEdge r)) (stdSimplex.vertex 0) = 0 := by
  rw [sing_realMul_unitEdge_apply]
  simp

/-- The edge of the example ends at `r`. -/
theorem sing_realMul_unitEdge_vertex_one (r : ℝ) :
    (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)
        (((realMul.sing.map TopSingleObj.star TopSingleObj.star).app (op ⦋1⦌) unitEdge).app
          (op ⦋1⦌) (𝟙 _) (constEdge r)) (stdSimplex.vertex 1) = r := by
  rw [sing_realMul_unitEdge_apply]
  simp

/-- On vertices the example multiplies: the vertex `2` of the morphisms sends the vertex `3` to
the vertex `6`. -/
theorem sing_realMul_vertex_two_three :
    TopCat.toSSetObj₀Equiv
        (((realMul.sing.map TopSingleObj.star TopSingleObj.star).app (op ⦋0⦌)
          (TopCat.toSSetObj₀Equiv.symm (2 : ℝ))).app (op ⦋0⦌) (𝟙 _)
            (TopCat.toSSetObj₀Equiv.symm (3 : ℝ))) = (6 : ℝ) := by
  rw [sing_map_vertex]
  change (2 : ℝ) * 3 = 6
  norm_num

/-- The simplicial set of morphisms of `Sing` of the example is not discrete: the edge `unitEdge`
has distinct ends. By `toSSetObjEquiv_hom_eq_of_discreteTopology` this cannot happen over a
topological category with discrete spaces of morphisms. -/
theorem unitEdge_vertex_zero_ne_vertex_one :
    (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) unitEdge (stdSimplex.vertex 0) ≠
      (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) unitEdge (stdSimplex.vertex 1) := by
  rw [unitEdge, Equiv.apply_symm_apply]
  simp [stdSimplex.vertex]

/-- In `Sing` of the one-object topological category of the real numbers under multiplication,
the simplicial set of endomorphisms has an edge with distinct ends: the straight path from `0`
to `1`. It is not the constant simplicial set on the set of real numbers. -/
theorem exists_edge_real_δ_ne :
    ∃ σ : (EnrichedCategory.Hom (V := SSet.{0})
        (C := SingularSimplicialCategory (TopSingleObj ℝ)) TopSingleObj.star TopSingleObj.star :
          SSet.{0}) _⦋1⦌,
      (EnrichedCategory.Hom (V := SSet.{0})
          (C := SingularSimplicialCategory (TopSingleObj ℝ)) TopSingleObj.star TopSingleObj.star :
            SSet.{0}).δ 1 σ ≠
        (EnrichedCategory.Hom (V := SSet.{0})
          (C := SingularSimplicialCategory (TopSingleObj ℝ)) TopSingleObj.star TopSingleObj.star :
            SSet.{0}).δ 0 σ :=
  exists_edge_of_path (C := TopSingleObj ℝ) TopSingleObj.star TopSingleObj.star
    ⟨fun z : stdSimplex ℝ (Fin 2) => z.1 1, (continuous_apply 1).comp continuous_subtype_val⟩
    (by
      change (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1 ≠
        (stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1
      simp)

/-- Composition in `Sing` of the example multiplies paths pointwise: the straight path from `0`
to `1` followed by the constant edge at `2` is the straight path from `0` to `2`. -/
theorem eComp_unitEdge_constEdge_apply (z : stdSimplex ℝ (Fin 2)) :
    (TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)
        ((eComp SSet.{0} (C := SingularSimplicialCategory (TopSingleObj ℝ)) TopSingleObj.star
          TopSingleObj.star TopSingleObj.star).app (op ⦋1⦌) (unitEdge, constEdge 2)) z =
      2 * z.1 1 := by
  refine (eComp_apply (C := TopSingleObj ℝ) TopSingleObj.star TopSingleObj.star TopSingleObj.star
    (op ⦋1⦌) (unitEdge, constEdge 2) z).trans ?_
  change ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) (constEdge 2) z : ℝ) *
    ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) unitEdge z : ℝ) = _
  rw [unitEdge, constEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end Real

end CategoryTheory.TopEnrichedDiagram.SingSanity
