import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.Invariant

/-!
# Lemmas on framed manifolds with little cubes

Vertices and edges of the simplicial set `FrOp n` of finite families of pieces, and maps from
it to nerves of ordinary categories.

## Main definitions and results

* `FactorizationHomology.FrOp.vertex_family`, `FrOp.family_vertex`: the vertices of `FrOp n`
  are the finite families of pieces.
* `FactorizationHomology.FrOp.exists_eq_ofNerve_app_mk₁`: every edge of `FrOp n` is the edge of
  a morphism of families.
* `FactorizationHomology.FrOp.proj_app_vertex`, `FrOp.proj_app_edge`: the values of the
  structure map on vertices and edges.
* `FactorizationHomology.FrOp.toNerve`: the map to a nerve given by a functor on families that
  is constant on the edges of the spaces of morphisms.
* `FactorizationHomology.FrOp.ofInvariant P hP`: the map `FrOp n ⟶ nerve PropFam` of a property
  `P` of pieces inherited along embeddings, sending `(P_i)` to the truth values `(P (P_i))`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Topology InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

namespace FrOp

/-- A family is the family of its vertex. -/
theorem family_vertex (X : FrFam.{w} n) : family (vertex X) = X :=
  rfl

/-- Every vertex of `FrOp n` is the vertex of its family. -/
theorem vertex_family (v : (FrOp.{w} n) _⦋0⦌) : vertex (family v) = v :=
  CoherentNerve.vertex_ext rfl

/-- A vertex of `FrOp n` is determined by its family. -/
theorem family_injective : Function.Injective (family : (FrOp.{w} n) _⦋0⦌ → FrFam.{w} n) :=
  fun v v' h => by rw [← vertex_family v, ← vertex_family v', h]

/-- The source of the edge of a morphism of families. -/
theorem δ_one_ofNerve_app_mk₁ {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.{w} n).δ 1 ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = vertex X := by
  have h := SSet.δ_naturality_apply (ofNerve.{w} n) (1 : Fin 2) (ComposableArrows.mk₁ f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The target of the edge of a morphism of families. -/
theorem δ_zero_ofNerve_app_mk₁ {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.{w} n).δ 0 ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = vertex Y := by
  have h := SSet.δ_naturality_apply (ofNerve.{w} n) (0 : Fin 2) (ComposableArrows.mk₁ f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every edge of `FrOp n` is the edge of a morphism of families. -/
theorem exists_eq_ofNerve_app_mk₁ (e : (FrOp.{w} n) _⦋1⦌) :
    ∃ (X Y : FrFam.{w} n) (f : X ⟶ Y),
      e = (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

/-- An edge of `FrOp n` with given ends is the edge of a morphism between the families of its
ends. -/
theorem exists_eq_ofNerve_app_mk₁_of_δ {X Y : FrFam.{w} n} (e : (FrOp.{w} n) _⦋1⦌)
    (h1 : (FrOp.{w} n).δ 1 e = vertex X) (h0 : (FrOp.{w} n).δ 0 e = vertex Y) :
    ∃ f : X ⟶ Y, e = (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  obtain ⟨X', Y', f, rfl⟩ := exists_eq_ofNerve_app_mk₁ e
  rw [δ_one_ofNerve_app_mk₁] at h1
  rw [δ_zero_ofNerve_app_mk₁] at h0
  obtain rfl : X' = X := congrArg family h1
  obtain rfl : Y' = Y := congrArg family h0
  exact ⟨f, rfl⟩

/-- The comparison map from the nerve of the category of families is injective on simplices of
every dimension. -/
theorem ofNerve_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((ofNerve.{w} n).app d) :=
  CoherentNerve.ofNerve_app_injective (FrFam.{w} n) d

/-- The edges of two morphisms of families are equal only if the morphisms are equal. -/
theorem ofNerve_app_mk₁_injective {X Y : FrFam.{w} n} {f g : X ⟶ Y}
    (h : (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) : f = g :=
  (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv (ofNerve_app_injective _ h))

/-- The structure map sends a vertex, a family with `k` members, to the pointed set `⟨k⟩`. -/
theorem proj_app_vertex (S : (FrOp.{w} n) _⦋0⦌) :
    (proj n).app _ S = NFin.pt (family S).card := by
  apply nerveEquiv.injective
  rfl

/-- The structure map sends the simplex of a chain of composable morphisms of families to the
chain of their index maps. -/
theorem proj_app_ofNerve_app {d : ℕ} (x : ComposableArrows (FrFam.{w} n) d) :
    (proj n).app (op ⦋d⦌) ((ofNerve n).app (op ⦋d⦌) x) = x ⋙ FrFam.indexFunctor n :=
  CoherentNerve.toNerveApp_ofOrderFunctor (FrFam.isConstantOnEdges_indexFunctor n) d x

/-- The structure map sends the edge of a morphism of families to the edge of its index map in
the nerve of pointed finite sets. -/
theorem proj_app_edge {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (proj n).app (op ⦋1⦌) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((FrFam.indexFunctor n).map f) :=
  (proj_app_ofNerve_app (ComposableArrows.mk₁ f)).trans
    (CoherentNerve.mk₁_comp f (FrFam.indexFunctor n))

variable {D : Type w} [Category.{0} D]

/-- The map from `FrOp n` to the nerve of a category `D` given by a functor from finite families
of pieces to `D` that is constant on the edges of the spaces of morphisms. -/
noncomputable def toNerve {G : FrFam.{w} n ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G) :
    FrOp.{w} n ⟶ nerve D where
  app d := ↾fun S => CoherentNerve.toNerveApp hG d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality hG g.unop S

/-- The structure map of `FrOp n` is the map given by the functor that sends a family to its
index set. -/
theorem toNerve_indexFunctor : toNerve (FrFam.isConstantOnEdges_indexFunctor.{w} n) = proj n :=
  rfl

/-- On the families and morphisms of the underlying category, the map given by a functor is
the nerve of the functor. -/
theorem ofNerve_comp_toNerve {G : FrFam.{w} n ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G) :
    ofNerve.{w} n ≫ toNerve hG = nerveMap G := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor hG d.unop.len x

/-- The map to the nerve given by a functor `G` sends the vertex of a family `X` to the vertex
`G.obj X`. -/
theorem toNerve_app_vertex {G : FrFam.{w} n ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    (X : FrFam.{w} n) : (toNerve hG).app _ (vertex X) = nerveEquiv.symm (G.obj X) := by
  have h := congrArg (fun φ : nerve (FrFam.{w} n) ⟶ nerve D =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm X)) (ofNerve_comp_toNerve hG)
  exact h.trans (ComposableArrows.ext₀ rfl)

/-- The map to the nerve given by a functor `G` sends the edge of a morphism `f` of families to the
edge of `G.map f`. -/
theorem toNerve_app_edge {G : FrFam.{w} n ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (toNerve hG).app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (G.map f) := by
  have h := congrArg (fun φ : nerve (FrFam.{w} n) ⟶ nerve D =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (ofNerve_comp_toNerve hG)
  exact h.trans (CoherentNerve.mk₁_comp f G)

end FrOp

namespace FrFam

/-- A morphism of families whose index map sends `i` to `j` gives an embedding of the member
with the index `i` in the member with the index `j`. -/
theorem nonempty_emb1_of_index {X Y : FrFam.{w} n} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (h : Hom.index f i = some j) :
    Nonempty (Emb1 (X.piece i) (Y.piece j)) := by
  change (f.1 i).index = some j at h
  rcases hf : f.1 i with u | ⟨j', e⟩
  · rw [hf] at h
    exact (Option.some_ne_none j h.symm).elim
  · rw [hf] at h
    obtain rfl : j' = j := Option.some_injective _ h
    exact ⟨e⟩

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)

/-- The functor from finite families of pieces to finite families of propositions given by a
property of pieces that is inherited along embeddings: it sends `(P_i)` to `(P (P_i))`. -/
def invariantFunctor : FrFam.{w} n ⥤ PropFam.{w} where
  obj X := PropFam.of fun i => P (X.piece i)
  map f := ⟨Hom.index f, fun _ _ hab ha =>
    (nonempty_emb1_of_index f hab).elim fun g => hP g ha⟩
  map_id _ := rfl
  map_comp f g := PropFam.index_map_injective ((indexFunctor n).map_comp f g)

/-- The functor of a property of pieces that is inherited along embeddings is constant on the edges
of the spaces of morphisms. -/
theorem isConstantOnEdges_invariantFunctor :
    CoherentNerve.IsConstantOnEdges (invariantFunctor.{w} P hP) := fun _ _ e =>
  PropFam.index_map_injective (isConstantOnEdges_indexFunctor n e)

end FrFam

namespace FrOp

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)

/-- The map from `FrOp n` to the symmetric monoidal ∞-category of truth values given by a
property of pieces that is inherited along embeddings. -/
noncomputable def ofInvariant : FrOp.{w} n ⟶ nerve PropFam.{w} :=
  toNerve (FrFam.isConstantOnEdges_invariantFunctor P hP)

/-- The map of an invariant followed by the structure map `PropFam.proj` of the families of
propositions is the structure map `proj n`. -/
theorem ofInvariant_comp_proj : ofInvariant.{w} P hP ≫ PropFam.proj = proj n :=
  rfl

/-- The map of an invariant sends the vertex of a family `(P_i)` to the family of truth values
`(P (P_i))`. -/
theorem ofInvariant_app_vertex (X : FrFam.{w} n) :
    (ofInvariant P hP).app _ (vertex X) =
      nerveEquiv.symm ((FrFam.invariantFunctor P hP).obj X) :=
  toNerve_app_vertex _ X

/-- The map of an invariant sends the edge of a morphism of families to the edge of the
morphism of families of propositions with the same index map. -/
theorem ofInvariant_app_edge {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (ofInvariant P hP).app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((FrFam.invariantFunctor P hP).map f) :=
  toNerve_app_edge _ f

/-- On the families and morphisms of the underlying category, the map of an invariant is the
nerve of the functor `(P_i) ↦ (P (P_i))`. -/
theorem ofNerve_comp_ofInvariant :
    ofNerve.{w} n ≫ ofInvariant P hP = nerveMap (FrFam.invariantFunctor P hP) :=
  ofNerve_comp_toNerve _

/-- The truth value of the image of a vertex of `FrOp n` over `⟨1⟩` under the map of an
invariant `P`: some member of the family of the vertex has the property `P`. -/
theorem val_ofInvariant_app (v : (FrOp.{w} n) _⦋0⦌)
    (hv : (ofInvariant P hP).app _ v ∈ (underlying PropFam.proj.{w}).obj (op ⦋0⦌)) :
    PropFam.val ⟨(ofInvariant P hP).app _ v, hv⟩ ↔ ∃ i, P ((family v).piece i) := by
  have h : (ofInvariant P hP).app _ v =
      nerveEquiv.symm ((FrFam.invariantFunctor P hP).obj (family v)) :=
    (congrArg ((ofInvariant P hP).app _) (vertex_family v).symm).trans
      (ofInvariant_app_vertex P hP _)
  unfold PropFam.val
  simp only [h]
  rfl

end FrOp

end FactorizationHomology
