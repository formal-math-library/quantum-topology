/-
Edges, triangles and tetrahedra of a product of simplicial sets.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Cells
import Canon.Published2.DuskinNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Edges, triangles and tetrahedra of a product

* `ComparisonTheorems.TCPresentation.AreFaces`: four triangles are the faces of a tetrahedron.
* `ComparisonTheorems.TCPresentation.prodEdge`, `ComparisonTheorems.TCPresentation.prodTriangle`: the edges and
  the triangles of a product.
* `ComparisonTheorems.TCPresentation.diagramOfVertices`: a diagram in a bicategory, with the conditions on
  degenerate triangles only at the vertices.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- Four triangles are the faces of a tetrahedron. -/
def AreFaces {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d} {ac : Edge a c}
    {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd) (t₁ : Edge.CompStruct ac cd ad)
    (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac) : Prop :=
  ∃ s : K _⦋3⦌, K.δ 0 s = t₀.simplex ∧ K.δ 1 s = t₁.simplex ∧ K.δ 2 s = t₂.simplex ∧
    K.δ 3 s = t₃.simplex

section

variable {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g)

/-- The faces of the tetrahedron that repeats the first vertex of a triangle. -/
theorem areFaces₀ : AreFaces t t (.idComp g) (.idComp e) :=
  ⟨K.σ 0 t.simplex, K.δ_comp_σ_self_apply 0 _, K.δ_comp_σ_succ_apply 0 _,
    (K.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans (congrArg _ t.d₁),
    (K.δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).trans (congrArg _ t.d₂)⟩

/-- The faces of the tetrahedron that repeats the second vertex of a triangle. -/
theorem areFaces₁ : AreFaces (.idComp f) t t (.compId e) :=
  ⟨K.σ 1 t.simplex, (K.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _).trans
    (congrArg _ t.d₀), K.δ_comp_σ_self_apply 1 _, K.δ_comp_σ_succ_apply 1 _,
    (K.δ_comp_σ_of_gt_apply (i := 2) (j := 1) (by decide) _).trans (congrArg _ t.d₂)⟩

/-- The faces of the tetrahedron that repeats the third vertex of a triangle. -/
theorem areFaces₂ : AreFaces (.compId f) (.compId g) t t :=
  ⟨K.σ 2 t.simplex, (K.δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) _).trans
    (congrArg _ t.d₀), (K.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).trans
    (congrArg _ t.d₁), K.δ_comp_σ_self_apply 2 _, K.δ_comp_σ_succ_apply 2 _⟩

end

/-- The two degenerate triangles at a vertex agree. -/
theorem compId_id (x : K _⦋0⦌) : Edge.CompStruct.compId (.id x) = .idComp (.id x) :=
  Edge.CompStruct.ext (K.σ_comp_σ_apply (i := 0) (j := 0) le_rfl x).symm

/-- The edge of a product with given components. -/
def prodEdge {x y : K _⦋0⦌} {l m : L _⦋0⦌} (e : Edge x y) (a : Edge l m) :
    Edge (X := tensorObj K L) ⟨x, l⟩ ⟨y, m⟩ :=
  .mk ⟨e.edge, a.edge⟩ (Prod.ext e.src_eq a.src_eq) (Prod.ext e.tgt_eq a.tgt_eq)

/-- The triangle of a product with given components. -/
def prodTriangle {x y z : K _⦋0⦌} {l m n : L _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (T : Edge.CompStruct a b c) :
    Edge.CompStruct (prodEdge e a) (prodEdge f b) (prodEdge g c) :=
  .mk ⟨t.simplex, T.simplex⟩ (Prod.ext t.d₂ T.d₂) (Prod.ext t.d₀ T.d₀) (Prod.ext t.d₁ T.d₁)

/-- The products of the faces of two tetrahedra are the faces of their product. -/
theorem AreFaces.prod {x y z w : K _⦋0⦌} {xy : Edge x y} {yz : Edge y z} {zw : Edge z w}
    {xz : Edge x z} {yw : Edge y w} {xw : Edge x w} {t₀ : Edge.CompStruct yz zw yw}
    {t₁ : Edge.CompStruct xz zw xw} {t₂ : Edge.CompStruct xy yw xw} {t₃ : Edge.CompStruct xy yz xz}
    {a b c d : L _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} {T₀ : Edge.CompStruct bc cd bd}
    {T₁ : Edge.CompStruct ac cd ad} {T₂ : Edge.CompStruct ab bd ad} {T₃ : Edge.CompStruct ab bc ac}
    (h : AreFaces t₀ t₁ t₂ t₃) (H : AreFaces T₀ T₁ T₂ T₃) :
    AreFaces (prodTriangle t₀ T₀) (prodTriangle t₁ T₁) (prodTriangle t₂ T₂) (prodTriangle t₃ T₃) :=
  have ⟨s, h₀, h₁, h₂, h₃⟩ := h
  have ⟨S, H₀, H₁, H₂, H₃⟩ := H
  ⟨⟨s, S⟩, Prod.ext h₀ H₀, Prod.ext h₁ H₁, Prod.ext h₂ H₂, Prod.ext h₃ H₃⟩

/-- The product of degenerate triangles is degenerate. -/
theorem prodTriangle_compId {x y : K _⦋0⦌} {l m : L _⦋0⦌} (e : Edge x y) (a : Edge l m) :
   prodTriangle (.compId e) (.compId a) = .compId (prodEdge e a) := rfl

/-- The first component of an edge of a product. -/
abbrev fstEdge {p q : (tensorObj K L) _⦋0⦌} (E : Edge p q) : Edge p.1 q.1 :=
  .mk E.edge.1 (congrArg Prod.fst E.src_eq) (congrArg Prod.fst E.tgt_eq)

/-- The second component of an edge of a product. -/
abbrev sndEdge {p q : (tensorObj K L) _⦋0⦌} (E : Edge p q) : Edge p.2 q.2 :=
  .mk E.edge.2 (congrArg Prod.snd E.src_eq) (congrArg Prod.snd E.tgt_eq)

/-- The first component of a triangle of a product. -/
abbrev fstTriangle {p q r : (tensorObj K L) _⦋0⦌} {E : Edge p q} {F : Edge q r} {G : Edge p r}
    (T : Edge.CompStruct E F G) : Edge.CompStruct (fstEdge E) (fstEdge F) (fstEdge G) :=
  .mk T.simplex.1 (congrArg Prod.fst T.d₂) (congrArg Prod.fst T.d₀) (congrArg Prod.fst T.d₁)

/-- The second component of a triangle of a product. -/
abbrev sndTriangle {p q r : (tensorObj K L) _⦋0⦌} {E : Edge p q} {F : Edge q r} {G : Edge p r}
    (T : Edge.CompStruct E F G) : Edge.CompStruct (sndEdge E) (sndEdge F) (sndEdge G) :=
  .mk T.simplex.2 (congrArg Prod.snd T.d₂) (congrArg Prod.snd T.d₀) (congrArg Prod.snd T.d₁)

/-- The 2-cells on the faces of a tetrahedron are compatible. -/
theorem comp_assoc_of_areFaces (X : Diagram K B) {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c}
    {cd : Edge c d} {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} {t₀ : Edge.CompStruct bc cd bd}
    {t₁ : Edge.CompStruct ac cd ad} {t₂ : Edge.CompStruct ab bd ad} {t₃ : Edge.CompStruct ab bc ac}
    (h : AreFaces t₀ t₁ t₂ t₃) :
    (X.comp t₃).hom ▷ X.map cd ≫ (X.comp t₁).hom =
      (α_ (X.map ab) (X.map bc) (X.map cd)).hom ≫ X.map ab ◁ (X.comp t₀).hom ≫ (X.comp t₂).hom :=
  have ⟨s, h₀, h₁, h₂, h₃⟩ := h
  X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃

/-- A diagram, from its values, with the condition on degenerate triangles at the vertices. -/
def diagramOfVertices (obj : K _⦋0⦌ → B) (map : ∀ {x y : K _⦋0⦌}, Edge x y → (obj x ⟶ obj y))
    (comp : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z},
      Edge.CompStruct e f g → (map e ≫ map f ≅ map g)) (map_id : ∀ x, map (.id x) = 𝟙 (obj x))
    (comp_id : ∀ x, (comp (.idComp (.id x))).hom = eqToHom (by rw [map_id]) ≫
      (λ_ (map (.id x))).hom)
    (comp_assoc : ∀ {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
      {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
      (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad)
      (t₃ : Edge.CompStruct ab bc ac), AreFaces t₀ t₁ t₂ t₃ →
        (comp t₃).hom ▷ map cd ≫ (comp t₁).hom =
          (α_ (map ab) (map bc) (map cd)).hom ≫ map ab ◁ (comp t₀).hom ≫ (comp t₂).hom) :
    Diagram K B where
  obj := obj
  map := map
  comp := comp
  map_id := map_id
  comp_idComp e := eq_leftUnitor_of_assoc (map_id _) (comp_id _)
    (comp_assoc _ _ _ _ (areFaces₀ (.idComp e)))
  comp_compId e := eq_rightUnitor_of_assoc (map_id _) (comp_id _)
    (comp_assoc _ _ _ _ (areFaces₁ (.compId e)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := comp_assoc t₀ t₁ t₂ t₃ ⟨s, h₀, h₁, h₂, h₃⟩

end ComparisonTheorems.TCPresentation
