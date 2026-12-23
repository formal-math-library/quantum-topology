/-
The diagram of diagrams of a diagram on a product.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Product
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Transformation

/-!
# The diagram of diagrams of a diagram on a product

A diagram of shape `K ⊗ L` in a bicategory `B` is a diagram of shape `L` in the bicategory of
diagrams of shape `K` in `B`, together with choices of 1-cells on the diagonals of the squares.

* `ComparisonTheorems.TCPresentation.curry`: the diagram of diagrams.
* `ComparisonTheorems.TCPresentation.curry_comap`: it is natural in `L`.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

namespace Diagrams

/-- Transformations with the same 1-cells and the same 2-cells are equal. -/
theorem trans_ext {X Y : Diagrams K B} {σ τ : X ⟶ Y} (h : ∀ x, σ.app x = τ.app x)
    (H : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.as.map e ◁ eqToHom (h y) ≫ (τ.naturality e).hom =
      (σ.naturality e).hom ≫ eqToHom (h x) ▷ Y.as.map e) : σ = τ := by
  obtain ⟨app, naturality, _⟩ := σ
  obtain ⟨app', naturality', _⟩ := τ
  obtain rfl : app = app' := funext h
  obtain rfl : @naturality = @naturality' := by
    funext x y e
    ext
    simpa using (H e).symm
  rfl

/-- The 2-cells of the modification that is an equality of transformations. -/
theorem eqToHom_app {X Y : Diagrams K B} {σ τ : X ⟶ Y} (h : σ = τ) (x : K _⦋0⦌) :
    Modification.app (eqToHom h) x = eqToHom (congrArg (fun σ : X ⟶ Y => σ.app x) h) := by
  subst h
  rfl

/-- The invertible 2-cells of an invertible modification. -/
@[simps]
def isoApp {X Y : Diagrams K B} {σ τ : X ⟶ Y} (α : σ ≅ τ) (x : K _⦋0⦌) :
    σ.app x ≅ τ.app x where
  hom := α.hom.app x
  inv := α.inv.app x
  hom_inv_id := by rw [← Diagrams.comp_app', Iso.hom_inv_id]; rfl
  inv_hom_id := by rw [← Diagrams.comp_app', Iso.inv_hom_id]; rfl

/-- Transformations between equal diagrams with the same 1-cells and 2-cells are equal. -/
theorem trans_heq {X X' Y Y' : Diagrams K B} (hX : X = X') (hY : Y = Y') {σ : X ⟶ Y}
    {σ' : X' ⟶ Y'} (h : ∀ x, σ.app x ≍ σ'.app x)
    (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y), σ.naturality e ≍ σ'.naturality e) : σ ≍ σ' := by
  subst hX hY
  obtain ⟨app, naturality, _⟩ := σ
  obtain ⟨app', naturality', _⟩ := σ'
  obtain rfl : app = app' := funext fun x => eq_of_heq (h x)
  obtain rfl : @naturality = @naturality' := by
    funext x y e
    exact eq_of_heq (h' e)
  rfl

/-- Invertible modifications between equal transformations with the same 2-cells are equal. -/
theorem iso_heq {X X' Y Y' Z Z' : Diagrams K B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {σ : X ⟶ Y} {σ' : X' ⟶ Y'} {τ : Y ⟶ Z} {τ' : Y' ⟶ Z'} {ρ : X ⟶ Z} {ρ' : X' ⟶ Z'}
    (hσ : σ ≍ σ') (hτ : τ ≍ τ') (hρ : ρ ≍ ρ') {α : σ ≫ τ ≅ ρ} {α' : σ' ≫ τ' ≅ ρ'}
    (h : ∀ x, isoApp α x ≍ isoApp α' x) : α ≍ α' := by
  subst hX hY hZ hσ hτ hρ
  exact heq_of_eq (Iso.ext (Diagrams.modification_ext fun x =>
    congrArg Iso.hom (eq_of_heq (h x))))

/-- The 2-cell of a transformation on a degenerate edge is made of unitors. -/
theorem naturality_id {K : SSet.{u}} {X Y : Diagrams K B} (σ : X ⟶ Y) (x : K _⦋0⦌) :
    (σ.naturality (.id x)).hom = eqToHom (by rw [X.as.map_id]) ≫ (λ_ (σ.app x)).hom ≫
      (ρ_ (σ.app x)).inv ≫ eqToHom (by rw [Y.as.map_id]) :=
  eq_unitors_of_naturality (X.as.map_id x) (Y.as.map_id x) (X.as.comp_idComp _)
    (Y.as.comp_idComp _) (σ.naturality_comp _)

/-- The 2-cells of a transformation that is an identity are made of unitors. -/
theorem naturality_of_eq_id {X : Diagrams K B} {σ : X ⟶ X} (h : σ = 𝟙 X) {x y : K _⦋0⦌}
    (e : Edge x y) : (σ.naturality e).hom = eqToHom (by rw [h]; rfl) ≫ (ρ_ (X.as.map e)).hom ≫
      (λ_ (X.as.map e)).inv ≫ eqToHom (by rw [h]; rfl) := by
  subst h
  simp [Diagrams.id_naturality_hom]

end Diagrams

namespace Curry

variable (Z : Diagram (tensorObj K L) B)

/-- The diagram at a vertex of the second factor. -/
abbrev obj (l : L _⦋0⦌) : Diagrams K B where
  as :=
    { obj x := Z.obj ⟨x, l⟩
      map e := Z.map (prodEdge e (.id l))
      comp t := Z.comp (prodTriangle t (.idComp (.id l)))
      map_id x := Z.map_id _
      comp_idComp e := Z.comp_idComp (prodEdge e (.id l))
      comp_compId e := by
        rw [← compId_id]
        exact Z.comp_compId (prodEdge e (.id l))
      comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
        comp_assoc_of_areFaces Z
          (.prod ⟨s, h₀, h₁, h₂, h₃⟩ (areFaces₀ (.idComp (.id l)))) }

/-- The transformation on an edge of the second factor. -/
abbrev map {l m : L _⦋0⦌} (a : Edge l m) : Diagrams.Trans (obj Z l) (obj Z m) where
  app x := Z.map (prodEdge (.id x) a)
  naturality e := Z.comp (prodTriangle (.compId e) (.idComp a)) ≪≫
    (Z.comp (prodTriangle (.idComp e) (.compId a))).symm
  naturality_comp {x y z e f g} t := by
    exact naturality_comp_of_faces
      (comp_assoc_of_areFaces Z (.prod (areFaces₂ t) (areFaces₀ (.idComp a))))
      (comp_assoc_of_areFaces Z (.prod (areFaces₁ t) (areFaces₀ (.compId a))))
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ t) (areFaces₁ (.compId a))))

/-- The modification on a triangle of the second factor. -/
abbrev comp {l m n : L _⦋0⦌} {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (T : Edge.CompStruct a b c) :
    (show obj Z l ⟶ obj Z m from map Z a) ≫ (show obj Z m ⟶ obj Z n from map Z b) ≅
      (show obj Z l ⟶ obj Z n from map Z c) :=
  Diagrams.isoMk (fun x => Z.comp (prodTriangle (.idComp (.id x)) T)) fun {x y} e => by
    exact modification_naturality_of_faces
      (comp_assoc_of_areFaces Z (.prod (areFaces₁ (.compId e)) (areFaces₀ T)))
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ (.compId e)) (areFaces₁ T)))
      (comp_assoc_of_areFaces Z (.prod (areFaces₀ (.idComp e)) (areFaces₂ T)))

end Curry

/-- The diagram of diagrams of a diagram on a product. -/
def curry (Z : Diagram (tensorObj K L) B) : Diagram L (Diagrams K B) where
  obj := Curry.obj Z
  map := Curry.map Z
  comp := Curry.comp Z
  map_id l := Diagrams.trans_ext (fun x => Z.map_id _) fun {x y} e => by
    refine whisker_eqToHom_eq (Z.map_id _) (Z.map_id _) ?_ ?_
    · rw [← compId_id]
      exact Z.comp_compId (prodEdge e (.id l))
    · rw [compId_id]
      exact Z.comp_idComp (prodEdge e (.id l))
  comp_idComp a := Diagrams.modification_ext fun x => by
    rw [Diagrams.comp_app', Diagrams.eqToHom_app]
    exact Z.comp_idComp (prodEdge (.id x) a)
  comp_compId a := Diagrams.modification_ext fun x => by
    rw [Diagrams.comp_app', Diagrams.eqToHom_app]
    have h := Z.comp_compId (prodEdge (.id x) a)
    rw [← prodTriangle_compId, compId_id] at h
    exact h
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := Diagrams.modification_ext fun x =>
    comp_assoc_of_areFaces Z (.prod (areFaces₀ (.idComp (.id x))) ⟨s, h₀, h₁, h₂, h₃⟩)

/-- The 2-cell on a square depends only on its two triangles. -/
theorem naturality_heq (Z : Diagram K B) {a b c d a' b' c' d' : K _⦋0⦌} {ab : Edge a b}
    {bd : Edge b d} {ac : Edge a c} {cd : Edge c d} {ad : Edge a d} {ab' : Edge a' b'}
    {bd' : Edge b' d'} {ac' : Edge a' c'} {cd' : Edge c' d'} {ad' : Edge a' d'}
    {s : Edge.CompStruct ab bd ad} {t : Edge.CompStruct ac cd ad}
    {s' : Edge.CompStruct ab' bd' ad'} {t' : Edge.CompStruct ac' cd' ad'}
    (hs : s.simplex = s'.simplex) (ht : t.simplex = t'.simplex) :
    Z.comp s ≪≫ (Z.comp t).symm ≍ Z.comp s' ≪≫ (Z.comp t').symm := by
  obtain rfl := src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq hs)
  obtain rfl := tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq hs)
  obtain rfl := tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq hs)
  obtain rfl := tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq ht)
  obtain rfl : ab = ab' := Edge.ext (edge₀₁_eq_of_simplex_eq hs)
  obtain rfl : bd = bd' := Edge.ext (edge₁₂_eq_of_simplex_eq hs)
  obtain rfl : ad = ad' := Edge.ext (edge₀₂_eq_of_simplex_eq hs)
  obtain rfl : ac = ac' := Edge.ext (edge₀₁_eq_of_simplex_eq ht)
  obtain rfl : cd = cd' := Edge.ext (edge₁₂_eq_of_simplex_eq ht)
  obtain rfl : s = s' := Edge.CompStruct.ext hs
  obtain rfl : t = t' := Edge.CompStruct.ext ht
  rfl

/-- The diagram of diagrams of a restriction is the restriction. -/
theorem curry_comap (Z : Diagram (tensorObj K L) B) {L' : SSet.{u}} (f : L' ⟶ L) :
    (curry Z).comap f = curry (Z.comap (MonoidalCategoryStruct.whiskerLeft K f)) := by
  have hobj (l : L' _⦋0⦌) : Curry.obj Z (f.app _ l) =
      Curry.obj (Z.comap (MonoidalCategoryStruct.whiskerLeft K f)) l :=
    congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl)
      (fun e => Z.map_heq (Prod.ext rfl (σ_naturality_apply f 0 l).symm))
      fun t => Z.comp_heq (Prod.ext rfl ((congrArg (L.σ 0) (σ_naturality_apply f 0 l)).symm.trans
        (σ_naturality_apply f 0 _).symm)))
  have hmap {l m : L' _⦋0⦌} (a : Edge l m) : Curry.map Z (a.map f) ≍
      Curry.map (Z.comap (MonoidalCategoryStruct.whiskerLeft K f)) a :=
    Diagrams.trans_heq (hobj l) (hobj m) (fun x => Z.map_heq rfl) fun e =>
      naturality_heq Z (Prod.ext rfl (σ_naturality_apply f 0 _).symm)
        (Prod.ext rfl (σ_naturality_apply f 1 _).symm)
  exact Diagram.ext_heq hobj hmap fun T => Diagrams.iso_heq (hobj _) (hobj _) (hobj _) (hmap _)
    (hmap _) (hmap _) fun x => Z.comp_heq rfl

end ComparisonTheorems.TCPresentation
