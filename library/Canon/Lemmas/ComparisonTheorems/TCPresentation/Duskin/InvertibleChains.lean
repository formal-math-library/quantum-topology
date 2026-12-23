/-
Chains of invertible 2-cells in the direction of the spaces.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams

/-!
# Chains of invertible 2-cells

A diagram of shape `K` of chains of `l` invertible 2-cells of a bicategory is a diagram of shape
`K ⊗ Δ[l]`, which is constant at the vertices of `K`.

* `ComparisonTheorems.TCPresentation.Chains.spread`: the diagram on the product.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- The equation of a tetrahedron for 2-cells that are composed with 2-cells of chains. -/
theorem whisker_assoc_of_assoc {a b c d : B} {ab ab₂ ab₃ : a ⟶ b} (p : ab ⟶ ab₂) (q : ab₂ ⟶ ab₃)
    {bc bc₃ : b ⟶ c} (r : bc ⟶ bc₃) {ac ac₃ : a ⟶ c} (s : ac ⟶ ac₃) {cd : c ⟶ d} {bd : b ⟶ d}
    {ad : a ⟶ d} {t₃ : ab₂ ≫ bc ⟶ ac} {t₃' : ab₃ ≫ bc₃ ⟶ ac₃} {t₁ : ac₃ ≫ cd ⟶ ad}
    {t₀ : bc₃ ≫ cd ⟶ bd} {t₂ : ab₃ ≫ bd ⟶ ad} (hs : (q ▷ bc ≫ ab₃ ◁ r) ≫ t₃' = t₃ ≫ s)
    (h : t₃' ▷ cd ≫ t₁ = (α_ ab₃ bc₃ cd).hom ≫ ab₃ ◁ t₀ ≫ t₂) :
    (p ▷ bc ≫ t₃) ▷ cd ≫ s ▷ cd ≫ t₁ =
      (α_ ab bc cd).hom ≫ ab ◁ (r ▷ cd ≫ t₀) ≫ (p ≫ q) ▷ bd ≫ t₂ := by
  calc
    _ = p ▷ bc ▷ cd ≫ (t₃ ≫ s) ▷ cd ≫ t₁ := by simp
    _ = p ▷ bc ▷ cd ≫ (q ▷ bc ≫ ab₃ ◁ r) ▷ cd ≫ t₃' ▷ cd ≫ t₁ := by simp [← hs]
    _ = p ▷ bc ▷ cd ≫ (q ▷ bc ≫ ab₃ ◁ r) ▷ cd ≫ (α_ ab₃ bc₃ cd).hom ≫ ab₃ ◁ t₀ ≫ t₂ := by rw [h]
    _ = _ := by
      rw [whisker_exchange_assoc]
      simp

namespace Chains

/-- All 2-cells of a diagram of chains are invertible. -/
def IsInvertible (H : Diagram K (Chains B l)) : Prop :=
  ∀ ⦃x y : K _⦋0⦌⦄ (e : Edge x y) ⦃i j : Fin (l.len + 1)⦄ (u : i ⟶ j), IsIso ((H.map e).map u)

variable {H : Diagram K (Chains B l)} (hH : IsInvertible H)

/-- The diagram on a product that a diagram of chains of invertible 2-cells is. -/
noncomputable def spread : Diagram (tensorObj K Δ[l.len]) B :=
  diagramOfVertices (fun p => (H.obj p.1).as)
    (fun {_ q} E => (H.map (fstEdge E)).obj (q.2 0))
    (fun {_ q r E F G} T =>
      have := hH (fstEdge E) (homOfLE (le_of_edge (sndEdge F)))
      whiskerRightIso (asIso ((H.map (fstEdge E)).map (homOfLE (le_of_edge (sndEdge F)))))
        ((H.map (fstEdge F)).obj (r.2 0)) ≪≫ (H.comp (fstTriangle T)).app (r.2 0))
    (fun p => congrArg (fun f => f.obj (p.2 0)) (H.map_id p.1))
    (fun p => by
      refine (congrArg (fun η => η ▷ _ ≫ _) ((H.map (.id p.1)).map_id (p.2 0))).trans
        ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans ?_))
      exact (eval (p.2 0) H).comp_idComp (.id p.1))
    fun {a b c d ab bc cd ac bd ad} t₀ t₁ t₂ t₃ ⟨s, h₀, h₁, h₂, h₃⟩ => by
      have H' := (eval (d.2 0) H).comp_assoc (fstTriangle t₀) (fstTriangle t₁) (fstTriangle t₂)
        (fstTriangle t₃) s.1 (congrArg Prod.fst h₀) (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
        (congrArg Prod.fst h₃)
      exact (whisker_assoc_of_assoc _
        ((H.map (fstEdge ab)).map (homOfLE (le_of_edge (sndEdge cd)))) _ _
        ((H.comp (fstTriangle t₃)).hom.naturality (homOfLE (le_of_edge (sndEdge cd)))) H').trans
          (congrArg (fun η => (α_ _ _ _).hom ≫ _ ≫ η ▷ _ ≫ _)
            ((H.map (fstEdge ab)).map_comp _ _).symm)

/-- The diagram on the product at a place. -/
theorem comap_inclAt_spread (i : Fin (l.len + 1)) :
    (spread hH).comap (inclAt K (stdSimplex.obj₀Equiv.symm i)) = eval i H :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun {_ _ _ e _ _} _ => heq_of_eq (Iso.ext
    ((congrArg (fun η => η ▷ _ ≫ _) ((H.map e).map_id i)).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))))

/-- The diagram on the product of a diagram of constant chains is constant. -/
theorem spread_eq_comap_fst {X : Diagram K B} (h : H = constDiagram l X) :
    spread hH = X.comap (CartesianMonoidalCategory.fst _ _) := by
  subst h
  exact Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (Iso.ext
    ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)))

/-- The diagram on the product is constant where the diagram of chains is. -/
theorem comap_spread {g : L ⟶ K} {X : Diagram L B} (h : H.comap g = constDiagram l X) :
    (spread hH).comap (MonoidalCategoryStruct.whiskerRight g _) =
      X.comap (CartesianMonoidalCategory.fst _ _) :=
  spread_eq_comap_fst (H := H.comap g) (fun _ _ e => hH (e.map g)) h

end Chains

end ComparisonTheorems.TCPresentation
