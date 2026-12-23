/-
Products on the base of a trivial fibration.
-/
import Canon.Lemmas.CircleCore.States.Descent
import Canon.Lemmas.CircleCore.StrictProducts

/-!
# Products of values

Let the values of a functor `F` at two faces of a cell be multiplied to its value at a third face,
naturally in the cell. Then the values of the functor of a span can be multiplied in the same way.

## Main definitions and results

* `AdditionalLemmas.CircleCore.productAt_pathHom`: products are natural along paths.
* `AdditionalLemmas.CircleCore.spanProduct`, `AdditionalLemmas.CircleCore.productAt_spanProduct`: products of
  the values of a span.
* `AdditionalLemmas.CircleCore.spanProduct_map`: they are natural in the span.
* `AdditionalLemmas.CircleCore.IsAssociative.spanProduct`: they are associative.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B]

section Isos

/-- Squares for two factors and their product give one for the products that they carry over. -/
theorem tensor_comp_eq {X₁ X₂ X₃ X₁' X₂' X₃' Y₁ Y₂ Y₃ Y₁' Y₂' Y₃' : B} {s₁ : X₁ ≅ Y₁} {s₂ : X₂ ≅ Y₂}
    {s₃ : X₃ ≅ Y₃} {s₁' : X₁' ≅ Y₁'} {s₂' : X₂' ≅ Y₂'} {s₃' : X₃' ≅ Y₃'} {a₁ : X₁ ⟶ X₁'}
    {a₂ : X₂ ⟶ X₂'} {a₃ : X₃ ⟶ X₃'} {b₁ : Y₁ ⟶ Y₁'} {b₂ : Y₂ ⟶ Y₂'} {b₃ : Y₃ ⟶ Y₃'}
    {m : Y₁ ⊗ Y₂ ≅ Y₃} {m' : Y₁' ⊗ Y₂' ≅ Y₃'} (h₁ : a₁ ≫ s₁'.hom = s₁.hom ≫ b₁)
    (h₂ : a₂ ≫ s₂'.hom = s₂.hom ≫ b₂) (h₃ : a₃ ≫ s₃'.hom = s₃.hom ≫ b₃)
    (h : (b₁ ⊗ₘ b₂) ≫ m'.hom = m.hom ≫ b₃) :
    (a₁ ⊗ₘ a₂) ≫ ((s₁' ⊗ᵢ s₂') ≪≫ m' ≪≫ s₃'.symm).hom =
      ((s₁ ⊗ᵢ s₂) ≪≫ m ≪≫ s₃.symm).hom ≫ a₃ := by
  have h₃' : b₃ ≫ s₃'.inv = s₃.inv ≫ a₃ := by
    rw [Iso.comp_inv_eq, Category.assoc, h₃, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  rw [← h₃', ← reassoc_of% h, ← Category.assoc, ← Category.assoc (s₁.hom ⊗ₘ s₂.hom),
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, h₂]

/-- Associativity is carried over by isomorphisms. -/
theorem assoc_of_isos {X₁ X₂ X₃ X₁₂ X₂₃ X Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y : B} (s₁ : X₁ ≅ Y₁) (s₂ : X₂ ≅ Y₂)
    (s₃ : X₃ ≅ Y₃) (s₁₂ : X₁₂ ≅ Y₁₂) (s₂₃ : X₂₃ ≅ Y₂₃) (s : X ≅ Y) {m₁₂ : Y₁ ⊗ Y₂ ≅ Y₁₂}
    {m₂₃ : Y₂ ⊗ Y₃ ≅ Y₂₃} {m : Y₁₂ ⊗ Y₃ ≅ Y} {m' : Y₁ ⊗ Y₂₃ ≅ Y}
    (h : (α_ Y₁ Y₂ Y₃).hom ≫ Y₁ ◁ m₂₃.hom ≫ m'.hom = m₁₂.hom ▷ Y₃ ≫ m.hom) :
    (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ ((s₂ ⊗ᵢ s₃) ≪≫ m₂₃ ≪≫ s₂₃.symm).hom ≫
        ((s₁ ⊗ᵢ s₂₃) ≪≫ m' ≪≫ s.symm).hom =
      ((s₁ ⊗ᵢ s₂) ≪≫ m₁₂ ≪≫ s₁₂.symm).hom ▷ X₃ ≫ ((s₁₂ ⊗ᵢ s₃) ≪≫ m ≪≫ s.symm).hom := by
  have e₁ : ((s₁ ⊗ᵢ s₂) ≪≫ m₁₂ ≪≫ s₁₂.symm).hom ▷ X₃ ≫ (s₁₂.hom ⊗ₘ s₃.hom) =
      ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ s₃.hom) ≫ m₁₂.hom ▷ Y₃ := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have e₂ : X₁ ◁ ((s₂ ⊗ᵢ s₃) ≪≫ m₂₃ ≪≫ s₂₃.symm).hom ≫ (s₁.hom ⊗ₘ s₂₃.hom) =
      (s₁.hom ⊗ₘ (s₂.hom ⊗ₘ s₃.hom)) ≫ Y₁ ◁ m₂₃.hom := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have e₃ : ((s₁ ⊗ᵢ s₂) ≪≫ m₁₂ ≪≫ s₁₂.symm).hom ▷ X₃ ≫ ((s₁₂ ⊗ᵢ s₃) ≪≫ m ≪≫ s.symm).hom =
      ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ s₃.hom) ≫ m₁₂.hom ▷ Y₃ ≫ m.hom ≫ s.inv :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.hom ≫ s.inv) e₁).trans
      (Category.assoc _ _ _))
  rw [e₃, ← reassoc_of% h, associator_naturality_assoc, ← reassoc_of% e₂]
  rfl

/-- Products of products that are carried over by isomorphisms. -/
theorem tensorHom_comp_of_isos {X₁ X₂ X₃ X₄ X₁₂ X₃₄ X Y₁ Y₂ Y₃ Y₄ Y₁₂ Y₃₄ Y : B} (s₁ : X₁ ≅ Y₁)
    (s₂ : X₂ ≅ Y₂) (s₃ : X₃ ≅ Y₃) (s₄ : X₄ ≅ Y₄) (s₁₂ : X₁₂ ≅ Y₁₂) (s₃₄ : X₃₄ ≅ Y₃₄) (s : X ≅ Y)
    (m₁₂ : Y₁ ⊗ Y₂ ≅ Y₁₂) (m₃₄ : Y₃ ⊗ Y₄ ≅ Y₃₄) (m : Y₁₂ ⊗ Y₃₄ ≅ Y) :
    (((s₁ ⊗ᵢ s₂) ≪≫ m₁₂ ≪≫ s₁₂.symm).hom ⊗ₘ ((s₃ ⊗ᵢ s₄) ≪≫ m₃₄ ≪≫ s₃₄.symm).hom) ≫
        ((s₁₂ ⊗ᵢ s₃₄) ≪≫ m ≪≫ s.symm).hom =
      ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ (s₃.hom ⊗ₘ s₄.hom)) ≫ (m₁₂.hom ⊗ₘ m₃₄.hom) ≫ m.hom ≫ s.inv := by
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, ← tensorHom_comp_tensorHom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc s₁₂.inv, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp]

/-- The interchange of two products is carried over by isomorphisms. -/
theorem interchange_of_isos [BraidedCategory B] {X Y : Fin 3 → Fin 3 → B} (s : ∀ i j, X i j ≅ Y i j)
    {m : ∀ j, Y 0 j ⊗ Y 2 j ≅ Y 1 j} {n : ∀ i, Y i 0 ⊗ Y i 2 ≅ Y i 1}
    (h : tensorμ (Y 0 0) (Y 0 2) (Y 2 0) (Y 2 2) ≫ ((m 0).hom ⊗ₘ (m 2).hom) ≫ (n 1).hom =
      ((n 0).hom ⊗ₘ (n 2).hom) ≫ (m 1).hom) :
    tensorμ (X 0 0) (X 0 2) (X 2 0) (X 2 2) ≫ (((s 0 0 ⊗ᵢ s 2 0) ≪≫ m 0 ≪≫ (s 1 0).symm).hom ⊗ₘ
        ((s 0 2 ⊗ᵢ s 2 2) ≪≫ m 2 ≪≫ (s 1 2).symm).hom) ≫
          ((s 1 0 ⊗ᵢ s 1 2) ≪≫ n 1 ≪≫ (s 1 1).symm).hom =
      (((s 0 0 ⊗ᵢ s 0 2) ≪≫ n 0 ≪≫ (s 0 1).symm).hom ⊗ₘ
        ((s 2 0 ⊗ᵢ s 2 2) ≪≫ n 2 ≪≫ (s 2 1).symm).hom) ≫
          ((s 0 1 ⊗ᵢ s 2 1) ≪≫ m 1 ≪≫ (s 1 1).symm).hom := by
  rw [tensorHom_comp_of_isos, tensorHom_comp_of_isos, ← tensorμ_natural_assoc, reassoc_of% h]

end Isos

section Faces

variable {Y Y₂ : NUpleSimplicialSpace.{0} 1} {V : hoCat Y ⥤ B} {f₀ f₁ f₂ : Y₂ ⟶ Y}
  (τ : (hoCat.map f₀ ⋙ V).prod' (hoCat.map f₂ ⋙ V) ⋙ tensor B ≅ hoCat.map f₁ ⋙ V)

theorem productAt_rfl (L : Y₂.Obj) : productAt τ L rfl rfl rfl = τ.app (hoCat.mk L) :=
  Iso.ext ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The products at the ends of a path differ by the paths of the faces. -/
theorem productAt_pathHom {γ : Δ[1] ⟶ Y₂.obj (op (zeroIndex 1))} {γ₁ γ₂ γ₃ : Δ[1] ⟶ Y.obj _}
    (g₁ : γ ≫ f₀.app _ = γ₁) (g₂ : γ ≫ f₂.app _ = γ₂) (g₃ : γ ≫ f₁.app _ = γ₃) {L L' : Y₂.Obj}
    (hL : intervalVertex 0 ≫ γ = SSet.const L) (hL' : intervalVertex 1 ≫ γ = SSet.const L')
    {l₁ l₁' l₂ l₂' l l' : Y.Obj} (k₁ : objMap f₀ L = l₁) (k₁' : objMap f₀ L' = l₁')
    (k₂ : objMap f₂ L = l₂) (k₂' : objMap f₂ L' = l₂') (k : objMap f₁ L = l)
    (k' : objMap f₁ L' = l') (e₁ : intervalVertex 0 ≫ γ₁ = SSet.const l₁)
    (e₁' : intervalVertex 1 ≫ γ₁ = SSet.const l₁') (e₂ : intervalVertex 0 ≫ γ₂ = SSet.const l₂)
    (e₂' : intervalVertex 1 ≫ γ₂ = SSet.const l₂') (e : intervalVertex 0 ≫ γ₃ = SSet.const l)
    (e' : intervalVertex 1 ≫ γ₃ = SSet.const l') :
    (V.map (pathHom γ₁ e₁ e₁') ⊗ₘ V.map (pathHom γ₂ e₂ e₂')) ≫ (productAt τ L' k₁' k₂' k').hom =
      (productAt τ L k₁ k₂ k).hom ≫ V.map (pathHom γ₃ e e') := by
  subst g₁ g₂ g₃ k₁ k₁' k₂ k₂' k k'
  rw [← map_pathHom f₀ γ hL hL', ← map_pathHom f₂ γ hL hL', ← map_pathHom f₁ γ hL hL',
    productAt_rfl, productAt_rfl]
  exact τ.hom.naturality (pathHom γ hL hL')

end Faces

section Spans

variable {P Y Q P₂ Y₂ Q₂ : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y} {q : P ⟶ Q} {p₂ : P₂ ⟶ Y₂}
  {q₂ : P₂ ⟶ Q₂} (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p)
  (hp₂ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₂) {F : hoCat Q ⥤ B}
  {d₀ d₁ d₂ : Q₂ ⟶ Q}
  (τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F)
  {f₀ f₁ f₂ : Y₂ ⟶ Y} {g₀ g₁ g₂ : P₂ ⟶ P} (w₀ : g₀ ≫ p = p₂ ≫ f₀) (w₁ : g₁ ≫ p = p₂ ≫ f₁)
  (w₂ : g₂ ≫ p = p₂ ≫ f₂) (w₀' : g₀ ≫ q = q₂ ≫ d₀) (w₁' : g₁ ≫ q = q₂ ≫ d₁)
  (w₂' : g₂ ≫ q = q₂ ≫ d₂)

/-- **Products of the values of a span.** -/
def spanProduct : (hoCat.map f₀ ⋙ spanFunctor hp q F).prod' (hoCat.map f₂ ⋙ spanFunctor hp q F) ⋙
    tensor B ≅ hoCat.map f₁ ⋙ spanFunctor hp q F :=
  isoOfTotal hp₂ (fun e => (spanIso hp F (objMap g₀ e) (objMap_objMap_eq w₀ e)
      (objMap_objMap_eq w₀' e) ⊗ᵢ spanIso hp F (objMap g₂ e) (objMap_objMap_eq w₂ e)
        (objMap_objMap_eq w₂' e)) ≪≫ τ.app (hoCat.mk (objMap q₂ e)) ≪≫ (spanIso hp F (objMap g₁ e)
          (objMap_objMap_eq w₁ e) (objMap_objMap_eq w₁' e)).symm) fun e e' φ => by
    have h {f : Y₂ ⟶ Y} {g : P₂ ⟶ P} {d : Q₂ ⟶ Q} (w : g ≫ p = p₂ ≫ f) (w' : g ≫ q = q₂ ≫ d) :
        (spanFunctor hp q F).map ((hoCat.map f).map ((hoCat.map p₂).map φ)) ≫
            (spanIso hp F (objMap g e') (objMap_objMap_eq w e') (objMap_objMap_eq w' e')).hom =
          (spanIso hp F (objMap g e) (objMap_objMap_eq w e) (objMap_objMap_eq w' e)).hom ≫
            F.map ((hoCat.map d).map ((hoCat.map q₂).map φ)) :=
      (congrArg (· ≫ _) (congrArg (spanFunctor hp q F).map (map_comp_map_hom p₂ f φ))).trans
        ((spanIso_natural hp F w w' φ).trans
          (congrArg (_ ≫ F.map ·) (map_comp_map_hom q₂ d φ).symm))
    exact tensor_comp_eq (h w₀ w₀') (h w₂ w₂') (h w₁ w₁')
      (τ.hom.naturality ((hoCat.map q₂).map φ))

/-- Their values at an object that comes from the middle. -/
theorem productAt_spanProduct (e : P₂.Obj) {L : Y₂.Obj} {T : Q₂.Obj} {x₁ x₂ x : P.Obj}
    {l₁ l₂ l : Y.Obj} {t₁ t₂ t : Q.Obj} (he : objMap p₂ e = L) (hT : objMap q₂ e = T)
    (hx₁ : objMap g₀ e = x₁) (hx₂ : objMap g₂ e = x₂) (hx : objMap g₁ e = x)
    (ht₁ : objMap q x₁ = t₁) (ht₂ : objMap q x₂ = t₂) (ht : objMap q x = t)
    (h₁ : objMap f₀ L = l₁) (h₂ : objMap f₂ L = l₂) (h : objMap f₁ L = l) :
    ∃ (k₁ : objMap d₀ T = t₁) (k₂ : objMap d₂ T = t₂) (k : objMap d₁ T = t)
      (e₁ : objMap p x₁ = l₁) (e₂ : objMap p x₂ = l₂) (e₃ : objMap p x = l),
      productAt (spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂') L h₁ h₂ h =
        (spanIso hp F x₁ e₁ ht₁ ⊗ᵢ spanIso hp F x₂ e₂ ht₂) ≪≫
          productAt τ T k₁ k₂ k ≪≫ (spanIso hp F x e₃ ht).symm := by
  subst he hT h₁ h₂ h hx₁ hx₂ hx
  obtain rfl := (objMap_objMap_eq w₀' e).symm.trans ht₁
  obtain rfl := (objMap_objMap_eq w₂' e).symm.trans ht₂
  obtain rfl := (objMap_objMap_eq w₁' e).symm.trans ht
  refine ⟨rfl, rfl, rfl, objMap_objMap_eq w₀ e, objMap_objMap_eq w₂ e, objMap_objMap_eq w₁ e, ?_⟩
  rw [productAt_rfl, productAt_rfl]
  unfold spanProduct
  exact isoOfTotal_app hp₂ _ _ e

/-- Products of the values of a span are associative if those that they come from are so. -/
theorem IsAssociative.spanProduct {P₃ Y₃ Q₃ : NUpleSimplicialSpace.{0} 1} {p₃ : P₃ ⟶ Y₃}
    {q₃ : P₃ ⟶ Q₃} (hp₃ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₃)
    {e : Fin 4 → (Q₃ ⟶ Q₂)} (h : IsAssociative τ e) {e' : Fin 4 → (Y₃ ⟶ Y₂)}
    {G : Fin 4 → (P₃ ⟶ P₂)} (W : ∀ i, G i ≫ p₂ = p₃ ≫ e' i) (W' : ∀ i, G i ≫ q₂ = q₃ ≫ e i)
    (r₁ : G 0 ≫ g₀ = G 1 ≫ g₀) (r₂ : G 0 ≫ g₂ = G 3 ≫ g₀) (r₃ : G 3 ≫ g₂ = G 2 ≫ g₂)
    (r₁₂ : G 0 ≫ g₁ = G 2 ≫ g₀) (r₂₃ : G 3 ≫ g₁ = G 1 ≫ g₂) (r : G 2 ≫ g₁ = G 1 ≫ g₁) :
    IsAssociative (spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂') e' := by
  intro L l hl a b c ab bc abc h₀ h₀' h₀'' h₁ h₁' h₁'' h₂ h₂' h₂'' h₃ h₃' h₃''
  obtain ⟨s, hs⟩ := exists_section hp₃
  have hz : objMap p₃ (objMap s L) = L := congrArg (fun t => objMap t L) hs
  generalize objMap s L = z at hz
  have u (i : Fin 4) : objMap p₂ (objMap (G i) z) = l i :=
    (objMap_objMap_eq (W i) z).trans ((congrArg (objMap (e' i)) hz).trans (hl i))
  have v (i : Fin 4) : objMap q₂ (objMap (G i) z) = objMap (e i) (objMap q₃ z) :=
    objMap_objMap_eq (W' i) z
  obtain ⟨_, _, _, _, _, _, k₀⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂' _ (u 0) (v 0)
    rfl rfl rfl rfl rfl rfl h₀ h₀' h₀''
  obtain ⟨_, _, _, _, _, _, k₃⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂' _ (u 3) (v 3)
    (objMap_objMap_eq r₂ z).symm rfl rfl rfl rfl rfl h₃ h₃' h₃''
  obtain ⟨_, _, _, _, _, _, k₂⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂' _ (u 2) (v 2)
    (objMap_objMap_eq r₁₂ z).symm (objMap_objMap_eq r₃ z).symm rfl rfl rfl rfl h₂ h₂' h₂''
  obtain ⟨_, _, _, _, _, _, k₁⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂' _ (u 1) (v 1)
    (objMap_objMap_eq r₁ z).symm (objMap_objMap_eq r₂₃ z).symm (objMap_objMap_eq r z).symm rfl rfl
    rfl h₁ h₁' h₁''
  rw [k₀, k₁, k₂, k₃]
  exact assoc_of_isos _ _ _ _ _ _ (h (objMap q₃ z) _ (fun _ => rfl) _ _ _ _ _ _ _ _ _ _ _ _)

variable {P' Y' P₂' Y₂' : NUpleSimplicialSpace.{0} 1} {p' : P' ⟶ Y'} {q' : P' ⟶ Q}
  {p₂' : P₂' ⟶ Y₂'} {q₂' : P₂' ⟶ Q₂}
  (hp' : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p')
  (hp₂' : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₂')
  {f₀' f₁' f₂' : Y₂' ⟶ Y'} {g₀' g₁' g₂' : P₂' ⟶ P'} (v₀ : g₀' ≫ p' = p₂' ≫ f₀')
  (v₁ : g₁' ≫ p' = p₂' ≫ f₁') (v₂ : g₂' ≫ p' = p₂' ≫ f₂') (v₀' : g₀' ≫ q' = q₂' ≫ d₀)
  (v₁' : g₁' ≫ q' = q₂' ≫ d₁) (v₂' : g₂' ≫ q' = q₂' ≫ d₂) {g : P' ⟶ P} {f : Y' ⟶ Y}
  {G : P₂' ⟶ P₂} {φ : Y₂' ⟶ Y₂} (w : g ≫ p = p' ≫ f) (w' : g ≫ q = q')
  (W : G ≫ p₂ = p₂' ≫ φ) (W' : G ≫ q₂ = q₂')

include W W' in
/-- Products of the values of a span are natural in the span. -/
theorem spanProduct_map (h₀ : G ≫ g₀ = g₀' ≫ g) (h₁ : G ≫ g₁ = g₁' ≫ g) (h₂ : G ≫ g₂ = g₂' ≫ g)
    {L' : Y₂'.Obj} {L : Y₂.Obj} (hL : objMap φ L' = L) {l₁ l₂ l : Y.Obj} {l₁' l₂' l' : Y'.Obj}
    (k₁ : objMap f₀ L = l₁) (k₂ : objMap f₂ L = l₂) (k : objMap f₁ L = l)
    (k₁' : objMap f₀' L' = l₁') (k₂' : objMap f₂' L' = l₂') (k' : objMap f₁' L' = l')
    (m₁ : objMap f l₁' = l₁) (m₂ : objMap f l₂' = l₂) (m : objMap f l' = l) :
    (spanMapIso hp F hp' w w' l₁' m₁ ⊗ᵢ spanMapIso hp F hp' w w' l₂' m₂) ≪≫
        productAt (spanProduct hp' hp₂' τ v₀ v₁ v₂ v₀' v₁' v₂') L' k₁' k₂' k' =
      productAt (spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂') L k₁ k₂ k ≪≫
        spanMapIso hp F hp' w w' l' m := by
  obtain ⟨s, hs⟩ := exists_section hp₂'
  have he : objMap p₂' (objMap s L') = L' := congrArg (fun t => objMap t L') hs
  generalize objMap s L' = e at he
  have c (x : P'.Obj) : objMap q (objMap g x) = objMap q' x := congrArg (fun t => objMap t x) w'
  obtain ⟨_, _, _, e₁, e₂, e₃, i'⟩ := productAt_spanProduct hp' hp₂' τ v₀ v₁ v₂ v₀' v₁' v₂' e he rfl
    rfl rfl rfl rfl rfl rfl k₁' k₂' k'
  obtain ⟨_, _, _, _, _, _, i⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂' (objMap G e)
    ((objMap_objMap_eq W e).trans ((congrArg (objMap φ) he).trans hL))
    (congrArg (fun t => objMap t e) W') (objMap_objMap_eq h₀ e) (objMap_objMap_eq h₂ e)
    (objMap_objMap_eq h₁ e) (c _) (c _) (c _) k₁ k₂ k
  rw [i, i', spanMapIso_eq hp F hp' w w' _ m₁ e₁ rfl _ (c _),
    spanMapIso_eq hp F hp' w w' _ m₂ e₂ rfl _ (c _),
    spanMapIso_eq hp F hp' w w' _ m e₃ rfl _ (c _)]
  · ext
    simp
  all_goals assumption

end Spans

end AdditionalLemmas.CircleCore

end
