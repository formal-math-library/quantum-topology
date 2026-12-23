import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.GammaLevels
import Canon.Lemmas.HigherCat.EdgeImage
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Images of edges in the homotopy categories

The functor of a map sends the class of an edge to that of its image, the morphism of an edge
along a map is that of its image, and the identification of the levels with the first direction
is a change of multi-index. A few facts on equalities of objects and composites of braided
functors are collected for the comparisons of the homotopy categories.

## Main results

* `HigherCat.Bridge.exists_imageEdge_eq`
* `HigherCat.Bridge.toFirstDirection_app`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A monotone surjection keeps the first and the last element. -/
theorem apply_zero_and_apply_last_of_surjective {a b : ℕ} (g : Fin (a + 1) →o Fin (b + 1))
    (hg : Function.Surjective g) : g 0 = 0 ∧ g (Fin.last a) = Fin.last b := by
  obtain ⟨i, hi⟩ := hg 0
  obtain ⟨j, hj⟩ := hg (Fin.last b)
  exact ⟨le_antisymm (hi ▸ g.monotone (Fin.zero_le i)) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (hj ▸ g.monotone (Fin.le_last j))⟩

/-- Restricting along equal functors is a change of the argument. -/
theorem eqToHom_app_eq_map {C D E : Type*} [Category C] [Category D] [Category E]
    {G G' : C ⥤ D} (e : G' = G) (P : D ⥤ E) (h : G ⋙ P = G' ⋙ P) (a : C) :
    (eqToHom h).app a = P.map (eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj a) e.symm)) := by
  subst e
  simp

/-- The identification with the first direction is a change of multi-index. -/
theorem toFirstDirection_app (X : NUpleSimplicialSpace.{0} 1) (a : SimplexCategoryᵒᵖ) :
    (toFirstDirection X).app a = X.map (eqToHom (congrArg (fun H ↦ H.obj a)
      (congrArg Functor.op (sliceFunctor_zero_zeroIndex (n := 0))).symm)) :=
  eqToHom_app_eq_map (G := (Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0).op)
    (congrArg Functor.op (sliceFunctor_zero_zeroIndex (n := 0))) X _ a

/-- The given isomorphisms to equal elements differ by the equality. -/
theorem iso_hom_eq_of_eq {C : Type*} [Category C] {α : Type*} {c : C} {P : α → Prop}
    (Φ : α → C) (η : ∀ x, P x → (c ≅ Φ x)) {x y : α} (h : x = y) (hx : P x) (hy : P y) :
    (η x hx).hom = (η y hy).hom ≫ eqToHom (congrArg Φ h.symm) := by
  subst h
  simp

/-- The morphism of an edge along a map is that of its image. -/
theorem exists_imageEdge_eq {X Y : Canon.SimplicialSpace} (hY : Y.IsSegalSpace) (F : X ⟶ Y)
    {G : Y ⟶ Y} (hG : G = 𝟙 Y) (σ : (X _⦋1⦌) _⦋0⦌) :
    ∃ p q, Canon.SimplicialSpace.HomotopyCategory.imageEdge hY F σ = eqToHom p ≫
      Canon.SimplicialSpace.HomotopyCategory.imageEdge hY G ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) ≫
        eqToHom q := by
  subst hG
  have key : ∀ (a b : (Y _⦋0⦌) _⦋0⦌) (ha : (Y.vertexMap ⦋1⦌ 0).app _
        ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) = a)
      (hb : (Y.vertexMap ⦋1⦌ 1).app _ ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) = b) (k),
      (SSet.π₀.mk (Canon.SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌)
          ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) k) :
          ({ pt := a } : Canon.SimplicialSpace.HomotopyCategory Y hY) ⟶ { pt := b }) =
        eqToHom (congrArg Canon.SimplicialSpace.HomotopyCategory.mk ha.symm) ≫
          Canon.SimplicialSpace.HomotopyCategory.imageEdge hY (𝟙 Y)
            ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) ≫
          eqToHom (congrArg Canon.SimplicialSpace.HomotopyCategory.mk hb) := by
    rintro a b rfl rfl k
    exact ((Category.id_comp (Canon.SimplicialSpace.HomotopyCategory.imageEdge hY (𝟙 Y)
      ((F.app (op ⦋1⦌)).app (op ⦋0⦌) σ) ≫ 𝟙 _)).trans (Category.comp_id _)).symm
  exact ⟨_, _, key _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (op ⦋0⦌)) σ).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (op ⦋0⦌)) σ).symm _⟩

/-- An expression conjugated twice by equalities is conjugated once. -/
theorem exists_eqToHom_conj {C : Type*} [Category C] {a b c d e f : C} {φ : a ⟶ d} {ψ : c ⟶ f}
    {p : a = b} {χ : b ⟶ e} {q : e = d} (h : φ = eqToHom p ≫ χ ≫ eqToHom q)
    (h' : ∃ p' q', χ = eqToHom p' ≫ ψ ≫ eqToHom q') :
    ∃ p'' q'', φ = eqToHom p'' ≫ ψ ≫ eqToHom q'' := by
  obtain ⟨p', q', rfl⟩ := h'
  subst p q p' q'
  exact ⟨rfl, rfl, by simpa using h⟩

/-- The composite of two braided functors is braided. -/
theorem nonempty_braided_comp {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D] {E : Type*} [Category E]
    [MonoidalCategory E] [BraidedCategory E] (F : C ⥤ D) (G : D ⥤ E)
    (hF : Nonempty F.Braided) (hG : Nonempty G.Braided) : Nonempty (F ⋙ G).Braided :=
  let ⟨_⟩ := hF
  let ⟨_⟩ := hG
  ⟨inferInstance⟩

/-- A square over the images of an equivalence, carried back along its unit. -/
theorem map_comp_map_comp_inv_app {C D : Type*} [Category C] [Category D] {T : D ⥤ C} {G : C ⥤ D}
    (U : 𝟭 D ≅ T ⋙ G) {a b c c' : C} {z z' : D} (f : a ⟶ b) (η₀ : a ⟶ c) (η₁ : b ⟶ c')
    (ψ : c ⟶ c') (e₀ : T.obj z = c) (e₁ : c' = T.obj z') (φ : z ⟶ z')
    (hψ : f ≫ η₁ = η₀ ≫ ψ) (hT : T.map φ = eqToHom e₀ ≫ ψ ≫ eqToHom e₁)
    (α₀ : a ⟶ T.obj z) (α₁ : b ⟶ T.obj z') (hα₀ : α₀ = η₀ ≫ eqToHom e₀.symm)
    (hα₁ : α₁ = η₁ ≫ eqToHom e₁) :
    G.map f ≫ G.map α₁ ≫ U.inv.app z' = (G.map α₀ ≫ U.inv.app z) ≫ φ := by
  have hU := U.inv.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at hU
  rw [Category.assoc, ← hU, hT, hα₀, hα₁, ← G.map_comp_assoc, ← G.map_comp_assoc,
    ← Category.assoc f, hψ]
  simp

/-- An equality of multi-indices is onto on intervals. -/
theorem surjective_eqToHom {L L' : (Fin 1 → SimplexCategory)ᵒᵖ} (h : L = L') :
    Function.Surjective ((eqToHom h).unop 0).toOrderHom := by
  subst h
  exact fun i ↦ ⟨i, rfl⟩

end HigherCat.Bridge
