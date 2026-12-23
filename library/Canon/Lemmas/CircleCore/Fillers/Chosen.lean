/-
Cells with chosen faces and walls.
-/
import Canon.Lemmas.CircleCore.Fillers.GridFillers

/-!
# Cells with chosen faces and walls

The families of faces that are needed most: faces opposite to given vertices in the second
direction, with walls in the others, and the members of a cell over a finite pointed set, with any
walls.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toFaces_secondFaces`: faces opposite to vertices, and walls.
* `AdditionalLemmas.CircleCore.rlp_toFaces_members`: members of a cell, and walls.
* `AdditionalLemmas.CircleCore.secondFaces.lift`, `AdditionalLemmas.CircleCore.comp_map_eq_of_prodFaces`: maps
  to such families.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- Maps that agree at a common face agree at its faces. -/
theorem comp_map_eq_comp_map {J D : Type*} [Category* J] [Category* D] {Z : J ⥤ D} {X : D}
    {c c' e d : J} {x : X ⟶ Z.obj c} {y : X ⟶ Z.obj c'} {s : c ⟶ e} {s' : c' ⟶ e}
    (h : x ≫ Z.map s = y ≫ Z.map s') (g : e ⟶ d) {t : c ⟶ d} {t' : c' ⟶ d} (ht : s ≫ g = t)
    (ht' : s' ≫ g = t') : x ≫ Z.map t = y ≫ Z.map t' := by
  rw [← ht, ← ht', Z.map_comp, Z.map_comp, reassoc_of% h]

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {κ : Type}

section Product

variable {C D : Type*} [Category* C] [Category* D] {c₀ : C} {d₀ : D} {ι : Type} {c : ι → C}
  {d : κ → D}

/-- The faces of an object of a product of categories in either direction. -/
def prodFaces (s : ∀ j, c₀ ⟶ c j) (w : ∀ k, d₀ ⟶ d k) :
    ∀ x : ι ⊕ κ, (c₀, d₀) ⟶ x.elim (fun j => (c j, d₀)) fun k => (c₀, d k)
  | .inl j => s j ×ₘ 𝟙 d₀
  | .inr k => 𝟙 c₀ ×ₘ w k

theorem exists_prodFaces_comp_iff (s : ∀ j, c₀ ⟶ c j) (w : ∀ k, d₀ ⟶ d k) {x : C × D}
    (f : (c₀, d₀) ⟶ x) : (∃ k, ∃ t : _ ⟶ x, prodFaces s w k ≫ t = f) ↔
      (∃ j, ∃ t : c j ⟶ x.1, s j ≫ t = f.1) ∨ ∃ k, ∃ t : d k ⟶ x.2, w k ≫ t = f.2 := by
  constructor
  · rintro ⟨j | k, t, rfl⟩
    · exact .inl ⟨j, t.1, rfl⟩
    · exact .inr ⟨k, t.2, rfl⟩
  · rintro (⟨j, t, h⟩ | ⟨k, t, h⟩)
    · exact ⟨.inl j, t ×ₘ f.2, Prod.ext h (Category.id_comp _)⟩
    · exact ⟨.inr k, f.1 ×ₘ t, Prod.ext (Category.id_comp _) h⟩

/-- Maps to faces in two directions are compatible if those in each direction are and any two in
different directions agree at their common face. -/
theorem comp_map_eq_of_prodFaces {s : ∀ j, c₀ ⟶ c j} {w : ∀ k, d₀ ⟶ d k} {B : Type*} [Category* B]
    {Z : C × D ⥤ B} {X : B}
    (y : ∀ k : ι ⊕ κ, X ⟶ Z.obj (k.elim (fun j => (c j, d₀)) fun k => (c₀, d k)))
    (hs : ∀ {j j'} {e : C} (t : c j ⟶ e) (t' : c j' ⟶ e), s j ≫ t = s j' ≫ t' →
      y (.inl j) ≫ Z.map (t ×ₘ 𝟙 d₀) = y (.inl j') ≫ Z.map (t' ×ₘ 𝟙 d₀))
    (hsw : ∀ j k, y (.inl j) ≫ Z.map (𝟙 (c j) ×ₘ w k) = y (.inr k) ≫ Z.map (s j ×ₘ 𝟙 (d k)))
    (hw : ∀ {k k'} {e : D} (t : d k ⟶ e) (t' : d k' ⟶ e), w k ≫ t = w k' ≫ t' →
      y (.inr k) ≫ Z.map (𝟙 c₀ ×ₘ t) = y (.inr k') ≫ Z.map (𝟙 c₀ ×ₘ t'))
    {k k' : ι ⊕ κ} {e : C × D} (t : _ ⟶ e) (t' : _ ⟶ e)
    (h : prodFaces s w k ≫ t = prodFaces s w k' ≫ t') :
    y k ≫ Z.map t = y k' ≫ Z.map t' := by
  have h₁ := congrArg (fun g => g.1) h
  have h₂ := congrArg (fun g => g.2) h
  obtain j | k := k <;> obtain j' | k' := k'
  · exact comp_map_eq_comp_map (hs t.1 t'.1 h₁) (𝟙 _ ×ₘ t.2)
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
      (Prod.ext (Category.comp_id _) (h₂.trans (Category.id_comp _)))
  · exact comp_map_eq_comp_map (hsw j k') (t.1 ×ₘ t'.2)
      (Prod.ext (Category.id_comp _) (h₂.symm.trans (Category.id_comp _)))
      (Prod.ext (h₁.trans (Category.id_comp _)) (Category.id_comp _))
  · exact comp_map_eq_comp_map (hsw j' k).symm (t'.1 ×ₘ t.2)
      (Prod.ext (h₁.symm.trans (Category.id_comp _)) (Category.id_comp _))
      (Prod.ext (Category.id_comp _) (h₂.trans (Category.id_comp _)))
  · exact comp_map_eq_comp_map (hw t.2 t'.2 h₂) (t.1 ×ₘ 𝟙 _)
      (Prod.ext (Category.id_comp _) (Category.comp_id _))
      (Prod.ext (h₁.trans (Category.id_comp _)) (Category.comp_id _))

end Product

section Second

variable {m : SegalGamma} {a : SimplexCategoryᵒᵖ} {N : ℕ} {ι : Type}
  {q : κ → SegalGamma × SimplexCategoryᵒᵖ}

/-- The faces of a cell opposite to the vertices `v` in the second direction, and the walls `w`. -/
def secondFaces (v : ι → Fin (N + 2)) (w : ∀ k, (m, a) ⟶ q k) :
    ∀ x : ι ⊕ κ, (m, a, op ⦋N + 1⦌) ⟶
      (x.elim (fun _ => (m, a, op ⦋N⦌)) fun k => ((q k).1, (q k).2, op ⦋N + 1⦌) :
        SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
  | .inl j => 𝟙 m ×ₘ 𝟙 a ×ₘ opposite v j
  | .inr k => (w k).1 ×ₘ (w k).2 ×ₘ 𝟙 _

theorem rlp_toFaces_secondFaces (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hS : ∀ m, IsNUpleSegal (R.obj m)) {v : ι → Fin (N + 2)} (h₀ : ∃ j, v j = 0)
    (h₁ : ∃ j, v j = Fin.last _) {p : Fin (N + 2)} (hp : ∀ j, v j ≠ p) (w : ∀ k, (m, a) ⟶ q k) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) (secondFaces v w)) :=
  rlp_toFaces_grids_second hR hS h₀ h₁ hp (secondFaces v w)
    (fun {x} f => ∃ k, ∃ t : q k ⟶ x, w k ≫ t = f) fun {x} f => by
      constructor
      · rintro ⟨j | k, t, rfl⟩
        · exact .inl ⟨j, t.2.2, rfl⟩
        · exact .inr ⟨k, t.1 ×ₘ t.2.1, rfl⟩
      · rintro (⟨j, t, h⟩ | ⟨k, t, h⟩)
        · exact ⟨.inl j, f.1 ×ₘ f.2.1 ×ₘ t, Prod.ext (Category.id_comp _)
            (Prod.ext (Category.id_comp _) h)⟩
        · exact ⟨.inr k, t.1 ×ₘ t.2 ×ₘ f.2.2, Prod.ext (congrArg (fun g => g.1) h)
            (Prod.ext (congrArg (fun g => g.2) h) (Category.id_comp _))⟩

/-- Compatible maps to faces in the second direction and to walls. -/
def secondFaces.lift {v : ι → Fin (N + 2)} {w : ∀ k, (m, a) ⟶ q k} {X : NUpleSimplicialSpace.{u} n}
    (x : ι → (X ⟶ (grids R).obj (m, a, op ⦋N⦌)))
    (y : ∀ k, X ⟶ (grids R).obj ((q k).1, (q k).2, op ⦋N + 1⦌))
    (hx : ∀ {j j'} {d : SimplexCategoryᵒᵖ} (t t' : op ⦋N⦌ ⟶ d),
      opposite v j ≫ t = opposite v j' ≫ t' →
        x j ≫ (grids R).map (𝟙 m ×ₘ 𝟙 a ×ₘ t) = x j' ≫ (grids R).map (𝟙 m ×ₘ 𝟙 a ×ₘ t'))
    (hxy : ∀ j k, x j ≫ (grids R).map ((w k).1 ×ₘ (w k).2 ×ₘ 𝟙 _) =
      y k ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ opposite v j))
    (hy : ∀ {k k' d} (t : q k ⟶ d) (t' : q k' ⟶ d), w k ≫ t = w k' ≫ t' →
      y k ≫ (grids R).map (t.1 ×ₘ t.2 ×ₘ 𝟙 _) = y k' ≫ (grids R).map (t'.1 ×ₘ t'.2 ×ₘ 𝟙 _)) :
    X ⟶ faces (grids R) (secondFaces v w) :=
  faces.lift (Sum.rec x y) fun {j j' _} t t' h => by
    have h₀ := congrArg (fun g => g.1) h
    have h₁ := congrArg (fun g => g.2.1) h
    have h₂ := congrArg (fun g => g.2.2) h
    obtain j | k := j <;> obtain j' | k' := j'
    · exact comp_map_eq_comp_map (hx t.2.2 t'.2.2 h₂) (t.1 ×ₘ t.2.1 ×ₘ 𝟙 _)
        (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) (Category.comp_id _)))
        (Prod.ext (h₀.trans (Category.id_comp _))
          (Prod.ext (h₁.trans (Category.id_comp _)) (Category.comp_id _)))
    · exact comp_map_eq_comp_map (hxy j k') (t'.1 ×ₘ t'.2.1 ×ₘ t.2.2)
        (Prod.ext (h₀.symm.trans (Category.id_comp _))
          (Prod.ext (h₁.symm.trans (Category.id_comp _)) (Category.id_comp _)))
        (Prod.ext (Category.id_comp _)
          (Prod.ext (Category.id_comp _) (h₂.trans (Category.id_comp _))))
    · exact comp_map_eq_comp_map (hxy j' k).symm (t.1 ×ₘ t.2.1 ×ₘ t'.2.2)
        (Prod.ext (Category.id_comp _)
          (Prod.ext (Category.id_comp _) (h₂.symm.trans (Category.id_comp _))))
        (Prod.ext (h₀.trans (Category.id_comp _))
          (Prod.ext (h₁.trans (Category.id_comp _)) (Category.id_comp _)))
    · exact comp_map_eq_comp_map (hy (t.1 ×ₘ t.2.1) (t'.1 ×ₘ t'.2.1) (Prod.ext h₀ h₁))
        (𝟙 _ ×ₘ 𝟙 _ ×ₘ t.2.2)
        (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))
        (Prod.ext (Category.comp_id _)
          (Prod.ext (Category.comp_id _) (h₂.trans (Category.id_comp _))))

end Second

/-- **Cells with given parts and given walls.** -/
theorem rlp_toFaces_prodFaces {m : SegalGamma} {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {ι : Type} {k : ι → SegalGamma} {φ : ∀ i, m ⟶ k i}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (hφ : ∀ i, Function.Surjective (φ i).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0)
    (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (R.map (φ i)).app K))
    {q : κ → SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (w : ∀ k, x ⟶ q k) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) (prodFaces φ w)) :=
  rlp_toFaces_grids_parts hR h₀ hφ hφ' h (prodFaces φ w)
    (fun {x} f => ∃ k, ∃ t : q k ⟶ x, w k ≫ t = f) fun {_} f => exists_prodFaces_comp_iff φ w f

section Vertices

/-- The vertices of a simplex. -/
abbrev vertices (a : ℕ) (i : Fin (a + 1)) : op ⦋a⦌ ⟶ op ⦋0⦌ :=
  (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op

theorem vertices_comp_eq {a : ℕ} {i j : Fin (a + 1)} {d : SimplexCategoryᵒᵖ} {t t' : op ⦋0⦌ ⟶ d}
    (h : vertices a i ≫ t = vertices a j ≫ t') : i = j ∧ t = t' :=
  ⟨congrArg (fun g => g.unop.toOrderHom 0) h,
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The faces opposite to two different vertices meet in one face. -/
theorem exists_comp_eq_of_le {N : ℕ} {i j : Fin (N + 2)} (hij : i ≤ j) {d : SimplexCategoryᵒᵖ}
    {t t' : op ⦋N + 1⦌ ⟶ d}
    (h : (SimplexCategory.δ j.succ).op ≫ t = (SimplexCategory.δ i.castSucc).op ≫ t') :
    ∃ g : op ⦋N⦌ ⟶ d, (SimplexCategory.δ i).op ≫ g = t ∧ (SimplexCategory.δ j).op ≫ g = t' := by
  have h' : t.unop ≫ SimplexCategory.δ j.succ = t'.unop ≫ SimplexCategory.δ i.castSucc :=
    congrArg Quiver.Hom.unop h
  have ht (x) : t.unop.toOrderHom x ≠ i := fun e => by
    have := congrArg (fun g => g.toOrderHom x) h'
    change Fin.succAbove _ (t.unop.toOrderHom x) = Fin.succAbove _ _ at this
    rw [e, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hij)] at this
    exact Fin.succAbove_ne _ _ this.symm
  obtain ⟨g, hg⟩ : ∃ g, g ≫ SimplexCategory.δ i = t.unop :=
    ⟨_, SimplexCategory.factor_δ_spec t.unop i ht⟩
  refine ⟨g.op, Quiver.Hom.unop_inj hg, Quiver.Hom.unop_inj ?_⟩
  rw [← cancel_mono (SimplexCategory.δ i.castSucc), ← h', ← hg, Category.assoc,
    SimplexCategory.δ_comp_δ hij]
  exact Category.assoc _ _ _

end Vertices

section Members

variable {m : ℕ}

theorem surjective_segalMorphism (i : Fin m) :
    Function.Surjective (SegalGamma.segalMorphism m i).hom.toFun := fun y => by
  obtain rfl | rfl : y = 0 ∨ y = 1 := by
    rcases y with ⟨y, hy⟩
    interval_cases y <;> simp
  · exact ⟨0, (SegalGamma.segalMorphism m i).hom.map_point⟩
  · exact ⟨i.succ, if_pos rfl⟩

theorem segalMorphism_eq_zero {i j : Fin m} (x) (h : i ≠ j) :
    (SegalGamma.segalMorphism m i).hom.toFun x = 0 ∨
      (SegalGamma.segalMorphism m j).hom.toFun x = 0 := by
  by_cases hx : x.val = i.succ.val
  · exact .inr (if_neg fun h' => h (Fin.succ_injective _ (Fin.ext (hx.symm.trans h'))))
  · exact .inl (if_neg hx)

/-- **Cells with given members and walls.** -/
theorem rlp_toFaces_members (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {q : κ → SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (w : ∀ k, x ⟶ q k) : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (grids R) (prodFaces (SegalGamma.segalMorphism m) w)) :=
  rlp_toFaces_prodFaces hR h₀ surjective_segalMorphism (fun _ _ x => segalMorphism_eq_zero x)
    (hR'.2 m) w

end Members

end AdditionalLemmas.CircleCore

end
