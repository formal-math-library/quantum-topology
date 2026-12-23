/-
Squares and cells in a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Algebra of cells in a monoidal category

Natural squares compose and tensor, and unit laws, triples and exchanges twisted by automorphisms
are moved onto the pairs and the variables.  These are the steps that read the partitions of
planes from the cells of their generators.
-/

universe vE uE

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge.CellAlgebra

variable {E : Type uE} [Category.{vE} E] [MonoidalCategory E]

/-- A natural partition followed by natural morphisms of its two parts is natural. -/
theorem square_tensor {A A' B B' C C' D D' O O' : E} {t : O ⟶ O'} {p : O ⟶ A ⊗ B}
    {p' : O' ⟶ A' ⊗ B'} {ta : A ⟶ A'} {tb : B ⟶ B'} {qa : A ⟶ C} {qa' : A' ⟶ C'} {qb : B ⟶ D}
    {qb' : B' ⟶ D'} {ga : C ⟶ C'} {gb : D ⟶ D'} (hp : t ≫ p' = p ≫ (ta ⊗ₘ tb))
    (ha : ta ≫ qa' = qa ≫ ga) (hb : tb ≫ qb' = qb ≫ gb) :
    t ≫ p' ≫ (qa' ⊗ₘ qb') = (p ≫ (qa ⊗ₘ qb)) ≫ (ga ⊗ₘ gb) := by
  rw [reassoc_of% hp, tensorHom_comp_tensorHom, ha, hb, Category.assoc, tensorHom_comp_tensorHom]

omit [MonoidalCategory E] in
/-- Squares side by side. -/
theorem square_comp {A A' B B' C C' : E} {t : A ⟶ A'} {p : A ⟶ B} {p' : A' ⟶ B'} {s : B ⟶ B'}
    {q : B ⟶ C} {q' : B' ⟶ C'} {r : C ⟶ C'} (h : t ≫ p' = p ≫ s) (h' : s ≫ q' = q ≫ r) :
    t ≫ p' ≫ q' = (p ≫ q) ≫ r := by
  rw [reassoc_of% h, h', Category.assoc]

/-- A unit law on the right from the cell of the unit. -/
theorem right_law_aux {A B V W y₀ : E} {s : A ⟶ V ⊗ W} {w : A ⟶ y₀} {G : y₀ ⟶ V}
    {c : 𝟙_ E ⟶ W} {g : V ⟶ y₀} {em : W ⟶ 𝟙_ E} (h : B ⟶ A) [IsIso h] {C : B ⟶ y₀ ⊗ 𝟙_ E}
    (h₁ : h ≫ s = C ≫ (G ⊗ₘ c)) (h₂ : C ≫ (ρ_ y₀).hom = h ≫ w) (hg : G ≫ g = 𝟙 y₀)
    (hc : c ≫ em = 𝟙 (𝟙_ E)) : s ≫ (g ⊗ₘ em) = w ≫ (ρ_ y₀).inv := by
  rw [← cancel_epi h, reassoc_of% h₁, tensorHom_comp_tensorHom, hg, hc, id_tensorHom_id,
    Category.comp_id, ← cancel_mono (ρ_ y₀).hom, h₂, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A unit law on the left from the cell of the unit. -/
theorem left_law_aux {A B V W y₀ : E} {s : A ⟶ W ⊗ V} {w : A ⟶ y₀} {G : y₀ ⟶ V}
    {c : 𝟙_ E ⟶ W} {g : V ⟶ y₀} {em : W ⟶ 𝟙_ E} (h : B ⟶ A) [IsIso h] {C : B ⟶ 𝟙_ E ⊗ y₀}
    (h₁ : h ≫ s = C ≫ (c ⊗ₘ G)) (h₂ : C ≫ (λ_ y₀).hom = h ≫ w) (hg : G ≫ g = 𝟙 y₀)
    (hc : c ≫ em = 𝟙 (𝟙_ E)) : s ≫ (em ⊗ₘ g) = w ≫ (λ_ y₀).inv := by
  rw [← cancel_epi h, reassoc_of% h₁, tensorHom_comp_tensorHom, hg, hc, id_tensorHom_id,
    Category.comp_id, ← cancel_mono (λ_ y₀).hom, h₂, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem right_unit_of_single {A V W y₀ : E} {s : A ⟶ V ⊗ W} {w : V ⟶ y₀} [IsIso w]
    {em : W ⟶ 𝟙_ E} {r : A ⟶ V} (h : s ≫ (w ⊗ₘ em) = (r ≫ w) ≫ (ρ_ y₀).inv) :
    s ≫ (V ◁ em) ≫ (ρ_ V).hom = r := by
  rw [← cancel_mono w, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    ← tensorHom_def'_assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

theorem left_unit_of_single {A V W y₀ : E} {s : A ⟶ W ⊗ V} {w : V ⟶ y₀} [IsIso w]
    {em : W ⟶ 𝟙_ E} {r : A ⟶ V} (h : s ≫ (em ⊗ₘ w) = (r ≫ w) ≫ (λ_ y₀).inv) :
    s ≫ (em ▷ V) ≫ (λ_ V).hom = r := by
  rw [← cancel_mono w, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← tensorHom_def_assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- Twisted triples, with the twists on the pairs only. -/
theorem triple_aux {O a b c : E} {L : O ⟶ (a ⊗ b) ⊗ c} {R : O ⟶ a ⊗ (b ⊗ c)}
    {φ : a ⊗ b ⟶ a ⊗ b} {γ γ' : c ⟶ c} {δ δ' : a ⟶ a} {ψ : b ⊗ c ⟶ b ⊗ c}
    (h : (L ≫ (φ ⊗ₘ γ')) ≫ (α_ a b c).hom = R ≫ (δ' ⊗ₘ ψ)) (hγ : γ' ≫ γ = 𝟙 c)
    (hδ : δ' ≫ δ = 𝟙 a) :
    L ≫ ((φ ≫ (δ ▷ b)) ▷ c) ≫ (α_ a b c).hom = R ≫ (a ◁ (ψ ≫ (b ◁ γ))) := by
  have h' := congrArg (· ≫ (δ ⊗ₘ (b ◁ γ))) h
  simp only [Category.assoc, tensorHom_comp_tensorHom] at h'
  rw [← id_tensorHom, ← associator_naturality, tensorHom_comp_tensorHom_assoc, hγ,
    hδ, id_tensorHom, tensorHom_id, tensorHom_id] at h'
  simp only [id_tensorHom] at h'
  exact h'

/-- Twisted exchanges, with the twists on the variables only. -/
theorem braid_aux [BraidedCategory E] {O a b : E} {P : O ⟶ a ⊗ b} {P' : O ⟶ b ⊗ a} {p : a ⟶ a} {q : b ⟶ b}
    {s s' : b ⟶ b} {t t' : a ⟶ a} (h : P ≫ (p ⊗ₘ q) ≫ (β_ a b).hom = P' ≫ (s' ⊗ₘ t'))
    (hs : s' ≫ s = 𝟙 b) (ht : t' ≫ t = 𝟙 a) :
    P ≫ (β_ a b).hom ≫ ((q ≫ s) ⊗ₘ (p ≫ t)) = P' := by
  have h' := congrArg (· ≫ (s ⊗ₘ t)) h
  simp only [Category.assoc, tensorHom_comp_tensorHom, hs, ht, id_tensorHom_id, Category.comp_id,
    BraidedCategory.braiding_naturality_assoc] at h'
  exact h'

omit [MonoidalCategory E] in
/-- A natural isomorphism backwards is natural. -/
theorem inv_square {A A' B B' : E} {p : A ⟶ A'} {q : B ⟶ B'} {φ : A ≅ B} {φ' : A' ≅ B'}
    (h : p ≫ φ'.hom = φ.hom ≫ q) : q ≫ φ'.inv = φ.inv ≫ p := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, φ'.hom_inv_id, Category.comp_id]

theorem whiskerRight_square {a a' b b' : E} {p : a ⟶ a'} {f : a ⟶ a} {f' : a' ⟶ a'}
    (h : p ≫ f' = f ≫ p) (q : b ⟶ b') : (p ⊗ₘ q) ≫ (f' ▷ b') = (f ▷ b) ≫ (p ⊗ₘ q) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

theorem whiskerLeft_square {a a' b b' : E} {p : a ⟶ a'} {f : a ⟶ a} {f' : a' ⟶ a'}
    (h : p ≫ f' = f ≫ p) (q : b ⟶ b') : (q ⊗ₘ p) ≫ (b' ◁ f') = (b ◁ f) ≫ (q ⊗ₘ p) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

/-- Two triples that the cell of associativity relates. -/
theorem triple_cell_aux {Z Z' U A₀ A₁ B₀ B₁ a b c : E} (hL : Z ⟶ U) [IsIso hL]
    {C : Z ⟶ (a ⊗ b) ⊗ c} {C' : Z' ⟶ a ⊗ (b ⊗ c)} {hR : Z' ⟶ U} {k : Z ⟶ Z'}
    {sL : U ⟶ A₀ ⊗ A₁} {sR : U ⟶ B₀ ⊗ B₁} {p₀ : a ⊗ b ≅ A₀} {p₁ : c ≅ A₁} {q₀ : a ≅ B₀}
    {q₁ : b ⊗ c ≅ B₁} {m₀ : A₀ ≅ a ⊗ b} {m₁ : A₁ ≅ c} {n₀ : B₀ ≅ a} {n₁ : B₁ ≅ b ⊗ c}
    (h₁ : hL ≫ sL = C ≫ (p₀.hom ⊗ₘ p₁.hom)) (h₂ : hR ≫ sR = C' ≫ (q₀.hom ⊗ₘ q₁.hom))
    (h₃ : k ≫ hR = hL) (h₄ : C ≫ (α_ a b c).hom = k ≫ C') :
    ((sL ≫ (m₀.hom ⊗ₘ m₁.hom)) ≫ ((p₀ ≪≫ m₀).inv ⊗ₘ (p₁ ≪≫ m₁).inv)) ≫ (α_ a b c).hom =
      (sR ≫ (n₀.hom ⊗ₘ n₁.hom)) ≫ ((q₀ ≪≫ n₀).inv ⊗ₘ (q₁ ≪≫ n₁).inv) := by
  rw [← cancel_epi hL]
  simp only [Category.assoc, Iso.trans_inv,
    Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  rw [reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, p₀.hom_inv_id, p₁.hom_inv_id,
    id_tensorHom_id, Category.id_comp, h₄, ← h₃, Category.assoc, reassoc_of% h₂,
    tensorHom_comp_tensorHom, q₀.hom_inv_id, q₁.hom_inv_id, id_tensorHom_id, Category.comp_id]

/-- The pair of variables of the multiplication. -/
theorem braid_pair_aux {Z V W M N A' B' A B a b : E} {h : Z ⟶ V} {σ : V ⟶ W} {mc : Z ⟶ M}
    {hm : M ⟶ N} {κ : N ⟶ W} {pair : W ⟶ A ⊗ B} {pair' : N ⟶ A' ⊗ B'} {ka : A' ⟶ A}
    {kb : B' ⟶ B} {sa : A ⟶ a} {sb : B ⟶ b} {μ : M ⟶ A' ⊗ B'} {μ' : Z ⟶ a ⊗ b}
    {ea : A' ⟶ A'} {eb : B' ⟶ B'} {ua : A' ⟶ a} {ub : B' ⟶ b} {mi : M ⟶ Z} {fa : a ⟶ a}
    {fb : b ⟶ b} (h₁ : h ≫ σ = mc ≫ hm ≫ κ) (h₂ : κ ≫ pair = pair' ≫ (ka ⊗ₘ kb))
    (h₃ : hm ≫ pair' = μ ≫ (ea ⊗ₘ eb)) (ha : ka ≫ sa = ua) (hb : kb ≫ sb = ub)
    (hμ : mi ≫ μ' = μ ≫ (ua ⊗ₘ ub)) (hmi : mc ≫ mi = 𝟙 Z) (hfa : ua ≫ fa = ea ≫ ua)
    (hfb : ub ≫ fb = eb ≫ ub) :
    h ≫ (σ ≫ pair) ≫ (sa ⊗ₘ sb) = μ' ≫ (fa ⊗ₘ fb) := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, tensorHom_comp_tensorHom, ha, hb,
    reassoc_of% h₃, tensorHom_comp_tensorHom, ← hfa, ← hfb, ← tensorHom_comp_tensorHom,
    ← reassoc_of% hμ, reassoc_of% hmi]

/-- Two pairs that the cell of the braiding relates. -/
theorem swap_cell_aux [BraidedCategory E] {Z Z' U B₀ B₁ a b : E} (h : Z ⟶ U) [IsIso h] {P : U ⟶ a ⊗ b}
    {μ : Z ⟶ a ⊗ b} {ea ra : a ⟶ a} {eb rb : b ⟶ b} {hR : Z' ⟶ U} {k : Z ⟶ Z'}
    {C : Z' ⟶ b ⊗ a} {sR : U ⟶ B₀ ⊗ B₁} {q₀ : b ≅ B₀} {q₁ : a ≅ B₁} {n₀ : B₀ ≅ b}
    {n₁ : B₁ ≅ a} (h₁ : h ≫ P = μ ≫ (ea ⊗ₘ eb)) (h₂ : hR ≫ sR = C ≫ (q₀.hom ⊗ₘ q₁.hom))
    (h₃ : k ≫ hR = h) (h₄ : μ ≫ (β_ a b).hom = k ≫ C) (ha : ea ≫ ra = 𝟙 a)
    (hb : eb ≫ rb = 𝟙 b) :
    P ≫ (ra ⊗ₘ rb) ≫ (β_ a b).hom =
      (sR ≫ (n₀.hom ⊗ₘ n₁.hom)) ≫ ((q₀ ≪≫ n₀).inv ⊗ₘ (q₁ ≪≫ n₁).inv) := by
  rw [← cancel_epi h, reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, ha, hb, id_tensorHom_id,
    Category.id_comp, h₄, ← h₃]
  simp only [Category.assoc, Iso.trans_inv, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₂, tensorHom_comp_tensorHom, q₀.hom_inv_id, q₁.hom_inv_id, id_tensorHom_id,
    Category.comp_id]

end FactorizationHomology.Bridge.CellAlgebra

end
