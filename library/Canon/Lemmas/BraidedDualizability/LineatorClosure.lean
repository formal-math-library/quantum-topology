/-
Objects at which a natural lineator is coherent, and their closure under the tensor product.
-/
import Canon.TensorCat.Bimodule

/-!
# Where a lineator is coherent

Let `F : M ⥤ N` be a functor between left modules over `E` with natural isomorphisms
`F (e ⊙ₗ x) ≅ e ⊙ₗ F x`. The pairs `(e, e')` at which these respect the associators obey the
cocycle rules, and the objects at which they commute with given right lineators are closed under
the tensor product. So it is enough to check both properties on generators.

* `BraidedDualizability.IsCoherentAt`: the respect of the associators at a pair.
* `BraidedDualizability.IsCoherentAt.assoc_right`, `assoc_left`: the cocycle rules.
* `BraidedDualizability.IsMiddleAt`: the commutation with right lineators.
* `BraidedDualizability.IsMiddleAt.tensor`: it is closed under the tensor product.
-/

universe v u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BimoduleCategory)

variable {E M N : Type u} [Category.{v} E] [MonoidalCategory E] [Category.{v} M]
  [MonoidalLeftAction E M] [Category.{v} N] [MonoidalLeftAction E N] (F : M ⥤ N)
  (γ : ∀ (e : E) (x : M), F.obj (e ⊙ₗ x) ≅ e ⊙ₗ F.obj x)

/-- The isomorphisms are natural in the acting object and in the object acted on. -/
def IsNaturalLineator : Prop :=
  (∀ {e e' : E} (f : e ⟶ e') (x : M),
    F.map (f ⊵ₗ x) ≫ (γ e' x).hom = (γ e x).hom ≫ f ⊵ₗ F.obj x) ∧
  ∀ (e : E) {x x' : M} (g : x ⟶ x'),
    F.map (e ⊴ₗ g) ≫ (γ e x').hom = (γ e x).hom ≫ e ⊴ₗ F.map g

/-- The isomorphisms respect the associators at the pair `(e, e')`. -/
def IsCoherentAt (e e' : E) : Prop :=
  ∀ x, (γ (e ⊗ e') x).hom ≫ (αₗ e e' (F.obj x)).hom =
    F.map (αₗ e e' x).hom ≫ (γ e (e' ⊙ₗ x)).hom ≫ e ⊴ₗ (γ e' x).hom

variable {F γ}

/-- The first cocycle rule. -/
theorem IsCoherentAt.assoc_right (hγ : IsNaturalLineator F γ) {a b c : E}
    (h₁ : IsCoherentAt F γ a b) (h₂ : IsCoherentAt F γ (a ⊗ b) c) (h₃ : IsCoherentAt F γ b c) :
    IsCoherentAt F γ a (b ⊗ c) := fun x => by
  rw [← cancel_mono (a ⊴ₗ (αₗ b c (F.obj x)).hom), ← cancel_epi (F.map ((α_ a b c).hom ⊵ₗ x))]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp, h₃, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% (hγ.1 (α_ a b c).hom x)]
  rw [MonoidalLeftAction.associator_actionHom, reassoc_of% (h₂ x)]
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [reassoc_of% (h₁ (c ⊙ₗ x)), ← reassoc_of% (hγ.2 a (αₗ b c x).hom), ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc,
    MonoidalLeftAction.associator_actionHom]

/-- The second cocycle rule. -/
theorem IsCoherentAt.assoc_left (hγ : IsNaturalLineator F γ) {a b c : E}
    (h₁ : IsCoherentAt F γ a b) (h₂ : IsCoherentAt F γ b c) (h₃ : IsCoherentAt F γ a (b ⊗ c)) :
    IsCoherentAt F γ (a ⊗ b) c := fun x => by
  rw [← cancel_mono (αₗ a b (c ⊙ₗ F.obj x)).hom]
  simp only [Category.assoc]
  rw [← MonoidalLeftAction.associator_actionHom, ← reassoc_of% (hγ.1 (α_ a b c).hom x),
    reassoc_of% (h₃ x), ← MonoidalLeftAction.actionHomRight_comp, h₂]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.tensor_actionHomRight,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (h₁ (c ⊙ₗ x)), ← reassoc_of% (hγ.2 a (αₗ b c x).hom), ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc,
    MonoidalLeftAction.associator_actionHom]

/-- Coherence only depends on the isomorphism classes of the two objects. -/
theorem IsCoherentAt.of_iso (hγ : IsNaturalLineator F γ) {a a' b b' : E} (f : a ≅ a')
    (g : b ≅ b') (h : IsCoherentAt F γ a b) : IsCoherentAt F γ a' b' := fun x => by
  rw [← cancel_epi (F.map ((f.hom ⊗ₘ g.hom) ⊵ₗ x)), reassoc_of% (hγ.1 (f.hom ⊗ₘ g.hom) x)]
  have n := MonoidalLeftAction.actionAssocIso_hom_naturality f.hom g.hom (𝟙 x)
  have n' := MonoidalLeftAction.actionAssocIso_hom_naturality f.hom g.hom (𝟙 (F.obj x))
  simp only [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHomRight_id,
    Category.comp_id] at n n'
  rw [n', reassoc_of% (h x), ← F.map_comp_assoc, n]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hγ.2 a' (g.hom ⊵ₗ x)), reassoc_of% (hγ.1 f.hom (b ⊙ₗ x)),
    ← MonoidalLeftAction.actionHomRight_comp, hγ.1, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.action_exchange_assoc]

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [MonoidalRightAction D M]
  [BimoduleCategory E D M] [MonoidalRightAction D N] [BimoduleCategory E D N]
  (σ : ∀ (x : M) (d : D), F.obj (x ⊙ᵣ d) ≅ F.obj x ⊙ᵣ d)

/-- The isomorphisms at `e` commute with the right lineators `σ`. -/
def IsMiddleAt (e : E) : Prop :=
  ∀ x d, (σ (e ⊙ₗ x) d).hom ≫ (γ e x).hom ⊵ᵣ d ≫
      (BimoduleCategory.middleAssocIso e (F.obj x) d).hom =
    F.map (BimoduleCategory.middleAssocIso e x d).hom ≫ (γ e (x ⊙ᵣ d)).hom ≫
      e ⊴ₗ (σ x d).hom

/-- The commutation with right lineators is closed under coherent tensor products. -/
theorem IsMiddleAt.tensor (hγ : IsNaturalLineator F γ)
    (σl : ∀ {x x' : M} (g : x ⟶ x') (d : D),
      F.map (g ⊵ᵣ d) ≫ (σ x' d).hom = (σ x d).hom ≫ F.map g ⊵ᵣ d)
    {a b : E} (h : IsCoherentAt F γ a b) (ha : IsMiddleAt (γ := γ) σ a)
    (hb : IsMiddleAt (γ := γ) σ b) : IsMiddleAt (γ := γ) σ (a ⊗ b) := fun x d => by
  rw [← cancel_mono (αₗ a b (F.obj x ⊙ᵣ d)).hom]
  simp only [Category.assoc]
  have hm := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (γ b x).hom (𝟙 d)
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at hm
  rw [← BimoduleCategory.pentagon_left a b (F.obj x) d,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, h]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hm, ← reassoc_of% (σl (αₗ a b x).hom d), reassoc_of% (ha (b ⊙ₗ x) d),
    reassoc_of% (h (x ⊙ᵣ d)), ← F.map_comp_assoc, ← F.map_comp_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
    hb x d]
  simp only [MonoidalLeftAction.actionHomRight_comp]
  rw [← reassoc_of% (hγ.2 a (BimoduleCategory.middleAssocIso b x d).hom), ← F.map_comp_assoc]
  simp only [Category.assoc, BimoduleCategory.pentagon_left]

end BraidedDualizability
