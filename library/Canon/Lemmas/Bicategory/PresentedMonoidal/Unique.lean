/-
Monoidal functors out of a presented monoidal category are determined by the generators.
-/
import Canon.Lemmas.Bicategory.PresentedEnd
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal transformations on a presented monoidal category

Let `F` and `F'` be `k`-linear monoidal functors on the endomorphisms of the only object of a
2-category given by generators and relations. Arrows between their values at the letters extend in
exactly one way to a monoidal transformation, if they commute with the generators.

## Main results

* `PresentedBicategory.extendArrow`: the extension to all words.
* `PresentedBicategory.existsUnique_isMonoidal`: it is the only monoidal transformation.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor.Monoidal

universe v v' u u'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F F' : C ⥤ D) [F.Monoidal] [F'.Monoidal]

/-- Arrows between the values of two monoidal functors at a product with the unit. -/
theorem map_rightUnitor_comp {X : C} (t : F.obj X ⟶ F'.obj X) :
    F.map (ρ_ X).hom ≫ t =
      (δ F X (𝟙_ C) ≫ (t ⊗ₘ (η F ≫ ε F')) ≫ μ F' X (𝟙_ C)) ≫ F'.map (ρ_ X).hom := by
  have h : (ρ_ (F'.obj X)).hom = F'.obj X ◁ ε F' ≫ μ F' X (𝟙_ C) ≫ F'.map (ρ_ X).hom :=
    Functor.LaxMonoidal.right_unitality F' X
  have h' : F.map (ρ_ X).hom = δ F X (𝟙_ C) ≫ F.obj X ◁ η F ≫ (ρ_ (F.obj X)).hom := by
    simp
  rw [h', MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← h, ← rightUnitor_naturality, ← whisker_exchange_assoc]

/-- Arrows between the values of two monoidal functors at a product with the unit. -/
theorem map_leftUnitor_comp {X : C} (t : F.obj X ⟶ F'.obj X) :
    F.map (λ_ X).hom ≫ t =
      (δ F (𝟙_ C) X ≫ ((η F ≫ ε F') ⊗ₘ t) ≫ μ F' (𝟙_ C) X) ≫ F'.map (λ_ X).hom := by
  have h : (λ_ (F'.obj X)).hom = ε F' ▷ F'.obj X ≫ μ F' (𝟙_ C) X ≫ F'.map (λ_ X).hom :=
    Functor.LaxMonoidal.left_unitality F' X
  have h' : F.map (λ_ X).hom = δ F (𝟙_ C) X ≫ η F ▷ F.obj X ≫ (λ_ (F.obj X)).hom := by
    simp
  rw [h', MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← h, ← leftUnitor_naturality, ← whisker_exchange_assoc]

/-- Arrows between the values of two monoidal functors at a product of three objects. -/
theorem map_associator_comp {X Y Z : C} (s : F.obj X ⟶ F'.obj X) (t : F.obj Y ⟶ F'.obj Y)
    (r : F.obj Z ⟶ F'.obj Z) :
    (δ F (X ⊗ Y) Z ≫ ((δ F X Y ≫ (s ⊗ₘ t) ≫ μ F' X Y) ⊗ₘ r) ≫ μ F' (X ⊗ Y) Z) ≫
        F'.map (α_ X Y Z).hom =
      F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) ≫
        (s ⊗ₘ (δ F Y Z ≫ (t ⊗ₘ r) ≫ μ F' Y Z)) ≫ μ F' X (Y ⊗ Z) := by
  have h₁ : ((δ F X Y ≫ (s ⊗ₘ t) ≫ μ F' X Y) ⊗ₘ r) =
      δ F X Y ▷ F.obj Z ≫ ((s ⊗ₘ t) ⊗ₘ r) ≫ μ F' X Y ▷ F'.obj Z := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h₂ : (s ⊗ₘ (δ F Y Z ≫ (t ⊗ₘ r) ≫ μ F' Y Z)) =
      F.obj X ◁ δ F Y Z ≫ (s ⊗ₘ (t ⊗ₘ r)) ≫ F'.obj X ◁ μ F' Y Z := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h₃ := Functor.OplaxMonoidal.associativity F X Y Z
  have h₄ := Functor.LaxMonoidal.associativity F' X Y Z
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [h₄, ← reassoc_of% h₃, ← associator_naturality_assoc]

end CategoryTheory.Functor.Monoidal

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄ v w

variable {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k] {act : L → Unit → Unit}
  {reg : G → Unit} {dom cod : G → List L} {R : Unit → List L → List L → Set (PreCell k L G)}
  {a : PresentedBicategory k act reg dom cod R}

/-- The object of a word, if there is only one object of the 2-category. -/
def ofWord (a : PresentedBicategory k act reg dom cod R) (w : List L) : EndMonoidal a :=
  homMk w rfl

/-- A generator as an arrow between the objects of its words. -/
def ofGen (a : PresentedBicategory k act reg dom cod R) (g : G) :
    ofWord a (dom g) ⟶ ofWord a (cod g) :=
  cell (ofWord a (dom g)) (ofWord a (cod g)) (FreeAlgebra.ι k ([], g, []))
    (ι_mem_cells ⟨rfl, rfl, by simp [ofWord], by simp [ofWord, isDiag_nil_iff]⟩)

variable {D : Type v} [Category.{w} D] [MonoidalCategory D]
  {F F' : EndMonoidal a ⥤ D} [F.Monoidal] [F'.Monoidal]
  (e : ∀ l, F.obj (ofWord a [l]) ⟶ F'.obj (ofWord a [l]))

/-- Arrows between the values at the letters extend to all words. -/
def extendWord : ∀ w, F.obj (ofWord a w) ⟶ F'.obj (ofWord a w)
  | [] => η F ≫ ε F'
  | l :: w => δ F (ofWord a w) (ofWord a [l]) ≫ (extendWord w ⊗ₘ e l) ≫
      μ F' (ofWord a w) (ofWord a [l])

/-- Arrows between the values at the letters extend to all objects. -/
def extendArrow (f : EndMonoidal a) : F.obj f ⟶ F'.obj f := extendWord e f.1

/-- The extension at the unit. -/
theorem extendArrow_unit : extendArrow e (𝟙_ (EndMonoidal a)) = η F ≫ ε F' := rfl

/-- The extension at a product with a letter. -/
theorem extendArrow_tensor_letter (f : EndMonoidal a) (l : L) :
    extendArrow e (f ⊗ ofWord a [l]) = δ F f (ofWord a [l]) ≫ (extendArrow e f ⊗ₘ e l) ≫
      μ F' f (ofWord a [l]) := rfl

/-- The extension at a letter. -/
theorem extendArrow_letter (l : L) : extendArrow e (ofWord a [l]) = e l := by
  have h := Functor.Monoidal.map_leftUnitor_comp F F' (e l)
  have h₁ : F.map (λ_ (ofWord a [l])).hom = 𝟙 _ := eqToHom_map F (id_comp' (ofWord a [l]))
  have h₂ : F'.map (λ_ (ofWord a [l])).hom = 𝟙 _ := eqToHom_map F' (id_comp' (ofWord a [l]))
  rw [h₁, h₂] at h
  exact ((Category.id_comp _).symm.trans (h.trans (Category.comp_id _))).symm

omit [MonoidalCategory D] [F.Monoidal] [F'.Monoidal] in
/-- Every object is a product of letters. -/
theorem endMonoidal_induction {P : EndMonoidal a → Prop} (h₀ : P (𝟙_ (EndMonoidal a)))
    (h₁ : ∀ f l, P f → P (f ⊗ ofWord a [l])) (f : EndMonoidal a) : P f := by
  obtain ⟨w, hw⟩ := f
  induction w with
  | nil => exact h₀
  | cons l w ih => exact h₁ ⟨w, rfl⟩ l (ih rfl)

/-- A family of arrows is natural for equalities of objects. -/
theorem extendArrow_eqToHom {f g : EndMonoidal a} (h : f = g) :
    F.map (eqToHom h) ≫ extendArrow e g = extendArrow e f ≫ F'.map (eqToHom h) := by
  subst h
  simp

/-- The extension is multiplicative. -/
theorem extendArrow_tensor (f g : EndMonoidal a) : extendArrow e (f ⊗ g) =
    δ F f g ≫ (extendArrow e f ⊗ₘ extendArrow e g) ≫ μ F' f g := by
  induction g using endMonoidal_induction with
  | h₀ =>
    have h : F.map (ρ_ f).hom ≫ extendArrow e f =
        extendArrow e (f ⊗ 𝟙_ (EndMonoidal a)) ≫ F'.map (ρ_ f).hom :=
      extendArrow_eqToHom e (comp_id' f)
    rw [← cancel_mono (F'.map (ρ_ f).hom), ← h, extendArrow_unit]
    exact Functor.Monoidal.map_rightUnitor_comp F F' _
  | h₁ g l ih =>
    have h : F.map (α_ f g (ofWord a [l])).hom ≫ extendArrow e (f ⊗ g ⊗ ofWord a [l]) =
        extendArrow e ((f ⊗ g) ⊗ ofWord a [l]) ≫ F'.map (α_ f g (ofWord a [l])).hom :=
      extendArrow_eqToHom e (comp_assoc' f g (ofWord a [l]))
    rw [← cancel_epi (F.map (α_ f g (ofWord a [l])).hom), h, extendArrow_tensor_letter,
      extendArrow_tensor_letter, ih]
    exact Functor.Monoidal.map_associator_comp F F' _ _ _

/-- The extension is natural for an arrow beside an object. -/
theorem extendArrow_whiskerRight {f g : EndMonoidal a} {t : f ⟶ g}
    (ht : F.map t ≫ extendArrow e g = extendArrow e f ≫ F'.map t) (h : EndMonoidal a) :
    F.map (t ▷ h) ≫ extendArrow e (g ⊗ h) = extendArrow e (f ⊗ h) ≫ F'.map (t ▷ h) := by
  rw [extendArrow_tensor, extendArrow_tensor, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerRight]
  have h₁ : F.map t ▷ F.obj h ≫ (extendArrow e g ⊗ₘ extendArrow e h) =
      (extendArrow e f ⊗ₘ extendArrow e h) ≫ F'.map t ▷ F'.obj h := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ht]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← Category.assoc (F.map t ▷ F.obj h), h₁, Category.assoc]

/-- The extension is natural for an arrow beside an object. -/
theorem extendArrow_whiskerLeft {f g : EndMonoidal a} {t : f ⟶ g}
    (ht : F.map t ≫ extendArrow e g = extendArrow e f ≫ F'.map t) (h : EndMonoidal a) :
    F.map (h ◁ t) ≫ extendArrow e (h ⊗ g) = extendArrow e (h ⊗ f) ≫ F'.map (h ◁ t) := by
  rw [extendArrow_tensor, extendArrow_tensor, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerLeft]
  have h₁ : F.obj h ◁ F.map t ≫ (extendArrow e h ⊗ₘ extendArrow e g) =
      (extendArrow e h ⊗ₘ extendArrow e f) ≫ F'.obj h ◁ F'.map t := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ht]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← Category.assoc (F.obj h ◁ F.map t), h₁, Category.assoc]

/-- A layer is a generator between two words. -/
theorem cell_layer (f g : EndMonoidal a) (u v : List L) (γ : G)
    (hf : f = (ofWord a v ⊗ ofWord a (dom γ)) ⊗ ofWord a u)
    (hg : (ofWord a v ⊗ ofWord a (cod γ)) ⊗ ofWord a u = g)
    (hm : FreeAlgebra.ι k (u, γ, v) ∈ cells k act reg dom cod a.as f.1 g.1) :
    cell f g (FreeAlgebra.ι k (u, γ, v)) hm =
      eqToHom hf ≫ (ofWord a v ◁ ofGen a γ) ▷ ofWord a u ≫ eqToHom hg := by
  subst hf hg
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine cell_congr ?_
  simp [ofWord]

/-- The extension is natural on a diagram if it is natural on the generators. -/
theorem extendArrow_diagram
    (he : ∀ γ, F.map (ofGen a γ) ≫ extendArrow e (ofWord a (cod γ)) =
      extendArrow e (ofWord a (dom γ)) ≫ F'.map (ofGen a γ)) {g : EndMonoidal a}
    (d : List (Layer L G)) (f : EndMonoidal a) (hd : IsDiag act reg dom cod a.as f.1 g.1 d) :
    F.map (cell f g _ (prod_mem_cells hd)) ≫ extendArrow e g =
      extendArrow e f ≫ F'.map (cell f g _ (prod_mem_cells hd)) := by
  induction d generalizing f with
  | nil =>
    have h : f = g := Subtype.ext hd
    have h' : cell f g _ (prod_mem_cells (k := k) hd) = eqToHom h := (eqToHom_eq_cell h).symm
    rw [h', extendArrow_eqToHom]
  | cons l d ih =>
    obtain ⟨u, γ, v⟩ := l
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hd
    have hl : IsDiag act reg dom cod a.as f.1 (u ++ cod γ ++ v) [(u, γ, v)] := ⟨h₁, h₂, h₃, rfl⟩
    have h : cell f g _ (prod_mem_cells (k := k) (d := (u, γ, v) :: d) ⟨h₁, h₂, h₃, h₄⟩) =
        cell f (ofWord a (u ++ cod γ ++ v)) _ (ι_mem_cells hl) ≫
          cell (ofWord a (u ++ cod γ ++ v)) g _ (prod_mem_cells h₄) := by
      refine cell_congr ?_
      simp
    have hf : f = (ofWord a v ⊗ ofWord a (dom γ)) ⊗ ofWord a u :=
      Subtype.ext (h₃.trans (List.append_assoc _ _ _))
    have hg : (ofWord a v ⊗ ofWord a (cod γ)) ⊗ ofWord a u = ofWord a (u ++ cod γ ++ v) :=
      Subtype.ext (List.append_assoc _ _ _).symm
    have h' := extendArrow_whiskerRight e (extendArrow_whiskerLeft e (he γ) (ofWord a v))
      (ofWord a u)
    have e₁ := extendArrow_eqToHom e hf
    have e₂ := extendArrow_eqToHom e hg
    have h₅ : F.map (cell f (ofWord a (u ++ cod γ ++ v)) _ (ι_mem_cells hl)) ≫
          extendArrow e (ofWord a (u ++ cod γ ++ v)) =
        extendArrow e f ≫ F'.map (cell f (ofWord a (u ++ cod γ ++ v)) _ (ι_mem_cells hl)) := by
      rw [cell_layer f _ u v γ hf hg, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp, Category.assoc, Category.assoc, e₂, ← Category.assoc (F.map (_ ▷ _)), h',
        Category.assoc, ← Category.assoc (F.map (eqToHom hf)), e₁, Category.assoc]
    rw [h, Functor.map_comp, Functor.map_comp, Category.assoc, ih (ofWord a (u ++ cod γ ++ v)) h₄,
      ← Category.assoc, h₅, Category.assoc]

variable [Preadditive D] [Linear k D] [F.Additive] [F'.Additive] [F.Linear k] [F'.Linear k]

/-- The extension is natural if it is natural on the generators. -/
theorem extendArrow_natural
    (he : ∀ γ, F.map (ofGen a γ) ≫ extendArrow e (ofWord a (cod γ)) =
      extendArrow e (ofWord a (dom γ)) ≫ F'.map (ofGen a γ)) {f g : EndMonoidal a} (t : f ⟶ g) :
    F.map t ≫ extendArrow e g = extendArrow e f ≫ F'.map t := by
  obtain ⟨m, hm, rfl⟩ := exists_cell t
  induction hm using Submodule.span_induction with
  | zero =>
    have h (E : EndMonoidal a ⥤ D) [E.Additive] : E.map (cell f g 0 (zero_mem _)) = 0 :=
      (congrArg E.map (cell_zero f g)).trans (E.map_zero f g)
    rw [h F, h F', Limits.zero_comp, Limits.comp_zero]
  | add m m' h₁ h₂ ih ih' =>
    have h (E : EndMonoidal a ⥤ D) [E.Additive] : E.map (cell f g (m + m') (add_mem h₁ h₂)) =
        E.map (cell f g m h₁) + E.map (cell f g m' h₂) :=
      (congrArg E.map (cell_add h₁ h₂)).trans E.map_add
    rw [h F, h F', Preadditive.add_comp, Preadditive.comp_add, ih, ih']
  | smul c m h₁ ih =>
    have h (E : EndMonoidal a ⥤ D) [E.Additive] [E.Linear k] :
        E.map (cell f g (c • m) (Submodule.smul_mem _ c h₁)) = c • E.map (cell f g m h₁) :=
      (congrArg E.map (cell_smul c h₁)).trans (E.map_smul c _)
    rw [h F, h F', Linear.smul_comp, Linear.comp_smul, ih]
  | mem m h =>
    obtain ⟨d, hd, rfl⟩ := h
    exact extendArrow_diagram e he d f hd

/-- **Monoidal transformations are given by their values at the letters**, which have to commute
with the generators. -/
theorem existsUnique_isMonoidal
    (he : ∀ γ, F.map (ofGen a γ) ≫ extendArrow e (ofWord a (cod γ)) =
      extendArrow e (ofWord a (dom γ)) ≫ F'.map (ofGen a γ)) :
    ∃! τ : F ⟶ F', NatTrans.IsMonoidal τ ∧ ∀ l, τ.app (ofWord a [l]) = e l := by
  refine ⟨{ app := extendArrow e, naturality := fun _ _ t => extendArrow_natural e he t },
    ⟨⟨?_, fun f g => ?_⟩, fun l => ?_⟩, fun τ ⟨hτ, hl⟩ => ?_⟩
  · change ε F ≫ η F ≫ ε F' = ε F'
    rw [Functor.Monoidal.ε_η_assoc]
  · change μ F f g ≫ extendArrow e (f ⊗ g) = _
    rw [extendArrow_tensor, Functor.Monoidal.μ_δ_assoc]
  · exact extendArrow_letter e l
  · ext f
    change τ.app f = extendArrow e f
    induction f using endMonoidal_induction with
    | h₀ => rw [extendArrow_unit, ← hτ.unit, Functor.Monoidal.η_ε_assoc]
    | h₁ f l ih =>
      rw [extendArrow_tensor_letter, ← ih, ← hl l, ← hτ.tensor, Functor.Monoidal.δ_μ_assoc]

end PresentedBicategory
