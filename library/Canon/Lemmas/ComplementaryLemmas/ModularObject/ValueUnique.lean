/-
The values of a presentation are determined by the values of the generators.
-/
import Canon.Lemmas.ComplementaryLemmas.ModularObject.WordValue

/-!
# Values are determined by the generators

Values of words, of 1-morphisms and of composites of generating 2-morphisms that keep all operations
are determined by the values of the generators.

* `ComplementaryLemmas.Quasistrict.obj_unique`, `map₁_unique`, `map₂_unique`: the three steps.
-/

universe w v u u'

open CategoryTheory Bicategory QuasistrictComputad₁
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas.Quasistrict

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The values of words are determined by the values of the letters. -/
theorem obj_unique {α : Type u'} {obj obj' : List α → M} (hnil : obj [] = U.unit)
    (hnil' : obj' [] = U.unit) (hobj : ∀ a b, obj (a ++ b) = S.tensorObj (obj a) (obj b))
    (hobj' : ∀ a b, obj' (a ++ b) = S.tensorObj (obj' a) (obj' b)) (h : ∀ x, obj [x] = obj' [x]) :
    ∀ a, obj a = obj' a
  | [] => hnil.trans hnil'.symm
  | x :: a => (hobj [x] a).trans <|
      (congrArg₂ S.tensorObj (h x) (obj_unique hnil hnil' hobj hobj' h a)).trans (hobj' [x] a).symm

variable {G : QuasistrictComputad₁.{u'}} {obj : List G.gen₀ → M}
  {map₁ map₁' : ∀ {a b : List G.gen₀}, G.Hom₁ a b → (obj a ⟶ obj b)}

/-- The values of 1-morphisms are determined by the values of the generators. -/
theorem map₁_unique {π : Pentagonator S} {hπ : π.Associahedron} {ν : TwoUnitors U}
    {Sm : SymmetricMonoidalBicategory S π hπ U ν}
    (hid : ∀ a, map₁ (Quot.mk _ (.nil (WordPerm.id a))) = 𝟙 (obj a))
    (hcomp : ∀ {a b c} (f : G.Hom₁ a b) (g : G.Hom₁ b c), map₁ (f.comp g) = map₁ f ≫ map₁ g)
    (htensor : ∀ (w) {a b} (p : G.Path a b),
      map₁ (Quot.mk _ (p.tensorLeft w)) ≍ S.tensorHom (𝟙 (obj w)) (map₁ (Quot.mk _ p)))
    (hbraid : ∀ a b,
      map₁ (Quot.mk _ (.nil (WordPerm.braid a b))) ≍ Sm.braiding.bApp (obj a) (obj b))
    (hid' : ∀ a, map₁' (Quot.mk _ (.nil (WordPerm.id a))) = 𝟙 (obj a))
    (hcomp' : ∀ {a b c} (f : G.Hom₁ a b) (g : G.Hom₁ b c), map₁' (f.comp g) = map₁' f ≫ map₁' g)
    (htensor' : ∀ (w) {a b} (p : G.Path a b),
      map₁' (Quot.mk _ (p.tensorLeft w)) ≍ S.tensorHom (𝟙 (obj w)) (map₁' (Quot.mk _ p)))
    (hbraid' : ∀ a b,
      map₁' (Quot.mk _ (.nil (WordPerm.braid a b))) ≍ Sm.braiding.bApp (obj a) (obj b))
    (h : ∀ {s t} (f : G.gen₁ s t), map₁ (Quot.mk _ (single f)) = map₁' (Quot.mk _ (single f)))
    {a b : List G.gen₀} (f : G.Hom₁ a b) : map₁ f = map₁' f := by
  obtain ⟨p, rfl⟩ := f.exists_rep
  have key {a b : List G.gen₀} (σ : WordPerm a b) :
      map₁ (Quot.mk _ (.nil σ)) = map₁' (Quot.mk _ (.nil σ)) := by
    refine wordPerm_induction (motive := fun σ =>
      map₁ (Quot.mk _ (.nil σ)) = map₁' (Quot.mk _ (.nil σ))) (fun a => (hid a).trans (hid' a).symm)
      (fun a b => eq_of_heq ((hbraid a b).trans (hbraid' a b).symm)) (fun σ τ hσ hτ => ?_)
      (fun w _ _ σ hσ => ?_) σ
    · exact (hcomp (Quot.mk _ (.nil σ)) (Quot.mk _ (.nil τ))).trans ((congrArg₂ (· ≫ ·) hσ hτ).trans
        (hcomp' (Quot.mk _ (.nil σ)) (Quot.mk _ (.nil τ))).symm)
    · exact eq_of_heq ((htensor w (.nil σ)).trans ((heq_of_eq (congrArg _ hσ)).trans
        (htensor' w (.nil σ)).symm))
  induction p with
  | nil σ => exact key σ
  | @cons a b w s t α f p ih =>
    have h₁ := eq_of_heq ((value_generator htensor w f).trans
      ((heq_of_eq (congrArg _ (h f))).trans (value_generator htensor' w f).symm))
    rw [cons_eq_comp]
    exact (hcomp _ (Quot.mk _ p)).trans ((congrArg₂ (· ≫ ·) ((hcomp (Quot.mk _ (.nil α)) _).trans
      ((congrArg₂ (· ≫ ·) (key α) h₁).trans (hcomp' (Quot.mk _ (.nil α)) _).symm)) ih).trans
        (hcomp' _ (Quot.mk _ p)).symm)

/-- The values of composites of generating 2-morphisms are determined by the values of generators
and interchangers. -/
theorem map₂_unique {P : QuasistrictComputad₂.{u'}} {obj : List P.gen₀ → M}
    {map₁ : ∀ {a b : List P.gen₀}, P.Hom₁ a b → (obj a ⟶ obj b)}
    {map₂ map₂' : ∀ {a b : List P.gen₀} {f g : P.Hom₁ a b}, P.Cell₂ f g → (map₁ f ⟶ map₁ g)}
    (hid : ∀ {a b} (f : P.Hom₁ a b), map₂ (.id f) = 𝟙 _)
    (hcomp : ∀ {a b} {f g k : P.Hom₁ a b} (η : P.Cell₂ f g) (θ : P.Cell₂ g k),
      map₂ (.vcomp η θ) = map₂ η ≫ map₂ θ)
    (hleft : ∀ {a b c} (f : P.Hom₁ a b) {g k : P.Hom₁ b c} (η : P.Cell₂ g k),
      map₂ (.whiskerLeft f η) ≍ map₁ f ◁ map₂ η)
    (hright : ∀ {a b c} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) (k : P.Hom₁ b c),
      map₂ (.whiskerRight η k) ≍ map₂ η ▷ map₁ k)
    (hid' : ∀ {a b} (f : P.Hom₁ a b), map₂' (.id f) = 𝟙 _)
    (hcomp' : ∀ {a b} {f g k : P.Hom₁ a b} (η : P.Cell₂ f g) (θ : P.Cell₂ g k),
      map₂' (.vcomp η θ) = map₂' η ≫ map₂' θ)
    (hleft' : ∀ {a b c} (f : P.Hom₁ a b) {g k : P.Hom₁ b c} (η : P.Cell₂ g k),
      map₂' (.whiskerLeft f η) ≍ map₁ f ◁ map₂' η)
    (hright' : ∀ {a b c} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) (k : P.Hom₁ b c),
      map₂' (.whiskerRight η k) ≍ map₂' η ▷ map₁ k)
    (hinterchanger : ∀ (w) {a a' b b'} (f : P.gen₁ a a') (g : P.gen₁ b b'),
      map₂ (.interchanger w f g) = map₂' (.interchanger w f g))
    (hgen : ∀ (w) {a b} {p q : P.Path a b} (σ : P.gen₂ p q), map₂ (.gen w σ) = map₂' (.gen w σ))
    {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) : map₂ η = map₂' η := by
  induction η with
  | id f => exact (hid f).trans (hid' f).symm
  | vcomp η θ ih ih' => rw [hcomp, hcomp', ih, ih']
  | whiskerLeft f η ih => exact eq_of_heq ((hleft f η).trans (ih ▸ (hleft' f η).symm))
  | whiskerRight η k ih => exact eq_of_heq ((hright η k).trans (ih ▸ (hright' η k).symm))
  | interchanger w f g => exact hinterchanger w f g
  | gen w σ => exact hgen w σ

end ComplementaryLemmas.Quasistrict
