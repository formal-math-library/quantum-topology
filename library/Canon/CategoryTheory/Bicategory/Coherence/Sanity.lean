import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.CategoryTheory.Bicategory.Coherence

universe w v u

open CategoryTheory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Bicategory

namespace Bracketing

/-- `((−−)1)(((−−)1)(1−))` has length five and `((((11)1)−)((−−)1))−` has length four. -/
theorem length_test :
    (comp (comp (comp dash dash) one) (comp (comp (comp dash dash) one) (comp one dash))).length
      = 5 ∧
    (comp (comp (comp (comp (comp one one) one) dash) (comp (comp dash dash) one)) dash).length
      = 4 :=
  ⟨rfl, rfl⟩

/-- Non-instance: `(1)(−)` and `(−)` have the same length but are different bracketings. -/
theorem comp_one_dash_ne_dash : comp one dash ≠ dash ∧ (comp one dash).length = dash.length :=
  ⟨by decide, rfl⟩

/-- The standard bracketings of lengths 0–3 are `(1)`, `(−)`, `(−−)`, `((−−)−)`. -/
theorem std_zero_one_two_three :
    std 0 = one ∧ std 1 = dash ∧ std 2 = comp dash dash ∧ std 3 = comp (comp dash dash) dash :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The standard bracketing of length `n` has length `n`. -/
theorem length_std (n : ℕ) : (std n).length = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      show (std (n + 1)).length + 1 = n + 2
      rw [ih (n + 1) (by omega)]

/-- Every elementary move preserves length. -/
theorem ElementaryMove.length_eq {b b' : Bracketing} (m : ElementaryMove b b') :
    b.length = b'.length := by
  cases m <;> (try simp only [length]) <;> omega

/-- There is an identity move on `(−)`, and no elementary move from `(−)` to `(1)`. -/
theorem ElementaryMove.id_dash_and_no_dash_one :
    Nonempty (ElementaryMove dash dash) ∧ IsEmpty (ElementaryMove dash one) :=
  ⟨⟨.id _⟩, ⟨fun m => by have := m.length_eq; simp [length] at this⟩⟩

/-- Every path preserves length. -/
theorem Path.length_eq {b b' : Bracketing} (p : Path b b') : b.length = b'.length := by
  induction p with
  | ofMove m => exact m.length_eq
  | comp _ _ ih₁ ih₂ => omega
  | par _ _ ih₁ ih₂ => simp only [length]; omega

/-- Agreement with `FreeMonoidalCategory PUnit`: the equivalence sends `(1)`, `(−)`, `(u)(v)` to
`unit`, `of ()`, `tensor`, and both round trips are the identity. -/
theorem equivFreeMonoidalCategory_agree (u v : Bracketing) (X : FreeMonoidalCategory PUnit) :
    equivFreeMonoidalCategory one = .unit ∧
      equivFreeMonoidalCategory dash = .of PUnit.unit ∧
      equivFreeMonoidalCategory (comp u v) =
        .tensor (equivFreeMonoidalCategory u) (equivFreeMonoidalCategory v) ∧
      equivFreeMonoidalCategory.symm (equivFreeMonoidalCategory u) = u ∧
      equivFreeMonoidalCategory (equivFreeMonoidalCategory.symm X) = X :=
  ⟨rfl, rfl, rfl, Equiv.symm_apply_apply _ _, Equiv.apply_symm_apply _ _⟩

/-- `Path.toFreeHom` sends a move to its generator, `p ∘ p′` to `p′.comp p` and `(p)(q)` to
`tensor`; on `(1)(−) ⇒ (−)` it is the left unitor `l_hom`. -/
theorem Path.toFreeHom_agree {b b' b'' c c' : Bracketing} (p : Path b' b'') (p' : Path b b')
    (q : Path c c') :
    (Path.ofMove (.leftUnitor dash)).toFreeHom = .l_hom (.of PUnit.unit) ∧
      (Path.comp p p').toFreeHom = p'.toFreeHom.comp p.toFreeHom ∧
      (Path.par p q).toFreeHom = p.toFreeHom.tensor q.toFreeHom :=
  ⟨rfl, rfl, rfl⟩

/-- Rule (3): `(id)(λ)` is a path from `(−)(1−)` to `(−)(−)`; no path goes from `(−)` to `(1)`. -/
theorem Path.par_and_no_dash_one :
    Nonempty (Path (Bracketing.comp dash (Bracketing.comp one dash)) (Bracketing.comp dash dash)) ∧
      IsEmpty (Path dash one) :=
  ⟨⟨.par (.ofMove (.id dash)) (.ofMove (.leftUnitor dash))⟩,
    ⟨fun p => by have := p.length_eq; simp [length] at this⟩⟩

variable {A : Type u} [Bicategory.{w, v} A]

/-- The one-letter word `(f)`. -/
def word1 {a b : A} (f : a ⟶ b) : ComposableWord A 1 where
  obj i := match i with
    | ⟨0, _⟩ => a
    | ⟨_ + 1, _⟩ => b
  hom i hi := match i, hi with
    | 0, _ => f
    | _ + 1, hi => absurd hi (by omega)

/-- The three-letter word `(f, g, h)`. -/
def word3 {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : ComposableWord A 3 where
  obj i := match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨_ + 3, _⟩ => d
  hom i hi := match i, hi with
    | 0, _ => f
    | 1, _ => g
    | 2, _ => h
    | _ + 3, hi => absurd hi (by omega)

/-- `(−)(f) = f` and `((1)(−))(f) = 𝟙 a ≫ f`: ones become identities, dashes letters. -/
theorem eval_word1 {a b : A} (f : a ⟶ b) :
    dash.eval (word1 f) rfl = f ∧ (comp one dash).eval (word1 f) rfl = 𝟙 a ≫ f :=
  ⟨rfl, rfl⟩

/-- `(−(−−))(f, g, h) = f ≫ (g ≫ h)` and `((−−)−)(f, g, h) = (f ≫ g) ≫ h`. -/
theorem eval_word3 {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (comp dash (comp dash dash)).eval (word3 f g h) rfl = f ≫ g ≫ h ∧
      (comp (comp dash dash) dash).eval (word3 f g h) rfl = (f ≫ g) ≫ h :=
  ⟨rfl, rfl⟩

/-- Degenerate case `n = 0`: `(1)` evaluates to the identity on the empty word. -/
theorem one_eval_empty (w : ComposableWord A 0) :
    one.eval w rfl = 𝟙 (w.obj ⟨0, by omega⟩) :=
  rfl

/-- `(std n)(w)` agrees with st(A)'s standard evaluation of the word `w` as a `Quiver.Path`. -/
theorem std_eval_eq_stdEval {n : ℕ} (w : ComposableWord A n) :
    (std n).eval w (length_std n) = Strictification.stdEval w.toPath := by
  suffices H : ∀ m (hm : m ≤ n), evalAt w (std m) 0 m (by rw [length_std]; omega) hm =
      Strictification.stdEval (w.toPathAt m hm) from H n le_rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m with
    | 0 => intro _; rfl
    | 1 => intro _; rfl
    | m + 2 =>
      intro hm
      have e : 0 + (std (m + 1)).length = m + 1 := by rw [length_std]; omega
      have cut : ∀ (k : ℕ) (hk : k = m + 1) (h₁ : 0 + (std (m + 1)).length = k)
          (h₂ : k + dash.length = m + 2),
          evalAt w (std (m + 1)) 0 k h₁ (by omega) ≫ evalAt w dash k (m + 2) h₂ hm =
            evalAt w (std (m + 1)) 0 (m + 1) (h₁.trans hk) (by omega) ≫
              evalAt w dash (m + 1) (m + 2) rfl hm := by
        intro k hk _ _; subst hk; rfl
      refine (cut _ e rfl _).trans ?_
      rw [ih (m + 1) (by omega) (by omega)]
      rfl

/-- `s(f, g, h)` of the rebracketing move `((−−)−) ⇒ (−(−−))` is the associator `α_{f,g,h}`. -/
theorem Path.eval_associator {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Path.ofMove (.associator dash dash dash)).eval (word3 f g h) rfl rfl = (α_ f g h).hom := by
  show (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) = _
  rw [whiskerLeft_id, Category.comp_id]

/-- A rebracketing followed by its inverse evaluates to the identity 2-morphism. -/
theorem Path.eval_associatorInv_comp_associator {a b c d : A} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    (Path.comp (.ofMove (.associatorInv dash dash dash))
      (.ofMove (.associator dash dash dash))).eval (word3 f g h) rfl rfl = 𝟙 _ := by
  show ((α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h)) ≫ (f ◁ 𝟙 (g ≫ h) ≫ (α_ f g h).inv) = 𝟙 ((f ≫ g) ≫ h)
  simp

/-- Degenerate case: the identity move evaluates to the identity 2-morphism on every word, in
particular on the empty word with `b = (1)`. -/
theorem Path.eval_id {n : ℕ} (w : ComposableWord A n) (b : Bracketing) (h : b.length = n) :
    (Path.ofMove (.id b)).eval w h h = 𝟙 _ :=
  rfl

/-- `s(f)` of the deleting-identities move `(1)(−) ⇒ (−)` is the left unitor `λ_f`. -/
theorem Path.eval_leftUnitor {a b : A} (f : a ⟶ b) :
    (Path.ofMove (.leftUnitor dash)).eval (word1 f) rfl rfl = (λ_ f).hom :=
  rfl

/-- `s(f)` of the deleting-identities move `(−)(1) ⇒ (−)` is the right unitor `ρ_f`. -/
theorem Path.eval_rightUnitor {a b : A} (f : a ⟶ b) :
    (Path.ofMove (.rightUnitor dash)).eval (word1 f) rfl rfl = (ρ_ f).hom :=
  rfl

end Bracketing

namespace Strictification

variable {A : Type u} [Bicategory.{w, v} A]

/-- In `st(A)` the empty word evaluates to `𝟙 a` and a one-letter word `(f)` to `f` itself. -/
theorem stdEval_nil_toPath {a b : A} (f : a ⟶ b) :
    stdEval (Quiver.Path.nil : Quiver.Path a a) = 𝟙 a ∧ stdEval f.toPath = f :=
  ⟨rfl, rfl⟩

/-- `b³_std(f, g, h) = (f ≫ g) ≫ h`: st(A) uses the left-nested standard bracketing. -/
theorem stdEval_three {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    stdEval ((f.toPath.cons g).cons h) = (f ≫ g) ≫ h :=
  rfl

attribute [local instance] freeHomCategory

/-- Horizontal composition in `st(A)` sends a pair of identity 2-morphisms to the identity. -/
theorem hcomp_id_id {a b c : A} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    hcomp (A := A) (a := a) (b := b) (c := c) (p := p) (p' := p) (q := q) (q' := q)
      (𝟙 (stdEval p)) (𝟙 (stdEval q)) = 𝟙 (stdEval (p.comp q)) := by
  change (FreeBicategory.lift (Prefunctor.id A)).map₂ (stdFreeCompIso p q).hom ≫
      (𝟙 (stdEval p) ▷ stdEval q ≫ stdEval p ◁ 𝟙 (stdEval q)) ≫
      (FreeBicategory.lift (Prefunctor.id A)).map₂ (stdFreeCompIso p q).inv =
    𝟙 (stdEval (p.comp q))
  rw [id_whiskerRight, whiskerLeft_id]
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((Category.id_comp _).trans (Category.id_comp _)))).trans
    ((FreeBicategory.lift (Prefunctor.id A)).map₂Iso (stdFreeCompIso p q)).hom_inv_id

/-- Horizontal composition in st(A) is associative up to the `eqToHom` associator. -/
theorem hcomp_assoc_eqToHom {a b c d : A} {f f' : Quiver.Path a b} {g g' : Quiver.Path b c}
    {h h' : Quiver.Path c d} (θ : stdEval f ⟶ stdEval f') (φ : stdEval g ⟶ stdEval g')
    (ψ : stdEval h ⟶ stdEval h') :
    stdHComp (stdHComp θ φ) ψ = eqToHom (congrArg stdEval (f.comp_assoc g h)) ≫
      stdHComp θ (stdHComp φ ψ) ≫ eqToHom (congrArg stdEval (f'.comp_assoc g' h').symm) := by
  have lift_eq : ∀ {a b : FreeBicategory A} {u v : a ⟶ b} (X Y : u ⟶ v),
      (FreeBicategory.lift (𝟭q A)).map₂ X = (FreeBicategory.lift (𝟭q A)).map₂ Y :=
    fun X Y => congrArg _ (Subsingleton.elim X Y)
  have compIso_assoc : ∀ {a b c d : A} (f : Quiver.Path a b) (g : Quiver.Path b c)
      (h : Quiver.Path c d),
      stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h) ≪≫
          α_ (stdEval f) (stdEval g) (stdEval h) =
        eqToIso (congrArg stdEval (f.comp_assoc g h)) ≪≫ stdCompIso f (g.comp h) ≪≫
          whiskerLeftIso (stdEval f) (stdCompIso g h) := by
    intro a b c d f g h
    ext
    have := lift_eq
      ((stdFreeCompIso (f.comp g) h).hom ≫
        Bicategory.whiskerRight (B := FreeBicategory A) (stdFreeCompIso f g).hom (stdFree h) ≫
        (Bicategory.associator (B := FreeBicategory A) (stdFree f) (stdFree g) (stdFree h)).hom)
      (eqToHom (congrArg stdFree (f.comp_assoc g h)) ≫ (stdFreeCompIso f (g.comp h)).hom ≫
        Bicategory.whiskerLeft (B := FreeBicategory A) (stdFree f) (stdFreeCompIso g h).hom)
    unfold freeHomCategory at this
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator,
      PrelaxFunctor.map₂_eqToHom] at this
    simpa only [stdEval, stdCompIso, FreeBicategory.lift, Prefunctor.id_obj,
      FreeBicategory.liftHom_id, FreeBicategory.liftHom_comp, Iso.trans_hom, Functor.mapIso_hom,
      PrelaxFunctor.mapFunctor_map, FreeBicategory.liftHom.eq_3, whiskerRightIso_hom,
      eqToIso.hom, whiskerLeftIso_hom, FreeBicategory.liftHom, Iso.refl_hom, Iso.refl_inv,
      Category.comp_id, Category.id_comp, id_whiskerRight, whiskerLeft_id] using this
  have e : ∀ {f : Quiver.Path a b} {g : Quiver.Path b c} {h : Quiver.Path c d},
      stdCompIso f (g.comp h) ≪≫ whiskerLeftIso (stdEval f) (stdCompIso g h) =
        (eqToIso (congrArg stdEval (f.comp_assoc g h))).symm ≪≫
          (stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h)) ≪≫
          α_ (stdEval f) (stdEval g) (stdEval h) := by
    intro f g h
    simp only [Iso.trans_assoc]; rw [compIso_assoc]
    ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_self_id_assoc]
  have left : stdHComp (stdHComp θ φ) ψ =
      (stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h)).hom ≫
        ((θ ▷ stdEval g ≫ stdEval f' ◁ φ) ▷ stdEval h ≫ (stdEval f' ≫ stdEval g') ◁ ψ) ≫
        (stdCompIso (f'.comp g') h' ≪≫ whiskerRightIso (stdCompIso f' g') (stdEval h')).inv := by
    simp only [stdHComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc]
  have right : stdHComp θ (stdHComp φ ψ) =
      (stdCompIso f (g.comp h) ≪≫ whiskerLeftIso (stdEval f) (stdCompIso g h)).hom ≫
        (θ ▷ (stdEval g ≫ stdEval h) ≫ stdEval f' ◁ (φ ▷ stdEval h ≫ stdEval g' ◁ ψ)) ≫
        (stdCompIso f' (g'.comp h') ≪≫ whiskerLeftIso (stdEval f') (stdCompIso g' h')).inv := by
    simp only [stdHComp, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
  have key : (θ ▷ stdEval g ≫ stdEval f' ◁ φ) ▷ stdEval h ≫ (stdEval f' ≫ stdEval g') ◁ ψ =
      (α_ _ _ _).hom ≫
        (θ ▷ (stdEval g ≫ stdEval h) ≫ stdEval f' ◁ (φ ▷ stdEval h ≫ stdEval g' ◁ ψ)) ≫
        (α_ _ _ _).inv := by
    simp only [comp_whiskerRight, whisker_assoc, comp_whiskerLeft, Category.assoc,
      Iso.inv_hom_id_assoc, whiskerRight_comp, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  rw [left, right, e, e, key]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerRight_comp, whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_inv, whiskerRightIso_inv, Iso.trans_assoc,
    Iso.symm_hom, eqToIso.inv, Iso.symm_inv, eqToIso.hom, eqToHom_trans, eqToHom_refl,
    Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

/-- The interchange law: `(θ ≫ θ') ∗ (φ ≫ φ') = (θ ∗ φ) ≫ (θ' ∗ φ')` in st(A). -/
theorem hcomp_comp_comp {a b c : Strictification A} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c}
    (θ : f ⟶ f') (θ' : f' ⟶ f'') (φ : g ⟶ g') (φ' : g' ⟶ g'') :
    hcomp (θ ≫ θ') (φ ≫ φ') = hcomp θ φ ≫ hcomp θ' φ' := by
  have H : ∀ {p p' p'' : Quiver.Path (V := A) a b} {q q' q'' : Quiver.Path (V := A) b c}
      (θ : stdEval p ⟶ stdEval p') (θ' : stdEval p' ⟶ stdEval p'')
      (φ : stdEval q ⟶ stdEval q') (φ' : stdEval q' ⟶ stdEval q''),
      stdHComp (θ ≫ θ') (φ ≫ φ') = stdHComp θ φ ≫ stdHComp θ' φ' := by
    intro p p' p'' q q' q'' θ θ' φ φ'
    simp only [stdHComp, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
      whiskerLeft_comp]
    rw [whisker_exchange_assoc]
  exact H (p := f) (p' := f') (p'' := f'') (q := g) (q' := g') (q'' := g'') θ θ' φ φ'

/-- st(A) is a strict bicategory, and `(f)` is the image of `f` under `A ⥤ᵖ st(A)`. -/
theorem strict_and_inclusion_map {a b : A} (f : a ⟶ b) :
    Bicategory.Strict (Strictification A) ∧ (inclusion A).map f = f.toPath :=
  ⟨inferInstance, rfl⟩

end Strictification

namespace WordModels

open Bracketing

/-- The one-object bicategory `B(ℤ, +)`: 1-cells are integers, 2-cells are identities. -/
abbrev IntLoop : Type := LocallyDiscrete (SingleObj (Multiplicative ℤ))

/-- The single object of `B(ℤ, +)`. -/
abbrev IntLoop.pt : IntLoop := ⟨SingleObj.star (Multiplicative ℤ)⟩

/-- The integer `k` as a 1-cell `pt ⟶ pt` of `B(ℤ, +)`. -/
def intCell (k : ℤ) : IntLoop.pt ⟶ IntLoop.pt :=
  Quiver.Hom.toLoc (show SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)
    from Multiplicative.ofAdd k)

/-- Distinct integers are distinct 1-cells. -/
theorem intCell_injective : Function.Injective intCell := fun _ _ h =>
  congrArg (fun x : (IntLoop.pt ⟶ IntLoop.pt) => Multiplicative.toAdd x.as) h

/-- The identity 1-cell of `B(ℤ, +)` is `0`. -/
theorem intCell_zero : intCell 0 = 𝟙 IntLoop.pt :=
  rfl

/-- Composition of 1-cells of `B(ℤ, +)` is addition. -/
theorem intCell_comp (k l : ℤ) : intCell k ≫ intCell l = intCell (k + l) :=
  Discrete.ext (show Multiplicative.ofAdd l * Multiplicative.ofAdd k = Multiplicative.ofAdd (k + l)
    by rw [← ofAdd_add, add_comm])

/-- The two-letter word `(1, 2)` in `B(ℤ, +)`: two composable non-identity 1-cells. -/
def wordTwoInt : ComposableWord (LocallyDiscrete (SingleObj (Multiplicative ℤ))) 2 where
  obj _ := IntLoop.pt
  hom i hi := match i, hi with
    | 0, _ => intCell 1
    | 1, _ => intCell 2
    | _ + 2, hi => absurd hi (by omega)

/-- The three-letter word `(1, 2, 3)` in `B(ℤ, +)`, through the Sanity's `word3`. -/
def wordThreeInt : ComposableWord (LocallyDiscrete (SingleObj (Multiplicative ℤ))) 3 :=
  word3 (intCell 1) (intCell 2) (intCell 3)

def wordOneInt : ComposableWord (LocallyDiscrete (SingleObj (Multiplicative ℤ))) 1 :=
  word1 (intCell 1)

/-- The letters of `(1, 2)` are `1` and `2`; they differ, and neither is the identity. -/
theorem wordTwoInt_letters :
    wordTwoInt.hom 0 (by omega) = intCell 1 ∧ wordTwoInt.hom 1 (by omega) = intCell 2 ∧
      intCell 1 ≠ intCell 2 ∧ intCell 1 ≠ 𝟙 IntLoop.pt ∧ intCell 2 ≠ 𝟙 IntLoop.pt :=
  ⟨rfl, rfl, fun h => absurd (intCell_injective h) (by decide),
    fun h => absurd (intCell_injective (h.trans intCell_zero.symm)) (by decide),
    fun h => absurd (intCell_injective (h.trans intCell_zero.symm)) (by decide)⟩

/-- `(−−)(1, 2) = 1 ≫ 2 = 3`: the standard bracketing of length two evaluates `(1, 2)` to the
genuine composite `3`, not to a letter and not to the identity. -/
theorem eval_wordTwoInt :
    (std 2).eval wordTwoInt rfl = intCell 3 ∧ intCell 3 ≠ intCell 1 ∧ intCell 3 ≠ intCell 2 := by
  refine ⟨?_, fun h => absurd (intCell_injective h) (by decide),
    fun h => absurd (intCell_injective h) (by decide)⟩
  show intCell 1 ≫ intCell 2 = intCell 3
  rw [intCell_comp]; norm_num

/-- Coherence content on `(1, 2, 3)`: the two bracketings `(−(−−))` and `((−−)−)` evaluate to
the same 1-cell, `1 ≫ (2 ≫ 3) = (1 ≫ 2) ≫ 3 = 6`. -/
theorem eval_wordThreeInt :
    (comp dash (comp dash dash)).eval wordThreeInt rfl =
        (comp (comp dash dash) dash).eval wordThreeInt rfl ∧
      (comp (comp dash dash) dash).eval wordThreeInt rfl = intCell 6 := by
  refine ⟨?_, ?_⟩
  · show intCell 1 ≫ intCell 2 ≫ intCell 3 = (intCell 1 ≫ intCell 2) ≫ intCell 3
    rw [Category.assoc]
  · show (intCell 1 ≫ intCell 2) ≫ intCell 3 = intCell 6
    rw [intCell_comp, intCell_comp]; norm_num

/-- `s(1, 2, 3)` of the rebracketing move `((−−)−) ⇒ (−(−−))` is the associator of `B(ℤ, +)`. -/
theorem pathEval_associator_wordThreeInt :
    (Path.ofMove (.associator dash dash dash)).eval wordThreeInt rfl rfl =
      (α_ (intCell 1) (intCell 2) (intCell 3)).hom :=
  Path.eval_associator (intCell 1) (intCell 2) (intCell 3)

/-- `(−)(1) = 1` on the one-letter word. -/
theorem eval_wordOneInt : dash.eval wordOneInt rfl = intCell 1 :=
  rfl

end WordModels

namespace VectWords

open Bracketing MonoidalCategory

/-- `B Vect_ℂ`: complex vector spaces as the 1-morphisms of a one-object bicategory. -/
abbrev BVectC : Type := MonoidalSingleObj (ModuleCat.{0} ℂ)

/-- The complex vector space `ℂᵏ`. -/
abbrev cVec (k : ℕ) : ModuleCat.{0} ℂ := ModuleCat.of ℂ (Fin k → ℂ)

/-- A complex vector space `V`, as a 1-morphism `∗ ⟶ ∗` of `B Vect_ℂ`. -/
abbrev vectLetter (V : ModuleCat.{0} ℂ) : MonoidalSingleObj.star (ModuleCat.{0} ℂ) ⟶
    MonoidalSingleObj.star (ModuleCat.{0} ℂ) := V

/-- The word `(ℂ², ℂ³, ℂ⁴)` of three composable 1-morphisms of `B Vect_ℂ`; no letter is the
identity 1-morphism `ℂ`, and the 2-cells of the carrier are all linear maps.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
def vWord3_prepWitness : ComposableWord BVectC 3 :=
  word3 (vectLetter (cVec 2)) (vectLetter (cVec 3)) (vectLetter (cVec 4))

/-- `((−−)−)(ℂ², ℂ³, ℂ⁴) = (ℂ² ⊗ ℂ³) ⊗ ℂ⁴` and `(−(−−))(ℂ², ℂ³, ℂ⁴) = ℂ² ⊗ (ℂ³ ⊗ ℂ⁴)`. -/
theorem eval_vWord3_prepWitness :
    (comp (comp dash dash) dash).eval vWord3_prepWitness rfl =
        ((cVec 2 ⊗ cVec 3) ⊗ cVec 4 : ModuleCat.{0} ℂ) ∧
      (comp dash (comp dash dash)).eval vWord3_prepWitness rfl =
        (cVec 2 ⊗ (cVec 3 ⊗ cVec 4) : ModuleCat.{0} ℂ) :=
  ⟨rfl, rfl⟩

/-- `((−−)−)(ℂ², ℂ³, ℂ⁴)` is a vector space of dimension `2 · 3 · 4 = 24`: the evaluation is a
genuine composite of three non-unit letters, not a letter and not the identity `ℂ`. -/
theorem finrank_eval_vWord3_prepWitness :
    ∃ V : ModuleCat.{0} ℂ,
      (comp (comp dash dash) dash).eval vWord3_prepWitness rfl = V ∧ Module.finrank ℂ V = 24 := by
  refine ⟨(cVec 2 ⊗ cVec 3) ⊗ cVec 4, rfl, ?_⟩
  show Module.finrank ℂ
    (TensorProduct ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) (Fin 4 → ℂ)) = 24
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_fin_fun,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

end VectWords

end CategoryTheory.Bicategory

namespace CategoryTheory

open MonoidalCategory

/-- `Vect_ℂ`, with the usual tensor product and unit `ℂ`, is a tensor category. -/
theorem moduleCat_complex_isTensorCategory :
    MonoidalLinear ℂ (ModuleCat.{0} ℂ) ∧ ((𝟙_ (ModuleCat.{0} ℂ) : ModuleCat.{0} ℂ) : Type) = ℂ :=
  ⟨inferInstance, rfl⟩

/-- Bilinearity of `⊗` in `Vect_ℂ`: `(r • f) ▷ X = r • (f ▷ X)`. -/
theorem moduleCat_complex_smul_whiskerRight (r : ℂ) {Y Z : ModuleCat.{0} ℂ} (f : Y ⟶ Z)
    (X : ModuleCat.{0} ℂ) : (r • f) ▷ X = r • (f ▷ X) :=
  MonoidalLinear.smul_whiskerRight r f X

end CategoryTheory
