/-
Forests of connected composites in a rotating Frobenius structure.
-/
import Canon.Lemmas.CobordismLow.FramedFrobenius
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Forests and faithfulness

A morphism from circles to the unit which is a tensor product of connected composites is recorded
by a forest: the legs that share the component of the first leg with its parameters, then the same
for the other legs, and finally the closed components, which are tori.  A functor that tells apart
the components and is injective on connected composites is injective on all morphisms that are
values of forests.

## Main definitions

* `CobordismLow.FramedFrobenius.extract`: some of the legs taken to the front.
* `CobordismLow.FramedFrobenius.Forest`: the forests, with their values.

## Main results

* `CobordismLow.FramedFrobenius.eval_add_single`: a rotation below a connected composite.
* `CobordismLow.FramedFrobenius.Forest.value_eq_of_map_eq`: injectivity on forests.
* `CobordismLow.FramedFrobenius.injective_map_of_forests`: injectivity on all morphisms.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow.FramedFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-! ### Some of the legs -/

/-- An entry put in front of a list when a flag is set. -/
def consIf : Bool → ℤ → List ℤ → List ℤ
  | true, p, ps => p :: ps
  | false, _, ps => ps

/-- The legs selected by a mask. -/
def selected : ∀ ps : List ℤ, (Fin ps.length → Bool) → List ℤ
  | [], _ => []
  | p :: ps, m => consIf (m 0) p (selected ps (m ∘ Fin.succ))

/-- Selected legs are fewer. -/
theorem length_selected_le : ∀ (ps : List ℤ) (m : Fin ps.length → Bool),
    (selected ps m).length ≤ ps.length
  | [], _ => le_rfl
  | p :: ps, m => by
    have h := length_selected_le ps (m ∘ Fin.succ)
    simp only [selected]
    cases m 0 <;> simp only [consIf, List.length_cons] <;> omega

/-- A new first leg joins the selected or the other legs. -/
def extractCons (p : ℤ) {P : C} {S R : List ℤ} (i : P ≅ F.legsObj S ⊗ F.legsObj R) :
    ∀ b : Bool, F.X p ⊗ P ≅ F.legsObj (consIf b p S) ⊗ F.legsObj (consIf (!b) p R)
  | true => whiskerLeftIso (F.X p) i ≪≫ (α_ _ _ _).symm
  | false => whiskerLeftIso (F.X p) i ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _

/-- The selected legs taken to the front, each part in its order. -/
def extract : ∀ (ps : List ℤ) (m : Fin ps.length → Bool),
    F.legsObj ps ≅ F.legsObj (selected ps m) ⊗ F.legsObj (selected ps (not ∘ m))
  | [], _ => (λ_ (𝟙_ C)).symm
  | p :: ps, m => F.extractCons p (extract ps (m ∘ Fin.succ)) (m 0)

/-- The rotation of one leg. -/
def legSpin : ∀ (ps : List ℤ), Fin ps.length → ℤ → (F.legsObj ps ⟶ F.legsObj ps)
  | [], i, _ => i.elim0
  | p :: ps, i, n => Fin.cases (motive := fun _ => F.legsObj (p :: ps) ⟶ F.legsObj (p :: ps))
      (F.spin p n ▷ F.legsObj ps) (fun j => F.X p ◁ legSpin ps j n) i

/-- A rotation below a product of legs is added to the rotation of that leg. -/
theorem legsMul_add_single : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ) (i : Fin ps.length) (n : ℤ),
    F.legsMul ps (t + Pi.single i n) = F.legSpin ps i n ≫ F.legsMul ps t
  | [], _, i, _ => i.elim0
  | p :: ps, t, i, n => by
    cases i using Fin.cases with
    | zero =>
      have e : (t + Pi.single 0 n : Fin (ps.length + 1) → ℤ) ∘ Fin.succ = t ∘ Fin.succ := by
        funext j
        simp
      change (F.spin p (t 0 + (Pi.single 0 n : Fin (ps.length + 1) → ℤ) 0) ▷ F.legsObj ps) ≫
          (F.X p ◁ F.legsMul ps ((t + Pi.single 0 n : Fin (ps.length + 1) → ℤ) ∘ Fin.succ)) ≫
            F.mul List.sum_cons.symm =
        (F.spin p n ▷ F.legsObj ps) ≫ (F.spin p (t 0) ▷ F.legsObj ps) ≫
          (F.X p ◁ F.legsMul ps (t ∘ Fin.succ)) ≫ F.mul List.sum_cons.symm
      rw [e, Pi.single_eq_same, ← comp_whiskerRight_assoc, spin_spin, add_comm n]
    | succ j =>
      have e : (t + Pi.single j.succ n : Fin (ps.length + 1) → ℤ) ∘ Fin.succ =
          t ∘ Fin.succ + Pi.single j n := by
        funext k
        rcases eq_or_ne k j with rfl | h
        · simp
        · simp [h, (Fin.succ_injective _).ne h]
      change (F.spin p (t 0 + (Pi.single j.succ n : Fin (ps.length + 1) → ℤ) 0) ▷ F.legsObj ps) ≫
          (F.X p ◁ F.legsMul ps ((t + Pi.single j.succ n : Fin (ps.length + 1) → ℤ) ∘ Fin.succ)) ≫
            F.mul List.sum_cons.symm =
        (F.X p ◁ F.legSpin ps j n) ≫ (F.spin p (t 0) ▷ F.legsObj ps) ≫
          (F.X p ◁ F.legsMul ps (t ∘ Fin.succ)) ≫ F.mul List.sum_cons.symm
      rw [e, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, add_zero,
        legsMul_add_single ps (t ∘ Fin.succ) j n, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, ← whisker_exchange_assoc]

/-- A rotation of a leg below a connected composite is added to its parameter. -/
theorem eval_add_single (ps : List ℤ) (l : List (ℤ × ℤ)) (t : Fin ps.length → ℤ)
    (i : Fin ps.length) (n : ℤ) (h : 2 * (l.length : ℤ) + ps.sum = 2) :
    F.eval ps ⟨l, t + Pi.single i n⟩ h = F.legSpin ps i n ≫ F.eval ps ⟨l, t⟩ h := by
  simp only [eval, legsMul_add_single, Category.assoc]

/-! ### Forests -/

/-- The closed torus with the given turns along its two loops. -/
def torus (h : ℤ × ℤ) : 𝟙_ C ⟶ 𝟙_ C :=
  F.eval [] ⟨[h], Fin.elim0⟩ (by simp)

/-- Any number of closed tori. -/
def tori : List (ℤ × ℤ) → (𝟙_ C ⟶ 𝟙_ C)
  | [] => 𝟙 _
  | h :: l => F.torus h ≫ tori l

omit [SymmetricCategory C] in
/-- Endomorphisms of the unit commute. -/
theorem unit_comp_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h₁ : f ▷ 𝟙_ C = (λ_ (𝟙_ C)).hom ≫ f ≫ (λ_ (𝟙_ C)).inv := by
    rw [whiskerRight_id, unitors_equal, unitors_inv_equal]
  have h := whisker_exchange f g
  rw [h₁, id_whiskerLeft] at h
  simpa using h.symm

/-- The order of the tori does not matter. -/
theorem tori_perm {l l' : List (ℤ × ℤ)} (h : l.Perm l') : F.tori l = F.tori l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [tori, ih]
  | swap x y l =>
    simp only [tori]
    rw [← Category.assoc, ← Category.assoc, unit_comp_comm (F.torus y)]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A component through the first leg: the parameters of the connected composite on the selected
legs, placed beside a morphism out of the other legs. -/
def attach {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
    (x : HandleMoves.Params (Fin (p :: selected ps m).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
    (b : F.legsObj (selected ps (not ∘ m)) ⟶ 𝟙_ C) : F.legsObj (p :: ps) ⟶ 𝟙_ C :=
  (F.X p ◁ (F.extract ps m).hom) ≫ (α_ _ _ _).inv ≫
    (F.eval (p :: selected ps m) x hx ▷ F.legsObj (selected ps (not ∘ m))) ≫ (λ_ _).hom ≫ b

/-- Forests on given legs. -/
inductive Forest : List ℤ → Type
  /-- No leg is left: closed tori. -/
  | closed (l : List (ℤ × ℤ)) : Forest []
  /-- The component of the first leg and a forest on the other legs. -/
  | node {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool)
      (x : HandleMoves.Params (Fin (p :: selected ps m).length))
      (hx : 2 * (x.handles.length : ℤ) + (p :: selected ps m).sum = 2)
      (rest : Forest (selected ps (not ∘ m))) : Forest (p :: ps)

/-- The value of a forest. -/
def Forest.value : ∀ {ps : List ℤ}, Forest ps → (F.legsObj ps ⟶ 𝟙_ C)
  | _, .closed l => F.tori l
  | _, .node m x hx rest => F.attach m x hx (Forest.value rest)

variable {D : Type u'} [Category.{v'} D] (Φ : C ⥤ D)
  (hconn : ∀ (ps : List ℤ) (x y : HandleMoves.Params (Fin ps.length))
    (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2) (hy : 2 * (y.handles.length : ℤ) + ps.sum = 2),
    Φ.map (F.eval ps x hx) = Φ.map (F.eval ps y hy) → HandleMoves.Equiv ps.get x y)
  (hmask : ∀ {p : ℤ} {ps : List ℤ} (m m' : Fin ps.length → Bool) x hx x' hx'
    (rest : Forest (selected ps (not ∘ m))) (rest' : Forest (selected ps (not ∘ m'))),
    Φ.map ((Forest.node (p := p) m x hx rest).value F) =
      Φ.map ((Forest.node (p := p) m' x' hx' rest').value F) → m = m')
  (hpart : ∀ {p : ℤ} {ps : List ℤ} (m : Fin ps.length → Bool) x hx x' hx'
    (b b' : F.legsObj (selected ps (not ∘ m)) ⟶ 𝟙_ C),
    Φ.map (F.attach (p := p) m x hx b) = Φ.map (F.attach m x' hx' b') →
      Φ.map (F.eval _ x hx) = Φ.map (F.eval _ x' hx') ∧ Φ.map b = Φ.map b')
  (htori : ∀ l l' : List (ℤ × ℤ), Φ.map (F.tori l) = Φ.map (F.tori l') →
    ∃ l'', l''.Perm l' ∧ List.Forall₂ (fun h h' => Φ.map (F.torus h) = Φ.map (F.torus h')) l l'')

include hconn hmask hpart htori in
/-- A functor that tells components apart and is injective on connected composites is injective
on values of forests. -/
theorem Forest.value_eq_of_map_eq : ∀ {ps : List ℤ} (T T' : Forest ps),
    Φ.map (T.value F) = Φ.map (T'.value F) → T.value F = T'.value F
  | _, .closed l, .closed l', h => by
    obtain ⟨l'', hl, hf⟩ := htori l l' h
    simp only [Forest.value]
    rw [← F.tori_perm hl]
    clear hl h
    induction hf with
    | nil => rfl
    | cons e _ ih =>
      simp only [tori, ih]
      exact congrArg (· ≫ _) (F.eval_eq_of_equiv (hconn [] _ _ _ _ e) _ _)
  | _, .node m x hx rest, .node m' x' hx' rest', h => by
    obtain rfl := hmask m m' x hx x' hx' _ _ h
    obtain ⟨h₁, h₂⟩ := hpart m x hx x' hx' _ _ h
    simp only [Forest.value, attach, F.eval_eq_of_equiv (hconn _ x x' hx hx' h₁) hx hx',
      Forest.value_eq_of_map_eq rest rest' h₂]

include hconn hmask hpart htori in
/-- If all morphisms from the legs to the unit are values of forests, a functor that tells
components apart and is injective on connected composites is injective on them. -/
theorem injective_map_of_forests (ps : List ℤ)
    (hforest : ∀ f : F.legsObj ps ⟶ 𝟙_ C, ∃ T : Forest ps, T.value F = f) :
    Function.Injective (Φ.map : (F.legsObj ps ⟶ 𝟙_ C) → _) := by
  intro f f' h
  obtain ⟨T, rfl⟩ := hforest f
  obtain ⟨T', rfl⟩ := hforest f'
  exact Forest.value_eq_of_map_eq F Φ hconn hmask hpart htori T T' h

end CobordismLow.FramedFrobenius
