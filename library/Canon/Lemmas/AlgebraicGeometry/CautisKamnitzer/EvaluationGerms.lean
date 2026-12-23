/-
Evaluations whose relations hold eventually.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.EvaluationInvariance
import Mathlib.Order.Filter.Germ.Basic

/-!
# Evaluations whose relations hold eventually

For a family of evaluations indexed by a filter the germs form one evaluation.  So if each relation
between elementary tangles holds eventually, then for two isotopic diagrams the values are
eventually equal, and so are the value of a stack and the composite of the values.  The kernels in
an ambient space are such a family, as each relation needs some room in the blocks.

## Main results

* `CautisKamnitzer.Evaluation.EventualRelations`
* `CautisKamnitzer.Evaluation.EventualRelations.eventually_evaluate_eq_of_isotopic`
* `CautisKamnitzer.Evaluation.EventualRelations.eventually_evaluate_eq_conv_of_stack`
-/

universe w

namespace CautisKamnitzer.Evaluation

open Filter

variable {α : Type} (l : Filter α) {K : α → ℕ → ℕ → Type w}
  (one : ∀ n k, K n k k) (conv : ∀ n {a b c}, K n b c → K n a b → K n a c)
  (cap : ∀ n k, Fin (k + 1) → K n k (k + 2)) (cup : ∀ n k, Fin (k + 1) → K n (k + 2) k)
  (cross : ∀ n, Fin 4 → ∀ k, Fin (k + 1) → K n (k + 2) (k + 2))

/-- The germs of values from `a` ends to `b` ends. -/
abbrev Germs (K : α → ℕ → ℕ → Type w) (a b : ℕ) : Type w := l.Product fun n => K n a b

/-- The germ of a family of values. -/
def germOf {a b : ℕ} (f : ∀ n, K n a b) : Germs l K a b := Quotient.mk (productSetoid l _) f

/-- Composition of germs. -/
def germConv {a b c : ℕ} (x : Germs l K b c) (y : Germs l K a b) : Germs l K a c :=
  Quotient.map₂ (sa := productSetoid l _) (sb := productSetoid l _) (sc := productSetoid l _)
    (fun f g n => conv n (f n) (g n)) (fun {_ _} hf {_ _} hg => by
      filter_upwards [hf, hg] with n h h'
      rw [h, h']) x y

variable {l} in
theorem germOf_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {f : ∀ n, K n a b}
    {g : ∀ n, K n a' b'} (h : ∀ᶠ n in l, HEq (f n) (g n)) : HEq (germOf l f) (germOf l g) := by
  subst ha hb
  exact heq_of_eq (Quotient.sound (h.mono fun _ hn => eq_of_heq hn))

theorem germ_placed (s : Shape) (i r : ℕ) :
    placed (K := Germs l K) (fun k j => germOf l fun n => cap n k j)
        (fun k j => germOf l fun n => cup n k j) (fun t k j => germOf l fun n => cross n t k j)
        s i r =
      germOf l fun n => placed (K := K n) (cap n) (cup n) (cross n) s i r := by
  cases s
  all_goals
    refine eq_of_heq ((cast_heq _ _).trans (germOf_heq ?_ ?_
      (Eventually.of_forall fun n => (cast_heq _ _).symm)))
  all_goals (simp [Shape.top, Shape.bot]; try omega)

theorem germ_comp {a b b' c : ℕ} (f : ∀ n, K n b c) (g : ∀ n, K n a b') (e : b' = b) :
    comp (K := Germs l K) (germConv l @conv) (germOf (K := K) l f) (germOf (K := K) l g) e =
      germOf l (fun n => comp (K := K n) (conv n) (f n) (g n) e) := by
  subst e
  rfl

/-- Each relation between elementary tangles holds eventually. -/
structure EventualRelations : Prop where
  assoc : ∀ {a b c d : ℕ}, ∀ f : ∀ n, K n c d, ∀ g : ∀ n, K n b c, ∀ h : ∀ n, K n a b,
    ∀ᶠ n in l, conv n (conv n (f n) (g n)) (h n) = conv n (f n) (conv n (g n) (h n))
  one_conv : ∀ {a b : ℕ}, ∀ f : ∀ n, K n a b, ∀ᶠ n in l, conv n (one n b) (f n) = f n
  conv_one : ∀ {a b : ℕ}, ∀ f : ∀ n, K n a b, ∀ᶠ n in l, conv n (f n) (one n a) = f n
  interchange : ∀ (s s' : Shape) (i m r : ℕ), ∀ᶠ n in l,
    HEq (comp (K := K n) (conv n) (placed (K := K n) (cap n) (cup n) (cross n) s i (m + s'.bot + r))
        (placed (K := K n) (cap n) (cup n) (cross n) s' (i + s.top + m) r) (by omega))
      (comp (K := K n) (conv n) (placed (K := K n) (cap n) (cup n) (cross n) s' (i + s.bot + m) r)
        (placed (K := K n) (cap n) (cup n) (cross n) s i (m + s'.top + r)) (by omega))
  zigzag : ∀ (k i : ℕ) (hi : i < k), ∀ᶠ n in l,
    conv n (cup n k ⟨i, by omega⟩) (cap n k ⟨i + 1, by omega⟩) = one n k ∧
      conv n (cup n k ⟨i + 1, by omega⟩) (cap n k ⟨i, by omega⟩) = one n k
  curl : ∀ (k i : ℕ) (hi : i < k) (t : Fin 4), t = 0 ∨ t = 1 → ∀ᶠ n in l,
    conv n (cup n k ⟨i + 1, by omega⟩)
        (conv n (cross n t k ⟨i, by omega⟩) (cap n k ⟨i + 1, by omega⟩)) = one n k ∧
      conv n (cup n k ⟨i, by omega⟩)
        (conv n (cross n t k ⟨i + 1, by omega⟩) (cap n k ⟨i, by omega⟩)) = one n k
  pitchfork : ∀ (k i : ℕ) (hi : i < k) (z x o : Bool), ∀ᶠ n in l,
    conv n (cross n (crossingType z x o) k ⟨i + 1, by omega⟩) (cap n k ⟨i, by omega⟩) =
        conv n (cross n (crossingType (!x) z (!o)) k ⟨i, by omega⟩) (cap n k ⟨i + 1, by omega⟩) ∧
      conv n (cup n k ⟨i + 1, by omega⟩) (cross n (crossingType z x o) k ⟨i, by omega⟩) =
        conv n (cup n k ⟨i, by omega⟩) (cross n (crossingType (!x) z (!o)) k ⟨i + 1, by omega⟩)
  reidemeisterTwo : ∀ (k : ℕ) (i : Fin (k + 1)) (x y o : Bool), ∀ᶠ n in l,
    conv n (cross n (crossingType x y o) k i) (cross n (crossingType y x (!o)) k i) = one n (k + 2)
  reidemeisterThree : ∀ (k i : ℕ) (hi : i < k) (x y z o : Bool), ∀ᶠ n in l,
    conv n (cross n (crossingType x y o) k ⟨i, by omega⟩)
        (conv n (cross n (crossingType x z o) k ⟨i + 1, by omega⟩)
          (cross n (crossingType y z o) k ⟨i, by omega⟩)) =
      conv n (cross n (crossingType y z o) k ⟨i + 1, by omega⟩)
        (conv n (cross n (crossingType x z o) k ⟨i, by omega⟩)
          (cross n (crossingType x y o) k ⟨i + 1, by omega⟩))

namespace EventualRelations

variable {l one conv cap cup cross} (h : EventualRelations l one @conv cap cup cross)
include h

/-- The germs satisfy the relations. -/
theorem relations : Relations (K := Germs l K) (fun k => germOf l fun n => one n k)
    (germConv l @conv)
    (fun k j => germOf l fun n => cap n k j) (fun k j => germOf l fun n => cup n k j)
    (fun t k j => germOf l fun n => cross n t k j) where
  assoc x y z := Quotient.inductionOn₃ x y z fun f g k => Quotient.sound (h.assoc f g k)
  one_conv x := Quotient.inductionOn x fun f => Quotient.sound (h.one_conv f)
  conv_one x := Quotient.inductionOn x fun f => Quotient.sound (h.conv_one f)
  interchange s s' i m r := by
    rw [germ_placed, germ_placed, germ_placed, germ_placed, germ_comp, germ_comp]
    exact germOf_heq (by omega) (by omega) (h.interchange s s' i m r)
  zigzag k i hi := ⟨Quotient.sound ((h.zigzag k i hi).mono fun _ => And.left),
    Quotient.sound ((h.zigzag k i hi).mono fun _ => And.right)⟩
  curl k i hi t ht := ⟨Quotient.sound ((h.curl k i hi t ht).mono fun _ => And.left),
    Quotient.sound ((h.curl k i hi t ht).mono fun _ => And.right)⟩
  pitchfork k i hi z x o := ⟨Quotient.sound ((h.pitchfork k i hi z x o).mono fun _ => And.left),
    Quotient.sound ((h.pitchfork k i hi z x o).mono fun _ => And.right)⟩
  reidemeisterTwo k i x y o := Quotient.sound (h.reidemeisterTwo k i x y o)
  reidemeisterThree k i hi x y z o := Quotient.sound (h.reidemeisterThree k i hi x y z o)

omit h in
/-- The germ of the values of a diagram is its value in germs. -/
theorem germOf_evaluate {u v : List Bool} (D : TangleDiagram u v) :
    germOf l (fun n => D.evaluate (one n) (conv n) (cap n) (cup n) (cross n)) =
      D.evaluate (K := Germs l K) (fun k => germOf l fun n => one n k) (germConv l @conv)
        (fun k j => germOf l fun n => cap n k j) (fun k j => germOf l fun n => cup n k j)
        (fun t k j => germOf l fun n => cross n t k j) := by
  have h₁ : (fun n => D.evaluate (one n) (conv n) (cap n) (cup n) (cross n)) =
      D.evaluate (K := fun a b => ∀ n, K n a b) (fun k n => one n k)
        (fun f g n => conv n (f n) (g n)) (fun k j n => cap n k j) (fun k j n => cup n k j)
        (fun t k j n => cross n t k j) := funext fun n =>
    (evaluate_map (K := fun a b => ∀ n, K n a b) (one := fun k n => one n k)
      (conv := fun f g n => conv n (f n) (g n)) (cap := fun k j n => cap n k j)
      (cup := fun k j n => cup n k j) (cross := fun t k j n => cross n t k j) (K' := K n)
      (fun {_ _} f => f n) (one n) (conv n) (fun _ => rfl) (fun _ _ => rfl) D).symm
  rw [h₁]
  exact evaluate_map (K := fun a b => ∀ n, K n a b) (one := fun k n => one n k)
    (conv := fun f g n => conv n (f n) (g n)) (cap := fun k j n => cap n k j)
    (cup := fun k j n => cup n k j) (cross := fun t k j n => cross n t k j)
    (K' := Germs l K) (fun {_ _} f => germOf l f) _ (germConv l @conv)
    (fun _ => rfl) (fun _ _ => rfl) D

/-- **The values of isotopic diagrams are eventually equal.** -/
theorem eventually_evaluate_eq_of_isotopic {u v : List Bool} {D D' : TangleDiagram u v}
    (hD : D.Isotopic D') : ∀ᶠ n in l,
      D.evaluate (one n) (conv n) (cap n) (cup n) (cross n) =
        D'.evaluate (one n) (conv n) (cap n) (cup n) (cross n) :=
  Quotient.exact <| (germOf_evaluate D).trans
    ((evaluate_eq_of_isotopic h.relations hD).trans (germOf_evaluate D').symm)

/-- **The value of a stack is eventually the composite of the values.** -/
theorem eventually_evaluate_eq_conv_of_stack {u m v : List Bool} (T : TangleDiagram u m)
    (T' : TangleDiagram m v) : ∀ᶠ n in l,
      (T.stack T').evaluate (one n) (conv n) (cap n) (cup n) (cross n) =
        conv n (T.evaluate (one n) (conv n) (cap n) (cup n) (cross n))
          (T'.evaluate (one n) (conv n) (cap n) (cup n) (cross n)) :=
  Quotient.exact <| (germOf_evaluate (T.stack T')).trans
    ((evaluate_eq_conv_of_stack (K := Germs l K) (conv := germConv l @conv)
        (one := fun k => germOf l fun n => one n k) h.relations.assoc h.relations.one_conv T
        T').trans
      (congrArg₂ (germConv l @conv) (germOf_evaluate T).symm (germOf_evaluate T').symm))

end EventualRelations

end CautisKamnitzer.Evaluation
