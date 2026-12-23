/-
Functors along words of steps with natural dots at their lines.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Whiskering

/-!
# Functors along words of steps

Let categories `C n` be linked by a functor for each step, each with a shift that the functors
keep, let each place `a` of the row `n` have a natural dot from the identity of `C n` to the shift
and let a module valued functor forget the shift.  A word of steps then gives a module valued
functor with an operator at each point of each line.  A natural transformation at the end of a
word lifts to all words that continue it, and refining every step into a word of other steps
carries the operators to those at the corresponding lines.  The steps may be maxima and minima,
or the resolved layers of a tangle diagram.

## Main results

* `Diagram.StepFunctors.IsCompatible.dotAt_comm`
* `Diagram.StepFunctors.liftNat_above`, `Diagram.StepFunctors.liftNat_below`
* `Diagram.StepFunctors.refine_dotAt`
-/

open CategoryTheory

namespace Diagram

universe w v v' u

variable {L : Type*} {L' : Type*}

/-- The row to which a word of steps leads. -/
def lastRow (next : L → ℕ → ℕ) : List L → ℕ → ℕ
  | [], n => n
  | s :: A, n => lastRow next A (next s n)

/-- Categories with functors for the steps, a shift they keep, dots at the places and module
valued functors that forget the shift. -/
structure StepFunctors (K : Type w) [CommRing K] (C : ℕ → Type u) [∀ n, Category.{v} (C n)]
    (next : L → ℕ → ℕ) where
  /-- The functor of a step. -/
  step : ∀ (s : L) (n : ℕ), C n ⥤ C (next s n)
  /-- The shift. -/
  shift : ∀ n, C n ⥤ C n
  /-- The functors of the steps keep the shift. -/
  stepShift : ∀ s n, shift n ⋙ step s n ≅ step s n ⋙ shift _
  /-- The dot at a place. -/
  dot : ∀ n, ℕ → (𝟭 (C n) ⟶ shift n)
  /-- The functor to modules. -/
  value : ∀ n, C n ⥤ ModuleCat.{v'} K
  /-- It forgets the shift. -/
  valueShift : ∀ n, shift n ⋙ value n ≅ value n

namespace StepFunctors

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {next : L → ℕ → ℕ}
  (F : StepFunctors.{w, v, v'} K C next)

/-- The functor of a word. -/
def along : ∀ (_ : List L) (n : ℕ), C n ⥤ ModuleCat.{v'} K
  | [], n => F.value n
  | s :: w, n => F.step s n ⋙ along w _

/-- The functor of a word forgets the shift. -/
def alongShift : ∀ (w : List L) (n : ℕ), F.shift n ⋙ F.along w n ≅ F.along w n
  | [], n => F.valueShift n
  | s :: w, n => (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (F.stepShift s n) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (alongShift w _)

/-- The dot at a point of a word, as an operator on its functor. -/
def dotAt : ∀ (w : List L) (n : ℕ), ℕ × ℕ → (F.along w n ⟶ F.along w n)
  | [], n, p => (Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (F.dot n p.2) _ ≫ (F.alongShift [] n).hom
  | s :: w, n, p =>
    if p.1 = (s :: w).length then (Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (F.dot n p.2) _ ≫ (F.alongShift (s :: w) n).hom
    else Functor.whiskerLeft (F.step s n) (dotAt w _ p)

theorem alongShift_cons_app (s : L) (w : List L) (n : ℕ) (X : C n) :
    (F.alongShift (s :: w) n).hom.app X =
      (F.along w _).map ((F.stepShift s n).hom.app X) ≫
        (F.alongShift w _).hom.app ((F.step s n).obj X) := by
  simp [alongShift, along]

/-- On the lowest line the dot is that of its place. -/
theorem dotAt_bottom (w : List L) (n a : ℕ) (X : C n) :
    (F.dotAt w n (w.length, a)).app X =
      (F.along w n).map ((F.dot n a).app X) ≫ (F.alongShift w n).hom.app X := by
  cases w <;> simp [dotAt]

/-- Above the lowest line it is that of the rest of the word. -/
theorem dotAt_above (s : L) (w : List L) (n a : ℕ) {t : ℕ} (ht : t ≤ w.length)
    (X : C n) : (F.dotAt (s :: w) n (t, a)).app X =
      (F.dotAt w _ (t, a)).app ((F.step s n).obj X) := by
  simp [dotAt, show t ≠ w.length + 1 by omega]
  rfl

/-- A step carries the dot `a` to the dot `a'` over it. -/
def StepCarries (s : L) (n a a' : ℕ) : Prop :=
  ∀ X, (F.step s n).map ((F.dot n a).app X) ≫ (F.stepShift s n).hom.app X =
    (F.dot _ a').app ((F.step s n).obj X)

/-- Dots that agree on a word agree on every word that ends in it. -/
theorem dotAt_eq_append (B : List L) {k : ℕ} {p q : ℕ × ℕ} (hp : p.1 ≤ B.length)
    (hq : q.1 ≤ B.length) (h : ∀ X, (F.dotAt B k p).app X = (F.dotAt B k q).app X) :
    ∀ (A : List L) (n : ℕ), lastRow next A n = k → ∀ X,
      (F.dotAt (A ++ B) n p).app X = (F.dotAt (A ++ B) n q).app X
  | [], n, hA, X => by
    obtain rfl : n = k := hA
    exact h X
  | r :: A, n, hA, X => by
    obtain ⟨t, a⟩ := p
    obtain ⟨t', a'⟩ := q
    rw [List.cons_append, F.dotAt_above r _ n a (by simp at hp ⊢; omega),
      F.dotAt_above r _ n a' (by simp at hq ⊢; omega)]
    exact dotAt_eq_append B hp hq h A _ hA _

/-- Dots that a step carries into one another at an object agree there on every word with this
step. -/
theorem dotAt_eq_of_carries (s : L) (B : List L) {k a a' : ℕ} {X : C k}
    (h : (F.step s k).map ((F.dot k a).app X) ≫ (F.stepShift s k).hom.app X =
      (F.dot _ a').app ((F.step s k).obj X)) :
    (F.dotAt (s :: B) k (B.length + 1, a)).app X = (F.dotAt (s :: B) k (B.length, a')).app X := by
  rw [F.dotAt_above s B k a' le_rfl, F.dotAt_bottom B _ a']
  refine (F.dotAt_bottom (s :: B) k a X).trans ?_
  rw [alongShift_cons_app, ← h, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- The dots commute with one another and with the shift. -/
structure IsCompatible : Prop where
  /-- Dots commute. -/
  dot_comm {n} a b X : (F.dot n a).app X ≫ (F.shift n).map ((F.dot n b).app X) =
    (F.dot n b).app X ≫ (F.shift n).map ((F.dot n a).app X)
  /-- Dots keep the shift. -/
  dot_shift {n} a X : (F.dot n a).app ((F.shift n).obj X) = (F.shift n).map ((F.dot n a).app X)

variable {F}

/-- The dots keep the shift of the functor of a word. -/
theorem IsCompatible.dotAt_shift (hF : F.IsCompatible) : ∀ (w : List L) (n : ℕ) (t a : ℕ),
    t ≤ w.length → ∀ X, (F.dotAt w n (t, a)).app ((F.shift n).obj X) ≫
      (F.alongShift w n).hom.app X = (F.alongShift w n).hom.app X ≫ (F.dotAt w n (t, a)).app X := by
  have bottom : ∀ (w : List L) (n a : ℕ) X,
      (F.dotAt w n (w.length, a)).app ((F.shift n).obj X) ≫ (F.alongShift w n).hom.app X =
        (F.alongShift w n).hom.app X ≫ (F.dotAt w n (w.length, a)).app X := fun w n a X => by
    rw [F.dotAt_bottom, F.dotAt_bottom, hF.dot_shift, ← Category.assoc]
    exact congrArg (· ≫ _) ((F.alongShift w n).hom.naturality ((F.dot n a).app X))
  intro w
  induction w with
  | nil =>
    intro n t a ht X
    obtain rfl : t = 0 := by simpa using ht
    exact bottom [] n a X
  | cons s w ih =>
    intro n t a ht X
    rcases eq_or_lt_of_le ht with rfl | h
    · exact bottom (s :: w) n a X
    · have h : t ≤ w.length := by simp at h; omega
      rw [F.dotAt_above s w n a h, F.dotAt_above s w n a h, alongShift_cons_app]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((F.dotAt w _ (t, a)).naturality _).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (ih _ t a h _)).trans (Category.assoc _ _ _).symm)))

/-- Two dots of one line, one after the other. -/
theorem dotAt_comp_bottom (w : List L) (n a b : ℕ) (X : C n) :
    (F.dotAt w n (w.length, a)).app X ≫ (F.dotAt w n (w.length, b)).app X =
      (F.along w n).map ((F.dot n a).app X ≫ (F.shift n).map ((F.dot n b).app X)) ≫
        (F.alongShift w n).hom.app _ ≫ (F.alongShift w n).hom.app X := by
  rw [F.dotAt_bottom, F.dotAt_bottom, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((F.alongShift w n).hom.naturality ((F.dot n b).app X)).symm).trans (Category.assoc _ _ _)))

/-- The dots of a word commute. -/
theorem IsCompatible.dotAt_comm (hF : F.IsCompatible) : ∀ (w : List L) (n t t' a a' : ℕ),
    t ≤ w.length → t' ≤ w.length → ∀ X,
      (F.dotAt w n (t, a)).app X ≫ (F.dotAt w n (t', a')).app X =
        (F.dotAt w n (t', a')).app X ≫ (F.dotAt w n (t, a)).app X := by
  have bottom : ∀ (w : List L) (n t a a' : ℕ), t ≤ w.length → ∀ X,
      (F.dotAt w n (t, a')).app X ≫ (F.dotAt w n (w.length, a)).app X =
        (F.dotAt w n (w.length, a)).app X ≫ (F.dotAt w n (t, a')).app X := fun w n t a a' ht X => by
    rw [F.dotAt_bottom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((F.dotAt w n (t, a')).naturality _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hF.dotAt_shift w n t a' ht X)).trans (Category.assoc _ _ _).symm)))
  intro w
  induction w with
  | nil =>
    intro n t t' a a' ht ht' X
    obtain rfl : t = 0 := by simpa using ht
    exact (bottom [] n t' a a' ht' X).symm
  | cons s w ih =>
    intro n t t' a a' ht ht' X
    rcases eq_or_lt_of_le ht with rfl | h
    · exact (bottom (s :: w) n t' a a' ht' X).symm
    rcases eq_or_lt_of_le ht' with rfl | h'
    · exact bottom (s :: w) n t a' a ht X
    have h : t ≤ w.length := by simp at h; omega
    have h' : t' ≤ w.length := by simp at h'; omega
    rw [F.dotAt_above s w n a h, F.dotAt_above s w n a' h']
    exact ih _ t t' a a' h h' _

/-- A natural transformation between the functors of two middles, at every word below them. -/
def liftNat (F : StepFunctors K C next) {M M' : List L} {k : ℕ}
    (e : F.along M k ⟶ F.along M' k) : ∀ (A : List L) (n : ℕ), lastRow next A n = k →
      (F.along (A ++ M) n ⟶ F.along (A ++ M') n)
  | [], n, hA => (show n = k from hA) ▸ e
  | r :: A, n, hA => Functor.whiskerLeft (F.step r n) (liftNat F e A _ hA)

/-- A lifted natural transformation keeps the shift. -/
theorem liftNat_shift {M M' : List L} {k : ℕ} (e : F.along M k ⟶ F.along M' k)
    (he : ∀ X, e.app ((F.shift k).obj X) ≫ (F.alongShift M' k).hom.app X =
      (F.alongShift M k).hom.app X ≫ e.app X) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) X,
      (F.liftNat e A n hA).app ((F.shift n).obj X) ≫ (F.alongShift (A ++ M') n).hom.app X =
        (F.alongShift (A ++ M) n).hom.app X ≫ (F.liftNat e A n hA).app X
  | [], n, hA, X => by
    obtain rfl : n = k := hA
    exact he X
  | r :: A, n, hA, X => by
    simp only [List.cons_append, alongShift_cons_app]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((F.liftNat e A _ hA).naturality _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (liftNat_shift e he A _ hA _)).trans
          (Category.assoc _ _ _).symm)))

/-- A lifted natural transformation commutes with the dots above it. -/
theorem liftNat_above {M M' B : List L} {k : ℕ} (e : F.along (M ++ B) k ⟶ F.along (M' ++ B) k)
    (he : ∀ t a, t ≤ B.length → ∀ X, e.app X ≫ (F.dotAt (M' ++ B) k (t, a)).app X =
      (F.dotAt (M ++ B) k (t, a)).app X ≫ e.app X) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) X t a, t ≤ B.length →
      (F.liftNat e A n hA).app X ≫ (F.dotAt (A ++ (M' ++ B)) n (t, a)).app X =
        (F.dotAt (A ++ (M ++ B)) n (t, a)).app X ≫ (F.liftNat e A n hA).app X
  | [], n, hA, X, t, a, ht => by
    obtain rfl : n = k := hA
    exact he t a ht X
  | r :: A, n, hA, X, t, a, ht => by
    simp only [List.cons_append]
    rw [F.dotAt_above r _ n a (by simp; omega), F.dotAt_above r _ n a (by simp; omega)]
    exact liftNat_above e he A _ hA _ t a ht

/-- A lifted natural transformation that keeps the shift commutes with the dots below it. -/
theorem liftNat_below {R R' : List L} {k : ℕ} (e : F.along R k ⟶ F.along R' k)
    (he : ∀ X, e.app ((F.shift k).obj X) ≫ (F.alongShift R' k).hom.app X =
      (F.alongShift R k).hom.app X ≫ e.app X) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) X u a, u ≤ A.length →
      (F.liftNat e A n hA).app X ≫ (F.dotAt (A ++ R') n (R'.length + u, a)).app X =
        (F.dotAt (A ++ R) n (R.length + u, a)).app X ≫ (F.liftNat e A n hA).app X
  | [], n, hA, X, u, a, hu => by
    obtain rfl : n = k := hA
    obtain rfl : u = 0 := by simpa using hu
    simp only [List.nil_append, Nat.add_zero]
    show e.app X ≫ _ = _ ≫ e.app X
    rw [F.dotAt_bottom, F.dotAt_bottom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e.naturality _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he X)).trans (Category.assoc _ _ _).symm)))
  | r :: A, n, hA, X, u, a, hu => by
    rcases eq_or_lt_of_le hu with rfl | h
    · rw [show R'.length + (r :: A).length = (r :: A ++ R').length by simp; omega,
        show R.length + (r :: A).length = (r :: A ++ R).length by simp; omega,
        F.dotAt_bottom, F.dotAt_bottom]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((F.liftNat e (r :: A) n hA).naturality _).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (liftNat_shift e he (r :: A) n hA X)).trans
            (Category.assoc _ _ _).symm)))
    · have h : u ≤ A.length := by simp at h; omega
      simp only [List.cons_append]
      rw [F.dotAt_above r _ n a (by simp; omega), F.dotAt_above r _ n a (by simp; omega)]
      exact liftNat_below e he A _ hA _ u a h

/-- The system with other steps, the same shifts, dots and values. -/
abbrev withSteps (F : StepFunctors K C next) (next' : L' → ℕ → ℕ)
    (G : ∀ s n, C n ⥤ C (next' s n))
    (γ : ∀ s n, F.shift n ⋙ G s n ≅ G s n ⋙ F.shift _) : StepFunctors K C next' where
  step := G
  shift := F.shift
  stepShift := γ
  dot := F.dot
  value := F.value
  valueShift := F.valueShift

variable {next' : L' → ℕ → ℕ} {G : ∀ s n, C n ⥤ C (next' s n)}
  {γ : ∀ s n, F.shift n ⋙ G s n ≅ G s n ⋙ F.shift _} {r : L' → List L}

/-- A word of the other steps as the word of their refinements, given each step as the functor of
its refinement. -/
def refineIso (ψ : ∀ s B n, G s n ⋙ F.along B (next' s n) ≅ F.along (r s ++ B) n) :
    ∀ (A : List L') (n : ℕ), (F.withSteps next' G γ).along A n ≅ F.along (A.flatMap r) n
  | [], _ => Iso.refl _
  | s :: A, n => Functor.isoWhiskerLeft (G s n) (refineIso ψ A _) ≪≫ ψ s (A.flatMap r) n

variable (ψ : ∀ s B n, G s n ⋙ F.along B (next' s n) ≅ F.along (r s ++ B) n)
  (hψ : ∀ s B n X, (ψ s B n).hom.app ((F.shift n).obj X) ≫ (F.alongShift (r s ++ B) n).hom.app X =
    ((F.along B _).map ((γ s n).hom.app X) ≫ (F.alongShift B _).hom.app ((G s n).obj X)) ≫
      (ψ s B n).hom.app X)
  (hd : ∀ s B n t a, t ≤ B.length → ∀ X,
    (ψ s B n).hom.app X ≫ (F.dotAt (r s ++ B) n (t, a)).app X =
      (F.dotAt B _ (t, a)).app ((G s n).obj X) ≫ (ψ s B n).hom.app X)

include hψ in
/-- Refinement keeps the shift. -/
theorem refineIso_shift : ∀ (A : List L') (n : ℕ) X,
    (refineIso (γ := γ) ψ A n).hom.app ((F.shift n).obj X) ≫
      (F.alongShift (A.flatMap r) n).hom.app X =
        ((F.withSteps next' G γ).alongShift A n).hom.app X ≫ (refineIso (γ := γ) ψ A n).hom.app X
  | [], n, X => (Category.id_comp _).trans (Category.comp_id _).symm
  | s :: A, n, X => by
    rw [alongShift_cons_app]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ s (A.flatMap r) n X)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((refineIso (γ := γ) ψ A _).hom.naturality _).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (refineIso_shift A _ _)).trans
            (Category.assoc _ _ _).symm))))).trans (Category.assoc _ _ _))))

include hψ hd in
/-- **Refinement carries the dots at a line to those at the same line.** -/
theorem refine_dotAt : ∀ (A S : List L') (n : ℕ) (a : ℕ) X,
    (refineIso (γ := γ) ψ (A ++ S) n).hom.app X ≫
        (F.dotAt ((A ++ S).flatMap r) n ((S.flatMap r).length, a)).app X =
      ((F.withSteps next' G γ).dotAt (A ++ S) n (S.length, a)).app X ≫
        (refineIso (γ := γ) ψ (A ++ S) n).hom.app X
  | [], S, n, a, X => by
    rw [List.nil_append, F.dotAt_bottom, (F.withSteps next' G γ).dotAt_bottom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((refineIso (γ := γ) ψ S n).hom.naturality _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (refineIso_shift ψ hψ S n X)).trans (Category.assoc _ _ _).symm)))
  | s :: A, S, n, a, X => by
    rw [List.cons_append, (F.withSteps next' G γ).dotAt_above s (A ++ S) n a (by simp)]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (hd s ((A ++ S).flatMap r) n _ a (by simp) X)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (refine_dotAt A S _ a _)).trans
        (Category.assoc _ _ _))))

end StepFunctors

end Diagram
