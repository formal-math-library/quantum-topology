/-
Matrices of morphisms given on numbered states.
-/
import Canon.ClarkMorrisonWalker.StepEntry

/-!
# Matrices of morphisms given on numbered states

A family of morphisms on numbers of states is spread to all pairs of states; the entries of the
differential of a cube are then read from a table of its edges.

## Main definitions and results

* `ClarkMorrisonWalker.spread`: the spread family.
* `ClarkMorrisonWalker.edgeMap_edge`, `ClarkMorrisonWalker.edgeMap_eq_zero`: the entries of the
  differential at an edge and elsewhere.
-/

noncomputable section

open CategoryTheory

namespace ClarkMorrisonWalker

variable {A B : Type} {C : Type*} [Category C] [Preadditive C] {X : A → C} {Y : B → C} {n m : ℕ}
  {p : Fin n → A} {q : Fin m → B}

open Classical in
/-- The matrix on all states of a family given on their numbers. -/
def spread (p : Fin n → A) (q : Fin m → B) (M : ∀ i j, X (p i) ⟶ Y (q j)) (a : A) (b : B) :
    X a ⟶ Y b :=
  ∑ i, ∑ j, if h : p i = a ∧ q j = b then
    eqToHom (congrArg X h.1.symm) ≫ M i j ≫ eqToHom (congrArg Y h.2) else 0

/-- The spread matrix at numbered states. -/
theorem spread_apply (hp : Function.Injective p) (hq : Function.Injective q)
    (M : ∀ i j, X (p i) ⟶ Y (q j)) (i : Fin n) (j : Fin m) :
    spread p q M (p i) (q j) = M i j := by
  rw [spread, Finset.sum_eq_single i ?_ (by simp), Finset.sum_eq_single j ?_ (by simp)]
  · simp
  · exact fun k _ hk => dif_neg fun h => hk (hq h.2)
  · exact fun k _ hk => Finset.sum_eq_zero fun l _ => dif_neg fun h => hk (hp h.1)

/-- A sum over states is a sum over their numbers. -/
theorem sum_numbered {M : Type*} [AddCommMonoid M] [Fintype A] (hp : Function.Bijective p)
    (F : A → M) : ∑ a, F a = ∑ i, F (p i) :=
  (Fintype.sum_equiv (Equiv.ofBijective p hp) _ _ fun _ => rfl).symm

/-- A sum over the states in a layer is the sum over all if nothing lies outside. -/
theorem sum_layer {M : Type*} [AddCommMonoid M] [Fintype A] {P : A → Prop}
    [Fintype {a // P a}] (F : A → M) (h : ∀ a, ¬ P a → F a = 0) :
    ∑ t : {a // P a}, F t.1 = ∑ a, F a := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) F]
  exact Finset.sum_filter_of_ne fun a _ ha => by_contra fun hP => ha (h a hP)

variable {R : Type} [CommRing R] {ω : Rˣ} {D : Diagram.PD} {o : D.Orientation}

/-- **An entry of the differential of a cube along an edge**: the signed saddle. -/
theorem edgeMap_edge {s t : D.State} {c : D.Crossing} (hc : s c = false)
    (ht : t = Function.update s c true) :
    D.edgeMap o R ω s t =
      (-1 : R) ^ D.laterDisoriented o s c • DisCob.ofSurface (D.saddleSurface o s t) := by
  rw [Diagram.PD.edgeMap, Finset.sum_eq_single c ?_ (by simp), if_pos ⟨hc, ht⟩]
  rintro d - hd
  refine if_neg fun ⟨hd', e⟩ => hd ?_
  by_contra hne
  have := congrFun (ht.symm.trans e) d
  rw [Function.update_self, Function.update_of_ne hne, hd'] at this
  exact Bool.false_ne_true this

/-- Away from the edges the differential of a cube has no entries. -/
theorem edgeMap_eq_zero {s t : D.State}
    (h : ¬ ∃ c, s c = false ∧ t = Function.update s c true) : D.edgeMap o R ω s t = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg fun hc => h ⟨c, hc⟩

end ClarkMorrisonWalker

end
