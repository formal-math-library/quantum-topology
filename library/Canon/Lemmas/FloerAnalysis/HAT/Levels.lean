/-
Levels of the generators from a count that vanishes on periodic classes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence

/-!
# Existence of levels

When the total multiplicity at a finite set of marked points vanishes on the periodic classes,
corrected by the common multiplicity at the basepoints, it is the difference of one integer
function of the generators: the level by which the hat complex is filtered.  Classes compose and
invert and the multiplicities follow, so the generators joined by classes of equal multiplicity at
all the basepoints form components, and on each component the function is fixed by its value at
one generator.

## Main results

* `FloerAnalysis.exists_potential_of_pairs`: a relation with values that is closed under
  composition and inversion and is zero on loops is a difference.
* `FloerAnalysis.exists_level`: the level.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.WhitneyPath

namespace FloerAnalysis

/-- A relation with values in a group that composes additively, inverts by negation and has only
the value zero on loops is the difference of a function. -/
theorem exists_potential_of_pairs {G V : Type*} [AddCommGroup V] {R : G → G → V → Prop}
    (htrans : ∀ {x y z v v'}, R x y v → R y z v' → R x z (v + v'))
    (hsymm : ∀ {x y v}, R x y v → R y x (-v)) (hloop : ∀ {x v}, R x x v → v = 0) :
    ∃ A : G → V, ∀ x y v, R x y v → v = A x - A y := by
  classical
  let s : Setoid G :=
    { r := fun x y => x = y ∨ ∃ v, R x y v
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := fun {x y} h => h.imp Eq.symm fun ⟨v, hv⟩ => ⟨-v, hsymm hv⟩
          trans := fun {x y z} h h' => by
            rcases h with rfl | ⟨v, hv⟩
            · exact h'
            rcases h' with rfl | ⟨v', hv'⟩
            · exact Or.inr ⟨v, hv⟩
            exact Or.inr ⟨v + v', htrans hv hv'⟩ } }
  let rep : G → G := fun x => (⟦x⟧ : Quotient s).out
  let A : G → V := fun x => if h : ∃ v, R x (rep x) v then h.choose else 0
  refine ⟨A, fun x y v hv => ?_⟩
  have key : ∀ z, (∃ v, R z z v) → R z (rep z) (A z) := fun z hz => by
    have h : ∃ v, R z (rep z) v := by
      rcases (Quotient.mk_out (s := s) z : _ ∨ _) with h | ⟨v, hv⟩
      · simpa only [rep, h] using hz
      · exact ⟨-v, hsymm hv⟩
    simpa only [A, dif_pos h] using h.choose_spec
  have hrep : rep y = rep x :=
    congrArg Quotient.out (Quotient.sound (s := s) (Or.inr ⟨_, hsymm hv⟩))
  have hx := key x ⟨_, htrans hv (hsymm hv)⟩
  have hy := key y ⟨_, htrans (hsymm hv) hv⟩
  rw [hrep] at hy
  have h0 := hloop (htrans (htrans hv hy) (hsymm hx))
  rwa [← sub_eq_add_neg, add_sub_assoc, ← neg_sub (A x) (A y), ← sub_eq_add_neg, sub_eq_zero] at h0

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b : Fin d → Set S} {w : Fin k → S}

/-- **Existence of a level.**  When every class from a generator to itself with one multiplicity
`c` at all basepoints has total multiplicity `|z| c` at the marked points `z`, some integer
function of the generators has, along every class with one multiplicity `c` at all basepoints,
the increase from end to start equal to the total multiplicity at `z` less `|z| c`. -/
theorem exists_level (z : Finset S) (hwoff : ∀ i j, w i ∉ a j ∧ w i ∉ b j)
    (hzoff : ∀ p ∈ z, ∀ j, p ∉ a j ∧ p ∉ b j)
    (hper : ∀ (x : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) (c : ℤ) (n : S → ℤ),
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ c) →
      (∀ p ∈ z, HasClassMultiplicity SymmetricProductSpace.mk a b p φ (n p)) →
      ∑ p ∈ z, n p - z.card * c = 0) :
    ∃ A : ↥(torus a ∩ torus b) → ℤ, ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (c : ℤ) (n : S → ℤ),
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ c) →
      (∀ p ∈ z, HasClassMultiplicity SymmetricProductSpace.mk a b p φ (n p)) →
      ∑ p ∈ z, n p - z.card * c = A x - A y := by
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := SymmetricProductSpace.mk_eq_mk_iff (S := S) (d := d)
  let R : ↥(torus a ∩ torus b) → ↥(torus a ∩ torus b) → ℤ → Prop := fun x y v =>
    ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (c : ℤ) (n : S → ℤ),
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ c) ∧
      (∀ p ∈ z, HasClassMultiplicity SymmetricProductSpace.mk a b p φ (n p)) ∧
      v = ∑ p ∈ z, n p - z.card * c
  obtain ⟨A, hA⟩ : ∃ A : ↥(torus a ∩ torus b) → ℤ, ∀ x y v, R x y v → v = A x - A y := by
    refine exists_potential_of_pairs (R := R) ?_ ?_ ?_
    · rintro x y r _ _ ⟨φ, c, n, hc, hn, rfl⟩ ⟨ψ, c', n', hc', hn', rfl⟩
      set χ := (classEquiv x.2 r.2).symm
        (Path.Homotopic.Quotient.trans (classEquiv x.2 y.2 φ) (classEquiv y.2 r.2 ψ))
      have hadd : ∀ {p : S}, (∀ j, p ∉ a j ∧ p ∉ b j) → ∀ {i i'},
          HasClassMultiplicity SymmetricProductSpace.mk a b p φ i →
          HasClassMultiplicity SymmetricProductSpace.mk a b p ψ i' →
          HasClassMultiplicity SymmetricProductSpace.mk a b p χ (i + i') := by
        intro p hp i i' hi hi'
        obtain ⟨l, hl⟩ := CLS.exists_hasClassMultiplicity (fun j => (hp j).1) (fun j => (hp j).2) χ
        rwa [← hasClassMultiplicity_trans hq hfib (fun j => (hp j).1) (fun j => (hp j).2)
          x.2 y.2 r.2 (Equiv.apply_symm_apply _ _) hi hi' hl]
      refine ⟨χ, c + c', fun p => n p + n' p, fun i => hadd (hwoff i) (hc i) (hc' i),
        fun p hp => hadd (hzoff p hp) (hn p hp) (hn' p hp), ?_⟩
      rw [Finset.sum_add_distrib]
      ring
    · rintro x y _ ⟨φ, c, n, hc, hn, rfl⟩
      set ψ := (classEquiv y.2 x.2).symm (Path.Homotopic.Quotient.symm (classEquiv x.2 y.2 φ))
      have hneg : ∀ {p : S}, (∀ j, p ∉ a j ∧ p ∉ b j) → ∀ {i},
          HasClassMultiplicity SymmetricProductSpace.mk a b p φ i →
          HasClassMultiplicity SymmetricProductSpace.mk a b p ψ (-i) := by
        intro p hp i hi
        obtain ⟨l, hl⟩ := CLS.exists_hasClassMultiplicity (fun j => (hp j).1) (fun j => (hp j).2) ψ
        rwa [← hasClassMultiplicity_symm hq hfib (fun j => (hp j).1) (fun j => (hp j).2)
          x.2 y.2 (Equiv.apply_symm_apply _ _) hi hl]
      refine ⟨ψ, -c, fun p => -n p, fun i => hneg (hwoff i) (hc i),
        fun p hp => hneg (hzoff p hp) (hn p hp), ?_⟩
      rw [Finset.sum_neg_distrib]
      ring
    · rintro x _ ⟨φ, c, n, hc, hn, rfl⟩
      exact hper x φ c n hc hn
  exact ⟨A, fun x y φ c n hc hn => hA x y _ ⟨φ, c, n, hc, hn, rfl⟩⟩

end FloerAnalysis
