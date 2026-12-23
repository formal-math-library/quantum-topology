import Canon.Lemmas.ComplementaryLemmas.SingularTheory.Cup
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.Theory
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The cup product of singular cohomology in all integral degrees

The groups of negative degree are trivial; in the other degrees we use the relative singular
cohomology of a pair, and the cup product of absolute classes.

## Main definitions

* `ComplementaryLemmas.SingularTheory.groups R`: the groups with coefficients in `R`.
* `ComplementaryLemmas.SingularTheory.mul R`: the cup product.
-/

universe u

open CategoryTheory Opposite TopPair AlgebraicTopology

namespace ComplementaryLemmas.SingularTheory

variable (R : Type u) [CommRing R]

/-- Singular cohomology in all integral degrees; it is trivial in negative degrees. -/
noncomputable def groups : ℤ → TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}
  | .ofNat n => group R n
  | .negSucc _ => (Functor.const _).obj (.of PUnit)

/-- The groups of negative degree are trivial. -/
instance (n : ℕ) (P : TopPair.{u}ᵒᵖ) : Subsingleton ((groups R (.negSucc n)).obj P) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A map between trivial groups is an isomorphism. -/
theorem isIso_of_subsingleton {G H : AddCommGrpCat.{u}} [Subsingleton G] [Subsingleton H]
    (f : G ⟶ H) : IsIso f :=
  (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The cup product of absolute classes. -/
noncomputable def cupHom (S : TopCat.{u}) {p q N : ℕ} (h : p + q = N) :
    (group R p).obj (op (incl.obj S)) →+ (group R q).obj (op (incl.obj S)) →+
      (group R N).obj (op (incl.obj S)) :=
  AddMonoidHom.mk' (fun x => (cup R (im (incl.obj S)) h x).toAddMonoidHom) fun x y =>
    AddMonoidHom.ext fun z => LinearMap.congr_fun (map_add (cup R (im (incl.obj S)) h) x y) z

/-- The group of degree `n` of a space. -/
noncomputable abbrev absolute (n : ℤ) (S : TopCat.{u}) : AddCommGrpCat.{u} :=
  (groups R n).obj (op (incl.obj S))

/-- The cup product in all degrees. -/
noncomputable def mul (S : TopCat.{u}) : ∀ {n m k : ℤ}, n + m = k →
    (absolute R n S →+ absolute R m S →+ absolute R k S)
  | .ofNat _, .ofNat _, .ofNat _, h => cupHom R S (Int.ofNat.inj h)
  | .ofNat _, .ofNat _, .negSucc _, _ => 0
  | .ofNat _, .negSucc _, _, _ => 0
  | .negSucc _, _, _, _ => 0

variable {R} {S : TopCat.{u}}

/-- A sum of natural degrees is natural. -/
theorem exists_eq_ofNat {p q : ℕ} {k : ℤ} (h : Int.ofNat p + Int.ofNat q = k) :
    ∃ N, k = .ofNat N :=
  ⟨p + q, h.symm⟩

/-- A class of negative degree vanishes. -/
theorem eq_zero (n : ℕ) (x : absolute R (.negSucc n) S) : x = 0 :=
  Subsingleton.elim _ _

/-- Associativity. -/
theorem mul_assoc' : ∀ {n m l nm ml k : ℤ} (h₁ : n + m = nm) (h₂ : nm + l = k) (h₃ : m + l = ml)
    (h₄ : n + ml = k) (x : absolute R n S) (y : absolute R m S) (z : absolute R l S),
    mul R S h₂ (mul R S h₁ x y) z = mul R S h₄ x (mul R S h₃ y z) := by
  rintro (p | p) (q | q) (r | r) pq qr N h₁ h₂ h₃ h₄ x y z
  · obtain ⟨pq, rfl⟩ := exists_eq_ofNat h₁
    obtain ⟨qr, rfl⟩ := exists_eq_ofNat h₃
    obtain ⟨N, rfl⟩ := exists_eq_ofNat h₂
    exact cup_assoc (Int.ofNat.inj h₁) (Int.ofNat.inj h₂) (Int.ofNat.inj h₃) (Int.ofNat.inj h₄)
      x y z
  · rw [eq_zero r z]
    simp only [map_zero]
  · rw [eq_zero q y]
    simp only [map_zero, AddMonoidHom.zero_apply]
  · rw [eq_zero q y]
    simp only [map_zero, AddMonoidHom.zero_apply]
  all_goals
    rw [eq_zero p x]
    simp only [map_zero, AddMonoidHom.zero_apply]

/-- Graded commutativity. -/
theorem mul_comm' : ∀ {n m k : ℤ} (h : n + m = k) (h' : m + n = k) (x : absolute R n S)
    (y : absolute R m S), mul R S h x y = ((n * m).negOnePow : ℤ) • mul R S h' y x := by
  rintro (p | p) (q | q) N h h' x y
  · obtain ⟨N, rfl⟩ := exists_eq_ofNat h
    have e : ((Int.ofNat p * Int.ofNat q).negOnePow : ℤ) = (-1) ^ (p * q) :=
      Int.coe_negOnePow_natCast (p * q)
    rw [e]
    exact cup_comm (Int.ofNat.inj h) (Int.ofNat.inj h') x y
  · rw [eq_zero q y]
    simp only [map_zero, AddMonoidHom.zero_apply, smul_zero]
  all_goals
    rw [eq_zero p x]
    simp only [map_zero, AddMonoidHom.zero_apply, smul_zero]

/-- Naturality. -/
theorem map_mul' {T : TopCat.{u}} (f : S ⟶ T) : ∀ {n m k : ℤ} (h : n + m = k) (x : absolute R n T)
    (y : absolute R m T), ((groups R k).map (incl.map f).op).hom (mul R T h x y) =
      mul R S h (((groups R n).map (incl.map f).op).hom x)
        (((groups R m).map (incl.map f).op).hom y) := by
  rintro (p | p) (q | q) N h x y
  · obtain ⟨N, rfl⟩ := exists_eq_ofNat h
    exact map_cup (Int.ofNat.inj h) f.hom (mapsTo_im (incl.map f)) x y
  · rw [eq_zero q y]
    simp only [map_zero]
  all_goals
    rw [eq_zero p x]
    simp only [map_zero, AddMonoidHom.zero_apply]

end ComplementaryLemmas.SingularTheory
