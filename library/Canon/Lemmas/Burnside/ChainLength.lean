/-
Sequences of composable non-identity morphisms.
-/
import Canon.Burnside.ChainLength
import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.Card
import Canon.Lemmas.Burnside.CubeOrder

/-!
# Sequences of composable non-identity morphisms

Basic facts about the predicate `Burnside.NoIdentity` on sequences of composable morphisms,
and about categories in which such sequences have bounded length: there, a composite of two
non-identity morphisms is never an identity, so that two consecutive morphisms of a sequence
without identities may be composed.

## Main results

* `Burnside.noIdentity_comp`: a concatenation has no identities iff its two parts have none.
* `Burnside.ChainLengthLE.comp_ne_eqToHom`: a composite of two non-identity morphisms is not
  an identity.
* `Burnside.ChainLengthLE.noIdentity_contract`: composing two consecutive morphisms of a
  sequence without identities gives a sequence without identities.
* `Burnside.chainLengthLE_cube`: in the cube category `2^n` the sequences of composable
  non-identity morphisms have length at most `n`.
* `Burnside.chainLengthLE_of_strictMono`: the same bound for a partially ordered set with a
  strictly monotone rank with values at most `n`.
-/

universe v u

open CategoryTheory

namespace Burnside

attribute [local instance] Burnside.Cube.homOrder

variable {C : Type u} [Category.{v} C]

/-- The empty sequence contains no identity. -/
theorem noIdentity_nil (x : C) : NoIdentity (Quiver.Path.nil : Quiver.Path x x) := by
  rw [NoIdentity]
  exact trivial

/-- A sequence with one more morphism contains no identity iff the shorter sequence contains
none and the added morphism is not one. -/
theorem noIdentity_cons {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) :
    NoIdentity (p.cons f) ↔ NoIdentity p ∧ ∀ h, f ≠ eqToHom h := by
  rw [NoIdentity]

/-- A concatenation of two sequences contains no identity iff neither sequence does. -/
theorem noIdentity_comp {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    NoIdentity (p.comp q) ↔ NoIdentity p ∧ NoIdentity q := by
  induction q with
  | nil => exact (and_iff_left (noIdentity_nil _)).symm
  | cons q e ih => rw [Quiver.Path.comp_cons, noIdentity_cons, noIdentity_cons, ih, and_assoc]

/-- The sequence of one morphism contains no identity iff the morphism is not one. -/
theorem noIdentity_toPath {x y : C} (f : x ⟶ y) : NoIdentity f.toPath ↔ ∀ h, f ≠ eqToHom h :=
  (noIdentity_cons _ f).trans (and_iff_right (noIdentity_nil _))

/-- The sequence `f, g, f, g, …` of `2 * n` morphisms, for `f : x ⟶ y` and `g : y ⟶ x`. -/
def alternatingPath {x y : C} (f : x ⟶ y) (g : y ⟶ x) : ℕ → Quiver.Path x x
  | 0 => Quiver.Path.nil
  | n + 1 => ((alternatingPath f g n).cons f).cons g

/-- The alternating sequence of `2 * n` morphisms has length `2 * n`. -/
theorem length_alternatingPath {x y : C} (f : x ⟶ y) (g : y ⟶ x) (n : ℕ) :
    (alternatingPath f g n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (alternatingPath f g n).length + 1 + 1 = 2 * (n + 1)
    omega

/-- The alternating sequence of two non-identity morphisms contains no identity. -/
theorem noIdentity_alternatingPath {x y : C} (f : x ⟶ y) (g : y ⟶ x)
    (hf : ∀ h, f ≠ eqToHom h) (hg : ∀ h, g ≠ eqToHom h) (n : ℕ) :
    NoIdentity (alternatingPath f g n) := by
  induction n with
  | zero => exact noIdentity_nil x
  | succ n ih => exact (noIdentity_cons _ g).2 ⟨(noIdentity_cons _ f).2 ⟨ih, hf⟩, hg⟩

/-- In a category whose sequences of composable non-identity morphisms have bounded length,
two composable non-identity morphisms do not return to their starting point; in particular
their composite is not an identity. Otherwise the two morphisms could be repeated to give
arbitrarily long sequences. -/
theorem ChainLengthLE.comp_ne_eqToHom {m : ℕ} (hC : ChainLengthLE C m) {x y z : C} (f : x ⟶ y)
    (g : y ⟶ z) (hf : ∀ h, f ≠ eqToHom h) (hg : ∀ h, g ≠ eqToHom h) :
    ∀ h, f ≫ g ≠ eqToHom h := by
  intro h
  subst h
  have hlen := hC (alternatingPath f g (m + 1)) (noIdentity_alternatingPath f g hf hg (m + 1))
  rw [length_alternatingPath] at hlen
  omega

/-- In a category whose sequences of composable non-identity morphisms have bounded length,
composing two consecutive morphisms of a sequence without identities gives a sequence without
identities. -/
theorem ChainLengthLE.noIdentity_contract {m : ℕ} (hC : ChainLengthLE C m) {w x y z z' : C}
    (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z') :
    NoIdentity ((p.cons f).comp (g.toPath.comp q)) → NoIdentity ((p.cons (f ≫ g)).comp q) := by
  rw [noIdentity_comp, noIdentity_comp, noIdentity_comp, noIdentity_toPath, noIdentity_cons,
    noIdentity_cons]
  rintro ⟨⟨hp, hf⟩, hg, hq⟩
  exact ⟨⟨hp, hC.comp_ne_eqToHom f g hf hg⟩, hq⟩

/-- The number of coordinates equal to `1` of a vertex of the cube. -/
def Cube.weight {n : ℕ} (v : Cube n) : ℕ :=
  (Finset.univ.filter fun i => v.vertex i = true).card

theorem Cube.weight_le {n : ℕ} (v : Cube n) : v.weight ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A non-identity morphism of the cube category lowers the number of coordinates `1`. -/
theorem Cube.weight_lt_of_hom {n : ℕ} {v w : Cube n} (f : v ⟶ w) (hf : ∀ h, f ≠ eqToHom h) :
    w.weight < v.weight := by
  have hle : ∀ i, w.vertex i ≤ v.vertex i := leOfHom f
  have hne : v ≠ w := fun h => hf h (Subsingleton.elim _ _)
  have hex : ∃ i, w.vertex i ≠ v.vertex i := by
    by_contra hcon
    refine hne ?_
    obtain ⟨v⟩ := v
    obtain ⟨w⟩ := w
    have hvw : v = w := funext fun i => by
      by_contra hi
      exact hcon ⟨i, fun h => hi h.symm⟩
    rw [hvw]
  obtain ⟨i, hi⟩ := hex
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun hEq => ?_⟩)
  · rw [Finset.mem_filter] at hj ⊢
    have := hle j
    rw [hj.2] at this
    exact ⟨hj.1, top_le_iff.1 this⟩
  · have hiv : v.vertex i = true := by
      have := hle i
      revert this hi
      generalize v.vertex i = a
      generalize w.vertex i = b
      revert a b
      decide
    have hmem : i ∈ Finset.univ.filter fun j => v.vertex j = true :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hiv⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hi (hmem.2.trans hiv.symm)

/-- Along a sequence of composable non-identity morphisms of the cube category, the number of
coordinates `1` drops by at least the length of the sequence. -/
theorem Cube.weight_add_length_le {n : ℕ} {v w : Cube n} (p : Quiver.Path v w)
    (hp : NoIdentity p) : w.weight + p.length ≤ v.weight := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih =>
    rw [noIdentity_cons] at hp
    have h₁ := ih hp.1
    have h₂ := Cube.weight_lt_of_hom f hp.2
    rw [Quiver.Path.length_cons]
    omega

/-- In the cube category `2^n` every sequence of composable non-identity morphisms has length
at most `n`. -/
theorem chainLengthLE_cube (n : ℕ) : ChainLengthLE (Cube n) n := by
  intro v w p hp
  have h₁ := Cube.weight_add_length_le p hp
  have h₂ := Cube.weight_le v
  omega

/-- A non-identity morphism of a partially ordered set goes to a strictly larger element. -/
theorem lt_of_hom_of_ne_eqToHom {P : Type u} [PartialOrder P] {x y : P} (f : x ⟶ y)
    (hf : ∀ h, f ≠ eqToHom h) : x < y :=
  lt_of_le_of_ne (leOfHom f) fun h => hf h (Subsingleton.elim _ _)

/-- Along a sequence of composable non-identity morphisms of a partially ordered set, a
strictly monotone rank grows at least by the length of the sequence. -/
theorem rank_add_length_le_of_strictMono {P : Type u} [PartialOrder P] (r : P → ℕ)
    (hr : StrictMono r) {x y : P} (p : Quiver.Path x y) (hp : NoIdentity p) :
    r x + p.length ≤ r y := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih =>
    rw [noIdentity_cons] at hp
    have h₁ := ih hp.1
    have h₂ := hr (lt_of_hom_of_ne_eqToHom f hp.2)
    rw [Quiver.Path.length_cons]
    omega

/-- In a partially ordered set with a strictly monotone rank with values at most `n`, every
sequence of composable non-identity morphisms has length at most `n`. -/
theorem chainLengthLE_of_strictMono {P : Type u} [PartialOrder P] (r : P → ℕ)
    (hr : StrictMono r) {n : ℕ} (hn : ∀ x, r x ≤ n) : ChainLengthLE P n := by
  intro x y p hp
  have h₁ := rank_add_length_le_of_strictMono r hr p hp
  have h₂ := hn y
  omega

/-- In the chain `0 < 1 < ⋯ < n` every sequence of composable non-identity morphisms has
length at most `n`. -/
theorem chainLengthLE_fin (n : ℕ) : ChainLengthLE (Fin (n + 1)) n :=
  chainLengthLE_of_strictMono (fun i => i.val) (fun _ _ h => h) fun i => Nat.lt_succ_iff.1 i.isLt

/-- A category with a non-identity endomorphism has sequences of composable non-identity
morphisms of every length. -/
theorem not_chainLengthLE_of_endo {x : C} (f : x ⟶ x) (hf : f ≠ 𝟙 x) (m : ℕ) :
    ¬ ChainLengthLE C m := by
  intro hC
  have hf' : ∀ h : x = x, f ≠ eqToHom h := fun _ => hf
  have hlen := hC (alternatingPath f f (m + 1)) (noIdentity_alternatingPath f f hf' hf' (m + 1))
  rw [length_alternatingPath] at hlen
  omega

end Burnside
