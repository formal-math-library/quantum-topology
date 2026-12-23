import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Tactic.Abel
import Mathlib.Tactic.PNatToNat

/-!
# Congruence filtrations of monoids

Filtrations by congruences with group quotients in which the degrees of commutators add, and their
associated graded Lie ring.

## Main definitions

* `CongruenceFiltration M`: a congruence filtration of the monoid `M`.
* `CongruenceFiltration.AssociatedGraded T`: its associated graded Lie ring.
-/

noncomputable section

open scoped commutatorElement

/-- A congruence filtration of a monoid `M`: congruences `rel k`, finer as `k` grows, such that the
quotients `M / rel k` with `k ≥ 1` are groups and, with `C k` the class of `1` for `rel k`, elements
of `C i` and `C j`, where `i, j ≥ 1`, commute modulo `rel (i + j)`.

Habiro's example is the monoid `C(Σ)` of the homology cobordisms of a surface, with the
`A_k`-equivalences: `C k` is his `C_k(Σ)` and `gradedPiece k` his `C̄_k(Σ)`.  There the laws are
theorems: for a surface with one boundary curve, of any genus, these equivalences are the relations
of exactly one congruence filtration, by
`Supplements.HomologyCobordism.existsUnique_congruenceFiltration`.  A homology cobordism need not
be `A₁`-equivalent to the product, so `rel 1` need not be total; on the submonoid `C_1(Σ)` it is.

On a group `G` the congruence filtrations are the descending series `G ⊇ G₁ ⊇ G₂ ⊇ ⋯` of normal
subgroups with `[G_i, G_j] ⊆ G_{i + j}`, where `rel k` is congruence modulo `G_k`
(`CongruenceFiltration.exists_rel_eq_iff`).  Those with `G = G₁` are the N-series of `G`.  With
`G₀ = G` these series are the extended N-series of Habiro and Massuyeau.

See more: habiro-claspers p.78
See more: standard notion (Lazard's N-series of a group, here for a monoid and congruences)
See more: cdm-vassiliev-book p.353 ; cdm-vassiliev-book p.352
Convention: monoid and congruences are arbitrary, with groups as quotients: on a group these are the N-series, save that `G₁` may be smaller than `G`. Homology cobordisms are an example, by `existsUnique_congruenceFiltration`: what the sources prove of them is an axiom here. Index 0 is the total congruence. In full: monoid and congruences are arbitrary: what the sources prove for homology cobordisms (the descent, the group quotients, the degrees of commutators) are the axioms, and theirs are an example, by `existsUnique_congruenceFiltration`; index 0, outside their range, is the total congruence. A monoid takes the place of the group of an N-series, and congruences that of its subgroups, but the quotients must be groups. On a group these are the congruences modulo the subgroups of such a series, which are normal, save that `G₁` may be smaller than `G`. -/
structure CongruenceFiltration (M : Type*) [Monoid M] where
  /-- `rel k`: Habiro's `A_k`-equivalence, and congruence modulo `G_k`. -/
  rel : ℕ → Con M
  /-- At the index 0, outside the source's range, everything is equivalent. -/
  rel_zero : rel 0 = ⊤
  /-- `C_k ⊇ C_{k+1}`: `A_{k+1}`-equivalence implies `A_k`-equivalence. -/
  rel_antitone : Antitone rel
  /-- The quotient monoid `M / A_{k+1}` is a group. -/
  isUnit : ∀ (k : ℕ) (x : (rel (k + 1)).Quotient), IsUnit x
  /-- `[C_{i+1}, C_{j+1}] ⊆ C_{i+j+2}`: `x ~_{i+1} 1` and `y ~_{j+1} 1` give `xy ~_{i+j+2} yx`. -/
  rel_mul_comm : ∀ (i j : ℕ) (x y : M), rel (i + 1) x 1 → rel (j + 1) y 1 →
    rel (i + j + 2) (x * y) (y * x)

namespace CongruenceFiltration

variable {M : Type*} [Monoid M] (T : CongruenceFiltration M)

/-- The quotient map `M → (M / A_{k+1})ˣ` for `k ≥ 1`: the class of `x`, a unit since
`M / A_{k+1}` is a group. Its underlying element of `M / A_{k+1}` is the class of `x`. -/
noncomputable def unitsMk (k : ℕ+) : M →* (T.rel ((k : ℕ) + 1)).Quotientˣ :=
  IsUnit.liftRight (T.rel ((k : ℕ) + 1)).mk' fun _ => T.isUnit k _

namespace Aux

/-- Every unit of `M / A_{n+1}` is the class of an element of `M`. -/
theorem unitsMk_surjective (n : ℕ+) : Function.Surjective (T.unitsMk n) := fun u => by
  obtain ⟨x, hx⟩ := (T.rel ((n : ℕ) + 1)).mk'_surjective u
  exact ⟨x, Units.ext hx⟩

/-- `g ∈ (M / A_{n+1})ˣ` has depth `p` when it is the class of an element `A_p`-equivalent to `1`. -/
def Deep (n p : ℕ+) (g : (T.rel ((n : ℕ) + 1)).Quotientˣ) : Prop :=
  ∃ x : M, T.unitsMk n x = g ∧ T.rel p x 1

variable {T}

/-- Two elements have the same class in `(M / A_{n+1})ˣ` iff they are `A_{n+1}`-equivalent. -/
theorem unitsMk_eq_iff {n : ℕ+} {x y : M} :
    T.unitsMk n x = T.unitsMk n y ↔ T.rel ((n : ℕ) + 1) x y :=
  Units.ext_iff.trans (Con.eq _)

/-- `1` has every depth. -/
theorem deep_one (n p : ℕ+) : Deep T n p 1 :=
  ⟨1, map_one _, (T.rel p).refl 1⟩

/-- Elements of depths `p` and `q` commute modulo `A_{n+1}` when `n + 1 ≤ p + q`. -/
theorem Deep.mul_comm {n p q : ℕ+} {g h : (T.rel ((n : ℕ) + 1)).Quotientˣ} (hg : Deep T n p g)
    (hh : Deep T n q h) (hpq : (n : ℕ) + 1 ≤ p + q) : g * h = h * g := by
  obtain ⟨x, rfl, hx⟩ := hg
  obtain ⟨y, rfl, hy⟩ := hh
  have hp := p.pos
  have hq := q.pos
  have hc := T.rel_mul_comm (p - 1) (q - 1) x y (T.rel_antitone (by omega) hx)
    (T.rel_antitone (by omega) hy)
  rw [← map_mul, ← map_mul, unitsMk_eq_iff]
  exact T.rel_antitone (by omega) hc

/-- The commutator of elements of depths `p` and `q` has depth `p + q`. -/
theorem Deep.commutatorElement {n p q : ℕ+} {g h : (T.rel ((n : ℕ) + 1)).Quotientˣ}
    (hg : Deep T n p g) (hh : Deep T n q h) : Deep T n (p + q) ⁅g, h⁆ := by
  by_cases hpq : (n : ℕ) + 1 ≤ p + q
  · rw [commutatorElement_eq_one_iff_mul_comm.2 (hg.mul_comm hh hpq)]
    exact deep_one n (p + q)
  obtain ⟨x, rfl, hx⟩ := hg
  obtain ⟨y, rfl, hy⟩ := hh
  obtain ⟨x', hx'⟩ := unitsMk_surjective T n (T.unitsMk n x)⁻¹
  obtain ⟨y', hy'⟩ := unitsMk_surjective T n (T.unitsMk n y)⁻¹
  refine ⟨x * y * x' * y', by rw [map_mul, map_mul, map_mul, hx', hy',
    commutatorElement_def], ?_⟩
  have hp := p.pos
  have hq := q.pos
  have hle : T.rel ((n : ℕ) + 1) ≤ T.rel (p + q : ℕ+) :=
    T.rel_antitone (by rw [PNat.add_coe]; omega)
  have hxx' : T.rel (p + q : ℕ+) (x * x') 1 :=
    hle (unitsMk_eq_iff.1 (by rw [map_mul, hx', mul_inv_cancel, map_one]))
  have hyy' : T.rel (p + q : ℕ+) (y * y') 1 :=
    hle (unitsMk_eq_iff.1 (by rw [map_mul, hy', mul_inv_cancel, map_one]))
  have hxy : T.rel (p + q : ℕ+) (x * y) (y * x) :=
    T.rel_antitone (by rw [PNat.add_coe]; omega) (T.rel_mul_comm (p - 1) (q - 1) x y
      (T.rel_antitone (by omega) hx) (T.rel_antitone (by omega) hy))
  have h2 : T.rel (p + q : ℕ+) (y * x * x' * y') (y * y') := by
    simpa only [mul_assoc, mul_one] using (T.rel (p + q : ℕ+)).mul
      ((T.rel (p + q : ℕ+)).mul ((T.rel (p + q : ℕ+)).refl y) hxx') ((T.rel (p + q : ℕ+)).refl y')
  exact (T.rel _).trans ((T.rel _).mul ((T.rel _).mul hxy ((T.rel _).refl x')) ((T.rel _).refl y'))
    ((T.rel _).trans h2 hyy')

/-- If `x ~_p x₀` with `p ≤ n + 1`, then `x⁻¹ x₀` has depth `p` modulo `A_{n+1}`. -/
theorem deep_inv_mul {n : ℕ+} (p : ℕ+) {x x₀ : M} (h : T.rel p x x₀) (hp : (p : ℕ) ≤ n + 1) :
    Deep T n p ((T.unitsMk n x)⁻¹ * T.unitsMk n x₀) := by
  obtain ⟨x', hx'⟩ := unitsMk_surjective T n (T.unitsMk n x)⁻¹
  refine ⟨x' * x₀, by rw [map_mul, hx'], ?_⟩
  have h1 : T.rel ((n : ℕ) + 1) (x' * x) 1 :=
    unitsMk_eq_iff.1 (by rw [map_mul, hx', inv_mul_cancel, map_one])
  exact (T.rel p).trans ((T.rel p).mul ((T.rel p).refl x') ((T.rel p).symm h))
    (T.rel_antitone (by omega) h1)

/-- The commutator of representatives in `(M / A_{n+1})ˣ`, `n = i + j`, depends only on their
classes in `M / A_{i+1}` and `M / A_{j+1}`. -/
theorem commutatorElement_congr {n i j : ℕ+} (hn : (n : ℕ) = i + j) {x x₀ y y₀ : M}
    (hx : T.rel i x 1) (hy₀ : T.rel j y₀ 1) (hxx : T.rel (i + 1 : ℕ+) x x₀)
    (hyy : T.rel (j + 1 : ℕ+) y y₀) :
    ⁅T.unitsMk n x₀, T.unitsMk n y₀⁆ = ⁅T.unitsMk n x, T.unitsMk n y⁆ := by
  have hU := deep_inv_mul (n := n) (i + 1) hxx (by pnat_to_nat; omega)
  have hV := deep_inv_mul (n := n) (j + 1) hyy (by pnat_to_nat; omega)
  have h1 := commutatorElement_eq_one_iff_mul_comm.2
    (Deep.mul_comm hU (⟨y₀, rfl, hy₀⟩ : Deep T n j _) (by pnat_to_nat; omega))
  have h2 := commutatorElement_eq_one_iff_mul_comm.2
    (Deep.mul_comm (⟨x, rfl, hx⟩ : Deep T n i _) hV (by pnat_to_nat; omega))
  rw [← mul_inv_cancel_left (T.unitsMk n x) (T.unitsMk n x₀),
    commutatorElement_mul_left_eq_conj_mul, h1, mul_one, mul_inv_cancel, one_mul,
    ← mul_inv_cancel_left (T.unitsMk n y) (T.unitsMk n y₀),
    commutatorElement_mul_right_eq_mul_conj, h2, mul_one, mul_inv_cancel_right]

/-- A commutator identity `w = [y, z]` modulo `A_{n+1}` persists modulo `A_{m+1}`, `m ≤ n`. -/
theorem unitsMk_eq_commutatorElement_of_le {m n : ℕ+} (hmn : m ≤ n) {w y z : M}
    (h : T.unitsMk n w = ⁅T.unitsMk n y, T.unitsMk n z⁆) :
    T.unitsMk m w = ⁅T.unitsMk m y, T.unitsMk m z⁆ := by
  have hle : T.rel ((n : ℕ) + 1) ≤ T.rel ((m : ℕ) + 1) := T.rel_antitone (by pnat_to_nat; omega)
  have hmap := congrArg (Units.map ((T.rel ((n : ℕ) + 1)).map (T.rel ((m : ℕ) + 1)) hle)) h
  have hcoe : ∀ v : M, Units.map ((T.rel ((n : ℕ) + 1)).map (T.rel ((m : ℕ) + 1)) hle)
      (T.unitsMk n v) = T.unitsMk m v := fun _ => Units.ext rfl
  rwa [map_commutatorElement, hcoe, hcoe, hcoe] at hmap

/-- Conjugation is invisible in a commutator of high enough depth:
`[a b a⁻¹, W] = [b, W]` modulo `A_{n+1}` when `n + 1 ≤ p + q + r`. -/
theorem commutatorElement_conj {n p q r : ℕ+} {a b W : (T.rel ((n : ℕ) + 1)).Quotientˣ}
    (ha : Deep T n p a) (hb : Deep T n q b) (hW : Deep T n r W) (h : (n : ℕ) + 1 ≤ p + q + r) :
    ⁅a * b * a⁻¹, W⁆ = ⁅b, W⁆ := by
  have e : a * b * a⁻¹ = ⁅a, b⁆ * b := by rw [commutatorElement_def, inv_mul_cancel_right]
  have hab := ha.commutatorElement hb
  have h1 : ⁅⁅a, b⁆, W⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.2 (hab.mul_comm hW (by pnat_to_nat; omega))
  have h2 : ⁅a, b⁆ * ⁅b, W⁆ = ⁅b, W⁆ * ⁅a, b⁆ :=
    hab.mul_comm (hb.commutatorElement hW) (by pnat_to_nat; omega)
  rw [e, commutatorElement_mul_left_eq_conj_mul, h1, mul_one, h2, mul_inv_cancel_right]

/-- The Jacobi identity `[X, [Y, Z]] = [[X, Y], Z] [Y, [X, Z]]` modulo `A_{i+j+k+1}` for `X`, `Y`,
`Z` of depths `i`, `j`, `k` (the Hall–Witt identity with the conjugations dropped). -/
theorem jacobi {n i j k : ℕ+} (hn : (n : ℕ) = i + j + k) {X Y Z : (T.rel ((n : ℕ) + 1)).Quotientˣ}
    (hX : Deep T n i X) (hY : Deep T n j Y) (hZ : Deep T n k Z) :
    ⁅X, ⁅Y, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ * ⁅Y, ⁅X, Z⁆⁆ := by
  have HW := commutatorElement_conj_commutatorElement_mul X Y Z
  rw [commutatorElement_conj hX hY (hZ.commutatorElement hX) (by pnat_to_nat; omega),
    commutatorElement_conj hZ hX (hY.commutatorElement hZ) (by pnat_to_nat; omega),
    commutatorElement_conj hY hZ (hX.commutatorElement hY) (by pnat_to_nat; omega)] at HW
  have hZX := hZ.commutatorElement hX
  have hAC : ⁅Y, ⁅Z, X⁆⁆ * ⁅Z, ⁅X, Y⁆⁆ = ⁅Z, ⁅X, Y⁆⁆ * ⁅Y, ⁅Z, X⁆⁆ :=
    (hY.commutatorElement hZX).mul_comm (hZ.commutatorElement (hX.commutatorElement hY))
      (by pnat_to_nat; omega)
  have hinv : ⁅Y, ⁅X, Z⁆⁆ = ⁅Y, ⁅Z, X⁆⁆⁻¹ := by
    rw [← commutatorElement_inv Z X, commutatorElement_inv_right, commutatorElement_inv Y,
      mul_assoc, ← hZX.mul_comm (hZX.commutatorElement hY) (by pnat_to_nat; omega),
      inv_mul_cancel_left]
  rw [hinv, ← commutatorElement_inv Z ⁅X, Y⁆]
  calc ⁅X, ⁅Y, Z⁆⁆ = (⁅Y, ⁅Z, X⁆⁆)⁻¹ * (⁅Y, ⁅Z, X⁆⁆ * ⁅X, ⁅Y, Z⁆⁆ * ⁅Z, ⁅X, Y⁆⁆) *
        (⁅Z, ⁅X, Y⁆⁆)⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    _ = _ := by rw [HW, mul_one, ← mul_inv_rev, ← hAC, mul_inv_rev]

end Aux

/-- `C̄_k = C_k/A_{k+1}` (`k ≥ 1`): the image in `(M / A_{k+1})ˣ` of the elements `A_k`-equivalent
to `1`. A subgroup: an inverse `y` of `x ~_k 1` modulo `A_{k+1}` has `y ~ x y ~ 1` modulo `A_k`. -/
def gradedPiece (k : ℕ+) : Subgroup (T.rel ((k : ℕ) + 1)).Quotientˣ where
  carrier := {a | ∃ x : M, T.unitsMk k x = a ∧ T.rel k x 1}
  one_mem' := ⟨1, map_one _, (T.rel k).refl 1⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x * y, map_mul _ x y, by simpa only [mul_one] using (T.rel k).mul hx hy⟩
  inv_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    obtain ⟨y, hy⟩ := Aux.unitsMk_surjective T k (T.unitsMk k x)⁻¹
    refine ⟨y, hy, ?_⟩
    have hxy : T.rel ((k : ℕ) + 1) (x * y) 1 :=
      Aux.unitsMk_eq_iff.1 (by rw [map_mul, hy, mul_inv_cancel, map_one])
    exact (T.rel k).trans
      ((T.rel k).symm (by simpa only [one_mul] using (T.rel k).mul hx ((T.rel k).refl y)))
      (T.rel_antitone (by omega) hxy)

/-- `C̄_k` is abelian: `[C_k, C_k] ⊆ C_{2k} ⊆ C_{k+1}`. -/
noncomputable instance instCommGroupGradedPiece (k : ℕ+) : CommGroup (T.gradedPiece k) :=
  { (inferInstance : Group (T.gradedPiece k)) with
    mul_comm := by
      rintro ⟨_, x, rfl, hx⟩ ⟨_, y, rfl, hy⟩
      apply Subtype.ext
      exact Aux.Deep.mul_comm (⟨x, rfl, hx⟩ : Aux.Deep T k k _) ⟨y, rfl, hy⟩
        (by have := k.pos; omega) }

/-- The graded abelian group `C̄ = ⊕_{k ≥ 1} C̄_k`, written additively; summand `k` is `C̄_k`. -/
abbrev AssociatedGraded : Type _ :=
  DirectSum ℕ+ fun k => Additive (T.gradedPiece k)

/-- The bracket `C̄_i × C̄_j → C̄_{i+j}`: for classes `a = [x]`, `b = [y]` (`x ~_i 1`, `y ~_j 1`),
`[a, b] = [x y x⁻¹ y⁻¹]` modulo `A_{i+j+1}`, the group commutator `⁅x, y⁆` of the classes of the
representatives in `(M / A_{i+j+1})ˣ`; it lies in `C̄_{i+j}` since `x` and `y` commute modulo
`A_{i+j}`. It does not depend on the representatives (`Aux.coe_gradedBracket`). Habiro prints no
bracket; this is the usual one of a filtered group. -/
def gradedBracket {i j : ℕ+} (a : T.gradedPiece i) (b : T.gradedPiece j) :
    T.gradedPiece (i + j) :=
  ⟨⁅T.unitsMk (i + j) a.2.choose, T.unitsMk (i + j) b.2.choose⁆,
    Aux.Deep.commutatorElement ⟨_, rfl, a.2.choose_spec.2⟩ ⟨_, rfl, b.2.choose_spec.2⟩⟩

namespace Aux

variable {T}

/-- `gradedBracket a b` is the commutator of ANY representatives `x ~_i 1` of `a` and `y ~_j 1`
of `b`. -/
theorem coe_gradedBracket {i j : ℕ+} (a : T.gradedPiece i) (b : T.gradedPiece j) {x y : M}
    (hxa : T.unitsMk i x = a) (hx : T.rel i x 1) (hyb : T.unitsMk j y = b) :
    (T.gradedBracket a b : (T.rel (((i + j : ℕ+) : ℕ) + 1)).Quotientˣ) =
      ⁅T.unitsMk (i + j) x, T.unitsMk (i + j) y⁆ :=
  commutatorElement_congr rfl hx b.2.choose_spec.2
    (unitsMk_eq_iff.1 (hxa.trans a.2.choose_spec.1.symm))
    (unitsMk_eq_iff.1 (hyb.trans b.2.choose_spec.1.symm))

/-- The homogeneous bracket transported to a summand `n = i + j`. -/
theorem exists_of_gradedBracket {i j : ℕ+} (a : T.gradedPiece i) (b : T.gradedPiece j) (n : ℕ+)
    (h : i + j = n) {x y : M} (hxa : T.unitsMk i x = a)
    (hx : T.rel i x 1) (hyb : T.unitsMk j y = b) :
    ∃ u : T.gradedPiece n,
      DirectSum.of (fun k => Additive (T.gradedPiece k)) (i + j)
        (Additive.ofMul (T.gradedBracket a b)) =
        DirectSum.of (fun k => Additive (T.gradedPiece k)) n (Additive.ofMul u) ∧
      (u : (T.rel ((n : ℕ) + 1)).Quotientˣ) = ⁅T.unitsMk n x, T.unitsMk n y⁆ := by
  subst h
  exact ⟨_, rfl, coe_gradedBracket a b hxa hx hyb⟩

/-- `[a a', b] = [a, b] [a', b]`. -/
theorem gradedBracket_mul_left {i j : ℕ+} (a a' : T.gradedPiece i) (b : T.gradedPiece j) :
    T.gradedBracket (a * a') b = T.gradedBracket a b * T.gradedBracket a' b := by
  obtain ⟨x, hxa, hx⟩ := a.2
  obtain ⟨x', hxa', hx'⟩ := a'.2
  obtain ⟨y, hyb, hy⟩ := b.2
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_gradedBracket (a * a') b (x := x * x')
    (by rw [map_mul, hxa, hxa']; rfl) (by simpa only [mul_one] using (T.rel i).mul hx hx')
    hyb, coe_gradedBracket a b hxa hx hyb, coe_gradedBracket a' b hxa' hx' hyb,
    map_mul (T.unitsMk (i + j)) x x', commutatorElement_mul_left_eq_conj_mul]
  have hX : Deep T (i + j) i (T.unitsMk (i + j) x) := ⟨x, rfl, hx⟩
  have hC := Deep.commutatorElement (⟨x', rfl, hx'⟩ : Deep T (i + j) i (T.unitsMk (i + j) x'))
    (⟨y, rfl, hy⟩ : Deep T (i + j) j (T.unitsMk (i + j) y))
  have hC' := hX.commutatorElement (⟨y, rfl, hy⟩ : Deep T (i + j) j (T.unitsMk (i + j) y))
  rw [hX.mul_comm hC (by pnat_to_nat; omega), mul_inv_cancel_right,
    hC.mul_comm hC' (by pnat_to_nat; omega)]

/-- `[a, b b'] = [a, b] [a, b']`. -/
theorem gradedBracket_mul_right {i j : ℕ+} (a : T.gradedPiece i) (b b' : T.gradedPiece j) :
    T.gradedBracket a (b * b') = T.gradedBracket a b * T.gradedBracket a b' := by
  obtain ⟨x, hxa, hx⟩ := a.2
  obtain ⟨y, hyb, hy⟩ := b.2
  obtain ⟨y', hyb', hy'⟩ := b'.2
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_gradedBracket a (b * b') (y := y * y') hxa hx
    (by rw [map_mul, hyb, hyb']; rfl),
    coe_gradedBracket a b hxa hx hyb, coe_gradedBracket a b' hxa hx hyb',
    map_mul (T.unitsMk (i + j)) y y', commutatorElement_mul_right_eq_mul_conj]
  have hY : Deep T (i + j) j (T.unitsMk (i + j) y) := ⟨y, rfl, hy⟩
  have hC := Deep.commutatorElement (⟨x, rfl, hx⟩ : Deep T (i + j) i (T.unitsMk (i + j) x))
    (⟨y', rfl, hy'⟩ : Deep T (i + j) j (T.unitsMk (i + j) y'))
  rw [mul_assoc _ (T.unitsMk (i + j) y), hY.mul_comm hC (by pnat_to_nat; omega), ← mul_assoc,
    mul_inv_cancel_right]

/-- `[a, a] = 1`. -/
theorem gradedBracket_self {i : ℕ+} (a : T.gradedPiece i) : T.gradedBracket a a = 1 := by
  obtain ⟨x, hxa, hx⟩ := a.2
  apply Subtype.ext
  rw [coe_gradedBracket a a hxa hx hxa, commutatorElement_self]
  rfl

end Aux

/-- The bracket `C̄_i × C̄_j → C̄ = ⊕_{k ≥ 1} C̄_k`, `(a, b) ↦ of (i + j) [a, b]`, biadditive. -/
def Aux.bracketPair (i j : ℕ+) :
    Additive (T.gradedPiece i) →+ Additive (T.gradedPiece j) →+ T.AssociatedGraded :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b =>
      DirectSum.of (fun k => Additive (T.gradedPiece k)) (i + j)
        (Additive.ofMul (T.gradedBracket a.toMul b.toMul)))
      (fun b b' => by rw [toMul_add, Aux.gradedBracket_mul_right, ofMul_mul, map_add]))
    (fun a a' => AddMonoidHom.ext fun b => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply,
        AddMonoidHom.mk'_apply, toMul_add, Aux.gradedBracket_mul_left, ofMul_mul, map_add])

/-- The bracket on `C̄ = ⊕_{k ≥ 1} C̄_k`: the biadditive extension of `gradedBracket`,
`[of i a, of j b] = of (i + j) [a, b]`. -/
def bracketHom : T.AssociatedGraded →+ T.AssociatedGraded →+ T.AssociatedGraded :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.toAddMonoid fun j => (Aux.bracketPair T i j).flip).flip

namespace Aux

variable {T}

/-- `bracketHom` on two homogeneous elements. -/
theorem bracketHom_of_of {i j : ℕ+} (a : Additive (T.gradedPiece i))
    (b : Additive (T.gradedPiece j)) :
    T.bracketHom (DirectSum.of (fun k => Additive (T.gradedPiece k)) i a)
        (DirectSum.of (fun k => Additive (T.gradedPiece k)) j b) =
      DirectSum.of (fun k => Additive (T.gradedPiece k)) (i + j)
        (Additive.ofMul (T.gradedBracket a.toMul b.toMul)) := by
  rw [bracketHom, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, DirectSum.toAddMonoid_of,
    AddMonoidHom.flip_apply]
  rfl

/-- `[x, y] + [y, x] = 0` on `C̄`. -/
theorem bracketHom_add_swap (x y : T.AssociatedGraded) :
    T.bracketHom x y + T.bracketHom y x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [add_add_add_comm, hx, hx', add_zero]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply, add_zero]
    | add y y' hy hy' =>
      simp only [map_add, AddMonoidHom.add_apply]
      rw [add_add_add_comm, hy, hy', add_zero]
    | of j b =>
      obtain ⟨x, hxa, hx⟩ := (Additive.toMul a).2
      obtain ⟨y, hyb, hy⟩ := (Additive.toMul b).2
      obtain ⟨u, hu, hu'⟩ := exists_of_gradedBracket a.toMul b.toMul (i + j) rfl hxa hx hyb
      obtain ⟨v, hv, hv'⟩ :=
        exists_of_gradedBracket b.toMul a.toMul (i + j) (add_comm j i) hyb hy hxa
      have huv : u * v = 1 := Subtype.ext (by
        rw [Subgroup.coe_mul, hu', hv', ← commutatorElement_inv, inv_mul_cancel]
        rfl)
      rw [bracketHom_of_of, bracketHom_of_of, hu, hv, ← map_add, ← ofMul_mul, huv, ofMul_one,
        map_zero]

/-- `[x, x] = 0` on `C̄`. -/
theorem bracketHom_self (x : T.AssociatedGraded) : T.bracketHom x x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i a => rw [bracketHom_of_of, gradedBracket_self, ofMul_one, map_zero]
  | add x y hx hy =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [hx, hy, zero_add, add_zero, add_comm, bracketHom_add_swap]

/-- The Jacobi identity `[x, [y, z]] = [[x, y], z] + [y, [x, z]]` on `C̄`. -/
theorem bracketHom_leibniz (x y z : T.AssociatedGraded) :
    T.bracketHom x (T.bracketHom y z) =
      T.bracketHom (T.bracketHom x y) z + T.bracketHom y (T.bracketHom x z) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]
    rw [hx, hx']
    abel
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply, zero_add]
    | add y y' hy hy' =>
      simp only [map_add, AddMonoidHom.add_apply]
      rw [hy, hy']
      abel
    | of j b =>
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero, add_zero]
      | add z z' hz hz' =>
        simp only [map_add]
        rw [hz, hz']
        abel
      | of k c =>
        obtain ⟨x, hxa, hx⟩ := (Additive.toMul a).2
        obtain ⟨y, hyb, hy⟩ := (Additive.toMul b).2
        obtain ⟨z, hzc, hz⟩ := (Additive.toMul c).2
        have hX : Deep T (i + j + k) i (T.unitsMk (i + j + k) x) := ⟨x, rfl, hx⟩
        have hY : Deep T (i + j + k) j (T.unitsMk (i + j + k) y) := ⟨y, rfl, hy⟩
        have hZ : Deep T (i + j + k) k (T.unitsMk (i + j + k) z) := ⟨z, rfl, hz⟩
        obtain ⟨w₁, hw₁, hw₁'⟩ := hY.commutatorElement hZ
        obtain ⟨w₂, hw₂, hw₂'⟩ := hX.commutatorElement hY
        obtain ⟨w₃, hw₃, hw₃'⟩ := hX.commutatorElement hZ
        have hb₁ := (unitsMk_eq_commutatorElement_of_le (m := j + k) (by pnat_to_nat; omega)
          hw₁).trans (coe_gradedBracket b.toMul c.toMul hyb hy hzc).symm
        have hb₂ := (unitsMk_eq_commutatorElement_of_le (m := i + j) (by pnat_to_nat; omega)
          hw₂).trans (coe_gradedBracket a.toMul b.toMul hxa hx hyb).symm
        have hb₃ := (unitsMk_eq_commutatorElement_of_le (m := i + k) (by pnat_to_nat; omega)
          hw₃).trans (coe_gradedBracket a.toMul c.toMul hxa hx hzc).symm
        obtain ⟨u₁, hu₁, hu₁'⟩ := exists_of_gradedBracket a.toMul (T.gradedBracket b.toMul c.toMul)
          (i + j + k) (add_assoc i j k).symm hxa hx hb₁
        obtain ⟨u₂, hu₂, hu₂'⟩ := exists_of_gradedBracket (T.gradedBracket a.toMul b.toMul) c.toMul
          (i + j + k) rfl hb₂ hw₂' hzc
        obtain ⟨u₃, hu₃, hu₃'⟩ := exists_of_gradedBracket b.toMul (T.gradedBracket a.toMul c.toMul)
          (i + j + k) ((add_left_comm j i k).trans (add_assoc i j k).symm) hyb hy hb₃
        have hu : u₁ = u₂ * u₃ := Subtype.ext (by
          rw [Subgroup.coe_mul, hu₁', hu₂', hu₃', hw₁, hw₂, hw₃]
          exact jacobi rfl hX hY hZ)
        simp only [bracketHom_of_of, toMul_ofMul]
        rw [hu₁, hu₂, hu₃, hu, ofMul_mul, map_add]

end Aux

/-- The graded Lie ring `C̄ = ⊕_{k ≥ 1} C̄_k` with the bracket `bracketHom` induced by the
commutator: `[C̄_i, C̄_j] ⊆ C̄_{i+j}`, alternating, and Jacobi by the Hall–Witt identity.
Habiro prints no bracket; this is the usual one (see `gradedBracket`). -/
instance instLieRing : LieRing T.AssociatedGraded :=
  { (inferInstance : AddCommGroup T.AssociatedGraded) with
    bracket := fun x y => T.bracketHom x y
    add_lie := fun x y z => by
      change T.bracketHom (x + y) z = T.bracketHom x z + T.bracketHom y z
      rw [map_add, AddMonoidHom.add_apply]
    lie_add := fun x y z => map_add (T.bracketHom x) y z
    lie_self := Aux.bracketHom_self
    leibniz_lie := Aux.bracketHom_leibniz }

end CongruenceFiltration
