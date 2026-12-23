/-
Tests for the Dijkgraaf–Witten 6j-symbols.
-/
import Canon.GroupCohomology.DijkgraafWittenSymbol
import Canon.Lemmas.GroupCohomology.SignCocycle
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the Dijkgraaf–Witten 6j-symbols

The fusion rule of the group: the multiplicity is one exactly when the third colour is the
product of the first two, in this order; two labels fuse to one label; the rule is associative;
a value in the symmetric group on three letters, where the order of the two factors matters.

The symbol: the formula of the source, the value of the cocycle on the colourings with
`g₁₂ = g₁ g₂`, `g₂₃ = g₂ g₃`, `g₁₂₃ = g₁ g₂ g₃` and zero elsewhere; it does not vanish exactly
when all four faces have a multiplicity space of dimension one; the pentagon relation among the
five tetrahedra of a 4-simplex, which is the cocycle equation; for the trivial cocycle, the
count of the flat colourings and two values in the symmetric group on three letters; the symbols
of the sign cocycle of the group with two elements.
-/

namespace DijkgraafWitten.SixJSymbolSanity

open groupCohomology

variable {G : Type*} [Group G] [DecidableEq G]

/-! ### The fusion rule of the group -/

/-- The multiplicity space of a triangle has dimension one exactly when the colour of the edge
`ik` is the product of the colours of the edges `ij` and `jk`, in this order. -/
theorem fusionMultiplicity_eq_one_iff (a b c : G) : fusionMultiplicity a b c = 1 ↔ c = a * b := by
  unfold fusionMultiplicity
  split_ifs with h <;> simp [h]

/-- The multiplicity space of a triangle vanishes exactly when the colour of the edge `ik` is
not the product of the colours of the edges `ij` and `jk`. -/
theorem fusionMultiplicity_eq_zero_iff (a b c : G) : fusionMultiplicity a b c = 0 ↔ c ≠ a * b := by
  unfold fusionMultiplicity
  split_ifs with h <;> simp [h]

/-- Two labels fuse to exactly one label: the multiplicities of `a` and `b` add up to one. -/
theorem sum_fusionMultiplicity [Fintype G] (a b : G) : ∑ c : G, fusionMultiplicity a b c = 1 := by
  rw [Finset.sum_eq_single (a * b), (fusionMultiplicity_eq_one_iff a b (a * b)).2 rfl]
  · exact fun c _ hc => (fusionMultiplicity_eq_zero_iff a b c).2 hc
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The fusion rule is associative: fusing `a` with `b` and the result with `c` gives `d` as
often as fusing `b` with `c` and `a` with the result does. -/
theorem sum_fusionMultiplicity_assoc [Fintype G] (a b c d : G) :
    ∑ e : G, fusionMultiplicity a b e * fusionMultiplicity e c d =
      ∑ f : G, fusionMultiplicity b c f * fusionMultiplicity a f d := by
  rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single (b * c),
    (fusionMultiplicity_eq_one_iff a b (a * b)).2 rfl,
    (fusionMultiplicity_eq_one_iff b c (b * c)).2 rfl, one_mul, one_mul]
  · unfold fusionMultiplicity
    rw [mul_assoc]
  · exact fun f _ hf => by rw [(fusionMultiplicity_eq_zero_iff b c f).2 hf, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun e _ he => by rw [(fusionMultiplicity_eq_zero_iff a b e).2 he, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- In the symmetric group on three letters the order of the two factors matters: the triangle
coloured by two transpositions and their product in the other order has no multiplicity
space. -/
theorem fusionMultiplicity_perm :
    fusionMultiplicity (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) = 0 := by
  rw [fusionMultiplicity_eq_zero_iff]
  decide

/-! ### The symbol -/

/-- The symbol in the words of the source: it is the value of the cocycle when `g₁₂ = g₁ g₂`,
`g₂₃ = g₂ g₃` and `g₁₂₃ = g₁ g₂ g₃`, and zero when one of the three relations fails. -/
theorem sixJSymbol_eq_ite (α : mulCocycles₃ G ℂˣ) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    sixJSymbol α g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ =
      if g₁₂ = g₁ * g₂ ∧ g₂₃ = g₂ * g₃ ∧ g₁₂₃ = g₁ * g₂ * g₃ then ((α.1 g₁ g₂ g₃ : ℂˣ) : ℂ)
      else 0 := by
  unfold sixJSymbol
  refine if_congr ?_ rfl rfl
  rw [fusionMultiplicity_eq_one_iff, fusionMultiplicity_eq_one_iff, fusionMultiplicity_eq_one_iff]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- On a flat colouring the symbol is the value of the cocycle on the first three edges. -/
theorem sixJSymbol_flat (α : mulCocycles₃ G ℂˣ) (g₁ g₂ g₃ : G) :
    sixJSymbol α g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃) = (α.1 g₁ g₂ g₃ : ℂˣ) := by
  rw [sixJSymbol_eq_ite, if_pos ⟨rfl, rfl, rfl⟩]

/-- The symbol is not zero exactly on the flat colourings. -/
theorem sixJSymbol_ne_zero_iff (α : mulCocycles₃ G ℂˣ) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    sixJSymbol α g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ ≠ 0 ↔
      g₁₂ = g₁ * g₂ ∧ g₂₃ = g₂ * g₃ ∧ g₁₂₃ = g₁ * g₂ * g₃ := by
  rw [sixJSymbol_eq_ite]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Units.ne_zero _⟩
  · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

/-- The symbol is not zero exactly when each of the four faces `012`, `123`, `023`, `013` of the
tetrahedron has a multiplicity space of dimension one: the face `013`, which the definition
does not name, is then among them. -/
theorem sixJSymbol_ne_zero_iff_faces (α : mulCocycles₃ G ℂˣ) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    sixJSymbol α g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ ≠ 0 ↔
      fusionMultiplicity g₁ g₂ g₁₂ = 1 ∧ fusionMultiplicity g₂ g₃ g₂₃ = 1 ∧
        fusionMultiplicity g₁₂ g₃ g₁₂₃ = 1 ∧ fusionMultiplicity g₁ g₂₃ g₁₂₃ = 1 := by
  rw [sixJSymbol_ne_zero_iff, fusionMultiplicity_eq_one_iff, fusionMultiplicity_eq_one_iff,
    fusionMultiplicity_eq_one_iff, fusionMultiplicity_eq_one_iff]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, mul_assoc _ _ _⟩
  · rintro ⟨rfl, rfl, rfl, -⟩
    exact ⟨rfl, rfl, rfl⟩

/-- The pentagon relation: for a flat colouring of a 4-simplex with vertices `0 < ⋯ < 4`, the
product of the symbols of the tetrahedra `0234` and `0124` is the product of the symbols of the
tetrahedra `0123`, `0134` and `1234`.  This is the cocycle equation. -/
theorem sixJSymbol_pentagon (α : mulCocycles₃ G ℂˣ) (g₁ g₂ g₃ g₄ : G) :
    sixJSymbol α (g₁ * g₂) g₃ g₄ (g₁ * g₂ * g₃) (g₃ * g₄) (g₁ * g₂ * g₃ * g₄) *
        sixJSymbol α g₁ g₂ (g₃ * g₄) (g₁ * g₂) (g₂ * (g₃ * g₄)) (g₁ * g₂ * (g₃ * g₄)) =
      sixJSymbol α g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃) *
        sixJSymbol α g₁ (g₂ * g₃) g₄ (g₁ * (g₂ * g₃)) (g₂ * g₃ * g₄) (g₁ * (g₂ * g₃) * g₄) *
        sixJSymbol α g₂ g₃ g₄ (g₂ * g₃) (g₃ * g₄) (g₂ * g₃ * g₄) := by
  rw [sixJSymbol_flat, sixJSymbol_flat, sixJSymbol_flat, sixJSymbol_flat, sixJSymbol_flat,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  exact congrArg Units.val (mem_mulCocycles₃.1 α.2 g₁ g₂ g₃ g₄)

/-- For the trivial cocycle the symbol is `1` on every flat colouring. -/
theorem sixJSymbol_one_flat (g₁ g₂ g₃ : G) :
    sixJSymbol (1 : mulCocycles₃ G ℂˣ) g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃) = 1 := by
  rw [sixJSymbol_flat]
  rfl

/-- For the trivial cocycle of a finite group, the sum of the symbols over the colourings of
the edges `02`, `13` and `03` is `1`: the colours of the edges `01`, `12` and `23` extend to
exactly one flat colouring. -/
theorem sum_sixJSymbol_one [Fintype G] (g₁ g₂ g₃ : G) :
    ∑ g₁₂ : G, ∑ g₂₃ : G, ∑ g₁₂₃ : G,
      sixJSymbol (1 : mulCocycles₃ G ℂˣ) g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = 1 := by
  simp only [sixJSymbol_eq_ite]
  rw [Finset.sum_eq_single (g₁ * g₂), Finset.sum_eq_single (g₂ * g₃),
    Finset.sum_eq_single (g₁ * g₂ * g₃), if_pos ⟨rfl, rfl, rfl⟩]
  · rfl
  · exact fun b _ hb => if_neg fun h => hb h.2.2
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun b _ hb => Finset.sum_eq_zero fun c _ => if_neg fun h => hb h.2.1
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun b _ hb => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
      if_neg fun h => hb h.1
  · exact fun h => absurd (Finset.mem_univ _) h

/-- In the symmetric group on three letters, with the trivial cocycle: the colouring of the
edges `01`, `12`, `23` by the transpositions `(0 1)`, `(1 2)`, `(0 1)` and of the edges `02`,
`13`, `03` by the products `(0 1)(1 2)`, `(1 2)(0 1)`, `(0 1)(1 2)(0 1)` has the symbol `1`. -/
theorem sixJSymbol_one_perm :
    sixJSymbol (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)
      (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 0 1)
      (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 1 2 * Equiv.swap 0 1)
      (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) = 1 :=
  sixJSymbol_one_flat _ _ _

/-- In the symmetric group on three letters the order of the factors matters: with the edge
`02` coloured by the product `(1 2)(0 1)` in the other order, the symbol is `0`. -/
theorem sixJSymbol_one_perm_swapped :
    sixJSymbol (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)
      (Equiv.swap 0 1) (Equiv.swap 1 2) (Equiv.swap 0 1)
      (Equiv.swap 1 2 * Equiv.swap 0 1) (Equiv.swap 1 2 * Equiv.swap 0 1)
      (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
  rw [sixJSymbol_eq_ite, if_neg (by decide)]

/-- For the sign cocycle of the group with two elements and generator `t`, the symbol of the
flat colouring `(t, t, t, 1, 1, t)` is `-1`. -/
theorem sixJSymbol_sign_gen :
    sixJSymbol (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      1 1 (Multiplicative.ofAdd 1) = -1 := by
  rw [sixJSymbol_eq_ite, if_pos (by decide), mulCocycles₃.coe_ofCircle_apply, signCocycle_gen]
  simp

/-- For the sign cocycle, the symbol of the flat colouring `(t, 1, t, t, t, 1)` is `1`. -/
theorem sixJSymbol_sign_one_mid :
    sixJSymbol (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)
      (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1 = 1 := by
  rw [sixJSymbol_eq_ite, if_pos (by decide), mulCocycles₃.coe_ofCircle_apply,
    signCocycle_one_mid]
  simp

/-- For the sign cocycle, the colouring `(t, t, t, t, 1, t)` is not flat, as `t * t = 1`, and
its symbol is `0`. -/
theorem sixJSymbol_sign_not_flat :
    sixJSymbol (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1) = 0 := by
  rw [sixJSymbol_eq_ite, if_neg (by decide)]

/-- For the sign cocycle, the colouring `(t, t, t, t, 1, 1)` fails the relation on the edge
`02` only, and its symbol is `0`. -/
theorem sixJSymbol_sign_not_flat_first :
    sixJSymbol (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) 1 1 = 0 := by
  rw [sixJSymbol_eq_ite, if_neg (by decide)]

/-- For the sign cocycle, the colouring `(t, t, t, 1, 1, 1)` fails the relation on the edge
`03` only, and its symbol is `0`. -/
theorem sixJSymbol_sign_not_flat_last :
    sixJSymbol (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      1 1 1 = 0 := by
  rw [sixJSymbol_eq_ite, if_neg (by decide)]

end DijkgraafWitten.SixJSymbolSanity
