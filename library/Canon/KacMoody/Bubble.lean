/-
Dotted bubbles and fake bubbles of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Dotted bubbles and fake bubbles

In the 2-category `U` of Khovanov and Lauda a cup and a cap of the same colour `i` close up to a
circle in a region `λ`, a 2-endomorphism of the identity 1-morphism `1_λ`; with dots on the
circle these are the dotted bubbles, clockwise or counterclockwise. The relations of `U` make
the bubbles of negative degree zero and those of degree zero the identity, and they involve
bubbles of every degree `2 d_i a` with `a ≥ 0`, also where the number of dots of such a bubble
would be negative: these are the fake bubbles, the coefficients of the inverse of the series of
the bubbles of the other orientation.

* `KacMoody.U.dottedBubbles`: the families of the clockwise and of the counterclockwise bubbles
  with `m` dots, with positivity and normalisation.
* `KacMoody.U.fakeBubbles`: the clockwise bubble with `⟨h_i, λ⟩ - 1 + a` dots and the
  counterclockwise bubble with `-⟨h_i, λ⟩ - 1 + a` dots, fake when this number is negative.

Both live in `U` for any bubble parameters `c` that are compatible with `Q`, and are drawn with
the left cup `η'_{i,λ} / c λ i` and the left cap `c λ i ε'_{i,λ}`. In these units the bubbles of
degree zero are identities and the crossings satisfy Webster's relations with any scalars `t_ij`;
for `c = 1` they are the plain diagrams of Khovanov and Lauda. The diagrams of the dotted bubbles
are written out in any 2-category presented with the generators of Khovanov and Lauda
(`KacMoody.bubblePair`). The inverse of a power series is the one of Mathlib,
`PowerSeries.invOfUnit`, over the ring of the 2-endomorphisms of `1_λ`
(`KacMoody.inverseCoeff`). The relations `KacMoody.extendedRel` of `U` involve the bubbles of every
degree as spans of diagrams, `KacMoody.cwBubble` and `KacMoody.ccwBubble`; that these are the
bubbles defined here is proved with the other tests in `Canon/KacMoody/Bubble/Sanity.lean`, as
is the infinite Grassmannian relation in the degrees with a fake bubble.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Presented

variable {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The clockwise and the counterclockwise bubble of colour `i` with `m` dots in the region
`lam`, in any 2-category presented with the generators `KacMoody.Gen` and the cups and caps of
the second duality. The clockwise bubble is the cup `1 ⇒ E_i F_i`, then `m` dots on the strand
`E_i`, then the cap `E_i F_i ⇒ 1`. The counterclockwise bubble is the cup `1 ⇒ F_i E_i`, then
`m` dots on the strand `E_i`, then the cap `F_i E_i ⇒ 1`. -/
def bubblePair (i : I) (lam : X) (m : ℕ) :
    (𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 (PresentedBicategory.mk lam)) ×
      (𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 (PresentedBicategory.mk lam)) :=
  (cell _ _ (gen k α lam [] (Gen.lunit i) [] * gen k α lam [] (Gen.dot i) [(-1, i)] ^ m *
        gen k α lam [] (Gen.counit i) [])
      (id (mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [] i [])
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) m))
        (gen_counit_mem_cells lam [] i []))),
    cell _ _ (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ m *
        gen k α lam [] (Gen.lcounit i) [])
      (id (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [])
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) m))
        (gen_lcounit_mem_cells lam [] i []))))

end Presented

/-- The coefficient of `t^a` in the inverse of the power series `1 + ∑_{b ≥ 1} q b t^b` over a
ring `B`; this series is the one with the coefficients `q` when `q 0 = 1`, and the value `q 0`
is not used. The inverse has the constant term `1`. -/
noncomputable def inverseCoeff {B : Type*} [Ring B] (q : ℕ → B) (a : ℕ) : B :=
  PowerSeries.coeff a
    (PowerSeries.invOfUnit (PowerSeries.mk fun b => if b = 0 then 1 else q b) 1)

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- Positivity and normalisation of the dotted bubbles of colour `i` in the region `lam` of `U`,
for a family `b.1` of clockwise bubbles and a family `b.2` of counterclockwise bubbles, each
indexed by its number of dots. Positivity: `b.1 m` is zero for `m < ⟨h_i, λ⟩ - 1` and `b.2 m`
is zero for `m < -⟨h_i, λ⟩ - 1`. Normalisation: `b.1 m` is the identity of `1_λ` for
`m = ⟨h_i, λ⟩ - 1` and `b.2 m` is the identity for `m = -⟨h_i, λ⟩ - 1`. -/
def BubbleLaws (i : I) (lam : X)
    (b : (ℕ → (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))) ×
      (ℕ → (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)))) : Prop :=
  (∀ m : ℕ, (m : ℤ) < h i lam - 1 → b.1 m = 0) ∧
    (∀ m : ℕ, (m : ℤ) < -h i lam - 1 → b.2 m = 0) ∧
    (∀ m : ℕ, (m : ℤ) = h i lam - 1 → b.1 m = 𝟙 _) ∧
    ∀ m : ℕ, (m : ℤ) = -h i lam - 1 → b.2 m = 𝟙 _

/-- In `U` the clockwise bubble with fewer than
`⟨h_i, λ⟩ - 1` dots is zero. -/
theorem bubblePair_fst_eq_zero (i : I) (lam : X) (m : ℕ) (hm : (m : ℤ) < h i lam - 1) :
    (KacMoody.bubblePair i lam m :
      (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).1 = 0 := by
  have hmem : bubbleCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))
  exact cell_eq_zero_iff.2 (mem_ideal_of_mem (Set.mem_union_right _ hmem)
    (extendedRel_subset_cells h _ lam _ _ hmem))

/-- In `U` the counterclockwise bubble with fewer than
`-⟨h_i, λ⟩ - 1` dots is zero. -/
theorem bubblePair_snd_eq_zero (i : I) (lam : X) (m : ℕ) (hm : (m : ℤ) < -h i lam - 1) :
    (KacMoody.bubblePair i lam m :
      (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).2 = 0 := by
  have hmem : bubbleCCW k α lam i m ∈ extendedRel k α h c lam [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))
  exact cell_eq_zero_iff.2 (mem_ideal_of_mem (Set.mem_union_right _ hmem)
    (extendedRel_subset_cells h _ lam _ _ hmem))

/-- In `U` the clockwise bubble with `⟨h_i, λ⟩ - 1` dots is
`c λ i` times the identity of `1_λ`. -/
theorem bubblePair_fst_eq_smul_id (i : I) (lam : X) (m : ℕ) (hm : (m : ℤ) = h i lam - 1) :
    (KacMoody.bubblePair i lam m :
      (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).1 =
          (c lam i : k) • 𝟙 _ := by
  have hmem : bubbleCW k α lam i m - algebraMap k _ ((c lam i : k)) ∈
      extendedRel k α h c lam [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))
  have h4 : cell (𝟙 (obj k α h Q c lam)) (𝟙 (obj k α h Q c lam))
      (bubbleCW k α lam i m) (bubbleCW_mem_cells lam i m) =
      cell (𝟙 (obj k α h Q c lam)) (𝟙 (obj k α h Q c lam))
        (algebraMap k _ ((c lam i : k))) (algebraMap_mem_cells _ _ _) :=
    cell_eq_cell_iff.2 (mem_ideal_of_mem (Set.mem_union_right _ hmem)
      (extendedRel_subset_cells h _ lam _ _ hmem))
  exact h4.trans (cell_congr (Algebra.algebraMap_eq_smul_one _))

/-- In `U` the counterclockwise bubble with `-⟨h_i, λ⟩ - 1`
dots is `(c λ i)⁻¹` times the identity of `1_λ`. -/
theorem bubblePair_snd_eq_smul_id (i : I) (lam : X) (m : ℕ) (hm : (m : ℤ) = -h i lam - 1) :
    (KacMoody.bubblePair i lam m :
      (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).2 =
          (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _ := by
  have hmem : bubbleCCW k α lam i m - algebraMap k _ ((((c lam i)⁻¹ : kˣ) : k)) ∈
      extendedRel k α h c lam [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))))
  have h4 : cell (𝟙 (obj k α h Q c lam)) (𝟙 (obj k α h Q c lam))
      (bubbleCCW k α lam i m) (bubbleCCW_mem_cells lam i m) =
      cell (𝟙 (obj k α h Q c lam)) (𝟙 (obj k α h Q c lam))
        (algebraMap k _ ((((c lam i)⁻¹ : kˣ) : k))) (algebraMap_mem_cells _ _ _) :=
    cell_eq_cell_iff.2 (mem_ideal_of_mem (Set.mem_union_right _ hmem)
      (extendedRel_subset_cells h _ lam _ _ hmem))
  exact h4.trans (cell_congr (Algebra.algebraMap_eq_smul_one _))

/-- The dotted bubbles of colour `i` in the region `lam` of the 2-category `U` of Khovanov and
Lauda: the family of the clockwise bubbles and the family of the counterclockwise bubbles with
`m ≥ 0` dots, 2-endomorphisms of the identity 1-morphism `1_λ`, together with positivity and
normalisation (`KacMoody.U.BubbleLaws`). Each bubble is a cup and a cap of colour `i` joined to
a circle with `m` dots on it. The clockwise bubble is the cup `η' / c λ i : 1 ⇒ E_i F_i`, then
`m` dots on the strand `E_i`, then the cap `ε : E_i F_i ⇒ 1`; the counterclockwise bubble is the
cup `η : 1 ⇒ F_i E_i`, then `m` dots on the strand `E_i`, then the cap
`c λ i ε' : F_i E_i ⇒ 1`. Positivity: the
clockwise bubble with `m < ⟨h_i, λ⟩ - 1` dots and the counterclockwise bubble with
`m < -⟨h_i, λ⟩ - 1` dots are zero. Normalisation: the clockwise bubble with `⟨h_i, λ⟩ - 1` dots
and the counterclockwise bubble with `-⟨h_i, λ⟩ - 1` dots are the identity.

See more: webster-knot-invariants-higher-rep p.9
See more: khovanov-lauda-iii p.22
See more: khovanov-lauda-iii p.22
Convention: `KacMoody.U` for any `Q` and compatible bubble parameters `c`, Webster's cup `η'/c` and cap `c ε'`, so degree-zero bubbles are identities; `c = 1` gives Khovanov–Lauda's diagrams; `lam` is outside the circle; a bubble with `m` dots has degree zero exactly when `m` is the number in its normalisation. -/
def dottedBubbles (i : I) (lam : X) : {b // BubbleLaws k α h Q c i lam b} :=
  ⟨(fun m => (((c lam i)⁻¹ : kˣ) : k) • (KacMoody.bubblePair i lam m :
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
          (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).1,
      fun m => (c lam i : k) • (KacMoody.bubblePair i lam m :
        (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam)) ×
          (𝟙 (obj k α h Q c lam) ⟶ 𝟙 (obj k α h Q c lam))).2),
    fun m hm => by
      dsimp only
      rw [bubblePair_fst_eq_zero k α h Q c i lam m hm, smul_zero]
      rfl,
    fun m hm => by
      dsimp only
      rw [bubblePair_snd_eq_zero k α h Q c i lam m hm, smul_zero]
      rfl,
    fun m hm => by
      dsimp only
      rw [bubblePair_fst_eq_smul_id k α h Q c i lam m hm, smul_smul, Units.inv_mul, one_smul]
      rfl,
    fun m hm => by
      dsimp only
      rw [bubblePair_snd_eq_smul_id k α h Q c i lam m hm, smul_smul, Units.mul_inv, one_smul]
      rfl⟩

/-- The bubbles of colour `i` of degree `2 d_i a` in the region `lam` of the 2-category `U` of
Khovanov and Lauda, fake or not: the pair of the clockwise bubble with `⟨h_i, λ⟩ - 1 + a` dots
and the counterclockwise bubble with `-⟨h_i, λ⟩ - 1 + a` dots, two 2-endomorphisms of the
identity 1-morphism `1_λ`. When the number of dots is not negative, the bubble is the dotted
bubble with that many dots. When it is negative, the bubble is fake: it is the coefficient of
`t^a` in the inverse of the power series of the bubbles of the other orientation, whose
constant term is the identity and whose coefficient of `t^b`, for `b ≥ 1`, is the dotted bubble
of the other orientation of degree `2 d_i b`: the counterclockwise bubble with
`-⟨h_i, λ⟩ - 1 + b` dots for a fake clockwise bubble, the clockwise bubble with
`⟨h_i, λ⟩ - 1 + b` dots for a fake counterclockwise bubble. This is the infinite Grassmannian
relation, and the constant terms, the bubbles of degree zero, are the identity.

See more: khovanov-lauda-iii p.23
See more: khovanov-lauda-iii p.23
Convention: `KacMoody.U` for any `Q` and compatible bubble parameters `c`, bubbles as in `KacMoody.U.dottedBubbles`, `lam` outside the circle; power series have coefficients in the 2-endomorphisms of `1_λ`, and a fake bubble is a combination of products of dotted bubbles. -/
noncomputable def fakeBubbles (i : I) (lam : X) (a : ℕ) :
    End (𝟙 (obj k α h Q c lam)) × End (𝟙 (obj k α h Q c lam)) :=
  (if 0 ≤ h i lam - 1 + a then (dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + a).toNat
    else inverseCoeff (fun b => (dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + b).toNat) a,
    if 0 ≤ -h i lam - 1 + a then (dottedBubbles k α h Q c i lam).1.2 (-h i lam - 1 + a).toNat
    else inverseCoeff (fun b => (dottedBubbles k α h Q c i lam).1.1 (h i lam - 1 + b).toNat) a)

end U

end KacMoody
