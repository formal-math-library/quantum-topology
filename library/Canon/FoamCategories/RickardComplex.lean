/-
Rickard complexes in the completed categorified quantum group.
-/
import Canon.Lemmas.FoamCategories.Rickard.Differentials
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Rickard complexes

For a node `i` and a weight `λ`, with `n = |⟨h_i, λ⟩|`, the Rickard complex `T_i 1_λ` has in
degree `s ≥ 0` a shift of `E_i^(n + s) F_i^(s) 1_λ` or of `F_i^(n + s) E_i^(s) 1_λ`, as
`⟨h_i, λ⟩` is negative or not, and its differentials are cups; the complex `T_i^{-1} 1_λ` has in
degree `-s` the adjoint terms and its differentials are caps.

* `FoamCat.rickardComplex`: the complex `T_i 1_λ`.
* `FoamCat.rickardComplexInv`: the complex `T_i^{-1} 1_λ`.

Both go from `λ` to `λ - ⟨h_i, λ⟩ α_i` in the completed 2-category of `KacMoody.U`. For the
categorified `gl_m` of `FoamCat.CategorifiedGl` the data are the simple roots and coroots
of `QuantumGroup.ReductiveDatum.gl m`, `FoamCat.glQ` and `FoamCat.glBubble`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X)

/-- The sign of the left block of the terms of `T_i 1_λ` with `⟨h_i, λ⟩ = m`: `-1` (letters
`F_i`) if `0 ≤ m` and `1` (letters `E_i`) otherwise. -/
def rickardSign (m : ℤ) : ℤˣ :=
  if 0 ≤ m then -1 else 1

/-- The sign of the left block of the terms of `T_i^{-1} 1_λ` with `⟨h_i, λ⟩ = m`: `1` (letters
`E_i`) if `0 < m` and `-1` (letters `F_i`) otherwise. -/
def rickardInvSign (m : ℤ) : ℤˣ :=
  if 0 < m then 1 else -1

/-- The exponents `|m| + s` and `s` of the terms of `T_i 1_λ` lead to the reflected weight. -/
theorem rickardSign_mul (m : ℤ) (s : ℕ) :
    (rickardSign m : ℤ) * m = (s : ℤ) - ((m.natAbs + s : ℕ) : ℤ) := by
  unfold rickardSign
  split_ifs <;> simp only [Units.val_neg, Units.val_one, Nat.cast_add] <;> omega

/-- The exponents `s` and `|m| + s` of the terms of `T_i^{-1} 1_λ` lead to the reflected
weight. -/
theorem rickardInvSign_mul (m : ℤ) (s : ℕ) :
    (rickardInvSign m : ℤ) * m = ((m.natAbs + s : ℕ) : ℤ) - (s : ℤ) := by
  unfold rickardInvSign
  split_ifs <;> simp only [Units.val_neg, Units.val_one, Nat.cast_add] <;> omega

/-- The empty direct sum of 1-morphisms from `λ` to its reflection. -/
def reflectZero : ReflectHom k α h Q c C hα hQ0 hQ i lam :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (Idempotents.toKaroubi _).obj { ι := PEmpty.{1}, X := fun x => x.elim }

/-- The empty direct sum is a zero object. -/
theorem isZero_reflectZero : Limits.IsZero (reflectZero k α h Q c C hα hQ0 hQ i lam) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine (Limits.IsZero.iff_id_eq_zero _).2 (Idempotents.Karoubi.hom_ext _ _ ?_)
  funext x
  exact x.elim

/-- The term of cohomological degree `p` of `T_i 1_λ`. -/
def rickardTerm : ℤ → ReflectHom k α h Q c C hα hQ0 hQ i lam
  | .ofNat s => blocksObj k α h Q c C hα hQ0 hQ (rickardSign (h i lam)) i lam
      ((h i lam).natAbs + s) s (rickardSign_mul _ s) (-((C.d i : ℤ) * s))
  | .negSucc _ => reflectZero k α h Q c C hα hQ0 hQ i lam

/-- The differential of `T_i 1_λ` out of degree `p`. -/
def rickardDiff : ∀ p : ℤ, rickardTerm k α h Q c C hα hQ0 hQ i lam p ⟶
    rickardTerm k α h Q c C hα hQ0 hQ i lam (p + 1)
  | .ofNat s => cupHom k α h Q c C hα hQ0 hQ (rickardSign_mul (h i lam) s) _
      (-((C.d i : ℤ) * (s + 1 : ℕ))) (by push_cast; ring)
  | .negSucc _ => 0

/-- The term of cohomological degree `p` of `T_i^{-1} 1_λ`. -/
def rickardInvTerm : ℤ → ReflectHom k α h Q c C hα hQ0 hQ i lam
  | .ofNat 0 => blocksObj k α h Q c C hα hQ0 hQ (rickardInvSign (h i lam)) i lam
      0 (h i lam).natAbs (rickardInvSign_mul _ 0) 0
  | .ofNat (_ + 1) => reflectZero k α h Q c C hα hQ0 hQ i lam
  | .negSucc s => blocksObj k α h Q c C hα hQ0 hQ (rickardInvSign (h i lam)) i lam
      (s + 1) ((h i lam).natAbs + (s + 1)) (rickardInvSign_mul _ (s + 1))
      ((C.d i : ℤ) * (s + 1 : ℕ))

/-- The differential of `T_i^{-1} 1_λ` out of degree `p`. -/
def rickardInvDiff : ∀ p : ℤ, rickardInvTerm k α h Q c C hα hQ0 hQ i lam p ⟶
    rickardInvTerm k α h Q c C hα hQ0 hQ i lam (p + 1)
  | .ofNat _ => 0
  | .negSucc 0 => capHom k α h Q c C hα hQ0 hQ (rickardInvSign_mul (h i lam) 0) _ 0 (by simp)
  | .negSucc (s + 1) => capHom k α h Q c C hα hQ0 hQ (rickardInvSign_mul (h i lam) (s + 1)) _
      ((C.d i : ℤ) * (s + 1 : ℕ)) (by push_cast; ring)

/-- The Rickard complex `T_i 1_λ` in the completed category of 1-morphisms from `λ` to
`s_i λ = λ - ⟨h_i, λ⟩ α_i`. Let `l = ⟨h_i, λ⟩`. Its term in cohomological degree `s ≥ 0` is
`E_i^(-l + s) F_i^(s) 1_λ` if `l < 0` and `F_i^(l + s) E_i^(s) 1_λ` if `l ≥ 0`, moved by `s`
units of the grading; it is zero in negative degrees. The differential out of degree `s` is the
cup between the two thick strands, that is, the cup between the two blocks of thin strands cut
down by the idempotents of the divided powers. It is stated for any symmetrisable datum with
`Q i i = 0`, the source's case being `sl_m` and `gl_m`.

See more: queffelec-rose-athfraksl-n-foam p.58
Convention: the source's `{s}` is the shift `-d_i s` here, so cups have degree zero; `η'_i` is divided by the bubble parameter to its right, as by Cautis and Lauda; at `l = 0` the form with `F_i` on the left, isomorphic over a field to the other; any symmetrisable datum with `Q i i = 0`. -/
def rickardComplex : CochainComplex (ReflectHom k α h Q c C hα hQ0 hQ i lam) ℤ :=
  CochainComplex.of (rickardTerm k α h Q c C hα hQ0 hQ i lam)
    (rickardDiff k α h Q c C hα hQ0 hQ i lam) fun
    | .ofNat s => cupHom_comp_cupHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)
    | .negSucc _ => Limits.zero_comp

/-- The Rickard complex `T_i^{-1} 1_λ` in the completed category of 1-morphisms from `λ` to
`s_i λ = λ - ⟨h_i, λ⟩ α_i`. Let `l = ⟨h_i, λ⟩`. Its term in cohomological degree `-s ≤ 0` is
`E_i^(s) F_i^(l + s) 1_λ` if `l > 0` and `F_i^(s) E_i^(-l + s) 1_λ` if `l ≤ 0`, moved by `-s`
units of the grading; it is zero in positive degrees. The differential into degree `-s` splits a
thin strand off each of the two thick strands and closes the two by a cap.

See more: queffelec-rose-athfraksl-n-foam p.59
Convention: the weight `λ` on the right is the source's `s_i λ`, so its sign conditions are reversed; its `{-s}` is the shift `d_i s` here; `ε'_i` is multiplied by the bubble parameter to its right; at `l = 0` `F_i` on the left, isomorphic over a field to the other; any symmetrisable datum with `Q i i = 0`. -/
def rickardComplexInv : CochainComplex (ReflectHom k α h Q c C hα hQ0 hQ i lam) ℤ :=
  CochainComplex.of (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
    (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) fun
    | .ofNat _ => Limits.zero_comp
    | .negSucc 0 => Limits.comp_zero
    | .negSucc 1 => capHom_comp_capHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)
    | .negSucc (_ + 2) => capHom_comp_capHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)

end FoamCat

end
