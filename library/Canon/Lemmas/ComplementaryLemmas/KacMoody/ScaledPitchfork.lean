/-
Cups of the second duality of Rouquier's 2-category and strands of another colour, for bubble
parameters that follow the matrix `Q` up to scalars.
-/
import Canon.Lemmas.KacMoody.Brundan.CyclicCrossing

/-!
# The mixed pitchfork for general bubble parameters

In Rouquier's 2-category `KacMoody.A` let `η'`, `ε'` be the cups and caps of the second duality
(`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`) for bubble parameters `c`, and let `t_ij` be the
coefficient of `u ^ (-a_ij)` in `Q_ij`. For `i ≠ j` the library's mixed pitchfork
`KacMoody.ZlunitA_Zcross_Zsigma` moves the cup `η'_j` through a strand `E_i`, when
`c (λ + α_i) j = t_ji c λ j`. This file treats parameters with
`r_ji c (λ + α_i) j = t_ji c λ j` for scalars `r_ij`; then the pitchfork holds up to the factor
`r_ji` (`ComplementaryLemmas.BarPrime.lunit_cross_sigma`), and so does its rotation through a strand
`F_j` (`ComplementaryLemmas.BarPrime.lunit_crossF`).

The two duals of the crossing `τ_ij` then differ by the factor `r_ij / r_ji`. In the form used
for Rouquier's relation `(f^∨)^∨ = f`, the double dual `D_ij` of `τ_ij`, with `η`, `ε` for the
first dual and `η'`, `ε'` for the second, satisfies `r_ji D_ij = r_ij τ_ij`
(`ComplementaryLemmas.BarPrime.doubleDual_cross`).
-/

universe u v w

open PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k} (C : QuantumGroup.CartanDatum I)

/-- The mixed pitchfork for bubble parameters `c` with `r_ji c (λ + α_i) j = t_ji c λ j`: for
`i ≠ j`, `(E_i η'_j) ; (τ_ij F_j) ; (E_j σ_ij) = r_ji (η'_j E_i)`. -/
theorem lunit_cross_sigma [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (r : I → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → r i j * c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) j v
        (Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v f)) =
      (r j i : k) • ZlunitA c a ur j ((1, i) :: v) f := by
  have hμ : wordAct (act α) ((1, i) :: v) a = wordAct (act α) v a + α i := by
    rw [wordAct_cons, act_one]
  have hD : h j (wordAct (act α) ((1, i) :: v) a) =
      h j (wordAct (act α) v a) + C.cartan j i := by
    rw [hμ, map_add, hα]
  have hneg := C.cartan_nonpos j i hij.symm
  have hcc : (r j i : k) * (c (wordAct (act α) ((1, i) :: v) a) j : k) =
      (c (wordAct (act α) v a) j : k) * (t j i : k) := by
    rw [hμ, ← Units.val_mul, hc _ _ _ hij.symm, Units.val_mul, mul_comm]
  by_cases hd : 0 < h j (wordAct (act α) v a)
  · by_cases hd' : 0 < h j (wordAct (act α) ((1, i) :: v) a)
    · rw [ZlunitA_of_pos _ _ _ _ hd, ZlunitA_of_pos _ _ _ _ hd',
        Zphi_Zcross_Zsigma_of_pos C hα hQsymm hQ t ht a ur hij v hd' f, smul_smul, smul_smul, hcc]
    · rw [ZlunitA_of_pos _ _ _ _ hd, ZlunitA_of_nonpos _ _ _ _ (not_lt.1 hd'),
        Zphi_Zcross_Zsigma_of_nonpos C hα hQ t ht a ur hij v hd (not_lt.1 hd') f, smul_neg,
        smul_neg, smul_smul, smul_smul, hcc]
  · have hd' : h j (wordAct (act α) ((1, i) :: v) a) ≤ 0 := by
      rw [hD]
      linarith [not_lt.1 hd]
    rw [ZlunitA_of_nonpos _ _ _ _ (not_lt.1 hd), ZlunitA_of_nonpos _ _ _ _ hd',
      Zunit_Zdots_Zpsi_Zcross_Zsigma C hα hQsymm hQ t ht a ur hij v (not_lt.1 hd) f, smul_neg,
      smul_smul, smul_smul, hcc]

/-- The same pitchfork with the sideways crossing on the other side: for `i ≠ j`,
`r_ji (η'_j E_i) ; (E_j ψ_ij) = (E_i η'_j) ; (τ_ij F_j)`. -/
theorem lunit_psi [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (r : I → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → r i j * c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    (r j i : k) • ZlunitA c a ur j ((1, i) :: v) (Zpsi a ((1, j) :: ur) i j v f) =
      ZlunitA c a ((1, i) :: ur) j v (Zcross a ur i j ((-1, j) :: v) f) := by
  have e := lunit_cross_sigma C hα hQsymm hQ t ht c r hc a ur hij v (Zpsi a ((1, j) :: ur) i j v f)
  rw [Zsigma_Zpsi_of_ne a ((1, j) :: ur) hij, Zcross_P a _ _ _ _ _ _ (by simp)] at e
  exact e.symm

/-- The cup `η'_i` slides through a strand `F_j` on its right up to the factor `r_ij`: for
`i ≠ j`, `(η'_i F_j) ; (E_i τ'_ij) = r_ij (F_j η'_i) ; (ψ_ij F_i)`. -/
theorem lunit_crossF [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (r : I → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → r i j * c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i ((-1, j) :: v) (ZcrossF a ((1, i) :: ur) i j v f) =
      (r i j : k) • ZlunitA c a ((-1, j) :: ur) i v (Zpsi a ur i j ((-1, i) :: v) f) := by
  have e := ZlunitA_ZcrossF_Zsigma (c := c) a ur i j v (r i j : k)
    (fun g => lunit_cross_sigma C hα hQsymm hQ t ht c r hc a ((-1, j) :: ur) hij.symm
      ((-1, j) :: v) g) (Zpsi a ur i j ((-1, i) :: v) f)
  have hP : ZcrossF a ((1, i) :: ur) i j v (P a ur ((1, i) :: (-1, j) :: (-1, i) :: v) f) =
      ZcrossF a ((1, i) :: ur) i j v f := by
    rw [← P_cons]
    exact (isCellOp_crossF a i j).sees ((1, i) :: ur) v f
  rwa [Zsigma_Zpsi_of_ne a ur hij, hP] at e

/-- The double dual of the crossing `τ_ij` for `i ≠ j`, between the words `ur.reverse` and `v`:
the first dual is `τ'_ij`, made with `η` and `ε`, and the second is made with `η'` and `ε'`.
With `r_ij c (λ + α_j) i = t_ij c λ i`, it is `τ_ij` up to the factor `r_ij / r_ji`. -/
theorem doubleDual_cross [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc₀ : ∀ lam i, c (lam + α i) i = c lam i) (r : I → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → r i j * c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    (r j i : k) • ZlunitA c a ur j ((1, i) :: (1, j) :: v)
        (ZlunitA c a ((1, j) :: ur) i ((-1, j) :: (1, i) :: (1, j) :: v)
          (ZcrossF a ((1, i) :: (1, j) :: ur) i j ((1, i) :: (1, j) :: v)
            (ZlcounitA c a ((-1, j) :: (1, i) :: (1, j) :: ur) i ((1, j) :: v)
              (ZlcounitA c a ((1, i) :: (1, j) :: ur) j v f)))) =
      (r i j : k) • Zcross a ur i j v f := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have e1 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zpsi a ((1, j) :: ur) i j ((-1, i) :: (1, i) :: (1, j) :: v)
        (ZlcounitA c a ((-1, j) :: (1, i) :: (1, j) :: ur) i ((1, j) :: v) g) =
      ZlcounitA c a ((1, i) :: (-1, j) :: (1, j) :: ur) i ((1, j) :: v)
        (Zpsi a ((1, j) :: ur) i j ((1, j) :: v) g) := fun g =>
    (isCellOp_gen (isGenFam_psi i j) a).exch (isCellOp_lcounitA c a i) ((1, j) :: ur) []
      ((1, j) :: v) g
  have e2 : Zcross a ur i j ((-1, j) :: (1, j) :: v)
        (ZlcounitA c a ((1, i) :: (1, j) :: ur) j v f) =
      ZlcounitA c a ((1, j) :: (1, i) :: ur) j v (Zcross a ur i j v f) :=
    (isCellOp_cross a i j).exch (isCellOp_lcounitA c a j) ur [] v f
  rw [lunit_crossF C hα hQsymm hQ t ht c r hc a ((1, j) :: ur) hij, e1,
    ZlunitA_ZlcounitA hQ₀ (hα' i) (fun lam => hc₀ lam i), P_Zpsi a _ _ _ _ _ _ (by simp),
    map_smul, smul_comm, lunit_psi C hα hQsymm hQ t ht c r hc a ur hij, e2,
    ZlunitA_ZlcounitA hQ₀ (hα' j) (fun lam => hc₀ lam j), P_Zcross a _ _ _ _ _ _ (by simp)]

end ComplementaryLemmas.BarPrime
