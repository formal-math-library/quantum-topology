import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Lescop.BurauCofactor
import Canon.Bridge.Proofs.Lescop.LinkZeta
import Canon.Lemmas.Burau.MultiFoxColoured
import Canon.Other.Proofs.Lemmas.Braid.Burau.Form
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentRigidity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure

/-!
# The Alexander–Conway function along a line as a minor of the Fox matrix of a braid

The free differentials of Artin's automorphism of a braid word are the inverse of the coloured
Burau matrix at the inverted colours, conjugated by the colours. So, when the colours come back,
the minor of the Fox matrix of the Artin relators is a unit times that of the Burau matrix less
one. Read along integral weights, the numerator of the Alexander–Conway function of a labelled
closed braid is therefore this minor up to monomial and brackets, with an explicit sign.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.exists_mapDomain_mul_eq_adjugate`
-/

noncomputable section

open AddMonoidAlgebra Filter Topology

namespace Lescop

open Canon Canon.BraidWord Matrix

variable {n : ℕ}

/-- The crossing sum of labelled logarithms is a linear form with rational coefficients. -/
theorem exists_crossingSum_eq_sum {k : ℕ} : ∀ (w : BraidWord n) (c : Fin n → Fin k),
    ∃ q : Fin k → ℚ, ∀ u : Fin k → ℂ, crossingSum w (u ∘ c) = ∑ j, (q j : ℂ) * u j
  | [], c => ⟨0, fun u => by simp [crossingSum]⟩
  | l :: w, c => by
    obtain ⟨q, hq⟩ := exists_crossingSum_eq_sum w (labelBelow l c)
    refine ⟨q + ((if l.2 then 1 else -1) / 2 : ℚ) •
      (Pi.single (c (BraidGroup.left l.1)) 1 + Pi.single (c (BraidGroup.right l.1)) 1), fun u => ?_⟩
    rw [crossingSum, show labelBelow l (u ∘ c) = u ∘ labelBelow l c from rfl, hq]
    split_ifs <;>
      simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite (Rat.cast (K := ℂ))]
    all_goals ring

/-- The sum `t ^ (r / 2) - t ^ (-r / 2)` in one variable. -/
def lineBracket (r : ℚ) : AddMonoidAlgebra ℤ ℚ := single (r / 2) 1 - single (-(r / 2)) 1

end Lescop

namespace Canon.Link

open Complex Lescop BraidWord

variable {M : Link} {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
  {φ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {N : ℕ} {w : BraidWord (N + 1)}
  {c : Fin (N + 1) → Fin M.numComponents}

/-- The labels of a labelled closure come back to themselves. -/
theorem labelThrough_closureLabels
    (hc : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c) :
    labelThrough w c = c := by
  rw [labelThrough_eq_comp_toPerm]
  exact funext fun q => (hc.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left

/-- The numerator of the Alexander–Conway function of a labelled closed braid is the last
cofactor of the coloured Burau matrix less one, up to monomial and brackets, with the sign of
the number of crossings. -/
theorem IsAlexanderConwayFunction.exists_mul_bracket_eq_minor
    (hp : M.IsAlexanderConwayFunction (alexanderConwayValue p))
    (hc : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c) :
    ∃ κ : Fin M.numComponents → ℚ,
      p * bracket (Pi.single (c (Fin.last N)) 1) =
        (-1 : ℤ) ^ w.length • (single κ 1 *
          castExponents ((burauMatrix w (fun q => Burau.monomialUnit
          (Multiplicative.ofAdd (Pi.single (c q) 1 : Fin M.numComponents → ℤ))) - 1).adjugate
            (Fin.last N) (Fin.last N)) *
          if M.numComponents = 1 then ∏ j, bracket (Pi.single j 1) else 1) := by
  classical
  obtain ⟨q, hq⟩ := exists_crossingSum_eq_sum w c
  refine ⟨(1 / 2 : ℚ) • ((∑ r : Fin N, Pi.single (c r.castSucc) 1) - q),
    sub_eq_zero.1 (squaresHom_eq_zero_of_eventually (u₀ := fun _ => 1) ?_)⟩
  have h1 : exp (1 : ℂ) ≠ exp (-1) := by
    rw [← ofReal_one, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, Ne, ofReal_inj, Real.exp_eq_exp]
    norm_num
  have hev : ∀ᶠ u in 𝓝 (fun _ : Fin M.numComponents => (1 : ℂ)),
      ∀ j, exp (u j) - exp (-u j) ≠ 0 :=
    eventually_all.2 fun j => (show ContinuousAt (fun u : Fin M.numComponents → ℂ =>
      exp (u j) - exp (-u j)) _ by fun_prop).eventually_ne (sub_ne_zero.2 h1)
  filter_upwards [hev] with u hu
  have hf := hp.2 φ hφ N w c hc u (sub_ne_zero.1 (hu _))
  have hbr : ∀ j, squaresHom u (bracket (Pi.single j 1)) = exp (u j) - exp (-u j) := fun j => by
    simp [squaresHom_bracket, Pi.single_apply, apply_ite (Rat.cast (K := ℂ))]
  set d : ℂ := if M.numComponents = 1 then ∏ j, (exp (u j) - exp (-u j)) else 1
  have hd0 : d ≠ 0 := by
    unfold d
    split_ifs
    · exact Finset.prod_ne_zero_iff.2 fun j _ => hu j
    · exact one_ne_zero
  have hdv : squaresHom u
      (if M.numComponents = 1 then ∏ j, bracket (Pi.single j 1) else 1) = d := by
    unfold d
    split_ifs
    · rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hbr j
    · exact map_one _
  let E : AddMonoidAlgebra ℤ (Fin M.numComponents → ℤ) →+* ℂ := (squaresHom u).comp castExponents
  have hT : Units.map E.toMonoidHom ∘ (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) =
        fun r => Units.mk0 (exp (2 * (u ∘ c) r)) (exp_ne_zero _) := by
    funext r
    refine Units.ext ?_
    simp [E, Burau.monomialUnit_val, castExponents_single, Pi.single_apply,
      apply_ite (Int.cast (R := ℚ)), apply_ite (Rat.cast (K := ℂ))]
  have hminor : E ((burauMatrix w (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) - 1).adjugate
        (Fin.last N) (Fin.last N)) =
      ((burauMatrix w (fun r => Units.mk0 (exp (2 * (u ∘ c) r)) (exp_ne_zero _)) - 1).submatrix
        Fin.castSucc Fin.castSucc).det := by
    rw [det_castSucc_eq_adjugate, ← hT, ← map_burauMatrix]
    have h := congrFun (congrFun (E.map_adjugate (burauMatrix w (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) - 1)) (Fin.last N))
      (Fin.last N)
    simp only [map_sub, map_one] at h
    simpa [RingHom.mapMatrix_apply] using h
  have hexp : ∑ j, ((((1 / 2 : ℚ) •
      ((∑ r : Fin N, Pi.single (c r.castSucc) 1) - q) : Fin M.numComponents → ℚ) j : ℚ) : ℂ) *
        u j * 2 = ∑ r : Fin N, u (c r.castSucc) - ∑ j, (q j : ℂ) * u j := by
    have h : ∀ j, ((((1 / 2 : ℚ) •
        ((∑ r : Fin N, Pi.single (c r.castSucc) 1) - q) : Fin M.numComponents → ℚ) j : ℚ) : ℂ) *
          u j * 2 = (∑ r : Fin N, if j = c r.castSucc then u j else 0) - (q j : ℂ) * u j :=
      fun j => by
        simp [Finset.sum_apply, Pi.single_apply, sub_mul, mul_sub, ← Finset.sum_filter]
        ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_comm]
    simp
  rw [BraidWord.potentialNumerator, alexanderConwayValue_eq_squaresHom, hq, ← hminor,
    div_mul_eq_mul_div, div_eq_iff hd0] at hf
  rw [map_sub, map_zsmul, map_mul, map_mul, map_mul, hbr, hdv, squaresHom_single,
    Finset.mul_sum, Finset.sum_congr rfl (fun j _ => mul_comm (2 : ℂ) _), hexp, sub_eq_zero, hf]
  simp [E, mul_assoc]

/-- **The numerator along a line as a Fox minor.** Along integral weights `a`, the numerator of
the Alexander–Conway function of a labelled closed braid times the bracket of the weight of the
last position is, up to monomial and the bracket of a knot, `(-1) ^ N` times the last cofactor of
the matrix of the free differentials of the Artin relators of the `N + 1` strands, the generators
of weights `-a`. -/
theorem IsAlexanderConwayFunction.exists_mapDomain_mul_eq_adjugate
    (hp : M.IsAlexanderConwayFunction (alexanderConwayValue p))
    (hc : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c)
    (a : Fin M.numComponents → ℤ) :
    ∃ s : ℚ,
      mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p * lineBracket (a (c (Fin.last N))) =
        (-1 : ℤ) ^ N • (single s 1 * mapDomainRingHom ℤ (Int.castAddHom ℚ)
          ((Alexander.multiMatrix (_root_.Braid.artinRelator w)
            (FreeGroup.lift fun q => Multiplicative.ofAdd (-a (c q)))).adjugate
              (Fin.last N) (Fin.last N)) *
          if M.numComponents = 1 then ∏ i, lineBracket (a i) else 1) := by
  classical
  obtain ⟨κ, h⟩ := hp.exists_mul_bracket_eq_minor hc
  obtain ⟨κ', h'⟩ := exists_adjugate_sub_one_eq w (z := a ∘ c)
    ((map_labelThrough a w c).symm.trans (by rw [labelThrough_closureLabels hc]))
  let L : (Fin M.numComponents → ℚ) →+ ℚ :=
    { toFun := fun v => ∑ i, v i * (a i : ℚ)
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  let L' : (Fin M.numComponents → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i, v i * a i
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  let G := mapDomainRingHom ℤ L
  let Φ := mapDomainRingHom ℤ L'
  have hbr : ∀ j, G (bracket (Pi.single j 1)) = lineBracket (a j) := fun j => by
    rw [bracket, map_sub]
    simp [G, lineBracket, L, Pi.single_apply, div_eq_inv_mul]
  have hcomp : ∀ x, G (castExponents x) = mapDomainRingHom ℤ (Int.castAddHom ℚ) (Φ x) := by
    suffices G.comp castExponents = (mapDomainRingHom ℤ (Int.castAddHom ℚ)).comp Φ from
      DFunLike.congr_fun this
    refine AddMonoidAlgebra.ringHom_ext (fun x => ?_) fun v => ?_ <;>
    · simp only [G, Φ, RingHom.comp_apply, castExponents_single, mapDomainRingHom_apply]
      rw [mapDomain_single, mapDomain_single, mapDomain_single]
      congr 1
      simp [L, L']
  have hT : Units.map Φ.toMonoidHom ∘ (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) =
        fun r => Burau.monomialUnit (Multiplicative.ofAdd ((a ∘ c) r)) := by
    funext r
    refine Units.ext ?_
    simp [Φ, L', Burau.monomialUnit_val, Pi.single_apply]
  have hminor : Φ ((burauMatrix w (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) - 1).adjugate
        (Fin.last N) (Fin.last N)) =
      (burauMatrix w (fun r => Burau.monomialUnit (Multiplicative.ofAdd ((a ∘ c) r))) - 1).adjugate
        (Fin.last N) (Fin.last N) := by
    rw [← hT, ← map_burauMatrix]
    have h := congrFun (congrFun (Φ.map_adjugate (burauMatrix w (fun r => Burau.monomialUnit
      (Multiplicative.ofAdd (Pi.single (c r) 1 : Fin M.numComponents → ℤ))) - 1)) (Fin.last N))
      (Fin.last N)
    simp only [map_sub, map_one] at h
    simpa [RingHom.mapMatrix_apply] using h
  refine ⟨L κ + (κ' : ℚ), ?_⟩
  have hden : G (if M.numComponents = 1 then ∏ j, bracket (Pi.single j 1) else 1) =
      if M.numComponents = 1 then ∏ i, lineBracket (a i) else 1 := by
    split_ifs
    · rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hbr j
    · exact map_one _
  have hG := congrArg G h
  rw [map_mul, hbr, map_zsmul, map_mul, map_mul, hden, hcomp, hminor, h', map_zsmul, map_mul,
    mul_smul_comm, smul_mul_assoc, smul_smul] at hG
  have hκ : G (single κ 1) * mapDomainRingHom ℤ (Int.castAddHom ℚ) (single κ' 1) =
      single (L κ + (κ' : ℚ)) 1 := by
    simp only [G, mapDomainRingHom_apply]
    rw [mapDomain_single, mapDomain_single, single_mul_single, one_mul]
    rfl
  rw [← mul_assoc (G (single κ 1)), hκ] at hG
  rw [← pow_add, ← add_assoc, pow_add _ (w.length + w.length), Even.neg_one_pow ⟨_, rfl⟩,
    one_mul] at hG
  exact hG

end Canon.Link

end
