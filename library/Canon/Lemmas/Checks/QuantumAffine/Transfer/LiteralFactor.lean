/-
The number printed in the theorem on the spectra of twisted transfer matrices.
-/
import Canon.Lemmas.Published5.QCharacterTrace.HighestVector
import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.WeightBound
import Canon.Lemmas.RootSystem.TypeASimple

/-!
# The printed number `a_i` of the spectra of transfer matrices

Frenkel and Hernandez express the eigenvalues of the transfer matrices on a tensor product of simple
modules of highest weight `ω` by the q-character, with a number `a_i` for each node.  In
`QuantumGroup.QuantumAffine.transferMatrixSpectra` it is
`a_i = ∏_j q_j^{-(C⁻¹)_{ji} ω(α_j^∨)} = q^{-(ω_i, ω)}`.  The source prints `ω(α_i^∨)` for
`ω(α_j^∨)`.  The values at `z = 0` of the transfer matrices on a highest vector determine the
numbers, and for `sl(3)` those printed are not the right ones.

## Main results

* `Checks.LiteralFactor.HasSpectra`: the claim with arbitrary numbers `a_i`.
* `Checks.LiteralFactor.HasSpectra.eq_exp`: it determines them, as `q^{-(ω_i, ω)}`.
* `Checks.LiteralFactor.not_hasSpectra_literal`: with the numbers as printed, our formal reading of it fails in Lean.
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer _root_.QuantumAffine
open scoped ModuleCat

namespace Checks.LiteralFactor

section General

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The constant term of the q-character with `Y_{i,a}` replaced by a series that starts with `κ_i`
is the value of the character at the point `κ` of the torus. -/
theorem constantCoeff_ratioSum (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) (κ : I → ℂˣ) (r : I × ℂˣ → (PowerSeries ℂ)ˣ)
    (hr : ∀ x, PowerSeries.constantCoeff (r x : PowerSeries ℂ) = κ x.1) :
    PowerSeries.constantCoeff (ratioSum (qCharacter C q V).coeff r) =
      (character C q V).coeff.sum fun y c => (c : ℂ) * weightValue κ (.ofAdd y) := by
  have hm : ∀ m : I × ℂˣ →₀ ℤ, Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom
      (m.prod fun x e => r x ^ e) = ∏ i, κ i ^ monomialWeight m i := fun m => by
    have h1 : ∀ x, Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom (r x) = κ x.1 :=
      fun x => Units.ext (hr x)
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _), map_mul, hf,
        hg, ← Finset.prod_mul_distrib]
      simp [zpow_add]
    | single x n =>
      rw [Finsupp.prod_single_index (zpow_zero _), map_zpow, h1, monomialWeight_single,
        Finset.prod_eq_single x.1 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
          fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]
  rw [character_eq_mapDomain_qCharacter hC hq V.typeOne, ratioSum, map_finsuppSum]
  refine Eq.trans (Finsupp.sum_congr fun m _ => ?_)
    (Finsupp.sum_mapDomain_index (f := monomialWeight) (by simp) fun _ _ _ => by
      push_cast; ring).symm
  rw [map_mul, map_intCast]
  exact congrArg _ (congrArg Units.val (hm m))

/-- The last claim of the theorem on the spectra of transfer matrices, with the numbers `a ω i` for
the weight `ω`: the eigenvalues of all `t_V(z, u)` on a joint eigenvector in a tensor product `W`
of simple modules are the q-characters with `Y_{i,b}` replaced by
`q_i^{ht_i} (a ω i) u_i g_i(z b q_i⁻¹) / g_i(z b q_i)`. -/
def HasSpectra (C : CartanDatum I) (q : ℂˣ) {h : ℂ} (hh : Complex.exp h = q)
    (a : (I → ℤ) → I → ℂ) : Prop :=
  ∀ W : TypeOneModule C q, IsTensorOfSimples C q W →
    ∀ (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ), IsHighestMonomial C q W ω top →
      ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
        MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
        ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
        ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 → w ∈ weightSpace C q W y →
          (∀ V m, w ∈ Module.End.maxGenEigenspace
            ((transferMatrix C q hh (Borel.restrict C q V) u m).1 W) (μ V m)) →
          ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
            ∀ V : TypeOneModule C q,
              HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
                (qCharacter C q V).coeff.sum fun mon c => (c : LaurentSeries ℂ) *
                  mon.prod fun x e =>
                    (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C
                        (((q : ℂ) ^ C.d x.1) ^ ht x.1 * a ω x.1 * (u x.1 : ℂ))) *
                      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                        ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)
                        ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1)) /
                      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                        ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)
                        ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1))) ^ e

/-- A ratio of series that start with `1`, times `κ`, starts with `κ`. -/
theorem constantCoeff_ratioUnit (κ : ℂˣ) (a b : ℂ) (G : PowerSeries ℂ)
    (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.constantCoeff (ratioUnit κ a b G hG : PowerSeries ℂ) = κ := by
  have h1 : ∀ (p : PowerSeries ℂ) (hp : PowerSeries.constantCoeff p = 1),
      Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom (oneUnit p hp) = 1 :=
    fun p hp => Units.ext hp
  refine congrArg Units.val (?_ : Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom
    (ratioUnit κ a b G hG) = κ)
  rw [ratioUnit, map_div, map_mul, h1, h1, mul_one, div_one]
  exact Units.ext (PowerSeries.constantCoeff_C _)

/-- **The numbers `a_i` are forced at `z = 0`**: if the claim holds with numbers other than zero,
they are `a_i = q^{-(ω_i, ω)}`. -/
theorem HasSpectra.eq_exp (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    {hh : Complex.exp h = q} {a : (I → ℤ) → I → ℂ} (ha : HasSpectra C q hh a)
    {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (htop : IsHighestMonomial C q W ω top) (h0 : ∀ i, a ω i ≠ 0) (i : I) :
    a ω i = Complex.exp (-h * (weightPairing C (Pi.single i 1) ω : ℂ)) := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  obtain ⟨e₀, f₀, hΘ⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hfin hind hq).exists
  obtain ⟨P, hP, hPu⟩ := ha W hW ω top htop
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop.1
  obtain ⟨V, hV⟩ := exists_fundamental hq hfin i 1
  let κ := shiftConst C q h ω 0
  let b : I → ℂˣ := fun i => Units.mk0 (a ω i) (h0 i)
  -- the difference of the two values of the character of a fundamental module `V`
  let f : TorusAlgebra I := (character C q V).coeff.sum fun z c =>
    AddMonoidAlgebra.single z ((c : ℂ) * (weightValue b (.ofAdd z) - weightValue κ (.ofAdd z)))
  have hf : f = 0 := Published5.QCharacterTrace.eq_zero_of_forall_torusEval hP fun u hu => by
    let μ := fun V m => PowerSeries.coeff m (eigenSeries C q h ω top 0 u (fun x => x.2.elim0) V)
    have hT : ∀ V m, (transferMatrix C q hh (Borel.restrict C q V) u m).1 W w = μ V m • w :=
      fun V m => by
        rw [FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum]
        exact Published5.QCharacterTrace.torusSum_twistedTrace_highest hfin hind hgcd hq hh hΘ hW
          htop hw V u m
    obtain ⟨Q, hQ, hQV⟩ := hPu u hu ω 0 (fun j => by simp) μ w hw0 hw
      fun V m => (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by
        rw [pow_one, LinearMap.sub_apply, hT]
        simp⟩
    have hQ1 : Q = polyOf 0 fun x => x.2.elim0 := funext fun i => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hQ i).2, (hQ i).1, polyOf]
      simp
    have h1 : eigenSeries C q h ω top 0 u (fun x => x.2.elim0) V =
        ratioSum (qCharacter C q V).coeff fun x => ratioUnit (b x.1 * u x.1)
          ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹) ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)
          (modelSeries C q top 0 (fun x => x.2.elim0) x.1)
          (constantCoeff_modelSeries C q top 0 _ x.1) := by
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
      rw [ofPowerSeries_ratioSum]
      refine Eq.trans ?_ ((hQV V).trans (Finsupp.sum_congr fun m _ => congrArg _
        (Finsupp.prod_congr fun x _ => congrArg (· ^ _) ?_)))
      · congr 1
        ext m
        rw [PowerSeries.coeff_mk]
      · rw [ofPowerSeries_ratioUnit, hQ1]
        simp [modelSeries, b]
    have h2 := (constantCoeff_ratioSum hfin hq V (fun i => κ i * u i) _ fun x =>
      (constantCoeff_ratioUnit _ _ _ _ _).trans rfl).symm.trans
        ((congrArg PowerSeries.constantCoeff h1).trans
          (constantCoeff_ratioSum hfin hq V (fun i => b i * u i) _ fun x =>
            constantCoeff_ratioUnit _ _ _ _ _))
    have hm : ∀ (v : I → ℂˣ) (z : I → ℤ), weightValue (fun i => v i * u i) (.ofAdd z) =
        weightValue v (.ofAdd z) * ((∏ i, u i ^ z i : ℂˣ) : ℂ) := fun v z => by
      simp [weightValue, mul_zpow, Finset.prod_mul_distrib]
    rw [map_finsuppSum, ← sub_eq_zero.2 h2.symm, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [torusEval_single, hm, hm, smul_eq_mul]
    ring
  -- its coefficient at the fundamental weight
  have h1 : (character C q V).coeff (Pi.single i 1) = 1 := by
    rw [coeff_character hq]
    exact_mod_cast (finrank_weightSpace_le hq hfin hV).2.1
  have h2 := congrArg (fun g => AddMonoidAlgebra.coeff g (Pi.single i 1)) hf
  simp only [f, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, Finset.sum_ite_eq'] at h2
  rw [if_pos (Finsupp.mem_support_iff.2 fun h => one_ne_zero (h1.symm.trans h)), h1, Int.cast_one,
    one_mul, sub_eq_zero] at h2
  have hv : ∀ v : I → ℂˣ, weightValue v (.ofAdd (Pi.single i 1)) = v i := fun v => by
    refine congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj => ?_) fun h =>
      absurd (Finset.mem_univ _) h).trans ?_)
    · simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hv, hv] at h2
  exact h2.trans ((coe_shiftConst C q h ω 0 i).trans (by simp))

end General

/-- The inverse of the Cartan matrix of `sl(3)`. -/
theorem inv_cartan_typeA_two : ((CartanDatum.typeA 2).cartan.map (Int.castRingHom ℚ))⁻¹ =
    !![2 / 3, 1 / 3; 1 / 3, 2 / 3] := by
  have h : ∀ i j : Fin 2, (CartanDatum.typeA 2).cartan i j = if i = j then 2 else -1 := by
    simp only [Fin.forall_fin_two]
    decide
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [h] <;> norm_num

/-- **Read literally, the number gives a claim that, as we formalise it, fails in Lean** for `sl(3)`: with
`∏_j q_j^{-(C⁻¹)_{ji} ω(α_i^∨)}` it fails on the first fundamental module. -/
theorem not_hasSpectra_literal {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q) :
    ¬ HasSpectra (CartanDatum.typeA 2) q hh fun ω i => ∏ j, Complex.exp
      (-h * ((CartanDatum.typeA 2).d j *
        ((CartanDatum.typeA 2).cartan.map (Int.castRingHom ℚ))⁻¹ j i * ω i : ℚ)) := by
  intro H
  have hC := CartanDatum.isSimple_typeA (n := 2) one_le_two
  obtain ⟨W, hW⟩ := exists_fundamental hq hC.1 (0 : Fin 2) 1
  have htop := isHighestMonomial_of_hasTopMonomial hC.1 hq
    (GarsideBaxter.hasTopMonomial_of_isKirillovReshetikhin hC.1 hq hW)
  have h1 := H.eq_exp hC hq (.simple W hW.2.2.1) htop
    (fun _ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) 0
  have hω : monomialWeight (stringExponent (qPow (CartanDatum.typeA 2) q 0) (0 : Fin 2) 1 1) =
      Pi.single 0 1 := by
    rw [show stringExponent _ (0 : Fin 2) 1 (1 : ℂˣ) = Finsupp.single (0, 1) 1 by
      simp [stringExponent], monomialWeight_single]
  have hd : ∀ i : Fin 2, ((CartanDatum.typeA 2).d i : ℚ) = 1 := fun _ => Nat.cast_one
  have h2 : weightPairing (CartanDatum.typeA 2) (Pi.single 0 1) (Pi.single 0 1) = 2 / 3 := by
    rw [weightPairing_def, inv_cartan_typeA_two, Fin.sum_univ_two, hd]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : ∑ j : Fin 2, ((CartanDatum.typeA 2).d j *
      ((CartanDatum.typeA 2).cartan.map (Int.castRingHom ℚ))⁻¹ j 0 *
        (Pi.single 0 1 : Fin 2 → ℤ) 0 : ℚ) = 1 := by
    rw [inv_cartan_typeA_two, Fin.sum_univ_two, hd, hd]
    norm_num
  rw [hω, ← Complex.exp_sum, ← Finset.mul_sum, ← Rat.cast_sum, h2, h3] at h1
  have h4 : Complex.exp h =
      (Complex.exp (-h * ((2 / 3 : ℚ) : ℂ)) / Complex.exp (-h * ((1 : ℚ) : ℂ))) ^ 3 := by
    rw [← Complex.exp_sub, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h1, div_self (Complex.exp_ne_zero _), one_pow, hh] at h4
  exact hq ((Units.ext h4 : q = 1) ▸ IsOfFinOrder.one)

end Checks.LiteralFactor
