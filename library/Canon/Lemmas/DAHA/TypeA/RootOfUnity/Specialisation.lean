/-
The integral forms of the Macdonald polynomials at arbitrary parameters.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ParameterLift
import Canon.Lemmas.DAHA.TypeA.Stable.Knop
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldFamily

/-!
# Specialised integral forms

The integral form of a Macdonald polynomial at independent parameters has coefficients in
`ℤ[q⁻¹, t]`, so it has a value at any parameters `c`, `v`, with `q = c²`.  The value is symmetric,
triangular, an eigenvector of the symmetric functions of the `Y` and of the twist, with the
leading coefficient `boxNorm` and the product of the boxes as its value at `t^(-ρ)`.

## Main results

* `DAHA.TypeA.mem_span_orbitSum`: symmetric polynomials are combinations of orbit sums.
* `DAHA.TypeA.exists_specialised_integralForm`: the specialised form with its properties.
-/

noncomputable section

namespace DAHA.TypeA

variable {K₀ K : Type*} [Field K₀] [Field K] {n : ℕ} {c₀ v₀ : K₀ˣ} {c v : Kˣ}

/-! ### Symmetric polynomials -/

variable (K n) in
/-- The sum of the different permutations of a monomial. -/
def monomialOrbitSum (a : Exponent n) : Laurent K n :=
  ∑ b ∈ Finset.univ.image fun σ : Equiv.Perm (Fin (n + 1)) => a ∘ σ, mon b

/-- The coefficients of an orbit sum. -/
theorem coeff_monomialOrbitSum (a b : Exponent n) :
    (monomialOrbitSum K n a).coeff b =
      if b ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) => a ∘ σ) then 1 else 0 := by
  classical
  simp [monomialOrbitSum, mon, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply,
    Finsupp.finsetSum_apply]

/-- Orbit sums are symmetric. -/
theorem simpleSwap_monomialOrbitSum (a : Exponent n) (i : Fin n) :
    simpleSwap i (monomialOrbitSum K n a) = monomialOrbitSum K n a := by
  classical
  simp only [monomialOrbitSum, map_sum, simpleSwap_mon]
  refine Finset.sum_nbij' (swapExponent i) (swapExponent i) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro b hb
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_image.2 ⟨σ * Equiv.swap i.castSucc i.succ, Finset.mem_univ _, rfl⟩
  · intro b hb
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_image.2 ⟨σ * Equiv.swap i.castSucc i.succ, Finset.mem_univ _, rfl⟩
  · exact fun b _ => (swapExponent i).left_inv b
  · exact fun b _ => (swapExponent i).left_inv b

/-- Orbit sums lift to orbit sums. -/
theorem laurentLifts_monomialOrbitSum {S : Subring (K₀ × K)} (a : Exponent n) :
    LaurentLifts S (monomialOrbitSum K₀ n a) (monomialOrbitSum K n a) :=
  .sum fun b _ => laurentLifts_mon b

/-- **A symmetric polynomial is a combination of orbit sums.** -/
theorem mem_span_orbitSum {b : Laurent K n} (hb : ∀ i, simpleSwap i b = b) :
    b ∈ Submodule.span K (Set.range (monomialOrbitSum K n)) := by
  classical
  induction h : b.coeff.support.card using Nat.strong_induction_on generalizing b with
  | _ d ih =>
  subst h
  rcases b.coeff.support.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [Finsupp.support_eq_empty] at h0
    rw [show b = 0 from AddMonoidAlgebra.ext (by simpa using h0)]
    exact zero_mem _
  · set r := b - b.coeff a • monomialOrbitSum K n a
    have hr : ∀ x, r.coeff x =
        if x ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) => a ∘ σ) then 0
        else b.coeff x := by
      intro x
      simp only [r, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, coeff_monomialOrbitSum, smul_eq_mul]
      split_ifs with hx
      · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hx
        rw [coeff_comp_perm hb a σ, mul_one, sub_self]
      · rw [mul_zero, sub_zero]
    have hlt : r.coeff.support.card < b.coeff.support.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ha, ?_⟩)
      · intro x hx
        rw [Finsupp.mem_support_iff, hr] at hx
        rw [Finsupp.mem_support_iff]
        exact fun h0 => hx (by rw [h0, ite_self])
      · have ha' : a ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) => a ∘ σ) :=
          Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
        rw [Finsupp.mem_support_iff, hr, if_pos ha']
        simp
    have hmem := ih _ hlt (b := r) (fun i => by
      rw [map_sub, map_smul, hb, simpleSwap_monomialOrbitSum]) rfl
    rw [← sub_add_cancel b (b.coeff a • monomialOrbitSum K n a)]
    exact add_mem hmem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-! ### Lifts -/

/-- Lifts at independent parameters are unique. -/
theorem LaurentLifts.unique (h : IndependentParameters c₀ v₀) {f : Laurent K₀ n}
    {g g' : Laurent K n} (hg : LaurentLifts (parameterPairs c₀ v₀ c v) f g)
    (hg' : LaurentLifts (parameterPairs c₀ v₀ c v) f g') : g = g' :=
  AddMonoidAlgebra.ext (Finsupp.ext fun a => parameterPairs_unique h (hg a) (hg' a))

/-- A coefficient that vanishes at independent parameters vanishes at the others. -/
theorem LaurentLifts.coeff_ne_zero (h : IndependentParameters c₀ v₀) {f : Laurent K₀ n}
    {g : Laurent K n} (hfg : LaurentLifts (parameterPairs c₀ v₀ c v) f g) {a : Exponent n}
    (ha : g.coeff a ≠ 0) : f.coeff a ≠ 0 := fun h0 => ha <| by
  refine parameterPairs_unique (c := c) (v := v) h (x := 0) ?_ (Subring.zero_mem _)
  rw [← h0]
  exact hfg a

/-- The exchange of two variables lifts. -/
theorem operatorLifts_simpleSwap {S : Subring (K₀ × K)} (i : Fin n) :
    OperatorLifts S (simpleSwap i).toLinearMap (simpleSwap i).toLinearMap :=
  operatorLifts_of_mon fun a => by
    simp only [AlgEquiv.toLinearMap_apply, simpleSwap_mon]
    exact laurentLifts_mon _

/-- Independence of `c`, `v` gives that of `c²`, `v`. -/
theorem IndependentParameters.sq (h : IndependentParameters c₀ v₀) :
    IndependentParameters (c₀ ^ 2) v₀ := by
  have h' := h.comp (fun p : ℤ × ℤ => (2 * p.1, p.2)) fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (by omega) hab.2
  unfold IndependentParameters
  convert h' using 1
  funext p
  simp only [Function.comp_apply, zpow_mul, zpow_ofNat]

/-- The product over the boxes of differences lifts. -/
theorem boxNorm_mem_parameterPairs (c₀ v₀ : K₀ˣ) (c v : Kˣ) (μ : YoungDiagram) :
    (boxNorm (c₀ ^ 2) v₀ μ, boxNorm (c ^ 2) v μ) ∈ parameterPairs c₀ v₀ c v := by
  obtain ⟨hc, hv⟩ := unitLifts_parameters c₀ v₀ c v
  rw [sq c₀, sq c, boxNorm, boxNorm]
  have := Subring.prod_mem (parameterPairs c₀ v₀ c v) (t := μ.cells)
    (f := fun b => ((((c₀ * c₀) ^ (-((μ.rowLen b.1 : ℤ) - b.2 - 1)) : K₀ˣ) : K₀) -
        ((v₀ : K₀) ^ 2) ^ (μ.colLen b.2 - b.1),
      (((c * c) ^ (-((μ.rowLen b.1 : ℤ) - b.2 - 1)) : Kˣ) : K) -
        ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)))
    fun b _ => (parameterPairs c₀ v₀ c v).sub_mem ((hc.mul hc).zpow _).1
      ((parameterPairs c₀ v₀ c v).pow_mem ((parameterPairs c₀ v₀ c v).pow_mem hv.1 2) _)
  rw [← Prod.mk.eta (p := ∏ b ∈ μ.cells, _), Prod.fst_prod, Prod.snd_prod] at this
  exact this

/-- The product over the boxes at `a = t^N` lifts. -/
theorem boxValue_mem_parameterPairs (c₀ v₀ : K₀ˣ) (c v : Kˣ) (μ : YoungDiagram) (m : ℕ) :
    ((boxValue (c₀ ^ 2) v₀ μ).eval (((v₀ : K₀) ^ 2) ^ m),
      (boxValue (c ^ 2) v μ).eval (((v : K) ^ 2) ^ m)) ∈ parameterPairs c₀ v₀ c v := by
  obtain ⟨hc, hv⟩ := unitLifts_parameters c₀ v₀ c v
  simp only [boxValue, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, sq c₀, sq c]
  have h2 : ∀ l : ℕ, (((v₀ : K₀) ^ 2) ^ l, ((v : K) ^ 2) ^ l) ∈ parameterPairs c₀ v₀ c v :=
    fun l => (parameterPairs c₀ v₀ c v).pow_mem ((parameterPairs c₀ v₀ c v).pow_mem hv.1 2) l
  have := Subring.prod_mem (parameterPairs c₀ v₀ c v) (t := μ.cells)
    (f := fun b => ((((c₀ * c₀) ^ (-(b.2 : ℤ)) : K₀ˣ) : K₀) * ((v₀ : K₀) ^ 2) ^ b.1 -
        ((v₀ : K₀) ^ 2) ^ m,
      (((c * c) ^ (-(b.2 : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ b.1 - ((v : K) ^ 2) ^ m))
    fun b _ => (parameterPairs c₀ v₀ c v).sub_mem
      ((parameterPairs c₀ v₀ c v).mul_mem ((hc.mul hc).zpow _).1 (h2 _)) (h2 m)
  rw [← Prod.mk.eta (p := ∏ b ∈ μ.cells, _), Prod.fst_prod, Prod.snd_prod] at this
  exact this

/-! ### The integral forms -/

/-- **The integral form of a partition at arbitrary parameters.**  At independent `c₀`, `v₀` the
form `J₀` is the Macdonald polynomial times `boxNorm`, and `J` is its value at `c`, `v`. -/
theorem exists_specialised_integralForm (h : IndependentParameters c₀ v₀) (c v : Kˣ)
    (μ : YoungDiagram) (hn : μ.colLen 0 ≤ n + 1) :
    ∃ (J₀ : Laurent K₀ n) (J : Laurent K n),
      LaurentLifts (parameterPairs c₀ v₀ c v) J₀ J ∧
      IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ ((boxNorm (c₀ ^ 2) v₀ μ)⁻¹ • J₀) ∧
      (∀ i, simpleSwap i J = J) ∧
      J.coeff (partitionExponent n μ) = boxNorm (c ^ 2) v μ ∧
      (∀ a, J.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ) ∧
      evalRho v J = ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) *
        (boxValue (c ^ 2) v μ).eval (((v : K) ^ 2) ^ (n + 1)) ∧
      (∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
        scaledRep n (c ^ 2) 1 v (yLaurent b) J =
          spectralEval (c ^ 2) v μ.rowLen b • J) ∧
      minusTwist (q := c ^ 2) (e := 1) (v := v) c J = (twistScalar c v n μ : K) • J := by
  classical
  set S := parameterPairs c₀ v₀ c v with hS
  obtain ⟨hc, hv⟩ := unitLifts_parameters c₀ v₀ c v
  rw [← hS] at hc hv
  have hq : UnitLifts S (c₀ ^ 2) (c ^ 2) := by
    rw [sq, sq]
    exact hc.mul hc
  set A := S.map (RingHom.fst K₀ K) with hA
  have hqA : (((c₀ ^ 2)⁻¹ : K₀ˣ) : K₀) ∈ A := ⟨_, hq.2, rfl⟩
  have ht : (v₀ : K₀) ^ 2 ∈ A := ⟨_, S.pow_mem hv.1 2, rfl⟩
  have hgen := h.sq
  obtain ⟨φ, ⟨ψ, hψ, hφψ⟩, hφ⟩ := exists_integralForm (c := c₀) hgen (sq c₀).symm hqA ht μ
  obtain ⟨hsym, hdeg, hlead, hval, hY, hκ⟩ := hφ n hn
  set J₀ := φ n
  have hcoeff : ∀ a, ∃ y, (J₀.coeff a, y) ∈ S := fun a => by
    obtain ⟨p, hp, he⟩ : J₀.coeff a ∈ A := by
      rw [show J₀ = ψ n from hφψ n hn]
      exact (nonneg_and_coeff_mem_of_mem_stableFamilies hψ ht n a).1
    exact ⟨p.2, by rw [← show p.1 = _ from he]; exact hp⟩
  choose g hg using hcoeff
  set J : Laurent K n := ∑ a ∈ J₀.coeff.support, g a • mon a
  have hJ : LaurentLifts S J₀ J := by
    have hs := LaurentLifts.sum (S := S) (s := J₀.coeff.support)
      fun a _ => (laurentLifts_mon a).smul (hg a)
    obtain he : ∑ a ∈ J₀.coeff.support, J₀.coeff a • mon a = J₀ := by
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single J₀]
      exact Finset.sum_congr rfl fun a _ => by simp [mon, AddMonoidAlgebra.smul_single]
    rwa [he] at hs
  have hne : boxNorm (c₀ ^ 2) v₀ μ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun b hb => ?_
    have hb' : b.1 < μ.colLen b.2 :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_cells _ |>.1 hb)
    intro he
    rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
      ← pow_mul, ← zpow_natCast v₀] at he
    have := (hgen.eq_zero (a := -((μ.rowLen b.1 : ℤ) - b.2 - 1))
      (b := -((2 * (μ.colLen b.2 - b.1) : ℕ) : ℤ)) (by rw [he, zpow_neg, mul_inv_cancel])).2
    omega
  have hJ₀0 : J₀ ≠ 0 := fun h0 => hne (by rw [← hlead, h0]; simp)
  have htri := triangular_of_eigen hgen hsym hJ₀0 (macdonaldOperator_of_eigen hY)
  refine ⟨J₀, J, hJ, ?_, fun i => ?_, parameterPairs_unique h (hlead ▸ hJ _)
    (boxNorm_mem_parameterPairs c₀ v₀ c v μ), fun a ha => htri.2 a (hJ.coeff_ne_zero h ha), ?_,
    ?_, ?_⟩
  · refine isMacdonaldPolynomial_of_eigen hgen hn (fun i => by rw [map_smul, hsym]) ?_ ?_
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hlead, smul_eq_mul,
        inv_mul_cancel₀ hne]
    · rw [map_smul, macdonaldOperator_of_eigen hY, smul_comm]
  · refine LaurentLifts.unique h ?_ hJ
    have h1 := operatorLifts_simpleSwap i _ _ hJ
    simpa only [AlgEquiv.toLinearMap_apply, hsym] using h1
  · have h0 : evalRho v₀ J₀ = ((v₀ ^ (-((n : ℤ) * μ.card)) : K₀ˣ) : K₀) *
        (boxValue (c₀ ^ 2) v₀ μ).eval (((v₀ : K₀) ^ 2) ^ (n + 1)) := by
      rw [← spectralEval_zero (c₀ ^ 2) v₀, spectralEval_eq_mul_rowEval _ _ _ hdeg, hval]
    refine parameterPairs_unique h (h0 ▸ hJ.map_mem fun a => ?_)
      (S.mul_mem (hv.zpow _).1 (boxValue_mem_parameterPairs c₀ v₀ c v μ (n + 1)))
    simpa [evalRho, mon, rhoScalar] using (hv.zpow (∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * a j)).1
  · intro b hb
    have hspan := mem_span_orbitSum hb
    clear hb
    induction hspan using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := algebraLifts_yLaurent (e₀ := (1 : K₀ˣ)) (e := (1 : Kˣ)) hq unitLifts_one hv
        (laurentLifts_monomialOrbitSum (S := S) a) J₀ J hJ
      rw [hY _ (simpleSwap_monomialOrbitSum a)] at h1
      refine LaurentLifts.unique h h1 (hJ.smul ?_)
      refine (laurentLifts_monomialOrbitSum a).map_mem fun a => ?_
      rw [spectralEval_mon, spectralEval_mon]
      exact ((hq.zpow _).mul (hv.zpow _)).1
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
    | smul r x _ hx =>
      rw [map_smul, map_smul, LinearMap.smul_apply, hx, map_smul, smul_smul, smul_eq_mul]
  · have h1 := laurentLifts_minusTwist hc hq (unitLifts_one (S := S)) hv hJ
    rw [hκ] at h1
    refine LaurentLifts.unique h h1 (hJ.smul ?_)
    exact (UnitLifts.prod μ.cells fun b _ => (hc.zpow _).mul (hv.zpow _)).1

end DAHA.TypeA
