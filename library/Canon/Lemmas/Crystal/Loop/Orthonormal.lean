/-
The second half of statement O of Kashiwara's grand loop at the next height.
-/
import Canon.Lemmas.Crystal.Loop.Consequences

/-!
# Orthonormality of the monomials at the next height

In the induction of the grand loop (`Canon/Lemmas/Crystal/Loop/Invariant.lean`), the second half
of statement **O** at height `l + 1` follows inside one module `V(λ)` from the statements **A**,
**B**, **N** at height `l + 1` and from the induction hypothesis at height `l`.

## Main results

* `FormRegular.polarization_eq_X_mul`: the polarization of a vector of `L(λ)_ξ` with a vector of
  `q L(λ)` of the same weight lies in `q A₀`.
* `formOrthonormal_succ`: the second half of **O** at height `l + 1`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

open Crystal (regularAtZero evalZero)

variable {I : Type*} {C : CartanDatum I} {n : I → ℕ}

/-- Where the polarization is regular at `q = 0` on `L(λ)_ξ`, its value on a vector of `L(λ)_ξ`
and a vector of `q L(λ)` of the same weight lies in `q A₀`. -/
theorem FormRegular.polarization_eq_X_mul {l : ℕ} (hO : FormRegular C n l) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {x y : IntegrableModule.RootForm C n} (hx : x ∈ latticePart C n ξ)
    (hy : y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hyW : y ∈ weightSpace C n ξ) :
    ∃ a ∈ regularAtZero, polarization C n x y = RatFunc.X * a := by
  rw [Crystal.mem_X_smul_iff] at hy
  refine ⟨polarization C n x ((RatFunc.X : RatFunc ℚ)⁻¹ • y),
    hO ξ hξ x hx _ ⟨hy, Submodule.smul_mem _ _ hyW⟩, ?_⟩
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ RatFunc.X_ne_zero]

/-- Where the polarization is regular at `q = 0` on `L(λ)_ξ`, its value at `q = 0` on a vector of
`L(λ)_ξ` and a second vector of `L(λ)_ξ` depends only on the class of the second vector modulo
`q L(λ)`. -/
theorem FormRegular.evalZero_polarization_congr {l : ℕ} (hO : FormRegular C n l) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {x y y' : IntegrableModule.RootForm C n} (hx : x ∈ latticePart C n ξ)
    (hy : y ∈ latticePart C n ξ) (hy' : y' ∈ latticePart C n ξ)
    (hyy' : y - y' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    evalZero (polarization C n x y) = evalZero (polarization C n x y') := by
  obtain ⟨a, ha, h⟩ := hO.polarization_eq_X_mul hξ hx hyy' (sub_mem hy.2 hy'.2)
  rw [map_sub, sub_eq_iff_eq_add] at h
  rw [h, Crystal.evalZero_add (mul_mem Crystal.X_mem_regularAtZero ha) (hO ξ hξ x hx y' hy'),
    Crystal.evalZero_X_mul ha, zero_add]

/-- Statement **O**, second half, at the next height.  Suppose that in the module `V(λ)` the
statements **A**, **B** and **N** hold up to height `l + 1`, that the monomials of length at most
`l` are orthonormal modulo `q`, and that `ẽ_i f̃_i m_w ≡ m_w` modulo `q L(λ)` for the words `w` of
length at most `l` with `f̃_i m_w ∉ q L(λ)`.  Then the monomials of length at most `l + 1` are
orthonormal modulo `q`. -/
theorem formOrthonormal_succ {l : ℕ} (hA : RaiseStable C n (l + 1))
    (hB : RaiseMonomial C n (l + 1)) (hN : LowerRaise C n (l + 1)) (hO : FormOrthonormal C n l)
    (he : ∀ (i : I) (w : List I), w.length ≤ l →
      kashiwaraF C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      kashiwaraE C n i (kashiwaraF C n i (mono C n w)) - mono C n w ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    FormOrthonormal C n (l + 1) := by
  intro w w' hw hww' hm hm'
  rcases Nat.lt_or_ge w.length (l + 1) with hlt | hge
  · exact hO w w' (by omega) hww' hm hm'
  have hlen : w.length = l + 1 := by omega
  cases w with
  | nil => simp at hlen
  | cons i w₁ =>
    have hw₁ : w₁.length = l := by simpa using hlen
    have hw' : w'.length = l + 1 := by rw [← length_eq_of_weight_eq hww', hlen]
    rw [mono_cons] at hm ⊢
    have hR : FormRegular C n (l + 1) := hA.formRegular
    have hR' : FormRegular C n l := hR.mono (Nat.le_succ l)
    have hξ : LusztigFree.weight w' = LusztigFree.weight w₁ + Finsupp.single i 1 := by
      rw [← hww', LusztigFree.weight_cons, add_comm]
    have hx : mono C n w₁ ∈ latticePart C n (LusztigFree.weight w₁) :=
      mono_mem_latticePart C n w₁
    have hy : mono C n w' ∈ latticePart C n (LusztigFree.weight w₁ + Finsupp.single i 1) := by
      rw [← hξ]
      exact mono_mem_latticePart C n w'
    have hdeg₁ : (LusztigFree.weight w₁).degree ≤ l := by rw [degree_weight, hw₁]
    have hdeg : (LusztigFree.weight w₁ + Finsupp.single i 1).degree ≤ l + 1 := by
      rw [← hξ, degree_weight, hw']
    obtain ⟨a, ha, hadj⟩ := hA.polarization_kashiwaraF_sub (by simpa using hR') i hdeg hx hy
    rw [sub_eq_iff_eq_add] at hadj
    have hx0 : mono C n w₁ ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
      fun h => hm (kashiwaraF_mem_X_smul C n i h)
    have hey : kashiwaraE C n i (mono C n w') ∈ latticePart C n (LusztigFree.weight w₁) :=
      ⟨hA i _ hdeg _ hy, kashiwaraE_mem_weightSpace C n i hy.2⟩
    have he₁ := he i w₁ hw₁.le hm
    have hfx : kashiwaraF C n i (mono C n w₁) ∈
        weightSpace C n (LusztigFree.weight w₁ + Finsupp.single i 1) :=
      kashiwaraF_mem_weightSpace C n i hx.2
    -- the value of the form is that of `(m_w₁, ẽ_i m_w')`
    have hval : evalZero (polarization C n (kashiwaraF C n i (mono C n w₁)) (mono C n w')) =
        evalZero (polarization C n (mono C n w₁) (kashiwaraE C n i (mono C n w'))) := by
      rw [hadj, Crystal.evalZero_add (mul_mem Crystal.X_mem_regularAtZero ha)
        (hR' _ hdeg₁ _ hx _ hey), Crystal.evalZero_X_mul ha, zero_add]
    by_cases hc : kashiwaraE C n i (mono C n w') ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
    · -- `ẽ_i m_w' ≡ 0`: the value is `0` and the two monomials are not congruent
      refine ⟨fun hcong => ?_, fun _ => ?_⟩
      · exfalso
        have h1 := hA.kashiwaraE_mem_X_smul i hdeg hcong (sub_mem hfx hy.2)
        rw [map_sub] at h1
        apply hx0
        have h2 := sub_mem (add_mem h1 hc) he₁
        rwa [sub_add_cancel, sub_sub_cancel] at h2
      · rw [hval]
        obtain ⟨b, hb, h⟩ := hR'.polarization_eq_X_mul hdeg₁ hx hc hey.2
        rw [h, Crystal.evalZero_X_mul hb]
    · -- `ẽ_i m_w' ≡ m_w''` outside `q L(λ)`
      rcases hB i w' hw'.le with hb | ⟨w'', hb⟩
      · exact absurd hb hc
      · have hz0 : mono C n w'' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
          intro h
          apply hc
          have h2 := add_mem hb h
          rwa [sub_add_cancel] at h2
        have hwt : LusztigFree.weight w'' = LusztigFree.weight w₁ := by
          by_contra hne
          apply hz0
          refine mem_smul_crystalLattice_of_sub_mem C n hne (mono_mem_weightSpace C n w'') hey.2 ?_
          rw [← neg_sub]
          exact neg_mem hb
        have hz : mono C n w'' ∈ latticePart C n (LusztigFree.weight w₁) := by
          rw [← hwt]
          exact mono_mem_latticePart C n w''
        obtain ⟨h1, h2⟩ := hO w₁ w'' hw₁.le hwt.symm hx0 hz0
        rw [hval, hR'.evalZero_polarization_congr hdeg₁ hx hey hz hb]
        have hiff : kashiwaraF C n i (mono C n w₁) - mono C n w' ∈
              (RatFunc.X : RatFunc ℚ) • crystalLattice C n ↔
            mono C n w₁ - mono C n w'' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
          constructor
          · intro hcong
            have h3 := hA.kashiwaraE_mem_X_smul i hdeg hcong (sub_mem hfx hy.2)
            rw [map_sub] at h3
            have h4 := sub_mem (add_mem h3 hb) he₁
            have e : kashiwaraE C n i (kashiwaraF C n i (mono C n w₁)) -
                  kashiwaraE C n i (mono C n w') +
                  (kashiwaraE C n i (mono C n w') - mono C n w'') -
                (kashiwaraE C n i (kashiwaraF C n i (mono C n w₁)) - mono C n w₁) =
                mono C n w₁ - mono C n w'' := by abel
            rwa [e] at h4
          · intro hcong
            have h3 := kashiwaraF_mem_X_smul C n i (sub_mem hcong hb)
            have h4 := add_mem h3 (hN i w' hw'.le hm' hc)
            have e : kashiwaraF C n i (mono C n w₁ - mono C n w'' -
                  (kashiwaraE C n i (mono C n w') - mono C n w'')) +
                (kashiwaraF C n i (kashiwaraE C n i (mono C n w')) - mono C n w') =
                kashiwaraF C n i (mono C n w₁) - mono C n w' := by
              rw [sub_sub_sub_cancel_right, map_sub]
              abel
            rwa [e] at h4
        exact ⟨fun h => h1 (hiff.mp h), fun h => h2 fun h' => h (hiff.mpr h')⟩

end IntegrableModule.RootForm

end QuantumGroup
