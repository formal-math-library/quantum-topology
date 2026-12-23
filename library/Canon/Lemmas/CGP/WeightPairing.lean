/-
Linear forms which see the weight of a decorated cobordism.
-/
import Canon.CGP.StateSpace
import Canon.Lemmas.CGP.EmptyGluingRight
import Canon.Lemmas.CGP.EmptyValue

/-!
# Linear forms which see the weight

If a gluing of `W` with `N` has the value `v` of `Z`, a pairing with `N` may take `v` on `W` and
`δ ^ n v` on `W` with the weight raised by `n`, where `δ = λ Δ₊`.  At the odd levels `r ≥ 2` the
number `δ` is not `1`, so the weight is seen by the vectors of `V(S)`.

## Main results

* `CGP.StateSpace.exists_linearMap_mk_reweight`: a linear form with these two values.
* `CGP.lambda_mul_deltaPlus_ne_one`: `δ ≠ 1` at the odd levels `r ≥ 2`.
-/

noncomputable section

namespace CGP

/-- At the odd levels `r ≥ 2` the scalar `δ = λ Δ₊` is not `1`. -/
theorem lambda_mul_deltaPlus_ne_one {r : ℕ} (hr : Odd r) (hr2 : 2 ≤ r) :
    lambda r * deltaPlus r ≠ 1 := by
  obtain ⟨k, rfl⟩ := hr
  have h4 : ¬ 4 ∣ 2 * k + 1 := by omega
  rw [lambda_mul_deltaPlus h4, qPow, ← Complex.exp_add]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  set m : ℕ := (2 * k + 1) % 4 with hm
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have h1 : (-3 / 2 : ℂ) / ((2 * k + 1 : ℕ) : ℂ) - ((m : ℂ) + 1) / 4 = n * 2 :=
    mul_left_cancel₀ hπ (by linear_combination hn)
  have hr0 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp at h1
  have h2 : (-6 - ((2 * k + 1 : ℕ) : ℤ) * (m + 1) : ℤ) = 8 * n * ((2 * k + 1 : ℕ) : ℤ) := by
    have h3 : (((-6 - ((2 * k + 1 : ℕ) : ℤ) * (m + 1) : ℤ)) : ℂ) =
        ((8 * n * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
      push_cast at h1 ⊢
      linear_combination h1 / 2
    exact_mod_cast h3
  have hm4 : m ≤ 3 := by omega
  rcases le_or_gt 0 n with hn0 | hn0 <;> push_cast at h2 <;> nlinarith

variable {r : ℕ} [NeZero r]

/-- If a gluing of `W` with `N` has the value `v` of `Z`, some linear form on `V(S)` is `v` on
the vector of `W` and `δ ^ n v` on that of `W` with the weight raised by `n`, for `n ≠ 0`. -/
theorem StateSpace.exists_linearMap_mk_reweight (h4 : ¬ 4 ∣ r) {E S E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {W : DecoratedCobordism E S}
    {N : DecoratedCobordism S E'} {Z : DecoratedCobordism E E'} (hZ : W.IsGluing N Z) {v : ℂ}
    (hv : Z.IsValue v) {n : ℤ} (hn : n ≠ 0) :
    ∃ φ : StateSpace r S →ₗ[ℂ] ℂ, φ (of W) = v ∧
      φ (of { W with weight := W.weight + n }) = (lambda r * deltaPlus r) ^ n * v := by
  classical
  have hδ := lambda_mul_deltaPlus_ne_zero h4
  set W' : DecoratedCobordism E S := { W with weight := W.weight + n } with hW'
  let F : Filling S := ⟨⟨E, inferInstance⟩, W⟩
  let F' : Filling S := ⟨⟨E, inferInstance⟩, W'⟩
  have hF : v ∈ pairingValues N F := ⟨W, Z, DecoratedCobordism.IsDiffeomorphic.refl W, hZ, hv⟩
  have hF' : (lambda r * deltaPlus r) ^ n * v ∈ pairingValues N F' := by
    refine ⟨_, { Z with weight := Z.weight + n }, DecoratedCobordism.IsDiffeomorphic.refl W',
      (DecoratedCobordism.isGluing_reweight_iff W N _ n).2 ?_, hv.reweight n hδ⟩
    simpa using hZ
  have hg : ∀ s : Set ℂ, ∃ c, c ∈ s ∨ s = ∅ ∧ c = 0 := fun s => by
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    exacts [⟨0, Or.inr ⟨hs, rfl⟩⟩, ⟨c, Or.inl hc⟩]
  choose c hc using hg
  let z : Filling S → ℂ := fun G =>
    if pairingValues N G = pairingValues N F ∧ G.2.weight = W.weight then v
    else if pairingValues N G = pairingValues N F' ∧ G.2.weight = W.weight + n
      then (lambda r * deltaPlus r) ^ n * v
    else c (pairingValues N G)
  have hz : IsPairing N z := by
    refine fun G => ⟨?_, fun G' hG => ?_⟩
    · simp only [z]
      split_ifs with h1 h2
      · exact Or.inl (h1.1 ▸ hF)
      · exact Or.inl (h2.1 ▸ hF')
      · exact hc _
    · have hp : pairingValues N ⟨G.1, G'⟩ = pairingValues N G :=
        Set.ext fun d => ⟨fun ⟨Y, X, hd, hY, he⟩ => ⟨Y, X, hG.trans hd, hY, he⟩,
          fun ⟨Y, X, hd, hY, he⟩ => ⟨Y, X, hG.symm.trans hd, hY, he⟩⟩
      obtain ⟨-, -, -, -, hw⟩ := hG
      simp only [z, hp, hw]
  have hle : stateKernel S ≤ LinearMap.ker (Finsupp.linearCombination ℂ z) := fun x hx => by
    simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact hx ⟨E', inferInstance⟩ N ⟨z, hz⟩
  refine ⟨(stateKernel S).liftQ (Finsupp.linearCombination ℂ z) hle, ?_, ?_⟩
  · exact (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) F).trans ((one_smul ℂ _).trans
        (if_pos ⟨rfl, rfl⟩)))
  · exact (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) F').trans ((one_smul ℂ _).trans
        ((if_neg fun h => hn (by simpa [F', hW'] using h.2)).trans (if_pos ⟨rfl, rfl⟩))))

end CGP
