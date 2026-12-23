/-
The chosen integrable modules of affine `sl(N)` are smooth and integrable.
-/
import Canon.Algebra.Vertex.SlVacua
import Canon.Lemmas.ConformalBlock.Integrable.Unique

/-!
# The modules at the points of a curve

The module chosen for a weight of level `K` is the integrable one, so each of its vectors is
killed by the loops of high order and each root loop acts on it locally nilpotently.

## Main results

* `CFT.isSmoothModule_slRep`: smoothness.
* `CFT.slRep_rootLoop_pow_apply_eq_zero`: local nilpotence of the root loops.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})

/-- The chosen module is smooth. -/
theorem isSmoothModule_slRep : AffineLaurent.IsSmoothModule (slRep hN w) :=
  have h := isIntegrableHighestWeight_slRep hN w
  AffineLaurent.isSmoothModule_of_irreducible _ h.2.1 (fun f x hf => h.2.2.1 f hf x) h.2.2.2.2.2

/-- The root loops act locally nilpotently on the chosen module. -/
theorem slRep_rootLoop_pow_apply_eq_zero (i j : Fin N) (hij : i ≠ j) (m : ℤ)
    (u : slModule hN w) :
    ∃ n, ((slRep hN w).toLieHom (AffineLaurent.rootLoop (slTraceForm_lieInvariant N)
      (slTraceForm_isSymm N) i j hij m) ^ n) u = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨ha, hlev⟩ := (CartanDatum.mem_levelWeights_typeA_iff (Nat.le_sub_of_add_le hN)).mp w.2
  obtain ⟨M, _, _, ρ, v, hv, hp, hu, hH, hS, -, hnil⟩ :=
    AffineLaurent.exists_integrable_highestWeight_sl (slTraceForm_lieInvariant (n + 2))
      (slTraceForm_isSymm (n + 2)) (fun _ _ => rfl) w.1 ha hlev
  obtain ⟨-, hv₀, hp₀, hu₀, hH₀, hS₀⟩ := isIntegrableHighestWeight_slRep hN w
  obtain ⟨e, he, -⟩ := AffineLaurent.exists_linearEquiv_highestWeight_sl (slRep hN w) ρ
    (fun _ _ => rfl) (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) (fun i => (w.1 i : ℂ))
    hv₀ hv (fun f x hf => hp₀ f hf x) hp (fun i j _ h => hu₀ i j h) hu hH₀ hH hS₀ hS
  set z := AffineLaurent.rootLoop (slTraceForm_lieInvariant (n + 2))
    (slTraceForm_isSymm (n + 2)) i j hij m
  have hpow : ∀ k v', e (((slRep hN w).toLieHom z ^ k) v') = (ρ.toLieHom z ^ k) (e v') := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v'
      simp only [pow_succ', Module.End.mul_apply, he, ih]
  obtain ⟨k, hk⟩ := hnil i j hij m (e u)
  exact ⟨k, e.map_eq_zero_iff.1 ((hpow k u).trans hk)⟩

end CFT

end
