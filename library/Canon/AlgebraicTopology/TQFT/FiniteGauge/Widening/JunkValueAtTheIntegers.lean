import Canon.AlgebraicTopology.TQFT.FiniteGauge

open CategoryTheory MulOpposite
open scoped ENNReal

namespace DijkgraafWitten

/-- The partition function of the gauge group `ℤ` (written multiplicatively, as the definition
wants a group in multiplicative notation) over a point is `0`.
This lies outside the printed regime: the sources take `F` finite, and here `F` is infinite.
It is a declared value of the wider typing (any discrete `F`), not a claim of the sources: the
sum is a groupoid cardinality in `ℝ≥0∞`, every bundle over the point has infinite automorphism
group (the group acts by deck translations), and an infinite automorphism group contributes
`0`, so every summand vanishes.
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem partitionFunction_multiplicative_int_punit :
    partitionFunction (Multiplicative ℤ) PUnit.{1} = 0 := by
  have hinf : ∀ P : PrincipalBundle.{0} (Multiplicative ℤ) PUnit.{1}, Infinite (P ≅ P) := by
    intro P
    let act : Multiplicative ℤ → (P ≅ P) := fun g =>
      { hom := PrincipalBundle.Hom.mk ⟨fun p => op g • p, continuous_const_smul _⟩
          (fun p => P.proj_smul _ p)
          (fun h p => by
            show op g • h • p = h • op g • p
            rw [smul_smul, smul_smul, mul_comm])
        inv := PrincipalBundle.Hom.mk ⟨fun p => (op g)⁻¹ • p, continuous_const_smul _⟩
          (fun p => P.proj_smul _ p)
          (fun h p => by
            show (op g)⁻¹ • h • p = h • (op g)⁻¹ • p
            rw [smul_smul, smul_smul, mul_comm])
        hom_inv_id := PrincipalBundle.Hom.ext
          (ContinuousMap.ext fun p => inv_smul_smul (op g) p)
        inv_hom_id := PrincipalBundle.Hom.ext
          (ContinuousMap.ext fun p => smul_inv_smul (op g) p) }
    obtain ⟨e, hb, he⟩ := P.exists_trivialization PUnit.unit
    let p₀ : P.E := e.invFun (PUnit.unit, 1)
    have hp₀ : p₀ ∈ e.source :=
      e.mem_source.mpr (by rwa [Subsingleton.elim (P.proj p₀) PUnit.unit])
    have hact : Function.Injective act := by
      intro g h hgh
      have hp : op g • p₀ = op h • p₀ :=
        congrArg (fun i : P ≅ P => (PrincipalBundle.Hom.toFun i.hom) p₀) hgh
      have hg := he p₀ hp₀ g
      have hh := he p₀ hp₀ h
      rw [hp, hh] at hg
      exact (mul_left_cancel hg).symm
    have : Infinite (Multiplicative ℤ) :=
      Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
    exact Infinite.of_injective act hact
  unfold partitionFunction Groupoid.card
  refine ENNReal.tsum_eq_zero.mpr fun c => ?_
  have : Infinite (c.out ⟶ c.out) :=
    @Infinite.of_injective _ _ (hinf c.out.of) (fun i => CoreHom.mk i)
      (fun a b h => congrArg CoreHom.iso h)
  rw [ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.inv_top]

end DijkgraafWitten
