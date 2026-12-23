/-
Casson–Gordon signatures of a character read at a larger order.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite

/-!
# Change of the order of a character

A character with values in `ℤ/m` followed by the inclusion `ℤ/m → ℤ/m'`, `m' = k m`, acts on
`ℂ[t, t⁻¹]` by the same monomials.  So every bounding pair of the character is one of the larger
character with the same twisted intersection matrices, and with the same signature invariant.

## Main results

* `Knot.CassonGordon.monomial_natCast_mul`: the monomials agree.
* `Knot.IsCassonGordonSignature.comp_inclusion`: the invariant of the larger character.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric

noncomputable section

namespace Knot

namespace CassonGordon

open IsTwistedIntersectionMatrix (monomial)

/-- The monomial of `x` in `ℤ/m` is that of `k x` in `ℤ/(k m)`. -/
theorem monomial_natCast_mul {m k : ℕ} [NeZero m] (hk : k ≠ 0) (x : ZMod m) (j : ℤ) :
    monomial (((k * x.val : ℕ) : ZMod (k * m)), j) = monomial (x, j) := by
  have : NeZero (k * m) := ⟨mul_ne_zero hk (NeZero.ne m)⟩
  unfold IsTwistedIntersectionMatrix.monomial
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt
    (Nat.mul_lt_mul_of_pos_left x.val_lt (Nat.pos_of_ne_zero hk))]
  congr 3
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  push_cast
  field_simp

end CassonGordon

namespace IsCassonGordonSignature

/-- **A signature invariant of a character is one of the character followed by an inclusion of
cyclic groups.** -/
theorem comp_inclusion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {m m' k : ℕ} (hk : k ≠ 0) (hm' : m' = k * m) (ι : ZMod m →+ ZMod m')
    (hι : ∀ x, ι x = ((k * x.val : ℕ) : ZMod m'))
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {ζ₀ : Circle} {σ : ℚ} (h : IsCassonGordonSignature K o p χ ζ₀ σ) :
    IsCassonGordonSignature K o p (ι.comp χ) ζ₀ σ := by
  subst hm'
  obtain ⟨W, _, _, _, oW, r, z, a, j, A, sW, hP, hA, hsW, hd⟩ := h
  obtain ⟨hm, hr, hT, hK, ha, N, _, _, _, oN, f, μ, d, g, zN, b, hN, hdμ, hinj, hrange, hg, hz, hzN,
    hb, hzb, hval⟩ := hP
  have : NeZero m := ⟨hm.ne'⟩
  let φ : ZMod m × ℤ →+ ZMod (k * m) × ℤ := ι.prodMap (AddMonoidHom.id ℤ)
  have ha' : (fun σ => φ (a σ)) ∈ singularCocyclesB ℤ W (ZMod (k * m) × ℤ) 1 :=
    CassonGordon.comp_mem_singularCocycles ha φ
  have hmon : ∀ e, IsTwistedIntersectionMatrix.monomial (φ (a e)) =
      IsTwistedIntersectionMatrix.monomial (a e) := fun e => by
    change IsTwistedIntersectionMatrix.monomial (ι (a e).1, (a e).2) = _
    rw [hι, CassonGordon.monomial_natCast_mul hk]
  have hcob : ∀ (i : ℕ) (ψ : singularCochain W ℂ[T;T⁻¹] i),
      IsTwistedIntersectionMatrix.twistedCoboundary (fun σ => φ (a σ)) ψ =
        IsTwistedIntersectionMatrix.twistedCoboundary a ψ := fun i ψ => funext fun σ => by
    simp only [IsTwistedIntersectionMatrix.twistedCoboundary, hmon]
  have hpair : IsTwistedIntersectionMatrix.twistedPairing (fun σ => φ (a σ)) z =
      IsTwistedIntersectionMatrix.twistedPairing a z := funext fun ψ => funext fun ψ' => by
    simp only [IsTwistedIntersectionMatrix.twistedPairing, hmon]
  refine ⟨W, _, _, ‹_›, oW, r, z, fun σ => φ (a σ), j, A, sW,
    ⟨Nat.mul_pos (Nat.pos_of_ne_zero hk) hm, hr, hT, hK, ha', N, _, _, ‹_›, oN, f, μ, d, g, zN, b,
      hN, hdμ, hinj, hrange, hg, hz, hzN, hb, hzb, fun i c hc => ?_⟩, ?_, hsW, hd⟩
  · refine ((φ.toIntLinearMap.map_finsupp_linearCombination _).symm.trans ?_)
    exact congrArg φ (hval i c hc)
  · obtain ⟨hT', hK', hz', -, -, ψ, hψ, hAψ, hspan, hind⟩ := hA
    simp only [IsTwistedIntersectionMatrix, IsTwistedIntersectionMatrix.IsBasisMatrix,
      IsTwistedIntersectionMatrix.twistedCocycles,
      IsTwistedIntersectionMatrix.twistedCoboundaries, hcob, hpair]
    exact ⟨hT', hK', hz', Nat.mul_pos (Nat.pos_of_ne_zero hk) hm, ha', ψ, hψ, hAψ, hspan, hind⟩

end IsCassonGordonSignature

end Knot
