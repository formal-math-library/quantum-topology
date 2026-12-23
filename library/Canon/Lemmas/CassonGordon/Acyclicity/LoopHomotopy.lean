/-
Vanishing of twisted relative cohomology from a homotopy of loops on a finite cover.
-/
import Canon.Lemmas.CassonGordon.Twisted.CoverChains
import Canon.Lemmas.Knot.TwistedPrism
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Twisted acyclicity from a loop of maps on a finite cover

Let `a` be a cochain of `X` with values in `ℤ/m × ℤ` and `p : E → X` a finite cover of some
cochain.  If the identity of `E` is deformed into a map over `X`, keeping the preimage of `S`, and
`a` takes the same value `g ≠ 0` on the image of every track, the twisted relative cohomology of
`(X, S)` is torsion: the prism kills it by `monomial g - 1` on the cover and the sum over the
lifts brings this down.  So the empty matrix is a twisted intersection matrix.

## Main results

* `Knot.CassonGordon.IsCocycleCover.twistedDifferential_sum_lifts`: summing cochains over the
  lifts commutes with the twisted differentials.
* `Knot.CassonGordon.isBasisMatrix_empty_of_loopHomotopy`: the empty intersection matrix.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (monomial twistedCocycles trackSimplex prismCochain
  twistedCoboundary_prismCochain)

/-- Only the monomial of zero is one. -/
theorem monomial_eq_one_iff {m : ℕ} [NeZero m] {x : ZMod m × ℤ} : monomial x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ IsTwistedIntersectionMatrix.monomial_zero⟩
  rw [monomial, ← LaurentPolynomial.single_eq_C_mul_T] at h
  rcases AddMonoidAlgebra.single_inj.1 (h.trans AddMonoidAlgebra.one_def) with h' | h'
  · refine Prod.ext (ZMod.injective_stdAddChar ?_) h'.1
    have hx := ZMod.stdAddChar_coe (N := m) (x.1.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at hx
    rw [hx, h'.2]
    exact (AddChar.map_zero_eq_one _).symm
  · exact absurd h'.2 one_ne_zero

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  [Fintype G] {c : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The sum over the lifts commutes with the twisted differentials. -/
theorem IsCocycleCover.twistedDifferential_sum_lifts (hp : IsCocycleCover c p b) {R : Type}
    [CommRing R] (u : singularCochain X R 1) (n : ℕ) (Φ : singularCochain E R n) :
    twistedDifferential u n (fun σ => ∑ g, Φ (hp.liftSimplex σ g)) = fun σ =>
      ∑ g, twistedDifferential (fun e => u (singularSimplexMap 1 p e)) n Φ
        (hp.liftSimplex σ g) := by
  funext σ
  simp only [twistedDifferential, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (c (firstEdge σ))) _ _ fun g => ?_).symm
    rw [(hp.δ_liftSimplex σ g).1, Equiv.coe_addRight]
    exact congrArg (u · * _) (congrArg firstEdge (hp.liftSimplex_spec σ g).1)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [(hp.δ_liftSimplex σ g).2 i]

variable {m : ℕ} [NeZero m] {a : singularCochain X (ZMod m × ℤ) 1} {S : Set X}

/-- **A loop of maps on a finite cover kills the twisted relative cohomology.**  If the identity
of the cover is deformed into a map over the base, keeping the preimage of `S`, and the tracks
have one nonzero value of `a`, the empty matrix is a twisted intersection matrix. -/
theorem isBasisMatrix_empty_of_loopHomotopy (hp : IsCocycleCover c p b)
    (H : C(unitInterval × E, E)) (h0 : ∀ e, H (0, e) = e) (h1 : ∀ e, p (H (1, e)) = p e)
    (hS : ∀ (t : unitInterval) (e : E), p e ∈ S → p (H (t, e)) ∈ S) {g : ZMod m × ℤ} (hg : g ≠ 0)
    (hw : ∀ e, a (singularSimplexMap 1 p (trackSimplex H e)) = g)
    (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) (z : singularChain X 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix S a z
      (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
  refine ⟨NeZero.pos m, ha, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun ψ hψ => ⟨(Fintype.card G : ℂ[T;T⁻¹]) * (monomial g - 1), Fin.elim0, mul_ne_zero ?_ ?_, ?_⟩,
    fun b _ => Subsingleton.elim _ _⟩
  · rw [← map_natCast (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]), ← map_zero LaurentPolynomial.C]
    exact fun h => Fintype.card_ne_zero
      (Nat.cast_eq_zero.1 (AddMonoidAlgebra.single_right_injective h))
  · exact sub_ne_zero.2 (mt monomial_eq_one_iff.1 hg)
  · let φ : singularCochain E ℂ[T;T⁻¹] 2 := fun τ => ψ (singularSimplexMap 2 p τ)
    have hφ : IsTwistedIntersectionMatrix.twistedCoboundary
        (fun e => a (singularSimplexMap 1 p e)) φ = 0 := by
      funext τ
      exact (congrFun (twistedDifferential_comp p (multiplier a) 2 ψ) τ).trans
        (congrFun hψ.2 (singularSimplexMap 3 p τ))
    have hd := twistedCoboundary_prismCochain H h0 (w := monomial g)
      (fun e => congrArg monomial (hw e)) hφ fun τ => congrArg ψ (ext_toMap fun s => by
        simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
        exact h1 _)
    refine ⟨fun σ => ∑ i, prismCochain H φ (hp.liftSimplex σ i),
      mem_relativeCochains_iff_forall.2 fun σ hσ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_, ?_⟩
    · have hlift : ∀ s, p (toMap (hp.liftSimplex σ i) s) ∈ S := fun s => by
        have h := DFunLike.congr_fun (congrArg toMap (hp.liftSimplex_spec σ i).1) s
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply] at h
        exact h ▸ hσ s
      refine smul_eq_zero_of_right _ (mem_relativeCochains_iff_forall.1 hψ.1 _ fun s => ?_)
      rw [toMap_singularSimplexMap, prismSimplex, SingularSimplex.toMap_ofMap]
      exact hS _ _ (hlift _)
    · rw [← twistedDifferential_monomial, hp.twistedDifferential_sum_lifts]
      funext σ
      simp only [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, sub_zero]
      refine (Finset.sum_congr rfl fun i _ => congrFun hd (hp.liftSimplex σ i)).trans ?_
      rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun τ => (monomial g - 1) * ψ τ) (hp.liftSimplex_spec σ i).1

end Knot.CassonGordon
