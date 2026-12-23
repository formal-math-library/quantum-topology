/-
Lemmas only: integral grid homology without torsion, from grid homology modulo primes.
-/
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.PrimeCoefficients
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Torsion in integral grid homology

Let `l` be a prime.  If the group modulo `l` in degree `d + 1` vanishes, multiplication by `l` is
injective on the integral group of degree `d`; if the one in degree `d` vanishes, it is
surjective, so injective as the group is finitely generated.  So an Alexander grading in which no
two adjacent groups modulo any prime are non-zero has integral groups without torsion, as for a
knot with at most one class in each Alexander grading over each prime field.

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_zmod`: no torsion.
-/

namespace FarFloer.LensSpace

open Grid

variable {n : ℕ} (G : Grid.Diagram n) (S : SignAssignment n) (Z : Finset (Fin n))
  (s : G.Component → ℚ) {p : ℕ} [NeZero p]

/-- A vanishing group modulo `p` in degree `d` makes every integral chain of that degree with
boundary zero modulo `p` a boundary plus a multiple of `p`. -/
theorem exists_eq_boundary_add_smul {d : ℤ}
    (h : Subsingleton (G.gridHomology (ZMod p) S.sign Z d s))
    {w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ} (hw : w ∈ G.gradedPiece ℤ Z d s)
    (hdvd : ∀ g, (p : ℤ) ∣ G.gridBoundary ℤ S.sign Z w g) :
    ∃ q ∈ G.gradedPiece ℤ Z (d + 1) s, ∃ y ∈ G.gradedPiece ℤ Z d s,
      w = G.gridBoundary ℤ S.sign Z q + (p : ℤ) • y := by
  classical
  set red : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ) →+
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod p) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod p)) with hred
  have hcomm : ∀ v, red (G.gridBoundary ℤ S.sign Z v) = G.gridBoundary (ZMod p) S.sign Z (red v) :=
    fun v => G.mapRange_gridBoundary_castAddHom (ZMod p) S Z v
  replace h := Submodule.eq_top_iff'.1 (Submodule.Quotient.subsingleton_iff.1 h)
  obtain ⟨v, hv, hve⟩ := h ⟨red w, LinearMap.mem_ker.2 (by
      rw [← hcomm]
      ext g
      simpa [hred] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hdvd g)),
    (Finsupp.mem_supported' (ZMod p) _).2 fun g hg => by
      simp [hred, (Finsupp.mem_supported' ℤ w).1 hw g hg]⟩
  let q : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ := v.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hq : q ∈ G.gradedPiece ℤ Z (d + 1) s := (Finsupp.mem_supported' ℤ q).2 fun g hg => by
    simp [q, (Finsupp.mem_supported' (ZMod p) v).1 hv g hg]
  have hzero : red (w - G.gridBoundary ℤ S.sign Z q) = 0 := by
    rw [map_sub, hcomm, show red q = v from Finsupp.ext fun g => by simp [hred, q]]
    exact sub_eq_zero.2 hve.symm
  have hpd : ∀ g, (p : ℤ) ∣ (w - G.gridBoundary ℤ S.sign Z q) g := fun g =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa [hred] using DFunLike.congr_fun hzero g)
  refine ⟨q, hq, (w - G.gridBoundary ℤ S.sign Z q).mapRange (fun a => a / (p : ℤ)) (by simp),
    (Finsupp.mem_supported' ℤ _).2 fun g hg => ?_, Finsupp.ext fun g => ?_⟩
  · simp [(Finsupp.mem_supported' ℤ _).1
      (Submodule.sub_mem _ hw (G.gridBoundary_mem_gradedPiece ℤ S.sign Z hq)) g hg]
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hpd g)]
    simp

/-- Multiplication by `p` is injective on an integral group if the group modulo `p` in its degree
or in the next one vanishes. -/
theorem eq_zero_of_smul_gridHomology_eq_zero {d : ℤ}
    (h : Subsingleton (G.gridHomology (ZMod p) S.sign Z d s) ∨
      Subsingleton (G.gridHomology (ZMod p) S.sign Z (d + 1) s))
    {a : G.gridHomology ℤ S.sign Z d s} (ha : (p : ℤ) • a = 0) : a = 0 := by
  classical
  set δ := G.gridBoundary ℤ S.sign Z with hδ
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne p)
  have hsq : ∀ v, δ (δ v) = 0 := fun v => by
    rw [hδ, G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
    exact LinearMap.congr_fun
      (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) v
  rcases h with h | h
  · -- multiplication is surjective, so injective
    have := G.finite_gridHomology ℤ S.sign Z d s
    let μ : G.gridHomology ℤ S.sign Z d s →ₗ[ℤ] G.gridHomology ℤ S.sign Z d s :=
      (p : ℤ) • LinearMap.id
    refine OrzechProperty.injective_of_surjective_endomorphism μ (fun b => ?_)
      (ha.trans (map_zero μ).symm)
    obtain ⟨⟨v, hv, hvA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨q, hq, y, hy, hvy⟩ := exists_eq_boundary_add_smul G S Z s h hvA
      (fun g => by simp [LinearMap.mem_ker.1 hv])
    have hyker : δ y = 0 := by
      have := congrArg δ hvy
      rw [map_add, hsq, map_smul, LinearMap.mem_ker.1 hv, zero_add] at this
      exact (smul_eq_zero.1 this.symm).resolve_left hp
    refine ⟨Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.2 hyker, hy⟩,
      (Submodule.Quotient.mk_smul _ _ _).symm.trans ((Submodule.Quotient.eq _).2
        ⟨-q, neg_mem hq, ?_⟩)⟩
    show δ (-q) = (p : ℤ) • y - v
    rw [map_neg, hvy, sub_add_cancel_right]
  · -- multiplication is injective
    obtain ⟨⟨x, hx, hxA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, hw, hwx⟩ := (Submodule.Quotient.mk_eq_zero _).1
      ((Submodule.Quotient.mk_smul _ _ _).trans ha)
    change δ w = (p : ℤ) • x at hwx
    obtain ⟨q, hq, y, hy, hwy⟩ := exists_eq_boundary_add_smul G S Z s h hw
      (fun g => by rw [hwx]; simp)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hy, ?_⟩
    have := congrArg δ hwy
    rw [map_add, hsq, map_smul, hwx, zero_add] at this
    exact (smul_right_injective _ hp this).symm

/-- **Integral grid homology without torsion from homology modulo primes.**  If, in one Alexander
grading, the groups modulo each prime vanish in one of any two adjacent degrees, the integral
groups of that grading have no torsion. -/
theorem isAddTorsionFree_gridHomology_of_zmod
    (h : ∀ (l : ℕ), l.Prime → ∀ d, Subsingleton (G.gridHomology (ZMod l) S.sign Z d s) ∨
      Subsingleton (G.gridHomology (ZMod l) S.sign Z (d + 1) s)) (d : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign Z d s) := by
  have key : ∀ m : ℕ, m ≠ 0 → ∀ a : G.gridHomology ℤ S.sign Z d s, (m : ℤ) • a = 0 → a = 0 := by
    intro m
    induction m using Nat.recOnMul with
    | zero => exact fun h0 => absurd rfl h0
    | one => exact fun _ a ha => by rwa [Nat.cast_one, one_smul] at ha
    | prime l hl =>
      have : NeZero l := ⟨hl.ne_zero⟩
      exact fun _ a ha => eq_zero_of_smul_gridHomology_eq_zero G S Z s (h l hl d) ha
    | mul m m' hm hm' =>
      intro hmm a ha
      rw [Nat.cast_mul, mul_smul] at ha
      exact hm' (right_ne_zero_of_mul hmm) a (hm (left_ne_zero_of_mul hmm) _ ha)
  refine ⟨fun m hm a b hab => sub_eq_zero.1 (key m hm _ ?_)⟩
  rw [natCast_zsmul, smul_sub]
  exact sub_eq_zero.2 hab

end FarFloer.LensSpace
