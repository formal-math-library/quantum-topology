import Canon.AlgebraicGeometry.Hitchin.Base
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Roots of a spectral polynomial under a change of coordinate

Scaling the variable of `t ^ r - α₁ t ^ (r - 1) + ⋯ + (-1) ^ r αᵣ` by `h` multiplies `αᵢ` by
`h ^ i`. For a unit `h` the two rings with a root adjoined are the same.

## Main definitions

* `ComplementaryLemmas.SpectralCurve.rootHom`: the map of the rings with a root adjoined.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry

namespace ComplementaryLemmas.SpectralCurve

variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

/-- The spectral polynomial with given coefficients. -/
theorem map_eval_eq (α : Fin r → R) :
    (spectralPolynomial r R).map (MvPolynomial.eval α) =
      X ^ r + ∑ i : Fin r, C ((-1) ^ (i.1 + 1) * α i) * X ^ (r - 1 - i.1) := by
  simp [spectralPolynomial, Polynomial.map_sum]

/-- The spectral polynomial has degree `r`. -/
theorem natDegree_map_eval [Nontrivial R] (α : Fin r → R) :
    ((spectralPolynomial r R).map (MvPolynomial.eval α)).natDegree = r := by
  have h : degree (∑ i : Fin r, C ((-1) ^ (i.1 + 1) * α i) * X ^ (r - 1 - i.1)) < r :=
    mem_degreeLT.1 <| Submodule.sum_mem _ fun i _ => mem_degreeLT.2 <|
      (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : r - 1 - i.1 < r))
  rw [map_eval_eq, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

/-- Scaling the roots by `h` multiplies the `i`-th coefficient by `h ^ i`. -/
theorem map_eval_scaleRoots (α : Fin r → R) (h : R) :
    ((spectralPolynomial r R).map (MvPolynomial.eval α)).scaleRoots h =
      (spectralPolynomial r R).map (MvPolynomial.eval fun i => h ^ (i.1 + 1) * α i) := by
  nontriviality R
  ext k
  rw [coeff_scaleRoots, natDegree_map_eval]
  simp only [map_eval_eq, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, add_mul,
    Finset.sum_mul]
  congr 1
  · split_ifs with hk
    · rw [hk, Nat.sub_self, pow_zero, one_mul]
    · rw [zero_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hk
    · rw [hk, show r - (r - 1 - i.1) = i.1 + 1 by omega]
      ring
    · ring

/-- The spectral polynomial under a ring homomorphism. -/
theorem map_eval_map (φ : R →+* S) (α : Fin r → R) :
    ((spectralPolynomial r R).map (MvPolynomial.eval α)).map φ =
      (spectralPolynomial r S).map (MvPolynomial.eval fun i => φ (α i)) := by
  simp [map_eval_eq, Polynomial.map_sum]

variable (φ : R →+* S) {P : R[X]} {Q : S[X]} {h : S}

/-- `h` times a root of `Q` is a root of `Q` with its roots scaled by `h`. -/
theorem eval₂_root_eq_zero (hPQ : P.map φ = Q.scaleRoots h) :
    eval₂ ((AdjoinRoot.of Q).comp φ) (AdjoinRoot.of Q h * AdjoinRoot.root Q) P = 0 := by
  rw [← eval₂_map, hPQ]
  exact scaleRoots_eval₂_eq_zero _ (AdjoinRoot.eval₂_root Q)

/-- If `P` becomes `h ^ r Q(t / h)` over `S`, the map `t ↦ h t` from the ring with a root of `P`
adjoined to the ring with a root of `Q` adjoined. -/
def rootHom (hPQ : P.map φ = Q.scaleRoots h) : AdjoinRoot P →+* AdjoinRoot Q :=
  AdjoinRoot.lift ((AdjoinRoot.of Q).comp φ) (AdjoinRoot.of Q h * AdjoinRoot.root Q)
    (eval₂_root_eq_zero φ hPQ)

theorem rootHom_comp_of (hPQ : P.map φ = Q.scaleRoots h) :
    (rootHom φ hPQ).comp (AdjoinRoot.of P) = (AdjoinRoot.of Q).comp φ :=
  AdjoinRoot.lift_comp_of (eval₂_root_eq_zero φ hPQ)

theorem rootHom_root (hPQ : P.map φ = Q.scaleRoots h) :
    rootHom φ hPQ (AdjoinRoot.root P) = AdjoinRoot.of Q h * AdjoinRoot.root Q :=
  AdjoinRoot.lift_root (eval₂_root_eq_zero φ hPQ)

/-- For a unit `h` the ring with a root of `Q` adjoined is the base change of the ring with a root
of `P` adjoined. -/
theorem isPushout_rootHom (hPQ : P.map φ = Q.scaleRoots h) (hh : IsUnit h) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (AdjoinRoot.of P))
      (CommRingCat.ofHom (AdjoinRoot.of Q)) (CommRingCat.ofHom (rootHom φ hPQ)) := by
  obtain ⟨g, rfl⟩ := hh
  have hs (s : PushoutCocone (CommRingCat.ofHom φ) (CommRingCat.ofHom (AdjoinRoot.of P))) :
      eval₂ s.inl.hom (s.inl.hom ↑g⁻¹ * s.inr.hom (AdjoinRoot.root P)) Q = 0 := by
    have h0 : eval₂ s.inl.hom (s.inr.hom (AdjoinRoot.root P)) (Q.scaleRoots g) = 0 := by
      have hw : s.inl.hom.comp φ = s.inr.hom.comp (AdjoinRoot.of P) :=
        congrArg CommRingCat.Hom.hom s.condition
      rw [← hPQ, eval₂_map, hw, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    have h1 := scaleRoots_eval₂_mul s.inl.hom
      (s.inl.hom ↑g⁻¹ * s.inr.hom (AdjoinRoot.root P)) (g : S) (p := Q)
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, h0] at h1
    exact ((g.isUnit.map s.inl.hom).pow _).mul_right_eq_zero.1 h1.symm
  refine ⟨⟨by rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, rootHom_comp_of]⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom <| AdjoinRoot.lift s.inl.hom _ (hs s))
      (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · exact CommRingCat.hom_ext (AdjoinRoot.lift_comp_of (hs s))
  · refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
    · change ((AdjoinRoot.lift s.inl.hom _ (hs s)).comp (rootHom φ hPQ)).comp (AdjoinRoot.of P) =
        s.inr.hom.comp (AdjoinRoot.of P)
      rw [RingHom.comp_assoc, rootHom_comp_of, ← RingHom.comp_assoc, AdjoinRoot.lift_comp_of]
      exact congrArg CommRingCat.Hom.hom s.condition
    · change AdjoinRoot.lift s.inl.hom _ (hs s) (rootHom φ hPQ (AdjoinRoot.root P)) = _
      rw [rootHom_root, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root, ← mul_assoc, ← map_mul,
        Units.mul_inv, map_one, one_mul]
  · refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
    · exact (congrArg CommRingCat.Hom.hom h₁).trans (AdjoinRoot.lift_comp_of (hs s)).symm
    · refine Eq.trans ?_ (AdjoinRoot.lift_root (hs s)).symm
      have h₃ : m.hom (AdjoinRoot.of Q g * AdjoinRoot.root Q) = s.inr.hom (AdjoinRoot.root P) := by
        rw [← rootHom_root φ hPQ, ← h₂]
        rfl
      have h₄ (x : S) : m.hom (AdjoinRoot.of Q x) = s.inl.hom x := by
        rw [← h₁]
        rfl
      rw [← h₃, map_mul, h₄, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end ComplementaryLemmas.SpectralCurve
