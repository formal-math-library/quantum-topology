/-
One framed torus for each component against the tori with all structures.
-/
import Canon.Lemmas.Bordism.Torus.SmallTarget
import Canon.FurtherTheorems.ToriDetect.Proofs

/-!
# Invertible values at one torus and at all tori

Schommer-Pries asks that a once-extended field theory be invertible at one torus for each component
of the space `X` of the tangential structure: the torus of dimension `d - 1` with the framing that
bounds on the first circle and is the one of a Lie group on the others.  Elsewhere all structures on
the torus are asked.  From dimension `d = 3` on the two conditions say the same.

## Main results

* `HigherBord.PBordStrGamma.hasInvertibleTorusValues_iff_hasInvertibleFramedTorusValues`: the two
  conditions agree.
* `HigherBord.PBordStrGamma.hasInvertibleTorusValues_iff_isInvertibleTheory`: they hold exactly for
  the invertible theories.
-/

open CategoryTheory Opposite Bundle HigherCat FurtherTheorems.ToriDetect

namespace HigherBord.PBordStrGamma

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- **Invertible torus values and invertible theories.**  Let `d = 1 + k ≥ 2`, let `ξ` be a type of
tangential structure of rank `d`, spherophilic if `d = 2`, and `Z` a once-extended field theory on
the bordisms with `ξ`-structures whose target is a symmetric monoidal complete 2-fold Segal space.
The values of `Z` at the tori of dimension `k` with all structures are invertible exactly if `Z` is
invertible. -/
theorem hasInvertibleTorusValues_iff_isInvertibleTheory {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E (1 + k)
      (1 + 1)) C).Obj) :
    HasInvertibleTorusValues Z ↔ symmMonoidalFun.IsInvertibleTheory Z :=
  ⟨isInvertibleTheory_of_hasInvertibleTorusValues_small hk ξ hd hC Z,
    fun h p _ _ _ ↦ h.2 1 one_pos (Nat.le_add_left 1 1) p⟩

/-- **One framed torus for each component is enough.**  Let `d = 1 + (k + 1) ≥ 3`, let `ξ` be a type
of tangential structure of rank `d` with space `X`, and `Z` a once-extended field theory on the
bordisms with `ξ`-structures whose target is a symmetric monoidal complete 2-fold Segal space.  The
values of `Z` at the tori of dimension `d - 1` with all structures are invertible exactly if its
values at the tori `(T^(d-1), x_*(θ₊₁ × θ_Lie))` are, for one point `x` in each component of `X`. -/
theorem hasInvertibleTorusValues_iff_hasInvertibleFramedTorusValues {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + (k + 1))) (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + (k + 1)))) ξ.bundle.E
      (1 + (k + 1)) (1 + 1)) C).Obj) :
    HasInvertibleTorusValues Z ↔ HasInvertibleFramedTorusValues Z := by
  rw [hasInvertibleTorusValues_iff_isInvertibleTheory (by omega) ξ (Or.inl (by omega)) hC Z]
  refine ⟨fun h ↦ ZerothHomotopy.rec fun x ↦ ?_,
    fun h ↦ (isInvertibleTheory_and_factorsThroughPicard_proved hk ξ hC Z h).1⟩
  have e : (ℂ × (Fin k → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + (k + 1))) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun,
        Complex.finrank_real_complex]
      omega)
  exact ⟨x, e.trans ((trivializationAt _ ξ.bundle.E x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt _ _ x)).symm, rfl, h.2 1 one_pos (Nat.le_add_left 1 1) _⟩

end HigherBord.PBordStrGamma
