/-
The tensor product of ample line bundles is ample.
-/
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Tensor products of ample line bundles

The set where a section of a line bundle has no zero meets every affine open set in an affine open
set. So the product of sections with affine non-vanishing sets again has one, and the tensor
product of two ample line bundles is ample.

## Main results

* `ComplementaryLemmas.AmpleSheaf.isAffineHom_ι_nonvanishingLocus`: the inclusion is an affine morphism.
* `ComplementaryLemmas.AmpleSheaf.isAmple_tensorObj`: the tensor product of ample line bundles is ample.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules StatementNotions

namespace ComplementaryLemmas.AmpleSheaf

variable {X : Scheme.{u}} {L M : X.Modules}

/-- The inclusion of the set where a section of a line bundle has no zero is affine. -/
theorem isAffineHom_ι_nonvanishingLocus (hM : M.IsInvertible) (t : Γ(M, ⊤)) :
    IsAffineHom (nonvanishingLocus M t).ι := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
  obtain ⟨V, hxV, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.2
  replace he := he.res (hUV : U ≤ V)
  obtain ⟨f, hf⟩ := (he U le_rfl).2 (M.res le_top t)
  rw [res_self] at hf
  refine ⟨U, hxU, hU, ?_⟩
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (nonvanishingLocus M t).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  convert hU.basicOpen f using 1
  ext y
  exact ⟨fun hy => (mem_nonvanishingLocus_iff he hf.symm hy.2).1 hy.1, fun hy =>
    ⟨(mem_nonvanishingLocus_iff he hf.symm (X.basicOpen_le f hy)).2 hy, X.basicOpen_le f hy⟩⟩

/-- The set where a section of a line bundle has no zero meets an affine open set in an affine open
set. -/
theorem isAffineOpen_inf_nonvanishingLocus {U : X.Opens} (hU : IsAffineOpen U)
    (hM : M.IsInvertible) (t : Γ(M, ⊤)) : IsAffineOpen (U ⊓ nonvanishingLocus M t) := by
  have := isAffineHom_ι_nonvanishingLocus hM t
  have h := (hU.preimage (nonvanishingLocus M t).ι).image_of_isOpenImmersion
    (nonvanishingLocus M t).ι
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at h

/-- **The tensor product of ample line bundles is ample.** -/
theorem isAmple_tensorObj (hL : IsAmple L) (hM : IsAmple M) : IsAmple (tensorObj L M) := by
  refine ⟨hL.1.tensorObj hM.1, hL.2.1, fun x => ?_⟩
  obtain ⟨a, s, ha, hxs, hs⟩ := hL.2.2 x
  obtain ⟨b, t, hb, hxt, -⟩ := hM.2.2 x
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hs' := isInvertible_tensorPower hL.1 (a + 1)
  have ht' := isInvertible_tensorPower hM.1 (b + 1)
  obtain ⟨h₁, e₁⟩ := exists_mk_tensorPower_eq hs' (b + 1)
  obtain ⟨h₂, e₂⟩ := exists_mk_tensorPower_eq ht' (a + 1)
  obtain ⟨h₃, e₃⟩ := exists_mk_tensorPower_eq hL.1 (a + 1)
  obtain ⟨h₄, e₄⟩ := exists_mk_tensorPower_eq hM.1 (b + 1)
  obtain ⟨h₅, e₅⟩ := exists_mk_tensorPower_eq (hL.1.tensorObj hM.1) ((a + 1) * (b + 1))
  obtain ⟨φ⟩ := Scheme.LineClass.mk_eq_mk_iff.1 (show
    Scheme.LineClass.mk _ (h₁.tensorObj h₂) = Scheme.LineClass.mk _ h₅ by
      rw [← Scheme.LineClass.mk_mul_mk h₁ h₂, e₁, e₂, e₃, e₄, e₅, ← Scheme.LineClass.mk_mul_mk,
        mul_pow, pow_mul, mul_comm (a + 1) (b + 1), pow_mul])
  refine ⟨_, φ.hom.app ⊤ (tmul (powSection s (b + 1)) (powSection t (a + 1))), by positivity, ?_⟩
  rw [nonvanishingLocus_map_iso, nonvanishingLocus_tmul h₁ h₂, nonvanishingLocus_powSection hs',
    nonvanishingLocus_powSection ht']
  exact ⟨⟨hxs, hxt⟩, isAffineOpen_inf_nonvanishingLocus hs ht' t⟩

end ComplementaryLemmas.AmpleSheaf
