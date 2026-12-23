import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Quotient
import Canon.Topology.Algebra.Ring.FlatCentral

/-!
# Perfect modules and finite resolutions

A module is perfect in the sense of `ModuleCat.IsPerfect` exactly when it is
`ComplementaryLemmas.Resolved`. So perfect modules satisfy the two out of three property, direct summands
of them are perfect, and a perfect module over a ring `B` that is perfect over `A` is perfect over
`A`.
-/

universe u v

open TensorProduct

namespace ComplementaryLemmas

/-- A module is perfect exactly when it has a finite resolution by finitely generated projective
modules. -/
theorem isPerfect_iff_resolved {R : Type u} [Ring R] (M : ModuleCat.{v} R) :
    M.IsPerfect ↔ Resolved R M := by
  constructor
  · intro h
    induction h with
    | of_projective M => exact .of_projective _
    | of_exact i f hi hf hex _ ih =>
      exact .of_exact_right i.hom f.hom hi hf hex ih (.of_projective _)
  · rintro ⟨n, h⟩
    induction n generalizing M with
    | zero =>
      have := h.1
      have := h.2
      exact .of_projective M
    | succ n ih =>
      obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
      exact .of_exact (K := ModuleCat.of R (LinearMap.ker f)) (P := ModuleCat.of R P)
        (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f)
        (Submodule.subtype_injective _) h3 (LinearMap.exact_subtype_ker_map f) (ih _ h4)

variable {Z : Type u} [CommRing Z] {J J' : Ideal Z} {M : Type u} [AddCommGroup M] [Module Z M]

/-- Let `J' ≤ J` be ideals with `J ⧸ J'` perfect over `Z ⧸ J'`.  A module killed by `J` that is
perfect over `Z ⧸ J` is perfect over `Z ⧸ J'`. -/
theorem isPerfect_tensor_of_le (hJ : J' ≤ J) (hM : ∀ z ∈ J, ∀ m : M, z • m = 0)
    (hB : (ModuleCat.of (Z ⧸ J') (J.map (Ideal.Quotient.mk J'))).IsPerfect)
    (h : (ModuleCat.of (Z ⧸ J) ((Z ⧸ J) ⊗[Z] M)).IsPerfect) :
    (ModuleCat.of (Z ⧸ J') ((Z ⧸ J') ⊗[Z] M)).IsPerfect := by
  rw [isPerfect_iff_resolved] at *
  exact resolved_tensor_of_le hJ hM ((resolved_tensor_quotient_iff hJ).2 hB) h

end ComplementaryLemmas
