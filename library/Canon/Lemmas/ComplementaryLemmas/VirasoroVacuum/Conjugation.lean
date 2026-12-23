import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Algebra
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Form

/-!
# The real structure of a vacuum representation

If the central charge is real and the form is nondegenerate, there is a conjugation of the space
that commutes with the Virasoro modes and fixes the vacuum. It is an automorphism of the chiral
algebra.
-/

open VertexOperator VertexOperator.Local
open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum.IsVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}
  (H : IsVacuum L c Ω)

section Real

variable {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B) (hc : c ∈ Set.range ((↑) : ℝ → ℂ))

include H hB hc

/-- The form is real on the real combinations of the descendants. -/
theorem conj_form_descendant (l : List ℕ) {v : V}
    (hv : v ∈ Submodule.span ℝ (Set.range (descendant L Ω))) :
    conj (B (descendant L Ω l) v) = B (descendant L Ω l) v := by
  induction l generalizing v with
  | nil =>
    rw [descendant_nil]
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      cases l with
      | nil => rw [descendant_nil, hB.apply_vacuum, map_one]
      | cons n l => rw [descendant_cons, hB.symm, hB.adjoint, hB.symm,
          H.apply_vacuum _ (by omega), map_zero, LinearMap.zero_apply, map_zero]
    | zero => rw [map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
    | smul r v _ hv =>
      rw [← Complex.coe_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal, hv]
  | cons n l ih =>
    rw [descendant_cons, hB.adjoint]
    exact ih (H.apply_mem_span hc _ hv)

/-- **The conjugation.** -/
theorem exists_conjugation (hB' : ∀ v, B v = 0 → v = 0) : ∃ θ : V →ₗ⋆[ℂ] V, (∀ v, θ (θ v) = v) ∧
    θ Ω = Ω ∧ ∀ n v, θ (L n v) = L n (θ v) := by
  let E : (List ℕ →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ (descendant L Ω)
  let K : (List ℕ →₀ ℂ) →ₗ⋆[ℂ] (List ℕ →₀ ℂ) :=
    Finsupp.mapRange.linearMap (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  have hE (l : List ℕ) (r : ℂ) : E (Finsupp.single l r) = r • descendant L Ω l :=
    Finsupp.linearCombination_single ℂ r l
  have hK (l : List ℕ) (r : ℂ) : K (Finsupp.single l r) = Finsupp.single l (conj r) :=
    Finsupp.mapRange_single (hf := map_zero _)
  have hKK (x : List ℕ →₀ ℂ) : K (K x) = x := Finsupp.ext fun l => Complex.conj_conj (x l)
  have hreal (x : List ℕ →₀ ℂ) (l : List ℕ) :
      B (descendant L Ω l) (E (K x)) = conj (B (descendant L Ω l) (E x)) := by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
    | single m r => rw [hK, hE, hE, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul,
        H.conj_form_descendant hB hc l (Submodule.subset_span ⟨m, rfl⟩)]
  obtain ⟨s, hs⟩ := E.exists_rightInverse_of_surjective
    ((Finsupp.range_linearCombination ℂ).trans H.span_descendant)
  have hsE (v : V) : E (s v) = v := LinearMap.congr_fun hs v
  have hθ (x : List ℕ →₀ ℂ) : E (K (s (E x))) = E (K x) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine hB' _ (LinearMap.ext_on_range H.span_descendant fun l => ?_)
    rw [hB.symm, hreal, map_sub, hsE, sub_self, map_zero, map_zero, LinearMap.zero_apply]
  have hd (l : List ℕ) : E (K (s (descendant L Ω l))) = descendant L Ω l := by
    have h := hθ (Finsupp.single l 1)
    rwa [hK, map_one, hE, one_smul] at h
  have hfix {v : V} (hv : v ∈ Submodule.span ℝ (Set.range (descendant L Ω))) : E (K (s v)) = v := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      exact hd l
    | zero => rw [map_zero, map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw]
    | smul r v _ hv =>
      rw [← Complex.coe_smul, map_smul, map_smulₛₗ, Complex.conj_ofReal, map_smul, hv]
  refine ⟨E.comp (K.comp s), fun v => ?_, hd [], fun n v => ?_⟩
  · change E (K (s (E (K (s v))))) = v
    rw [hθ, hKK, hsE]
  · change E (K (s (L n v))) = L n (E (K (s v)))
    have hv : v ∈ Submodule.span ℂ (Set.range (descendant L Ω)) :=
      H.span_descendant ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      rw [hd, hfix (H.apply_mem_span hc n (Submodule.subset_span ⟨l, rfl⟩))]
    | zero => simp only [map_zero]
    | add v w _ _ hv hw => simp only [map_add, hv, hw]
    | smul r v _ hv => simp only [map_smul, map_smulₛₗ, hv]

end Real

/-- A conjugation is an automorphism of the chiral algebra. -/
theorem conj_ncoeff {θ : V →ₗ⋆[ℂ] V} (hθ : θ Ω = Ω) (hθ' : ∀ n v, θ (L n v) = L n (θ v)) (a b : V)
    (n : ℤ) : θ (ncoeff (H.stateField a) n b) = ncoeff (H.stateField (θ a)) n (θ b) := by
  let W : Submodule ℂ V :=
    { carrier := {a | ∀ n b, θ (ncoeff (H.stateField a) n b) = ncoeff (H.stateField (θ a)) n (θ b)}
      add_mem' := fun {a a'} ha ha' n b => by
        simp only [map_add, Pi.add_apply, LinearMap.add_apply]
        rw [ha, ha']
      zero_mem' := fun n b => by simp
      smul_mem' := fun r a ha n b => by
        simp only [map_smul, map_smulₛₗ, Pi.smul_apply, LinearMap.smul_apply]
        rw [ha] }
  have hW : W = ⊤ := H.eq_top W (fun n b => by
    rw [hθ, stateField_vacuum, ncoeff_identity]
    split_ifs
    · rfl
    · exact map_zero θ) fun m a ha n b => by
    have hY (a : V) : H.stateField (L m a) = product H.stress (H.stateField a) (m + 1) := by
      rw [← stateField_conformal, ← stateField_ncoeff, ncoeff_stateField_conformal,
        add_sub_cancel_right]
    have h1 := map_expansion θ.toAddMonoidHom
      (isBounded_comp H.stress (H.stateField a) b) (m + 1) 0 n
    have h2 := map_expansion θ.toAddMonoidHom
      (isBounded_comp (H.stateField a) H.stress b) (m + 1) n 0
    simp only [LinearMap.toAddMonoidHom_coe] at h1 h2
    rw [hθ', hY, hY, ncoeff_product, ncoeff_product, commutatorExpansion_apply,
      commutatorExpansion_apply, map_sub, map_zsmul, h1, h2]
    simp only [ncoeff_stress, hθ', ha _ _]
  have ha : a ∈ W := hW ▸ Submodule.mem_top
  exact ha n b

end ComplementaryLemmas.VirasoroVacuum.IsVacuum
