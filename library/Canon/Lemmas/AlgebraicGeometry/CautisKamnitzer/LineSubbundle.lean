/-
Line subbundles of the bundle of rank two over the chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bundle

/-!
# Line subbundles

The line subbundles of `z⁻¹(L k) / L k` in the sense of `CautisKamnitzer.Chain.IsLineSubbundle`,
given by an invertible quotient, are the direct summands of rank one.
-/

open Submodule

/-- A submodule with projective quotient is a direct summand. -/
theorem Submodule.exists_isCompl_of_projective_quotient {A E : Type*} [CommRing A]
    [AddCommGroup E] [Module A E] (l : Submodule A E) [Module.Projective A (E ⧸ l)] :
    ∃ l', IsCompl l l' := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property l.mkQ LinearMap.id l.mkQ_surjective
  have hl (v : E) : (LinearMap.id - s ∘ₗ l.mkQ : E →ₗ[A] E) v ∈ l := by
    rw [← Quotient.mk_eq_zero, ← mkQ_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      LinearMap.comp_apply, sub_eq_zero]
    exact (LinearMap.congr_fun hs (l.mkQ v)).symm
  refine ⟨_, LinearMap.isCompl_of_proj (f := LinearMap.codRestrict l _ hl) fun v => ?_⟩
  exact Subtype.ext (by simp [(Quotient.mk_eq_zero l).2 v.2])

namespace CautisKamnitzer.Chain

variable {A : Type} [CommRing A] {N k : ℕ}

/-- For `k < N` the line subbundles of the bundle `z⁻¹(L k) / L k` of rank two are its direct
summands of rank one. -/
theorem isLineSubbundle_map_comap_mkQ_iff (hk : k + 1 ≤ N) (L : Chain A N k)
    (l : Submodule A L.lastQuotient) :
    L.IsLineSubbundle ((l.comap (mkQ _)).map L.preimageLast.subtype) ↔
      (∃ l', IsCompl l l') ∧ ∀ q : PrimeSpectrum A, Module.rankAtStalk l q = 1 := by
  obtain ⟨hf, hp, hr⟩ := L.lastQuotient_isRankTwo hk
  let f : L.preimageLast →ₗ[A] L.lastQuotient ⧸ l := l.mkQ ∘ₗ mkQ _
  have hker : ((l.comap (mkQ _)).map L.preimageLast.subtype).comap L.preimageLast.subtype =
      LinearMap.ker f := by
    rw [comap_map_eq_of_injective L.preimageLast.injective_subtype, LinearMap.ker_comp, ker_mkQ]
  let e := (quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective (l.mkQ_surjective.comp (mkQ_surjective _)))
  have hle : L.space (Fin.last k) ≤ (l.comap (mkQ _)).map L.preimageLast.subtype := fun v hv =>
    ⟨⟨v, L.last_le_preimageLast hv⟩, mem_comap.2 <| by
      rw [mkQ_apply, (Quotient.mk_eq_zero _).2 (mem_comap.2 hv)]
      exact zero_mem _, rfl⟩
  have hrank (l' : Submodule A L.lastQuotient) (h : IsCompl l l') :
      Module.Projective A (L.lastQuotient ⧸ l) ∧ ∀ q : PrimeSpectrum A,
        Module.rankAtStalk l q + Module.rankAtStalk (L.lastQuotient ⧸ l) q = 2 := by
    have e₁ := (prodEquivOfIsCompl l l' h).symm
    have hprod := Module.Projective.of_equiv e₁
    have h1 : Module.Projective A l := .of_split (LinearMap.inl A l l') (LinearMap.fst A _ _)
      (LinearMap.fst_comp_inl A _ _)
    have h2 : Module.Projective A l' := .of_split (LinearMap.inr A l l') (LinearMap.snd A _ _)
      (LinearMap.snd_comp_inr A _ _)
    have h3 : Module.Finite A l := .of_surjective (LinearMap.fst A _ _ ∘ₗ e₁.toLinearMap)
      (Prod.fst_surjective.comp e₁.surjective)
    have h4 : Module.Finite A l' := .of_surjective (LinearMap.snd A _ _ ∘ₗ e₁.toLinearMap)
      (Prod.snd_surjective.comp e₁.surjective)
    have e₂ := quotientEquivOfIsCompl l l' h
    refine ⟨.of_equiv e₂.symm, fun q => .trans ?_ (hr q)⟩
    rw [Module.rankAtStalk_eq_of_equiv e₁, Module.rankAtStalk_prod,
      Module.rankAtStalk_eq_of_equiv e₂]
    rfl
  refine ⟨fun ⟨_, _, hf', hp', h1⟩ => ?_, fun ⟨⟨l', h⟩, h1⟩ => ?_⟩
  · have := Module.Projective.of_equiv e
    obtain ⟨l', h⟩ := l.exists_isCompl_of_projective_quotient
    refine ⟨⟨l', h⟩, fun q => ?_⟩
    have h2 := (hrank l' h).2 q
    have h3 := h1 q
    rw [Module.rankAtStalk_eq_of_equiv e] at h3
    omega
  · have := (hrank l' h).1
    refine ⟨hle, map_subtype_le _ _, .equiv e.symm, .of_equiv e.symm, fun q => ?_⟩
    have h2 := (hrank l' h).2 q
    have h3 := h1 q
    rw [Module.rankAtStalk_eq_of_equiv e]
    omega

end CautisKamnitzer.Chain
