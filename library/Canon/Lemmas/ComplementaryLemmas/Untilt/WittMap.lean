/-
Maps from the ramified Witt vectors over an unramified base to Witt vectors of perfect rings.
-/
import Canon.Lemmas.FarguesFontaine.UnramifiedWitt
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# The map to the Witt vectors of a perfect ring

A ring homomorphism `f : R → κ` to a perfect ring of characteristic `p` induces a ring homomorphism
from the ramified Witt vectors `W_{O_E}(R)`, for `O_E = W(k₀)` and the uniformizer `p`, to `W(κ)`.

## Main definitions

* `ComplementaryLemmas.Untilt.wittMap`: the ring homomorphism `W_{O_E}(R) → W(κ)`.

## Main results

* `ComplementaryLemmas.Untilt.wittMap_uniformizer`, `ComplementaryLemmas.Untilt.wittMap_teichmuller`: its values
  at `p` and at the Teichmüller elements.
* `ComplementaryLemmas.Untilt.map_wittMap`: it is natural in `κ`.
-/

open TensorProduct

namespace ComplementaryLemmas.Untilt

open WittVector RamifiedWittVector

attribute [local instance] WittVector.algebraOfAlgebra

variable {p : ℕ} [Fact p.Prime] (k₀ : Type) [Field k₀] {R : Type} [CommRing R] [Algebra k₀ R]
  {κ : Type*} [CommRing κ]

/-- The map `W(k₀) ⊗ W(R) ≃ W(R) → W(κ)` of a ring homomorphism `f : R → κ`. -/
noncomputable def tensorMap (f : R →+* κ) :
    WittVector p k₀ ⊗[WittVector p k₀] WittVector p R →+* WittVector p κ :=
  (WittVector.map f).comp (unramifiedLid p k₀ R).toRingHom

/-- The map `W(k₀) ⊗ W(R) → W(κ)` carries the powers of `p ⊗ 1` to those of `p`. -/
theorem pow_le_comap_tensorMap (f : R →+* κ) (n : ℕ) :
    unramifiedIdeal p k₀ R ^ n ≤
      (Ideal.span {(p : WittVector p κ)} ^ n).comap (tensorMap k₀ f) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  refine le_of_eq ?_
  rw [tensorMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    unramifiedLid_natCast_tmul_one, map_natCast]

/-- The map `W_{O_E}(R) → W(κ)` modulo `p ^ n`. -/
noncomputable def wittMapLevel (f : R →+* κ) (n : ℕ) :
    RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R →+*
      WittVector p κ ⧸ Ideal.span {(p : WittVector p κ)} ^ n :=
  (Ideal.quotientMap _ (tensorMap k₀ f) (pow_le_comap_tensorMap k₀ f n)).comp
    (AdicCompletion.evalₐ (unramifiedIdeal p k₀ R) n).toRingHom

/-- The map `W_{O_E}(R) → W(κ)` modulo `p ^ n` on the class of a Cauchy sequence. -/
theorem wittMapLevel_mk (f : R →+* κ) (n : ℕ)
    (s : AdicCompletion.AdicCauchySequence (unramifiedIdeal p k₀ R)
      (WittVector p k₀ ⊗[WittVector p k₀] WittVector p R)) :
    wittMapLevel k₀ f n (AdicCompletion.mk _ _ s) =
      Ideal.Quotient.mk _ (tensorMap k₀ f (s n)) := by
  simp only [wittMapLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]

/-- The maps modulo the powers of `p` are compatible. -/
theorem factorPow_comp_wittMapLevel (f : R →+* κ) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow _ hmn).comp (wittMapLevel (p := p) k₀ f n) = wittMapLevel k₀ f m :=
  RingHom.ext fun x => by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have h := AdicCompletion.Ideal.mk_eq_mk (unramifiedIdeal p k₀ R) hmn s
    rw [Ideal.Quotient.eq] at h
    rw [RingHom.comp_apply, wittMapLevel_mk, wittMapLevel_mk]
    change Ideal.Quotient.factor _ _ = _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact pow_le_comap_tensorMap k₀ f m h

variable [CharP κ p] [PerfectRing κ p] (f : R →+* κ)

/-- The map `W_{O_E}(R) → W(κ)` of a ring homomorphism `f : R → κ` to a perfect ring of
characteristic `p`, for `O_E = W(k₀)` and the uniformizer `p`. -/
noncomputable def wittMap :
    RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R →+* WittVector p κ :=
  IsAdicComplete.liftRingHom (Ideal.span {(p : WittVector p κ)}) (wittMapLevel k₀ f)
    (factorPow_comp_wittMapLevel k₀ f)

/-- The map `W_{O_E}(R) → W(κ)` on the image of `W(k₀) ⊗ W(R)`. -/
theorem wittMap_algebraMap (s : WittVector p k₀ ⊗[WittVector p k₀] WittVector p R) :
    wittMap k₀ f (algebraMap _ _ s) = WittVector.map f (unramifiedLid p k₀ R s) := by
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : WittVector p κ)})).2 fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.mk_eq_mk, wittMap,
    IsAdicComplete.mk_liftRingHom]
  change Ideal.quotientMap _ (tensorMap k₀ f) (pow_le_comap_tensorMap k₀ f n)
    (AdicCompletion.evalₐ _ n (AdicCompletion.of _ _ s)) = _
  rw [AdicCompletion.evalₐ_of]
  exact Ideal.quotientMap_mk

/-- The map `W_{O_E}(R) → W(κ)` carries the uniformizer to `p`. -/
theorem wittMap_uniformizer :
    wittMap k₀ f (algebraMap (WittVector p k₀ ⊗[WittVector p k₀] WittVector p R) _
      ((p : WittVector p k₀) ⊗ₜ 1)) = p := by
  rw [wittMap_algebraMap, unramifiedLid_natCast_tmul_one, map_natCast]

/-- The map `W_{O_E}(R) → W(κ)` on Teichmüller elements. -/
theorem wittMap_teichmuller (a : R) :
    wittMap k₀ f (RamifiedWittVector.teichmuller p k₀ (WittVector p k₀) (p : WittVector p k₀) R a) =
      WittVector.teichmuller p (f a) := by
  rw [teichmuller_eq_algebraMap, wittMap_algebraMap, unramifiedLid_tmul, one_smul,
    map_teichmuller]

/-- The map `W_{O_E}(R) → W(κ)` on products of a power of `p` with a Teichmüller element. -/
theorem wittMap_pow_mul_teichmuller (a : R) (n : ℕ) :
    wittMap k₀ f (p ^ n *
      RamifiedWittVector.teichmuller p k₀ (WittVector p k₀) (p : WittVector p k₀) R a) =
      p ^ n * WittVector.teichmuller p (f a) := by
  rw [(wittMap k₀ f).map_mul, (wittMap k₀ f).map_pow, map_natCast (wittMap k₀ f),
    wittMap_teichmuller]

/-- The map `W_{O_E}(R) → W(κ)` is natural in the perfect ring `κ`. -/
theorem map_wittMap {κ' : Type*} [CommRing κ'] [CharP κ' p] [PerfectRing κ' p] (g : κ →+* κ')
    (y : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R) :
    WittVector.map g (wittMap k₀ f y) = wittMap k₀ (g.comp f) y := by
  refine DFunLike.congr_fun (IsAdicComplete.eq_liftRingHom _ _
    (factorPow_comp_wittMapLevel k₀ (g.comp f)) ((WittVector.map g).comp (wittMap k₀ f))
    fun n => RingHom.ext fun x => ?_) y
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  have h : Ideal.Quotient.mk (Ideal.span {(p : WittVector p κ)} ^ n)
      (wittMap k₀ f (AdicCompletion.mk _ _ s)) = _ :=
    (IsAdicComplete.mk_liftRingHom _ _ (factorPow_comp_wittMapLevel k₀ f) n _).trans
      (wittMapLevel_mk k₀ f n s)
  rw [wittMapLevel_mk, RingHom.comp_apply, RingHom.comp_apply, tensorMap, Ideal.Quotient.eq]
  rw [Ideal.Quotient.eq] at h
  have hle : (Ideal.span {(p : WittVector p κ)} ^ n).map (WittVector.map g) ≤
      Ideal.span {(p : WittVector p κ')} ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]
  have h2 := hle (Ideal.mem_map_of_mem _ h)
  rwa [map_sub] at h2

end ComplementaryLemmas.Untilt
