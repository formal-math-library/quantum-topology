import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.RingHom.Etale

/-!
# The pieces of a disjoint union

If a ring is the product of finitely many rings `C i`, then its spectrum is the disjoint union of
theirs.  Each `C i` is a projective module, and modulo every ideal the maps to the `C i` are étale
and jointly surjective on spectra.

## Main results

* `ComplementaryLemmas.projective_of_bijective_pi`
* `ComplementaryLemmas.etale_quotientMap_of_bijective_pi`
* `ComplementaryLemmas.exists_mem_range_comap_of_bijective_pi`
-/

namespace ComplementaryLemmas

variable {B ι : Type*} [CommRing B] {C : ι → Type*} [∀ i, CommRing (C i)] {f : ∀ i, B →+* C i}

section

variable [DecidableEq ι]

/-- The idempotent of a factor: it is `1` in this factor and `0` in the others. -/
theorem exists_pi_single (hf : Function.Bijective fun b i => f i b) (i : ι) :
    ∃ e : B, ∀ j, f j e = Pi.single (M := C) i 1 j :=
  (hf.2 (Pi.single i 1)).imp fun _ he => congrFun he

theorem mul_eq_mul_of_pi_single (hf : Function.Bijective fun b i => f i b) {i : ι} {e : B}
    (he : ∀ j, f j e = Pi.single (M := C) i 1 j) {b b' : B} (h : f i b = f i b') :
    b * e = b' * e :=
  hf.1 (funext fun j => by
    simp only [map_mul, he]
    obtain rfl | hj := eq_or_ne j i
    · rw [h]
    · simp only [Pi.single_eq_of_ne hj, mul_zero])

end

theorem surjective_of_bijective_pi (hf : Function.Bijective fun b i => f i b) (i : ι) :
    Function.Surjective (f i) := fun c => by
  classical
  obtain ⟨b, hb⟩ := hf.2 (Pi.single i c)
  exact ⟨b, (congrFun hb i).trans (Pi.single_eq_same i c)⟩

/-- A factor of a product of rings is a projective module over the product. -/
theorem projective_of_bijective_pi (hf : Function.Bijective fun b i => f i b) (i : ι) :
    letI := (f i).toAlgebra
    Module.Projective B (C i) := by
  classical
  let _ := (f i).toAlgebra
  obtain ⟨e, he⟩ := exists_pi_single hf i
  choose s hs using surjective_of_bijective_pi hf i
  let σ : C i →ₗ[B] B :=
    { toFun := fun c => s c * e
      map_add' := fun x y => by
        rw [← add_mul]
        exact mul_eq_mul_of_pi_single hf he (by rw [map_add, hs, hs, hs])
      map_smul' := fun b x => by
        rw [RingHom.id_apply, smul_eq_mul, ← mul_assoc]
        exact mul_eq_mul_of_pi_single hf he (by rw [map_mul, hs, hs]; rfl) }
  refine Module.Projective.of_split σ (Algebra.linearMap B (C i)) (LinearMap.ext fun c => ?_)
  change f i (s c * e) = c
  rw [map_mul, hs, he, Pi.single_eq_same, mul_one]

/-- Modulo an ideal, the map to a factor kills exactly the complement of its idempotent. -/
theorem ker_quotientMap_of_pi_single [DecidableEq ι] (hf : Function.Bijective fun b i => f i b)
    {i : ι} {e : B} (he : ∀ j, f j e = Pi.single (M := C) i 1 j) (I : Ideal B) :
    RingHom.ker (Ideal.quotientMap (I.map (f i)) (f i) Ideal.le_comap_map) =
      Ideal.span {1 - Ideal.Quotient.mk I e} := by
  refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_map_iff_of_surjective _ (surjective_of_bijective_pi hf i)] at hx
    obtain ⟨a, ha, hab⟩ := hx
    refine Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk I b, ?_⟩
    have h : b * e ∈ I := by
      rw [← mul_eq_mul_of_pi_single hf he hab]
      exact I.mul_mem_right _ ha
    have h' : Ideal.Quotient.mk I b * Ideal.Quotient.mk I e = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 h]
    linear_combination h'
  · rw [RingHom.mem_ker, map_sub, map_one, Ideal.quotientMap_mk, he, Pi.single_eq_same, map_one,
      sub_self]

/-- Modulo an ideal, the map to a factor is étale. -/
theorem etale_quotientMap_of_bijective_pi (hf : Function.Bijective fun b i => f i b) (I : Ideal B)
    (i : ι) : (Ideal.quotientMap (I.map (f i)) (f i) Ideal.le_comap_map).Etale := by
  classical
  obtain ⟨e, he⟩ := exists_pi_single hf i
  have hi : IsIdempotentElem e := by
    have h : f i e = f i 1 := by rw [he, Pi.single_eq_same, map_one]
    exact (mul_eq_mul_of_pi_single hf he h).trans (one_mul e)
  set g := Ideal.quotientMap (I.map (f i)) (f i) Ideal.le_comap_map with hg
  algebraize [g]
  have := IsLocalization.away_of_isIdempotentElem (hi.map (Ideal.Quotient.mk I))
    (ker_quotientMap_of_pi_single hf he I)
    (Ideal.quotientMap_surjective (surjective_of_bijective_pi hf i))
  exact Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk I e)

/-- Modulo an ideal, the spectra of the factors of a finite product cover that of the product. -/
theorem exists_mem_range_comap_of_bijective_pi [Finite ι]
    (hf : Function.Bijective fun b i => f i b) (I : Ideal B) (q : PrimeSpectrum (B ⧸ I)) :
    ∃ i, q ∈ Set.range (PrimeSpectrum.comap
      (Ideal.quotientMap (I.map (f i)) (f i) Ideal.le_comap_map)) := by
  classical
  have := Fintype.ofFinite ι
  choose e he using exists_pi_single hf
  have hsum : ∑ i, e i = 1 := hf.1 (funext fun j => by
    simp only [map_sum, he, map_one]
    rw [Finset.sum_eq_single j (fun i _ h => Pi.single_eq_of_ne' h _)
      fun h => (h (Finset.mem_univ j)).elim, Pi.single_eq_same])
  obtain ⟨i, hi⟩ : ∃ i, Ideal.Quotient.mk I (e i) ∉ q.asIdeal := by
    by_contra! h
    refine q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← map_one (Ideal.Quotient.mk I), ← hsum, map_sum]
    exact sum_mem fun i _ => h i
  refine ⟨i, ?_⟩
  rw [range_comap_of_surjective _ _
    (Ideal.quotientMap_surjective (surjective_of_bijective_pi hf i)),
    ker_quotientMap_of_pi_single hf (he i) I, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  have hidem : e i * e i = e i := by
    have h : f i (e i) = f i 1 := by rw [he, Pi.single_eq_same, map_one]
    exact (mul_eq_mul_of_pi_single hf (he i) h).trans (one_mul _)
  refine (q.2.mem_or_mem (x := Ideal.Quotient.mk I (e i)) ?_).resolve_left hi
  rw [mul_sub, mul_one, ← map_mul, hidem, sub_self]
  exact q.asIdeal.zero_mem

end ComplementaryLemmas
