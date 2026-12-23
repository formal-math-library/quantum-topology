/-
Discarding an acyclic part of a complex on generators.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeComplex

/-!
# Discarding an acyclic part

Let `d` be a differential on the space spanned by `X` and `W` a set of generators.  If the
complement of `W` spans an acyclic subcomplex (`nonempty_homology_equiv_of_quotient`), or `W`
spans a subcomplex with acyclic quotient (`nonempty_homology_equiv_of_subcomplex`), the homology
of `d` is that of the generators in `W`.
-/

namespace FloerAnalysis.CubeComplex

open HeegaardFloer Finsupp

variable {X : Type*} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {W : Set X}

/-- An element vanishing on `W` has zero restriction. -/
theorem restrict_eq_zero_iff {z : X →₀ ZMod 2} :
    restrict id W z = 0 ↔ ∀ x ∈ W, z x = 0 :=
  ⟨fun h x hx => DFunLike.congr_fun h ⟨x, hx⟩, fun h => Finsupp.ext fun x => h x.1 x.2⟩

/-- If the generators off `W` span an acyclic subcomplex, only those in `W` matter. -/
theorem nonempty_homology_equiv_of_quotient (hd : d ∘ₗ d = 0)
    (hinv : ∀ z, (∀ x ∈ W, z x = 0) → ∀ x ∈ W, d z x = 0)
    (hac : ∀ z, (∀ x ∈ W, z x = 0) → d z = 0 → ∃ w, (∀ x ∈ W, w x = 0) ∧ d w = z) :
    Nonempty (differentialHomology d ≃ₗ[ZMod 2] differentialHomology (part id d W)) := by
  have hcomm : restrict id W ∘ₗ d = part id d W ∘ₗ restrict id W := by
    refine LinearMap.ext fun z => ?_
    have h : restrict id W (d (z - extend id W (restrict id W z))) = 0 :=
      restrict_eq_zero_iff.2 (hinv _ fun x hx => sub_eq_zero.2
        (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
          (restrict id W z) ⟨x, hx⟩).symm)
    rwa [map_sub, map_sub, sub_eq_zero] at h
  have hdd : ∀ z, d (d z) = 0 := fun z => LinearMap.congr_fun hd z
  refine ⟨LinearEquiv.ofBijective (homologyMap _ hcomm)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨⟨z, hz⟩, rfl⟩ := homologyMk_surjective _ a
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨u, hu⟩ := ha
    have h0 : restrict id W (z - d (extend id W u)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hu.symm
    obtain ⟨w, -, hw⟩ := hac _ (restrict_eq_zero_iff.1 h0)
      (by rw [map_sub, hz, hdd, sub_zero])
    exact homologyMk_eq_zero_iff.2 ⟨extend id W u + w, by rw [map_add, hw, add_sub_cancel]⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ b
    obtain ⟨w, hw0, hw⟩ := hac _ ((restrict_eq_zero_iff (z := d (extend id W u))).1 hu) (hdd _)
    refine ⟨homologyMk d ⟨extend id W u - w, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hw, sub_self]
    · rw [homologyMap_homologyMk]
      congr 1
      refine Subtype.ext ?_
      change restrict id W (extend id W u - w) = u
      rw [map_sub, restrict_extend, restrict_eq_zero_iff.2 hw0, sub_zero]

/-- If the generators in `W` span a subcomplex with acyclic quotient, only they matter. -/
theorem nonempty_homology_equiv_of_subcomplex (hd : d ∘ₗ d = 0)
    (hinv : ∀ z, (∀ x ∉ W, z x = 0) → ∀ x ∉ W, d z x = 0)
    (hac : ∀ z, (∀ x ∈ W, z x = 0) → (∀ x ∉ W, d z x = 0) →
      ∃ w, ∀ x ∉ W, d w x = z x) :
    Nonempty (differentialHomology d ≃ₗ[ZMod 2] differentialHomology (part id d W)) := by
  have hdd : ∀ z, d (d z) = 0 := fun z => LinearMap.congr_fun hd z
  have hsupp : ∀ u, ∀ x ∉ W, extend id W u x = 0 := fun u x hx => extend_apply_of_notMem u hx
  have hcomm : extend id W ∘ₗ part id d W = d ∘ₗ extend id W :=
    LinearMap.ext fun u => extend_restrict fun x hx => hinv _ (hsupp u) x hx
  have main : ∀ v : X →₀ ZMod 2, (∀ x ∉ W, d v x = 0) → ∃ w, ∀ x ∉ W, (v - d w) x = 0 := by
    intro v hv
    set z := v - extend id W (restrict id W v)
    have hzW : ∀ x ∈ W, z x = 0 := fun x hx => sub_eq_zero.2
      (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (restrict id W v) ⟨x, hx⟩).symm
    obtain ⟨w, hw⟩ := hac z hzW fun x hx => by
      rw [map_sub, Finsupp.sub_apply, hv x hx, hinv _ (hsupp _) x hx, sub_zero]
    refine ⟨w, fun x hx => ?_⟩
    rw [Finsupp.sub_apply, hw x hx, Finsupp.sub_apply, hsupp _ x hx, sub_zero, sub_self]
  refine ⟨(LinearEquiv.ofBijective (homologyMap _ hcomm)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩).symm⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ a
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := main v fun x hx => by rw [hv]; exact hsupp u x hx
    refine homologyMk_eq_zero_iff.2 ⟨restrict id W (v - d w), ?_⟩
    change restrict id W (d (extend id W (restrict id W (v - d w)))) = u
    rw [extend_restrict (pos := id) fun x hx => hw x hx, map_sub, hdd, sub_zero, hv]
    exact restrict_extend u
  · obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ b
    obtain ⟨w, hw⟩ := main v fun x _ => by rw [LinearMap.mem_ker.1 hv]; rfl
    refine ⟨homologyMk _ ⟨restrict id W (v - d w), ?_⟩, ?_⟩
    · change restrict id W (d (extend id W (restrict id W (v - d w)))) = 0
      rw [extend_restrict (pos := id) fun x hx => hw x hx, map_sub, hdd, sub_zero, LinearMap.mem_ker.1 hv,
        map_zero]
    · rw [homologyMap_homologyMk, homologyMk_eq_iff]
      refine ⟨-w, ?_⟩
      change d (-w) = extend id W (restrict id W (v - d w)) - v
      rw [extend_restrict (pos := id) fun x hx => hw x hx, map_neg, sub_sub_cancel_left]

end FloerAnalysis.CubeComplex
