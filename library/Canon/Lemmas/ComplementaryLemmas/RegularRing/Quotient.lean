import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Regularity of hypersurfaces

For a regular local ring `A` and `f ∈ 𝔪`, `f ≠ 0`, the quotient `A/(f)` is regular if and only if
`f ∉ 𝔪²`; the same for the local rings of a regular ring.
-/

open IsLocalRing

namespace ComplementaryLemmas

/-- The quotient of a regular local ring by an element of `𝔪 ∖ 𝔪²` is regular. -/
theorem isRegularLocalRing_quotient {A : Type*} [CommRing A] [IsRegularLocalRing A] {f : A}
    (hf : f ∈ maximalIdeal A) (hf' : f ∉ maximalIdeal A ^ 2) :
    IsRegularLocalRing (A ⧸ Ideal.span {f}) := by
  have hle : Ideal.span {f} ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 hf
  have : Nontrivial (A ⧸ Ideal.span {f}) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hle)
  have : IsLocalRing (A ⧸ Ideal.span {f}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  set v : CotangentSpace A := (maximalIdeal A).toCotangent ⟨f, hf⟩ with hv
  have hv0 : v ≠ 0 := fun h ↦ hf' (((maximalIdeal A).toCotangent_eq_zero ⟨f, hf⟩).1 h)
  have hli : LinearIndepOn (ResidueField A) id ({v} : Set (CotangentSpace A)) :=
    LinearIndepOn.singleton hv0
  set T := hli.extend (Set.subset_univ _) with hT
  let b := Module.Basis.extend hli
  have hvT : v ∈ T := hli.subset_extend _ rfl
  have hfin : Finite T := b.linearIndependent.finite
  have hcard : T.ncard = Module.finrank (ResidueField A) (CotangentSpace A) := by
    have : Fintype T := Fintype.ofFinite T
    rw [Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  choose l hl using (maximalIdeal A).toCotangent_surjective
  have hspan : Ideal.span (insert f ((fun x ↦ (l x : A)) '' (T \ {v}))) = maximalIdeal A := by
    have h1 : Submodule.span A (insert ⟨f, hf⟩ (l '' (T \ {v}))) = ⊤ := by
      refine CotangentSpace.span_image_eq_top_iff.1 ?_
      rw [Set.image_insert_eq, ← hv, ← Set.image_comp]
      have : (maximalIdeal A).toCotangent ∘ l = id := funext hl
      rw [this, Set.image_id, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvT]
      have := b.span_eq
      rwa [Module.Basis.range_extend] at this
    have := congrArg (Submodule.map (maximalIdeal A).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_insert_eq,
      ← Set.image_comp] at this
    exact this
  have hspan' : Ideal.span (Ideal.Quotient.mk (Ideal.span {f}) ''
      ((fun x ↦ (l x : A)) '' (T \ {v}))) = maximalIdeal (A ⧸ Ideal.span {f}) := by
    have h2 : (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {f})) =
        maximalIdeal (A ⧸ Ideal.span {f}) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have h3 := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {f}))) hspan
    rw [h2, Ideal.map_span, Set.image_insert_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f),
      Ideal.span_insert_zero] at h3
    exact h3
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace A).1 inferInstance
  have hle1 : (maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank + 1 ≤ T.ncard := by
    have hTf : T.Finite := hfin
    have h4 : (T \ {v}).ncard + 1 = T.ncard := Set.ncard_sdiff_singleton_add_one hvT hTf
    rw [← h4, ← hspan']
    refine Nat.add_le_add_right ?_ 1
    have hd : (T \ {v}).Finite := hTf.subset Set.sdiff_subset
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((hd.image _).image _)).trans
      ((Set.ncard_image_le (hd.image _)).trans (Set.ncard_image_le hd))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hdim : ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span {f}) + 1 := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hf
  rw [← hreg, ← hcard] at hdim
  have h5 : ((maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank : WithBot ℕ∞) + 1 ≤
      ringKrullDim (A ⧸ Ideal.span {f}) + 1 := le_trans (by exact_mod_cast hle1) hdim
  exact ENat.WithBot.add_le_add_one_right_iff.1 h5

/-- If the quotient of a Noetherian local ring by a non-zero-divisor `f ∈ 𝔪` is regular, then
`f ∉ 𝔪²`. -/
theorem notMem_sq_of_isRegularLocalRing_quotient {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {f : A} (hf : f ∈ maximalIdeal A) (hf0 : f ∈ nonZeroDivisors A)
    (h : IsRegularLocalRing (A ⧸ Ideal.span {f})) : f ∉ maximalIdeal A ^ 2 := by
  intro hf2
  have hmap : (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {f})) =
      maximalIdeal (A ⧸ Ideal.span {f}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have fg := (maximalIdeal (A ⧸ Ideal.span {f})).fg_of_isNoetherianRing
  set G := (maximalIdeal (A ⧸ Ideal.span {f})).generators with hG
  have hGfin : G.Finite := Submodule.FG.finite_generators fg
  have hle : Ideal.span {f} ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 hf
  have hGm (y : A ⧸ Ideal.span {f}) (hy : y ∈ G) :
      ∃ x ∈ maximalIdeal A, Ideal.Quotient.mk (Ideal.span {f}) x = y := by
    have : y ∈ (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {f})) := by
      rw [hmap, ← (maximalIdeal (A ⧸ Ideal.span {f})).span_generators]
      exact Submodule.subset_span hy
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
  choose! l hl hl' using hGm
  have hspan : Ideal.span (l '' G) = maximalIdeal A := by
    refine le_antisymm (Ideal.span_le.2 (Set.image_subset_iff.2 hl)) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A)
      (maximalIdeal A).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge fun x hx ↦ ?_
    have h1 : Ideal.Quotient.mk (Ideal.span {f}) x ∈
        (Ideal.span (l '' G)).map (Ideal.Quotient.mk (Ideal.span {f})) := by
      have h2 : (Ideal.span (l '' G)).map (Ideal.Quotient.mk (Ideal.span {f})) =
          maximalIdeal (A ⧸ Ideal.span {f}) := by
        rw [Ideal.map_span, ← Set.image_comp]
        refine (congrArg _ ?_).trans (maximalIdeal (A ⧸ Ideal.span {f})).span_generators
        exact (Set.image_congr hl').trans (Set.image_id _)
      rw [h2, ← hmap]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hxy.symm)
    rw [← sub_add_cancel x y, ← hz, add_comm]
    refine Submodule.add_mem_sup hy ?_
    rw [smul_eq_mul, ← pow_two]
    exact Ideal.mul_mem_left _ _ hf2
  have h1 : (maximalIdeal A).spanFinrank ≤ (maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank := by
    rw [← hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hGfin.image _)).trans
      ((Set.ncard_image_le hGfin).trans (Submodule.FG.generators_ncard fg).le)
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hf0
  have h3 := ringKrullDim_le_spanFinrank_maximalIdeal A
  have h4 := (isRegularLocalRing_iff _).1 h
  rw [← h4] at h2
  have h5 : (((maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) ≤
      ((maximalIdeal A).spanFinrank : ℕ) := by
    push_cast
    exact h2.trans h3
  have h6 := Nat.cast_le.1 h5
  omega

/-- The local ring of `P/(F)` at a prime is the quotient of the local ring of `P` at its
preimage by `F`. -/
noncomputable def localizationQuotientEquiv {P : Type*} [CommRing P] (F : P)
    (q : Ideal (P ⧸ Ideal.span {F})) [q.IsPrime] :
    (Localization.AtPrime (q.comap (Ideal.Quotient.mk (Ideal.span {F}))) ⧸
      Ideal.span {algebraMap P (Localization.AtPrime
        (q.comap (Ideal.Quotient.mk (Ideal.span {F})))) F}) ≃+* Localization.AtPrime q :=
  let q' := q.comap (Ideal.Quotient.mk (Ideal.span {F}))
  have h2 : Algebra.algebraMapSubmonoid (P ⧸ Ideal.span {F}) q'.primeCompl = q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨y, hx, rfl⟩
  have h3 : IsLocalization q.primeCompl (Localization.AtPrime q' ⧸
      (Ideal.span {F}).map (algebraMap P (Localization.AtPrime q'))) := by
    rw [← h2]; infer_instance
  have h4 : (Ideal.span {F}).map (algebraMap P (Localization.AtPrime q')) =
      Ideal.span {algebraMap P (Localization.AtPrime q') F} := by
    rw [Ideal.map_span, Set.image_singleton]
  (Ideal.quotEquivOfEq h4.symm).trans (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q' ⧸ (Ideal.span {F}).map (algebraMap P (Localization.AtPrime q')))
    (Localization.AtPrime q)).toRingEquiv

/-- `P/(F)` is regular if `P` is and `F ∉ 𝔪²` in the local ring at each prime that contains `F`. -/
theorem isRegularRing_quotient {P : Type*} [CommRing P] [IsRegularRing P] (F : P)
    (h : ∀ (q : Ideal P) [q.IsPrime], F ∈ q →
      algebraMap P (Localization.AtPrime q) F ∉ maximalIdeal (Localization.AtPrime q) ^ 2) :
    IsRegularRing (P ⧸ Ideal.span {F}) := by
  rw [isRegularRing_iff]
  intro q hq
  have hF : F ∈ q.comap (Ideal.Quotient.mk (Ideal.span {F})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self F)]
    exact q.zero_mem
  have h1 := isRegularLocalRing_quotient
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime
      (q.comap (Ideal.Quotient.mk (Ideal.span {F})))) _ F).2 hF) (h _ hF)
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv F q)

/-- If `P/(f)` is a regular ring, `f` a non-zero-divisor of the Noetherian domain `P`, then
`f ∉ 𝔪²` in the local ring at each prime that contains `f`. -/
theorem notMem_sq_of_isRegularRing_quotient {P : Type*} [CommRing P] [IsDomain P]
    [IsNoetherianRing P] {f : P} (hf0 : f ≠ 0) [IsRegularRing (P ⧸ Ideal.span {f})]
    (q : Ideal P) [q.IsPrime] (hf : f ∈ q) :
    algebraMap P (Localization.AtPrime q) f ∉ maximalIdeal (Localization.AtPrime q) ^ 2 := by
  have hle : Ideal.span {f} ≤ q := (Ideal.span_singleton_le_iff_mem _).2 hf
  have hq : (q.map (Ideal.Quotient.mk (Ideal.span {f}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hcomap : (q.map (Ideal.Quotient.mk (Ideal.span {f}))).comap
      (Ideal.Quotient.mk (Ideal.span {f})) = q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hle]
  obtain ⟨r, hr, rfl⟩ : ∃ r : Ideal (P ⧸ Ideal.span {f}), r.IsPrime ∧
      r.comap (Ideal.Quotient.mk (Ideal.span {f})) = q := ⟨_, hq, hcomap⟩
  have hf' : algebraMap P (Localization.AtPrime (r.comap (Ideal.Quotient.mk (Ideal.span {f})))) f ∈
      maximalIdeal _ := (IsLocalization.AtPrime.to_map_mem_maximal_iff _
    (r.comap (Ideal.Quotient.mk (Ideal.span {f}))) f).2 hf
  refine notMem_sq_of_isRegularLocalRing_quotient hf' ?_
    (IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv f r).symm)
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _
    (IsLocalization.injective _
      (r.comap (Ideal.Quotient.mk (Ideal.span {f}))).primeCompl_le_nonZeroDivisors)).2 hf0)

end ComplementaryLemmas
