import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CocharacterTorus
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Constituents
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Transport
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.WholeGroup

/-!
# The unipotent characters of centralisers

Let `s` be an element of the finite group `G^F` of a reductive group `G` with a Frobenius
endomorphism `F`, and let `C` be its centraliser in `G`.

* `centralizerUnipotentCharacters_of_eq_top`: if `s` is central, for instance `s = 1`, then the
  unipotent characters of `C^F` are those of `G^F`.
* `centralizerUnipotentCharacters_of_comm`: if `C` is commutative, then the trivial character is the
  only unipotent character of `C^F`.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] (φ : H →ₐc[k] H)
  (s : (pointsEnd φ k).eqLocus (MonoidHom.id _))

section Central

variable (hs : Subgroup.centralizer {(s : Points k H k)} = ⊤)

include hs in
/-- The inclusion of the centraliser of a central element. -/
theorem isLangInclusion_centralizer :
    IsLangInclusion ((pointsEnd φ k).centralizerRestrict s) (pointsEnd φ k)
      (Subgroup.centralizer {(s : Points k H k)}).subtype where
  injective := Subtype.val_injective
  map_apply _ := rfl
  mem_range y _ := ⟨⟨y, hs ▸ Subgroup.mem_top y⟩, rfl⟩

variable (K : Type u) [Field K]
  [Finite (((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _))]
  [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))]

/-- The functions induced from the tori of the centraliser of a central element. -/
theorem centralizerInduction_of_eq_top (T : FrobeniusTorus φ) : centralizerInduction φ s K T =
    (T.induction K fun _ ↦ 1) ∘ (isLangInclusion_centralizer φ s hs).fixedEquiv := by
  funext g
  have h := (isLangInclusion_centralizer φ s hs).deligneLusztigInduction_eq
    (T.radical.subgroupOf (Subgroup.centralizer {(s : Points k H k)})) T.torus K (fun _ ↦ 1) g
  rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (le_top.trans hs.ge)] at h
  exact h.symm

/-- The unipotent characters of the centraliser of a central element. -/
theorem centralizerUnipotentCharacters_of_eq_top [Infinite k] :
    centralizerUnipotentCharacters φ s K =
      (· ∘ (isLangInclusion_centralizer φ s hs).fixedEquiv) ''
        DeligneLusztigDatum.unipotentCharacters φ K := by
  have hT (T : FrobeniusTorus φ) : (s : Points k H k) ∈ T.torus :=
    mem_dynamicLevi_of_forall _ fun a _ ↦
      Subgroup.mem_centralizer_singleton_iff.1 (hs.ge (Subgroup.mem_top a))
  ext χ
  constructor
  · rintro ⟨T, -, h⟩
    rw [centralizerInduction_of_eq_top φ s hs, irreducibleConstituents_comp] at h
    obtain ⟨χ, h, rfl⟩ := h
    exact ⟨χ, ⟨T, h⟩, rfl⟩
  · rintro ⟨χ, ⟨T, h⟩, rfl⟩
    refine ⟨T, hT T, ?_⟩
    rw [centralizerInduction_of_eq_top φ s hs, irreducibleConstituents_comp]
    exact ⟨χ, h, rfl⟩

end Central

section Regular

variable (hs : ∀ a ∈ Subgroup.centralizer {(s : Points k H k)},
    ∀ b ∈ Subgroup.centralizer {(s : Points k H k)}, a * b = b * a)
  (K : Type u) [Field K]
  [Finite (((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _))] [Infinite k]

include hs

/-- The function induced from the torus that is the centraliser of `s`. -/
theorem centralizerInduction_of_comm [CharZero K] (T : FrobeniusTorus φ)
    (hT : (s : Points k H k) ∈ T.torus) : centralizerInduction φ s K T = fun _ ↦ 1 := by
  have h1 := T.torus_eq_centralizer hT hs
  have h2 : T.torus.subgroupOf (Subgroup.centralizer {(s : Points k H k)}) = ⊤ :=
    Subgroup.subgroupOf_eq_top.2 h1.ge
  have h3 : T.radical.subgroupOf (Subgroup.centralizer {(s : Points k H k)}) = ⊥ := by
    refine Subgroup.subgroupOf_eq_bot.2 (disjoint_iff.2 ?_)
    rw [← h1]
    exact dynamicRadical_inf_dynamicLevi T.cocharacter
  funext g
  rw [centralizerInduction, h2, h3]
  exact deligneLusztigInduction_bot_top _ (fun _ _ ↦ rfl) g

/-- The unipotent characters of a commutative centraliser. -/
theorem centralizerUnipotentCharacters_of_comm [IsAlgClosed K] [CharZero K] (T : FrobeniusTorus φ)
    (hT : (s : Points k H k) ∈ T.torus) :
    centralizerUnipotentCharacters φ s K = {fun _ ↦ 1} := by
  have h1 := irreducibleConstituents_character (Representation.trivial K
    (((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _)) K)
  rw [character_trivial] at h1
  rw [← h1]
  ext χ
  constructor
  · rintro ⟨T', hT', h⟩
    rwa [centralizerInduction_of_comm φ s hs K T' hT'] at h
  · intro h
    exact ⟨T, hT, by rwa [centralizerInduction_of_comm φ s hs K T hT]⟩

end Regular

end ComplementaryLemmas
