import Canon.RepresentationTheory.Modular.Block
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Defect groups are `p`-groups

Let `R` be a commutative ring in which every natural number prime to `p` is a unit, for example a
local ring whose residue field has characteristic `p`. Then the vertices of the representations of
a finite group over `R` are `p`-groups, and so are the defect groups of its blocks.
-/

noncomputable section

open MonoidAlgebra

namespace ComplementaryLemmas.ModularBlock

variable {G R : Type*} [Group G] [Finite G] [CommRing R]

section Vertex

variable {M : Type*} [AddCommGroup M] [Module R M] {ρ : Representation R G M}

/-- A representation that is projective relative to `H` is so relative to every subgroup of `H`
whose index in `H` is invertible. -/
theorem isRelativelyProjective_of_isUnit {P H : Subgroup G} (hPH : P ≤ H)
    (hu : IsUnit (P.relIndex H : R)) (h : ρ.IsRelativelyProjective H) :
    ρ.IsRelativelyProjective P := by
  obtain ⟨φ, hφ, h1⟩ := h
  obtain ⟨c, hc⟩ := hu
  have := Fintype.ofFinite (G ⧸ P)
  have := Fintype.ofFinite (G ⧸ H)
  have := Fintype.ofFinite (H ⧸ P.subgroupOf H)
  let F : G ⧸ H → Module.End R M := Quotient.lift (fun g => ρ g ∘ₗ φ ∘ₗ ρ g⁻¹) fun a b hab => by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ H, b = a * s :=
      ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, (mul_inv_cancel_left a b).symm⟩
    show ρ a * (φ * ρ a⁻¹) = ρ (a * s) * (φ * ρ (a * s)⁻¹)
    have h2 : ρ s * φ = φ * ρ s := hφ s hs
    rw [map_mul, mul_assoc, ← mul_assoc (ρ s), h2, mul_assoc φ, ← map_mul, mul_inv_rev,
      mul_inv_cancel_left]
  have hF (g : G) : F g = ρ g ∘ₗ φ ∘ₗ ρ g⁻¹ := rfl
  refine ⟨(↑c⁻¹ : R) • φ, fun g hg => ?_, ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, hφ g (hPH hg)]
  · rw [finsum_eq_sum_of_fintype] at h1 ⊢
    have h2 (q : G ⧸ P) : ρ q.out ∘ₗ ((↑c⁻¹ : R) • φ) ∘ₗ ρ q.out⁻¹ =
        (↑c⁻¹ : R) • F (Subgroup.quotientEquivProdOfLE hPH q).1 := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, ← hF]
      congr 2
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    simp only [h2]
    rw [Fintype.sum_equiv (Subgroup.quotientEquivProdOfLE hPH) _ (fun x => (↑c⁻¹ : R) • F x.1)
      fun _ => rfl, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
    have h3 : Fintype.card (H ⧸ P.subgroupOf H) = P.relIndex H := by
      rw [Fintype.card_eq_nat_card]
      rfl
    rw [h3, ← Nat.cast_smul_eq_nsmul R, ← hc, smul_smul, Units.mul_inv, one_smul, ← h1]
    exact Finset.sum_congr rfl fun q _ => (congrArg F (QuotientGroup.out_eq' q)).symm

/-- **Vertices are `p`-groups.** -/
theorem isPGroup_of_isVertex (p : ℕ) [Fact p.Prime] (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R))
    {Q : Subgroup G} (hQ : ρ.IsVertex Q) : IsPGroup p Q := by
  let P : Sylow p Q := default
  have hP : (P : Subgroup Q).map Q.subtype ≤ Q := Subgroup.map_subtype_le _
  have h : ((P : Subgroup Q).map Q.subtype).relIndex Q = (P : Subgroup Q).index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective Q.subtype_injective]
  have h1 := hQ.2 _ hP (isRelativelyProjective_of_isUnit hP (hR _ ?_) hQ.1)
  · rw [← h1]
    exact P.isPGroup'.map _
  · rw [h]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2 P.not_dvd_index).symm

end Vertex

/-- **Defect groups are `p`-groups.** -/
theorem isPGroup_of_isDefectGroup (p : ℕ) [Fact p.Prime]
    (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R)) {e : MonoidAlgebra R G} {he : IsBlockIdempotent e}
    {D : Subgroup G} (hD : IsDefectGroup he D) : IsPGroup p D :=
  (isPGroup_of_isVertex p hR hD).of_equiv (D.equivMapOfInjective
    ((MonoidHom.id G).prod (MonoidHom.id G)) fun _ _ h => congrArg Prod.fst h).symm

/-- The same for a local ring whose residue field has characteristic `p`. -/
theorem isPGroup_of_isLocalRing [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] {e : MonoidAlgebra R G} {he : IsBlockIdempotent e}
    {D : Subgroup G} (hD : IsDefectGroup he D) : IsPGroup p D :=
  isPGroup_of_isDefectGroup p (fun n hn => by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne,
      CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.1 hn.symm)) hD

end ComplementaryLemmas.ModularBlock
