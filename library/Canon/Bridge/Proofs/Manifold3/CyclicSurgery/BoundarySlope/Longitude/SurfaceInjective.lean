/-
The capped surface with free letters in the group of the first piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Injective

/-!
# The capped surface is free over the piece

Let the capped surface of a split stay injective in the first piece with all strands filled, and
let the piece have sections along all its strands.  Then the free product of the group of the
capped surface with one letter for each pair of circles goes injectively into the group of the
piece.  If the capped surface has trivial group, it is enough that the circles of all strands
but one are aspherical and that of the last one is of infinite order with the others filled.

## Main results

* `CyclicSurgery.Split.injective_surfaceLettersHom`: the injection.
* `CyclicSurgery.Split.injective_surfaceLettersHom_of_planar`: the same for a planar surface.
-/

open Set Function FundamentalGroup
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- **The capped surface is free over the piece.**  A homomorphism which is the surface modulo
all circles and takes the letters to the circles is injective, if the capped surface is injective
in the capped piece and there are sections along all strands. -/
theorem injective_surfaceLettersHom {U : Type} [Finite U] {idx : ↥(univ : Set ℕ) → U}
    (hidx : Surjective idx)
    (hmod : ∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num])
    (h : Monoid.Coprod (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hdef : ∀ g, ∃ k ∈ S.circleKernel x₀ univ,
      h (.inl (QuotientGroup.mk g)) = S.surfaceHomOne x₀ (g * k))
    (hlet : ∀ u, h (.inr (.of u)) ∈ (S.circleKernel x₀ univ).map (S.surfaceHomOne x₀))
    (hcirc : ∀ (k : (univ : Set ℕ)) (f : C(Circle, S.surface)),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ c ∈ (S.surfaceHomOne x₀).range,
          S.surfaceHomOne x₀ y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
            S.surfaceHomOne x₀ y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹)
    (hcap : (S.circleKernel (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        univ).comap (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ univ)
    (hsec : HasSections (QuotientGroup.mk' (S.circleKernel
        (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀) univ))
      fun j : Fin S.num => S.pieceLoop x₀ j) :
    Injective h := by
  have hKP := Subgroup.map_le_iff_le_comap.1
    (S.map_circleKernel_le_of_subset (S.surface_subset_side true) x₀ univ)
  let low : Fin S.num → (univ : Set ℕ) := fun j => ⟨2 * j + 1, mem_univ _⟩
  refine hsec.injective_freeLetters (le_antisymm hcap hKP) hdef
    (fun u => ?_) (fun j => idx (low j)) (fun j => ?_) ?_
  · obtain ⟨k, hk, hku⟩ := hlet u
    exact hku ▸ hKP hk
  · obtain ⟨c, -, hc⟩ := hcirc (low j) (S.circleMap (2 * j)) (fun _ => rfl) _
      (S.representsLoop_loop x₀ (2 * j))
    exact ⟨c, hc⟩
  · refine (S.card_pairs_le hidx hmod hpair (subset_univ _) fun k _ =>
      exists_filledCircles_modEq S.num_pos k).trans ?_
    rw [Finset.card_range, Nat.card_fin]

/-- **Letters alone over the piece.**  If the capped surface has trivial group, such a
homomorphism is injective when the circle of one strand `i` has infinite order with the others
filled and the circle of each other is aspherical with any of the others but `i` filled. -/
theorem injective_surfaceLettersHom_of_planar (htop : S.circleKernel x₀ univ = ⊤) {U : Type}
    [Finite U] {idx : ↥(univ : Set ℕ) → U} (hidx : Surjective idx)
    (hmod : ∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num])
    (h : Monoid.Coprod (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hcirc : ∀ (k : (univ : Set ℕ)) (f : C(Circle, S.surface)),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ c ∈ (S.surfaceHomOne x₀).range,
          S.surfaceHomOne x₀ y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
            S.surfaceHomOne x₀ y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹)
    {i : ℕ} (hi : i < S.num)
    (hasph : ∀ L ⊆ (Finset.range S.num).erase i, ∀ j ∈ (Finset.range S.num).erase i, j ∉ L →
      IsAsphericalRelator (QuotientGroup.mk' (S.circleKernel
        (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀) (filledCircles L))
          (S.pieceLoop x₀ j)))
    (hord : ¬ IsOfFinOrder (QuotientGroup.mk' (S.circleKernel
        (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        (filledCircles ((Finset.range S.num).erase i))) (S.pieceLoop x₀ i))) :
    Injective h := by
  classical
  have hsub : Subsingleton (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) := by
    rw [htop]
    exact QuotientGroup.subsingleton_quotient_top
  set L := (Finset.range S.num).erase i
  let ord : Fin L.card → ℕ := fun j => (L.equivFin.symm j : ℕ)
  have hordi : Injective ord := Subtype.val_injective.comp L.equivFin.symm.injective
  have himg : Finset.univ.image ord = L := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun j _ => (L.equivFin.symm j).2) ?_
    rw [Finset.card_image_of_injective _ hordi, Finset.card_fin]
  have hsec : HasSections (QuotientGroup.mk' (S.circleKernel
      (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        (filledCircles (Finset.univ.image ord)))) fun j => S.pieceLoop x₀ (ord j) :=
    S.hasSections_of_forall_filled x₀ hordi fun L' hL' j hj => hasph L' (himg ▸ hL') j (himg ▸ hj)
  rw [himg] at hsec
  let low : ℕ → (univ : Set ℕ) := fun j => ⟨2 * j + 1, mem_univ _⟩
  have hconj : ∀ j, ∃ c, S.pieceLoop x₀ j = c * h (.inr (.of (idx (low j)))) * c⁻¹ ∨
      S.pieceLoop x₀ j = c * (h (.inr (.of (idx (low j)))))⁻¹ * c⁻¹ := fun j => by
    obtain ⟨c, -, hc⟩ := hcirc (low j) (S.circleMap (2 * j)) (fun _ => rfl) _
      (S.representsLoop_loop x₀ (2 * j))
    exact ⟨c, hc⟩
  have hcard : Nat.card U ≤ Nat.card (Fin L.card) + 1 := by
    refine (S.card_pairs_le hidx hmod hpair (subset_univ _) fun k _ =>
      exists_filledCircles_modEq S.num_pos k).trans ?_
    rw [Finset.card_range, Nat.card_fin, Finset.card_erase_of_mem (Finset.mem_range.2 hi),
      Finset.card_range]
    omega
  have hinr : Injective (h.comp Monoid.Coprod.inr) :=
    hsec.injective_freeGroup (fun j => by
        rw [S.circleKernel_filledCircles]
        exact Subgroup.subset_normalClosure ⟨ord j, (L.equivFin.symm j).2, rfl⟩)
      (fun j => idx (low (ord j))) (fun j => hconj _) (idx (low i)) (fun hfin => hord (by
        obtain ⟨c, e | e⟩ := hconj i <;> rw [e, map_mul, map_mul, map_inv]
        · exact (MulAut.conj (QuotientGroup.mk' (S.circleKernel _ (filledCircles L))
            c)).toMonoidHom.isOfFinOrder hfin
        · rw [map_inv]
          exact (MulAut.conj (QuotientGroup.mk' (S.circleKernel _ (filledCircles L))
            c)).toMonoidHom.isOfFinOrder hfin.inv)) hcard
  have hall : ∀ x : Monoid.Coprod (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ)
      (FreeGroup U), x = .inr (Monoid.Coprod.snd x) := fun x =>
    DFunLike.congr_fun (show MonoidHom.id _ = Monoid.Coprod.inr.comp Monoid.Coprod.snd from
      Monoid.Coprod.hom_ext (MonoidHom.ext fun b => by simp [Subsingleton.elim b 1])
        (MonoidHom.ext fun g => by simp)) x
  intro a b hab
  rw [hall a, hall b] at hab ⊢
  exact congrArg _ (hinr hab)

end CyclicSurgery.Split

end
