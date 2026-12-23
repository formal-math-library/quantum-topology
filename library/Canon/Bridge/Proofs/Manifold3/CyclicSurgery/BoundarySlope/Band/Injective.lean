/-
The group of a band side goes injectively into the group of its piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.BandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.FreeLetters

/-!
# The band side is free over its tube

Let the surface tubed along the strand `i` stay injective in the first piece with all other
strands filled, and let the piece have sections along these strands.  Then the free product of
the group of the capped tubed surface with one letter for each pair of the other circles goes
injectively into the group of the piece: the letters correspond to the strands, as sections give
their circles any values, and the kernel of forgetting the letters is free.

## Main results

* `CyclicSurgery.Split.circleKernel_otherCircles`: the other circles are those of other strands.
* `CyclicSurgery.Split.card_pairs_le`: no more pairs of circles than strands.
* `CyclicSurgery.Split.injective_bandHom`: the injection.
-/

open Set Function FundamentalGroup
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The circles left by the tube along a strand are, up to the period, those of the other
strands of the first piece. -/
theorem filledCircles_erase_subset {i : ℕ} (hi : i < S.num) :
    filledCircles ((Finset.range S.num).erase i) ⊆ S.otherCircles (2 * i + 1) := by
  rintro k ⟨m, hm, hk⟩
  obtain ⟨hmi, hm⟩ := Finset.mem_erase.1 hm
  have hm' := Finset.mem_range.1 hm
  obtain ⟨p, hp, rfl⟩ : ∃ p, (p = 1 ∨ p = 2) ∧ k = 2 * m + p := by
    rcases hk with rfl | rfl
    exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
  exact ⟨fun h => hmi ((filledCircles_modEq hm' hi hp (.inl rfl)).1 h).1,
    fun h => hmi ((filledCircles_modEq hm' hi hp (.inr rfl)).1 h).1⟩

/-- Each circle left by the tube is congruent to an end of another strand. -/
theorem exists_filledCircles_erase_modEq {i k : ℕ} (hk : k ∈ S.otherCircles (2 * i + 1)) :
    ∃ k' ∈ filledCircles ((Finset.range S.num).erase i), k ≡ k' [MOD 2 * S.num] := by
  obtain ⟨k', ⟨m, hm, hk'⟩, h⟩ := exists_filledCircles_modEq S.num_pos k
  refine ⟨k', ⟨m, Finset.mem_erase.2 ⟨?_, hm⟩, hk'⟩, h⟩
  rintro rfl
  rcases hk' with rfl | rfl
  exacts [hk.1 h, hk.2 h]

/-- Capping the other circles is filling the other strands. -/
theorem circleKernel_otherCircles {A : Set M} (x : A) {i : ℕ} (hi : i < S.num) :
    S.circleKernel x (S.otherCircles (2 * i + 1)) =
      S.circleKernel x (filledCircles ((Finset.range S.num).erase i)) :=
  le_antisymm
    (S.circleKernel_le_of_modEq x fun _ hk => S.exists_filledCircles_erase_modEq hk)
    (S.circleKernel_mono x (S.filledCircles_erase_subset hi))

/-- There are no more pairs of circles than strands whose ends are, up to the period, all of
these circles. -/
theorem card_pairs_le {C : Set ℕ} {U : Type} [Finite U] {idx : C → U} (hidx : Surjective idx)
    (hmod : ∀ k k' : C, (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num]) {L : Finset ℕ}
    (hsub : filledCircles L ⊆ C)
    (hcov : ∀ k ∈ C, ∃ k' ∈ filledCircles L, k ≡ k' [MOD 2 * S.num]) : Nat.card U ≤ L.card := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let q : L × Fin 2 → C := fun x => ⟨2 * x.1.1 + 1 + x.2, hsub ⟨x.1.1, x.1.2, by omega⟩⟩
  have hq : ∀ k : C, ∃ x, (k : ℕ) ≡ q x [MOD 2 * S.num] := fun k => by
    obtain ⟨k', ⟨m, hm, hk'⟩, hkk⟩ := hcov k k.2
    rcases hk' with rfl | rfl
    exacts [⟨(⟨m, hm⟩, 0), hkk⟩, ⟨(⟨m, hm⟩, 1), hkk⟩]
  have htwo : ∀ u, ∃ x x', x ≠ x' ∧ idx (q x) = u ∧ idx (q x') = u := fun u => by
    obtain ⟨k, rfl⟩ := hidx u
    obtain ⟨k', hk', hne⟩ := hpair k
    obtain ⟨x, hx⟩ := hq k
    obtain ⟨x', hx'⟩ := hq k'
    exact ⟨x, x', fun e => hne (hx'.trans (e ▸ hx.symm)), (hmod _ _ hx).symm,
      (hmod _ _ hx').symm.trans hk'⟩
  choose x x' hxne hx hx' using htwo
  have hle : Fintype.card (U × Fin 2) ≤ Fintype.card (L × Fin 2) :=
    Fintype.card_le_of_injective (fun v : U × Fin 2 => ![x v.1, x' v.1] v.2) <| by
      have hidx' : ∀ u (a : Fin 2), idx (q (![x u, x' u] a)) = u := fun u a => by
        fin_cases a
        exacts [hx u, hx' u]
      rintro ⟨u, a⟩ ⟨u', a'⟩ he
      obtain rfl : u = u' :=
        (hidx' u a).symm.trans ((congrArg (fun w => idx (q w)) he).trans (hidx' u' a'))
      fin_cases a <;> fin_cases a'
      exacts [rfl, absurd he (hxne u), absurd he (hxne u).symm, rfl]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hle
  rw [Nat.card_eq_fintype_card]
  omega

variable [PathConnectedSpace S.surface] (x₀ : S.surface)

/-- **The band side is free over its tube.**  A homomorphism as `exists_bandHom` gives it is
injective, if the tubed surface is injective with the other strands filled and there are sections
along these. -/
theorem injective_bandHom {i : ℕ} (hi : i < S.num) {U : Type} [Finite U]
    (idx : S.otherCircles (2 * i + 1) → U) (hidx : Surjective idx)
    (hmod : ∀ k k' : S.otherCircles (2 * i + 1), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num])
    (h : Monoid.Coprod (FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀) ⧸
        S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1))) (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hdef : ∀ g, ∃ k ∈ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1)),
      h (.inl (QuotientGroup.mk g)) = S.tubedHomOne x₀ i (g * k))
    (hlet : ∀ u, h (.inr (.of u)) ∈ (S.circleKernel (S.intoTubed (2 * i + 1) x₀)
      (S.otherCircles (2 * i + 1))).map (S.tubedHomOne x₀ i))
    (hcirc : ∀ (k : S.otherCircles (2 * i + 1)) (f : C(Circle, S.tubedAt (2 * i + 1))),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ c ∈ (S.tubedHomOne x₀ i).range,
          S.tubedHomOne x₀ i y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
            S.tubedHomOne x₀ i y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹)
    (hband : (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles ((Finset.range S.num).erase i)))
    {n : ℕ} {ord : Fin n → ℕ}
    (himg : Finset.univ.image ord = (Finset.range S.num).erase i)
    (hsec : HasSections (QuotientGroup.mk' (S.circleKernel
        (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        (filledCircles (Finset.univ.image ord)))) fun j => S.pieceLoop x₀ (ord j)) :
    Injective h := by
  classical
  rw [himg] at hsec
  have hK := S.circleKernel_otherCircles (S.intoTubed (2 * i + 1) x₀) hi
  have hsub := S.filledCircles_erase_subset hi
  have hKP : S.circleKernel (S.intoTubed (2 * i + 1) x₀) (S.otherCircles (2 * i + 1)) ≤
      (S.circleKernel (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) :=
    hK.le.trans (Subgroup.map_le_iff_le_comap.1
      (S.map_circleKernel_le_of_subset (S.tubedAt_subset_pieceOne i) _ _))
  have hL : ∀ j, ord j ∈ (Finset.range S.num).erase i := fun j =>
    himg ▸ Finset.mem_image_of_mem ord (Finset.mem_univ j)
  -- the lower end of each other strand
  let low : Fin n → S.otherCircles (2 * i + 1) := fun j =>
    ⟨2 * ord j + 1, hsub ⟨ord j, hL j, .inl rfl⟩⟩
  refine hsec.injective_freeLetters (le_antisymm (hband.trans hK.ge) hKP) hdef
    (fun u => ?_) (fun j => idx (low j)) (fun j => ?_) ?_
  · obtain ⟨k, hk, hku⟩ := hlet u
    exact hku ▸ hKP hk
  · obtain ⟨c, -, hc⟩ := hcirc (low j)
      ((S.intoTubed (2 * i + 1)).comp (S.circleMap (2 * ord j))) (fun _ => rfl) _
      ((S.representsLoop_loop x₀ (2 * ord j)).map (S.intoTubed (2 * i + 1)))
    have heq : S.tubedHomOne x₀ i (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀
        (S.loop x₀ (2 * ord j))) = S.pieceLoop x₀ (ord j) :=
      DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) (S.loop x₀ (2 * ord j))
    exact ⟨c, heq ▸ hc⟩
  · refine (S.card_pairs_le hidx hmod hpair hsub fun k hk =>
      S.exists_filledCircles_erase_modEq hk).trans ?_
    rw [← himg, Nat.card_fin]
    exact Finset.card_image_le.trans (by simp)

end CyclicSurgery.Split

end
