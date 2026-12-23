/-
Tests for the braiding of relative cobordisms.
-/
import Canon.FurtherTheory.CobordismBraiding
import Canon.FurtherTheory.CobordismBraiding.Witnesses.Arcs
import Canon.Lemmas.FurtherTheory.HandleSlide.Braided

/-!
# Tests for the braiding of relative cobordisms

Every two surfaces have one braiding.  It is natural and satisfies the hexagon identities, so that
relative cobordisms form a braided monoidal category, which is not symmetric.  Arcs over the handles
show which of them pass in front.
-/

noncomputable section

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions
open scoped unitInterval

namespace FurtherTheory.CobordismBraidingSanity

open RelativeCobordismCat

/-- Handles that change places among each other give the same surface. -/
theorem movedSurface_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    movedSurface (fun i => (((π i : ℕ) : ℝ) - (i : ℕ), 0)) = standardSurface n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : ∀ i q, coreDistSq n i (q - handleVector n (((π i : ℕ) : ℝ) - (i : ℕ), 0)) =
      coreDistSq n (π i) q := fun i q => by
    have e : handleCoord n i (q - handleVector n (((π i : ℕ) : ℝ) - (i : ℕ), 0)) =
        handleCoord n (π i) q := by
      simp only [handleCoord, handleVector, PiLp.sub_apply]
      simp
      field_simp
      ring
    rw [coreDistSq, coreDistSq, e]
    simp [handleVector]
  ext q
  simp only [movedSurface, standardSurface, Set.mem_ofPred_eq, h]
  rw [← π.surjective.forall (p := fun i => (1 / 12) ^ 2 ≤ coreDistSq n i q),
    ← π.surjective.exists (p := fun i => coreDistSq n i q = (1 / 12) ^ 2)]

/-- The crossing begins at the bottom with the standard surface. -/
theorem mem_handleCrossing_bottom (s t : ℕ) (q : Space) :
    (q, -1) ∈ handleCrossing s t ↔ q ∈ standardSurface (s + t) := by
  have h : (fun i => exchangePath s t i 0) =
      fun i => ((((Equiv.refl (Fin (s + t))) i : ℕ) : ℝ) - (i : ℕ), (0 : ℝ)) := by
    funext i
    simp [exchangePath, partTime]
  rw [← movedSurface_perm (Equiv.refl _), ← h]
  refine ⟨fun ⟨τ, hτ, hq⟩ => ?_, fun hq => ⟨0, by simp, hq⟩⟩
  have hτ : (-1 : ℝ) = 2 * τ - 1 := hτ
  rwa [show τ = 0 from Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)] at hq

/-- It ends at the top with the two rows of handles in the other order. -/
theorem mem_handleCrossing_top (s t : ℕ) (q : Space) :
    (q, 1) ∈ handleCrossing s t ↔ q ∈ standardSurface (t + s) := by
  have h : (fun i => exchangePath s t i 1) = fun i =>
      ((((finAddFlip.trans (finCongr (Nat.add_comm t s))) i : ℕ) : ℝ) - (i : ℕ), (0 : ℝ)) := by
    funext i
    have h3 : ∀ k : ℕ, k ≤ 2 → partTime k 1 = 1 := fun k hk => by
      have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
      rw [partTime, Set.Icc.coe_one, min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [exchangePath, h3 0 (by norm_num), h3 1 (by norm_num), h3 2 le_rfl]
    obtain ⟨i, hi⟩ := i
    split_ifs with hs
    · simp [finAddFlip_apply_mk_left hs]
    · simp [finAddFlip_apply_mk_right (not_lt.1 hs) hi, Nat.cast_sub (not_lt.1 hs)]
  rw [Nat.add_comm t s, ← movedSurface_perm, ← h]
  refine ⟨fun ⟨τ, hτ, hq⟩ => ?_, fun hq => ⟨1, by norm_num, hq⟩⟩
  have hτ : (1 : ℝ) = 2 * τ - 1 := hτ
  rwa [show τ = 1 from Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)] at hq

/-- Before they pass each other, the handle of the first punctured torus has moved forwards. -/
theorem mem_handleCrossing_third :
    (!₂[-(1 / 3), -(1 / 2), 1 / 3], -(1 / 3)) ∈ handleCrossing 1 1 := by
  refine ⟨⟨1 / 3, by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, Or.inr ⟨0, ?_⟩⟩
  · norm_num [abs_le]
  · norm_num [abs_le]
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 3)
  · simp [coreDistSq, handleCoord, handleVector, exchangePath, partTime]
    norm_num

/-- Half way the handle of the first punctured torus is in the middle, in front of the other one. -/
theorem mem_handleCrossing_half : (!₂[0, -(1 / 2), 1 / 3], 0) ∈ handleCrossing 1 1 := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, Or.inr ⟨0, ?_⟩⟩
  · norm_num
  · norm_num [abs_le]
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 3)
  · simp [coreDistSq, handleCoord, handleVector, exchangePath, partTime]
    norm_num

/-- **Every two surfaces have one braiding.** -/
theorem existsUnique_isCobordismBraiding (s t : ℕ) : ∃! c, IsCobordismBraiding s t c := by
  obtain ⟨β, hβ⟩ := exists_isHandleExchange (of s) (of t)
  refine ⟨β.hom, isCobordismBraiding_iff.2 hβ, fun c hc => ?_⟩
  obtain ⟨d, hd, rfl⟩ := isCobordismBraiding_iff.1 hc
  obtain ⟨d', hd', h⟩ := hβ
  exact (congrArg (· ≫ eqToHom _) (hd.unique (show 0 + s + t ≤ s + t by omega) hd')).trans h

/-- **The handle of the first punctured torus passes in front of the other one**: it moves forwards,
and half way up it is in the middle, in front. -/
theorem exists_isCobordismBraiding_front :
    ∃ (N : Cobordism 2 2) (H : N.carrier ≃ₜ handleCrossing 1 1),
      IsCobordismBraiding 1 1 (CobordismClass.mk N) ∧
        (∃ x, (H x : Space × ℝ) = (!₂[-(1 / 3), -(1 / 2), 1 / 3], -(1 / 3))) ∧
          ∃ x, (H x : Space × ℝ) = (!₂[0, -(1 / 2), 1 / 3], 0) := by
  obtain ⟨_, ⟨N, H, hb, ht, hs, -⟩, -⟩ := existsUnique_isCobordismBraiding 1 1
  exact ⟨N, H, ⟨N, H, hb, ht, hs, rfl⟩,
    ⟨H.symm ⟨_, mem_handleCrossing_third⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩,
    ⟨H.symm ⟨_, mem_handleCrossing_half⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩⟩

/-- **Relative cobordisms form a braided monoidal category**: the braiding is natural and satisfies
the hexagon identities. -/
theorem exists_braidedCategory_forall : ∃ _ : BraidedCategory RelativeCobordismCat,
    ∀ s t : ℕ, IsCobordismBraiding s t (β_ (of s) (of t)).hom := by
  obtain ⟨_, h⟩ := exists_braidedCategory
  exact ⟨_, fun s t => isCobordismBraiding_iff.2 (h (of s) (of t))⟩

/-- The braiding with the disc is trivial. -/
theorem isCobordismBraiding_zero (t : ℕ) :
    IsCobordismBraiding 0 t ((λ_ (of t)).hom ≫ (ρ_ (of t)).inv) := by
  obtain ⟨_, h⟩ := exists_braidedCategory_forall
  exact (congrArg (IsCobordismBraiding 0 t) (braiding_tensorUnit_left (of t))).mp (h 0 t)

/-- **The braiding is no symmetry**: a punctured torus that passes in front of another one and comes
back behind it has changed the identity cobordism. -/
theorem isCobordismBraiding_comp_self_ne {c : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (h : IsCobordismBraiding 1 1 c) : c ≫ c ≠ 𝟙 _ :=
  (isCobordismBraiding_iff.1 h).comp_self_ne

/-- **The handles of the first surface pass in front of those of the second**: an arc over a handle
can follow the handle through the braiding, with its ends on the front face if the handle belongs to
the first surface, and on the back face if it belongs to the second. -/
theorem carriesArc {s t : ℕ} {c : of s ⊗ of t ⟶ of t ⊗ of s} (h : IsCobordismBraiding s t c)
    {N : Cobordism (t + s) (s + t)} (hN : CobordismClass.mk N = c) {i : Fin (s + t)} {ε : ℤˣ}
    (hi : (i : ℕ) < s ↔ ε = -1) :
    CarriesArc N ε (handleArc i ε) (handleArc (finAddFlip i) ε) :=
  h.carriesArc hN hi

/-- With its ends on the back face, an arc over the handle of the first punctured torus cannot
follow it: the second handle is in the way. -/
theorem carriesArc_iff {c : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1} (h : IsCobordismBraiding 1 1 c)
    {N : Cobordism 2 2} (hN : CobordismClass.mk N = c) (ε : ℤˣ) :
    CarriesArc N ε (handleArc 0 ε) (handleArc 1 ε) ↔ ε = -1 :=
  h.carriesArc_iff hN

end FurtherTheory.CobordismBraidingSanity

end
