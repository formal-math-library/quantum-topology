/-
The six curves of a standard system as the cores of plumbed bands.
-/
import Canon.Bridge.Proofs.DAHA.GenusTwo.HexagonIncidence
import Canon.Bridge.Proofs.Skein.GenusTwo.Generation
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Bridge.Proofs.Surface.GenusTwo.PlumbedBands
import Canon.Bridge.Proofs.Surface.GenusTwo.Plumbing
import Canon.Lemmas.DAHA.GenusTwo.HexagonTwist
import Canon.Surface.PositiveDehnTwist

/-!
# The hexagon of curves and its twists

Five of the twists about the curves of a standard system generate the mapping class group. On a
model surface the six curves can be pushed to the cores of plumbed bands in the cyclic order in
which neighbours cross, and the twist classes of the squeezed bands are the inverse positive
twists.

## Main results

* `GenusTwoDAHA.IsStandardLoopSystem.closure_positiveTwists_eq_top`: generation.
* `GenusTwoDAHA.IsStandardLoopSystem.exists_plumbed_twists`: the plumbed model of the six twists.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace GenusTwoDAHA

namespace IsStandardLoopSystem

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S}

variable {t : Loop → Surface.Mod Sg.orientation (∅ : Set S)}

/-- The twists about five of the curves generate the mapping class group. -/
theorem closure_positiveTwists_eq_top (hC : IsStandardLoopSystem Sg C)
    (ht : ∀ l, Surface.IsPositiveDehnTwist Sg.orientation ∅ (C l) (t l)) :
    Subgroup.closure {t (.A 0), t (.B 2), t (.A 1), t (.B 0), t (.A 2)} = ⊤ := by
  rw [eq_top_iff, ← Surface.DehnLickorish.closure_twists_eq_top Sg (by norm_num)
    (hC.isHumphriesSystem hC.isConnected_compl_B)
    (τ := fun i => (t ([Loop.A 2, .A 0, .B 2, .A 1, .B 0].getD i (.A 0)))⁻¹) fun i _ => ht _]
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, rfl⟩
  refine inv_mem (Subgroup.subset_closure ?_)
  rw [show Surface.humphriesIndices 2 = {0, 1, 2, 3, 4} by decide] at hi
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The hexagon of twists on a model.**  There are a model surface, bands plumbed along six
curves, the second to the fifth forming a chain, and an isomorphism of mapping class groups
carrying the inverse of each positive twist to the twist class of the squeezed band at its
place. -/
theorem exists_plumbed_twists (hC : IsStandardLoopSystem Sg C)
    (ht : ∀ l, Surface.IsPositiveDehnTwist Sg.orientation ∅ (C l) (t l)) :
    ∃ (T : Canon.ClosedOrientedManifold 2)
      (e : Surface.Mod Sg.orientation (∅ : Set S) ≃* Canon.MappingClassGroup T.orientation ∅)
      (b : ℕ → ℝ × ℝ → T.carrier) (u : ℕ → ℝ) (ε : ℝ)
      (c : ℕ → Canon.SimpleClosedCurve (𝓡 2) T.carrier) (H : Surface.GenusTwo.IsPlumbed b u ε 5),
      Surface.IsOfType T.carrier 2 0 0 ∧ Canon.IsTransverseChain c 4 ∧
      (∀ i ≤ 5, range (fun x => b i (x, 0)) = (c i).range) ∧
      ∀ (i : ℕ) (hi : i ≤ 5), (e (t (hexLoop (i : ZMod 6))))⁻¹ =
        Canon.Band.twistClass T.orientation (H.isAnnularBand hi) 1 := by
  obtain ⟨T, Φ, hΦ, -⟩ := Sg.exists_model_other
  have hT : Surface.IsOfType T.carrier 2 0 0 := Sg.isOfType.of_homeomorph Φ.toHomeomorph
  choose γ hγ using fun i : ZMod 6 =>
    ((hC.isSmoothLoop (hexLoop i)).image_diffeomorph Φ).exists_simpleClosedCurve
  choose f hf hfpos hfcore hfcls using fun l =>
    Surface.exists_twistClass_of_isDehnTwist Φ hΦ (ht l)
  obtain ⟨c', hiso, hmeet, hdis⟩ := Surface.Transversality.exists_isTransverse_system T.orientation
    (Finset.univ : Finset (ZMod 6)) (R := HexAdjacent) (by decide) (by decide) (by decide) γ
    (fun i _ j _ h => by
      rw [hγ, hγ]
      exact ((hC.hexagon_incidence i j).1 h).image Φ.toHomeomorph.isOpenEmbedding)
    (fun i _ j _ hne h => by
      rw [hγ, hγ]
      exact disjoint_image_of_injective Φ.injective ((hC.hexagon_incidence i j).2 hne h))
  have hnext : ∀ i : ℕ, (c' (i : ZMod 6)).IsTransverse (c' ((i + 1 : ℕ) : ZMod 6)) ∧
      ((c' (i : ZMod 6)).range ∩ (c' ((i + 1 : ℕ) : ZMod 6)).range).ncard = 1 := fun i => by
    obtain ⟨h₁, h₂⟩ := hmeet (i : ZMod 6) (Finset.mem_univ _) ((i + 1 : ℕ) : ZMod 6)
      (Finset.mem_univ _) (Or.inl (Nat.cast_succ i))
    exact ⟨h₁, by rw [ncard_def, h₂.encard_inter]; rfl⟩
  have hfar : ∀ i j : ℕ, i + 1 < j → j ≤ 5 → (i, j) ≠ (0, 5) →
      Disjoint (c' (i : ZMod 6)).range (c' (j : ZMod 6)).range := by
    intro i j hij hj hne
    obtain ⟨h₁, h₂⟩ := (by decide : ∀ i j : Fin 6, i.val + 1 < j.val → (i.val, j.val) ≠ (0, 5) →
      (i.val : ZMod 6) ≠ (j.val : ZMod 6) ∧ ¬ HexAdjacent (i.val : ZMod 6) (j.val : ZMod 6))
        ⟨i, by omega⟩ ⟨j, by omega⟩ hij hne
    exact hdis _ (Finset.mem_univ _) _ (Finset.mem_univ _) h₁ h₂
  obtain ⟨b, u, ε, hε, -, hband, hturn, hcross, hdisj⟩ := Canon.exists_chainPlumbing
    T.orientation (n := 5) (by norm_num) (fun i => c' (i : ZMod 6))
    (fun i _ => (hnext i).1) (fun i _ => (hnext i).2) hfar
  have H : Surface.GenusTwo.IsPlumbed b u ε 5 :=
    ⟨fun i hi => (hband i hi).1, fun i hi => ⟨(hturn i hi).1, (hturn i hi).2.1⟩,
      fun i hi => (hturn i hi).2.2, hcross,
      fun i _ j hj hij h₀ => hdisj i j hij hj fun e => h₀ (Prod.ext_iff.1 e)⟩
  refine ⟨T, Surface.modEquivOtherOfDiffeomorph Φ hΦ, b, u, ε, fun i => c' (i : ZMod 6), H, hT,
    ⟨fun i _ _ => (hnext i).1, fun i _ _ => (hnext i).2,
      fun i j hi hij hj => hfar i j hij (by omega) (by simp; omega)⟩,
    fun i hi => (hband i hi).2.2, fun i hi => ?_⟩
  obtain ⟨h, hh, hrange⟩ := hiso (i : ZMod 6)
  rw [← map_inv, hfcls]
  refine Surface.Transversality.twistClass_eq_of_isIsotopicToIdIn T.orientation hh (hf _)
    (H.isAnnularBand hi) (hfpos _) (isOrientationPreserving_squeeze T.orientation (hband i hi).1
      (by linarith) (by linarith) (hband i hi).2.1) ?_ 1
  rw [hfcore, ← hγ, ← hrange, ← (hband i hi).2.2]
  exact congrArg range (funext fun x => by
    simp [Surface.GenusTwo.IsPlumbed.squeezed, Canon.squeezeLine_zero])

end IsStandardLoopSystem

end GenusTwoDAHA
