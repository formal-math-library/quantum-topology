import Canon.AlgebraicTopology.TQFT.ModularFunctor.TangleFromTQFT
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Coherence


noncomputable section

namespace TangleFromTQFTExample

open ModularFunctor.LabelSet
open scoped DijkgraafWitten

def dwThreeDisjointUnion : (DijkgraafWitten.dwPre 3).DisjointUnionAxiom where
  iso e he := DijkgraafWitten.dwDuIso 3 e he
  iso_naturality := DijkgraafWitten.dwDuIso_naturality 3
  iso_assoc := DijkgraafWitten.dwDuIso_assoc 3

def dwThreeGluing : (DijkgraafWitten.dwPre 3).GluingAxiom where
  iso e he := DijkgraafWitten.dwGlIso 3 e he
  iso_naturality := DijkgraafWitten.dwGlIso_naturality 3
  iso_assoc := DijkgraafWitten.dwGlIso_assoc 3

def dwThreeDuality :
    (DijkgraafWitten.dwPre 3).DualityAxiom dwThreeDisjointUnion dwThreeGluing where
  S := DijkgraafWitten.dwS 3
  pairing := DijkgraafWitten.dwPairing 3
  pairing_bijective := DijkgraafWitten.dwPairing_bijective 3
  pairing_reverse := DijkgraafWitten.dwPairing_reverse 3
  pairing_map := DijkgraafWitten.dwPairing_map 3
  pairing_disjointUnion := DijkgraafWitten.dwPairing_disjointUnion 3
  pairing_gluing := DijkgraafWitten.dwPairing_gluing 3

def dwThreeMF : ModularFunctor.WithDuality (DijkgraafWitten.Lab 3) where
  toPreModularFunctor := DijkgraafWitten.dwPre 3
  disjointUnion := dwThreeDisjointUnion
  disjointUnion_symm := DijkgraafWitten.dwDuIso_symm 3
  gluing := dwThreeGluing
  gluing_disjointUnion := DijkgraafWitten.dwGlIso_dwDuIso 3
  duality := dwThreeDuality
  sphere := DijkgraafWitten.dwSphere 3
  emptySurface := DijkgraafWitten.dwEmptySurface 3
  disk := DijkgraafWitten.dwDisk 3
  annulus := DijkgraafWitten.dwAnnulus 3

theorem dwThreeMF_S (a : DijkgraafWitten.Lab 3) : (dwThreeMF.duality.S a : ℂ) = 3⁻¹ := by
  show ((3 : ℕ) : ℂ)⁻¹ = 3⁻¹
  norm_num

def normalisedRoot : ModularFunctor.SqrtS dwThreeMF :=
  ⟨fun _ => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹, fun a => by
    rw [dwThreeMF_S, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num, fun _ => rfl⟩

theorem dual_one_zero : dual ((1, 0) : DijkgraafWitten.Lab 3) = (2, 0) ∧
    dual ((1, 0) : DijkgraafWitten.Lab 3) ≠ (1, 0) := by
  refine ⟨by decide, by decide⟩

theorem normalisedRoot_apply (a : DijkgraafWitten.Lab 3) :
    normalisedRoot.1 a = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ∧ normalisedRoot.1 a ^ 2 = 3⁻¹ ∧
      normalisedRoot.1 a ^ 2 ≠ 1 := by
  have h2 : normalisedRoot.1 a ^ 2 = 3⁻¹ := (normalisedRoot.2.1 a).trans (dwThreeMF_S a)
  refine ⟨rfl, h2, ?_⟩
  rw [h2]
  norm_num

theorem normalisedRoot_dual_one_zero :
    dual ((1, 0) : DijkgraafWitten.Lab 3) ≠ (1, 0) ∧
      normalisedRoot.1 (dual (1, 0)) = normalisedRoot.1 (1, 0) ∧
      normalisedRoot.1 (1, 0) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ :=
  ⟨dual_one_zero.2, normalisedRoot.2.2 _, rfl⟩

theorem flipped_root_not_normalised :
    ∃ k : DijkgraafWitten.Lab 3 → ℂ, (∀ a, k a ^ 2 = dwThreeMF.duality.S a) ∧
      k (1, 0) = -((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ∧
      k (dual (1, 0)) ≠ k (1, 0) := by
  classical
  have hr : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num)))
  refine ⟨fun b => if b = (1, 0) then -((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 3 : ℝ) : ℂ)⁻¹,
    fun a => ?_, if_pos rfl, ?_⟩
  · have h := normalisedRoot.2.1 a
    beta_reduce
    split_ifs
    · rw [neg_sq]
      exact h
    · exact h
  · beta_reduce
    rw [if_neg dual_one_zero.2, if_pos rfl]
    intro e
    exact hr (CharZero.eq_neg_self_iff.1 e)

theorem one_not_root :
    (∀ a : DijkgraafWitten.Lab 3, (fun _ => (1 : ℂ)) (dual a) = (fun _ => (1 : ℂ)) a) ∧
      ¬ ∀ a : DijkgraafWitten.Lab 3, (fun _ => (1 : ℂ)) a ^ 2 = dwThreeMF.duality.S a := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have h0 := h (0, 0)
  rw [dwThreeMF_S, one_pow] at h0
  norm_num at h0

end TangleFromTQFTExample
