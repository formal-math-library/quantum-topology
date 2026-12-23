import Canon.Lemmas.Braid.Homological.Conf.EdgeExpansion
import Canon.Lemmas.Braid.Homological.Conf.RayRules
import Canon.Lemmas.LinkPoly.PlatFunctionals

/-!
# The functionals of the rays among the standard punctures obey the exchange rules

For `2n` standard punctures let permutations `σ i` of a set `M` act, through a map `f` to the
homology of the covering, as lifts of the half twists fixing boundary points.  Then the functionals
of the rays obey the exchange rules; and the segments between the punctures of each pair pair
like the alternating sum of the rays below one puncture of each pair.

## Main results

* `Braid.Config.exchangeRules_rayFunctional`: the exchange rules.
* `Braid.Config.specialise_pairing_edgeSlots`: the alternating sum.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology
open TemperleyLieb.VertexModel hiding T

namespace Braid.Config

variable {Λ : Type*} [CommRing Λ] {n : ℕ}

/-- The chosen punctures are the chosen strands. -/
theorem image_chosenPuncture (b : Fin n → Bool) :
    Finset.univ.image (chosenPuncture b) = chosen b := by
  refine Finset.ext fun x => ?_
  rw [Finset.mem_image, chosen, Finset.mem_filter]
  refine ⟨fun ⟨k, _, e⟩ => ⟨Finset.mem_univ _, ?_⟩, fun hx => ⟨⟨(x : ℕ) / 2, by omega⟩,
    Finset.mem_univ _, Fin.ext ?_⟩⟩
  · subst e
    have h : (⟨(chosenPuncture b k : ℕ) / 2, by omega⟩ : Fin n) = k := Fin.ext (by
      show (2 * (k : ℕ) + if b k then 1 else 0) / 2 = k
      split_ifs <;> omega)
    rw [h]
    cases hb : b k <;> simp [chosenPuncture, hb, Nat.add_mod]
  · show 2 * ((x : ℕ) / 2) + (if b ⟨(x : ℕ) / 2, _⟩ then 1 else 0) = x
    have h2 := hx.2
    split_ifs at * with hb <;> simp [hb] at h2 <;> omega

variable (ε : relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n
    →ₗ[ℤ] ℤ) (u : Λˣ)

/-- **The exchange rules.** -/
theorem exchangeRules_rayFunctional {M : Type*}
    (f : M → (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)))).homology n)
    (σ : Fin (2 * n - 1) → Equiv.Perm M)
    (F : Fin (2 * n - 1) → C(LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)),
      LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))))
    (hF : ∀ i, IsTwistLift i (F i)) (hσ : ∀ i y, f (σ i y) = (coverMap ℤ (F i)).hom (f y)) :
    ExchangeRules (u : Λ) σ fun J y => rayFunctional u ε J (f y) where
  same i a b ha hb J hJ hab y := by
    rw [hσ]
    by_cases haJ : a ∈ J
    · exact rayFunctional_map_of_both u (hF i) hJ ha hb haJ (hab.1 haJ) (f y)
    · refine rayFunctional_map_of_avoid u (hF i) hJ (fun x hx => ⟨fun e => ?_, fun e => ?_⟩) (f y)
      · exact haJ (Fin.ext (e.trans ha.symm) ▸ hx)
      · exact haJ (hab.2 (Fin.ext (e.trans hb.symm) ▸ hx))
  left i a b ha hb J hJ haJ hbJ y := by
    rw [hσ]
    exact rayFunctional_map_of_left u (hF i) hJ ha hb haJ hbJ (f y)
  right i a b ha hb J hJ hbJ haJ y := by
    rw [hσ]
    exact rayFunctional_map_of_right u (hF i) hJ ha hb hbJ haJ (f y)

/-- **The alternating sum.**  The segments pair like the alternating sum of the rays. -/
theorem specialise_pairing_edgeSlots
    (y : (singularChainComplexB ℤ
      (LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)))).homology n) :
    specialise u ((edgeSlots n).toSlotData.chart.pairing ℤ ε
        (edgeSlots n).toSlotData.translatesLocallyFinite y) =
      altSum (rayFunctional u ε) y := by
  let I := ContinuousMap.id (LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n)))
  have hI : coverMap ℤ I = 𝟙 _ := by
    rw [coverMap, singularChainMap_id, HomologicalComplex.homologyMap_id]
  have h := specialise_pairing_map u ε (F := I) (fun _ _ => rfl) (edgeSlots n).toSlotData
    (fun b => (raySlots (chosenPuncture b) (strictMono_chosenPuncture b).injective).toSlotData)
    (fun b => ∏ k, if b k then (-1 : ℤ) else 1) (fun _ => 0) (by
      rw [hI, Category.id_comp, localClass_edgeSlots]
      simp only [coverMap_deckMap_zero, Category.id_comp]) y
  rw [hI] at h
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [rayFunctional_eq u ((image_chosenPuncture b) ▸ card_image_chosenPuncture b)
    (fun k => (image_chosenPuncture b) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    (strictMono_chosenPuncture b)]
  simp [Finset.prod_ite]

end Braid.Config
