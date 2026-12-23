import Canon.Lemmas.Braid.Homological.Conf.EdgeExpansion
import Canon.Lemmas.Braid.Homological.Conf.StandardEights

/-!
# The pairing of the segments with the torus of figure eights

The segments between the punctures `2 k` and `2 k + 1` meet the torus of the figure eights around
them twice in each factor, at levels `1` and `q`, so their pairing is `(-1 - q) ^ n`.

## Main results

* `Braid.Config.pairing_edgeSlots_torus`: the value.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

namespace Braid.Config

/-- **The segments against the torus of figure eights.** -/
theorem pairing_edgeSlots_torus {m : ℕ}
    {ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) →ₗ[ℤ] ℤ}
    (hε : ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) = 1)
    (T : C(Manifold.FlatTorus (m + 1),
      LogCover.Total (funs (P := standardPunctures (2 * (m + 1))) (n := m + 1))))
    (hT : ∀ x, LogCover.proj (T x) = (standardEights (m + 1)).torus x)
    (h0 : LogCover.log (T 0) 0 = (standardEights (m + 1)).prodLogAt 0)
    (h1 : LogCover.log (T 0) 1 = (standardEights (m + 1)).sepLogAt 0) :
    (edgeSlots (m + 1)).toSlotData.chart.pairing ℤ ε
        (edgeSlots (m + 1)).toSlotData.translatesLocallyFinite
        ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
          (Manifold.FlatTorus.torusClass (m + 1))) =
      (-1 - MonoidAlgebra.single (Multiplicative.ofAdd ![(1 : ℤ), 0]) (1 : ℤ)) ^ (m + 1) := by
  classical
  set q : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(1 : ℤ), 0] with hq
  let E := LogCover.Total (funs (P := standardPunctures (2 * (m + 1))) (n := m + 1))
  rw [ZeroSetChart.pairing_eq_sum ℤ _ ε _
    (fun b => (raySlots (chosenPuncture b)
      (strictMono_chosenPuncture b).injective).toSlotData.chart)
    (ContinuousMap.id E) (fun _ _ => rfl) (fun b => ∏ k, if b k then (-1 : ℤ) else 1)
    (fun _ => (1 : Multiplicative (Fin 2 → ℤ))) (fun b => SlotData.translatesLocallyFinite _) ?_ _]
  · have hval : ∀ b : Fin (m + 1) → Bool,
        (raySlots (chosenPuncture b)
          (strictMono_chosenPuncture b).injective).toSlotData.chart.pairing
          ℤ ε (SlotData.translatesLocallyFinite _)
          ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
            (Manifold.FlatTorus.torusClass (m + 1))) =
          ∏ k, if b k then 1 else -MonoidAlgebra.single q 1 := by
      intro b
      have hin : ∀ k, (standardEights (m + 1)).InPair k (chosenPuncture b k) := fun k =>
        (inPair_standardEights_iff k _).2 (by
          show (2 * (k : ℕ) + if b k then 1 else 0) / 2 = k
          split_ifs <;> omega)
      rw [(EightData.pairing_torus hε _ _ (strictMono_chosenPuncture b).injective T hT h0 h1).1 hin,
        leftCount_standardEights _ hin, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const, ← MonoidAlgebra.single_neg, MonoidAlgebra.single_pow]
      have hcard : (Finset.univ.filter fun k => Even (chosenPuncture b k : ℕ)) =
          Finset.univ.filter fun k => ¬b k = true := by
        refine Finset.filter_congr fun k _ => ?_
        show Even (2 * (k : ℕ) + if b k then 1 else 0) ↔ _
        cases b k <;> simp
      rw [hcard]
      congr 1
      rw [hq, ← ofAdd_nsmul]
      exact congrArg Multiplicative.ofAdd (by funext a; fin_cases a <;> simp)
    simp only [singularChainMap_id, HomologicalComplex.homologyMap_id, ModuleCat.hom_id,
      LinearMap.id_apply, inv_one, hval]
    rw [show (-1 - MonoidAlgebra.single q (1 : ℤ)) =
      ∑ x : Bool, if x then (-1 : MonoidAlgebra ℤ (Multiplicative (Fin 2 → ℤ)))
        else -MonoidAlgebra.single q 1 by simp [sub_eq_add_neg], Fintype.sum_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hs : ∀ c : ℤ, MonoidAlgebra.single (1 : Multiplicative (Fin 2 → ℤ)) c =
        (c : MonoidAlgebra ℤ (Multiplicative (Fin 2 → ℤ))) := fun c => by
      rw [← zsmul_one c, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · rw [localClass_edgeSlots]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : (ZeroSetChart.smulMap (1 : Multiplicative (Fin 2 → ℤ))⁻¹ : C(E, E)).comp
        (ContinuousMap.id E) = ContinuousMap.id E := by
      ext x
      simp [ZeroSetChart.smulMap]
    rw [e, singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (int_smul_eq_zsmul (relativeHomology ℤ
      (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ)) (subset_univ _)
      (m + 1)).isModule _ _).symm)

end Braid.Config
