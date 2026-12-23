import Canon.Lemmas.Braid.Homological.Conf.EdgeTorusValue
import Canon.Lemmas.Braid.Homological.Conf.PlatBall
import Canon.Lemmas.Braid.Homological.Conf.PlatTorus

/-!
# The pairing of Bigelow's ball with his torus

For every number `n ≥ 1` of pairs of punctures the pairing is `(-1 - q) ^ n`.

## Main results

* `Braid.PlatDisc.standardBallPairing_torusClass`: the value.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

noncomputable section

namespace Braid.PlatDisc

/-- **The pairing of the ball with the torus**: `(-1 - q) ^ n`. -/
theorem standardBallPairing_torusClass {m : ℕ} (D : PlatDisc (m + 1)) (c : D.BaseLift) :
    D.standardBallPairing c (D.torusClass c) =
      (-1 - MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (1 : ℤ)) ^ (m + 1) := by
  obtain ⟨T, hT, h0, h1, he⟩ := D.exists_standardEights_torusClass_eq c
  have hε : orientationFunctional (m + 1) (((ZeroSetChart.coordChart
      (Manifold.FlatTorus.param 0) (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ
        (m + 1)).hom (Manifold.FlatTorus.torusClass (m + 1))) = 1 :=
    Classical.choose_spec (exists_orientationFunctional (m + 1))
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [coeff_standardBallPairing (Φ := (D.toStandardCover c : C(_, _)))
    (fun x => D.proj_toStandardCover c x) (fun a x => D.toStandardCover_deck c a x)
    (D.log_toStandardCover_handleEnd c).1 (D.log_toStandardCover_handleEnd c).2 g, he,
    Config.pairing_edgeSlots_torus hε T hT h0 h1]
  have hinj : Injective exponentsHom := fun g h e => by
    have e' := congrArg Multiplicative.toAdd e
    exact Multiplicative.toAdd.injective (Prod.ext (congrFun e' 0) (congrFun e' 1))
  have hq : exponentsHom (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) =
      Multiplicative.ofAdd ![(1 : ℤ), 0] := rfl
  rw [← hq, show (-1 - MonoidAlgebra.single (exponentsHom (Multiplicative.ofAdd
      ((1 : ℤ), (0 : ℤ)))) (1 : ℤ)) ^ (m + 1) = MonoidAlgebra.mapDomainRingHom ℤ exponentsHom
        ((-1 - MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (1 : ℤ)) ^ (m + 1))
    by rw [map_pow, map_sub, map_neg, map_one, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single]]
  simp [Finsupp.mapDomain_apply hinj]

end Braid.PlatDisc

end
