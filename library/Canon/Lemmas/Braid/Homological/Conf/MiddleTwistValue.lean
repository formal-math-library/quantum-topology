import Canon.Lemmas.Braid.Homological.Conf.LiftValue
import Canon.Lemmas.Braid.Homological.Conf.PlatTorusValue
import Canon.Lemmas.Braid.Homological.Conf.RayRules

/-!
# The lift of a generator and the pairing after the middle half twist

For one pair of punctures the lift of the half twist sends the end of the handle to its translate
by `q`.  For two pairs the half twist of the two middle punctures carries the torus to a class
whose pairing with the ball is `1 - q ^ 2 t`, a value in which `t` occurs: the rays below both
middle punctures contribute `q t` times their own value, the parallel rays beside one puncture
missing one of the two figure eights.

## Main results

* `Braid.PlatDisc.lift_halfTwist_handleEnd`: the lift of a generator.
* `Braid.PlatDisc.eq_lift_handleEnd`: where the lifts of the images of the handles end.
* `Braid.PlatDisc.standardBallPairing_middleTwist`: the value.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

noncomputable section

namespace Braid

namespace Config

/-- **Slots that one of the figure eights never enters** do not meet the torus. -/
theorem EightData.pairing_torus_eq_zero_of_notMem {m : ℕ}
    {ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) →ₗ[ℤ] ℤ}
    (hε : ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) = 1)
    {d : ℕ} (E : EightData (standardPunctures d) (m + 1))
    (S : PlanarSlots (standardPunctures d) (m + 1))
    (T : C(Manifold.FlatTorus (m + 1),
      LogCover.Total (funs (P := standardPunctures d) (n := m + 1))))
    (hT : ∀ x, LogCover.proj (T x) = E.torus x) (i : Fin (m + 1))
    (hi : ∀ θ k, E.curve i θ ∉ S.region k) :
    S.toSlotData.chart.pairing ℤ ε S.toSlotData.translatesLocallyFinite
        ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (m + 1)).hom
          (Manifold.FlatTorus.torusClass (m + 1))) = 0 := by
  refine (ZeroSetChart.pairing_map_torusClass hε S.toSlotData.chart
    S.toSlotData.translatesLocallyFinite T (I := Empty) Empty.elim Empty.elim (fun e => e.elim)
    (fun e => e.elim) (fun x g hg => ?_) (fun e => e.elim) (fun e => e.elim)).trans
      (Fintype.sum_empty _)
  obtain ⟨w, hw, -, he⟩ := S.toSlotData.mem_zeroSet_chart.1 hg
  have hp : mk w = mk (E.tupleAt fun k => Manifold.FlatTorus.lift x k) :=
    ((congrArg LogCover.proj he).trans (hT x) : _)
  obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 hp
  refine absurd ?_ (hi (Manifold.FlatTorus.lift x i) (σ i))
  have e : point w (σ i) = E.curve i (Manifold.FlatTorus.lift x i) :=
    (congrArg (fun z : UnmarkedPoint (standardPunctures d) => (z.1 : ℂ)) (congrFun hσ i)).symm
  rw [← e]
  exact hw (σ i)

/-- **The middle half twist**: the segments of two pairs against the image of the torus of figure
eights. -/
theorem pairing_edgeSlots_middleTwist
    {ε : relativeHomology ℤ (univ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set (Fin 2 → ℝ))
        (subset_univ _) 2 →ₗ[ℤ] ℤ}
    (hε : ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ 2).hom
        (Manifold.FlatTorus.torusClass 2)) = 1)
    (T : C(Manifold.FlatTorus 2, LogCover.Total (funs (P := standardPunctures (2 * 2)) (n := 2))))
    (hT : ∀ x, LogCover.proj (T x) = (standardEights 2).torus x)
    (h0 : LogCover.log (T 0) 0 = (standardEights 2).prodLogAt 0)
    (h1 : LogCover.log (T 0) 1 = (standardEights 2).sepLogAt 0)
    {F : C(LogCover.Total (funs (P := standardPunctures (2 * 2)) (n := 2)),
      LogCover.Total (funs (P := standardPunctures (2 * 2)) (n := 2)))}
    (hF : IsTwistLift (1 : Fin (2 * 2 - 1)) F) :
    (edgeSlots 2).toSlotData.chart.pairing ℤ ε (edgeSlots 2).toSlotData.translatesLocallyFinite
        ((coverMap ℤ F).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ T) 2).hom
          (Manifold.FlatTorus.torusClass 2))) =
      1 - MonoidAlgebra.single (Multiplicative.ofAdd ![(2 : ℤ), 1]) 1 := by
  classical
  have hinj : ∀ b : Fin 2 → Bool, Function.Injective (chosenPuncture b) := fun b =>
    (strictMono_chosenPuncture b).injective
  have hlo : Function.Injective ![(0 : Fin (2 * 2)), 1] := by decide
  have hhi : Function.Injective ![(2 : Fin (2 * 2)), 3] := by decide
  obtain ⟨P, hP, hboth⟩ := lift_comp_rayClass_of_both ℤ hF (chosenPuncture ![true, false])
    (hinj _) 0 1 (by decide) (by decide) rfl rfl (fun k h h' => by omega)
  have e00 := lift_comp_rayClass_of_right ℤ hF (chosenPuncture ![false, false]) (hinj _) 1 rfl
    (by decide) ![0, 1] hlo rfl (by decide)
  have e01 := lift_comp_rayClass_of_avoid ℤ hF (chosenPuncture ![false, true]) (hinj _)
    (by decide)
  have e11 := lift_comp_rayClass_of_left ℤ hF (chosenPuncture ![true, true]) (hinj _) 0 rfl
    (by decide) ![2, 3] hhi rfl (by decide)
  let q : Fin 2 → ℤ := ![1, 0]
  let qt : Fin 2 → ℤ := ![1, 1]
  -- the values
  have ray : ∀ (J : Fin 2 → Fin (2 * 2)) (hJ : Function.Injective J) (hJD : ∀ k, (J k : ℕ) / 2 = (k : ℕ))
      (L : ℕ), (Finset.univ.filter fun k => Even (J k : ℕ)).card = L →
      (raySlots J hJ).toSlotData.chart.pairing ℤ ε
          (raySlots J hJ).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap (singularChainMap ℤ T) 2).hom
            (Manifold.FlatTorus.torusClass 2)) =
        MonoidAlgebra.single (Multiplicative.ofAdd ![(L : ℤ), 0]) ((-1) ^ L) := by
    intro J hJ hJD L hL
    have hin : ∀ k, (standardEights 2).InPair k (J k) := fun k =>
      (inPair_standardEights_iff k (J k)).2 (hJD k)
    rw [(EightData.pairing_torus hε _ J hJ T hT h0 h1).1 hin, leftCount_standardEights J hin, hL]
  have none : ∀ (J : Fin 2 → Fin (2 * 2)) (hJ : Function.Injective J) (i : Fin 2),
      (∀ k, (J k : ℕ) / 2 ≠ (i : ℕ)) →
      (raySlots J hJ).toSlotData.chart.pairing ℤ ε
          (raySlots J hJ).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap (singularChainMap ℤ T) 2).hom
            (Manifold.FlatTorus.torusClass 2)) = 0 := fun J hJ i hi =>
    (EightData.pairing_torus hε _ J hJ T hT h0 h1).2
      ⟨i, fun k h => hi k ((inPair_standardEights_iff i (J k)).1 h)⟩
  have hPzero := EightData.pairing_torus_eq_zero_of_notMem hε (standardEights 2) P T hT 1
    fun θ k hk => by
      have h2 := hP k (by omega) _ hk ((standardEights 2).norm_le 1 θ)
      rw [twistCoord_re] at h2
      have h3 := (abs_le.1 (Lemniscate.abs_re_curve_sub_le (m := (standardEights 2).node 1)
        (h := (standardEights 2).height 1) ((standardEights 2).width_pos 1).le θ)).1
      simp only [EightData.curve, standardEights, standardMid] at h2 h3
      norm_num at h2 h3
      linarith
  -- the relation of classes
  let D' : Fin 8 → SlotData (funs (P := standardPunctures (2 * 2)) (n := 2)) :=
    ![(raySlots ![0, 1] hlo).toSlotData, (raySlots _ (hinj ![false, true])).toSlotData,
      P.toSlotData, P.toSlotData, (raySlots _ (hinj ![true, false])).toSlotData,
      (raySlots _ (hinj ![true, true])).toSlotData, (raySlots _ (hinj ![true, true])).toSlotData,
      (raySlots ![2, 3] hhi).toSlotData]
  have h : coverMap ℤ F ≫ (edgeSlots 2).toSlotData.chart.localClass ℤ 2 =
      ∑ k, ![(1 : ℤ), -1, -1, -1, 1, 1, -1, 1] k •
        (coverMap ℤ (LogCover.deckMap (![0, 0, 0, qt, qt, 0, q, q] k)) ≫
          (D' k).chart.localClass ℤ 2) := by
    rw [localClass_edgeSlots, show (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceIte, mul_one, mul_neg, neg_neg, one_smul, neg_one_smul,
      Preadditive.comp_add, Preadditive.comp_neg]
    rw [e00, e01, hboth, e11]
    simp only [D', q, qt, Fin.sum_univ_eight, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_smul, neg_one_smul, coverMap_deckMap_zero, Category.id_comp,
      Preadditive.comp_sub]
    abel
  rw [pairing_map_eq_sum ε hF.map_deck _ D' _ _ h]
  simp only [D', q, qt, Fin.sum_univ_eight, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [none ![0, 1] hlo 1 (by decide), none ![2, 3] hhi 0 (by decide),
    ray _ (hinj ![false, true]) (by decide) 1 (by decide),
    ray _ (hinj ![true, false]) (by decide) 1 (by decide),
    ray _ (hinj ![true, true]) (by decide) 0 (by decide), hPzero]
  simp only [zero_mul, zero_add, add_zero, MonoidAlgebra.single_mul_single, ← ofAdd_add,
    Nat.cast_one, Nat.cast_zero, pow_one, pow_zero, mul_one, mul_neg, neg_neg]
  simp [MonoidAlgebra.one_def, show (![0, 0] : Fin 2 → ℤ) = 0 by decide,
    MonoidAlgebra.single_neg]
  abel

end Config

namespace PlatDisc

/-- **The lift of a generator**: for one pair it moves the end of the handle up by one turn about
the punctures. -/
theorem lift_halfTwist_handleEnd (D : PlatDisc 1) (c : D.BaseLift) :
    D.lift c (D.transport (halfTwist (2 * 1) 0)) (D.handleEnd c) =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • D.handleEnd c := by
  refine D.lift_halfTwist_of_middle c (D.proj_handleEnd c) ?_
  rw [toStandard_middle]
  norm_num

/-- **The image of the handles**: a lift from the chosen point of the image of the path along the
handles ends at the lift of the homeomorphism at the end of the lifted handles. -/
theorem eq_lift_handleEnd {n : ℕ} (D : PlatDisc n) (c : D.BaseLift) (h : discHomeoGroup D.marked)
    (Γ : C(unitInterval, D.Cover))
    (hΓ : ∀ s, LogCover.proj (Γ s) = Config.mapFun h (D.handlePath s)) (h0 : Γ 0 = c.1) :
    Γ 1 = D.lift c h (D.handleEnd c) := by
  obtain ⟨hFc, hFp, -, hFx⟩ := D.isLift_liftFun c h
  have hcov := LogCover.isCoveringMap_proj (g := Config.funs (P := D.marked) (n := n))
    Config.continuous_funs Config.funs_ne_zero
  let Γ' : C(unitInterval, D.Cover) := (⟨D.liftFun c h, hFc⟩ : C(D.Cover, D.Cover)).comp
    (hcov.liftPath D.handlePath c.1 (D.handlePath_zero.trans c.2.symm))
  have hp' : LogCover.proj ∘ Γ = LogCover.proj ∘ Γ' := funext fun s => by
    refine (hΓ s).trans ((hFp _).trans (congrArg (Config.mapFun h) ?_)).symm
    exact congrFun (hcov.liftPath_lifts _ _ _) s
  exact congrFun (hcov.eq_of_comp_eq Γ.continuous Γ'.continuous hp' 0
    (h0.trans ((congrArg (D.liftFun c h) (hcov.liftPath_zero _ _ _)).trans hFx).symm)) 1

/-- **The ball against the torus after the middle half twist** is `1 - q ^ 2 t`. -/
theorem standardBallPairing_middleTwist (D : PlatDisc 2) (c : D.BaseLift) :
    D.standardBallPairing c ((D.braidAction c (D.generator 1)).val (D.torusClass c)) =
      1 - MonoidAlgebra.single (Multiplicative.ofAdd ((2 : ℤ), (1 : ℤ))) 1 := by
  obtain ⟨F, hp, hd, hb, hl⟩ := D.exists_standardLift c (halfTwist (2 * 2) 1)
  obtain ⟨T, hT, h0, h1, he⟩ := D.exists_standardEights_torusClass_eq c
  have hε : orientationFunctional 2 (((ZeroSetChart.coordChart
      (Manifold.FlatTorus.param 0) (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ
        2).hom (Manifold.FlatTorus.torusClass 2)) = 1 :=
    Classical.choose_spec (exists_orientationFunctional 2)
  let L : C(D.Cover, D.Cover) := D.lift c (D.transport (halfTwist (2 * 2) 1))
  have hact : (D.braidAction c (D.generator 1)).val (D.torusClass c) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ L) 2).hom (D.torusClass c) := rfl
  have e : (D.toStandardCover c : C(_, _)).comp L = F.comp (D.toStandardCover c : C(_, _)) :=
    ContinuousMap.ext hl
  have key : HomologicalComplex.homologyMap (singularChainMap ℤ L) 2 ≫
      HomologicalComplex.homologyMap (singularChainMap ℤ (D.toStandardCover c : C(_, _))) 2 =
      HomologicalComplex.homologyMap (singularChainMap ℤ (D.toStandardCover c : C(_, _))) 2 ≫
        Config.coverMap ℤ F := by
    rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, Config.coverMap,
      ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, e]
  have himg : (HomologicalComplex.homologyMap
      (singularChainMap ℤ (D.toStandardCover c : C(_, _))) 2).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ L) 2).hom (D.torusClass c)) =
      (Config.coverMap ℤ F).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ T) 2).hom
        (Manifold.FlatTorus.torusClass 2)) := by
    rw [← he]
    exact congrArg (fun f => f.hom (D.torusClass c)) key
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  refine (coeff_standardBallPairing (Φ := (D.toStandardCover c : C(_, _)))
    (fun x => D.proj_toStandardCover c x) (fun a x => D.toStandardCover_deck c a x)
    (D.log_toStandardCover_handleEnd c).1 (D.log_toStandardCover_handleEnd c).2 g _).trans ?_
  rw [(congrArg _ hact).trans himg, Config.pairing_edgeSlots_middleTwist hε T hT h0 h1
      ⟨hp, hd, _, _, D.norm_point_toStandardTuple, rfl, hb⟩]
  have hinj : Function.Injective exponentsHom := fun g h e => by
    have e' := congrArg Multiplicative.toAdd e
    exact Multiplicative.toAdd.injective (Prod.ext (congrFun e' 0) (congrFun e' 1))
  rw [← show exponentsHom (Multiplicative.ofAdd ((2 : ℤ), (1 : ℤ))) =
      Multiplicative.ofAdd ![(2 : ℤ), 1] from rfl,
    show (1 - MonoidAlgebra.single (exponentsHom (Multiplicative.ofAdd ((2 : ℤ), (1 : ℤ))))
      (1 : ℤ)) = MonoidAlgebra.mapDomainRingHom ℤ exponentsHom
        (1 - MonoidAlgebra.single (Multiplicative.ofAdd ((2 : ℤ), (1 : ℤ))) (1 : ℤ))
    by rw [map_sub, map_one, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]]
  simp [Finsupp.mapDomain_apply hinj]

end PlatDisc

end Braid

end
