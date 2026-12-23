import Canon.CobordismSingularities.Collar.Proofs.EmptyLinkEncode
import Canon.CobordismSingularities.Collar.Proofs.EncodeProduct
import Canon.CobordismSingularities.Collar.Proofs.PointBelow
import Canon.CobordismSingularities.Collar.Proofs.WallSquare
import Canon.CobordismSingularities.Proofs.Assembly.FromPresentation
import Canon.CobordismSingularities.Proofs.Excision.Comparison.ConfigSmoothing
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Presentation
import Canon.CobordismSingularities.Proofs.Excision.StrataExt
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallCompress
import Canon.CobordismSingularities.Structured.Proofs.Collar.EmptyLinkDatum

/-!
# The collapsed square of configurations of the point

Keeping the top stratum takes the configurations of the point of codimension `k + 1` to those of
its walls, and those without top stratum to the empty ones.  The encodings carry the square of the
wall to this square followed by doubling the coordinates of the walls, an equivalence, so the
square is cocartesian for every target with duals.

## Main results

* `CobordismSingularities.Collar.isProductConfig_collapse`: keeping and doubling is the product.
* `CobordismSingularities.Collar.isCocartesianFor_configCollapse`: the square.
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism CobordismLow
  CobordismLow.Local
open HigherCat hiding toPoint
open CobordismLow.Opens (fieldBord value valueSub fieldBord_map_apply)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

/-- A value on the top stratum has the label of the wall. -/
theorem eq_wallLabel (v : ConfigValue (pointShape n k)) (h : k < codim v) :
    v.1.ofTopology = ⟨(Fin.last k).succ, wallLabel n k⟩ := by
  generalize hy : v.1.ofTopology = y
  replace h : k < (y.1 : ℕ) := hy ▸ h
  obtain ⟨j, ⟨hj⟩⟩ := y
  replace h : k < (j : ℕ) := h
  obtain rfl : j = (Fin.last k).succ := Fin.ext (by
    have := j.isLt
    simp only [Fin.val_succ, Fin.val_last]
    omega)
  rfl

/-- The configurations with empty links and only a top stratum are those of the label of the
wall. -/
theorem isConfigPartOf_configWallSub :
    IsConfigPartOf
      ({⟨(Fin.last k).succ, wallLabel n k⟩} : Set (Σ j, (unlinkedShape (pointShape n k)).Label j))
      (configWallSub (pointShape n k)) := fun σ ↦ by
  refine ⟨fun h ↦ ⟨h.1, fun p ↦ mem_singleton_iff.2 (eq_wallLabel _ (h.2 p))⟩,
    fun h ↦ ⟨h.1, fun p ↦ ?_⟩⟩
  show k < ((value (σ : StructuredFamily (fieldStructure
    (configType (unlinkedShape (pointShape n k)))) _ _ _) p).1.ofTopology.1 : ℕ)
  rw [mem_singleton_iff.1 (h.2 p)]
  exact Nat.lt_succ_self k

/-- The families without points are those without labels. -/
theorem isConfigPartOf_configEmptySub :
    IsConfigPartOf (∅ : Set (Σ j, (unlinkedShape (pointShape n k)).Label j))
      (configEmptySub (pointShape n k)) :=
  fun σ ↦ ⟨fun h ↦ ⟨(configEmptySub_le _ σ h).1, fun p ↦ h p⟩, fun h ↦ h.2⟩

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **Keeping the top stratum and doubling its coordinates is the product with the empty link.** -/
theorem isProductConfig_collapse (hk : k + 1 ≤ n)
    {σ : StructuredFamily (fieldStructure (configType (pointShape n k))) m K a} (hσ : IsConfig σ) :
    IsProductConfig (X := unlinkedShape (pointShape n k)) (wallLabel n k) σ
      (compressFamily (X := unlinkedShape (pointShape n k)) (ContinuousMap.const _ 1)
        ((configTopColouring (pointShape n k)).relabel σ
          (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a))) where
  intervals_eq := by
    show σ.family.intervals.reindex (fun _ ↦ OrderHom.id) (𝟙 a) = _
    rw [IntervalGrid.reindex_id]
  strata_eq β := by
    set τ := (configTopColouring (pointShape n k)).relabel σ
      (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a)
    have hτ : ∀ z₀, z₀ ∈ strata (X := unlinkedShape (pointShape n k)) τ β ↔
        z₀ ∈ strata σ β ∧ k < codim z₀.2 := by
      intro z₀
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨h, hc⟩ := (mem_part_keepTop σ β p).1 hp
        rw [value_keepTop σ ⟨p, τ.family.mem_total_of_mem_part hp⟩
          (σ.family.mem_total_of_mem_part h)]
        exact ⟨⟨p, h, rfl⟩, hc⟩
      · rintro ⟨⟨p, h, rfl⟩, hc⟩
        have hp := (mem_part_keepTop σ β p).2 ⟨h, hc⟩
        refine ⟨p, hp, ?_⟩
        rw [value_keepTop σ ⟨p, τ.family.mem_total_of_mem_part hp⟩
          (σ.family.mem_total_of_mem_part h)]
        rfl
    have hmove : ∀ zS ∈ strata σ β, k < codim zS.2 →
        compressEntry (X := unlinkedShape (pointShape n k)) (ContinuousMap.const _ 1) zS =
          ((moveFactor k zS).1, zS.2.1, (moveFactor k zS).2) := by
      intro zS hzS hc
      have htop : codim zS.2 = k + 1 :=
        le_antisymm (codim_le_succ zS.2) hc
      obtain ⟨hpos, hvec⟩ := (hσ β).strata_support (htop.trans_le hk) hzS
      rw [htop] at hpos hvec
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) (Prod.ext rfl (funext fun d ↦ ?_))
      · exact doubleTop_one_eq_collarMove hpos
      · exact Prod.ext (doubleTop_one_eq_collarMove (hvec d).1) rfl
    refine Set.ext fun z ↦ (mem_strata_compressFamily_iff
      (X := unlinkedShape (pointShape n k)) (u := ContinuousMap.const _ 1) (τ := τ)).trans ?_
    constructor
    · rintro ⟨zS, hzS, rfl⟩
      obtain ⟨hS, hc⟩ := (hτ zS).1 hzS
      rw [hmove zS hS hc]
      exact Or.inl ⟨eq_wallLabel zS.2 hc, zS, hS, le_antisymm (codim_le_succ zS.2) hc, rfl⟩
    · rintro (⟨hl, zS, hS, hc, hz⟩ | ⟨w, -, j, zE, hE, -⟩)
      · have hc' : k < codim zS.2 := hc.symm ▸ Nat.lt_succ_self k
        refine ⟨zS, (hτ zS).2 ⟨hS, hc'⟩, (hmove zS hS hc').trans ?_⟩
        rw [← hz]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        exact congrArg (WithTopology.toTopology ⊥) ((eq_wallLabel zS.2 hc').trans hl.symm)
      · exact hE.elim

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The bordisms of the walls, encoded. -/
def wallEncode (hk : k + 1 ≤ n) :
    Functor.uncurry.obj (PBordFrGamma (n - (k + 1)) n) ⟶
      (configWallSub (pointShape n k)).toDiagram :=
  Sub.lift (stratumMap (isEmptyLink_emptyLinkDatum hk) ≫
      encode (emptyLinkDatum n k hk).toShape hk) _
    ((stratumPresentation (keepsLabels_encodePresentation (X := emptyLinkDatum n k hk) hk
      (emptyLinkDatum n k hk).isLink) (isEmptyLink_emptyLinkDatum hk)).mem
      isConfigPartOf_configWallSub)

/-- The empty bordisms, encoded. -/
def emptyEncode (hk : k + 1 ≤ n) :
    (emptyTuples (n - (k + 1)) n).toDiagram ⟶ (configEmptySub (pointShape n k)).toDiagram :=
  Sub.lift (((emptyTuples (n - (k + 1)) n).ι ≫ stratumMap (isEmptyLink_emptyLinkDatum hk)) ≫
      encode (emptyLinkDatum n k hk).toShape hk) _
    ((emptyPresentation (keepsLabels_encodePresentation (X := emptyLinkDatum n k hk) hk
      (emptyLinkDatum n k hk).isLink) (isEmptyLink_emptyLinkDatum hk)).mem
      isConfigPartOf_configEmptySub)

/-- The bordisms with free boundary of the source, encoded as configurations of the point. -/
def pointEncode (hk : k + 1 ≤ n) :
    (sourceSub (n - (k + 1)) n).toDiagram ⟶ (configSub (pointShape n k)).toDiagram :=
  pointBordHom (c := k) hk ≫
    encodeConfig (pointDatum n k hk).toShape hk (pointDatum n k hk).isLink

/-- The framed bordisms, encoded as configurations of the point without top stratum. -/
def pointEncodeBelow (hk : k + 1 ≤ n) :
    Functor.uncurry.obj (PBordFrGamma (n - (k + 1) + 1) n) ⟶
      (lowerSub (pointShape n k)).toDiagram :=
  pointBelowHom (c := k) hk ≫
    belowToConfig (encodePresentation hk (pointDatum n k hk).isLink) fun z ↦
      forall_hasLabelsIn_iff_topEmpty (keepsLabels_encodePresentation (X := pointDatum n k hk) hk
        (pointDatum n k hk).isLink) z

/-- The two encodings commute with the inclusions. -/
theorem toSource_pointEncode (hk : k + 1 ≤ n) :
    toSource (n - (k + 1)) n ≫ pointEncode hk =
      pointEncodeBelow hk ≫ Sub.homOfLE (lowerSub_le_configSub (pointShape n k)) :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ encodeConfig (pointDatum n k hk).toShape hk (pointDatum n k hk).isLink)
      (toSource_pointBordHom (c := k) hk))).trans rfl

/-- The wall of an encoded bordism of the point datum is the encoded wall. -/
theorem wallMap_wallEncode (hk : k + 1 ≤ n) :
    ((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n) ≫ wallEncode hk =
      pointEncode hk ≫ configCollapse (pointShape n k) ≫ wallCompress (pointShape n k) := by
  refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext ?_))
  let P₀ := ((pointBordHom (c := k) hk).app d).app L p
  have hσ : IsConfig (encodeFields (a := L.unop) (X := (pointDatum n k hk).toShape) hk P₀) :=
    isConfig_encodeFields hk (pointDatum n k hk).isLink P₀
  let σ := ((pointEncode hk).app d).app L p
  let τ := ((wallCompress (pointShape n k)).app d).app L
    (((configCollapse (pointShape n k)).app d).app L σ)
  have hphi := isProductConfig_encode_sourcePhi (X := emptyLinkDatum n k hk) (x := wallLabel n k)
    (isProductLabel (emptyLinkDatum n k hk) (wallLabel n k)) p
  refine Eq.trans ?_ (IsConfig.eq_of_strata_eq
    (σ := encodeFields (a := L.unop) (X := (emptyLinkDatum n k hk).toShape) hk
      (((sourcePhi (isProductLabel (emptyLinkDatum n k hk) (wallLabel n k))).app d).app L p))
    (isConfig_encodeFields hk (emptyLinkDatum n k hk).isLink _) τ.2.1
    (hphi.intervals_eq.trans (isProductConfig_collapse hk hσ).intervals_eq.symm)
    fun β ↦ (hphi.strata_eq β).trans ((isProductConfig_collapse hk hσ).strata_eq β).symm)
  refine congrArg (fun q ↦ ((encode (emptyLinkDatum n k hk).toShape hk).app d).app L q) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (phi_eq_wallMap_stratumMap (isEmptyLink_emptyLinkDatum hk)
      (isProductLabel (emptyLinkDatum n k hk) (wallLabel n k))) d) L)
    (((Sub.homOfLE (show sourceSub (n - (k + 1)) n ≤ Test.collaredSub (n - (k + 1)) n from
      Sub.inter_le_left _ _)).app d).app L p)).symm

/-- Doubling changes nothing in families without points. -/
theorem configEmptySub_comp_wallCompress :
    Sub.homOfLE (configEmptySub_le (pointShape n k)) ≫ wallCompress (pointShape n k) =
      Sub.homOfLE (configEmptySub_le (pointShape n k)) := by
  refine (cancel_mono (configWallSub (pointShape n k)).ι).1 ?_
  ext d L z
  let σ : StructuredFamily (fieldStructure (configType (unlinkedShape (pointShape n k)))) _ _ _ :=
    z.1
  have hno : ∀ p ∈ σ.family.total, False := fun p hp ↦ z.2 ⟨p, hp⟩
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ ?_))
    fun p _ hp' ↦ (hno p hp').elim
  refine Set.ext fun y ↦ iff_of_false (fun hy ↦ ?_) fun hy ↦
    hno y (σ.family.mem_total_of_mem_part hy)
  obtain ⟨q, hq, -⟩ := exists_oldPoint (u := ContinuousMap.const _ 1) (τ := σ) hy
  exact hno _ q.2

/-- **The collapsed square of configurations is cocartesian** for targets with duals. -/
theorem isCocartesianFor_configCollapse (hk : k + 1 ≤ n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsCocartesianFor C (configCollapseLower (pointShape n k))
      (Sub.homOfLE (lowerSub_le_configSub (pointShape n k)))
      (Sub.homOfLE (configEmptySub_le (pointShape n k))) (configCollapse (pointShape n k)) := by
  have hT : IsTarget C := isTarget_of_isSymmetricMonoidalComplete hC
  have := isIso_pointBelowHom (c := k) hk
  have := isIso_pointBordHom (c := k) hk
  have hiso : ∀ {P Q : Diagram n} (f : P ⟶ Q) [IsIso f], IsEquivFor C f := fun f _ ↦
    .of_isLocal (isLocal_of_isIso f) hT
  have hs₀ := hasConfigSmoothing (X := (pointDatum n k hk).toShape) hk (pointDatum n k hk).isLink
  have hs := hasConfigSmoothing (X := (emptyLinkDatum n k hk).toShape) hk
    (emptyLinkDatum n k hk).isLink
  have hH := keepsLabels_encodePresentation (X := emptyLinkDatum n k hk) hk
    (emptyLinkDatum n k hk).isLink
  have hα : IsEquivFor C (pointEncodeBelow hk) :=
    (hiso (pointBelowHom (c := k) hk)).comp (isEquivFor_belowToConfig _
      (fun z ↦ forall_hasLabelsIn_iff_topEmpty (keepsLabels_encodePresentation
        (X := pointDatum n k hk) hk (pointDatum n k hk).isLink) z) hT hs₀)
  have hν : IsEquivFor C (pointEncode hk) :=
    (hiso (pointBordHom (c := k) hk)).comp ((encodePresentation hk
      (pointDatum n k hk).isLink).isEquivFor hT hs₀ isConfigPartOf_configSub)
  have w' : configCollapseLower (pointShape n k) ≫
      Sub.homOfLE (configEmptySub_le (pointShape n k)) =
        Sub.homOfLE (lowerSub_le_configSub (pointShape n k)) ≫
          configCollapse (pointShape n k) ≫ wallCompress (pointShape n k) := by
    rw [reassoc_of% configCollapse_lower, configEmptySub_comp_wallCompress]
  have hr : (emptyTuples (n - (k + 1)) n).ι ≫ wallEncode hk =
      emptyEncode hk ≫ Sub.homOfLE (configEmptySub_le (pointShape n k)) := rfl
  have w : toEmptyTuples (n - (k + 1)) n ≫ (emptyTuples (n - (k + 1)) n).ι =
      toSource (n - (k + 1)) n ≫ (sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n := by
    rw [toEmptyTuples_ι, ← toSource_ι, Category.assoc]
  have hβ : IsEquivFor C (emptyEncode (k := k) hk) :=
    isEquivFor_empty_encode hH (isEmptyLink_emptyLinkDatum hk) hT hs isConfigPartOf_configEmptySub
  have hδ : IsEquivFor C (wallEncode (k := k) hk) :=
    isEquivFor_stratum_encode hH (isEmptyLink_emptyLinkDatum hk) hT hs isConfigPartOf_configWallSub
  have ht : toEmptyTuples (n - (k + 1)) n ≫ emptyEncode hk =
      pointEncodeBelow hk ≫ configCollapseLower (pointShape n k) := by
    refine (cancel_mono (Sub.homOfLE (configEmptySub_le (pointShape n k)))).1 ?_
    rw [Category.assoc, Category.assoc, ← hr, w', ← reassoc_of% toSource_pointEncode hk,
      ← wallMap_wallEncode hk, reassoc_of% w, Category.assoc]
  have h : IsCocartesianFor C (configCollapseLower (pointShape n k))
      (Sub.homOfLE (lowerSub_le_configSub (pointShape n k)))
      (Sub.homOfLE (configEmptySub_le (pointShape n k)))
      (configCollapse (pointShape n k) ≫ wallCompress (pointShape n k)) := by
    exact (isCocartesianFor_iff_of_isEquivFor hα hβ hν hδ ht (toSource_pointEncode hk) hr
      (wallMap_wallEncode hk) w w').1 (isCocartesianFor_wallMap_source hk hC hD)
  refine (isCocartesianFor_iff_of_isEquivFor (α := 𝟙 _) (β := 𝟙 _) (ν := 𝟙 _)
    (δ := wallCompress (pointShape n k)) (hiso _) (hiso _) (hiso _)
    (.of_isLocal (isLocal_of_levelwise (isWeakEquivalence_wallCompress _)) hT) (by simp) (by simp)
    ?_ (by simp) (configCollapse_lower _).symm w').2 h
  rw [Category.id_comp]
  exact configEmptySub_comp_wallCompress

end CobordismSingularities.Collar
