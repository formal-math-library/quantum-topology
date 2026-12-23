/-
The punctured surface and the marked plane on either side of each of a sequence of gaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapDepths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadLayers

/-!
# Models at a sequence of gaps and their overlaps

The model of the gap `n` is the punctured surface pushed below the gap and the marked plane shrunk
above it.  The models of two gaps share the layers below the first, between the two and above the
second, and those of three gaps share four layers.

* `FactorizationHomology.Bridge.gapBesideLeft`, `gapBesideRight`: a punctured plane glued by radial maps
  to one of two neighbours.
* `pairMu`, `gapIncl`: the models; `gapFst`, `gapSnd`: the maps of an overlap, with `gap_square`.
* `gapQuadFirst`, `gapQuadSecond`, `gapQuadMiddle`: the maps of the common part of three models,
  with `gapQuad_fst`, `gapQuad_cross`, `gapQuad_snd`.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology

namespace IncreasingMap

theorem comp_assoc (a b c : IncreasingMap) : (a.comp b).comp c = a.comp (b.comp c) :=
  rfl

/-- A map is determined by its composite with another. -/
theorem comp_right_cancel {a b c : IncreasingMap} (h : a.comp c = b.comp c) : a = b :=
  ext fun x => c.injective (congrArg (fun m : IncreasingMap => m x) h)

end IncreasingMap

namespace Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-! ### A punctured plane glued to one of two neighbours -/

/-- A punctured plane glued to the marked plane by radial maps, next to the punctured surface. -/
def gapBesideLeft (S' : Surface.{u} false) (b a : IncreasingMap) (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  joinLast (𝟙 _) (ringIn a) (markedEnd (planeRadial b hb) (toContinuousMap_planeRadial_zero _))
    (disjoint_markedEnd_ringIn hb h).symm (hits_id _) fun q hq => Or.inr (hits_markedEnd hb q hq)

theorem continuous_gapBesideLeft {T : Type*} [TopologicalSpace T] (b a : T → IncreasingMap)
    (hb : ∀ t, ExtendsToOrigin (b t))
    (hbc : Continuous fun t => planeRadial.{u} (b t) (hb t))
    (hac : Continuous fun q : T × ℝ => a q.1 q.2) (h : ∀ t x y, a t y < b t x) :
    Continuous fun t => gapBesideLeft S' (b t) (a t) (hb t) (h t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed
    (X := (markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane).fam)
    (Y := (markedPair (unmarked S') markedPlane).fam) ![0, 1, 1]
    (fun t => joinLastComponent (𝟙 _) (ringIn (a t))
      (markedEnd (planeRadial (b t) (hb t)) (toContinuousMap_planeRadial_zero _)))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne ((disjoint_markedEnd_ringIn (hb t) (h t)).symm.ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩)]
  · fin_cases i
    exacts [continuous_const,
      ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ hac).prodMk continuous_const)).subtype_mk _,
      hbc.subtype_mk _]

/-- A punctured plane glued to the punctured surface by radial maps, next to the marked plane. -/
def gapBesideRight (β a : IncreasingMap) (hβ : β.FixesNonpos) (h : ∀ x y, β y < a x) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  joinFirst (unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial β hβ))) (ringOut hr a) (𝟙 _)
    (disjoint_radialPush_ringOut hr hβ h) (fun _ hq => absurd hq (Finset.notMem_empty _))
    (hits_id _)

theorem continuous_gapBesideRight {T : Type*} [TopologicalSpace T] (β a : T → IncreasingMap)
    (hβ : ∀ t, (β t).FixesNonpos) (hβc : Continuous fun q : T × ℝ => β q.1 q.2)
    (hac : Continuous fun q : T × ℝ => a q.1 q.2) (h : ∀ t x y, β t y < a t x) :
    Continuous fun t => gapBesideRight hr (β t) (a t) (hβ t) (h t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed
    (X := (markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane).fam)
    (Y := (markedPair (unmarked S') markedPlane).fam) ![0, 0, 1]
    (fun t => joinFirstComponent
      (unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial (β t) (hβ t))))
      (ringOut hr (a t)) (𝟙 _))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Fam.sigma_mk_ne ((disjoint_radialPush_ringOut hr (hβ t) (h t)).ne_of_mem
        ⟨x, rfl⟩ ⟨x', rfl⟩),
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _]
  · fin_cases i
    exacts [(continuous_unmarkedFunctor_map _ _).comp
        (continuous_radialPush hr _ (continuousOn_ofRadial _ hβ hβc)),
      (continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
        ((continuous_radialPunctured _ hac).prodMk continuous_const)),
      continuous_const]
where
  continuousOn_ofRadial {T : Type _} [TopologicalSpace T] (β : T → IncreasingMap)
      (hβ : ∀ t, (β t).FixesNonpos) (hβc : Continuous fun q : T × ℝ => β q.1 q.2) :
      ContinuousOn (fun q : T × ℂ => (RadialDepth.ofRadial (β q.1) (hβ q.1)).depth q.2)
        (univ ×ˢ {0}ᶜ) :=
    hβc.comp_continuousOn (continuousOn_fst.prodMk
      ((Real.continuousOn_log.comp continuous_norm.continuousOn
        fun z hz => norm_ne_zero_iff.2 hz).neg.comp continuousOn_snd fun q hq => hq.2))

/-! ### The models -/

theorem hits_pairMu {b : IncreasingMap} (hb : ExtendsToOrigin b) :
    ∀ q ∈ (ofChart e).marks, q ∈ range (MarkedPointSurface.forget.map
      (muInner e (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb))) := fun _ hq =>
  ⟨ModelDisk.ofPlane 0, ((forget_map_comp_apply _ e _).trans
    (congrArg ((Surface.forget false).map e) (toContinuousMap_planeRadial_zero hb))).trans
      (Finset.mem_singleton.1 hq).symm⟩

/-- The pushed punctured surface and the shrunk marked plane in the marked surface. -/
def pairMu (β b : IncreasingMap) (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h : ∀ x y, β y < b x) : markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e) :=
  pairTo (muOuter hr (RadialDepth.ofRadial β hβ))
    (muInner e (planeRadial b hb) (toContinuousMap_planeRadial_zero hb))
    (disjoint_muOuter_muInner_radial hr hβ hb h) fun q hq => Or.inr (hits_pairMu hb q hq)

/-- **The model of a gap.** -/
def gapIncl (n : ℕ) : markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e) :=
  pairMu hr (outerAt n) (innerAt n) (fixesNonpos_outerAt n) (extendsToOrigin_innerAt n)
    (outerAt_lt_innerAt n)

theorem ringIn_muInner (a b : IncreasingMap) (hb : ExtendsToOrigin b) :
    ringIn a ≫ muInner e (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb) =
      ringMu e (a.comp b) := by
  refine Subtype.ext ?_
  change (radialPunctured a ≫ puncturedIncl) ≫ planeRadial b hb ≫ e =
    (radialPunctured (a.comp b) ≫ puncturedIncl) ≫ e
  rw [radialPunctured_comp, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% (puncturedIncl_planeRadial hb)]

theorem markedEnd_muInner {b b' : IncreasingMap} (hb : ExtendsToOrigin b)
    (hb' : ExtendsToOrigin b') :
    markedEnd (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb) ≫
        muInner e (planeRadial b' hb') (toContinuousMap_planeRadial_zero hb') =
      muInner e (planeRadial (b.comp b') (hb.comp hb'))
        (toContinuousMap_planeRadial_zero _) :=
  Subtype.ext ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ e) (planeRadial_comp hb hb').symm))

theorem radialPush_comp {β β' : IncreasingMap} (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos) :
    radialPush hr (RadialDepth.ofRadial β hβ) ≫ radialPush hr (RadialDepth.ofRadial β' hβ') =
      radialPush hr (RadialDepth.ofRadial (β.comp β') (hβ.comp hβ')) :=
  (radialPush_postcomp hr _ _ hβ').symm.trans (congrArg (radialPush hr) (RadialDepth.ext rfl))

theorem radialPush_muOuter {β β' : IncreasingMap} (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos) :
    unmarkedFunctor.map (radialPush hr (RadialDepth.ofRadial β hβ)) ≫
        muOuter hr (RadialDepth.ofRadial β' hβ') =
      muOuter hr (RadialDepth.ofRadial (β.comp β') (hβ.comp hβ')) :=
  Subtype.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (radialPush_comp hr hβ hβ')))

theorem ringOut_muOuter (a β : IncreasingMap) (hβ : β.FixesNonpos) :
    ringOut hr a ≫ muOuter hr (RadialDepth.ofRadial β hβ) = ringMu e (a.comp β) := by
  refine Subtype.ext ?_
  change (radialPunctured a ≫ punctureChart hr) ≫
      radialPush hr (RadialDepth.ofRadial β hβ) ≫ j =
    (radialPunctured (a.comp β) ≫ puncturedIncl) ≫ e
  rw [Category.assoc, reassoc_of% (punctureChart_radialPush_ofRadial hr β hβ),
    punctureChart_comp, radialPunctured_comp, Category.assoc, Category.assoc]

/-- Gluing to the marked plane, in a model, is three layers. -/
theorem gapBesideLeft_pairMu {b a β b' : IncreasingMap} (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) (hβ : β.FixesNonpos) (hb' : ExtendsToOrigin b')
    (h' : ∀ x y, β y < b' x) :
    gapBesideLeft S' b a hb h ≫ pairMu hr β b' hβ hb' h' =
      layersMu hr β (a.comp b') (b.comp b') hβ (hb.comp hb')
        (fun x y => h' (a x) y) fun x y => b'.strictMono (h x y) :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by
    fin_cases i
    · exact tripleInr_congr (congrArg Subtype.val (Category.id_comp _))
    · exact tripleInr_congr (congrArg Subtype.val (ringIn_muInner a b' hb'))
    · exact tripleInr_congr (congrArg Subtype.val (markedEnd_muInner hb hb'))))

/-- Gluing to the punctured surface, in a model, is three layers. -/
theorem gapBesideRight_pairMu {β a β' b : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β y < a x) (hβ' : β'.FixesNonpos) (hb : ExtendsToOrigin b)
    (h' : ∀ x y, β' y < b x) :
    gapBesideRight hr β a hβ h ≫ pairMu hr β' b hβ' hb h' =
      layersMu hr (β.comp β') (a.comp β') b (hβ.comp hβ') hb
        (fun x y => β'.strictMono (h x y)) fun x y => h' x (a y) :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by
    fin_cases i
    · exact tripleInr_congr (congrArg Subtype.val (radialPush_muOuter hr hβ hβ'))
    · exact tripleInr_congr (congrArg Subtype.val (ringOut_muOuter hr a β' hβ'))
    · exact tripleInr_congr (congrArg Subtype.val (Category.id_comp _))))

/-- The map of an overlap to the model of the smaller gap. -/
def gapFst (S' : Surface.{u} false) {m n : ℕ} (h : m < n) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  gapBesideLeft S' (innerStep h) (ringInStep h) (extendsToOrigin_innerStep h)
    (ringInStep_lt_innerStep h)

/-- The map of an overlap to the model of the greater gap. -/
def gapSnd {m n : ℕ} (h : m < n) :
    markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  gapBesideRight hr (outerStep h) (ringOutStep h) (fixesNonpos_outerStep h)
    (outerStep_lt_ringOutStep h)

theorem gapFst_incl {m n : ℕ} (h : m < n) :
    gapFst S' h ≫ gapIncl hr m =
      layersMu hr (outerAt m) (ringAt m n h) (innerAt n) (fixesNonpos_outerAt m)
        (extendsToOrigin_innerAt n) (outerAt_lt_ringAt h) (ringAt_lt_innerAt h) :=
  (gapBesideLeft_pairMu hr _ _ _ _ _).trans
    (layersMu_congr hr rfl (ringInStep_comp h) (innerStep_comp h) _ _ _ _ _ _ _ _)

theorem gapSnd_incl {m n : ℕ} (h : m < n) :
    gapSnd hr h ≫ gapIncl hr n =
      layersMu hr (outerAt m) (ringAt m n h) (innerAt n) (fixesNonpos_outerAt m)
        (extendsToOrigin_innerAt n) (outerAt_lt_ringAt h) (ringAt_lt_innerAt h) :=
  (gapBesideRight_pairMu hr _ _ _ _ _).trans
    (layersMu_congr hr (outerStep_comp h) (ringOutStep_comp h) rfl _ _ _ _ _ _ _ _)

/-- **The models of two gaps agree on their overlap.** -/
theorem gap_square {m n : ℕ} (h : m < n) :
    gapFst S' h ≫ gapIncl hr m = gapSnd hr h ≫ gapIncl hr n :=
  (gapFst_incl hr h).trans (gapSnd_incl hr h).symm

/-! ### Four layers -/

theorem quadFirstAt_gapBesideLeft {b a b' a' : IncreasingMap} (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) (hb' : ExtendsToOrigin b') (h' : ∀ x y, a' y < b' x) :
    quadFirstAt S' b a hb h ≫ gapBesideLeft S' b' a' hb' h' =
      quadLeft S' (b.comp b') a' (a.comp b') (hb.comp hb') (fun x y => b'.strictMono (h x y))
        fun x y => h' (a x) y := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)
  · refine quadInr_congr ?_
    change (radialPunctured a ≫ puncturedIncl) ≫ planeRadial b' hb' =
      radialPunctured (a.comp b') ≫ puncturedIncl
    rw [Category.assoc, puncturedIncl_planeRadial, ← Category.assoc, ← radialPunctured_comp]
  · exact quadInr_congr (planeRadial_comp hb hb').symm

theorem quadMiddleAt_gapBesideLeft {a₁ a₂ b a : IncreasingMap} (h : ∀ x y, a₁ y < a₂ x)
    (hb : ExtendsToOrigin b) (h' : ∀ x y, a y < b x) :
    quadMiddleAt S' a₁ a₂ h ≫ gapBesideLeft S' b a hb h' =
      quadLeft S' b (a₁.comp a) (a₂.comp a) hb (fun x y => h' x (a₂ y))
        fun x y => a.strictMono (h x y) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have key : ∀ c : IncreasingMap, radialPunctured.{u} c ≫ radialPunctured a ≫ puncturedIncl =
      radialPunctured (c.comp a) ≫ puncturedIncl := fun c => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (key _)
  · exact quadInr_congr (key _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadSecondAt_gapBesideRight {β a β' a' : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β y < a x) (hβ' : β'.FixesNonpos) (h' : ∀ x y, β' y < a' x) :
    quadSecondAt hr β a hβ h ≫ gapBesideRight hr β' a' hβ' h' =
      quadRight hr (β.comp β') (a.comp β') a' (hβ.comp hβ') (fun x y => β'.strictMono (h x y))
        fun x y => h' x (a y) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr (radialPush_comp hr hβ hβ')
  · refine quadInr_congr ?_
    change (radialPunctured a ≫ punctureChart hr) ≫
        radialPush hr (RadialDepth.ofRadial β' hβ') =
      radialPunctured (a.comp β') ≫ punctureChart hr
    rw [Category.assoc, punctureChart_radialPush_ofRadial, ← Category.assoc, radialPunctured_comp]
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (Category.id_comp _)

theorem quadMiddleAt_gapBesideRight {a₁ a₂ β a : IncreasingMap} (h : ∀ x y, a₁ y < a₂ x)
    (hβ : β.FixesNonpos) (h' : ∀ x y, β y < a x) :
    quadMiddleAt S' a₁ a₂ h ≫ gapBesideRight hr β a hβ h' =
      quadRight hr β (a₁.comp a) (a₂.comp a) hβ (fun x y => h' (a₁ x) y)
        fun x y => a.strictMono (h x y) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  have key : ∀ c : IncreasingMap, radialPunctured c ≫ radialPunctured a ≫ punctureChart hr =
      radialPunctured (c.comp a) ≫ punctureChart hr := fun c => by
    rw [radialPunctured_comp, Category.assoc]
  fin_cases i
  · exact quadInr_congr (Category.id_comp _)
  · exact quadInr_congr (key _)
  · exact quadInr_congr (key _)
  · exact quadInr_congr (Category.id_comp _)

/-- Gluings on the two sides commute. -/
theorem quadFirstAt_gapBesideRight {b a β a' : IncreasingMap} (hb : ExtendsToOrigin b)
    (h : ∀ x y, a y < b x) (hβ : β.FixesNonpos) (h' : ∀ x y, β y < a' x) :
    quadFirstAt S' b a hb h ≫ gapBesideRight hr β a' hβ h' =
      quadSecondAt hr β a' hβ h' ≫ gapBesideLeft S' b a hb h := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact quadInr_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact quadInr_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact quadInr_congr ((Category.comp_id _).trans (Category.id_comp _).symm)

section Steps

variable {i l k : ℕ} (h : i < l) (h' : l < k)

theorem ringStep_lt_ringStep (x y : ℝ) :
    ringStep h (h.trans h') le_rfl h'.le y < ringStep h' (h.trans h') h.le le_rfl x := by
  refine (ringAt i k (h.trans h')).strictMono.lt_iff_lt.1 ?_
  rw [← IncreasingMap.comp_apply, ← IncreasingMap.comp_apply, ringStep_comp, ringStep_comp]
  exact ringAt_lt_ringAt h h' x y

theorem innerStep_trans :
    (innerStep h').comp (innerStep h) = innerStep (h.trans h') :=
  comp_right_cancel (c := innerAt i) (by
    rw [IncreasingMap.comp_assoc, innerStep_comp, innerStep_comp, innerStep_comp])

theorem outerStep_trans :
    (outerStep h).comp (outerStep h') = outerStep (h.trans h') :=
  comp_right_cancel (c := outerAt k) (by
    rw [IncreasingMap.comp_assoc, outerStep_comp, outerStep_comp, outerStep_comp])

theorem ringStep_ringInStep_left :
    (ringStep h (h.trans h') le_rfl h'.le).comp (ringInStep (h.trans h')) = ringInStep h :=
  comp_right_cancel (c := innerAt i) (by
    rw [IncreasingMap.comp_assoc, ringInStep_comp, ringStep_comp, ringInStep_comp])

theorem ringStep_ringInStep_right :
    (ringStep h' (h.trans h') h.le le_rfl).comp (ringInStep (h.trans h')) =
      (ringInStep h').comp (innerStep h) :=
  comp_right_cancel (c := innerAt i) (by
    rw [IncreasingMap.comp_assoc, ringInStep_comp, ringStep_comp, IncreasingMap.comp_assoc,
      innerStep_comp, ringInStep_comp])

theorem ringStep_ringOutStep_left :
    (ringStep h (h.trans h') le_rfl h'.le).comp (ringOutStep (h.trans h')) =
      (ringOutStep h).comp (outerStep h') :=
  comp_right_cancel (c := outerAt k) (by
    rw [IncreasingMap.comp_assoc, ringOutStep_comp, ringStep_comp, IncreasingMap.comp_assoc,
      outerStep_comp, ringOutStep_comp])

theorem ringStep_ringOutStep_right :
    (ringStep h' (h.trans h') h.le le_rfl).comp (ringOutStep (h.trans h')) = ringOutStep h' :=
  comp_right_cancel (c := outerAt k) (by
    rw [IncreasingMap.comp_assoc, ringOutStep_comp, ringStep_comp, ringOutStep_comp])

/-- The common part of three models, in the overlap of the first two. -/
def gapQuadFirst (S' : Surface.{u} false) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadFirstAt S' (innerStep h') (ringInStep h') (extendsToOrigin_innerStep h')
    (ringInStep_lt_innerStep h')

/-- The common part of three models, in the overlap of the last two. -/
def gapQuadSecond :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadSecondAt hr (outerStep h) (ringOutStep h) (fixesNonpos_outerStep h)
    (outerStep_lt_ringOutStep h)

/-- The common part of three models, in the overlap of the outer two. -/
def gapQuadMiddle (S' : Surface.{u} false) :
    markedQuad (unmarked S') (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) markedPlane ⟶
      markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane :=
  quadMiddleAt S' (ringStep h (h.trans h') le_rfl h'.le) (ringStep h' (h.trans h') h.le le_rfl)
    (ringStep_lt_ringStep h h')

theorem gapQuad_fst :
    gapQuadMiddle h h' S' ≫ gapFst S' (h.trans h') = gapQuadFirst h' S' ≫ gapFst S' h :=
  (quadMiddleAt_gapBesideLeft _ _ _).trans ((quadLeft_congr (innerStep_trans h h').symm
    (ringStep_ringInStep_left h h') (ringStep_ringInStep_right h h') _ _ _ _ _ _).trans
      (quadFirstAt_gapBesideLeft _ _ _ _).symm)

theorem gapQuad_cross :
    gapQuadSecond hr h ≫ gapFst S' h' = gapQuadFirst h' S' ≫ gapSnd hr h :=
  (quadFirstAt_gapBesideRight hr _ _ _ _).symm

theorem gapQuad_snd :
    gapQuadMiddle h h' S' ≫ gapSnd hr (h.trans h') = gapQuadSecond hr h ≫ gapSnd hr h' :=
  (quadMiddleAt_gapBesideRight hr _ _ _).trans ((quadRight_congr hr (outerStep_trans h h').symm
    (ringStep_ringOutStep_left h h') (ringStep_ringOutStep_right h h') _ _ _ _ _ _).trans
      (quadSecondAt_gapBesideRight hr _ _ _ _).symm)

end Steps

end Bridge

end FactorizationHomology

end
