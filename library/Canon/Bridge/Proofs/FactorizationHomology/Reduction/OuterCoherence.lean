/-
The pentagon and the triangle of planes attached along a collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterData
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments

/-!
# Coherence of attachments along a collar

At a surface to which planes attach along a collar by straight isotopies, the two ways from three
planes attached in turn to their product attached, and those from a plane and then no plane, are
homotopic: all move through layers of the collar.

* `FactorizationHomology.Bridge.outerThrice_homotopic`, `outerLastNone_homotopic`: the homotopies.
* `punctureThrice`, `punctureLastNone`: the data at the puncture; `punctureThrice_homotopic`,
  `punctureLastNone_homotopic`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor IncreasingMap

/-! ### The layers -/

/-- Associativity beside a further plane, which is then attached. -/
def besideLayers (s : I) : CollarLayers 3 :=
  .four (((collarAssoc s).map 0).comp IncreasingMap.squeeze)
    (((collarAssoc s).map 1).comp IncreasingMap.squeeze)
    (((collarAssoc s).map 2).comp IncreasingMap.squeeze) beyond
    ((collarAssoc s).fixes.comp fixesNonpos_squeeze)
    (fun x y => IncreasingMap.squeeze.strictMono ((collarAssoc s).lt 0 1 (by decide) x y))
    (fun x y => IncreasingMap.squeeze.strictMono ((collarAssoc s).lt 1 2 (by decide) x y))
    fun _ y => squeeze_lt_beyond _ y

/-- Associativity after the first two planes are multiplied. -/
def productFirstLayers (s : I) : CollarLayers 3 :=
  .four ((collarAssoc s).map 0) (negExp.comp ((collarAssoc s).map 1))
    (IncreasingMap.exp.comp ((collarAssoc s).map 1)) ((collarAssoc s).map 2)
    (collarAssoc s).fixes (fun x _ => (collarAssoc s).lt 0 1 (by decide) x _)
    (fun x y => ((collarAssoc s).map 1).strictMono
      ((negExp_neg x).trans (IncreasingMap.exp_pos y)))
    fun _ y => (collarAssoc s).lt 1 2 (by decide) _ y

/-- The planes associated and then attached. -/
def multipliedLayers (t : I) : CollarLayers 3 :=
  .four IncreasingMap.squeeze ((assocStrip t 0).comp beyond) ((assocStrip t 1).comp beyond)
    ((assocStrip t 2).comp beyond) fixesNonpos_squeeze (fun x _ => squeeze_lt_beyond x _)
    (fun x y => beyond.strictMono ((assocStrip_lt t).1 x y))
    fun x y => beyond.strictMono ((assocStrip_lt t).2 x y)

/-- Associativity after the first plane is attached. -/
def firstThreeLayers (s : I) : CollarLayers 3 :=
  .four (IncreasingMap.squeeze.comp ((collarAssoc s).map 0))
    (beyond.comp ((collarAssoc s).map 0)) ((collarAssoc s).map 1) ((collarAssoc s).map 2)
    (fixesNonpos_squeeze.comp (collarAssoc s).fixes)
    (fun x y => ((collarAssoc s).map 0).strictMono (squeeze_lt_beyond x y))
    (fun _ y => (collarAssoc s).lt 0 1 (by decide) _ y)
    ((collarAssoc s).lt 1 2 (by decide))

/-- Associativity after the last two planes are multiplied. -/
def productLastLayers (s : I) : CollarLayers 3 :=
  .four ((collarAssoc s).map 0) ((collarAssoc s).map 1)
    (negExp.comp ((collarAssoc s).map 2)) (IncreasingMap.exp.comp ((collarAssoc s).map 2))
    (collarAssoc s).fixes ((collarAssoc s).lt 0 1 (by decide))
    (fun x _ => (collarAssoc s).lt 1 2 (by decide) x _)
    fun x y => ((collarAssoc s).map 2).strictMono
      ((negExp_neg x).trans (IncreasingMap.exp_pos y))

/-- A plane and no plane, associated and attached. -/
def addLastLayers (s : I) : CollarLayers 1 :=
  .two ((collarAssoc s).map 0) ((collarAssoc s).map 1) (collarAssoc s).fixes
    ((collarAssoc s).lt 0 1 (by decide))

/-- A plane beside no plane moved to itself and attached. -/
def multipliedUnitLayers (t : I) : CollarLayers 1 :=
  .two IncreasingMap.squeeze
    ((mix (unitInterval.symm t) IncreasingMap.id negExp).comp beyond) fixesNonpos_squeeze
    fun x _ => squeeze_lt_beyond x _

/-- A plane attached, with no plane after it moved to the identity. -/
def attachUnitLayers (t : I) : CollarLayers 1 :=
  .two (IncreasingMap.squeeze.comp (mix (unitInterval.symm t) IncreasingMap.id
      IncreasingMap.squeeze))
    (beyond.comp (mix (unitInterval.symm t) IncreasingMap.id IncreasingMap.squeeze))
    (fixesNonpos_squeeze.comp (fixesNonpos_id.mix fixesNonpos_squeeze _))
    fun x y => (mix (unitInterval.symm t) IncreasingMap.id IncreasingMap.squeeze).strictMono
      (squeeze_lt_beyond x y)

theorem continuous_collarAssoc_symm (i : Fin 3) {φ : I × ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun q : I × ℝ => (collarAssoc (unitInterval.symm q.1)).map i (φ q) :=
  (continuous_collarAssoc i).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk hφ)

theorem continuous_mix_symm (a b : IncreasingMap) {φ : I × ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun q : I × ℝ => mix (unitInterval.symm q.1) a b (φ q) :=
  (continuous_mix a b).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk hφ)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
  {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S)
  (hp : Surface.IsProperAtEnd c)
  {f : unmarked S ⟶ unmarked S} {g : plane ⟶ unmarked S}
  {hd : Disjoint (range (MarkedPointSurface.forget.map f))
    (range (MarkedPointSurface.forget.map g))}
  {hc : ∀ q ∈ (unmarked S).marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
    q ∈ range (MarkedPointSurface.forget.map g)}
  (α : Path (markedAttachBesideHom (unmarked S) f g hd hc ≫ pairTo f g hd hc)
    (besideMulHom (unmarked S) ≫ pairTo f g hd hc))
  (υ : Path (addEmpty (unmarked S) (Surface.plane false) ≫ pairTo f g hd hc)
    (𝟙 (markedOne (unmarked S))))
  (l : Path (pairTo f g hd hc) (pairTo f g hd hc))
  (hf : f = pushedSurface c hp IncreasingMap.squeeze fixesNonpos_squeeze)
  (hg : g = layerPlane c beyond)
  (hα : ∀ t, α t = tripleLayers c hp (collarAssoc (unitInterval.symm t)))

include hf hg in
theorem collarAssocQuad_attach (s : I) :
    collarAssocQuad c hp s ≫ pairTo f g hd hc = quadLayers c hp (besideLayers s) := by
  refine quadHom_comp (Y := markedPair (unmarked S) plane) (Z := markedOne (unmarked S))
    ![0, 0, 0, 1] (pairTo f g hd hc) (fun _ => (0 : Fin 1)) ⟨f, rfl, ?_⟩ ⟨f, rfl, ?_⟩
    ⟨f, rfl, ?_⟩ ⟨g, rfl, ?_⟩
  · subst hf
    exact pushedSurface_comp c hp _ _ _ _
  · subst hf
    exact layerPlane_pushedSurface c hp _ _ _
  · subst hf
    exact layerPlane_pushedSurface c hp _ _ _
  · subst hg
    exact Category.id_comp _

theorem mulFirstQuad_tripleLayers (s : I) :
    mulFirstQuad (unmarked S) ≫ tripleLayers c hp (collarAssoc s) =
      quadLayers c hp (productFirstLayers s) :=
  quadHom_comp (Y := markedTriple (unmarked S) plane plane) (Z := markedOne (unmarked S))
    ![0, 1, 1, 2] (tripleLayers c hp (collarAssoc s)) (fun _ => (0 : Fin 1))
    ⟨_, rfl, Category.id_comp _⟩ ⟨_, rfl, planeStrip_layerPlane c _ _⟩
    ⟨_, rfl, planeStrip_layerPlane c _ _⟩ ⟨_, rfl, Category.id_comp _⟩

include hf hg in
theorem planesAssocQuad_attach (t : I) :
    planesAssocQuad (unmarked S) t ≫ pairTo f g hd hc = quadLayers c hp (multipliedLayers t) := by
  refine quadHom_comp (Y := markedPair (unmarked S) plane) (Z := markedOne (unmarked S))
    ![0, 1, 1, 1] (pairTo f g hd hc) (fun _ => (0 : Fin 1)) ⟨f, rfl, ?_⟩ ⟨g, rfl, ?_⟩
    ⟨g, rfl, ?_⟩ ⟨g, rfl, ?_⟩
  · subst hf
    exact Category.id_comp _
  all_goals
    subst hg
    exact planeStrip_layerPlane c _ _

include hf hg in
theorem attachFirstQuad_tripleLayers (s : I) :
    attachFirstQuad f g hd hc ≫ tripleLayers c hp (collarAssoc s) =
      quadLayers c hp (firstThreeLayers s) := by
  refine quadHom_comp (Y := markedTriple (unmarked S) plane plane) (Z := markedOne (unmarked S))
    ![0, 0, 1, 2] (tripleLayers c hp (collarAssoc s)) (fun _ => (0 : Fin 1)) ⟨_, rfl, ?_⟩
    ⟨_, rfl, ?_⟩ ⟨_, rfl, Category.id_comp _⟩ ⟨_, rfl, Category.id_comp _⟩
  · subst hf
    exact pushedSurface_comp c hp _ _ _ _
  · subst hg
    exact layerPlane_pushedSurface c hp _ _ _

theorem mulLastQuad_tripleLayers (s : I) :
    mulLastQuad (unmarked S) ≫ tripleLayers c hp (collarAssoc s) =
      quadLayers c hp (productLastLayers s) :=
  quadHom_comp (Y := markedTriple (unmarked S) plane plane) (Z := markedOne (unmarked S))
    ![0, 1, 2, 2] (tripleLayers c hp (collarAssoc s)) (fun _ => (0 : Fin 1))
    ⟨_, rfl, Category.id_comp _⟩ ⟨_, rfl, Category.id_comp _⟩
    ⟨_, rfl, planeStrip_layerPlane c _ _⟩ ⟨_, rfl, planeStrip_layerPlane c _ _⟩

/-- **Three planes attached in turn along the collar: the two isotopies are homotopic.** -/
theorem outerThrice_homotopic :
    (outerThrice h hG β c hp hf hg α υ l hα).leftPath.Homotopic
      (outerThrice h hG β c hp hf hg α υ l hα).rightPath := by
  have hs : ∀ a : IncreasingMap, Continuous a := fun a => a.contDiff.continuous
  refine IsLayered.homotopic (F := quadLayers c hp) (a := besideLayers 1)
    (b := multipliedLayers 1) (continuous_quadLayers c hp) ?_ ?_
  · refine IsLayered.trans (b := besideLayers 0) ?_
      (IsLayered.trans (b := multipliedLayers 0) ?_ ?_)
    · refine isLayered_of_eval (fun t => besideLayers (unitInterval.symm t)) (fun i => ?_)
        (by simp) (by simp) fun t => ?_
      · fin_cases i
        exacts [(hs IncreasingMap.squeeze).comp (continuous_collarAssoc_symm 0 continuous_snd),
          (hs IncreasingMap.squeeze).comp (continuous_collarAssoc_symm 1 continuous_snd),
          (hs IncreasingMap.squeeze).comp (continuous_collarAssoc_symm 2 continuous_snd),
          (hs _).comp continuous_snd]
      · exact (pathPostcomp_apply _ _ _ _ _ t).trans
          (collarAssocQuad_attach (hc := hc) c hp hf hg _)
    · refine isLayered_of_eval (fun t => productFirstLayers (unitInterval.symm t)) (fun i => ?_)
        ?_ ?_ fun t => ?_
      · fin_cases i
        exacts [continuous_collarAssoc_symm 0 continuous_snd,
          continuous_collarAssoc_symm 1 ((hs _).comp continuous_snd),
          continuous_collarAssoc_symm 1 ((hs _).comp continuous_snd),
          continuous_collarAssoc_symm 2 continuous_snd]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [productFirstLayers, besideLayers, collarAssoc, CollarLayers.four,
            CollarLayers.three]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [productFirstLayers, multipliedLayers, collarAssoc, assocStrip, CollarLayers.four,
            CollarLayers.three]
      · exact (pathPrecomp_apply _ _ _ _ _ t).trans
          ((congrArg (mulFirstQuad (unmarked S) ≫ ·) (hα t)).trans
            (mulFirstQuad_tripleLayers c hp _))
    · refine isLayered_of_eval multipliedLayers (fun i => ?_) rfl rfl fun t => ?_
      · fin_cases i
        exacts [(hs _).comp continuous_snd, (hs beyond).comp (continuous_assocStrip 0),
          (hs beyond).comp (continuous_assocStrip 1), (hs beyond).comp (continuous_assocStrip 2)]
      · exact (pathPostcomp_apply _ _ _ _ _ t).trans
          (planesAssocQuad_attach (hc := hc) c hp hf hg _)
  · refine IsLayered.trans (b := productLastLayers 1) ?_ (IsLayered.cast ?_ _ _)
    · refine isLayered_of_eval (fun t => firstThreeLayers (unitInterval.symm t)) (fun i => ?_)
        ?_ ?_ fun t => ?_
      · fin_cases i
        exacts [continuous_collarAssoc_symm 0 ((hs _).comp continuous_snd),
          continuous_collarAssoc_symm 0 ((hs _).comp continuous_snd),
          continuous_collarAssoc_symm 1 continuous_snd,
          continuous_collarAssoc_symm 2 continuous_snd]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [firstThreeLayers, besideLayers, collarAssoc, CollarLayers.four,
            CollarLayers.three]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [firstThreeLayers, productLastLayers, collarAssoc, CollarLayers.four,
            CollarLayers.three]
      · exact (pathPrecomp_apply _ _ _ _ _ t).trans
          ((congrArg (attachFirstQuad f g hd hc ≫ ·) (hα t)).trans
            (attachFirstQuad_tripleLayers c hp hf hg _))
    · refine isLayered_of_eval (fun t => productLastLayers (unitInterval.symm t)) (fun i => ?_)
        (by simp) ?_ fun t => ?_
      · fin_cases i
        exacts [continuous_collarAssoc_symm 0 continuous_snd,
          continuous_collarAssoc_symm 1 continuous_snd,
          continuous_collarAssoc_symm 2 ((hs _).comp continuous_snd),
          continuous_collarAssoc_symm 2 ((hs _).comp continuous_snd)]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [multipliedLayers, productLastLayers, collarAssoc, assocStrip, CollarLayers.four,
            CollarLayers.three]
      · exact (pathPrecomp_apply _ _ _ _ _ t).trans
          ((congrArg (mulLastQuad (unmarked S) ≫ ·) (hα t)).trans
            (mulLastQuad_tripleLayers c hp _))

theorem addLastPlane_tripleLayers (s : I) :
    addLastPlane (unmarked S) ≫ tripleLayers c hp (collarAssoc s) =
      pairLayers c hp (addLastLayers s) :=
  markedHom_ext fun i => by
    fin_cases i
    exacts [inrComponent_congr (X := markedPair (unmarked S) plane) (Y := markedOne (unmarked S))
        (0 : Fin 2) (0 : Fin 1) (Category.id_comp _),
      inrComponent_congr (X := markedPair (unmarked S) plane) (Y := markedOne (unmarked S))
        (1 : Fin 2) (0 : Fin 1) (Category.id_comp _)]

include hf hg in
theorem planesUnitPair_attach (t : I) :
    planesUnitPair (unmarked S) t ≫ pairTo f g hd hc =
      pairLayers c hp (multipliedUnitLayers t) := by
  subst hf hg
  exact (pairMap_pairTo _ _ _ _ _ _ _ _ (disjoint_comp _ _ hd)
    fun _ hq => absurd hq (Finset.notMem_empty _)).trans
      (pairTo_congr (Category.id_comp _) (planeStrip_layerPlane c _ _) _ _ _ _)

include hf hg in
theorem attach_pushedOne (a : IncreasingMap) (ha : a.FixesNonpos) (P : CollarLayers 1)
    (h₀ : P.map 0 = IncreasingMap.squeeze.comp a) (h₁ : P.map 1 = beyond.comp a) :
    pairTo f g hd hc ≫ pushedOne c hp a ha = pairLayers c hp P := by
  subst hf hg
  exact markedHom_ext fun i => by
    fin_cases i
    exacts [inrComponent_congr (X := markedPair (unmarked S) plane) (Y := markedOne (unmarked S))
        (0 : Fin 2) (0 : Fin 1) ((pushedSurface_comp c hp _ _ _ _).trans
          (pushedSurface_congr c hp h₀.symm _ _)),
      inrComponent_congr (X := markedPair (unmarked S) plane) (Y := markedOne (unmarked S))
        (1 : Fin 2) (0 : Fin 1) ((layerPlane_pushedSurface c hp _ _ _).trans
          (congrArg (layerPlane c) h₁.symm))]

include hf hg hα in
/-- **A plane and then no plane attached along the collar: the two isotopies are homotopic.** -/
theorem outerLastNone_homotopic
    (hυ : ∀ t, υ t = pushedOne c hp (mix (unitInterval.symm t) IncreasingMap.id
      IncreasingMap.squeeze) (fixesNonpos_id.mix fixesNonpos_squeeze _)) :
    (outerLastNone h hG β α υ l).leftPath.Homotopic (outerLastNone h hG β α υ l).rightPath := by
  have hs : ∀ a : IncreasingMap, Continuous a := fun a => a.contDiff.continuous
  refine IsLayered.homotopic (F := pairLayers c hp) (a := addLastLayers 1)
    (b := multipliedUnitLayers 1) (continuous_pairLayers c hp) ?_ ?_
  · refine IsLayered.trans (b := addLastLayers 0) ?_ ?_
    · refine isLayered_of_eval (fun t => addLastLayers (unitInterval.symm t)) (fun i => ?_)
        (by simp) (by simp) fun t => ?_
      · fin_cases i
        exacts [continuous_collarAssoc_symm 0 continuous_snd,
          continuous_collarAssoc_symm 1 continuous_snd]
      · exact (pathPrecomp_apply _ _ _ _ _ t).trans
          ((congrArg (addLastPlane (unmarked S) ≫ ·) (hα t)).trans
            (addLastPlane_tripleLayers c hp _))
    · refine isLayered_of_eval multipliedUnitLayers (fun i => ?_) ?_ rfl fun t => ?_
      · fin_cases i
        exacts [(hs _).comp continuous_snd,
          (hs beyond).comp (continuous_mix_symm _ _ continuous_snd)]
      · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
        fin_cases i <;>
          simp [multipliedUnitLayers, addLastLayers, collarAssoc, CollarLayers.two,
            CollarLayers.three]
      · exact (pathPostcomp_apply _ _ _ _ _ t).trans (planesUnitPair_attach (hc := hc) c hp hf hg _)
  · refine IsLayered.cast ?_ _ _
    refine isLayered_of_eval attachUnitLayers (fun i => ?_) ?_ ?_ fun t => ?_
    · fin_cases i
      exacts [continuous_mix_symm _ _ ((hs _).comp continuous_snd),
        continuous_mix_symm _ _ ((hs _).comp continuous_snd)]
    · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
      fin_cases i <;>
        simp [attachUnitLayers, addLastLayers, collarAssoc, CollarLayers.two, CollarLayers.three]
    · refine CollarLayers.ext fun i => IncreasingMap.ext fun x => ?_
      fin_cases i <;>
        simp [attachUnitLayers, multipliedUnitLayers, CollarLayers.two]
    · exact (pathPrecomp_apply _ _ _ _ _ t).trans
        ((congrArg (pairTo f g hd hc ≫ ·) (hυ t)).trans
          (attach_pushedOne c hp hf hg _ _ _ rfl rfl))

section Puncture

variable {T : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ T} {j : S ⟶ T}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem mix_symm_eq (t : I) (a b : IncreasingMap) :
    mix (unitInterval.symm t) a b = mix t b a :=
  IncreasingMap.ext fun x => by
    simp only [mix_apply, unitInterval.coe_symm_eq]
    ring

theorem insHom_pushed :
    unmarkedFunctor.map
          (radialPush hr (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)) =
        pushedSurface (chartCollar hr) (isProperAtEnd_chartCollar hr) IncreasingMap.squeeze
          fixesNonpos_squeeze ∧
      unmarkedFunctor.map (westAttach ≫ punctureChart hr) = layerPlane (chartCollar hr) beyond :=
  ⟨congrArg unmarkedFunctor.map (insHom_components hr).1,
    congrArg unmarkedFunctor.map (insHom_components hr).2⟩

theorem insAssocPath_apply (t : I) :
    insAssocPath hr t = tripleLayers (chartCollar hr) (isProperAtEnd_chartCollar hr)
      (collarAssoc (unitInterval.symm t)) :=
  (insStrips_congr hr (mix_symm_eq t _ _).symm (mix_symm_eq t _ _).symm
    (mix_symm_eq t _ _).symm _ (fun x y => (assocOrder_lt t x y).1)
    (fun x y => (assocOrder_lt t x y).2) (collarAssoc (unitInterval.symm t)).fixes
    ((collarAssoc (unitInterval.symm t)).lt 0 1 (by decide))
    ((collarAssoc (unitInterval.symm t)).lt 1 2 (by decide)) :)

theorem insUnitPath_apply (t : I) :
    insUnitPath hr t = pushedOne (chartCollar hr) (isProperAtEnd_chartCollar hr)
      (mix (unitInterval.symm t) IncreasingMap.id IncreasingMap.squeeze)
      (fixesNonpos_id.mix fixesNonpos_squeeze _) :=
  markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact inrComponent_congr (X := markedOne (unmarked S)) (Y := markedOne (unmarked S))
      (0 : Fin 1) (0 : Fin 1) (pushedSurface_congr _ _ (mix_symm_eq t _ _).symm _ _)

/-- Three planes attached in turn at the puncture. -/
def punctureThrice : (punctureSite h hG hr).ThriceData :=
  outerThrice h hG planesBraidPath (chartCollar hr) (isProperAtEnd_chartCollar hr)
    (insHom_pushed hr).1 (insHom_pushed hr).2 (insAssocPath hr) (insUnitPath hr) (insLoopPath hr)
    (insAssocPath_apply hr)

/-- A plane and then no plane attached at the puncture. -/
def punctureLastNone : (punctureSite h hG hr).LastNoneData :=
  outerLastNone h hG planesBraidPath (insAssocPath hr) (insUnitPath hr) (insLoopPath hr)

/-- **Three planes attached in turn at the puncture: the two isotopies are homotopic.** -/
theorem punctureThrice_homotopic :
    (punctureThrice h hG hr).leftPath.Homotopic (punctureThrice h hG hr).rightPath :=
  outerThrice_homotopic h hG planesBraidPath (chartCollar hr) (isProperAtEnd_chartCollar hr)
    (insAssocPath hr) (insUnitPath hr) (insLoopPath hr) (insHom_pushed hr).1 (insHom_pushed hr).2
    (insAssocPath_apply hr)

/-- **A plane and then no plane attached at the puncture: the two isotopies are homotopic.** -/
theorem punctureLastNone_homotopic :
    (punctureLastNone h hG hr).leftPath.Homotopic (punctureLastNone h hG hr).rightPath :=
  outerLastNone_homotopic h hG planesBraidPath (chartCollar hr) (isProperAtEnd_chartCollar hr)
    (insAssocPath hr) (insUnitPath hr) (insLoopPath hr) (insHom_pushed hr).1 (insHom_pushed hr).2
    (insAssocPath_apply hr) (insUnitPath_apply hr)

end Puncture

end FactorizationHomology.Bridge

end
