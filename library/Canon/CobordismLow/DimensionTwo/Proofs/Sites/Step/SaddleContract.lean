import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# Contracting saddles onto standard patches

Once the intervals of a family of saddles are zoomed onto the centres, a positive chart is
intrinsic over them.  In its coordinates the positions move to standard ones, the frames are read
closer and closer to the centre and the labels move linearly to the first coordinates of the
frame at the centre.  All along these are families of saddles of the same part and slots, natural
in the simplices, and they end in moving models with constant frames.

## Main definitions

* `CobordismLow.Sites.FoldChart.contractPatches`, `contractTag`: the moving patches and labels.
* `CobordismLow.Sites.saddleContraction`: the deformation.

## Main results

* `CobordismLow.Sites.isHomotopic_saddleShrink_endModel`: zoomed families deform to models.
* `CobordismLow.Sites.isWeakEquivalence_saddleDirections`: the directions are an equivalence.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- Intervals around a moving saddle pulled back are such intervals. -/
theorem IsSaddleGrid.comap {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin 2 → ℕ}
    {D : MovingGrid P k} {μ : ℝ × P → ℝ} {c : P → ℝ} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (h : IsSaddleGrid D μ c θ) (f : C(Q, P)) :
    IsSaddleGrid (D.comap f) (fun z : ℝ × Q ↦ μ (z.1, f z.2)) (fun q ↦ c (f q)) θ where
  smooth := (h.smooth.pullback f.continuous).mono fun _ _ ↦ trivial
  concave q := h.concave (f q)
  deriv_centre q := h.deriv_centre (f q)
  slots q := h.slots (f q)
  ends := h.ends
  le q := h.le (f q)

namespace FoldChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : FoldChart σ) (β : Fin m)

/-- A point of the plane over the end grid is in the chart, where the profile is above the lower
end of the old box. -/
theorem mem_dom_of_mem_endGrid {u : Fin 2 → ℝ} {s : Canon.TopologicalSimplex a.len}
    (h : foldTimes 1 C.profile (u, s) ∈ C.endGrid.span s) :
    (u, s) ∈ C.dom ∧ (σ.family.intervals 1).lo 0 s < C.profile (u 0, s) := by
  refine ⟨C.mem_dom_iff.2 fun r ↦ ?_,
    C.lt_profile_of_mem_zoomGrid (Ioo_subset_Icc_self (h 0) :)⟩
  obtain ⟨h₀, h₁⟩ := C.zoomGrid_span_bounds (s, 1) r
  have := h r
  fin_cases r
  · exact ⟨h₀.trans_lt this.1, this.2.trans_le h₁⟩
  · exact ⟨h₀.trans_lt this.1, this.2.trans_le h₁⟩

/-- The region of the chart over the end grid. -/
def endDomain : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
  {q | foldTimes 1 C.profile q ∈ C.endGrid.span q.2}

/-- Over the end grid the times of the chart are those of the model. -/
theorem time_of_mem_endDomain {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ C.endDomain) : (C.map q).2 = foldTimes 1 C.profile q :=
  have hd := (C.mem_dom_of_mem_endGrid (u := q.1) (s := q.2) hq).1
  funext (Fin.forall_fin_two.2
    ⟨(C.times _ hd).1, (C.times _ hd).2.trans (by simp [foldTimes])⟩)

/-- The chart over the end grid, as a patch. -/
abbrev endPatch : Patches (Canon.TopologicalSimplex a.len) 2 m where
  num := 1
  coords := C.size
  label _ := β
  dom _ := C.endDomain
  param _ := C.map
  frame _ := C.frameCoord

/-- The region of the contraction. -/
def contractDomain : Set ((Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :=
  {q | (q.1, q.2.1) ∈ C.endDomain}

/-- The contracted point. -/
def contractPoint (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len :=
  (foldContraction C.profile C.centre q.2.2 (q.1, q.2.1), q.2.1)

/-- The moving patch: positions moved to the standard ones, frames read at the contracted
point. -/
abbrev contractPatches : Patches (Canon.TopologicalSimplex a.len × unitInterval) 2 m :=
  (C.endPatch β).moved fun _ q ↦ C.frameCoord (C.contractPoint q)

/-- The moving label: it ends at the first coordinates of the frame at the centre. -/
def contractTag (_ : Fin 1) (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    ℝ × ℝ :=
  (1 - (q.2.2 : ℝ)) • C.labelCoord (C.contractPoint q) +
    (q.2.2 : ℝ) • (C.centreFrame q.2.1 0 0, C.centreFrame q.2.1 1 0)

section Saddle

variable {β} {θ : ∀ i, Fin (k i + 1) →o Fin 2} (h : IsSaddleAt β θ σ)

include h in
/-- The end grid is one around the saddle. -/
theorem isSaddleGrid_endGrid : IsSaddleGrid C.endGrid C.profile C.centre θ :=
  C.isSaddleGrid_zoomGrid (h.slot_centrePoint C)

include C h in
/-- The member is one connected piece of the part of its centre. -/
theorem mem_part_iff (γ : Fin m) (p : Point 2 a.len) :
    p ∈ σ.family.part γ ↔ p ∈ σ.family.total ∧ γ = β := by
  have key : ∀ {p : Point 2 a.len}, p ∈ σ.family.total → p ∈ σ.family.part β := fun {p} hp ↦ by
    obtain ⟨u, hu, he⟩ := C.exists_point_eq hp
    set s := p.2
    have hslice : {v | (v, s) ∈ C.dom} = foldBox σ.family 1 C.profile s :=
      Set.ext fun v ↦ C.mem_dom_iff
    have : ContractibleSpace {v | (v, s) ∈ C.dom} := by
      rw [hslice]
      exact contractibleSpace_foldBox (Or.inl rfl) C.smooth
        (fun x _ hx ↦ (C.eq_centre hx).symm ▸ (C.centre_mem_box s).2)
        ⟨C.centre s, C.centre_mem_box s⟩
    let f : {v | (v, s) ∈ C.dom} → σ.family.total := fun v ↦ ⟨C.point (v.1, s), C.point_mem v.2⟩
    have hf : Continuous f := ((continuous_inclPoint C.size).comp
      ((C.isPatch.smooth.continuousOn.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun v ↦ v.2).prodMk
          continuous_const)).subtype_mk _
    have e := ((Tower.isLocallyConstant_labelAt σ.family).comp_continuous
      hf).apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨![C.centre s, 0], C.centre_mem s⟩
    have hc : Tower.labelAt σ.family (f ⟨![C.centre s, 0], C.centre_mem s⟩) = β :=
      Tower.labelAt_eq (h.mem_part _ (C.centrePoint_mem s))
    have := Tower.mem_part_labelAt σ.family (f ⟨u, hu⟩)
    rw [show Tower.labelAt σ.family (f ⟨u, hu⟩) = β from e.trans hc] at this
    exact he ▸ this
  refine ⟨fun hp ↦ ⟨σ.family.mem_total_of_mem_part hp, ?_⟩, fun ⟨hp, e⟩ ↦ e ▸ key hp⟩
  by_contra hne
  exact disjoint_left.1 (σ.family.disjoint hne) hp (key (σ.family.mem_total_of_mem_part hp))

include h in
/-- The contracted point is in the chart, where the profile is above the lower end of the old
box. -/
theorem contractPoint_mem {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : q ∈ C.contractDomain) : C.contractPoint q ∈ C.dom ∧
      (σ.family.intervals 1).lo 0 q.2.1 < C.profile ((C.contractPoint q).1 0, q.2.1) :=
  C.mem_dom_of_mem_endGrid (foldTimes_foldContraction_mem_span (q := (q.1, q.2.1)) C.smooth
    C.concave (C.deriv_centre _) ((C.isSaddleGrid_endGrid h).slots.mem_span
      (C.isSaddleGrid_endGrid h).ends _) hq _)

/-- The contracted point moves continuously. -/
theorem continuous_contractPoint : Continuous C.contractPoint :=
  ((continuous_foldContraction C.smooth C.concave C.continuous_centre).comp
    (f := fun q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      ((q.1, q.2.1), q.2.2)) (by fun_prop)).prodMk (by fun_prop)

include h in
/-- The labels move continuously. -/
theorem continuousOn_contractTag (i : Fin 1) :
    ContinuousOn (C.contractTag i) C.contractDomain := by
  have h₀ : ContinuousOn (fun q ↦ C.labelCoord (C.contractPoint q)) C.contractDomain :=
    C.continuousOn_labelCoord.comp C.continuous_contractPoint.continuousOn fun q hq ↦
      (C.contractPoint_mem h hq).1
  have h₁ : Continuous fun q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      (C.centreFrame q.2.1 0 0, C.centreFrame q.2.1 1 0) := by
    have := C.continuous_centreFrame
    fun_prop
  have hw : Continuous fun q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      (q.2.2 : ℝ) := by fun_prop
  exact ((continuous_const.sub hw).continuousOn.smul h₀).add (hw.smul h₁).continuousOn

include h in
/-- The chart over the end grid has the intervals, frames and times of a moving model. -/
theorem isFoldModel_endGrid :
    IsFoldModel C.endGrid C.profile 1 C.frameCoord (some β) :=
  (C.isSaddleGrid_endGrid h).isFoldModel
    (C.continuousOn_frameCoord.mono fun _ hq ↦ (C.mem_dom_of_mem_endGrid hq).1)
    (fun _ hq ↦ C.linearIndependent_frameCoord (C.mem_dom_of_mem_endGrid hq).1) β

/-- The positions of the chart are bounded. -/
theorem isBounded_positions :
    Bornology.IsBounded ((fun q ↦ (C.map q).1) '' C.dom) := by
  refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
  refine ((Bornology.forall_isBounded_image_eval_iff.2
    σ.family.isBordismFamily_total.bounded) (j : ℕ)).subset ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨_, ⟨C.point q, C.point_mem hq, rfl⟩, ?_⟩
  simp only [Function.eval, point, inclPoint_eq]
  rw [show C.map q = ((C.map q).1, (C.map q).2) from rfl, inclLinear_fst_apply, dif_pos j.2]

include h in
/-- The chart over the end grid is placed in it. -/
theorem isPlaced_endPatch : (C.endPatch β).IsPlaced C.endGrid := by
  have hM := (C.isFoldModel_endGrid h).isPlaced
  have hsub : C.endDomain ⊆ C.dom := fun q hq ↦ (C.mem_dom_of_mem_endGrid hq).1
  refine
    { isOpen := fun _ ↦ (C.isFoldModel_endGrid h).isOpen_dom
      smooth := fun _ ↦ C.isPatch.smooth.mono hsub
      continuousOn_frame := fun _ ↦ C.continuousOn_frameCoord.mono hsub
      inj := fun {s i i' u u'} hu hu' e ↦ ⟨Subsingleton.elim (α := Fin 1) i i', (Prod.ext_iff.1
        (C.isPatch.injOn (hsub hu) (hsub hu') (Prod.ext e rfl))).1⟩
      injective_deriv := fun hq ↦ C.isPatch.injective_fibreDeriv _ (hsub hq)
      frame_indep := fun hq ↦ C.linearIndependent_frameCoord (hsub hq)
      mem_span := fun {i q} hq ↦ by
        show (C.map q).2 ∈ _
        rw [C.time_of_mem_endDomain hq]
        exact hq
      proper := fun _ K hK hKbox ↦ ?_
      bounded := fun _ ↦ C.isBounded_positions.subset (image_mono hsub)
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · convert hM.proper ⟨0, Nat.zero_lt_one⟩ K hK hKbox using 1
    refine Set.ext fun q ↦ and_congr_right fun hq ↦ ?_
    show ((C.map q).2, q.2) ∈ K ↔ (foldTimes 1 C.profile q, q.2) ∈ K
    rw [C.time_of_mem_endDomain hq]
  · change (C.map q).2 r ∈ _ at hj
    rw [C.time_of_mem_endDomain hq] at hj
    obtain ⟨v, hv⟩ := hM.regular (i := ⟨0, Nat.zero_lt_one⟩) hq r j hj w
    refine ⟨v, fun r' hr' ↦ (?_ : (fibreDeriv C.map q v).2 r' = _).trans (hv r' hr')⟩
    have hev : (fun x ↦ (C.map (x, q.2)).2) =ᶠ[𝓝 q.1] fun x ↦ foldTimes 1 C.profile (x, q.2) :=
      eventually_of_mem (((C.isFoldModel_endGrid h).isOpen_dom.preimage
        (Continuous.prodMk_left q.2)).mem_nhds hq) fun x hx ↦ C.time_of_mem_endDomain hx
    exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L v r')
      ((C.isPatch.smooth.hasFDerivAt (hsub hq)).snd.unique
        (((hM.smooth ⟨0, Nat.zero_lt_one⟩).hasFDerivAt hq).snd.congr_of_eventuallyEq hev))

include h in
/-- The moving patch is placed in the end grid. -/
theorem isPlaced_contract :
    (C.contractPatches β).IsPlaced (C.endGrid.comap ContinuousMap.fst) :=
  (C.isPlaced_endPatch h).moved (fun _ _ hq ↦ congrFun (C.time_of_mem_endDomain hq) 0)
    (fun _ ↦ C.continuousOn_frameCoord.comp C.continuous_contractPoint.continuousOn fun _ hq ↦
      (C.contractPoint_mem h hq).1)
    fun hq ↦ C.linearIndependent_frameCoord (C.contractPoint_mem h hq).1

include h in
/-- The moving patch is one of saddles. -/
theorem isSaddlePatch_contract : IsSaddlePatch (C.contractPatches β) 0
    (fun z : ℝ × (Canon.TopologicalSimplex a.len × unitInterval) ↦ C.profile (z.1, z.2.1))
    (fun p ↦ C.centre p.1) where
  eq i := Subsingleton.elim (α := Fin 1) i 0
  smooth := ((C.isSaddleGrid_endGrid h).comap ContinuousMap.fst).smooth
  concave p := C.concave p.1
  time_eq q hq := C.time_of_mem_endDomain (q := (q.1, q.2.1)) hq
  deriv_centre p := C.deriv_centre p.1
  centre_mem p := ((C.isSaddleGrid_endGrid h).comap ContinuousMap.fst).centre_mem p

include h in
/-- The moving families are families of saddles of the part and slots. -/
theorem isSaddleAt_contract {b : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)) :
    IsSaddleAt β θ
      ((C.isPlaced_contract h).labelled (fun i ↦ C.continuousOn_contractTag h i) g) := by
  refine (C.isSaddlePatch_contract h).isSaddleAt (C.isPlaced_contract h) _ g (fun p ↦ ?_)
    ((C.isSaddleGrid_endGrid h).comap ContinuousMap.fst).slots
  have hc : C.contractPoint (![C.centre p.1, 0], p) = (![C.centre p.1, 0], p.1) :=
    Prod.ext (foldContraction_centre _ _ _ _) rfl
  show IsConeLabel _ (C.frameCoord (C.contractPoint _)) (C.contractTag _ _)
  rw [contractTag, hc]
  exact (C.hasCriticalPointsIn_iff.1 h.data p.1).combine
    (isConeLabel_slope (C.concave p.1 _)
      (frameDet_ne_zero (C.linearIndependent_frameCoord (C.centre_mem p.1))))
    (sub_nonneg.2 p.2.2.2) p.2.2.1 (sub_add_cancel 1 _)

/-- The points of the chart over the end grid. -/
theorem point_endPatch (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :
    (C.endPatch β).point i q = (C.point q).1 := by
  rw [point, inclPoint_eq]
  rfl

include h in
/-- **The moving families start at the family cut to the end grid.** -/
theorem labelled_contract_zero
    (hreg : IsRegridding σ (ContinuousMap.id _) (C.endGrid.grid (ContinuousMap.id _))) :
    (C.isPlaced_contract h).labelled (fun i ↦ C.continuousOn_contractTag h i)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      regrid hreg := by
  have hA := C.isPlaced_endPatch h
  have hsub : C.endDomain ⊆ C.dom := fun q hq ↦ (C.mem_dom_of_mem_endGrid hq).1
  have hc : ∀ u s, C.contractPoint (u, (s, 0)) = (u, s) := fun u s ↦
    Prod.ext (foldContraction_zero _ _ _) rfl
  refine ((C.isPlaced_contract h).labelled_moved_zero (fun i ↦ C.continuousOn_contractTag h i)
    (ContinuousMap.id _) hA (tag₀ := fun _ ↦ C.labelCoord)
    (fun _ ↦ C.continuousOn_labelCoord.mono hsub) (fun _ u s _ ↦ by rw [hc])
    fun _ u s _ ↦ by simp [contractTag, hc]).trans (Eq.symm ?_)
  refine hA.eq_labelled _ _ rfl (fun γ ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · show (timeParam p ∈ (C.endGrid.grid (ContinuousMap.id _)).box ∧ p ∈ σ.family.part γ) ↔ _
    rw [C.mem_part_iff h, (C.endPatch β).mem_piece_iff]
    constructor
    · rintro ⟨hbox, hp, rfl⟩
      obtain ⟨u, hu, he⟩ := C.exists_point_eq hp
      have ht : foldTimes 1 C.profile (u, p.2) ∈ C.endGrid.span p.2 := by
        have hbox' := (C.endGrid.mem_box_grid (ContinuousMap.id _)).1 hbox
        rw [show foldTimes 1 C.profile (u, p.2) = p.1.2 from ?_]
        · exact hbox'
        rw [show p.1.2 = (C.point (u, p.2)).1.2 from by rw [he], C.point_time]
        exact funext (Fin.forall_fin_two.2 ⟨(C.times _ hu).1.symm,
          ((C.times _ hu).2.trans (by simp [foldTimes])).symm⟩)
      exact ⟨0, u, rfl, ht, (C.point_endPatch 0 _).trans (congrArg Prod.fst he)⟩
    · rintro ⟨i, u, rfl, hu, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      have he' : C.point (u, p.2) = p :=
        Prod.ext ((C.point_endPatch 0 _).symm.trans he) (C.point_snd _)
      refine ⟨(C.endGrid.mem_box_grid _).2 ?_, he' ▸ C.point_mem (hsub hu), rfl⟩
      rw [timeParam, ← he]
      show (C.map (u, p.2)).2 ∈ _
      rw [C.time_of_mem_endDomain (q := (u, p.2)) hu]
      exact hu
  · have hd := hsub hu
    have hp : (p.1.1, p.1.2) = C.point (u, p.1.2) :=
      Prod.ext (he.symm.trans (C.point_endPatch i _)) (C.point_snd (u, p.1.2)).symm
    rw [show value (regrid hreg) p = value σ ⟨_, C.point_mem hd⟩ from
      ((isPiece_regrid hreg).value_eq p.1 p.2).trans (congrArg (value σ) (Subtype.ext hp))]
    exact Prod.ext (funext fun j ↦ (C.frameCoord_spec hd j).symm) (C.labelCoord_spec hd).symm

/-- **The moving families end at the moving model with the frames at the centres.** -/
theorem labelled_contract_one (hC : C.IsPositive) :
    (C.isPlaced_contract h).labelled (fun i ↦ C.continuousOn_contractTag h i)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (C.endModel hC (h.slot_centrePoint C)).labelled β (ContinuousMap.id _) := by
  have hc : ∀ u s, C.contractPoint (u, (s, 1)) = (![C.centre s, 0], s) := fun u s ↦
    Prod.ext (foldContraction_one _ _ _) rfl
  refine (C.isPlaced_contract h).labelled_moved_one (fun i ↦ C.continuousOn_contractTag h i) _
    ((C.endModel hC (h.slot_centrePoint C)).isFoldModel β).isPlaced
    (fun _ ↦ (C.endModel hC (h.slot_centrePoint C)).continuous_tag.continuousOn) (Equiv.refl _)
    (fun i ↦ by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl) (fun _ _ _ ↦ Iff.rfl)
    (Fin.forall_fin_one.2 fun u s hu ↦ ?_) (fun i u s _ ↦ ?_) fun i u s _ ↦ ?_
  · show inclLinear 2 3 (_, foldTimes 1 C.profile (u, s)) = inclLinear 2 3 (_, (C.map (u, s)).2)
    exact congrArg (inclLinear 2 3 ⟨_, ·⟩) (C.time_of_mem_endDomain (q := (u, s)) hu).symm
  · show C.centreFrame s = C.frameCoord (C.contractPoint (u, (s, 1)))
    rw [hc]
    rfl
  · show (C.endModel hC (h.slot_centrePoint C)).tag (u, s) = C.contractTag i (u, (s, 1))
    rw [contractTag, hc]
    simp [SaddleModel.tag, endModel]

include h in
/-- **The moving families are natural in the parameters**: positive charts of a family and of its
reindexing give the same ones. -/
theorem labelled_contract_reindex (hC : C.IsPositive) {b : SimplexCategory} (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : FoldChart τ) (hC' : C'.IsPositive)
    (h' : IsSaddleAt β θ τ) {c : SimplexCategory}
    (w : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex b.len × unitInterval)) :
    (C'.isPlaced_contract h').labelled (fun i ↦ C'.continuousOn_contractTag h' i) w =
      (C.isPlaced_contract h).labelled (fun i ↦ C.continuousOn_contractTag h i)
        (((Canon.TopologicalSimplex.map f).prodMap (ContinuousMap.id unitInterval)).comp w) := by
  obtain ⟨hgrid, hdata⟩ := C.endData_reindex hC f hτ C' hC'
  subst hτ
  set φ := Canon.TopologicalSimplex.map f
  set D := C.reindex f
  have hD : D.IsPositive := hC.reindex f
  have hspan : ∀ s, C.endGrid.span (φ s) = C'.endGrid.span s := fun s ↦ by rw [hgrid]; rfl
  have hμ : ∀ s X, X ∈ Ioo (C'.endGrid.lo 0 0 s) (C'.endGrid.hi 0 (Fin.last _) s) →
      C'.profile (X, s) = C.profile (X, φ s) := fun s X hX ↦
    (hdata s).2.2 X (Ioo_subset_Icc_self hX)
  have hdom : ∀ u s, foldTimes 1 C.profile (u, φ s) ∈ C.endGrid.span (φ s) ↔
      foldTimes 1 C'.profile (u, s) ∈ C'.endGrid.span s := fun u s ↦ by
    rw [hspan]
    constructor <;> intro hu
    · rwa [show foldTimes 1 C'.profile (u, s) = foldTimes 1 C.profile (u, φ s) by
        simp [foldTimes, hμ s (u 0) (by simpa [foldTimes] using hu 0)]]
    · rwa [show foldTimes 1 C.profile (u, φ s) = foldTimes 1 C'.profile (u, s) by
        simp [foldTimes, hμ s (u 0) (by simpa [foldTimes] using hu 0)]]
  have hpoint : ∀ (i : Fin 1) u s, foldTimes 1 C'.profile (u, s) ∈ C'.endGrid.span s →
      (C.endPatch β).point i (u, φ s) = (C'.endPatch β).point i (u, s) := fun i u s hu ↦ by
    obtain ⟨hd, hlt⟩ := C'.mem_dom_of_mem_endGrid hu
    obtain ⟨-, he⟩ := C'.point_eq D hC' hD hd hlt
    rw [point_endPatch, point_endPatch, ← congrArg Prod.fst he]
    simp only [D, FoldChart.reindex, restrict, point, inclPoint_eq, φ]
  have hcp : ∀ u s t, foldTimes 1 C'.profile (u, s) ∈ C'.endGrid.span s →
      C.contractPoint (u, (φ s, t)) = ((C'.contractPoint (u, (s, t))).1, φ s) := fun u s t hu ↦ by
    have h₀ := hμ s (u 0) (by simpa [foldTimes] using hu 0)
    have hc := (hdata s).1
    have hm := (C'.isSaddleGrid_endGrid h').slots.mem_span (C'.isSaddleGrid_endGrid h').ends s
    have hcμ := hμ s (C'.centre s) (hm 0)
    have hw := foldTimes_foldContraction_mem_span (q := (u, s)) C'.smooth C'.concave
      (C'.deriv_centre _) hm hu t 0
    have hwμ := hμ s (contractedFirst C'.centre t (u, s))
      (by simpa [foldTimes, foldContraction] using hw)
    have e₀ : contractedFirst C.centre t (u, φ s) = contractedFirst C'.centre t (u, s) := by
      simp only [contractedFirst, hc]
    have e₁ : contractedHeight C.profile C.centre t (u, φ s) =
        contractedHeight C'.profile C'.centre t (u, s) := by
      simp only [contractedHeight, e₀]
      rw [← hc, ← h₀, ← hcμ, ← hwμ]
    refine Prod.ext ?_ rfl
    show foldContraction C.profile C.centre t (u, φ s) =
      foldContraction C'.profile C'.centre t (u, s)
    simp only [foldContraction, e₀, e₁]
  have hread : ∀ u s t, (u, (s, t)) ∈ C'.contractDomain →
      C.frameCoord (C.contractPoint (u, (φ s, t))) = C'.frameCoord (C'.contractPoint (u, (s, t))) ∧
      C.labelCoord (C.contractPoint (u, (φ s, t))) =
        C'.labelCoord (C'.contractPoint (u, (s, t))) := fun u s t hu ↦ by
    obtain ⟨hd, hlt⟩ := C'.contractPoint_mem h' hu
    obtain ⟨hd', -⟩ := C'.point_eq D hC' hD hd hlt
    obtain ⟨e₁, e₂⟩ := C.frameCoord_restrict _ _ hd'
    rw [hcp u s t hu, ← C'.frameCoord_eq D hC' hD hd hlt, ← C'.labelCoord_eq D hC' hD hd hlt]
    exact ⟨e₁.symm, e₂.symm⟩
  refine (C.isPlaced_contract h).labelled_moved_congr (fun i ↦ C.continuousOn_contractTag h i)
    (C'.isPlaced_contract h') (fun i ↦ C'.continuousOn_contractTag h' i) φ w (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ u s ↦ hdom u s) ?_ (fun i u s hu ↦ hpoint i u s hu)
    (fun _ u s t hu ↦ (hread u s t hu).1) fun i u s t hu ↦ ?_
  · rw [hgrid]
  · show C.contractTag i (u, (φ s, t)) = C'.contractTag i (u, (s, t))
    simp only [contractTag]
    rw [(hread u s t hu).2, (hdata s).2.1]

end Saddle

end FoldChart

variable {d : Local.Index 2} {β : Fin (Bridge.toCanonGamma.obj d.1).card}
  {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}

/-- **Contracting the families of saddles**: over the zoomed intervals positions move to standard
ones, frames are read closer to the centres and labels move to their first coordinates there. -/
def saddleContraction : Sweep (saddlePart d β θ : SSet.{0}) (saddlePart d β θ : SSet.{0}) :=
  (Sweep.ofPatches (A := fun _ x ↦ (partChart x).contractPatches β)
    (D := fun _ x ↦ (partChart x).endGrid.comap ContinuousMap.fst)
    (fun _ x ↦ (partChart x).contractTag)
    (fun _ x ↦ (partChart x).isPlaced_contract (x.2 : IsSaddleAt β θ _))
    (fun _ x i ↦ (partChart x).continuousOn_contractTag (x.2 : IsSaddleAt β θ _) i)
    fun _ _ f x b w ↦ (partChart x).labelled_contract_reindex (x.2 : IsSaddleAt β θ _)
      (isPositive_positiveChart _) f.unop (NatTrans.naturality_apply (saddlePart d β θ).ι f x)
      _ (isPositive_positiveChart _) (((saddlePart d β θ : SSet.{0}).map f x).2 : IsSaddleAt β θ _)
      (c := ⦋b⦌) w).lift _
    fun _ x b w ↦ (partChart x).isSaddleAt_contract (x.2 : IsSaddleAt β θ _) (b := ⦋b⦌) w

/-- It starts at the families zoomed onto their centres. -/
theorem saddleContraction_zero {L : SimplexCategoryᵒᵖ}
    (x : (saddlePart d β θ : SSet.{0}).obj L) :
    saddleContraction.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = saddleShrink.app L x := by
  have hw := isRegridding_of_movingGrid (saddlePart d β θ).ι (fun _ y ↦ (partChart y).zoomGrid)
    (x := x) (partChart x).zoomGrid_span_bounds
    (fun q _ hz hs r j hj ↦ (partChart x).surjects_zoomGrid q hz hs r j hj) (b := L.unop)
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  exact Subtype.ext ((partChart x).labelled_contract_zero (x.2 : IsSaddleAt β θ _) hw)

/-- **The zoomed families of saddles deform to their models at the centres.** -/
theorem isHomotopic_saddleShrink_endModel :
    Canon.IsHomotopic (saddleShrink (d := d) (β := β) (θ := θ))
      (saddleMap d β (fun _ x ↦ endModel x) agreesAlong_endModel) :=
  saddleContraction.isHomotopic (fun _ x ↦ saddleContraction_zero x) fun _ x ↦
    Subtype.ext ((partChart x).labelled_contract_one (x.2 : IsSaddleAt β θ _)
      (isPositive_positiveChart _))

/-- **The directions of the families of saddles of one part and slot are a weak equivalence.** -/
theorem isWeakEquivalence_saddleDirections (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) :
    Canon.IsWeakEquivalence (saddleDirections (d := d) (β := β) (θ := θ)) :=
  isWeakEquivalence_saddleDirections_of_models hθ isHomotopic_saddleShrink_endModel

end CobordismLow.Sites
