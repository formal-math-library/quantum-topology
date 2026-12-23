import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEnd
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamilyNatural

/-!
# The end of the shrink on faces

At scale zero a change of coordinates between two charts becomes, at each time of the fold, its
derivative at the point of the axis: linear across the axis.  So the models at the end of the shrink
of a chart and of a chart of a pullback differ by a change which keeps the axis and is linear across
it.  This change is read off the differentials of the two charts, so it moves continuously with the
member.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.endChange`: the change between the ends.

## Main results

* `CobordismGeneral.Generation.BirthChart.exists_isLinearChange_shrinkEnd`: the models at the end
  differ on faces by a change linear across the axis.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (windowCutoff)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue frameCoords dotGram
  frameCoords_combination isUnit_det_dotGram)
open scoped Topology ContDiff

noncomputable section

-- The second derivatives are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) (f : b ⟶ a)

variable (C' : BirthChart p Q (σ.reindex some (fun _ ↦ OrderHom.id) f))

/-- **A member change to a chart of a pullback** takes the frames to each other and keeps the labels
and the colours. -/
theorem exists_reindexChange (s : Canon.TopologicalSimplex b.len) :
    ∃ ψ, IsMemberChange p (fun q ↦ C.map (q.1, Canon.TopologicalSimplex.map f q.2)) C'.map
        {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} C'.dom s ψ ∧
      ∀ v, (v, Canon.TopologicalSimplex.map f s) ∈ C.dom →
        (∀ i, inclLinear (j + 2) C'.size
            (fibreDeriv C'.map (ψ v, s)
              (coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s) i)) =
          inclLinear (j + 2) C.size (fibreDeriv C.map (v, Canon.TopologicalSimplex.map f s)
            (coordinateFrame σ C.map (v, Canon.TopologicalSimplex.map f s) i))) ∧
        (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s)).2 =
          (coordinateValue σ C.map (v, Canon.TopologicalSimplex.map f s)).2 ∧
        ∀ β, (ψ v, s) ∈ C'.colourSet β ↔
          (v, Canon.TopologicalSimplex.map f s) ∈ C.colourSet β := by
  obtain ⟨ψ, hψ₀⟩ := (C.reindex f).exists_isMemberChange C' s
  have hψ : IsMemberChange p (fun q ↦ C.map (q.1, Canon.TopologicalSimplex.map f q.2)) C'.map
      {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} C'.dom s ψ := C.dom_reindex f ▸ hψ₀
  refine ⟨ψ, hψ, fun v hv ↦ ?_⟩
  have hv' : (ψ v, s) ∈ C'.dom := hψ.mapsTo v hv
  have hmem : (v, s) ∈ (C.reindex f).dom := (C.dom_reindex f).ge hv
  have hpt : inclPoint C'.size (C'.map (ψ v, s), s) =
      inclPoint C.size (C.map (v, Canon.TopologicalSimplex.map f s), s) := by
    simp only [inclPoint_eq, hψ.point_eq v hv]
  have hval : value (σ.reindex some (fun _ ↦ OrderHom.id) f) ⟨_, (C'.isPatch.mem_inter hv').2⟩ =
      value σ ⟨_, (C.isPatch.mem_inter hv).2⟩ :=
    (congrArg (value (σ.reindex some (fun _ ↦ OrderHom.id) f))
      (a₂ := ⟨_, ((C.reindex f).isPatch.mem_inter hmem).2⟩) (Subtype.ext hpt)).trans
      (((Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f).value_eq _
        ((C.reindex f).isPatch.mem_inter hmem).2).trans
        (congrArg (value σ) (Subtype.ext (by simp only [inclPoint_eq]; rfl))))
  refine ⟨fun i ↦ ?_, ?_, fun β ↦ ?_⟩
  · rw [C'.isPatch.fibreDeriv_frame hv', hval]
    exact (C.isPatch.fibreDeriv_frame hv i).symm
  · rw [C'.isPatch.coordinateValue_eq hv', C.isPatch.coordinateValue_eq hv, hval]
  · have hpart : inclPoint C.size (C.map (v, Canon.TopologicalSimplex.map f s), s) ∈
          (σ.reindex some (fun _ ↦ OrderHom.id) f).family.part β ↔
        inclPoint C.size (C.map (v, Canon.TopologicalSimplex.map f s),
          Canon.TopologicalSimplex.map f s) ∈ σ.family.part β := by
      refine (σ.family.mem_reindex_part_iff f).trans ?_
      simp only [inclPoint_eq]
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [show inclPoint C'.size (C'.map (ψ v, s), (ψ v, s).2) = _ from hpt]
    exact ⟨fun h ↦ ⟨hv, hpart.1 h.2⟩, fun h ↦ ⟨hv', hpart.2 h.2⟩⟩

/-- The intervals of a pullback. -/
theorem gridOf_reindex (r : Fin (j + 2)) (i : Fin (k r + 1)) (t : Canon.TopologicalSimplex b.len) :
    (gridOf (σ.reindex some (fun _ ↦ OrderHom.id) f).family.intervals).lo r i t =
        (gridOf σ.family.intervals).lo r i (Canon.TopologicalSimplex.map f t) ∧
      (gridOf (σ.reindex some (fun _ ↦ OrderHom.id) f).family.intervals).hi r i t =
        (gridOf σ.family.intervals).hi r i (Canon.TopologicalSimplex.map f t) :=
  ⟨rfl, rfl⟩

/-- The retractions of the times onto the fold agree on faces. -/
theorem foldTime_eq_reindex (X : ℝ) (s : Canon.TopologicalSimplex b.len) :
    C'.foldTime (X, s) = C.foldTime (X, Canon.TopologicalSimplex.map f s) := by
  have hset := C.foldSet_eq_reindex f rfl C' s
  have hprof := fun x hx ↦ C.profile_eq_reindex f rfl C' (s := s) (X := x) hx
  have hgrid := fun i ↦ gridOf_reindex (σ := σ) f (lastDirections j 1) i s
  have hl := fun {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) ↦
    C.starProfile.lowerPoint_eq C'.starProfile hset hprof hgrid h₀ h₁
  have hu := fun {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) ↦
    C.starProfile.upperPoint_eq C'.starProfile hset hprof hgrid h₀ h₁
  simp only [foldTime, windowCutoff, StarProfile.centre, hl, hu]

/-- The derivatives of the retractions agree on faces. -/
theorem fibreDeriv_foldTime_eq_reindex (X : ℝ) (s : Canon.TopologicalSimplex b.len) :
    fibreDeriv C'.foldTime (X, s) = fibreDeriv C.foldTime (X, Canon.TopologicalSimplex.map f s) :=
  congrArg (fun g : ℝ → ℝ ↦ fderiv ℝ g X) (funext fun Y ↦ C.foldTime_eq_reindex f C' Y s)

/-- The coordinates in the chart of the pullback of the differential of the chart on the retracted
axis. -/
def endDiff (z : ℝ × Canon.TopologicalSimplex b.len) : Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  (frameCoords (pushBasis C'.map (C'.foldAxis z))).comp
    (((projLinear (j + 2) C'.size).comp (inclLinear (j + 2) C.size)).comp
      (fibreDeriv C.map (C.foldAxis (z.1, Canon.TopologicalSimplex.map f z.2))))

/-- **The change between the ends of the shrink.** -/
def endChange (q : Coord (j + 2) × Canon.TopologicalSimplex b.len) : Coord (j + 2) :=
  Pi.single p (q.1 p) + C.endDiff f C' (q.1 p, q.2) (axisCross p q.1)

/-- The change is smooth along fibres. -/
theorem isSmoothAlongFibres_endChange : IsSmoothAlongFibres (C.endChange f C') univ := by
  let E := (Fin (j + 2) → (Fin C'.size → ℝ) × Coord (j + 2)) ×
    ((Fin C'.size → ℝ) × Coord (j + 2))
  let W : Set E := {z | (dotGram z.1).det ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun i l ↦
    (Sites.continuous_dotMap.comp ((continuous_apply i).comp continuous_fst)).clm_apply
      ((continuous_apply l).comp continuous_fst))) continuous_const
  have hS : IsSmoothAlongFibres
      (fun y : E × Canon.TopologicalSimplex b.len ↦ frameCoords y.1.1 y.1.2) (W ×ˢ univ) :=
    isSmoothAlongFibres_iff_forall.2 fun _ ↦
      IsContDiffAlongFibres.of_contDiffOn hW (contDiffOn_frameCoords.of_le (mod_cast le_top))
  have hv : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        pushBasis C'.map (C'.foldAxis (q.1 p, q.2))) univ :=
    C'.isSmoothAlongFibres_foldAxis_apply
      ((C'.isPatch.smooth.fibreDeriv C'.isPatch.isOpen).comp_left
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ
          ((Fin C'.size → ℝ) × Coord (j + 2)) (Pi.single i 1)))
  have hD : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        fibreDeriv C.map (C.foldAxis (q.1 p, Canon.TopologicalSimplex.map f q.2))) univ :=
    ((C.isSmoothAlongFibres_foldAxis_apply
      (C.isPatch.smooth.fibreDeriv C.isPatch.isOpen)).pullback
        (Canon.TopologicalSimplex.map f).continuous).mono fun _ _ ↦ trivial
  have he : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        projLinear (j + 2) C'.size (inclLinear (j + 2) C.size
          (fibreDeriv C.map (C.foldAxis (q.1 p, Canon.TopologicalSimplex.map f q.2))
            (axisCross p q.1)))) univ :=
    IsSmoothAlongFibres.comp_left (IsSmoothAlongFibres.comp_contDiff
      (g := fun w : (Coord (j + 2) →L[ℝ] (Fin C.size → ℝ) × Coord (j + 2)) × Coord (j + 2) ↦
        w.1 w.2) (contDiff_fst.clm_apply contDiff_snd)
      (hD.prodMk (IsSmoothAlongFibres.of_contDiff (axisCross p).contDiff)) isOpen_univ)
      ((projLinear (j + 2) C'.size).comp (inclLinear (j + 2) C.size))
  have hc := hS.comp (hv.prodMk he) isOpen_univ (hW.prod isOpen_univ) fun q _ ↦
    ⟨(isUnit_det_dotGram (linearIndependent_pushBasis
      (C'.isPatch.injective_fibreDeriv _ (C'.foldAxis_mem (q.1 p, q.2))))).ne_zero, trivial⟩
  exact ((IsSmoothAlongFibres.of_contDiff (axisPart p).contDiff).add hc).congr isOpen_univ
    fun q _ ↦ by simp [endChange, endDiff, axisPart_apply]

variable {f C'} {s : Canon.TopologicalSimplex b.len} {ψ : Coord (j + 2) → Coord (j + 2)}
  (hψ : IsMemberChange p (fun q ↦ C.map (q.1, Canon.TopologicalSimplex.map f q.2)) C'.map
    {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} C'.dom s ψ)

/-- The pulled back domain is open. -/
theorem isOpen_pullbackDom (f : b ⟶ a) :
    IsOpen {q : Coord (j + 2) × Canon.TopologicalSimplex b.len |
      (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} :=
  C.isPatch.isOpen.preimage (by fun_prop)

/-- The pulled back chart is smooth along fibres. -/
theorem isSmoothAlongFibres_pullbackMap (f : b ⟶ a) :
    IsSmoothAlongFibres (fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        C.map (q.1, Canon.TopologicalSimplex.map f q.2))
      {q | (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} :=
  C.isPatch.smooth.pullback (Canon.TopologicalSimplex.map f).continuous

/-- The point of the blown up change under a point of the end lies in its domain. -/
theorem foldPoint_mem (f : b ⟶ a) (s : Canon.TopologicalSimplex b.len) (u : Coord (j + 2)) :
    (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s, (0 : ℝ)) ∈
      blowDom p {q : Coord (j + 2) × Canon.TopologicalSimplex b.len |
        (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} := by
  constructor <;>
    simpa [axisScale_zero, foldAxis] using
      C.foldAxis_mem (u p, Canon.TopologicalSimplex.map f s)

/-- Across the axis the derivative of the change is the change itself. -/
theorem fibreDeriv_endChange_cross (u : Coord (j + 2)) {w : Coord (j + 2)} (hw : w p = 0) :
    fibreDeriv (C.endChange f C') (u, s) w = C.endDiff f C' (u p, s) w := by
  have hl : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (((C.isSmoothAlongFibres_endChange f C').hasFDerivAt (q := (u, s))
    trivial).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have e : ((fun x ↦ C.endChange f C' (x, s)) ∘ fun t : ℝ ↦ u + t • w) = fun t ↦
      C.endChange f C' (u, s) + t • C.endDiff f C' (u p, s) w := funext fun t ↦ by
    simp [endChange, hw, axisCross_eq_self p hw, map_add, map_smul, add_assoc]
  rw [e]
  exact Sites.hasDerivAt_add_smul _ _ _

include hψ

/-- **The change is the derivative of a change of coordinates at the point of the axis.** -/
theorem endDiff_eq (X : ℝ) (w : Coord (j + 2)) :
    C.endDiff f C' (X, s) w = fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
      ψ z.1) (Pi.single p (C.foldTime (X, Canon.TopologicalSimplex.map f s)), s) w := by
  set T := C.foldTime (X, Canon.TopologicalSimplex.map f s)
  have hmem : (Pi.single p T, Canon.TopologicalSimplex.map f s) ∈ C.dom :=
    C.foldAxis_mem (X, Canon.TopologicalSimplex.map f s)
  have hfold : C'.foldAxis (X, s) = (Pi.single p T, s) := by
    rw [foldAxis, C.foldTime_eq_reindex f C']
  have e := hψ.inclLinear_fibreDeriv (C.isOpen_pullbackDom f) (C.isSmoothAlongFibres_pullbackMap f)
    C'.isPatch.smooth (v := Pi.single p T) hmem w
  rw [hψ.apply_single _ hmem] at e
  change frameCoords (pushBasis C'.map (C'.foldAxis (X, s))) (projLinear (j + 2) C'.size
    (inclLinear (j + 2) C.size (fibreDeriv C.map
      (C.foldAxis (X, Canon.TopologicalSimplex.map f s)) w))) = _
  rw [hfold]
  change inclLinear (j + 2) C'.size _ = inclLinear (j + 2) C.size
    (fibreDeriv C.map (C.foldAxis (X, Canon.TopologicalSimplex.map f s)) w) at e
  rw [← e, projLinear_inclLinear, fibreDeriv_eq_sum,
    frameCoords_combination (linearIndependent_pushBasis (C'.isPatch.injective_fibreDeriv _
      (hfold ▸ C'.foldAxis_mem (X, s))))]

/-- The change adds nothing along the axis. -/
theorem endDiff_self (X : ℝ) {w : Coord (j + 2)} (hw : w p = 0) :
    C.endDiff f C' (X, s) w p = 0 := by
  rw [C.endDiff_eq hψ, hψ.fibreDeriv_self (C.isOpen_pullbackDom f)
    (v := Pi.single p (C.foldTime (X, Canon.TopologicalSimplex.map f s)))
    (C.foldAxis_mem (X, Canon.TopologicalSimplex.map f s)), hw]

/-- The change is the blown up change at scale zero, moved along the axis. -/
theorem endChange_eq (u : Coord (j + 2)) :
    C.endChange f C' (u, s) = blownChange p ψ
        (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s,
          (0 : ℝ)) +
      (u p - C.foldTime (u p, Canon.TopologicalSimplex.map f s)) • Pi.single p 1 := by
  rw [endChange, C.endDiff_eq hψ, blownChange, axisBlow_zero]
  simp only [Pi.add_apply, Pi.single_eq_same, axisCross_self, add_zero, map_add, axisCross_single,
    zero_add, axisCross_eq_self p (axisCross_self p u)]
  rw [← single_eq_smul, add_right_comm, ← Pi.single_add, add_sub_cancel]

/-- The derivative of the change of coordinates along the axis on it. -/
theorem fibreDeriv_change_single {T : ℝ}
    (hT : (Pi.single p T, Canon.TopologicalSimplex.map f s) ∈ C.dom) :
    fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ ψ z.1)
      (Pi.single p T, s) (Pi.single p 1) = Pi.single p 1 := by
  set t := Canon.TopologicalSimplex.map f s
  have hd := HasFDerivAt.comp_hasDerivAt (l := ψ) T
    ((hψ.isSmoothAlongFibres (C.isOpen_pullbackDom f)).hasFDerivAt (q := (Pi.single p T, s))
      ⟨hT, trivial⟩) (hasDerivAt_single p T)
  refine hd.unique ((hasDerivAt_single p T).congr_of_eventuallyEq ?_)
  have hc : Continuous fun r : ℝ ↦ ((Pi.single p r : Coord (j + 2)), t) :=
    (continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).prodMk continuous_const
  filter_upwards [(C.isPatch.isOpen.preimage hc).mem_nhds (x := T)
    hT] with r hr
  exact hψ.apply_single _ hr

/-- Across the axis the blown up change at scale zero has the derivative of the change of
coordinates on the axis. -/
theorem fibreDeriv_blownChange_cross (u : Coord (j + 2)) {w : Coord (j + 2)} (hw : w p = 0) :
    fibreDeriv (blownChange p ψ)
        (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s,
          (0 : ℝ)) w =
      C.endDiff f C' (u p, s) w := by
  set t := Canon.TopologicalSimplex.map f s
  set T := C.foldTime (u p, t)
  set R : Coord (j + 2) := Pi.single p T + axisCross p u
  have hRp : R p = T := by simp [R]
  have hB := (hψ.isSmoothAlongFibres_blownChange (C.isOpen_pullbackDom f)).hasFDerivAt
    (q := (R, s, (0 : ℝ))) (IsMemberChange.mem_blowDom_slice (C.foldPoint_mem f s u))
  have hl : HasDerivAt (fun r : ℝ ↦ R + r • w) w 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (hB.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have e : ((fun x ↦ blownChange p ψ (x, s, (0 : ℝ))) ∘ fun r : ℝ ↦ R + r • w) = fun r ↦
      blownChange p ψ (R, s, (0 : ℝ)) + r • C.endDiff f C' (u p, s) w := funext fun r ↦ by
    have hp : (R + r • w) p = T := by simp [hw, hRp]
    simp only [Function.comp_apply, blownChange, axisBlow_zero, hp, hRp, C.endDiff_eq hψ, map_add,
      map_smul, axisCross_eq_self p hw]
    abel
  rw [e]
  exact Sites.hasDerivAt_add_smul _ _ _

/-- The derivative of the change between the ends by that of the blown up change at scale zero. -/
theorem fibreDeriv_endChange_eq (u w : Coord (j + 2)) :
    fibreDeriv (C.endChange f C') (u, s) w =
      fibreDeriv (blownChange p ψ)
          (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s,
            (0 : ℝ))
          (Pi.single p (fibreDeriv C.foldTime (u p, Canon.TopologicalSimplex.map f s) 1 * w p) +
            axisCross p w) +
        ((1 - fibreDeriv C.foldTime (u p, Canon.TopologicalSimplex.map f s) 1) * w p) •
          Pi.single p 1 := by
  set t := Canon.TopologicalSimplex.map f s
  set T := C.foldTime (u p, t)
  set c := fibreDeriv C.foldTime (u p, t) 1
  set R : Coord (j + 2) := Pi.single p T + axisCross p u
  have hB := (hψ.isSmoothAlongFibres_blownChange (C.isOpen_pullbackDom f)).hasFDerivAt
    (q := (R, s, (0 : ℝ))) (IsMemberChange.mem_blowDom_slice (C.foldPoint_mem f s u))
  have hl : HasDerivAt (fun r : ℝ ↦ u + r • w) w 0 := Sites.hasDerivAt_add_smul _ _ _
  have hp : HasDerivAt (fun r : ℝ ↦ (u + r • w) p) (w p) 0 := (hasDerivAt_pi.1 hl) p
  have hF : HasDerivAt (fun r : ℝ ↦ C.foldTime ((u + r • w) p, t)) (c * w p) 0 :=
    ((C.isSmoothAlongFibres_foldTime.hasFDerivAt (q := (u p, t))
      trivial).hasDerivAt).comp_of_eq (0 : ℝ) hp (by simp)
  have hRl : HasDerivAt (fun r : ℝ ↦
      Pi.single p (C.foldTime ((u + r • w) p, t)) + axisCross p (u + r • w))
      (Pi.single p (c * w p) + axisCross p w) 0 :=
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hF).fun_add ((axisCross p).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
  refine (((C.isSmoothAlongFibres_endChange f C').hasFDerivAt (q := (u, s))
    trivial).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have e : ((fun x ↦ C.endChange f C' (x, s)) ∘ fun r : ℝ ↦ u + r • w) = fun r ↦
      blownChange p ψ (Pi.single p (C.foldTime ((u + r • w) p, t)) + axisCross p (u + r • w), s,
        (0 : ℝ)) + ((u + r • w) p - C.foldTime ((u + r • w) p, t)) • Pi.single p 1 :=
    funext fun r ↦ C.endChange_eq hψ _
  rw [e]
  refine HasDerivAt.fun_add ?_ ((hp.fun_sub hF).smul_const _ |>.congr_deriv ?_)
  · exact hB.comp_hasDerivAt_of_eq (0 : ℝ) hRl (by simp [R, T])
  · rw [show (1 - c) * w p = w p - c * w p by ring]

/-- The change of coordinates takes the frame of the chart to that of the chart of the pullback. -/
theorem fibreDeriv_change_frame
    (hframe : ∀ v, (v, Canon.TopologicalSimplex.map f s) ∈ C.dom → ∀ i,
      inclLinear (j + 2) C'.size
          (fibreDeriv C'.map (ψ v, s)
            (coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s) i)) =
        inclLinear (j + 2) C.size (fibreDeriv C.map (v, Canon.TopologicalSimplex.map f s)
          (coordinateFrame σ C.map (v, Canon.TopologicalSimplex.map f s) i)))
    (v : Coord (j + 2)) (l : Fin (j + 2)) (hv : (v, Canon.TopologicalSimplex.map f s) ∈ C.dom) :
    fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ ψ z.1) (v, s)
        (coordinateFrame σ C.map (v, Canon.TopologicalSimplex.map f s) l) =
      coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s) l := by
  refine C'.isPatch.injective_fibreDeriv _ (hψ.mapsTo v hv)
    ((LeftInverse.injective projLinear_inclLinear) ?_)
  rw [hψ.inclLinear_fibreDeriv (C.isOpen_pullbackDom f) (C.isSmoothAlongFibres_pullbackMap f)
    C'.isPatch.smooth hv]
  exact (hframe v hv l).symm

/-- On the axis the change of coordinates keeps the part along it. -/
theorem fibreDeriv_change_axisCross {T : ℝ}
    (hT : (Pi.single p T, Canon.TopologicalSimplex.map f s) ∈ C.dom) (M : Coord (j + 2)) :
    fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ ψ z.1)
        (Pi.single p T, s) (axisCross p M) =
      fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ ψ z.1)
        (Pi.single p T, s) M - M p • Pi.single p 1 := by
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [← single_add_axisCross p M, single_eq_smul p (M p)]
  rw [map_add, map_smul, C.fibreDeriv_change_single hψ hT]
  abel

/-- **The blown up change at scale zero takes the tilted frames to each other.** -/
theorem fibreDeriv_blownChange_tilt
    (hframe : ∀ v, (v, Canon.TopologicalSimplex.map f s) ∈ C.dom → ∀ i,
      inclLinear (j + 2) C'.size
          (fibreDeriv C'.map (ψ v, s)
            (coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s) i)) =
        inclLinear (j + 2) C.size (fibreDeriv C.map (v, Canon.TopologicalSimplex.map f s)
          (coordinateFrame σ C.map (v, Canon.TopologicalSimplex.map f s) i)))
    {T : ℝ} (hT : (Pi.single p T, Canon.TopologicalSimplex.map f s) ∈ C.dom) (u : Coord (j + 2))
    (i : Fin (j + 2)) :
    fibreDeriv (blownChange p ψ) (Pi.single p T + axisCross p u, s, (0 : ℝ))
        (coordinateFrame σ C.map (Pi.single p T, Canon.TopologicalSimplex.map f s) i +
          coordinateFrame σ C.map (Pi.single p T, Canon.TopologicalSimplex.map f s) i p •
            fibreDeriv (axisVector p (Fin.last j).castSucc C.map)
              (Pi.single p T, Canon.TopologicalSimplex.map f s) (axisCross p u)) =
      coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (Pi.single p T, s) i +
        coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (Pi.single p T, s) i p •
          fibreDeriv (axisVector p (Fin.last j).castSucc C'.map) (Pi.single p T, s)
            (axisCross p (blownChange p ψ (Pi.single p T + axisCross p u, s, (0 : ℝ)))) := by
  set R : Coord (j + 2) := Pi.single p T + axisCross p u
  have hRp : R p = T := by simp [R]
  have hmem : (R, s, (0 : ℝ)) ∈ blowDom p {q : Coord (j + 2) × Canon.TopologicalSimplex b.len |
      (q.1, Canon.TopologicalSimplex.map f q.2) ∈ C.dom} := by
    constructor <;> simpa [axisScale_zero, hRp] using hT
  have hblow := hψ.fibreDeriv_blownChange_blowFrame (C.isOpen_pullbackDom f)
    (C.isSmoothAlongFibres_pullbackMap f) C'.isPatch.smooth C'.isPatch.isOpen
    (fun q hq ↦ C.time_axis _ hq) C'.time_axis
    (fun q hq ↦ C.isPatch.injective_fibreDeriv (q.1, Canon.TopologicalSimplex.map f q.2) hq)
    C'.isPatch.injective_fibreDeriv
    (K := fun q ↦ coordinateFrame σ C.map (q.1, Canon.TopologicalSimplex.map f q.2))
    (C.isPatch.continuousOn_frame.comp (by fun_prop) fun _ hq ↦ hq) C'.isPatch.continuousOn_frame
    (fun v l hv ↦ C.fibreDeriv_change_frame hψ hframe v l hv) (r := 0) hmem i
  simp only [blowFrame, axisScale_zero, axisBlow_zero, sub_zero, one_mul, hRp,
    hψ.blownChange_self (C.isOpen_pullbackDom f) hmem] at hblow
  refine (congrArg (fibreDeriv (blownChange p ψ) (R, s, (0 : ℝ))) ?_).trans hblow
  change _ = coordinateFrame σ C.map (Pi.single p T, Canon.TopologicalSimplex.map f s) i +
    coordinateFrame σ C.map (Pi.single p T, Canon.TopologicalSimplex.map f s) i p •
      fibreDeriv (axisVector p (Fin.last j).castSucc C.map)
        (Pi.single p T, Canon.TopologicalSimplex.map f s) (axisCross p R)
  simp [R, axisCross_eq_self p (axisCross_self p u)]

/-- **The change takes the tilted frames to each other.** -/
theorem fibreDeriv_endChange_frame
    (hframe : ∀ v, (v, Canon.TopologicalSimplex.map f s) ∈ C.dom → ∀ i,
      inclLinear (j + 2) C'.size
          (fibreDeriv C'.map (ψ v, s)
            (coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (ψ v, s) i)) =
        inclLinear (j + 2) C.size (fibreDeriv C.map (v, Canon.TopologicalSimplex.map f s)
          (coordinateFrame σ C.map (v, Canon.TopologicalSimplex.map f s) i)))
    (u : Coord (j + 2)) (i : Fin (j + 2)) :
    fibreDeriv (C.endChange f C') (u, s)
        (coordinateFrame σ C.map (C.foldAxis (u p, Canon.TopologicalSimplex.map f s)) i +
          coordinateFrame σ C.map (C.foldAxis (u p, Canon.TopologicalSimplex.map f s)) i p •
            fibreDeriv C.foldTime (u p, Canon.TopologicalSimplex.map f s) 1 •
              fibreDeriv (axisVector p (Fin.last j).castSucc C.map)
                (C.foldAxis (u p, Canon.TopologicalSimplex.map f s)) (axisCross p u)) =
      coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (C'.foldAxis (u p, s)) i +
        coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (C'.foldAxis (u p, s)) i p •
          fibreDeriv C'.foldTime (u p, s) 1 •
            fibreDeriv (axisVector p (Fin.last j).castSucc C'.map) (C'.foldAxis (u p, s))
              (axisCross p (C.endChange f C' (u, s))) := by
  set t := Canon.TopologicalSimplex.map f s with ht
  set T := C.foldTime (u p, t) with hT
  set c := fibreDeriv C.foldTime (u p, t) 1 with hc
  set M := coordinateFrame σ C.map (C.foldAxis (u p, t)) i with hM
  set τ := fibreDeriv (axisVector p (Fin.last j).castSucc C.map) (C.foldAxis (u p, t))
    (axisCross p u) with hτ
  set R : Coord (j + 2) := Pi.single p T + axisCross p u with hR
  have hO := C.isOpen_pullbackDom f
  have hRp : R p = T := by simp [R]
  have hMK : coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map
      (C'.foldAxis (u p, s)) i =
      fibreDeriv (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ ψ z.1)
        (Pi.single p T, s) M := by
    have e := C.fibreDeriv_change_frame hψ hframe (Pi.single p T) i (C.foldAxis_mem (u p, t))
    rw [hψ.apply_single T (C.foldAxis_mem (u p, t))] at e
    rw [foldAxis, C.foldTime_eq_reindex f C']
    exact e.symm
  set B := fibreDeriv (blownChange p ψ) (R, s, (0 : ℝ)) with hB
  have hMp : coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map
      (C'.foldAxis (u p, s)) i p = M p := by
    rw [hMK, hψ.fibreDeriv_self hO (v := Pi.single p T) (C.foldAxis_mem (u p, t))]
  have hτp : τ p = 0 := by
    have h := axisBlow_axisVector_self p (Fin.last j).castSucc C.isPatch.isOpen C.isPatch.smooth
      C.time_axis C.isPatch.injective_fibreDeriv (u := R) (s := t) (r := 0)
      (by constructor <;> simpa [axisScale_zero, hRp, foldAxis] using C.foldAxis_mem (u p, t))
    simpa [hτ, axisBlow_zero, hRp, hR, foldAxis, axisCross_eq_self p (axisCross_self p u)] using h
  have hcrossΨ : axisCross p (C.endChange f C' (u, s)) =
      axisCross p (blownChange p ψ (R, s, (0 : ℝ))) := by
    rw [C.endChange_eq hψ, map_add, map_smul, axisCross_single, smul_zero, add_zero]
  have hfold : C'.foldAxis (u p, s) = (Pi.single p T, s) := by
    rw [foldAxis, C.foldTime_eq_reindex f C']
  rw [hMp, C.fibreDeriv_foldTime_eq_reindex f C', hcrossΨ, hfold]
  rw [hfold] at hMK hMp
  have hblow' : B (M + M p • τ) =
      coordinateFrame (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (Pi.single p T, s) i +
      M p • fibreDeriv (axisVector p (Fin.last j).castSucc C'.map) (Pi.single p T, s)
        (axisCross p (blownChange p ψ (R, s, (0 : ℝ)))) := by
    have e := C.fibreDeriv_blownChange_tilt hψ hframe (C.foldAxis_mem (u p, t)) u i
    rwa [hMp] at e
  rw [C.fibreDeriv_endChange_eq hψ, ← ht, ← hT, ← hc, ← hR, ← hB]
  have hwp : (M + M p • c • τ) p = M p := by simp [hτp]
  rw [hwp]
  have hvec : Pi.single p (c * M p) + axisCross p (M + M p • c • τ) =
      c • (M + M p • τ) + (1 - c) • axisCross p M := by
    rw [map_add, map_smul, map_smul, axisCross_eq_self p hτp]
    conv_rhs => arg 1; arg 2; arg 1; rw [← single_add_axisCross p M]
    rw [show (Pi.single p (M p) : Coord (j + 2)) = M p • Pi.single p 1 from single_eq_smul p _,
      show (Pi.single p (c * M p) : Coord (j + 2)) = (c * M p) • Pi.single p 1 from
        single_eq_smul p _]
    module
  rw [hvec, map_add, map_smul, map_smul, hblow', hB,
    C.fibreDeriv_blownChange_cross hψ u (axisCross_self p M), C.endDiff_eq hψ]
  rw [C.fibreDeriv_change_axisCross hψ (C.foldAxis_mem (u p, t)), ← hMK]
  module

/-- At scale zero the scaled times under a point of the end agree with those of the pullback. -/
theorem scaledTimes_endChange (u : Coord (j + 2)) (c : ℝ) :
    scaledTimes p (fun q ↦ (C'.map q).2) C'.func (blownChange p ψ
        (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s,
          (0 : ℝ)), s, (0 : ℝ), c) =
      scaledTimes p (fun q ↦ (C.map (q.1, Canon.TopologicalSimplex.map f q.2)).2)
        (fun q ↦ C.func (q.1, Canon.TopologicalSimplex.map f q.2))
        (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)) + axisCross p u, s,
          (0 : ℝ), c) :=
  IsMemberChange.scaledTimes_blownChange (C.dom_reindex f ▸ (C.reindex f).isAxisPatch)
    C'.isAxisPatch hψ c (C.foldPoint_mem f s u)

/-- The change reaches every point. -/
theorem exists_endChange_eq (w : Coord (j + 2)) : ∃ v, C.endChange f C' (v, s) = w := by
  obtain ⟨v, hv⟩ := hψ.surjective_fibreDeriv (C.isOpen_pullbackDom f)
    (C.isSmoothAlongFibres_pullbackMap f) C'.isPatch.smooth
    (fun q hq ↦ C.isPatch.injective_fibreDeriv (q.1, Canon.TopologicalSimplex.map f q.2) hq)
    (C.foldAxis_mem (w p, Canon.TopologicalSimplex.map f s)) (axisCross p w)
  have hvp : v p = 0 := by
    have e := congrFun hv p
    rwa [hψ.fibreDeriv_self (C.isOpen_pullbackDom f)
      (C.foldAxis_mem (w p, Canon.TopologicalSimplex.map f s)), axisCross_self] at e
  refine ⟨Pi.single p (w p) + v, ?_⟩
  rw [endChange]
  simp only [Pi.add_apply, Pi.single_eq_same, hvp, add_zero, map_add, axisCross_single,
    zero_add, axisCross_eq_self p hvp]
  rw [C.endDiff_eq hψ]
  exact (congrArg (Pi.single p (w p) + ·) hv).trans (single_add_axisCross p w)

/-- The change keeps the rows across the axis. -/
theorem axisRows_endChange (u : Coord (j + 2)) (r : Fin (j + 1)) (hr : r ≠ Fin.last j) :
    axisRows p (C.endChange f C' (u, s)) r = axisRows p u r := by
  set t := Canon.TopologicalSimplex.map f s
  have hlt : (r : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 r.isLt) fun e' ↦
    hr (Fin.ext e')
  have e := congrFun (C.scaledTimes_endChange hψ u 0) r.castSucc
  rw [IsAxisPatch.scaledTimes_of_ne (Fin.castSucc_lt_last r).ne,
    IsAxisPatch.scaledTimes_of_ne (Fin.castSucc_lt_last r).ne] at e
  simp only [axisScale_zero, sub_zero, one_mul, Pi.add_apply, Pi.single_eq_same,
    axisCross_self, add_zero] at e
  rw [hψ.blownChange_self (C.isOpen_pullbackDom f) (C.foldPoint_mem f s u)] at e
  simp only [Pi.add_apply, Pi.single_eq_same, axisCross_self, add_zero] at e
  have hs : (C'.map (Pi.single p (C.foldTime (u p, t)), s)).2 r.castSucc =
      (C.map (Pi.single p (C.foldTime (u p, t)), t)).2 r.castSucc := by
    have hP := congrArg Prod.snd
      (hψ.point_eq (Pi.single p (C.foldTime (u p, t))) (C.foldAxis_mem (u p, t)))
    rw [hψ.apply_single (C.foldTime (u p, t)) (C.foldAxis_mem (u p, t))] at hP
    exact congrFun hP _
  rw [hs, add_right_inj] at e
  rw [axisRows_eq_rowPart p _ hlt, axisRows_eq_rowPart p _ hlt]
  refine (congrFun (rowPart_congr p fun l hl ↦ ?_) _).trans (e.trans
    (congrFun (rowPart_congr p fun l hl ↦ by simp [hl.ne, axisCross_apply]) _))
  rw [C.endChange_eq hψ]
  simp [hl.ne]

/-- The change keeps the second derivative of the function across the axis. -/
theorem fibreDeriv_func_endChange (u : Coord (j + 2)) :
    fibreDeriv (fibreDeriv C'.func)
        (Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s)), s)
        (axisCross p (C.endChange f C' (u, s))) (axisCross p (C.endChange f C' (u, s))) =
      fibreDeriv (fibreDeriv C.func)
        (C.foldAxis (u p, Canon.TopologicalSimplex.map f s)) (axisCross p u) (axisCross p u) := by
  set t := Canon.TopologicalSimplex.map f s
  have e₁ := congrFun (C.scaledTimes_endChange hψ u 1) (Fin.last (j + 1))
  have e₀ := congrFun (C.scaledTimes_endChange hψ u 0) (Fin.last (j + 1))
  rw [IsAxisPatch.scaledTimes_last, IsAxisPatch.scaledTimes_last] at e₁ e₀
  simp only [zero_mul, add_zero] at e₀
  rw [e₀, add_right_inj, one_mul, one_mul, axisZoom_zero p C'.smooth,
    axisZoom_zero p ((C.smooth.pullback (Canon.TopologicalSimplex.map f).continuous).mono
      fun _ _ ↦ trivial)] at e₁
  have hblown : axisCross p (blownChange p ψ
      (Pi.single p (C.foldTime (u p, t)) + axisCross p u, s, (0 : ℝ))) =
      axisCross p (C.endChange f C' (u, s)) := by
    rw [C.endChange_eq hψ, map_add, map_smul, axisCross_single, smul_zero, add_zero]
  dsimp only at e₁
  rw [hblown, hψ.blownChange_self (C.isOpen_pullbackDom f) (C.foldPoint_mem f s u)] at e₁
  simp only [map_add, axisCross_single, zero_add, Pi.add_apply, Pi.single_eq_same,
    axisCross_self, add_zero, axisCross_eq_self p (axisCross_self p u)] at e₁
  exact mul_left_cancel₀ (by norm_num : (2⁻¹ : ℝ) ≠ 0) e₁

/-- The colours of the axes agree on faces. -/
theorem axisColour_eq_reindex
    (hcol : ∀ v, (v, Canon.TopologicalSimplex.map f s) ∈ C.dom → ∀ β,
      (ψ v, s) ∈ C'.colourSet β ↔ (v, Canon.TopologicalSimplex.map f s) ∈ C.colourSet β) :
    C'.axisColour = C.axisColour := by
  have hgrid : C'.starGrid = C.starGrid.comap (Canon.TopologicalSimplex.map f) :=
    C.starGrid_eq_reindex f rfl C'
  set X := spanPoint C'.starGrid 0 s
  have hX : X ∈ Icc (C'.axisStart s) (C'.axisEnd s) := spanPoint_mem ⟨le_rfl, zero_le_one⟩ s
  have hX' : X ∈ Icc (C.axisStart (Canon.TopologicalSimplex.map f s))
      (C.axisEnd (Canon.TopologicalSimplex.map f s)) := by
    rw [axisStart, axisEnd, hgrid] at hX
    exact hX
  have hmem := C.axis_mem_dom hX'
  have e := (hcol _ hmem C.axisColour).2 (C.mem_colourSet_axisColour hX')
  rw [hψ.apply_single _ hmem] at e
  exact by_contra fun hne ↦ disjoint_left.1 (C'.pairwise_disjoint_colourSet hne)
    (C'.mem_colourSet_axisColour hX) e

/-- The change keeps the places of the blown up points. -/
theorem place_endChange (u : Coord (j + 2)) (t : Coord (j + 2)) :
    inclLinear (j + 2) (blowCoords j C'.size) (blowPosition 1 (fibreDeriv C'.map
        (C'.foldAxis (C.endChange f C' (u, s) p, s)) (axisCross p (C.endChange f C' (u, s)))) 0,
          t) =
      inclLinear (j + 2) (blowCoords j C.size) (blowPosition 1 (fibreDeriv C.map
        (C.foldAxis (u p, Canon.TopologicalSimplex.map f s)) (axisCross p u)) 0, t) := by
  have hmem := C.foldAxis_mem (u p, Canon.TopologicalSimplex.map f s)
  have hself : C.endChange f C' (u, s) p = u p := by
    simp [endChange, C.endDiff_self hψ (u p) (axisCross_self p u)]
  refine inclLinear_blowPosition_congr ?_ (fun i ↦ by simp [Sites.inclLinear_fst]) 1
  rw [hself, endChange, map_add, axisCross_single, zero_add,
    axisCross_eq_self p (C.endDiff_self hψ _ (axisCross_self p u)), C.endDiff_eq hψ, foldAxis,
    C.foldTime_eq_reindex f C']
  have e := hψ.inclLinear_fibreDeriv (C.isOpen_pullbackDom f)
    (C.isSmoothAlongFibres_pullbackMap f) C'.isPatch.smooth
    (v := Pi.single p (C.foldTime (u p, Canon.TopologicalSimplex.map f s))) hmem (axisCross p u)
  rwa [hψ.apply_single _ hmem] at e

omit hψ in
/-- **The models at the end of the shrink differ on faces by changes linear across the axis.** -/
theorem exists_isLinearChange_shrinkEnd
    {ρ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (f : b ⟶ a) (hρ : ρ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart p Q ρ)
    {L : C(Canon.TopologicalSimplex a.len, ℝ)} {L' : C(Canon.TopologicalSimplex b.len, ℝ)}
    (hL : ∀ s, L' s = L (Canon.TopologicalSimplex.map f s)) :
    ∃ Ψ, IsLinearChange p ((C.shrinkEnd L).comap (Canon.TopologicalSimplex.map f))
      (C'.shrinkEnd L') Ψ := by
  subst hρ
  choose ψ hψ hψd using fun s ↦ C.exists_reindexChange f C' s
  have hgrid : C'.starGrid = C.starGrid.comap (Canon.TopologicalSimplex.map f) :=
    C.starGrid_eq_reindex f rfl C'
  have hfold : ∀ X s, C'.foldAxis (X, s) =
      (Pi.single p (C.foldTime (X, Canon.TopologicalSimplex.map f s)), s) := fun X s ↦ by
    rw [foldAxis, C.foldTime_eq_reindex f C']
  have haxis : ∀ (z : ℝ × Canon.TopologicalSimplex b.len),
      (C.foldAxis (z.1, Canon.TopologicalSimplex.map f z.2)) ∈ C.dom ∧
        ψ z.2 (Pi.single p (C.foldTime (z.1, Canon.TopologicalSimplex.map f z.2))) =
          Pi.single p (C.foldTime (z.1, Canon.TopologicalSimplex.map f z.2)) := fun z ↦
    ⟨C.foldAxis_mem _, (hψ z.2).apply_single _ (C.foldAxis_mem _)⟩
  have hpoint : ∀ z : ℝ × Canon.TopologicalSimplex b.len,
      inclLinear (j + 2) C'.size (C'.map (C'.foldAxis z)) = inclLinear (j + 2) C.size
        (C.map (C.foldAxis (z.1, Canon.TopologicalSimplex.map f z.2))) := fun z ↦ by
    rw [hfold z.1 z.2]
    exact (congrArg (fun v ↦ inclLinear (j + 2) C'.size (C'.map (v, z.2))) (haxis z).2).symm.trans
      ((hψ z.2).point_eq _ (haxis z).1)
  have hself : ∀ q, C.endChange f C' q p = q.1 p := fun q ↦ by
    simp [endChange, C.endDiff_self (hψ q.2) (q.1 p) (axisCross_self p q.1)]
  refine ⟨C.endChange f C', ?_⟩
  exact
    { smooth := C.isSmoothAlongFibres_endChange f C'
      surjective := fun s w ↦ C.exists_endChange_eq (hψ s) w
      grid_eq := hgrid
      colour_eq := let ⟨s⟩ : Nonempty (Canon.TopologicalSimplex b.len) := inferInstance
        C.axisColour_eq_reindex (hψ s) fun v hv β ↦ (hψd s v hv).2.2 β
      profile_eq := funext fun z ↦
        C.starProfile.extension_eq C'.starProfile (C.foldSet_eq_reindex f rfl C' z.2)
          (fun x hx ↦ C.profile_eq_reindex f rfl C' hx)
          (fun i ↦ gridOf_reindex (σ := σ) f (lastDirections j 1) i z.2) z.1
      shift_eq := funext fun z ↦ funext fun r ↦ by
        change (C'.map (C'.foldAxis z)).2 r.castSucc =
          (C.map (C.foldAxis (z.1, Canon.TopologicalSimplex.map f z.2))).2 r.castSucc
        exact congrFun (congrArg Prod.snd (hpoint z)) _
      label_eq := funext fun z ↦ by
        change (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f) C'.map (C'.foldAxis z)).2 =
          (coordinateValue σ C.map (C.foldAxis (z.1, Canon.TopologicalSimplex.map f z.2))).2
        have e := (hψd z.2 _ (haxis z).1).2.1
        rw [hfold z.1 z.2]
        exact (congrArg (fun v ↦ (coordinateValue (σ.reindex some (fun _ ↦ OrderHom.id) f)
          C'.map (v, z.2)).2) (haxis z).2).symm.trans e
      time_eq := fun q ↦ by
        simp [AxisModel.axisTime, AxisModel.comap, shrinkEnd, hself]
      row_eq := fun q r hr ↦ C.axisRows_endChange (hψ q.2) q.1 r hr
      form_eq := fun q ↦ by
        change (C'.shrinkEnd L').form
            ((C.shrinkEnd L).axisTime p (q.1, Canon.TopologicalSimplex.map f q.2), q.2)
            (C.endChange f C' q) (C.endChange f C' q) =
          (C.shrinkEnd L).form
            ((C.shrinkEnd L).axisTime p (q.1, Canon.TopologicalSimplex.map f q.2),
              Canon.TopologicalSimplex.map f q.2) q.1 q.1
        rw [axisTime_shrinkEnd, form_shrinkEnd, form_shrinkEnd, hfold, hL]
        exact congrArg (_ * ·) (C.fibreDeriv_func_endChange (hψ q.2) q.1)
      place_eq := fun q t ↦ C.place_endChange (hψ q.2) q.1 t
      frame_eq := fun q i ↦ by
        have e := C.fibreDeriv_endChange_frame (hψ q.2) (fun v hv ↦ (hψd q.2 v hv).1) q.1 i
        simpa [AxisModel.tiltedFrame, AxisModel.axisTime, AxisModel.comap, shrinkEnd, hself]
          using e
      left_eq := ContinuousMap.ext fun s ↦
        C.starProfile.lowerPoint_eq C'.starProfile (C.foldSet_eq_reindex f rfl C' s)
          (fun x hx ↦ C.profile_eq_reindex f rfl C' hx)
          (fun i ↦ gridOf_reindex (σ := σ) f (lastDirections j 1) i s) (θ := 1 / 3) (by norm_num)
            (by norm_num)
      right_eq := ContinuousMap.ext fun s ↦
        C.starProfile.upperPoint_eq C'.starProfile (C.foldSet_eq_reindex f rfl C' s)
          (fun x hx ↦ C.profile_eq_reindex f rfl C' hx)
          (fun i ↦ gridOf_reindex (σ := σ) f (lastDirections j 1) i s) (θ := 1 / 3) (by norm_num)
            (by norm_num)
      axis := fun X s ↦ by
        simp [endChange, axisCross_single]
      linear := fun q v hv ↦ by
        rw [C.fibreDeriv_endChange_cross q.1 hv,
          C.fibreDeriv_endChange_cross (Pi.single p (q.1 p)) hv, Pi.single_eq_same] }

end CobordismGeneral.Generation.BirthChart
