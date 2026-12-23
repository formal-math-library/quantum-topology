/-
Planar isotopy pieces of two moving links with one shadow.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Stretch
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.SecondMove
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SubFamily

/-!
# Pieces along paths of drawings

Between two times a path of drawings of the slices of a surface is an isotopy of the plane, and so
is the path of the switched drawings for a second moving link with the same shadow, as the
crossings keep being reversed or not.  So the times between events form regular pair stretches.

## Main definitions

* `LinkCobordism.sweepOfPart`: the sweep along a part of a moving link.

## Main results

* `LinkCobordism.isSweptOut_relabel_of_path`, `LinkCobordism.isSweptOut_switched_of_path`;
* `CurveFamily.exists_drawing_path_through`;
* `LinkCobordism.exists_hasPairStretch_regular`: regular stretches;
* `LinkCobordism.exists_flank_before`, `LinkCobordism.exists_flank_after`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

open LinkHomology

namespace CurveFamily

variable {F F' : CurveFamily} {t t' : ℝ}

/-- Along a path of drawings the reversed crossings stay. -/
theorem IsShadowTwin.reversedCrossings_eq_of_path
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) {D : LinkDiagram}
    (htt : t ≤ t') (hsub : Icc t t' ⊆ Icc (0 : ℝ) 1)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc t t', (F.link (hsub hτ)).IsGeneric)
    (P : ∀ τ : Icc t t', D.Drawing (F.link (hsub τ.2)))
    (hP : ∀ c, Continuous fun τ => (P τ).crossingPoint c) (τ : Icc t t') :
    (P τ).reversedCrossings (F'.link (hsub τ.2)) e =
      (P ⟨t, left_mem_Icc.2 htt⟩).reversedCrossings
        (F'.link (hsub (left_mem_Icc.2 htt))) e := by
  let g : Icc t t' → Finset (Fin D.numCrossings) := fun x =>
    (P x).reversedCrossings (F'.link (hsub x.2)) e
  show g τ = g ⟨t, left_mem_Icc.2 htt⟩
  rcases htt.eq_or_lt with rfl | hlt
  · exact congrArg g (Subtype.ext (le_antisymm τ.2.2 τ.2.1))
  have hα : t ∈ Icc (0 : ℝ) 1 := hsub (left_mem_Icc.2 hlt.le)
  have hβ : t' ∈ Icc (0 : ℝ) 1 := hsub (right_mem_Icc.2 hlt.le)
  have hφ : ∀ x : Icc (0 : ℝ) 1, t + x.1 * (t' - t) ∈ Icc t t' := fun x =>
    ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
  let φ : Icc (0 : ℝ) 1 → Icc t t' := fun x => ⟨_, hφ x⟩
  have hc : ∀ c, Continuous fun x : Icc (0 : ℝ) 1 => (P (φ x)).crossingPoint c := fun c =>
    (hP c).comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)
  have hstay : ∀ x, g (φ x) = g (φ 0) := fun x =>
    IsShadowTwin.reversedCrossings_eq (F := F.subFamily hα hβ) (F' := F'.subFamily hα hβ) (e := e)
      (fun i q => he i _) (fun x hx => hgen _ (hφ ⟨x, hx⟩)) (fun x => P (φ x)) hc x
  have hx : (τ.1 - t) / (t' - t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [τ.2.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [τ.2.2])⟩
  have h1 : φ ⟨_, hx⟩ = τ :=
    Subtype.ext (by simp [φ, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')])
  have h0 : φ 0 = ⟨t, left_mem_Icc.2 hlt.le⟩ := Subtype.ext (by simp [φ])
  rw [← h1, hstay, h0]

/-- Near a time of general position a drawing lies on paths of drawings. -/
theorem exists_drawing_path_through {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hgen : (F.link hs).IsGeneric) {D : LinkDiagram} (V : D.Drawing (F.link hs)) :
    ∃ r > 0, ∀ t t', ∀ hst : s ∈ Icc t t', s - r < t → t' < s + r →
      ∀ hsub : Icc t t' ⊆ Icc (0 : ℝ) 1, ∃ P : ∀ τ : Icc t t', D.Drawing (F.link (hsub τ.2)),
        (∀ c, (P ⟨s, hst⟩).crossingPoint c = V.crossingPoint c) ∧
        (∀ c, Continuous fun τ => (P τ).crossingPoint c) ∧
        ∀ τ k, ((P τ).freeCircle k).1 = (V.freeCircle k).1 := by
  obtain ⟨U, hU, hUW⟩ := F.exists_drawing_near hs hgen
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨W, hW₀, hWc, hWk⟩ := hUW s hs (mem_of_mem_nhds hU) D V
  refine ⟨r, hr, fun t t' hst ht ht' hsub => ?_⟩
  have hmem : ∀ τ : Icc t t', τ.1 ∈ U := fun τ => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [τ.2.1, τ.2.2])
  exact ⟨fun τ => W τ.1 (hsub τ.2) (hmem τ), fun c => hW₀ _ c, fun c =>
    (hWc c).comp (continuous_subtype_val.subtype_mk fun τ => ⟨hmem τ, hsub τ.2⟩),
    fun τ k => hWk _ _ _ k⟩

end CurveFamily

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t t' : ℝ}
  {F F' : CurveFamily} (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
  (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))

/-- The sweep of a surface along a part of a moving link. -/
def sweepOfPart (htt : t ≤ t') (hsub : Icc t t' ⊆ Icc (0 : ℝ) 1) :
    T.Sweep t t' (F.link (hsub (left_mem_Icc.2 htt))) (F.link (hsub (right_mem_Icc.2 htt))) where
  le := htt
  link τ := F.link (hsub (projIcc t t' htt τ).2)
  component _ := Equiv.refl (Fin F.numComponents)
  final := Equiv.refl (Fin F.numComponents)
  start_eq i u := congrArg (fun x : Icc t t' => (F.link (hsub x.2)).curve i u) (projIcc_left htt)
  final_eq i := ⟨.id, fun u =>
    (congrArg (fun x : Icc t t' => (F.link (hsub x.2)).curve i u) (projIcc_right htt)).symm⟩
  continuousOn i := by
    have hC : Continuous fun q : ℝ × ℝ =>
        !₂[(F.plane i q).1, (F.plane i q).2, F.height i q] := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j
      exacts [(F.contDiff_plane i).continuous.fst, (F.contDiff_plane i).continuous.snd,
        (F.contDiff_height i).continuous]
    exact (hC.comp ((continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)).continuousOn
  continuousOn_deriv i := by
    have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ => !₂[(F.plane i q).1, (F.plane i q).2, F.height i q] := by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j
      exacts [(F.contDiff_plane i).fst, (F.contDiff_plane i).snd, F.contDiff_height i]
    exact ((contDiff_partialParam hC).continuous.comp ((continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)).continuousOn.congr
        fun q _ => (hasDerivAt_param (hC.differentiable (by simp) _)).deriv
  isSliceAt τ hτ := by
    convert hT τ (hsub hτ) using 3
    exact congrArg Subtype.val (projIcc_of_mem htt hτ)

include hT in
/-- A path of drawings is an isotopy of the plane between drawings at the places of its ends. -/
theorem isSweptOut_relabel_of_path (htt : t ≤ t') (hsub : Icc t t' ⊆ Icc (0 : ℝ) 1)
    {D D' : LinkDiagram} (P : ∀ τ : Icc t t', D.Drawing (F.link (hsub τ.2)))
    (hP : ∀ c, Continuous fun τ => (P τ).crossingPoint c) {R : D.Relabelling D'}
    {V : D.Drawing (F.link (hsub (left_mem_Icc.2 htt)))}
    {V' : D'.Drawing (F.link (hsub (right_mem_Icc.2 htt)))}
    (hV : ∀ c, V.crossingPoint c = (P ⟨t, left_mem_Icc.2 htt⟩).crossingPoint c)
    (hV' : ∀ c, V'.crossingPoint (R.crossing c) =
      (P ⟨t', right_mem_Icc.2 htt⟩).crossingPoint c)
    (hk : ∀ τ k, ((P τ).freeCircle k).1 = (V.freeCircle k).1)
    (hk' : ∀ k, ((V'.freeCircle (R.circle k)).1 : Fin F.numComponents) = (V.freeCircle k).1) :
    (MovieStep.relabel R).IsSweptOut T t t' V V' :=
  ⟨sweepOfPart hT htt hsub, fun τ => P (projIcc t t' htt τ), fun c =>
    ⟨((hP c).comp continuous_projIcc).continuousOn,
      (congrArg (fun x => (P x).crossingPoint c) (projIcc_left htt)).trans (hV c).symm,
      (congrArg (fun x => (P x).crossingPoint c) (projIcc_right htt)).trans (hV' c).symm⟩,
    fun k => ⟨fun _ _ => hk _ k, hk' k⟩⟩

include hT' in
/-- So is the path of the switched drawings. -/
theorem isSweptOut_switched_of_path {e : Fin F.numComponents ≃ Fin F'.numComponents}
    (he : F.IsShadowTwin F' e) (htt : t ≤ t') (hsub : Icc t t' ⊆ Icc (0 : ℝ) 1)
    {D : LinkDiagram} (P : ∀ τ : Icc t t', D.Drawing (F.link (hsub τ.2)))
    (hP : ∀ c, Continuous fun τ => (P τ).crossingPoint c) {U : Finset (Fin D.numCrossings)}
    (hU : ∀ τ, (P τ).reversedCrossings (F'.link (hsub τ.2)) e = U) {E : LinkDiagram}
    {R : (D.switchSet U).Relabelling E}
    {V : (D.switchSet U).Drawing (F'.link (hsub (left_mem_Icc.2 htt)))}
    {V' : E.Drawing (F'.link (hsub (right_mem_Icc.2 htt)))}
    (hV : ∀ c : Fin D.numCrossings,
      V.crossingPoint c = (P ⟨t, left_mem_Icc.2 htt⟩).crossingPoint c)
    (hV' : ∀ c : Fin D.numCrossings,
      V'.crossingPoint (R.crossing c) = (P ⟨t', right_mem_Icc.2 htt⟩).crossingPoint c)
    (hk : ∀ τ (k : Fin D.numFreeCircles),
      e ((P τ).freeCircle k).1 = ((V.freeCircle k).1 : Fin F'.numComponents))
    (hk' : ∀ k : Fin D.numFreeCircles,
      ((V'.freeCircle (R.circle k)).1 : Fin F'.numComponents) = (V.freeCircle k).1) :
    (MovieStep.relabel R).IsSweptOut T' t t' V V' :=
  isSweptOut_relabel_of_path hT' htt hsub
    (fun τ => ((P τ).reversedSwitching (he.shadow_eq _) (hU τ)).drawing)
    (fun c : Fin D.numCrossings => (hP c).congr fun τ =>
      (((P τ).reversedSwitching (he.shadow_eq _) (hU τ)).crossingPoint_drawing c).symm)
    (fun c : Fin D.numCrossings => (hV c).trans
      (((P _).reversedSwitching (he.shadow_eq _) (hU _)).crossingPoint_drawing c).symm)
    (fun c : Fin D.numCrossings => (hV' c).trans
      (((P _).reversedSwitching (he.shadow_eq _) (hU _)).crossingPoint_drawing c).symm)
    hk hk'

include hT hT' in
/-- **A regular stretch is a pair stretch**: where two moving links have one shadow in general
position, drawings at the ends differ by a relabelling along moving crossings, the reversed
crossings correspond, and the movies of the relabelling and of the switched one are pair twins
for any parities kept by it. -/
theorem exists_hasPairStretch_regular {e : Fin F.numComponents ≃ Fin F'.numComponents}
    (he : F.IsShadowTwin F' e) (htt : t < t') (hsub : Icc t t' ⊆ Icc (0 : ℝ) 1)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc t t', (F.link (hsub hτ)).IsGeneric) {D D' : LinkDiagram}
    (V : D.Drawing (F.link (hsub (left_mem_Icc.2 htt.le))))
    (V' : D'.Drawing (F.link (hsub (right_mem_Icc.2 htt.le)))) :
    ∃ R : D.Relabelling D',
      V'.reversedCrossings (F'.link (hsub (right_mem_Icc.2 htt.le))) e =
        (V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 htt.le))) e).map
          R.crossing.toEmbedding ∧
      ∀ {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin D'.numCrossings)}
        (hU : V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 htt.le))) e = U)
        (hU' : V'.reversedCrossings (F'.link (hsub (right_mem_Icc.2 htt.le))) e = U')
        (odd : Fin D.numCrossings → Bool) (odd' : Fin D'.numCrossings → Bool),
          (∀ c ∈ U, odd' (R.crossing c) = odd c) →
          HasPairStretch T T' t t' (V.reversedSwitching (he.shadow_eq _) hU)
            (V'.reversedSwitching (he.shadow_eq _) hU') odd odd' := by
  obtain ⟨P, hP₀, hPc, hPk⟩ := CurveFamily.exists_drawing_path htt.le hsub hgen V
  obtain ⟨R, hRs, hRf⟩ := (P ⟨t', right_mem_Icc.2 htt.le⟩).exists_isMatched V'
  have hR : ∀ c, V'.crossingPoint (R.crossing c) =
      (P ⟨t', right_mem_Icc.2 htt.le⟩).crossingPoint c := fun c => by
    rw [← V'.shadow_strand (R.crossing c) true]
    exact congrArg (fun q : Fin F.numComponents × ℝ =>
      (F.link (hsub (right_mem_Icc.2 htt.le))).shadow q.1 q.2) (hRs c true)
  have hrev : ∀ τ, (P τ).reversedCrossings (F'.link (hsub τ.2)) e =
      V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 htt.le))) e := fun τ =>
    (he.reversedCrossings_eq_of_path htt.le hsub hgen P hPc τ).trans
      (LinkDiagram.Drawing.reversedCrossings_congr hP₀)
  have heq : V'.reversedCrossings (F'.link (hsub (right_mem_Icc.2 htt.le))) e =
      (V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 htt.le))) e).map
        R.crossing.toEmbedding := by
    rw [← hrev ⟨t', right_mem_Icc.2 htt.le⟩]
    exact LinkDiagram.Drawing.reversedCrossings_map R.crossing hR
  refine ⟨R, heq, fun {U U'} hU hU' odd odd' hodd => ?_⟩
  obtain rfl : U' = U.map R.crossing.toEmbedding := by rw [← hU', heq, hU]
  have hM : (MovieStep.relabel R).IsSweptOut T t t' V V' :=
    isSweptOut_relabel_of_path hT htt.le hsub P hPc (fun c => (hP₀ c).symm) hR hPk
      fun k => (hRf k).trans (hPk _ k)
  have hM' : (MovieStep.relabel (R.switchSet U)).IsSweptOut T' t t'
      (V.reversedSwitching (he.shadow_eq _) hU).drawing
      (V'.reversedSwitching (he.shadow_eq _) hU').drawing :=
    isSweptOut_switched_of_path hT' he htt.le hsub P hPc (fun τ => (hrev τ).trans hU)
      (fun c => (LinkDiagram.Drawing.Switching.crossingPoint_drawing _ c).trans (hP₀ c).symm)
      (fun c => (LinkDiagram.Drawing.Switching.crossingPoint_drawing _ (R.crossing c)).trans (hR c))
      (fun τ k => congrArg e (hPk τ k))
      fun k => congrArg e ((hRf k).trans (hPk _ k))
  have hend := hT t' (hsub (right_mem_Icc.2 htt.le))
  have hend' := hT' t' (hsub (right_mem_Icc.2 htt.le))
  refine ⟨.cons (.nil V) (.relabel R) htt hend hM,
    .cons (.nil _) (.relabel (R.switchSet U)) htt hend' hM', _, _, ?_, ?_,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel R) htt hend hM,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt hend' hM', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · exact (Twin.isPairTwinMap_relabel (Twin.switchSet D U odd)
      (Twin.switchSet D' _ odd') R _ (fun _ => rfl) rfl hodd (R.point_switchPoint U)).id_comp

include hT hT' in
/-- Shortly before a time of general position a drawing is reached by an isotopy of the plane, and
so is the switched drawing renumbered. -/
theorem exists_flank_before {e : Fin F.numComponents ≃ Fin F'.numComponents}
    (he : F.IsShadowTwin F' e) {l s : ℝ} (hl : l < s) (hsub : Icc l s ⊆ Icc (0 : ℝ) 1)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc l s, (F.link (hsub hτ)).IsGeneric) {D : LinkDiagram}
    (V : D.Drawing (F.link (hsub (right_mem_Icc.2 hl.le)))) :
    ∃ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (V₀ : D.Drawing (F.link ht)), l < t ∧ t < s ∧
      V₀.reversedCrossings (F'.link ht) e =
        V.reversedCrossings (F'.link (hsub (right_mem_Icc.2 hl.le))) e ∧
      (MovieStep.relabel D.identityRelabelling).IsSweptOut T t s V₀ V ∧
      ∀ {U : Finset (Fin D.numCrossings)}
        (hU : V.reversedCrossings (F'.link (hsub (right_mem_Icc.2 hl.le))) e = U)
        (hU₀ : V₀.reversedCrossings (F'.link ht) e = U)
        (σ : Fin D.numCrossings ≃ Fin D.numCrossings),
        (MovieStep.relabel ((D.switchSet U).renumberRelabelling (m := D.numCrossings)
            σ)).IsSweptOut T' t s (V₀.reversedSwitching (he.shadow_eq _) hU₀).drawing
          ((V.reversedSwitching (he.shadow_eq _) hU).drawing.renumber
            (m := D.numCrossings) σ) := by
  obtain ⟨r, hr, hpath⟩ :=
    CurveFamily.exists_drawing_path_through _ (hgen s (right_mem_Icc.2 hl.le)) V
  obtain ⟨t, hlt, hts⟩ := exists_between (max_lt hl (sub_lt_self s hr) : max l (s - r) < s)
  have hlt' := (le_max_left l (s - r)).trans_lt hlt
  have hsub' : Icc t s ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_left hlt'.le).trans hsub
  obtain ⟨P, hPs, hPc, hPk⟩ := hpath t s ⟨hts.le, le_rfl⟩
    ((le_max_right l (s - r)).trans_lt hlt) (by linarith) hsub'
  have hstay := he.reversedCrossings_eq_of_path hts.le hsub'
    (fun τ hτ => hgen τ ⟨hlt'.le.trans hτ.1, hτ.2⟩) P hPc
  refine ⟨t, hsub' (left_mem_Icc.2 hts.le), P ⟨t, left_mem_Icc.2 hts.le⟩, hlt', hts, ?_, ?_, ?_⟩
  · exact (hstay ⟨s, right_mem_Icc.2 hts.le⟩).symm.trans
      (LinkDiagram.Drawing.reversedCrossings_congr hPs)
  · exact isSweptOut_relabel_of_path hT hts.le hsub' P hPc (fun _ => rfl) (fun c => (hPs c).symm)
      (fun τ k => (hPk τ k).trans (hPk _ k).symm) fun k => (hPk _ k).symm
  · intro U hU hU₀ σ
    have hcp : ∀ c : Fin D.numCrossings, ((V.reversedSwitching (he.shadow_eq _) hU).drawing.renumber
        (m := D.numCrossings) σ).crossingPoint (σ c) =
        (P ⟨s, right_mem_Icc.2 hts.le⟩).crossingPoint c := fun c =>
      (congrArg (V.reversedSwitching (he.shadow_eq _) hU).drawing.crossingPoint
        (σ.symm_apply_apply c)).trans
      ((LinkDiagram.Drawing.Switching.crossingPoint_drawing _ c).trans (hPs c).symm)
    exact isSweptOut_switched_of_path hT' he hts.le hsub' P hPc (U := U)
      (fun τ => (hstay τ).trans hU₀)
      (fun c => LinkDiagram.Drawing.Switching.crossingPoint_drawing _ c) hcp
      (fun τ k => congrArg e ((hPk τ k).trans (hPk _ k).symm)) fun k => congrArg e (hPk _ k).symm

include hT hT' in
/-- Shortly after such a time a drawing is left by one, and so is the switched drawing
renumbered. -/
theorem exists_flank_after {e : Fin F.numComponents ≃ Fin F'.numComponents}
    (he : F.IsShadowTwin F' e) {s u : ℝ} (hu : s < u) (hsub : Icc s u ⊆ Icc (0 : ℝ) 1)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc s u, (F.link (hsub hτ)).IsGeneric) {D : LinkDiagram}
    (V : D.Drawing (F.link (hsub (left_mem_Icc.2 hu.le)))) :
    ∃ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (V₁ : D.Drawing (F.link ht)), s < t ∧ t < u ∧
      V₁.reversedCrossings (F'.link ht) e =
        V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 hu.le))) e ∧
      (MovieStep.relabel D.identityRelabelling).IsSweptOut T s t V V₁ ∧
      ∀ {U : Finset (Fin D.numCrossings)}
        (hU : V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 hu.le))) e = U)
        (hU₁ : V₁.reversedCrossings (F'.link ht) e = U)
        (σ : Fin D.numCrossings ≃ Fin D.numCrossings),
        (MovieStep.relabel ((D.switchSet U).renumberRelabellingBack (m := D.numCrossings)
            σ)).IsSweptOut T' s t
          ((V.reversedSwitching (he.shadow_eq _) hU).drawing.renumber (m := D.numCrossings) σ)
          (V₁.reversedSwitching (he.shadow_eq _) hU₁).drawing := by
  obtain ⟨r, hr, hpath⟩ :=
    CurveFamily.exists_drawing_path_through _ (hgen s (left_mem_Icc.2 hu.le)) V
  obtain ⟨t, hst, htu⟩ := exists_between (lt_min hu (lt_add_of_pos_right s hr) : s < min u (s + r))
  have htu' := htu.trans_le (min_le_left u (s + r))
  have hsub' : Icc s t ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_right htu'.le).trans hsub
  obtain ⟨P, hPs, hPc, hPk⟩ := hpath s t ⟨le_rfl, hst.le⟩ (by linarith)
    (htu.trans_le (min_le_right u (s + r))) hsub'
  have hstay := he.reversedCrossings_eq_of_path hst.le hsub'
    (fun τ hτ => hgen τ ⟨hτ.1, hτ.2.trans htu'.le⟩) P hPc
  have hrev : ∀ τ, (P τ).reversedCrossings (F'.link (hsub' τ.2)) e =
      V.reversedCrossings (F'.link (hsub (left_mem_Icc.2 hu.le))) e := fun τ =>
    (hstay τ).trans (LinkDiagram.Drawing.reversedCrossings_congr hPs)
  refine ⟨t, hsub' (right_mem_Icc.2 hst.le), P ⟨t, right_mem_Icc.2 hst.le⟩, hst, htu', ?_, ?_, ?_⟩
  · exact hrev _
  · exact isSweptOut_relabel_of_path hT hst.le hsub' P hPc (fun c => (hPs c).symm) (fun _ => rfl)
      hPk fun k => hPk _ k
  · intro U hU hU₁ σ
    let Q : ∀ τ : Icc s t, ((D.switchSet U).renumber (m := D.numCrossings) σ).Drawing
        (F'.link (hsub' τ.2)) := fun τ =>
      ((P τ).reversedSwitching (he.shadow_eq _) ((hrev τ).trans hU)).drawing.renumber
        (m := D.numCrossings) σ
    have hQ : ∀ (τ : Icc s t) (x : Fin D.numCrossings),
        (Q τ).crossingPoint x = (P τ).crossingPoint (σ.symm x) := fun τ x =>
      LinkDiagram.Drawing.Switching.crossingPoint_drawing _ (σ.symm x)
    have hQc : ∀ x : Fin D.numCrossings, Continuous fun τ => (Q τ).crossingPoint x := fun x =>
      (hPc (σ.symm x)).congr fun τ => (hQ τ x).symm
    exact isSweptOut_relabel_of_path hT' hst.le hsub' Q hQc
      (fun x => (LinkDiagram.Drawing.Switching.crossingPoint_drawing _ (σ.symm x)).trans
        ((hPs (σ.symm x)).symm.trans (hQ _ x).symm))
      (fun x => (LinkDiagram.Drawing.Switching.crossingPoint_drawing _ (σ.symm x)).trans
        (hQ _ x).symm)
      (fun τ k => congrArg e (hPk τ k)) fun k => congrArg e (hPk _ k)

end LinkCobordism

end Canon

end
