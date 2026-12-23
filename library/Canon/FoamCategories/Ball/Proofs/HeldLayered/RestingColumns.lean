/-
Columns at rest outside their disc keep the marks there.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Fine
import Canon.FoamCategories.Ball.Proofs.MoveGenerators
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RestingMotion

/-!
# Resting columns

A surface without critical points at rest outside a disc has a fine neighbour that is a column of
the disc whose pair of cuts keeps the marks outside, so every pair of twins of the two slices is
adapted to it.  The surface traced backwards by a motion inside the disc is of this kind.

## Main results

* `FloerLinks.LocalMaps.exists_adaptedColumn_of_resting`: **the fine column with adapted
  twins.**
* `FloerLinks.LocalMaps.exists_adaptedColumn`: the column of a motion inside the disc.
* `FloerLinks.LocalMaps.exists_twin_agreeing`: twins on links that agree outside the disc.
-/

noncomputable section

open Set Filter Real FoamCat Canon Canon.LinkCobordism
open scoped Topology ContDiff

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {c o : ℝ × ℝ} {r r₁ ρ : ℝ} {m : ℕ}

/-- **A surface at rest outside the disc has a fine column whose cut keeps the marks there.** -/
theorem exists_adaptedColumn_of_resting {X Y : Canon.DrawnDiagram}
    {T₀ : Canon.LinkCobordism X.link Y.link} (hcol₀ : T₀.IsColumn c r 0 1)
    (hreg₀ : ∀ p ∈ T₀.carrier, ¬ T₀.IsCriticalPoint p)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (x 0, x 1) ∉ Canon.openRoundDisc c r → ((x, τ) ∈ T₀.carrier ↔ x ∈ X.link.image)) :
    ∃ (T : Canon.LinkCobordism X.link Y.link) (K : T.ColumnCut c r 0 1 X.drawing Y.drawing),
      T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 ∧
      ∀ {A : Drawn X.link} {B : Drawn Y.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
        IsTwin c r A B o ρ m → SectionsAdapted K 0 1 A B o ρ m := by
  obtain ⟨K₀⟩ := hcol₀.exists_columnCut T₀.slice_zero T₀.slice_one X.drawing Y.drawing
  obtain ⟨ε₁, hε₁, hnear⟩ := K₀.exists_nearby_motion hcol₀ hrest
  obtain ⟨ε₂, hε₂, hreg⟩ := exists_stable_regular_all hreg₀
  obtain ⟨w, hw, hT⟩ := exists_shift_forall_isFine (κ := Unit) (fun _ => T₀)
    (fun _ => hcol₀.generic_start) (fun _ => hcol₀.generic_end) (lt_min hε₁ hε₂)
  obtain ⟨T, -, hTc, -, hfine⟩ := hT ()
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), ∀ z, (z, t) ∈ T.carrier ↔ (z, t) ∈ T₀.carrier := by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (T.slice_zero.1.trans T₀.slice_zero.1.symm) z
    · exact Set.ext_iff.1 (T.slice_one.1.trans T₀.slice_one.1.symm) z
  obtain ⟨hTcol, M, h₁, h₂, h₃⟩ := hnear w (hw.mono (min_le_left _ _)) T hTc hends
  refine ⟨T, K₀.withMotion M h₁ h₂ h₃, hfine, hreg w (hw.mono (min_le_right _ _)) T hTc, hTcol,
    fun {A B o ρ m} htw => ?_⟩
  obtain ⟨-, hspace, hcircle⟩ := K₀.motion_rigid hcol₀ hrest
  have hr := hcol₀.radius_pos.ne'
  have hfix : ∀ P, P ∉ Canon.openRoundDisc c r → B.chart (A.chart.symm P) = P := fun P hP => by
    have h := notMem_interior_symm hr htw.chart_disc hP
    rw [← htw.eqOn (fun h' => h (interior_maximal (fun Q hQ => le_of_lt (α := ℝ) hQ)
      (isOpen_lt (f := fun x : ℝ × ℝ => (x.1 - o.1) ^ 2 + (x.2 - o.2) ^ 2) (by fun_prop)
        continuous_const) h')), A.chart.apply_symm_apply]
  set K' := K₀.withMotion M h₁ h₂ h₃
  refine ⟨htw.radius_pos, htw.agree, htw.rim, htw.rim', htw.chart_disc, htw.chart_disc',
    fun i => ?_, fun i => ?_⟩
  · rw [ColumnCut.holeAt_start (X := X) (Y := Y) K', ColumnCut.holeAt, Prod.map_fst,
      ColumnMotion.spaceAt_end, show K'.motion.spaceMap (K'.hole i.1 i.2).1 =
        (K'.hole i.1 i.2).1 from (h₂ i.1 i.2).trans (hspace i.1 i.2)]
    exact hfix _ (K'.hole_notMem i.1 i.2)
  · have hq : ColumnCut.circleAt (X := X) (Y := Y) K' 1 i = K'.circle i := by
      rw [ColumnCut.circleAt, ColumnMotion.spaceAt_end]
      exact (h₃ i).trans (hcircle i)
    rw [hq, ColumnCut.circleAt_start (X := X) (Y := Y), image_image, image_image]
    exact image_congr fun x hx => hfix _ (circle_notMem_disc (X := X) (Y := Y) K' i hx)

/-- At all times of a motion inside a disc the link is the moved one off the closed disc. -/
theorem agreesOn_of_restingMotion {L : Canon.Link} {F : CurveFamily}
    {e : Fin L.numComponents ≃ Fin F.numComponents} (hF : L.IsRestingMotion c r₁ F e) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : L.AgreesOn (F.link hτ) (Canon.roundDisc c r₁)ᶜ := by
  have hcurve : ∀ i s, L.shadow i s ∉ Canon.openRoundDisc c r₁ →
      (F.link hτ).curve (e i) s = L.curve i s := fun i s hs => by
    obtain ⟨hp, hz⟩ := hF.outside τ i s hs
    ext l
    fin_cases l
    exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]
  refine ⟨fun x hx => ⟨fun h => ?_, fun h => ?_⟩, fun i s hs j t hjt => ?_⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    obtain ⟨i, rfl⟩ := e.surjective i
    refine mem_iUnion.2 ⟨i, s, (hcurve i s fun h' => hx (le_of_lt (α := ℝ) ?_)).symm⟩
    exact hF.inside τ i s h'
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨e i, s, hcurve i s fun h' => hx (le_of_lt (α := ℝ) h')⟩
  · have hs₁ : L.shadow i s ∉ Canon.roundDisc c r₁ := hs
    have hev : (F.link hτ).curve (e i) =ᶠ[𝓝 s] L.curve i := by
      filter_upwards [(L.contDiff_shadow i).continuous.continuousAt.preimage_mem_nhds
        ((Canon.isCompact_roundDisc c r₁).isClosed.isOpen_compl.mem_nhds hs₁)] with v hv
      exact hcurve i v fun h =>
        (show L.shadow i v ∉ Canon.roundDisc c r₁ from hv) (le_of_lt (α := ℝ) h)
    obtain ⟨rfl, n, rfl⟩ := (F.link hτ).eq_imp (e i) j s t (hev.self_of_nhds.trans hjt.symm)
    refine ⟨1, one_pos, ?_⟩
    have hper : (fun u => (F.link hτ).curve (e i) (u + n)) = (F.link hτ).curve (e i) :=
      funext fun u => by simpa using (((F.link hτ).periodic (e i)).int_mul n) u
    rw [one_smul, ← hev.deriv_eq, ← deriv_comp_add_const, hper]

/-- **The column of a motion inside the disc**: the surface traced backwards, next to which there
is a fine column whose cut every pair of twins is adapted to. -/
theorem exists_adaptedColumn {X : Canon.DrawnDiagram} (hr : 0 < r)
    (hrim : ∀ i s, ((X.link.shadow i s).1 - c.1) ^ 2 + ((X.link.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      X.link.radialSpeed c i s ≠ 0 ∧
        ∀ l u, X.link.shadow i s = X.link.shadow l u → X.link.curve i s = X.link.curve l u)
    {F : CurveFamily} {e : Fin X.link.numComponents ≃ Fin F.numComponents}
    (hF : X.link.IsRestingMotion c r₁ F e) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hgen : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric) {D : Canon.LinkDiagram}
    (W : D.Drawing (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩)) :
    ∃ (T : Canon.LinkCobordism (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩) X.link)
      (K : T.ColumnCut c r 0 1 W X.drawing),
      T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 ∧
      (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).AgreesOn X.link (Canon.roundDisc c r₁)ᶜ ∧
      ∀ {A : Drawn (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩)} {B : Drawn X.link} {o : ℝ × ℝ}
        {ρ : ℝ} {m : ℕ}, IsTwin c r A B o ρ m →
        SectionsAdapted (X := ⟨_, D, W⟩) (Y := X) K 0 1 A B o ρ m := by
  let τ' : ℝ → ℝ := fun τ => 1 - smoothTransition τ
  have hmem : ∀ τ, τ' τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨sub_nonneg.2 (smoothTransition.le_one τ),
      sub_le_self _ (smoothTransition.nonneg τ)⟩
  let γ : Fin F.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ => (F.link (hmem τ)).curve i
  have hγs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (γ i)) := fun i => by
    have hτ : ContDiff ℝ ∞ fun z : ℝ × ℝ => (τ' z.1, z.2) :=
      (contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    exacts [((F.contDiff_plane i).comp hτ).fst, ((F.contDiff_plane i).comp hτ).snd,
      (F.contDiff_height i).comp hτ]
  have hlink : ∀ {τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Icc (0 : ℝ) 1) (h₂ : τ₂ ∈ Icc (0 : ℝ) 1), τ₁ = τ₂ →
      ∀ i, (F.link h₁).curve i = (F.link h₂).curve i := fun h₁ h₂ he i => by
    subst he; rfl
  have hone : τ' 0 = 1 := by simp [τ', smoothTransition.zero]
  obtain ⟨T₀, hT₀⟩ := Canon.LinkCobordism.exists_isTracedBy
    (A := F.link (τ := 1) ⟨zero_le_one, le_rfl⟩) (B := X.link) (c := γ) hγs
    (fun i τ => (F.link (hmem τ)).periodic i) (fun i τ => (F.link (hmem τ)).deriv_ne_zero i)
    (fun i j τ t t' h => (F.link (hmem τ)).eq_imp i j t t' h)
    (fun i => hlink (hmem 0) _ hone i) e.symm
    (fun _ => CircleReparam.id) fun i t => by
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨hp, hz⟩ := hF.start i t
      show (F.link (hmem 1)).curve (e i) t = X.link.curve (e.symm (e i)) t
      simp only [Equiv.symm_apply_apply]
      refine (congrFun (hlink (hmem 1) ⟨le_rfl, zero_le_one⟩
        (by simp [τ', smoothTransition.one]) (e i)) t).trans ?_
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]
  have hreg₀ : ∀ p ∈ T₀.carrier, ¬ T₀.IsCriticalPoint p := by
    rintro ⟨x, τ⟩ hp hcrit
    obtain ⟨hset, hpos⟩ := hT₀ τ (T₀.mem_slab _ hp)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hset.subset hp)
    obtain ⟨w, hw, hframe⟩ := hpos i t
    exact hw.ne' (hcrit.2 w (T₀.mem_tangentSpan_of_isPositiveFrame hframe).1)
  have hag := agreesOn_of_restingMotion hF (τ := 1) ⟨zero_le_one, le_rfl⟩
  have hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      (x 0, x 1) ∉ Canon.roundDisc c r₁ → ((x, τ) ∈ T₀.carrier ↔ x ∈ X.link.image) := by
    intro τ hτ x hx
    have hxo : (x 0, x 1) ∉ Canon.openRoundDisc c r₁ := fun h => hx (le_of_lt (α := ℝ) h)
    have hstart : ∀ i s, X.link.shadow i s ∉ Canon.openRoundDisc c r₁ →
        γ (e i) τ s = X.link.curve i s := fun i s hs => by
      obtain ⟨hp, hz⟩ := hF.outside (τ' τ) i s hs
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]
    have hset : (x, τ) ∈ T₀.carrier ↔ x ∈ ⋃ i, range (γ i τ) := Set.ext_iff.1 (hT₀ τ hτ).1 x
    rw [hset]
    constructor
    · intro h
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      obtain ⟨i, rfl⟩ := e.surjective i
      exact mem_iUnion.2 ⟨i, s, (hstart i s fun h' => hxo (hF.inside (τ' τ) i s h')).symm⟩
    · intro h
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨e i, s, hstart i s hxo⟩
  have hcol₀ : T₀.IsColumn c r 0 1 := isColumn_of_resting hr zero_lt_one Subset.rfl
    (Canon.isCompact_roundDisc c r₁).isClosed
    (fun P hP => lt_of_le_of_lt (α := ℝ) hP (pow_lt_pow_left₀ hlt hr₁ two_ne_zero))
    hrest X.drawing.generic (IsSliceAt.isGenericOver_univ (T := T₀) T₀.slice_zero hgen)
    (IsSliceAt.isGenericOver_univ (T := T₀) T₀.slice_one X.drawing.generic) hrim
  obtain ⟨T, K, hfine, hreg, hcol, hK⟩ :=
    exists_adaptedColumn_of_resting (X := ⟨_, D, W⟩) (Y := X) hcol₀ hreg₀ fun τ hτ x hx =>
      (hrest τ hτ x fun h => hx (lt_of_le_of_lt (α := ℝ) h
        (pow_lt_pow_left₀ hlt hr₁ two_ne_zero))).trans (hag.mem_iff x fun h =>
          hx (lt_of_le_of_lt (α := ℝ) h (pow_lt_pow_left₀ hlt hr₁ two_ne_zero))).symm
  exact ⟨T, K, hfine, hreg, hcol, hag.symm, hK⟩

/-- A link that agrees with a drawn one outside the disc has a drawing that is a twin of a drawing
adapted to it. -/
theorem exists_twin_agreeing {L L' : Canon.Link} (hL' : L'.IsGeneric)
    (hcr : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hcr' : Adapted.CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r)
    (hag : L'.AgreesOn L (Canon.openRoundDisc c r)ᶜ) {B : Drawn L}
    (hB : IsTwin c r B B o ρ m) : ∃ B' : Drawn L', IsTwin c r B' B o ρ m := by
  obtain ⟨-, -, -, -, -, hfit, -⟩ := id hB.agree
  obtain ⟨B', hag', hrim, heq, hdisc⟩ :=
    exists_drawn_agreeingOutside hL' hcr hcr' hag.symm B hB.radius_pos hfit hB.chart_disc
  refine ⟨B', hB.radius_pos, hag'.symm, hrim, hB.rim, hdisc, hB.chart_disc, fun z hz => heq ?_⟩
  rwa [mem_compl_iff, interior_roundDisc_eq hB.radius_pos.ne']

/-- The first of twins is a twin of itself. -/
theorem IsTwin.left {L L' : Canon.Link} {A : Drawn L} {B : Drawn L'} (h : IsTwin c r A B o ρ m) :
    IsTwin c r A A o ρ m :=
  ⟨h.radius_pos, h.agree.trans h.agree.symm, h.rim, h.rim, h.chart_disc, h.chart_disc,
    eqOn_refl _ _⟩

/-- Twins of one drawing are twins. -/
theorem IsTwin.trans {L L' L'' : Canon.Link} {A : Drawn L} {B : Drawn L'} {C : Drawn L''}
    (h : IsTwin c r A B o ρ m) (h' : IsTwin c r B C o ρ m) : IsTwin c r A C o ρ m :=
  ⟨h.radius_pos, h.agree.trans h'.agree, h.rim, h'.rim', h.chart_disc, h'.chart_disc',
    h.eqOn.trans h'.eqOn⟩

/-- Twins in the other order. -/
theorem IsTwin.symm {L L' : Canon.Link} {A : Drawn L} {B : Drawn L'} (h : IsTwin c r A B o ρ m) :
    IsTwin c r B A o ρ m :=
  ⟨h.radius_pos, h.agree.symm, h.rim', h.rim, h.chart_disc', h.chart_disc, h.eqOn.symm⟩

end FloerLinks.LocalMaps

end
