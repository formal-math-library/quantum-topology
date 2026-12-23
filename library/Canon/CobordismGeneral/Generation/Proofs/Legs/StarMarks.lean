import Canon.CobordismGeneral.Generation.Proofs.Legs.SqueezedScale
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarFactorChange
import Canon.CobordismGeneral.Generation.Proofs.Star.AxisMargin
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Marks

/-!
# The marks of the star part

A mark of a star family at a parameter is a number greater than one which is a marked factor over
the squeezed intervals and whose inverse is a margin of the axis over their span.  The marks form
an open set, an interval at each parameter and not empty, and depend neither on the chart nor on
the simplex.  So they can be chosen continuously and naturally in the simplices of the star part.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.IsStarMark`: the marks.
* `CobordismGeneral.Generation.starMargins`, `starMark`: the natural choice.

## Main results

* `CobordismGeneral.Generation.BirthChart.isStarMark_reindex_iff`: independence.
* `CobordismGeneral.Generation.isScaleFactor_starMark`, `isAxisMargin_starMark`, `starMark_map`.
-/

open CategoryTheory Opposite Set Filter Function Canon Canon.Bordism
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Sites (gridOf familyOf)
open scoped Topology ContDiff

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- Marked factors are read in one member. -/
theorem isStarFactor_pullback_iff {j : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {D : MovingGrid P k} {D' : MovingGrid P' k}
    {dom : Set (Coord (j + 2) × P)} {dom' : Set (Coord (j + 2) × P')}
    {T : Coord (j + 2) × P → Coord (j + 2)} {F : Coord (j + 2) × P → ℝ} {c : ℝ} (g : P' → P)
    {s : P'} (hends : ∀ r i, D'.lo r i s = D.lo r i (g s) ∧ D'.hi r i s = D.hi r i (g s))
    (hdom : ∀ v, (v, s) ∈ dom' ↔ (v, g s) ∈ dom) :
    IsStarFactor p D' dom' (fun q ↦ T (q.1, g q.2)) (fun q ↦ F (q.1, g q.2)) c s ↔
      IsStarFactor p D dom T F c (g s) := by
  simp only [IsStarFactor, (hends _ _).1, (hends _ _).2, hdom]
  exact Iff.rfl

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-- The squeezed intervals of a chart. -/
abbrev starGrid : MovingGrid (Canon.TopologicalSimplex a.len) k :=
  starSqueezedGrid (gridOf σ.family.intervals) C.starProfile

/-- The lower end of their span before the last. -/
abbrev axisStart (s : Canon.TopologicalSimplex a.len) : ℝ :=
  C.starGrid.lo (Fin.last j).castSucc 0 s

/-- The upper end of their span before the last. -/
abbrev axisEnd (s : Canon.TopologicalSimplex a.len) : ℝ :=
  C.starGrid.hi (Fin.last j).castSucc (Fin.last _) s

/-- A mark at a parameter: greater than one, a marked factor over the squeezed intervals, with
inverse a margin of the axis over their span. -/
def IsStarMark (s : Canon.TopologicalSimplex a.len) (L : ℝ) : Prop :=
  1 < L ∧ IsStarFactor p C.starGrid C.dom (fun q ↦ (C.map q).2) C.func L s ∧
    C.IsAxisMargin C.axisStart C.axisEnd s L⁻¹

/-- The span lies on the fold. -/
theorem uIcc_axisStart_subset_foldSet (s : Canon.TopologicalSimplex a.len) :
    uIcc (C.axisStart s) (C.axisEnd s) ⊆ C.foldSet s := fun X hX ↦ by
  rw [uIcc_of_le ((C.starGrid.lo_lt_hi _ 0 s).le.trans
    (C.starGrid.monotone_hi _ s (Fin.le_last 0)))] at hX
  exact C.isAxisSqueeze.axis_mem s X hX

/-- Between two marks there are only marks. -/
theorem ordConnected_isStarMark (s : Canon.TopologicalSimplex a.len) :
    OrdConnected {L | C.IsStarMark s L} :=
  ordConnected_iff.2 fun _ hx _ _ _ _ hz ↦ ⟨hx.1.trans_le hz.1,
    hx.2.1.mono C.smooth C.axis hz.1,
    hx.2.2.of_le (inv_pos.2 (one_pos.trans (hx.1.trans_le hz.1)))
      (inv_anti₀ (one_pos.trans hx.1) hz.1)⟩

variable (hQ : IsOpen {z : SymmetricJet (j + 2) | Q (ofJet z.1)})
include hQ

/-- **The marks form an open set.** -/
theorem isOpen_isStarMark :
    IsOpen {z : Canon.TopologicalSimplex a.len × ℝ | C.IsStarMark z.1 z.2} := by
  have h₁ : IsOpen {z : Canon.TopologicalSimplex a.len × ℝ | 1 < z.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₂ : IsOpen ({z : Canon.TopologicalSimplex a.len × ℝ | 1 < z.2} ∩
      (fun z ↦ (z.1, z.2⁻¹)) ⁻¹'
        {w | C.IsAxisMargin C.axisStart C.axisEnd w.1 w.2}) :=
    (continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun z (hz : 1 < z.2) ↦
      (one_pos.trans hz).ne')).isOpen_inter_preimage h₁
        (isOpen_isAxisMargin hQ (C.starGrid.lo _ 0).continuous
          (C.starGrid.hi _ (Fin.last _)).continuous C.uIcc_axisStart_subset_foldSet)
  convert h₂.inter (C.isAxisPatch.isOpen_isStarFactor C.isAxisSqueeze) using 1
  ext z
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩

/-- **Every parameter has a mark.** -/
theorem exists_isStarMark (s : Canon.TopologicalSimplex a.len) : ∃ L, C.IsStarMark s L := by
  obtain ⟨c, hc⟩ := C.isAxisPatch.exists_isStarFactor C.isAxisSqueeze s
  obtain ⟨θ, hθ⟩ := exists_isAxisMargin hQ (C.starGrid.lo _ 0).continuous
    (C.starGrid.hi _ (Fin.last _)).continuous C.uIcc_axisStart_subset_foldSet s
  have hL : 1 < max (max c θ⁻¹) 2 := one_lt_two.trans_le (le_max_right _ _)
  exact ⟨_, hL, hc.mono C.smooth C.axis ((le_max_left _ _).trans (le_max_left _ _)),
    hθ.of_le (inv_pos.2 (one_pos.trans hL))
      (inv_le_of_inv_le₀ hθ.1 ((le_max_right _ _).trans (le_max_left _ _)))⟩

omit hQ

/-- **The marks depend neither on the chart nor on the simplex**: those of any chart of a pullback
are those of the chart at the image of the parameter. -/
theorem isStarMark_reindex_iff (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C₁ : BirthChart p Q τ)
    (s : Canon.TopologicalSimplex b.len) (L : ℝ) :
    C₁.IsStarMark s L ↔ C.IsStarMark (Canon.TopologicalSimplex.map f s) L := by
  subst hτ
  have hends : ∀ r i, C₁.starGrid.lo r i s = C.starGrid.lo r i (Canon.TopologicalSimplex.map f s) ∧
      C₁.starGrid.hi r i s = C.starGrid.hi r i (Canon.TopologicalSimplex.map f s) := fun r i ↦ by
    have e := starSqueezeGrid_eq (gridOf σ.family.intervals) C.starProfile C₁.starProfile
      (Canon.TopologicalSimplex.map f) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
      (C.foldSet_eq_reindex f rfl C₁) fun t x hx ↦ C.profile_eq_reindex f rfl C₁ hx
    rw [← (starSqueezeGrid_one _ C₁.starProfile r i s).1,
      ← (starSqueezeGrid_one _ C₁.starProfile r i s).2,
      ← (starSqueezeGrid_one _ C.starProfile r i _).1,
      ← (starSqueezeGrid_one _ C.starProfile r i _).2, e]
    exact ⟨rfl, rfl⟩
  have hdom : ∀ v, (v, s) ∈ (C.reindex f).dom ↔
      (v, Canon.TopologicalSimplex.map f s) ∈ C.dom := fun v ↦ by
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.isPatch.mem_inter h).2
    refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
    simpa [inclPoint_eq] using hβ
  have hfac : IsStarFactor p C₁.starGrid C₁.dom (fun q ↦ (C₁.map q).2) C₁.func L s ↔
      IsStarFactor p C.starGrid C.dom (fun q ↦ (C.map q).2) C.func L
        (Canon.TopologicalSimplex.map f s) := by
    refine Iff.trans ?_ (isStarFactor_pullback_iff (T := fun q ↦ (C.map q).2) (F := C.func)
      (dom' := (C.reindex f).dom) (Canon.TopologicalSimplex.map f) hends hdom)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨ψ, hψ⟩ := C₁.exists_isMemberChange (C.reindex f) s
      exact IsStarFactor.of_isMemberChange C₁.isAxisPatch (C.reindex f).isAxisPatch hψ
        C₁.isPatch.smooth (C.reindex f).isPatch.smooth C₁.isPatch.injective_fibreDeriv
        (C₁.isAxisSqueeze.axis_mem s) h
    · obtain ⟨ψ, hψ⟩ := (C.reindex f).exists_isMemberChange C₁ s
      exact IsStarFactor.of_isMemberChange (C.reindex f).isAxisPatch C₁.isAxisPatch hψ
        (C.reindex f).isPatch.smooth C₁.isPatch.smooth (C.reindex f).isPatch.injective_fibreDeriv
        (fun X hX ↦ (C₁.fold_congr (C.reindex f) (C₁.isAxisSqueeze.axis_mem s X hX)).1) h
  exact and_congr Iff.rfl (and_congr hfac (isAxisMargin_reindex_iff
    C.uIcc_axisStart_subset_foldSet f rfl C₁ (hends _ _).1 (hends _ _).2 L⁻¹))

end BirthChart

/-- A natural condition of margins has a natural continuous choice. -/
theorem exists_natural_margin {K : SSet.{0}} (R : CobordismLow.Sites.Margins K) :
    ∃ L : ∀ ⦃A : SimplexCategoryᵒᵖ⦄, K.obj A → C(Canon.TopologicalSimplex A.unop.len, ℝ),
      (∀ ⦃A : SimplexCategoryᵒᵖ⦄ (x : K.obj A) s, R.Allows x s (L x s)) ∧
      ∀ ⦃A A' : SimplexCategoryᵒᵖ⦄ (f : A ⟶ A') (x : K.obj A) s,
        L (K.map f x) s = L x (Canon.TopologicalSimplex.map f.unop s) := by
  have := R.rlp_proj (Limits.initial.to K) (inferInstanceAs (Mono (Limits.initial.to K)))
  have sq : CommSq (Limits.initial.to R.marked) (Limits.initial.to K) R.proj (𝟙 K) :=
    ⟨Limits.initial.hom_ext _ _⟩
  have hx : ∀ ⦃A : SimplexCategoryᵒᵖ⦄ (x : K.obj A), (sq.lift.app A x).1.1 = x := fun A x ↦
    congrArg (fun g : K ⟶ K ↦ g.app A x) sq.fac_right
  refine ⟨fun A x ↦ (sq.lift.app A x).1.2, fun A x s ↦ ?_, fun A A' f x s ↦ ?_⟩
  · have h := (sq.lift.app A x).2 s
    rwa [hx] at h
  · exact congrArg (fun z : R.marked.obj A' ↦ z.1.2 s) (NatTrans.naturality_apply sq.lift f x)

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}
  (hQ : IsOpen {z : SymmetricJet (j + 2) | Q (ofJet z.1)})

/-- **The margins of the star part**: the marks of the chosen charts. -/
def starMargins : CobordismLow.Sites.Margins (starPart p Q d : SSet.{0}) where
  Allows _ x s L := (starChart x).IsStarMark s L
  map_iff _ _ f x s L := (starChart x).isStarMark_reindex_iff f.unop
    (NatTrans.naturality_apply (starPart p Q d).ι f x) _ s L
  isOpen _ x := (starChart x).isOpen_isStarMark hQ
  ordConnected _ x := (starChart x).ordConnected_isStarMark
  exists_allows _ x := (starChart x).exists_isStarMark hQ

/-- **The natural mark** of the families of the star part. -/
def starMark {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
  (exists_natural_margin (starMargins (d := d) hQ)).choose x

variable {L L' : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L)
  (C : BirthChart p Q (familyOf (starPart p Q d).ι x)) (s : Canon.TopologicalSimplex L.unop.len)

/-- It is a mark for every chart. -/
theorem isStarMark_starMark : C.IsStarMark s (starMark hQ x s) := by
  have h := (exists_natural_margin (starMargins (d := d) hQ)).choose_spec.1 x s
  refine ((starChart x).isStarMark_reindex_iff (𝟙 _) ?_ C s _).2
    (by rw [show Canon.TopologicalSimplex.map (𝟙 L.unop) s = s by simp]; exact h)
  exact (congrArg (familyOf (starPart p Q d).ι)
    ((starPart p Q d : SSet.{0}).map_id_apply L x).symm).trans
      (NatTrans.naturality_apply (starPart p Q d).ι (𝟙 L) x)

/-- It is greater than one. -/
theorem one_lt_starMark : 1 < starMark hQ x s :=
  (isStarMark_starMark hQ x (starChart x) s).1

/-- **It is a large factor** for every chart. -/
theorem isScaleFactor_starMark :
    IsScaleFactor p C.starGrid (fun q ↦ (C.map q).2) C.func (starMark hQ x s) s :=
  (isStarMark_starMark hQ x C s).2.1.isScaleFactor C.smooth C.axis

/-- **It is large over pairs of points of the span**, for every chart. -/
theorem pair_lt_starMark {u : Coord (j + 2)} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hu : IsFreeCritical p C.func u s l) (hX : u p ∈ Icc (C.axisStart s) (C.axisEnd s)) {Y : ℝ}
    (hY : Y ∈ Icc (C.axisStart s) (C.axisEnd s)) {r : Fin (j + 2)} (hr : (r : ℕ) < j)
    (hr' : j ≤ (r : ℕ) + p) {i : Fin ((d.2.unop r).len + 1)}
    (hi : rowPart p u r + (C.map (Pi.single p (u p), s)).2 r ∈
      Icc (C.starGrid.lo r i s) (C.starGrid.hi r i s)) :
    C.func (Pi.single p Y, s) + starMark hQ x s * axisZoom p C.func (u, s, l) <
      C.starGrid.lo (Fin.last (j + 1)) 0 s :=
  (isStarMark_starMark hQ x C s).2.1.pair_lt (T := fun q ↦ (C.map q).2) C.smooth C.axis hl hu hX
    hY hr hr' hi

/-- **Its inverse is a margin of the axis** for every chart. -/
theorem isAxisMargin_starMark : C.IsAxisMargin C.axisStart C.axisEnd s (starMark hQ x s)⁻¹ :=
  (isStarMark_starMark hQ x C s).2.2

/-- **It is natural** in the simplices. -/
theorem starMark_map (f : L ⟶ L') (t : Canon.TopologicalSimplex L'.unop.len) :
    starMark hQ ((starPart p Q d : SSet.{0}).map f x) t =
      starMark hQ x (Canon.TopologicalSimplex.map f.unop t) :=
  (exists_natural_margin (starMargins (d := d) hQ)).choose_spec.2 f x t

end CobordismGeneral.Generation
