/-
The pushed slab of one sheet with its marked points and with the graphs of pictures.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.LineEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetFilling
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# The piece of one sheet

The pushed slab of a sheet of a wall model meets the lines over the marks at the depth of the push
and beyond, its marked points continue these lines, and a picture cuts out of it a filling of the
double.

## Main definitions

* `FieldTheoryResults.RTDefect.IsPiece`: a bicollar whose marked points continue lines over marks.

## Main results

* `FieldTheoryResults.RTDefect.exists_sheetPiece`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  (M : WallModel k P P' V)

variable (P P') in
/-- The possible marked points of a cut: one over each circle, and one more over each incoming
circle. -/
abbrev CutEnd : Type :=
  (Fin P.count ⊕ Fin P'.count) ⊕ Fin P.count

variable (P P') in
/-- The circle of a marked point of a cut. -/
def endCircle : CutEnd P P' → Fin P.count ⊕ Fin P'.count :=
  Sum.elim id Sum.inl

variable (P P') in
/-- The depth of a marked point of a cut. -/
def endDepth (η ε : ℝ) : CutEnd P P' → ℝ :=
  Sum.elim (fun _ => ε) fun _ => η

variable (P P') in
/-- The speed of a marked point of a cut. -/
def endSpeed (ρ : Fin P.count ⊕ Fin P'.count → ℝ) : CutEnd P P' → ℝ :=
  Sum.elim (fun b => -ρ b) fun _ => 1

/-- The marked points of `L` are those of `Q`, and `β` carries each along its line. -/
structure IsPiece (L : DecoratedSurface C) (β : ℝ × L.surface.carrier → V.carrier) (δ η ε : ℝ)
    (ρ : Fin P.count ⊕ Fin P'.count → ℝ) (Q : Set (CutEnd P P')) : Prop where
  exists_mark : ∀ q ∈ Q, ∃ p ∈ L.marks,
    IsLineEnd P P' V β δ p (endCircle P P' q) (endDepth P P' η ε q) (endSpeed P P' ρ q) ∧
      p.positive = q.isRight ∧ p.colour = (M.algebra (M.owner (endCircle P P' q))).obj
  mark_cover : ∀ p ∈ L.marks, ∃ q ∈ Q,
    β (0, p.pt) = endLine P P' V (endCircle P P' q) (endDepth P P' η ε q)

variable {M} {G : BordismFigure C V.carrier} {c₀ : ℝ}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A line end may be shortened. -/
theorem IsLineEnd.mono {L : BordismB.ClosedOrientedManifold 2} {β : ℝ × L.carrier → V.carrier}
    {δ δ' : ℝ} {p : MarkedPoint C L} {b : Fin P.count ⊕ Fin P'.count} {d κ : ℝ}
    (h : IsLineEnd P P' V β δ p b d κ) (hle : δ' ≤ δ) : IsLineEnd P P' V β δ' p b d κ := by
  obtain ⟨r, hr, l, hl, hf⟩ := h.frame
  exact ⟨fun u hu => h.line u ⟨hu.1, hu.2.trans hle⟩,
    r, hr, l, hl, fun u hu => hf u ⟨hu.1, hu.2.trans hle⟩⟩

/-- Below the depth of straightness the collars over the circles do not overlap. -/
theorem eq_of_endCollar_eq (hG : IsStraightAtEnds M G c₀) {b b' : Fin P.count ⊕ Fin P'.count}
    {u u' : EuclideanHalfSpace 1} (hu : halfLineCoord u < c₀) (hu' : halfLineCoord u' < c₀)
    {z z' : Circle} {t t' : ℝ}
    (h : endCollar P P' V b u (z, t) = endCollar P P' V b' u' (z', t')) :
    b = b' ∧ u = u' ∧ z = z' ∧ t = t' := by
  rw [← hG.band_eq b u hu, ← hG.band_eq b' u' hu'] at h
  have h' := M.injective_band (a₁ := ⟨M.owner b, (M.rim b (u, z), t)⟩)
    (a₂ := ⟨M.owner b', (M.rim b' (u', z'), t')⟩) h
  have ht : t = t' :=
    congrArg (fun p : Σ a, (M.sheet a).carrier × ℝ => p.2.2) h'
  have hx : (⟨M.owner b, M.rim b (u, z)⟩ : Σ a, (M.sheet a).carrier) =
      ⟨M.owner b', M.rim b' (u', z')⟩ :=
    congrArg (fun p : Σ a, (M.sheet a).carrier × ℝ => (⟨p.1, p.2.1⟩ : Σ a, (M.sheet a).carrier)) h'
  obtain ⟨hb, hp⟩ := Sigma.mk.inj_iff.1
    (M.injective_rim (a₁ := ⟨b, (u, z)⟩) (a₂ := ⟨b', (u', z')⟩) hx)
  exact ⟨hb, congrArg Prod.fst (eq_of_heq hp), congrArg Prod.snd (eq_of_heq hp), ht⟩

/-- The points of a picture on a bicollar lie in the middle over interior points of the sheet. -/
theorem IsPictureBy.mem_interior_of_band {D : ∀ a, Double (M.sheet a)}
    {N : ∀ a, Network (M.sheet a)} (hP : IsPictureBy M G D N) {a : Fin M.count}
    {p : (M.sheet a).carrier × ℝ} (h : M.band a p ∈ Sigma.fst '' G.1) :
    p.2 = 0 ∧ p.1 ∈ (𝓡∂ 2).interior (M.sheet a).carrier := by
  have := (M.isWallSheet a).isEmpty_bulk
  obtain ⟨z, hz, hzp⟩ := h
  obtain ⟨q, hq, rfl⟩ := (hP.sep_range a).subset ⟨hz, p, hzp.symm⟩
  obtain rfl : q.1 = p := eq_of_heq (Sigma.mk.inj_iff.1
    (M.injective_band (a₁ := ⟨a, q.1⟩) (a₂ := ⟨a, p⟩) hzp)).2
  obtain ⟨r, s, hs, hlt, -, -, -, -, -, rfl⟩ := hq
  have h0 := (hP.isNearlyFRS a).slice r s hs
  refine ⟨h0, ?_⟩
  rw [← compl_compl ((𝓡∂ 2).interior _), ModelWithCorners.compl_interior]
  intro hb
  rw [show (D a).height ((N a).strand r s).1 = 0 from
    ((D a).isBoundaryDefining.eq_zero_iff _).2 hb, h0] at hlt
  simp at hlt

/-- **The piece of one sheet.** -/
theorem exists_sheetPiece (M : WallModel k P P' V) (a : Fin M.count) (D₀ : Double (M.sheet a))
    (hstr : IsStraightAtEnds M G c₀) {c ε : ℝ} (hc : 0 < c) (hcc : c < c₀) (hε : 0 < ε)
    (hεc : ε < c / 2)
    (hder : ∀ t, 0 < deriv (fun t => t + ε * rimProfile c t) t)
    (hKi : Injective (rimShift c ε (sheetRim M a) 0))
    (hKb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε (sheetRim M a) 0) x))
    (hKint : ∀ x, (𝓡∂ 2).IsInteriorPoint (rimShift c ε (sheetRim M a) 0 x))
    (hKo : ∀ (o : Manifold.Orientation (𝓡∂ 2) (M.sheet a).carrier) x,
      o.PreservesAt o (rimShift c ε (sheetRim M a) 0) x) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D₀.surface.surface)
      (j : W.carrier → V.carrier) (β : ℝ × D₀.surface.surface.carrier → V.carrier) (δ ρ : ℝ),
      0 < ρ ∧ IsEmbeddedRegion V W j β δ ∧
      range j ⊆ (𝓡∂ (2 + 1)).interior V.carrier ∧
      range j ⊆ range (M.band a) ∧
      (∀ b, ∀ v ∈ Ico 0 ε, endLine P P' V b v ∉ range j) ∧
      (∀ η, IsPiece M D₀.surface β δ η ε (fun _ => ρ) (Sum.inl '' {b | M.owner b = a})) ∧
      (∀ x ∈ (𝓡∂ 2).interior (M.sheet a).carrier, x ∉ rimLow M a ε →
        M.band a (x, 0) ∈ range j) ∧
      ∀ (H : BordismFigure C V.carrier)
        (D : ∀ a, Double (M.sheet a)) (N : ∀ a, Network (M.sheet a)),
        IsPictureBy M H D N → IsStraightAtEnds M H c₀ →
        Sigma.fst '' H.1 ∩ β '' {p | p.1 = 0} ⊆
          (fun y => β (0, y)) '' (MarkedPoint.pt '' D₀.surface.marks) ∧
        ∃ T : CobordismGraph (S := DecoratedSurface.empty) (S' := D₀.surface) W,
          FRS.IsCarried D₀ (N a) ⟨W, T, 0⟩ ∧
          (T.figure.map j).1 = {z ∈ H.1 | z.1 ∈ range j ∧ z.1 ∉ β '' {p | p.1 = 0}} ∧
          (T.figure.map j).2 = (placedFigure (M.band a) (D a).height (N a)).2 := by
  set r := sheetRim M a
  have := (M.isWallSheet a).isEmpty_bulk
  have hr := isLocalDiffeomorph_sheetRim M a
  have hinj := injective_sheetRim M a
  have hband : Injective (M.band a) := fun p q h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (M.injective_band (a₁ := ⟨a, p⟩) (a₂ := ⟨a, q⟩) h)).2
  have hεc₀ : ε < c₀ := by linarith
  obtain ⟨W, e, ρ, δ, he, hρ, hδ2, hρδ, hform, hreg⟩ := exists_sheetSlab (C := C) D₀
    (M.isLocalDiffeomorph_band a) (M.preserves_band a) hband hc hr hinj
    (boundary_subset_sheetRim M a) hε hKi hKb hKint hKo
  set j := slabMap D₀ (M.band a) r c ε e
  set β := slabCollar D₀ (M.band a) r c ε ρ
  set φ : ℝ → ℝ := fun t => t + ε * rimProfile c t
  have hmono : StrictMono φ := strictMono_of_deriv_pos hder
  have hφ0 : φ 0 = ε := by simp [φ, rimProfile_eq_one hc (by linarith : (0 : ℝ) ≤ c / 2)]
  have hK : ∀ b q, rimShift c ε r 0 (r b q) =
      r b (halfLineMk (φ (halfLineCoord q.1)), q.2) := fun b q => by
    simp only [rimShift, zero_mul, add_zero]
    exact rimMap_apply hinj _ b q
  -- the image of the shift
  have hKdeep : ∀ b q x, rimShift c ε r 0 x = r b q → ε ≤ halfLineCoord q.1 ∧
      (halfLineCoord q.1 = ε → x = r b (halfLineMk 0, q.2)) := fun b q x hx => by
    by_cases hex : ∃ p : {b // M.owner b = a} × (EuclideanHalfSpace 1 × Circle), r p.1 p.2 = x
    · obtain ⟨⟨b', q'⟩, rfl⟩ := hex
      rw [hK] at hx
      obtain ⟨rfl, hq⟩ := Prod.mk.inj
        (hinj (a₁ := (b', (halfLineMk (φ (halfLineCoord q'.1)), q'.2))) (a₂ := (b, q)) hx)
      have hge : ε ≤ φ (halfLineCoord q'.1) := hφ0 ▸ hmono.monotone (halfLineCoord_nonneg _)
      have hq1 : halfLineCoord q.1 = φ (halfLineCoord q'.1) := by
        rw [← hq]; exact halfLineCoord_mk_of_nonneg (hε.le.trans hge)
      refine ⟨hq1 ▸ hge, fun h => ?_⟩
      have h0 : halfLineCoord q'.1 = 0 := hmono.injective ((hq1 ▸ h).trans hφ0.symm)
      have h2 : q'.2 = q.2 := by have := congrArg Prod.snd hq; exact this
      exact congrArg (r b') (Prod.ext (halfLine_ext (by
        rw [h0, halfLineCoord_mk_of_nonneg le_rfl])) h2)
    · refine absurd ⟨(b, q), ?_⟩ hex
      refine hx.symm.trans (rimMap_of_notMem (c := c) hinj
        (fun u hu => by simp [rimProfile_eq_zero hc hu]) fun hm => hex ?_)
      obtain ⟨b', q', -, rfl⟩ := mem_iUnion.1 hm
      exact ⟨(b', q'), rfl⟩
  have hKsurj : ∀ x ∈ (𝓡∂ 2).interior (M.sheet a).carrier, x ∉ rimLow M a ε →
      ∃ x' ∈ (𝓡∂ 2).interior (M.sheet a).carrier, rimShift c ε r 0 x' = x := fun x hxi hx => by
    by_cases hex : ∃ p : {b // M.owner b = a} × (EuclideanHalfSpace 1 × Circle), r p.1 p.2 = x
    · obtain ⟨⟨b, q⟩, rfl⟩ := hex
      have hv : ε < halfLineCoord q.1 := not_le.1 fun h => hx (sheetRim_mem_rimLow_iff.2 h)
      have hcts : Continuous φ :=
        continuous_id.add (continuous_const.mul (contDiff_rimProfile c).continuous)
      set v := halfLineCoord q.1
      have hφv : φ 0 < v ∧ v ≤ φ v := by
        refine ⟨by rw [hφ0]; exact hv, ?_⟩
        show v ≤ v + ε * rimProfile c v
        linarith [mul_nonneg hε.le (rimProfile_nonneg c v)]
      obtain ⟨u, hu, huv⟩ := intermediate_value_Ioc (halfLineCoord_nonneg q.1)
        hcts.continuousOn hφv
      refine ⟨r b (halfLineMk u, q.2), ?_, ?_⟩
      · refine ((hr b _).isInteriorPoint_iff (by simp)).1 ?_
        show (halfLineMk u, q.2) ∈ ((𝓡∂ 1).prod (𝓡 1)).interior _
        rw [ModelWithCorners.interior_prod]
        refine ⟨?_, BoundarylessManifold.isInteriorPoint⟩
        rw [← compl_compl ((𝓡∂ 1).interior _), ModelWithCorners.compl_interior, mem_compl_iff,
          mem_boundary_euclideanHalfSpace_iff]
        exact fun h => hu.1.ne' ((halfLineCoord_mk_of_nonneg hu.1.le).symm.trans h)
      · rw [hK, halfLineCoord_mk_of_nonneg hu.1.le, huv, halfLineMk_coord]
    · refine ⟨x, hxi, rimMap_of_notMem (c := c) hinj
        (fun u hu => by simp [rimProfile_eq_zero hc hu])
        fun hm => hex ?_⟩
      obtain ⟨b', q', -, rfl⟩ := mem_iUnion.1 hm
      exact ⟨(b', q'), rfl⟩
  have hmid : ∀ {x : (M.sheet a).carrier} {t : ℝ}, M.band a (rimShift c ε r 0 x, t) ∈
      β '' {p | p.1 = 0} ↔ t ^ 2 = D₀.height x := fun {x t} => by
    constructor
    · rintro ⟨⟨s, y⟩, (rfl : s = 0), h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hband h)
      rw [mul_zero, neg_zero] at h1
      rw [← hKi h1, ← h2, add_zero, one_mul]
      exact D₀.incl_level y
    · intro h
      obtain ⟨y, hy⟩ : (x, t) ∈ range D₀.incl := by rw [D₀.range_incl]; exact h
      refine ⟨(0, y), rfl, congrArg (M.band a) (Prod.ext ?_ ?_)⟩ <;> simp [hy, r]
  have hrange : ∀ {z}, z ∈ range j ↔ ∃ x t, t ^ 2 ≤ D₀.height x ∧
      z = M.band a (rimShift c ε r 0 x, t) := fun {z} => by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(e w).1, (e w).2, he.range_eq.subset (mem_range_self w), rfl⟩
    · rintro ⟨x, t, h, rfl⟩
      obtain ⟨w, hw⟩ := he.range_eq.symm.subset (show (x, t) ∈ _ from h)
      exact ⟨w, by show M.band a (rimShift c ε r 0 (e w).1, (e w).2) = _; rw [hw]⟩
  have hin : ∀ x ∈ (𝓡∂ 2).interior (M.sheet a).carrier, x ∉ rimLow M a ε →
      M.band a (x, 0) ∈ range j ∧ M.band a (x, 0) ∉ β '' {p | p.1 = 0} := fun x hxi hx => by
    obtain ⟨x', hx', rfl⟩ := hKsurj x hxi hx
    have hh : 0 < D₀.height x' := (D₀.isBoundaryDefining.nonneg x').lt_of_ne fun h => by
      have := (D₀.isBoundaryDefining.eq_zero_iff x').1 h.symm
      rw [← compl_compl ((𝓡∂ 2).interior _), ModelWithCorners.compl_interior] at hx'
      exact hx' this
    refine ⟨hrange.2 ⟨x', 0, by rw [zero_pow two_ne_zero]; exact hh.le, rfl⟩, fun h => ?_⟩
    have := hmid.1 h
    rw [zero_pow two_ne_zero] at this
    exact hh.ne this
  have hline : ∀ (b : {b // M.owner b = a}) v, v < c₀ → halfLineCoord (halfLineMk v) < c₀ :=
    fun _ v hv => by
      show max v 0 < c₀
      exact max_lt hv hstr.pos
  have hlineBand : ∀ (b : {b // M.owner b = a}) v, v < c₀ →
      endLine P P' V b.1 v = M.band a (r b (halfLineMk v, 1), 0) := fun b v hv => by
    rw [band_sheetRim, hstr.band_eq b.1 _ (hline b v hv)]
    rfl
  have hport : ∀ b : {b // M.owner b = a}, ∃ m ∈ D₀.surface.marks,
      IsLineEnd P P' V β δ m b.1 ε (-ρ) ∧ m.positive = false ∧
        m.colour = (M.algebra a).obj := by
    rintro ⟨b, rfl⟩
    obtain ⟨m, hm, hincl, hpos, hcol, hd1, hrate, -⟩ := D₀.marks_bdry (M.port b)
    have hrate' := hrate ((M.isWallSheet _).positive _)
    set R : ℝ := rateAlong (fun y => (D₀.incl y).2) m.pt m.vec
    refine ⟨m, hm, ⟨fun u hu => ?_, R, hrate', 1, ⟨zero_le_one, le_rfl⟩, fun u hu => ?_⟩, hpos,
      hcol.trans ((M.isWallSheet _).colour_eq _)⟩
    · have hlt : -(ρ * u) + ε < c₀ := by nlinarith [hu.1]
      show M.band _ (rimShift c ε r (-(ρ * u)) (D₀.incl m.pt).1, _) = _
      rw [hincl, M.bdryPt_port, mul_zero, show M.rim b (halfLineMk 0, 1) =
        r ⟨b, rfl⟩ (halfLineMk 0, 1) from rfl,
        rimShift_zero_line hc hinj (by nlinarith [hu.1]) ⟨b, rfl⟩ 1,
        ← hlineBand ⟨b, rfl⟩ _ hlt, show ε + -ρ * u = -(ρ * u) + ε by ring]
    · have hlt : -(ρ * u) + ε < c₀ := by nlinarith [hu.1]
      have hx : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D₀.incl y).1) m.pt :=
        (contMDiff_fst.comp D₀.contMDiff_incl).mdifferentiableAt (by simp)
      have ht : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (D₀.incl y).2) m.pt :=
        (contMDiff_snd.comp D₀.contMDiff_incl).mdifferentiableAt (by simp)
      have hs : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε r (-(ρ * u)))
          (D₀.incl m.pt).1 :=
        ((contMDiffAt_rimShift hr hinj hc hε (w := (-(ρ * u), (D₀.incl m.pt).1))
          (show -(ε / 2) < -(ρ * u) by nlinarith [mul_le_mul_of_nonneg_left hu.2 hρ.le])).comp _
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (1 + u) * t)
          (D₀.incl m.pt).2 := (differentiableAt_id.const_mul _).mdifferentiableAt
      have hB : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band (M.owner b))
          (rimShift c ε r (-(ρ * u)) (D₀.incl m.pt).1, (1 + u) * (D₀.incl m.pt).2) :=
        (M.isLocalDiffeomorph_band _).contMDiff.mdifferentiableAt (by simp)
      let A : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band (M.owner b))
          (rimShift c ε r (-(ρ * u)) (D₀.incl m.pt).1, (1 + u) * (D₀.incl m.pt).2)
      have h1 : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (u, y)) m.pt m.vec :
          EuclideanSpace ℝ (Fin (2 + 1))) =
          A ((0 : EuclideanSpace ℝ (Fin 2)), (1 + u) * R) := by
        refine (mfderiv_comp_apply (g := M.band (M.owner b)) m.pt hB
          ((hs.comp m.pt hx).prodMk (hm2.comp m.pt ht)) m.vec).trans (congrArg A ?_)
        let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (rimShift c ε r (-(ρ * u))) (D₀.incl m.pt).1
        refine (congrArg (fun T => T m.vec)
          (mfderiv_prodMk (hs.comp m.pt hx) (hm2.comp m.pt ht))).trans (Prod.ext ?_ ?_)
        · exact (congrArg (fun T => T m.vec) (mfderiv_comp m.pt hs hx)).trans
            ((congrArg L hd1).trans (map_zero L))
        refine (congrArg (fun T => T m.vec) (mfderiv_comp m.pt hm2 ht)).trans ?_
        show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (1 + u) * t) _) _ = _
        rw [mfderiv_eq_fderiv]
        show fderiv ℝ (fun t : ℝ => (1 + u) * t) (D₀.incl m.pt).2 R = (1 + u) * R
        simp [mul_comm]
      set Rm : Circle → (M.sheet (M.owner b)).carrier :=
        fun z => r ⟨b, rfl⟩ (halfLineMk (-(ρ * u) + ε), z)
      have hRm : MDifferentiableAt (𝓡 1) (𝓡∂ 2) Rm 1 :=
        ((hr ⟨b, rfl⟩).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)
      have hpt : (rimShift c ε r (-(ρ * u)) (D₀.incl m.pt).1, (1 + u) * (D₀.incl m.pt).2) =
          (Prod.map Rm id ((1 : Circle), (0 : ℝ))) := by
        rw [hincl, M.bdryPt_port, mul_zero, show M.rim b (halfLineMk 0, 1) =
          r ⟨b, rfl⟩ (halfLineMk 0, 1) from rfl,
          rimShift_zero_line hc hinj (by nlinarith [hu.1]) ⟨b, rfl⟩ 1]
        rfl
      have h2 : endFrame P P' V b (ε + -ρ * u) =
          A ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
        have hcol' : endCollar P P' V b (halfLineMk (-(ρ * u) + ε)) =
            M.band (M.owner b) ∘ Prod.map Rm id := funext fun q =>
          (hstr.band_eq b _ (hline ⟨b, rfl⟩ _ hlt) q.1 q.2).symm
        rw [show ε + -ρ * u = -(ρ * u) + ε by ring, endFrame, hcol']
        refine (mfderiv_comp_apply (g := M.band (M.owner b)) ((1 : Circle), (0 : ℝ))
          ((M.isLocalDiffeomorph_band _).contMDiff.mdifferentiableAt (by simp))
          (hRm.prodMap mdifferentiableAt_id) ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))).trans ?_
        show _ = (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) (M.band (M.owner b))
          (rimShift c ε r (-(ρ * u)) (D₀.incl m.pt).1, (1 + u) * (D₀.incl m.pt).2))
            ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
        rw [hpt, mfderiv_prodMap hRm mdifferentiableAt_id, mfderiv_id]
        exact congrArg _ (Prod.ext (map_zero (mfderiv (𝓡 1) (𝓡∂ 2) Rm 1)) rfl)
      rw [h1, h2, ← map_smul]
      exact congrArg A (Prod.ext (smul_zero _).symm (by simp; ring))
  have hports : ∀ m ∈ D₀.surface.marks, ∃ b : {b // M.owner b = a},
      β (0, m.pt) = endLine P P' V b.1 ε := fun m hm => by
    obtain ⟨p, -⟩ | ⟨i, hi⟩ := D₀.marks_over m hm
    · exact isEmptyElim p
    obtain ⟨b, hb⟩ := exists_sheetRim_eq_bdryPt M a i
    have ht : (D₀.incl m.pt).2 = 0 := (pow_eq_zero_iff two_ne_zero).1
      ((D₀.incl_level m.pt).trans
        ((D₀.isBoundaryDefining.eq_zero_iff _).2 (hi ▸ (M.sheet a).bdryPt_boundary i)))
    refine ⟨b, ?_⟩
    show M.band a (rimShift c ε r (-(ρ * 0)) (D₀.incl m.pt).1, _) = _
    rw [ht, mul_zero, mul_zero, neg_zero, ← hi, ← hb,
      rimShift_zero_line hc hinj (by linarith) b 1, zero_add, hlineBand b ε hεc₀]
  refine ⟨W, j, β, δ, ρ, hρ, hreg, ?_, ?_, ?_, fun η => ⟨?_, ?_⟩,
    fun x hxi hx => (hin x hxi hx).1, fun H D N hP hH => ⟨?_, ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    refine ((M.isLocalDiffeomorph_band a _).isInteriorPoint_iff (by simp)).1 ?_
    show (rimShift c ε r 0 (e w).1, (e w).2) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨hKint _, BoundarylessManifold.isInteriorPoint⟩
  · rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  · intro b v hv hmem
    obtain ⟨x, t, -, hxt⟩ := hrange.1 hmem
    have hlt : halfLineCoord (halfLineMk v) < c₀ := by
      rw [halfLineCoord_mk_of_nonneg hv.1]; linarith [hv.2]
    obtain ⟨hb, hp⟩ := Sigma.mk.inj_iff.1 (M.injective_band
      (a₁ := ⟨M.owner b, (M.rim b (halfLineMk v, 1), (0 : ℝ))⟩)
      (a₂ := ⟨a, (rimShift c ε r 0 x, t)⟩) ((hstr.band_eq b _ hlt 1 0).trans hxt))
    subst hb
    have := (hKdeep ⟨b, rfl⟩ _ x (congrArg Prod.fst (eq_of_heq hp)).symm).1
    rw [halfLineCoord_mk_of_nonneg hv.1] at this
    linarith [hv.2]
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm, hl, hp, hc'⟩ := hport ⟨b, hb⟩
    exact ⟨m, hm, hl, hp, hc'.trans (congrArg (fun a => (M.algebra a).obj) hb.symm)⟩
  · intro m hm
    obtain ⟨b, hb⟩ := hports m hm
    exact ⟨Sum.inl b.1, ⟨b.1, b.2, rfl⟩, hb⟩
  · rintro z ⟨hz, ⟨⟨s, y⟩, (rfl : s = 0), rfl⟩⟩
    obtain ⟨ht, -⟩ := hP.mem_interior_of_band (a := a)
      (p := (rimShift c ε r (-(ρ * 0)) (D₀.incl y).1, (1 + 0) * (D₀.incl y).2)) hz
    simp only [add_zero, one_mul] at ht
    have hb : (D₀.incl y).1 ∈ (𝓡∂ 2).boundary (M.sheet a).carrier :=
      (D₀.isBoundaryDefining.eq_zero_iff _).1 ((D₀.incl_level y).symm.trans (by rw [ht]; norm_num))
    obtain ⟨b, ⟨u, ζ⟩, hu, hbx⟩ := mem_iUnion.1 (boundary_subset_sheetRim M a hb)
    obtain rfl : u = halfLineMk 0 :=
      halfLine_ext (hu.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
    have hεu : halfLineCoord (halfLineMk ε) < c₀ := by
      rw [halfLineCoord_mk_of_nonneg hε.le]; exact hεc₀
    have hβy : β (0, y) = endCollar P P' V b.1 (halfLineMk ε) (ζ, 0) := by
      show M.band a (rimShift c ε r (-(ρ * 0)) (D₀.incl y).1, (1 + 0) * (D₀.incl y).2) = _
      rw [← hbx, ht, mul_zero, mul_zero, neg_zero,
        rimShift_zero_line hc hinj (by linarith) b ζ, zero_add, band_sheetRim,
        hstr.band_eq b.1 _ hεu]
    have hzone : β (0, y) ∈ endZone V (Iio c₀) := by
      rw [hβy]
      rcases b.1 with i | i
      exacts [Or.inl ⟨_, hεu, rfl⟩, Or.inr ⟨_, hεu, rfl⟩]
    obtain ⟨z', hz', hzz⟩ := hz
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hH.figure_eq.subset ⟨hz', hzz.symm ▸ hzone⟩)
    obtain ⟨v, hv, hzv⟩ := fst_mem_of_mem_curveFigure hb'
    have hv' : halfLineCoord (halfLineMk v) < c₀ := by
      rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2
    obtain ⟨hbb, huv, hζ, -⟩ := eq_of_endCollar_eq hstr hεu hv'
      (z := ζ) (z' := 1) (t := 0) (t' := 0) (hβy.symm.trans (hzz.symm.trans hzv))
    obtain ⟨m, hm, hl, -, -⟩ := hport b
    refine ⟨m.pt, mem_image_of_mem _ hm, ?_⟩
    show β (0, m.pt) = β (0, y)
    rw [hl.line 0 ⟨le_rfl, hreg.delta_pos.le⟩, mul_zero, add_zero, hβy, hζ]
    rfl
  · obtain ⟨T, hcar, hT1, hT2⟩ := exists_slabGraph hP hH a D₀ hc hcc hε hεc₀ hder hρ
      hreg.delta_pos hδ2 he hform
    refine ⟨T, hcar, ?_, hT2⟩
    rw [hT1]
    ext z
    constructor
    · rintro ⟨hz, ⟨⟨x, t⟩, hxt⟩, hnot⟩
      obtain ⟨ht, hxi⟩ := hP.mem_interior_of_band (a := a) (p := (x, t)) ⟨z, hz, hxt.symm⟩
      obtain rfl : t = 0 := ht
      have := hin x hxi fun h => hnot ⟨(x, 0), ⟨h, mem_univ _⟩, hxt⟩
      rw [hxt] at this
      exact ⟨hz, this.1, this.2⟩
    · rintro ⟨hz, hzj, hzn⟩
      obtain ⟨x, t, hle, hzx⟩ := hrange.1 hzj
      refine ⟨hz, ⟨_, hzx.symm⟩, ?_⟩
      rintro ⟨⟨x', t'⟩, ⟨hx', -⟩, hx't⟩
      obtain ⟨b, q, hq, hqe⟩ := mem_iUnion.1 hx'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hband (hx't.trans hzx))
      obtain ⟨hge, heq⟩ := hKdeep b q x hqe.symm
      have hb0 : D₀.height x = 0 := (D₀.isBoundaryDefining.eq_zero_iff _).2 (by
        rw [heq (le_antisymm hq hge)]
        by_contra hn
        rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hn
        have := ((hr b _).isInteriorPoint_iff (by simp)).2 hn
        exact ((((𝓡∂ 1).prod (𝓡 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 this)
          (isBoundaryPoint_halfLine_prod (p := (halfLineMk 0, q.2))
            (halfLineCoord_mk_of_nonneg le_rfl)))
      refine hzn (hzx.symm ▸ hmid.2 ?_)
      rw [hb0] at hle ⊢
      nlinarith [sq_nonneg t']

end FieldTheoryResults.RTDefect

end
