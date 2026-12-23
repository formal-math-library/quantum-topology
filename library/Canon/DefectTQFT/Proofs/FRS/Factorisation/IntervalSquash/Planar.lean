/-
Oriented lines as ribbons in space and in the slice of a connecting manifold.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Figure
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Ends
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Lines
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces

/-!
# Planar ribbons and the squash

Oriented coloured lines in the plane give ribbons in space, framed towards the viewer, and under a
parametrisation of a part of a surface ribbons in its slice, framed upwards.  The space map of a
column chart takes the first to the second, and the squash of a cut region takes the ribbons of
lines in a half-disc to those of the squashed lines in the column over the interval.

## Main definitions

* `DefectTQFT.FRS.spaceRibbons D`, `DefectTQFT.FRS.planarRibbons Φ D`: the ribbons of lines.

## Main results

* `DefectTQFT.FRS.drawingColumn_map_columnShift`: the column of a shifted planar drawing.
* `DefectTQFT.FRS.image_columnMap_spaceRibbons`: the space map of a column chart.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.pushRead_planarRibbons`: the squash.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open DGGPR.Spanning (columnSlab shift)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Space

variable {C : Type u}

/-- The ribbons of oriented lines in the plane of the centres, framed towards the viewer. -/
def spaceRibbons (D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ e ∈ D, ∃ β > (0 : ℝ), ∃ c : ℝ,
    z = ((1 / 2, e.1), (0, e.2.1), (β, c • e.2.1), e.2.2)}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbons of a diagram drawn by curves in the plane, all directed along them. -/
theorem strandFigure_of_shape {G : RibbonGraphB} {P : PlanarCurves G} {col : G.Colouring C}
    (hdir : ∀ i, G.dir i = true) {A B : Boundary C} {T : Diagram A B}
    (hT : T.shape = P.shape col) :
    T.strandFigure = spaceRibbons (⋃ i, curveLines (P.curve i) (Icc 0 1) (col.ribbon i)) := by
  rw [← T.ofShape_eq _ hT]
  set T₀ := T.ofShape _ hT
  have hd : ∀ i, ∀ s, ContDiff ℝ ∞ (P.curve i) →
      deriv (T₀.strand i) s = (0, deriv (P.curve i) s) := fun i s h =>
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
      ((h.differentiable (by simp)) s).hasDerivAt).deriv
  have hc : ∀ i, ContDiff ℝ ∞ (P.curve i) := fun i => (T₀.strand_contDiff i).snd
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, mem_iUnion.2 ⟨i, s, hs, a, ha, rfl⟩, b, hb, c / a, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (a * outward (G.dir i)) • deriv (T₀.strand i) s = _
      rw [hd i s (hc i), show G.dir i = true from hdir i]
      simp [outward]
    · show b • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + c • deriv (T₀.strand i) s = _
      rw [hd i s (hc i), smul_smul, div_mul_cancel₀ _ ha.ne']
      simp
  · rintro ⟨e, he, β, hβ, c, rfl⟩
    obtain ⟨i, s, hs, a, ha, rfl⟩ := mem_iUnion.1 he
    refine ⟨i, s, hs, a, ha, β, hβ, c * a, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show _ = (a * outward (G.dir i)) • deriv (T₀.strand i) s
      rw [hd i s (hc i), show G.dir i = true from hdir i]
      simp [outward]
    · show _ = β • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + (c * a) • deriv (T₀.strand i) s
      rw [hd i s (hc i)]
      simp [smul_smul]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The shift of space is the shift in the planes parallel to that of the centres. -/
theorem spaceRibbons_map_columnShift (h : ℝ) (D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    (Figure.map (columnShift h) ((spaceRibbons D, ∅) : Figure C)).1 =
      spaceRibbons (mapLines (planeShift h) D) := by
  have hd : ∀ (p : ℝ × ℝ) (a : ℝ) (d : ℝ × ℝ),
      fderiv ℝ (columnShift h) (1 / 2, p) (a, d) = (a, fderiv ℝ (planeShift h) p d) := by
    intro p a d
    have hP : DifferentiableAt ℝ (planeShift h) p := by
      refine (ContDiff.differentiable ?_ (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
      exact contDiff_fst.prodMk (contDiff_snd.sub (((contDiff_sideWeight h).comp
        (contDiff_const.mul contDiff_snd)).mul ((contDiff_capDrop.comp
          (contDiff_const.mul (contDiff_fst.sub contDiff_const))).div_const _)))
    have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, planeShift h x.2))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((fderiv ℝ (planeShift h) p).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (1 / 2, p) :=
      hasFDerivAt_fst.prodMk
        (hP.hasFDerivAt.comp (f := Prod.snd) ((1 / 2 : ℝ), p) (hasFDerivAt_snd (𝕜 := ℝ)))
    rw [show columnShift h = fun x : ℝ × ℝ × ℝ => (x.1, planeShift h x.2) from
      funext (columnShift_eq h), h1.fderiv]
    simp
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨_, ⟨e, he, rfl⟩, β, hβ, c, ?_⟩
    simp only [hd, columnShift_eq, map_smul]
  · rintro ⟨_, ⟨e, he, rfl⟩, β, hβ, c, rfl⟩
    refine ⟨_, ⟨e, he, β, hβ, c, rfl⟩, ?_⟩
    simp only [hd, columnShift_eq, map_smul]

/-- The column of a planar drawing between the ends of a strip: the drawing and the lines of the
two modules. -/
theorem drawingColumn_of_strandFigure {M N : C} {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    {T : Diagram (stripEnds M N) (stripEnds M N)} (h1 : T.strandFigure = spaceRibbons D) :
    (drawingColumn (stripEnds M N) (stripEnds M N) T.figure).1 =
      {z ∈ spaceRibbons (D ∪
        {e ∈ moduleLines M N | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2}) | z.1 ∈ columnSlab} := by
  have hshift : ∀ (k : ℝ) (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ),
      fderiv ℝ (shift k) p v = v := fun k p v => by
    rw [fderiv_shift]
    rfl
  have hcyl : ∀ k, ((stripEnds M N).cylinder.map (shift k)).1 =
      spaceRibbons {e ∈ moduleLines M N | e.1.2 ∈ Icc k (k + 1)} := fun k => by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      rcases mem_stripEnds_iff.1 ha with rfl | rfl
      · refine ⟨((1 / 4, t + k), (0, -x), M),
          ⟨⟨rfl, Or.inl ⟨rfl, by simpa using hx, rfl⟩⟩, by
            constructor <;> linarith [ht.1, ht.2]⟩, y, hy, -w / x, ?_⟩
        simp [shift, hshift, outward, neg_div, div_mul_cancel₀ _ hx.ne', add_comm]
      · refine ⟨((3 / 4, t + k), (0, x), N),
          ⟨⟨rfl, Or.inr ⟨rfl, hx, rfl⟩⟩, by constructor <;> linarith [ht.1, ht.2]⟩,
          y, hy, w / x, ?_⟩
        simp [shift, hshift, outward, div_mul_cancel₀ _ hx.ne', add_comm]
    · rintro ⟨⟨⟨u, v⟩, ⟨d₁, d⟩, Z⟩, ⟨⟨hd0, he⟩, hv⟩, β, hβ, c, rfl⟩
      simp only at hd0 he hv
      subst hd0
      rcases he with ⟨rfl, hd, rfl⟩ | ⟨rfl, hd, rfl⟩
      · refine ⟨_, ⟨_, mem_stripEnds_iff.2 (Or.inl rfl), v - k,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩, -d, neg_pos.2 hd, β, hβ, c * d, rfl⟩, ?_⟩
        simp [shift, hshift, outward]
      · refine ⟨_, ⟨_, mem_stripEnds_iff.2 (Or.inr rfl), v - k,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩, d, hd, β, hβ, c * d, rfl⟩, ?_⟩
        simp [shift, hshift, outward]
  show {z ∈ ((stripEnds M N).cylinder.map (shift (-1))).1 ∪ T.strandFigure ∪
    ((stripEnds M N).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} = _
  rw [h1, hcyl, hcyl]
  refine Set.ext fun z => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ((⟨e, ⟨he, hv⟩, r⟩ | ⟨e, he, r⟩) | ⟨e, ⟨he, hv⟩, r⟩)
    · exact ⟨e, Or.inr ⟨he, Or.inl ⟨hv.1, by linarith [hv.2]⟩⟩, r⟩
    · exact ⟨e, Or.inl he, r⟩
    · exact ⟨e, Or.inr ⟨he, Or.inr ⟨hv.1, by linarith [hv.2]⟩⟩, r⟩
  · rintro ⟨e, he | ⟨he, hv | hv⟩, r⟩
    · exact Or.inl (Or.inr ⟨e, he, r⟩)
    · exact Or.inl (Or.inl ⟨e, ⟨he, hv.1, by linarith [hv.2]⟩, r⟩)
    · exact Or.inr ⟨e, ⟨he, hv.1, by linarith [hv.2]⟩, r⟩

/-- The column of a planar drawing between the ends of a strip which is shifted. -/
theorem drawingColumn_map_columnShift {M N : C} {h : ℝ} {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    {T T' : Diagram (stripEnds M N) (stripEnds M N)}
    (hT' : T'.figure = T.figure.map (columnShift h)) (hT : T.strandFigure = spaceRibbons D) :
    (drawingColumn (stripEnds M N) (stripEnds M N) T'.figure).1 =
      {z ∈ spaceRibbons (mapLines (planeShift h) D ∪
        {e ∈ moduleLines M N | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2}) | z.1 ∈ columnSlab} := by
  refine drawingColumn_of_strandFigure ?_
  rw [show T'.strandFigure = (T.figure.map (columnShift h)).1 from congrArg Prod.fst hT',
    ← spaceRibbons_map_columnShift, Figure.map, Figure.map, ← hT]
  rfl

end Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The ribbons in the slice of oriented lines under a parametrisation, framed upwards. -/
def planarRibbons (Φ : ℝ × ℝ → X.carrier) (D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ e ∈ D, ∃ β > (0 : ℝ), ∃ c : ℝ,
    z = ⟨(Φ e.1, 0),
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ e.1 e.2.1, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      ((c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ e.1 e.2.1, β) : EuclideanSpace ℝ (Fin 2) × ℝ), e.2.2⟩}

omit [RightRigidCategory C] in
theorem planarRibbons_union (Φ : ℝ × ℝ → X.carrier) (D D' : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    planarRibbons Φ (D ∪ D') = planarRibbons Φ D ∪ planarRibbons Φ D' := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨e, he | he, r⟩
    exacts [Or.inl ⟨e, he, r⟩, Or.inr ⟨e, he, r⟩]
  · rintro (⟨e, he, r⟩ | ⟨e, he, r⟩)
    exacts [⟨e, Or.inl he, r⟩, ⟨e, Or.inr he, r⟩]

omit [RightRigidCategory C] in
/-- **The space map of a column chart takes the ribbons of lines to their planar ribbons.** -/
theorem image_columnMap_spaceRibbons (Γ : ColumnChart X) {δ : ℝ} (hδ : 0 < δ)
    {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)} (hD : ∀ e ∈ D, e.1 ∈ Γ.dom) (F : Set _) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ) ((spaceRibbons D, F) : Figure C)).1 =
      planarRibbons Γ D := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨e, he, δ * (2 * β), by positivity, c, ?_⟩
    refine Network.figurePoint_ext (Prod.ext rfl (by norm_num [columnMap])) ?_ ?_
    · refine (mfderiv_columnMap (hD e he) _).trans ?_
      simp [ColumnChart.diff]
      rfl
    · refine (mfderiv_columnMap (hD e he) _).trans ?_
      exact Prod.ext (map_smul (Γ.diff e.1) c e.2.1) rfl
  · rintro ⟨e, he, β, hβ, c, rfl⟩
    refine ⟨_, ⟨e, he, β / (2 * δ), by positivity, c, rfl⟩, ?_⟩
    refine Network.figurePoint_ext (Prod.ext rfl (by norm_num [columnMap])) ?_ ?_
    · refine (mfderiv_columnMap (hD e he) _).trans ?_
      simp [ColumnChart.diff]
      rfl
    · refine (mfderiv_columnMap (hD e he) _).trans ?_
      exact Prod.ext (map_smul (Γ.diff e.1) c e.2.1) (by field_simp)

namespace IntervalCut.IsSquashData

variable {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f r M N U U' ψ ψ'} {h : X.carrier → ℝ}
  {h' : Y.sheet.carrier → ℝ} {c : ℝ} {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ}
  {m : X.carrier → ℝ} (hd : Y.IsSquashData h h' c S κ κ' m)

include hd

omit [RightRigidCategory C] in
/-- Near a point of the slice in a half-disc the squash acts as the squash in the column, and
takes upward vectors upwards. -/
theorem mfderiv_squashRegion_slice {Γ : ColumnChart X} {lam : ℝ} (hlam : lam ≠ 0)
    (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * lam * (p.2 - 1 / 2)))) (b : Bool)
    {p : ℝ × ℝ} (hp : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1)
    (hlow : -r < side b * (capPlanePoint b p).2) (hdom : squashColumn S lam b p ∈ Γ.dom) :
    Y.squashRegion S κ κ' m (Y.cap b (capPlanePoint b p), 0) =
      (Γ (squashColumn S lam b p), 0) ∧
    ∃ K > (0 : ℝ), ∀ d : ℝ × ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Y.squashRegion S κ κ' m)
          (Y.cap b (capPlanePoint b p), 0)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b ∘ capPlanePoint b) p d, 0) :
            EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (squashColumn S lam b p)
          (fderiv ℝ (squashColumn S lam b) p d), 0) ∧
      ∀ a t : ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Y.squashRegion S κ κ' m)
          (Y.cap b (capPlanePoint b p), 0)
          ((a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b ∘ capPlanePoint b) p d, t) :
            EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        (a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (squashColumn S lam b p)
          (fderiv ℝ (squashColumn S lam b) p d), K * t) := by
  set g := Y.squashRegion S κ κ' m with hg
  set Ψ := Y.cap b ∘ capPlanePoint b with hΨ
  set P := squashColumn S lam b p with hP
  -- points of the lens over the half-disc next to the slice
  have hlens : ∀ (q : ℝ × ℝ) (y : ℝ),
      (capPlanePoint b q).1 ^ 2 + y ^ 2 + (capPlanePoint b q).2 ^ 2 ≤ 1 →
      -r < side b * (capPlanePoint b q).2 →
      g (Ψ q, y * Real.sqrt (κ' b (flatPt (capPlanePoint b q)))) =
        (Γ (q.1, 1 / 2 - squashHeight S b (capPlanePoint b q).1 y (capPlanePoint b q).2 /
          (3 * lam)), y * Real.sqrt (κ (flatPt ((capPlanePoint b q).1,
            squashHeight S b (capPlanePoint b q).1 y (capPlanePoint b q).2)))) := by
    intro q y hq hl
    set x := (capPlanePoint b q).1 with hx
    set ζ := (capPlanePoint b q).2 with hζ
    have hmem : (x, y, ζ) ∈ ballPart (capHeights r b) := ⟨hq, hl⟩
    have hd1 : (x, ζ) ∈ FlatDisc.disc := mem_disc_of_mem_ballPart hmem
    have hd2 : (x, squashHeight S b x y ζ) ∈ FlatDisc.disc := by
      show x ^ 2 + squashHeight S b x y ζ ^ 2 ≤ 1
      linarith [hd.profile.sq_squashHeight_le b hmem.1, sq_nonneg y]
    have e : lensPoint (Y.cap b ∘ flatCoord) (κ' b) (x, y, ζ) =
        (Ψ q, y * Real.sqrt (κ' b (flatPt (capPlanePoint b q)))) := by
      simp only [lensPoint, Function.comp_apply, flatCoord_flatPt hd1, hΨ]
      rfl
    rw [hg, ← e, hd.squashRegion_lensPoint b hmem]
    simp only [lensPoint, ballSquash, Function.comp_apply, flatCoord_flatPt hd2, hΓ]
    refine Prod.ext (congrArg f (Prod.ext rfl ?_)) rfl
    field_simp
    ring
  have hval : g (Ψ p, 0) = (Γ P, 0) := by
    have h0 := hlens p 0 (by linarith) hlow
    rwa [zero_mul, zero_mul] at h0
  refine ⟨hval, ?_⟩
  have hnhd : ∀ᶠ q in 𝓝 p, (capPlanePoint b q).1 ^ 2 + (capPlanePoint b q).2 ^ 2 < 1 ∧
      -r < side b * (capPlanePoint b q).2 :=
    ((isOpen_lt (by unfold capPlanePoint; fun_prop : Continuous fun q =>
      (capPlanePoint b q).1 ^ 2 + (capPlanePoint b q).2 ^ 2) continuous_const).inter
      (isOpen_lt continuous_const (by unfold capPlanePoint; fun_prop : Continuous fun q =>
        side b * (capPlanePoint b q).2))).mem_nhds ⟨hp, hlow⟩
  have hdisc : capPlanePoint b p ∈ discCap r b := ⟨hp.le, hlow⟩
  have hlin : ContDiff ℝ ∞ (capPlanePoint b) := by
    unfold capPlanePoint
    fun_prop
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine (ContMDiffWithinAt.contMDiffAt (Y.cap_smooth b _ hdisc) ?_).comp p
      hlin.contMDiff.contMDiffAt
    exact mem_of_superset (((isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ =>
      q.1 ^ 2 + q.2 ^ 2) continuous_const).inter (isOpen_lt continuous_const
        (by fun_prop : Continuous fun q : ℝ × ℝ => side b * q.2))).mem_nhds ⟨hp, hlow⟩)
      fun q hq => ⟨le_of_lt (a := q.1 ^ 2 + q.2 ^ 2) hq.1, hq.2⟩
  -- the point is inside the region
  have hpos : (0 : ℝ) ^ 2 < h' (Ψ p) := by
    have hmem : flatPt (capPlanePoint b p) ∈ heightPart (capHeights r b) := by
      show -r < side b * (flatCoord (flatPt (capPlanePoint b p))).2
      rw [flatCoord_flatPt hp.le]
      exact hlow
    obtain ⟨hκ, hh⟩ := (hd.cap b).height _ hmem
    rw [Function.comp_apply, flatHeight, flatCoord_flatPt hp.le] at hh
    rw [zero_pow two_ne_zero, hΨ, Function.comp_apply, hh]
    exact mul_pos hκ (by linarith)
  have hgd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Ψ p, 0) :=
    (hd.isLocalDiffeomorphAt_squashRegion (w := (Ψ p, 0)) hpos).contMDiffAt.mdifferentiableAt
      (by simp)
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (Ψ p, 0) with hL
  -- along the slice
  have hsq : DifferentiableAt ℝ (squashColumn S lam b) p :=
    differentiableAt_squashColumn hd.profile b (by nlinarith)
  have hS : ∀ d : ℝ × ℝ, (L ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p d, 0) :
      EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ P (fderiv ℝ (squashColumn S lam b) p d), 0) := by
    intro d
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (Ψ q, (0 : ℝ))) p
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p).prod 0) :=
      hΨd.hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℝ) p)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun q => (Γ (squashColumn S lam b q), (0 : ℝ))) p
        (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ P).comp (fderiv ℝ (squashColumn S lam b) p)).prod 0) :=
      ((Γ.mdifferentiableAt hdom).hasMFDerivAt.comp p hsq.hasFDerivAt.hasMFDerivAt).prodMk
        (hasMFDerivAt_const (0 : ℝ) p)
    have h3 := (hgd.hasMFDerivAt.comp p h1).congr_of_eventuallyEq
      (f₁ := fun q => (Γ (squashColumn S lam b q), (0 : ℝ))) (hnhd.mono fun q hq => by
        have h0 := hlens q 0 (by linarith [hq.1]) hq.2
        rw [zero_mul, zero_mul] at h0
        exact h0.symm)
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3 h2) d
  -- upwards
  set x := (capPlanePoint b p).1 with hx
  set ζ := (capPlanePoint b p).2 with hζ
  set s := Real.sqrt (κ' b (flatPt (capPlanePoint b p))) with hs
  have hs0 : 0 < s := by
    refine Real.sqrt_pos.2 ((hd.cap b).height _ ?_).1
    show -r < side b * (flatCoord (flatPt (capPlanePoint b p))).2
    rw [flatCoord_flatPt hp.le]
    exact hlow
  set v : ℝ → ℝ := fun t => squashHeight S b x (t / s) ζ with hv
  set φ : ℝ → ℝ := fun t => Real.sqrt (κ (flatPt (x, v t))) with hφ
  have hR : 0 < chordRadius x 0 := Real.sqrt_pos.2 (by nlinarith)
  have hv0 : HasDerivAt v 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => chordRadius x (t / s)) 0 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).div_const s).pow 2).const_sub (1 - x ^ 2)).sqrt
        (by norm_num; nlinarith)
      simpa [chordRadius, Pi.pow_apply] using h
    have h0 : chordRadius x (0 / s) ≠ 0 := by
      rw [zero_div]
      exact hR.ne'
    have h2 : HasDerivAt (fun t => side b * ζ / chordRadius x (t / s)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (side b * ζ)).div h1 h0).congr_deriv (by simp)
    exact ((h1.mul ((hd.profile.contDiff.differentiable (by simp) _).hasDerivAt.comp 0 h2)
      ).const_mul (side b)).congr_deriv (by simp)
  have hv00 : v 0 = squashHeight S b x 0 ζ := by simp [hv]
  obtain ⟨hin, -⟩ := hd.profile.sq_squashHeight_lt b (x := x) (y := 0) (z := ζ)
    (by linarith)
  have hball : (x, (0 : ℝ), squashHeight S b x 0 ζ) ∈ ballPart (stripHeights r) :=
    (hd.ballSquash_mem b (q := (x, 0, ζ)) ⟨by linarith, hlow⟩).1
  have hmemS : flatPt (x, v 0) ∈ heightPart (stripHeights r) := by
    show |(flatCoord (flatPt (x, v 0))).2| < r
    rw [flatCoord_flatPt (show (x, v 0) ∈ FlatDisc.disc by
      show x ^ 2 + v 0 ^ 2 ≤ 1
      rw [hv00]
      linarith), hv00]
    exact hball.2
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), x ^ 2 + (t / s) ^ 2 + ζ ^ 2 < 1 :=
    (isOpen_lt (by fun_prop : Continuous fun t : ℝ => x ^ 2 + (t / s) ^ 2 + ζ ^ 2)
      continuous_const).mem_nhds (by simp only [mem_ofPred_eq, zero_div]; linarith)
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun t => (x, v t)) 0 := continuousAt_const.prodMk hv0.continuousAt
    have h2 : FlatDisc.disc ∈ 𝓝 (x, v 0) := by
      refine mem_of_superset ((isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ =>
        q.1 ^ 2 + q.2 ^ 2) continuous_const).mem_nhds (show x ^ 2 + v 0 ^ 2 < 1 by
          rw [hv00]; linarith)) fun q hq => ?_
      exact le_of_lt (a := q.1 ^ 2 + q.2 ^ 2) hq
    refine Real.continuous_sqrt.continuousAt.comp ?_
    exact ((hd.strip.contMDiffOn.continuousOn.continuousAt
      (hd.strip.isOpen_heightPart.mem_nhds hmemS)).comp
      (contMDiffOn_flatPt.continuousOn.continuousAt h2)).comp_of_eq h1 rfl
  set K := φ 0 / s with hK
  have hK0 : 0 < K := div_pos (Real.sqrt_pos.2 (hd.strip.height _ hmemS).1) hs0
  have hsnd : HasDerivAt (fun t : ℝ => t / s * φ t) K 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hφc.tendsto.div_const s).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, zero_div, zero_mul]
    field_simp
  have hfst : HasDerivAt (fun t : ℝ => (p.1, 1 / 2 - v t / (3 * lam))) (0, 0) 0 :=
    (hasDerivAt_const _ _).prodMk (((hv0.div_const _).const_sub _).congr_deriv (by simp))
  have hP0 : (p.1, 1 / 2 - v 0 / (3 * lam)) = P := by
    rw [hv00]
    rfl
  have hU : (L (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (0, K) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (Ψ p, t)) 0
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (Ψ p) (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have hΓd := (Γ.mdifferentiableAt (hP0 ▸ hdom :
      (p.1, 1 / 2 - v 0 / (3 * lam)) ∈ Γ.dom)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun t : ℝ => (Γ (p.1, 1 / 2 - v t / (3 * lam)), t / s * φ t)) 0 _ :=
      (hΓd.comp (0 : ℝ) hfst.hasFDerivAt.hasMFDerivAt).prodMk hsnd.hasFDerivAt.hasMFDerivAt
    have h3 := (hgd.hasMFDerivAt.comp (0 : ℝ) h1).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => (Γ (p.1, 1 / 2 - v t / (3 * lam)), t / s * φ t))
      (hopen.mono fun t ht => by
        have e := hlens p (t / s) (by linarith) hlow
        rw [div_mul_cancel₀ _ hs0.ne'] at e
        exact e.symm)
    refine (DFunLike.congr_fun (hasMFDerivAt_unique h3 h2) (1 : ℝ)).trans ?_
    simp [Prod.mk_zero_zero]
    exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Γ (p.1, 1 / 2 - v 0 / (3 * lam))))
      (one_smul ℝ K)
  have key : ∀ (u : EuclideanSpace ℝ (Fin 2)) (a t : ℝ),
      (a • u, t) = a • (u, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∧
      a • (u, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin 2)), K) = (a • u, K * t) := by
    simp [mul_comm]
  refine ⟨K, hK0, fun d => ⟨hS d, fun a t => ?_⟩⟩
  have e : ((a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p d, t) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      a • ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p d, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) +
        t • (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (key _ a t).1
  refine (congrArg L e).trans ((map_add L _ _).trans ?_)
  refine (congrArg₂ (· + ·) ((map_smul L a _).trans (congrArg (a • ·) (hS d)))
    ((map_smul L t _).trans (congrArg (t • ·) hU))).trans (key _ a t).2

omit [RightRigidCategory C] in
/-- **The squash of the planar ribbons of lines in a half-disc** are those of the squashed lines
in the column. -/
theorem pushRead_planarRibbons {Γ : ColumnChart X} {lam : ℝ} (hlam : lam ≠ 0)
    (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(3 * lam * (p.2 - 1 / 2)))) (b : Bool)
    {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    (hD : ∀ e ∈ D, (capPlanePoint b e.1).1 ^ 2 + (capPlanePoint b e.1).2 ^ 2 < 1 ∧
      -r < side b * (capPlanePoint b e.1).2 ∧ squashColumn S lam b e.1 ∈ Γ.dom) (F : Set _) :
    (pushRead (Y.squashRegion S κ κ' m)
        (planarRibbons (Y.cap b ∘ capPlanePoint b) D, F)).1 =
      planarRibbons Γ (mapLines (squashColumn S lam b) D) := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, β, hβ, c, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hD e he
    obtain ⟨hv, K, hK, hL⟩ := hd.mfderiv_squashRegion_slice hlam hΓ b h1 h2 h3
    refine ⟨_, ⟨e, he, rfl⟩, K * β, mul_pos hK hβ, c, ?_⟩
    exact Network.figurePoint_ext hv (hL e.2.1).1 ((hL e.2.1).2 c β)
  · rintro ⟨_, ⟨e, he, rfl⟩, β, hβ, c, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hD e he
    obtain ⟨hv, K, hK, hL⟩ := hd.mfderiv_squashRegion_slice hlam hΓ b h1 h2 h3
    refine ⟨_, ⟨e, he, β / K, div_pos hβ hK, c, rfl⟩, ?_⟩
    exact Network.figurePoint_ext hv (hL e.2.1).1
      (((hL e.2.1).2 c (β / K)).trans (Prod.ext rfl (mul_div_cancel₀ β hK.ne')))

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
