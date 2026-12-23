/-
The figures, drawings, networks and fillings for a finite family of cuts along one circle.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapColumns
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleFills
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeBall
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleNarrow

/-!
# One family over finitely many cuts along a circle

One band layout carries the ring in the sheet and, for each of finitely many cuts, the figures in
the caps with their columns.  These are networks of the prescription, drawn by one family outside
the band and carried by fillings with matched collars.  The new curves of the sheet are planar;
those of a cut sheet are planar or are carried by the fold into the tube of radius one.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.BandLayout.exists_circleFamily`: the family.
* `DefectTQFT.FRS.BandFill.IsCap.foldGlue_mem_tubeBall`: the new curves of a cut sheet.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Real DGGPR RibbonGraphB Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

/-- The new curves at the ring lie at the level zero. -/
theorem BandFill.IsRing.curve_snd {B : BandLayout hf D}
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} {F : BandFill B B.outsidePart hc}
    {l : ℝ} {e : F.Inner ≃ Fin 4} (hF : F.IsRing l e) (T : F.splice.NewDrawing D)
    (n : _) (r : (F.splice.piece n).part.Inner) (s : ℝ) : (T.curve n r s).2 = 0 := by
  refine congrArg Prod.snd (congrFun ((T.drawn n).planar r fun p above hr => ?_) s)
  obtain ⟨d, hd, -⟩ := id hr
  have hp := (F.splice.piece n).bulk_at p d (Or.inl hd)
  rcases n with _ | n
  · exact absurd hp (by simp [BandFill.splice, BandFill.newMarks])
  · exact absurd (show p ∈ F.marks n from hp) (by simp [hF.marks_eq n])

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {Y : CircleCut X f ε i j i' j' φ φ'}

/-- **The new curves at the caps are planar or are carried by the fold into the tube.** -/
theorem BandFill.IsCap.foldGlue_mem_tubeBall {B : BandLayout hf D}
    {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} {F : BandFill B (B.cutPart Y) hc}
    {l : ℝ} {eF : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l eF) {D' : Double Y.sheet}
    (T : F.splice.NewDrawing D') {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hl : 0 < l)
    (hl' : l ≤ 1 / 32)
    (hcol : ∀ n, (eF n).2 = 0 → ∀ above r₀,
      (F.piece n).part.IsVertical (Y.bulkEquiv (Sum.inr (eF n).1)) above r₀ →
        T.curve (some n) r₀ = CircleColumn.columnLift D'.height
          (Y.capFrame l (eF n).1 ∘ CapPiece.fieldMap) above s₀)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e)
    {τ : Circle × ℂ → W.carrier} (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    (Sg : RT.TubeSurgery W τ) (hw : B.width ≤ ε)
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {e' : W'.carrier → Y.sheet.carrier × ℝ} (n : _) (r : (F.splice.piece n).part.Inner) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {z : W'.carrier} (hz : e' z = T.curve n r s) :
    CircleColumn.foldGlue (Y.narrow hf B.width_pos hw) D D' e Sg e' z ∈ tubeBall Sg 1 ∨
      (T.curve n r s).2 = 0 := by
  by_cases hv : ∃ p above, (F.splice.piece n).part.IsVertical p above r
  swap
  · exact Or.inr (congrArg Prod.snd (congrFun
      ((T.drawn n).planar r fun p above hr => hv ⟨p, above, hr⟩) s))
  obtain ⟨p, above, hr⟩ := hv
  obtain ⟨d, hd, -⟩ := id hr
  have hp := (F.splice.piece n).bulk_at p d (Or.inl hd)
  rcases n with _ | n
  · exact absurd hp (by simp [BandFill.splice, BandFill.newMarks])
  replace hp : p ∈ F.marks n := hp
  rw [hF.marks_eq n] at hp
  split_ifs at hp with h0
  swap
  · exact hp.elim
  obtain rfl : p = _ := hp
  refine Or.inl ?_
  have hx : CapPiece.fieldMap (CircleColumn.columnLevel above s₀ s).1 ∈ CapPiece.box :=
    CircleColumn.fieldMap_columnLevel_mem_box above hs₀ hs
  have hu : (CircleColumn.columnLevel above s₀ s).2 ∈ Icc (-1 : ℝ) 1 := by
    have h1 : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    have h2 := sq_nonneg (1 - s)
    show side above * (1 - s) ^ 2 ∈ Icc (-1 : ℝ) 1
    refine ⟨?_, ?_⟩ <;> cases above <;> simp only [side, Bool.false_eq_true, if_false, if_true] <;>
      linarith
  have hpos : e' z = CircleColumn.levelPlace D'.height
      ((Y.narrow hf B.width_pos hw).capFrame l (eF n).1 ∘ CapPiece.fieldMap)
      (CircleColumn.columnLevel above s₀ s) :=
    hz.trans (congrFun (hcol n h0 above r hr) s)
  have hg := CircleColumn.foldGlue_levelPlace (Y := Y.narrow hf B.width_pos hw) (D' := D')
    (S := Sg) (hf.narrow B.width_pos hw) he hτ hl hl' hx hu hpos
  refine hg ▸ newTube_mem_tubeBall_iff.2 ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  generalize (eF n).1 = b
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have ha : ∀ {t c : ℝ}, |t| ≤ c → |l / 16 * t| ≤ c / 512 := fun {t c} h => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < l / 16)]
    calc l / 16 * |t| ≤ 1 / 32 / 16 * c := by gcongr
      _ = c / 512 := by ring
  set v := CapPiece.fieldMap (CircleColumn.columnLevel above s₀ s).1 with hv
  simp only [CircleColumn.fieldTubeCoord, windowPlace, ← hv, Prod.fst_add, Prod.snd_add, add_zero,
    sub_zero, neg_mul, abs_neg, CircleFold.abs_side_mul']
  linarith [ha (abs_le.2 ⟨h1.le, h2.le⟩), ha (c := 8) (abs_le.2 ⟨by linarith, h4.le⟩)]

/-- **The family of one band layout over finitely many cuts.**  The networks and the fillings
have the properties which the figures in the tube and outside it take as hypotheses. -/
theorem BandLayout.exists_circleFamily {J : Type} [Finite J] {i j i' j' : J → C}
    {φ : ∀ m, bulkFields k A (i m) (j m)} {φ' : ∀ m, bulkFields k A (i' m) (j' m)}
    (Y : ∀ m, CircleCut X f ε (i m) (j m) (i' m) (j' m) (φ m) (φ' m))
    (B : BandLayout hf D) {θ : 𝟭 C ≅ 𝟭 C} {e₁ : ∀ m, i m ≅ (i' m)ᘁ}
    {e₂ : ∀ m, j m ≅ (j' m)ᘁ} {D' : ∀ m, Double (Y m).sheet}
    {P : ∀ m, ArcPairs (D' m).surface}
    {glue : ∀ m, (D' m).surface.surface.carrier → D.surface.surface.carrier}
    (hH : ∀ m, (Y m).IsFoldedData θ (e₁ m) (e₂ m) D (D' m) (P m) (glue m))
    (hP : ∀ m, ((Y m).sheetPart hf).toSheetPatch.Matches D (D' m))
    {l s₀ : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {K : Set X.carrier} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X.carrier) :
    ∃ (g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ)
      (ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
      (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
      (hc : range B.collar.map ⊆ B.outsidePart.toPart.source)
      (F : BandFill B B.outsidePart hc) (T : F.splice.NewDrawing D) (eF : F.Inner ≃ Fin 4)
      (hc' : ∀ m, range B.collar.map ⊆ (B.cutPart (Y m)).toPart.source)
      (F' : ∀ m, BandFill B (B.cutPart (Y m)) (hc' m))
      (T' : ∀ m, (F' m).splice.NewDrawing (D' m)) (eF' : ∀ m, (F' m).Inner ≃ Bool × Fin 4),
      F.IsRing l eF ∧ (∀ n r, ∀ s ∈ Icc (0 : ℝ) 1, (T.curve n r s).2 = 0) ∧
      (∀ m, (F' m).IsCap l (eF' m) ∧
        (∀ c, (T' m).chart ((Y m).bulkEquiv (Sum.inr c)) =
          (Y m).capFrame l c ∘ CapPiece.fieldMap) ∧
        ∀ n, (eF' m n).2 = 0 → ∀ above r₀,
          ((F' m).piece n).part.IsVertical
              ((Y m).bulkEquiv (Sum.inr (eF' m n).1)) above r₀ →
            (T' m).curve (some n) r₀ = CircleColumn.columnLift (D' m).height
              ((Y m).capFrame l (eF' m n).1 ∘ CapPiece.fieldMap) above s₀ ∧
            (T' m).framing (some n) r₀ = CircleColumn.columnLiftFraming (D' m).height
              ((Y m).capFrame l (eF' m n).1 ∘ CapPiece.fieldMap) l above s₀) ∧
      let N := F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart
        B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T
      let N' := fun m => (F' m).splice.splicedNetwork
        (((Y m).sheetPart hf).matches_restrict _ _ _ _ (hP m)) B.chart_apart
        B.isFieldChart (B.chart_mapsTo_cutPart (Y m)) (fun s _ => h s) (T' m)
      N.IsFRS D ∧ (∀ m, (N' m).IsFRS (D' m)) ∧
      ∃ (M : DecoratedCobordism DecoratedSurface.empty D.surface)
        (e : M.toBordismB.carrier → X.carrier × ℝ)
        (M' : ∀ m, DecoratedCobordism DecoratedSurface.empty (D' m).surface)
        (e' : ∀ m, (M' m).toBordismB.carrier → (Y m).sheet.carrier × ℝ) (ρ δ : ℝ),
        (M.weight = 0 ∧ D.IsConnectingManifold M.toBordismB e ∧ HasFigureOf M e N ∧
          (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = N.couponFigure) ∧
        IsAdaptedTo D M.toBordismB e B.collar ρ δ ∧
        (∀ σ ∈ Icc 0 δ, ∀ z, (D.incl z).1 ∈ K →
          e (M.toBordismB.outCollar (halfLineMk σ, z)) =
            ((D.incl z).1, (1 - σ) * (D.incl z).2)) ∧
        ∀ m, ((M' m).weight = 0 ∧ (D' m).IsConnectingManifold (M' m).toBordismB (e' m) ∧
          HasFigureOf (M' m) (e' m) (N' m) ∧
          (fun w => (e' m ∘ w.1, w.2)) '' (M' m).graph.figure.2 = (N' m).couponFigure) ∧
        IsAdaptedTo (D' m) (M' m).toBordismB (e' m)
          ((B.cutPart (Y m)).mapCollar B.collar (hc' m)) ρ δ ∧
        (∀ σ ∈ Icc 0 δ, ∀ y,
          ((∃ b, ∃ p ∈ hemisphere b, ((D' m).incl y).1 = (Y m).cap b p) ∨
            ∃ x ∈ K, x ∉ f '' equator ∧ ((D' m).incl y).1 = (Y m).rest x) →
          e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
            (((D' m).incl y).1, (1 - σ) * ((D' m).incl y).2)) ∧
        ∀ σ ∈ Icc 0 δ, ∀ y z, (D.incl z).1 ∉ f '' equator →
          ((D' m).incl y).1 = (Y m).rest (D.incl z).1 → ((D' m).incl y).2 = (D.incl z).2 →
          (e (M.toBordismB.outCollar (halfLineMk σ, z))).1 ∉ f '' equator ∧
            e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
              ((Y m).rest (e (M.toBordismB.outCollar (halfLineMk σ, z))).1,
                (e (M.toBordismB.outCollar (halfLineMk σ, z))).2) := by
  obtain ⟨g, ν, h⟩ := B.exists_drawing
  obtain ⟨hc, F, T, eF, hF⟩ := B.exists_ringNewDrawing hl hl'
  choose hc' F' T₀ eF' hF' hchart using fun m => B.exists_capNewDrawing (Y m) (D' m) hl hl'
  choose T' hT hO hcol using fun m => CircleColumn.exists_columnDrawing (hH m) (F' m) (T₀ m)
    (eF' m) hl hl' hs₀ (hchart m) (hF' m).marks_eq (hF' m).core_vertical
  exact ⟨g, ν, h, hc, F, T, eF, hc', F', T', eF', hF, fun n r s _ => hF.curve_snd T n r s,
    fun m => ⟨hF' m, fun c => (hT m).symm ▸ hchart m c, hcol m⟩,
    exists_networks_family Y B hP F.splice T (fun m => (F' m).splice) T' h hK hKi⟩

end DefectTQFT.FRS

end
