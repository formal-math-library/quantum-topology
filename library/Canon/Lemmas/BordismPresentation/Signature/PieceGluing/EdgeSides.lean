/-
The sides of a rim patch over the edges of a cylinder.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.EdgeCharts
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimShift
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# Sides of a rim patch from edge charts

An end chart gives a product side over the interior of the end and, with a bicollar of the
boundary of the end, a turned side at the corner; a side chart gives a product side over the side
of the piece.  The three agree near the corner.

## Main definitions

* `BordismPresentation.Signature.endPart`, `cornerPart`: the maps into the piece.

## Main results

* `IsEndChart.isRimSide_edge`, `IsEndChart.isRimSide_corner`, `IsSideChart.isRimSide`.
* `eventually_cornerSide_end`, `eventually_cornerSide_side`: the agreements.
-/

open Set Function Filter Topology
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {C : Type} [TopologicalSpace C] [ChartedSpace H C]
  {F : Type} [TopologicalSpace F] [ChartedSpace H F]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {S : Type} [TopologicalSpace S] [ChartedSpace H₁ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace H₁ T]
  {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {Y : Type} [TopologicalSpace Y] [ChartedSpace H₀ Y]
  {EZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type} [TopologicalSpace HZ]
  {K : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {P SX : Type} {β : C → P}

/-- The points of the piece at height `w` over the end. -/
def endPart (ce : EuclideanHalfSpace 1 × T → F) (e : Z → T) (r : ℝ × Z) : F :=
  ce (halfLineMk r.1, e r.2)

/-- The points of the piece near the corner, in the corner coordinates. -/
def cornerPart (ce : EuclideanHalfSpace 1 × T → F) (co : EuclideanHalfSpace 1 × Y → T)
    (r : ℝ × (ℝ × Y)) : F :=
  ce (halfLineMk r.1, co (halfLineMk r.2.1, r.2.2))

/-- A point where a map is a local diffeomorphism from a manifold without boundary is interior. -/
theorem notMem_boundary_of_isLocalDiffeomorphAt [IsManifold I ∞ F] {M : Type} [TopologicalSpace M]
    [ChartedSpace HZ M] [IsManifold K ∞ M] {f : ℝ × M → F} {p : ℝ × M}
    (hp : K.IsInteriorPoint p.2) (h : IsLocalDiffeomorphAt (𝓘(ℝ).prod K) I ∞ f p) :
    f p ∉ I.boundary F := fun hb =>
  (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    ((h.isInteriorPoint_iff (by simp)).1
      (by
        show p ∈ (𝓘(ℝ).prod K).interior (ℝ × M)
        rw [ModelWithCorners.interior_prod]
        exact ⟨BoundarylessManifold.isInteriorPoint, hp⟩))

variable {δ : ℝ} {σ : ℝ × S → C} {ι : F → C} {ce : EuclideanHalfSpace 1 × T → F} {κ : T → S}
  {fill : EuclideanHalfSpace 1 × S → C} {ib : SX → S} {bord : EuclideanHalfSpace 1 × SX → C}

/-- **The side over the interior of an end.** -/
theorem IsEndChart.isRimSide_edge [IsManifold I ∞ F] [IsManifold K ∞ Z]
    (h : IsEndChart I I₁ δ σ ι ce κ fill ib bord)
    (hce : IsLocalDiffeomorph ((𝓡∂ 1).prod I₁) I ∞ ce) {e : Z → T}
    (he : ∀ z, IsLocalDiffeomorphAt K I₁ ∞ e z) (hi : ∀ z : Z, K.IsInteriorPoint z)
    (hκ : ∀ z, IsLocalDiffeomorphAt I₁ I₁ ∞ κ (e z)) {χ : ℝ × Z → P}
    (hfree : ∀ w z, w ≤ 0 → -δ < w → β (fill (halfLineMk (-w), κ (e z))) = χ (w, z))
    (hbd : ∀ a, ce (halfLineMk 0, a) ∈ I.boundary F) :
    IsRimSide (J := I) K (univ ×ˢ {p : ℝ × Z | |p.1| < δ}) ι β χ
      (fun p => (p.1, σ (p.2.1, κ (e p.2.2)))) (endPart ce e) := by
  have hq : ∀ p : ℝ × Z, 0 < p.1 → IsLocalDiffeomorphAt (𝓘(ℝ).prod K) I ∞ (endPart ce e) p :=
    fun p hp => by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.1)
          (he p.2)).comp _ _ (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := I₁) (a := 0)
            (p := (p.1, e p.2)) (by simpa using hp))).comp _ _ (g := ce) (hce _))
        (Eventually.of_forall fun r => ?_)
      show ce (halfLineMk (0 + r.1), e r.2) = ce (halfLineMk r.1, e r.2)
      rw [zero_add]
  refine IsRimSide.of_product (ψ := fun r => σ (r.1, κ (e r.2)))
    (isOpen_lt continuous_fst.abs continuous_const)
    (fun z => (show |(0 : ℝ)| < δ by simpa using h.pos)) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp h0 => ?_) (fun p hp h0 => ?_)
    (fun p _ h0 => ⟨notMem_boundary_of_isLocalDiffeomorphAt (hi p.2) (hq p h0), hq p h0⟩)
    (fun z => hbd _)
  · exact (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      ((he p.2).comp _ _ (hκ p.2))).comp _ _ (g := σ) (h.isLocalDiffeomorphAt _ hp)
  · replace hp : |p.1| < δ := hp
    exact ⟨fun hm => (h.mem (p.1, κ (e p.2)) hp hm).1, fun h0 =>
      ⟨_, (h.piece_eq _ _ h0 ((le_abs_self _).trans_lt hp)).symm⟩⟩
  · exact h.piece_eq _ _ h0 ((le_abs_self _).trans_lt hp)
  · rw [h.fill_eq _ _ h0]
    exact hfree _ _ h0 (neg_lt.1 ((neg_le_abs _).trans_lt hp))

variable {b : ℝ × Y → S} {co : EuclideanHalfSpace 1 × Y → T}
  {oc : EuclideanHalfSpace 1 × Y → SX} {e : Z → ℝ × Y}

/-- Points near a corner have small coordinates. -/
theorem abs_lt_of_norm_mk {a b δ : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ < δ) : |a| < δ ∧ |b| < δ :=
  ⟨(Complex.abs_re_le_norm ⟨a, b⟩).trans_lt h, (Complex.abs_im_le_norm ⟨a, b⟩).trans_lt h⟩

/-- **The side at the corner of an end.** -/
theorem IsEndChart.isRimSide_corner [IsManifold I ∞ F] [IsManifold I₀ ∞ Y]
    [BoundarylessManifold I₀ Y] (h : IsEndChart I I₁ δ σ ι ce κ fill ib bord)
    (hb : IsEdgeBicollar I₁ I₀ δ b κ co ib oc)
    (hce : IsLocalDiffeomorph ((𝓡∂ 1).prod I₁) I ∞ ce)
    (hco : IsLocalDiffeomorph ((𝓡∂ 1).prod I₀) I₁ ∞ co)
    (he : IsLocalDiffeomorph K (𝓘(ℝ).prod I₀) ∞ e) (hδ : ∀ z, |(e z).1| < δ)
    {χ : ℝ × Z → P}
    (hbord : ∀ w z, w ≤ 0 → -δ < w → 0 ≤ (e z).1 →
      β (bord (halfLineMk (e z).1, oc (halfLineMk (-w), (e z).2))) = χ (w, z))
    (hfill : ∀ w z, w ≤ 0 → -δ < w → (e z).1 ≤ 0 →
      β (fill (halfLineMk (cornerUnfold (-w, -(e z).1)).2,
        b (-(cornerUnfold (-w, -(e z).1)).1, (e z).2))) = χ (w, z))
    (hbd : ∀ r : ℝ × (ℝ × Y), r.1 = 0 ∨ r.2.1 = 0 → cornerPart ce co r ∈ I.boundary F) :
    IsRimSide (J := I) K (cornerTube δ e) ι β χ
      (cornerSide e fun r => σ (r.1, b r.2))
      (fun r => cornerPart ce co (turnPair (Prod.map id e r))) := by
  have hψ : ∀ r : ℝ × (ℝ × Y), ‖(⟨r.1, r.2.1⟩ : ℂ)‖ < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod I₀)) I ∞ (fun r => σ (r.1, b r.2)) r :=
    fun r hr => (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r.1)
      (hb.isLocalDiffeomorphAt r.2 (abs_lt_of_norm_mk hr).2)).comp _ _ (g := σ)
      (h.isLocalDiffeomorphAt _ (abs_lt_of_norm_mk hr).1)
  refine IsRimSide.of_corner he hδ hψ (fun r hr hm => ?_) (fun r hr h1 h2 => ?_)
    (fun r hr h1 h2 => ?_) hbd (fun w z hw hd => ?_)
  · obtain ⟨h1, hr2⟩ := h.mem _ (abs_lt_of_norm_mk hr).1 hm
    exact ⟨h1, hb.mem _ (abs_lt_of_norm_mk hr).2 hr2⟩
  · show σ (r.1, b r.2) = _
    rw [show r.2 = (r.2.1, r.2.2) from rfl, hb.piece_eq _ _ h2]
    exact h.piece_eq _ _ h1 ((le_abs_self _).trans_lt (abs_lt_of_norm_mk hr).1)
  · have hq : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod I₀)) I ∞ (cornerPart ce co) r := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r.1)
          ((Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := I₀) (a := 0) (p := r.2)
            (by simpa using h2)).comp _ _ (g := co) (hco _))).comp _ _
          (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := I₁) (a := 0)
            (p := (r.1, co (halfLineMk (0 + r.2.1), r.2.2))) (by simpa using h1))).comp _ _
          (g := ce) (hce _))
        (Eventually.of_forall fun s => ?_)
      show ce (halfLineMk (0 + s.1), co (halfLineMk (0 + s.2.1), s.2.2)) = _
      simp only [zero_add]
      rfl
    exact ⟨notMem_boundary_of_isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint hq, hq⟩
  · obtain ⟨hu, hwd⟩ := abs_lt_of_norm_mk hd
    have hwd' : -δ < w := neg_lt.1 ((neg_le_abs _).trans_lt hwd)
    rcases le_total 0 (e z).1 with h0 | h0
    · show β (σ ((cornerTurn ⟨(e z).1, w⟩).re, b ((cornerTurn ⟨(e z).1, w⟩).im, (e z).2))) = _
      rw [cornerTurn_of_re_nonneg (z := ⟨(e z).1, w⟩) h0 hw]
      show β (σ ((e z).1, b (w, (e z).2))) = _
      rw [hb.bord_eq _ _ hw, h.bord_eq _ _ h0 ((le_abs_self _).trans_lt hu)]
      exact hbord w z hw hwd' h0
    · show β (σ ((cornerTurn ⟨(e z).1, w⟩).re, b ((cornerTurn ⟨(e z).1, w⟩).im, (e z).2))) = _
      rw [cornerTurn_of_re_nonpos (z := ⟨(e z).1, w⟩) h0 hw]
      have hd0 := cornerUnfold_snd_nonneg (w := (-w, -(e z).1)) (by linarith) (by linarith)
      show β (σ (-(cornerUnfold (-w, -(e z).1)).2,
        b (-(cornerUnfold (-w, -(e z).1)).1, (e z).2))) = _
      rw [h.fill_eq _ _ (neg_nonpos.2 hd0), neg_neg]
      exact hfill w z hw hwd' h0

variable {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {W : Type} [TopologicalSpace W] [ChartedSpace H₂ W]
  {G : Set W} {ε : ℝ} {τ : ℝ × W → C} {sc : EuclideanHalfSpace 1 × W → F}
  {bordS : EuclideanHalfSpace 1 × W → C}

/-- **The side over the side of a piece.** -/
theorem IsSideChart.isRimSide [IsManifold I ∞ F] [IsManifold I₂ ∞ W]
    (h : IsSideChart I I₂ G ε τ ι sc bordS) (hsc : IsLocalDiffeomorph ((𝓡∂ 1).prod I₂) I ∞ sc)
    {U : TopologicalSpace.Opens W} (hUG : ∀ c ∈ U, c ∈ G ∧ I₂.IsInteriorPoint c)
    {χ : ℝ × U → P} (hfree : ∀ (w : ℝ) (c : U), w ≤ 0 → -ε < w →
      β (bordS (halfLineMk (-w), (c : W))) = χ (w, c))
    (hbd : ∀ c : U, sc (halfLineMk 0, (c : W)) ∈ I.boundary F) :
    ∃ D : Set (EuclideanHalfSpace 1 × (ℝ × U)),
      IsRimSide (J := I) I₂ D ι β χ (fun p => (p.1, τ (p.2.1, (p.2.2 : W))))
        (endPart sc Subtype.val) := by
  set ψ : ℝ × U → C := fun r => τ (r.1, (r.2 : W))
  have hv : ∀ c : U, IsLocalDiffeomorphAt I₂ I₂ ∞ (Subtype.val : U → W) c :=
    FactorizationHomology.isLocalDiffeomorph_opens_val U
  set O : Set (ℝ × U) := {r | |r.1| < ε} ∩
    {r | IsLocalDiffeomorphAt (𝓘(ℝ).prod I₂) I ∞ ψ r} with hO
  have hOo : IsOpen O := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_iff_mem_nhds.2 fun r ⟨Φ, hr, he⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hr) fun r' hr' => ⟨Φ, hr', he⟩)
  have h0 : ∀ c, ((0 : ℝ), c) ∈ O := fun c => ⟨(show |(0 : ℝ)| < ε by simpa using h.pos),
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0) (hv c)).comp
      _ _ (g := τ) (h.isLocalDiffeomorphAt _ (hUG _ c.2).1)⟩
  have hq : ∀ p : ℝ × U, 0 < p.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod I₂) I ∞ (endPart sc Subtype.val) p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.1)
        (hv p.2)).comp _ _ (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := I₂) (a := 0)
          (p := (p.1, (p.2 : W))) (by simpa using hp))).comp _ _ (g := sc) (hsc _))
      (Eventually.of_forall fun r => ?_)
    show sc (halfLineMk (0 + r.1), (r.2 : W)) = sc (halfLineMk r.1, (r.2 : W))
    rw [zero_add]
  refine ⟨univ ×ˢ O, IsRimSide.of_product hOo h0 (fun p hp => hp.2) (fun p hp => ?_)
    (fun p _ hp0 => h.piece_eq _ _ hp0) (fun p hp hp0 => ?_) (fun p _ hp0 => ⟨?_, hq p hp0⟩)
    (fun c => hbd c)⟩
  · refine ⟨fun hm => ?_, fun hp0 => ⟨_, (h.piece_eq _ _ hp0).symm⟩⟩
    by_contra hn
    exact h.notMem _ _ (not_le.1 hn) (neg_lt.1 ((neg_le_abs _).trans_lt hp.1)) hm
  · show β (τ (p.1, (p.2 : W))) = _
    have hlt : -ε < p.1 := neg_lt.1 ((neg_le_abs _).trans_lt hp.1)
    rw [h.bord_eq _ _ hp0 hlt]
    exact hfree _ _ hp0 hlt
  · exact notMem_boundary_of_isLocalDiffeomorphAt
      (((hv p.2).isInteriorPoint_iff (by simp)).2 (hUG _ p.2.2).2) (hq p hp0)

omit [TopologicalSpace C] in
/-- Near a point at the side of a corner the twist is linear. -/
theorem eventually_cornerSide_cone {ψ : ℝ × (ℝ × Y) → C} (hec : Continuous e) {z : Z}
    (hz : (e z).1 ≠ 0) :
    ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      cornerSide e ψ p = (p.1, ψ (if 0 ≤ (e p.2.2).1 then ((e p.2.2).1, (p.2.1, (e p.2.2).2))
        else (p.2.1, (-(e p.2.2).1, (e p.2.2).2)))) := by
  have hu : Continuous fun p : EuclideanHalfSpace 1 × (ℝ × Z) => (e p.2.2).1 :=
    (hec.comp continuous_snd.snd).fst
  filter_upwards [(isOpen_lt (continuous_snd.fst.abs.const_mul 4) hu.abs).eventually_mem
      (show 4 * |(0 : ℝ)| < |(e z).1| by simpa using abs_pos.2 hz),
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) hu.abs).eventually_mem
      (show halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) < |(e z).1| by
        simpa using abs_pos.2 hz)] with p h1 h2
  show (p.1, ψ ((fun v : ℂ => (v.re, (v.im, (e p.2.2).2)))
    (twistPlane (halfLineCoord p.1) ⟨(e p.2.2).1, p.2.1⟩))) = _
  rw [twistPlane_linear (by
    rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact (le_of_lt h2).trans (Complex.abs_re_le_norm ⟨(e p.2.2).1, p.2.1⟩)) (le_of_lt h1)]
  split_ifs <;> rfl

omit [TopologicalSpace C] [TopologicalSpace T] [ChartedSpace H₁ T] in
/-- **At a corner, towards the end**, the turned side is the side over the end. -/
theorem eventually_cornerSide_end (hb : IsEdgeBicollar I₁ I₀ δ b κ co ib oc) (hec : Continuous e)
    {z : Z} (hz : (e z).1 < 0) :
    ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      cornerSide e (fun r => σ (r.1, b r.2)) p =
        (p.1, σ (p.2.1, κ (co (halfLineMk (-(e p.2.2).1), (e p.2.2).2)))) := by
  filter_upwards [eventually_cornerSide_cone (ψ := fun r => σ (r.1, b r.2)) hec hz.ne,
    (isOpen_lt (hec.comp continuous_snd.snd).fst continuous_const).eventually_mem
      (show (e z).1 < 0 from hz)] with p hp hp0
  rw [hp, if_neg (not_le.2 (show (e p.2.2).1 < 0 from hp0))]
  exact congrArg (fun x => (p.1, σ (p.2.1, x)))
    (hb.piece_eq _ _ (neg_nonneg.2 (le_of_lt hp0)))

omit [TopologicalSpace F] [ChartedSpace H F] [TopologicalSpace T] [ChartedSpace H₁ T] in
/-- **At a corner, towards the side**, the turned side is the side over the side, when the two
collars of the piece and the two of the bordism agree there. -/
theorem eventually_cornerSide_side (h : IsEndChart I I₁ δ σ ι ce κ fill ib bord)
    (hb : IsEdgeBicollar I₁ I₀ δ b κ co ib oc) (hs : IsSideChart I I₂ G ε τ ι sc bordS)
    {cy : EuclideanHalfSpace 1 × Y → W} {η : ℝ} (hη : 0 < η)
    (hpc : ∀ u w y, ce (u, co (w, y)) = sc (w, cy (u, y)))
    (hbc : ∀ u v y, halfLineCoord u < η → halfLineCoord v < η →
      bord (u, oc (v, y)) = bordS (v, cy (u, y)))
    (hec : Continuous e) {z : Z} (hz : 0 < (e z).1) (hzδ : (e z).1 < δ) (hzη : (e z).1 < η) :
    ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      cornerSide e (fun r => σ (r.1, b r.2)) p =
        (p.1, τ (p.2.1, cy (halfLineMk (e p.2.2).1, (e p.2.2).2))) := by
  have hu : Continuous fun p : EuclideanHalfSpace 1 × (ℝ × Z) => (e p.2.2).1 :=
    (hec.comp continuous_snd.snd).fst
  have hw : Continuous fun p : EuclideanHalfSpace 1 × (ℝ × Z) => |p.2.1| := continuous_snd.fst.abs
  filter_upwards [eventually_cornerSide_cone (ψ := fun r => σ (r.1, b r.2)) hec hz.ne',
    (isOpen_lt continuous_const hu).eventually_mem (show 0 < (e z).1 from hz),
    (isOpen_lt hu continuous_const).eventually_mem (show (e z).1 < δ from hzδ),
    (isOpen_lt hu continuous_const).eventually_mem (show (e z).1 < η from hzη),
    (isOpen_lt hw continuous_const).eventually_mem (show |(0 : ℝ)| < min ε η by
      rw [abs_zero]; exact lt_min hs.pos hη)] with p hp hp0 hpδ hpη hpw
  rw [hp, if_pos (le_of_lt (show 0 < (e p.2.2).1 from hp0))]
  have hp0' : 0 ≤ (e p.2.2).1 := le_of_lt hp0
  refine congrArg (Prod.mk p.1) ?_
  show σ ((e p.2.2).1, b (p.2.1, (e p.2.2).2)) = _
  rcases le_total 0 p.2.1 with hw0 | hw0
  · rw [hb.piece_eq _ _ hw0, h.piece_eq _ _ hp0' hpδ, hs.piece_eq _ _ hw0, hpc]
  · rw [hb.bord_eq _ _ hw0, h.bord_eq _ _ hp0' hpδ,
      hs.bord_eq _ _ hw0 (neg_lt.1 ((neg_le_abs _).trans_lt (hpw.trans_le (min_le_left _ _))))]
    refine hbc _ _ _ ((halfLineCoord_mk_of_nonneg hp0').trans_lt hpη) ?_
    exact (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hw0)).trans_lt
      ((neg_le_abs _).trans_lt (hpw.trans_le (min_le_right _ _)))

end BordismPresentation.Signature

end
