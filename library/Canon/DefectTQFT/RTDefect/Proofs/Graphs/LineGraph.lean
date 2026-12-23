/-
The segments of the lines over the marks as a graph in the complement of a region.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.LineEnds
import Canon.Lemmas.Bordism.GluingMaps

/-!
# The segments of the lines as a graph

When a bordism is cut so that the lines over the marks of the incoming end cross the second piece
between two depths, those of the outgoing end from a depth to the end, and the marked points of
the middle continue these lines, the segments form a ribbon graph of the second piece without
coupons.

## Main results

* `FieldTheoryResults.RTDefect.exists_lineGraph`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open RibbonGraphB (level outward)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  (P : CircleModel θ S) (P' : CircleModel θ S') (V : BordismB S.surface S'.surface)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The points of the lines at positive depth are interior. -/
theorem endLine_mem_interior (b : Fin P.count ⊕ Fin P'.count) {v : ℝ} (hv : 0 < v) :
    endLine P P' V b v ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
  rw [← compl_compl ((𝓡∂ (2 + 1)).interior V.carrier), ModelWithCorners.compl_interior,
    mem_compl_iff, V.boundary_eq]
  have hv' : ∀ {X : Type} (q : EuclideanHalfSpace 1 × X) (x : X),
      q.1.1 0 = 0 → ((halfLineMk v, x) : EuclideanHalfSpace 1 × X) ≠ q := by
    rintro X _ x hq rfl
    exact hv.ne' ((halfLineCoord_mk_of_nonneg hv.le).symm.trans hq)
  rcases b with i | i <;> rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · exact hv' q _ hq (V.injective_inCollar e).symm
  · exact V.inCollar_ne_outCollar _ _ e.symm
  · exact V.inCollar_ne_outCollar _ _ e
  · exact hv' q _ hq (V.injective_outCollar e).symm

variable {P P' V}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- At an end a line goes on from the mark: the outgoing collar carries the mark along it. -/
theorem tangentMap_outCollar_mark (i : Fin P'.count) (u : ℝ) :
    tangentMap (𝓡 2) (𝓡∂ (2 + 1)) (fun y => V.outCollar (halfLineMk u, y))
        ⟨(P'.mark false i).pt, (P'.mark false i).vec⟩ =
      ⟨endLine P P' V (.inr i) u, endFrame P P' V (.inr i) u⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact (mfderiv_comp_apply (g := fun y => V.outCollar (halfLineMk u, y)) (f := P'.annulus i)
    ((1 : Circle), (0 : ℝ))
    ((V.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    ((P'.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
    ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A line end carries its mark along the line. -/
theorem IsLineEnd.tangentMap_eq {L : BordismB.ClosedOrientedManifold 2}
    {β : ℝ × L.carrier → V.carrier} {δ : ℝ} {p : MarkedPoint C L}
    {b : Fin P.count ⊕ Fin P'.count} {d κ : ℝ} (h : IsLineEnd P P' V β δ p b d κ) :
    ∃ r > (0 : ℝ), ∃ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 δ,
      tangentMap (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (u, y)) ⟨p.pt, p.vec⟩ =
        ⟨endLine P P' V b (d + κ * u), (r * (1 + l * u)) • endFrame P P' V b (d + κ * u)⟩ := by
  obtain ⟨r, hr, l, hl, hf⟩ := h.frame
  exact ⟨r, hr, l, hl, fun u hu => Bundle.TotalSpace.ext (h.line u hu) (heq_of_eq (hf u hu))⟩

/-- The positive function with the values `r e * (1 + l e * |s - level e|)` near the two ends. -/
theorem exists_endBlend {r l : Bool → ℝ} (hr : ∀ e, 0 < r e) (hl : ∀ e, 0 ≤ l e) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < φ s) ∧
      ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < 1 / 3 →
        φ s = r e * (1 + l e * |s - level e|) := by
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun s => (1 - ψ s) * (r false * (1 + l false * s)) +
    ψ s * (r true * (1 + l true * (1 - s))), ((contDiff_const.sub hψ).mul (by fun_prop)).add
      (hψ.mul (by fun_prop)), fun s hs => ?_, fun e s hs he => ?_⟩
  · have h0 := Real.smoothTransition.nonneg (3 * s - 1)
    have h1 := Real.smoothTransition.le_one (3 * s - 1)
    have ha : 0 < r false * (1 + l false * s) :=
      mul_pos (hr _) (by nlinarith [hl false, hs.1])
    have hb : 0 < r true * (1 + l true * (1 - s)) :=
      mul_pos (hr _) (by nlinarith [hl true, hs.2])
    rcases h0.eq_or_lt with h | h
    · simp only [ψ, ← h, sub_zero, one_mul, zero_mul, add_zero]
      exact ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) ha.le) (mul_pos h hb)
  · rw [abs_lt] at he
    cases e
    · have h : ψ s = 0 := Real.smoothTransition.zero_of_nonpos
        (by simp [level] at he; linarith)
      simp [h, level, abs_of_nonneg hs.1]
    · have h : ψ s = 1 := Real.smoothTransition.one_of_one_le
        (by simp [level] at he; linarith)
      simp [h, level, abs_of_nonpos (sub_nonpos.2 hs.2)]

variable (P P') in
/-- The depth at which the segment over a circle starts. -/
def segStart (η ε : ℝ) : Fin P.count ⊕ Fin P'.count → ℝ :=
  Sum.elim (fun _ => η) fun _ => ε

variable (P P') in
/-- The depth at which the segment over a circle stops. -/
def segStop (ε : ℝ) : Fin P.count ⊕ Fin P'.count → ℝ :=
  Sum.elim (fun _ => ε) fun _ => 0

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The segments as a graph.**  The segments of the lines over the marks form a graph without
coupons in the second piece of a gluing whose middle carries their ends. -/
theorem exists_lineGraph {L : DecoratedSurface C} {E : BordismB S.surface L.surface}
    {W : BordismB L.surface S'.surface} {j : E.carrier → V.carrier} {j₂ : W.carrier → V.carrier}
    (hg : BordismB.IsGluing E W V j j₂) {β : ℝ × L.surface.carrier → V.carrier} {δ : ℝ}
    (hδ : 0 < δ) (hin : ∃ e : ℝ, 0 < e ∧ ∀ p : EuclideanHalfSpace 1 × L.surface.carrier,
      p.1.1 0 < e → j₂ (W.inCollar p) = β (p.1.1 0, p.2))
    {η ε : ℝ} (hη : 0 < η) (hηε : η < ε) (col : Fin P.count ⊕ Fin P'.count → C)
    (hcol : ∀ i, col (.inr i) = (P'.algebra i).obj)
    {ρ : Fin P.count ⊕ Fin P'.count → ℝ} (hρ : ∀ b, 0 < ρ b)
    (hlev : ∀ i, ∃ p ∈ L.marks, IsLineEnd P P' V β δ p (.inl i) η 1 ∧ p.positive = true ∧
      p.colour = col (.inl i))
    (hport : ∀ b, ∃ p ∈ L.marks, IsLineEnd P P' V β δ p b ε (-ρ b) ∧ p.positive = false ∧
      p.colour = col b)
    (hcov : ∀ p ∈ L.marks, (∃ i, β (0, p.pt) = endLine P P' V (.inl i) η) ∨
      ∃ b, β (0, p.pt) = endLine P P' V b ε)
    (hseg : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1,
      endLine P P' V b (segStart P P' η ε b + s * (segStop P P' ε b - segStart P P' η ε b)) ∈
        range j₂)
    (hoff : ∀ b, ∀ s ∈ Ioo (0 : ℝ) 1,
      endLine P P' V b (segStart P P' η ε b + s * (segStop P P' ε b - segStart P P' η ε b)) ∉
        range j)
    (hdisj : ∀ b b', ∀ v ∈ Icc 0 ε, ∀ v' ∈ Icc 0 ε,
      endLine P P' V b v = endLine P P' V b' v' → b = b' ∧ v = v') :
    ∃ T : CobordismGraph (S := L) (S' := P'.marked false) W,
      (T.figure.map j₂).2 = ∅ ∧ (T.figure.map j₂).1 =
        (⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V (.inl i)) (endFrame P P' V (.inl i))
          (col (.inl i)) (Ioo η ε)) ∪
        ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V (.inr i)) (endFrame P P' V (.inr i))
          (col (.inr i)) (Ioo 0 ε) := by
  classical
  set n : ℕ := Fintype.card (Fin P.count ⊕ Fin P'.count)
  let q : (Fin P.count ⊕ Fin P'.count) ≃ Fin n := Fintype.equivFin (Fin P.count ⊕ Fin P'.count)
  set d₀ : (Fin P.count ⊕ Fin P'.count) → ℝ := segStart P P' η ε with hd₀
  set d₁ : (Fin P.count ⊕ Fin P'.count) → ℝ := segStop P P' ε with hd₁
  have hε : 0 < ε := hη.trans hηε
  have hd₀m : ∀ b, d₀ b ∈ Icc 0 ε := by
    rintro (i | i)
    exacts [⟨hη.le, hηε.le⟩, ⟨hε.le, le_rfl⟩]
  have hd₁m : ∀ b, d₁ b ∈ Icc 0 ε := by
    rintro (i | i)
    exacts [⟨hε.le, le_rfl⟩, ⟨le_rfl, hε.le⟩]
  have hne : ∀ b, d₀ b ≠ d₁ b := by
    rintro (i | i)
    exacts [hηε.ne, hε.ne']
  set Γ : (Fin P.count ⊕ Fin P'.count) → ℝ → V.carrier := fun b s => endLine P P' V b (d₀ b + s * (d₁ b - d₀ b))
  have haff : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, d₀ b + s * (d₁ b - d₀ b) ∈ Icc 0 ε := fun b s hs =>
    (convex_Icc 0 ε).add_smul_sub_mem (hd₀m b) (hd₁m b) hs
  have hpos : ∀ b, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < d₀ b + s * (d₁ b - d₀ b) := by
    rintro (i | i) s hs <;> simp [hd₀, hd₁, segStart, segStop] <;>
      nlinarith [hs.1, hs.2, hη, hηε, hε]
  -- the strands in the second piece
  choose w hw using fun (b : (Fin P.count ⊕ Fin P'.count)) (s : Icc (0 : ℝ) 1) => hseg b s.1 s.2
  let σ : (Fin P.count ⊕ Fin P'.count) → ℝ → W.carrier := fun b s => w b (projIcc 0 1 zero_le_one s)
  have hσ : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, j₂ (σ b s) = Γ b s := fun b s hs => by
    show j₂ (w b _) = _
    rw [hw, projIcc_of_mem zero_le_one hs]
  have hsm : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (Γ b) (Icc 0 1) := fun b =>
    contMDiffOn_endLine_affine P P' V b (hd₀m b).1 (hd₁m b).1
  have hj₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ := hg.contMDiff_right
  have hj₂e : IsClosedEmbedding j₂ :=
    hg.continuous_right.isClosedEmbedding hg.injective_right
  have hσc : ∀ b, ContinuousOn (σ b) (Icc 0 1) := fun b =>
    hj₂e.isInducing.continuousOn_iff.2 ((hsm b).continuousOn.congr (hσ b))
  have hσsm : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (σ b) (Icc 0 1) := fun b =>
    contMDiffOn_Icc_of_comp_immersion hj₂ hg.injective_mfderiv_right (hσc b)
      ((hsm b).congr (hσ b))
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ x) := fun x => by
    let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ x
    exact ⟨hg.injective_mfderiv_right x, (LinearMap.injective_iff_surjective
      (f := A.toLinearMap)).1 (hg.injective_mfderiv_right x)⟩
  have htan : Injective (tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂) := by
    rintro ⟨x, v⟩ ⟨y, v'⟩ e
    obtain rfl : x = y := hg.injective_right (congrArg Bundle.TotalSpace.proj e)
    exact congrArg (Bundle.TotalSpace.mk x) ((hbij x).1 (Bundle.TotalSpace.mk_inj.1 e))
  -- the vectors of the ends
  have hin₀ : ∀ y, j₂ (W.inEnd y) = β (0, y) := fun y => by
    obtain ⟨e₀, he₀, h⟩ := hin
    have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
    exact (h (halfLineMk 0, y) (by rw [h0]; exact he₀)).trans (by rw [h0])
  have hkey : ∀ (b : (Fin P.count ⊕ Fin P'.count)) (e : Bool) (m : MarkedPoint C L.surface) (d κ κ' : ℝ), 0 < κ' →
      IsLineEnd P P' V β δ m b d κ →
      (∀ s ∈ Icc (0 : ℝ) 1, d + κ * (κ' * |s - level e|) = d₀ b + s * (d₁ b - d₀ b)) →
      ∃ r > (0 : ℝ), ∃ l ≥ (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < u₀ →
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => W.inCollar (halfLineMk (κ' * |s - level e|), y)) ⟨m.pt, m.vec⟩) =
        ⟨Γ b s, (r * (1 + l * |s - level e|)) • endFrame P P' V b (d₀ b + s * (d₁ b - d₀ b))⟩ := by
    intro b e m d κ κ' hκ' hm haff'
    obtain ⟨r, hr, l, hl, hL⟩ := hm.tangentMap_eq
    obtain ⟨e₀, he₀, hin'⟩ := hin
    refine ⟨r, hr, l * κ', mul_nonneg hl.1 hκ'.le, min δ e₀ / κ', div_pos (lt_min hδ he₀) hκ',
      fun s hs hs' => ?_⟩
    set u : ℝ := κ' * |s - level e| with hu
    have hu0 : 0 ≤ u := mul_nonneg hκ'.le (abs_nonneg _)
    have hu' : u < min δ e₀ := (lt_div_iff₀' hκ').1 hs'
    have hf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => W.inCollar (halfLineMk u, y)) m.pt :=
      (W.isLocalDiffeomorph_inCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    rw [← tangentMap_comp_at _ (hj₂.mdifferentiableAt (by simp)) hf,
      show (j₂ ∘ fun y => W.inCollar (halfLineMk u, y)) = fun y => β (u, y) from funext fun y => by
        have h0 : (halfLineMk u).1 0 = u := halfLineCoord_mk_of_nonneg hu0
        exact (hin' (halfLineMk u, y) (by rw [h0]; exact hu'.trans_le (min_le_right _ _))).trans
          (by rw [h0]),
      hL u ⟨hu0, hu'.le.trans (min_le_left _ _)⟩, hu, haff' s hs, mul_assoc l]
  have hend : ∀ (b : (Fin P.count ⊕ Fin P'.count)) (e : Bool), ∃ r > (0 : ℝ), ∃ l ≥ (0 : ℝ), ∃ u₀ > (0 : ℝ), ∃ κ' > (0 : ℝ),
      (∃ m ∈ L.marks, m.colour = col b ∧ m.positive = ((e == b.isLeft) == false) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < u₀ →
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => W.inCollar (halfLineMk (κ' * |s - level e|), y)) ⟨m.pt, m.vec⟩) =
        ⟨Γ b s, (r * (1 + l * |s - level e|)) • endFrame P P' V b (d₀ b + s * (d₁ b - d₀ b))⟩) ∨
      ∃ m : MarkedPoint C S'.surface, m ∈ (P'.marked false).marks ∧ m.colour = col b ∧ m.positive = ((e == b.isLeft) == true) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < u₀ →
        tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => W.outCollar (halfLineMk (κ' * |s - level e|), y)) ⟨m.pt, m.vec⟩) =
        ⟨Γ b s, (r * (1 + l * |s - level e|)) • endFrame P P' V b (d₀ b + s * (d₁ b - d₀ b))⟩ := by
    intro b e
    rcases b with i | i
    · cases e
      · obtain ⟨m, hm, hl, hp, hc⟩ := hlev i
        obtain ⟨r, hr, l, hl', u₀, hu₀, h⟩ := hkey (.inl i) false m η 1 (ε - η) (sub_pos.2 hηε) hl
          fun s hs => by simp [level, abs_of_nonneg hs.1, hd₀, hd₁, segStart, segStop]; ring
        exact ⟨r, hr, l, hl', u₀, hu₀, _, sub_pos.2 hηε, Or.inl ⟨m, hm, hc, hp, h⟩⟩
      · obtain ⟨m, hm, hl, hp, hc⟩ := hport (.inl i)
        obtain ⟨r, hr, l, hl', u₀, hu₀, h⟩ := hkey (.inl i) true m ε (-ρ (.inl i))
          ((ε - η) / ρ (.inl i)) (div_pos (sub_pos.2 hηε) (hρ _)) hl fun s hs => by
            simp [level, abs_of_nonpos (sub_nonpos.2 hs.2), hd₀, hd₁, segStart, segStop]
            rw [← mul_assoc, mul_div_cancel₀ _ (hρ _).ne']
            ring
        exact ⟨r, hr, l, hl', u₀, hu₀, _, div_pos (sub_pos.2 hηε) (hρ _),
          Or.inl ⟨m, hm, hc, hp, h⟩⟩
    · cases e
      · obtain ⟨m, hm, hl, hp, hc⟩ := hport (.inr i)
        obtain ⟨r, hr, l, hl', u₀, hu₀, h⟩ := hkey (.inr i) false m ε (-ρ (.inr i))
          (ε / ρ (.inr i)) (div_pos hε (hρ _)) hl fun s hs => by
            simp [level, abs_of_nonneg hs.1, hd₀, hd₁, segStart, segStop]
            rw [← mul_assoc, mul_div_cancel₀ _ (hρ _).ne']
            ring
        exact ⟨r, hr, l, hl', u₀, hu₀, _, div_pos hε (hρ _), Or.inl ⟨m, hm, hc, hp, h⟩⟩
      · obtain ⟨e₁, he₁, hout⟩ := hg.2.2.2.2.2.2.2
        refine ⟨1, one_pos, 0, le_rfl, e₁ / ε, div_pos he₁ hε, ε, hε,
          Or.inr ⟨P'.mark false i, mem_range_self i, (hcol i).symm, rfl, fun s hs hs' => ?_⟩⟩
        set u : ℝ := ε * |s - level true| with hu
        have hu0 : 0 ≤ u := mul_nonneg hε.le (abs_nonneg _)
        have hf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => W.outCollar (halfLineMk u, y)) (P'.mark false i).pt :=
          (W.isLocalDiffeomorph_outCollar.contMDiff.comp
            (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
        rw [← tangentMap_comp_at _ (hj₂.mdifferentiableAt (by simp)) hf,
          show (j₂ ∘ fun y => W.outCollar (halfLineMk u, y)) = fun y => V.outCollar (halfLineMk u, y)
            from funext fun y => hout _ (by
              show (halfLineMk u).1 0 < e₁
              rw [show (halfLineMk u).1 0 = u from halfLineCoord_mk_of_nonneg hu0]
              exact (lt_div_iff₀' hε).1 hs')]
        refine (tangentMap_outCollar_mark (P := P) i u).trans ?_
        have : d₀ (.inr i) + s * (d₁ (.inr i) - d₀ (.inr i)) = u := by
          simp [hu, level, abs_of_nonpos (sub_nonpos.2 hs.2), hd₀, hd₁, segStart, segStop]; ring
        simp only [Γ, this, zero_mul, add_zero, one_mul, one_smul]
        exact Bundle.TotalSpace.ext (congrArg (endLine P P' V (.inr i)) this.symm) HEq.rfl
  choose r hr l hl u₀ hu₀ κ' hκ' hmk using hend
  choose φ hφc hφp hφe using fun b => exists_endBlend (r := r b) (l := l b) (hr b) (hl b)
  let fr : ∀ (b : (Fin P.count ⊕ Fin P'.count)) (t : ℝ), TangentSpace (𝓡∂ (2 + 1)) (σ b t) := fun b t =>
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)).toLinearMap
      (hbij _)).symm (φ b t • endFrame P P' V b (d₀ b + t * (d₁ b - d₀ b)))
  have hfr : ∀ b t, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t) (fr b t) :
      EuclideanSpace ℝ (Fin (2 + 1))) = φ b t • endFrame P P' V b (d₀ b + t * (d₁ b - d₀ b)) :=
    fun b t => (LinearEquiv.ofBijective _ (hbij (σ b t))).apply_symm_apply _
  have hfrsm : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun t => (⟨σ b t, fr b t⟩ : TangentBundle (𝓡∂ (2 + 1)) W.carrier)) (Icc 0 1) := fun b =>
    contMDiffOn_vector_of_comp_bijective hj₂ hbij (hσsm b)
      ((contMDiffOn_endFrame_affine P P' V b (hd₀m b).1 (hd₁m b).1 (hφc b)).congr fun t ht =>
        Bundle.TotalSpace.ext (hσ b t ht) (heq_of_eq (hfr b t)))
  have hvel : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (σ b) (Icc 0 1) t (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (Γ b) (Icc 0 1) t (1 : ℝ) := fun b t ht => by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [← mfderivWithin_congr (f := Γ b) (fun s hs => hσ b s hs) (hσ b t ht)]
    exact (congrArg (fun A => A (1 : ℝ)) (mfderiv_comp_mfderivWithin t
      (hj₂.mdifferentiableAt (by simp)) ((hσsm b t ht).mdifferentiableWithinAt (by simp)) hu)).symm
  have hind : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (σ b) (Icc 0 1) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))), fr b t] := fun b t ht => by
    let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)
    have h := linearIndependent_endLine P P' V b (hd₀m b).1 (hd₁m b).1 (hne b) ht (hφp b t ht).ne'
    refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin (2 + 1)))).2
      fun x y hxy => ?_
    refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin (2 + 1)))).1 h x y ?_
    have hA := ((map_add A _ _).trans (congrArg₂ (· + ·) (map_smul A _ _) (map_smul A _ _))).symm.trans
      ((congrArg A hxy).trans (map_zero A))
    rwa [show A _ = _ from hvel b t ht, show A _ = _ from hfr b t] at hA
  -- where the strands run
  have hbd : ∀ b, ∀ t ∈ Ioo (0 : ℝ) 1, σ b t ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
    intro b t ht
    rw [← compl_compl ((𝓡∂ (2 + 1)).interior W.carrier), ModelWithCorners.compl_interior]
    intro hb
    have hti : j₂ (σ b t) ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
      rw [hσ b t (Ioo_subset_Icc_self ht), ← ModelWithCorners.compl_interior, mem_compl_iff,
        not_not]
      exact endLine_mem_interior P P' V b (hpos b t ht)
    obtain ⟨y, hy⟩ := (mem_image_halfLine_zero_iff W.inCollar _).1
      (not_not.1 fun hn => hti ((hg.right_mem_boundary_iff _).2 ⟨hb, hn⟩))
    refine hoff b t ht ⟨E.outEnd y, ?_⟩
    show j (E.outEnd y) = Γ b t
    rw [← hσ b t (Ioo_subset_Icc_self ht), hy]
    exact (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hat : ∀ (b : (Fin P.count ⊕ Fin P'.count)) (e : Bool) (z : W.carrier), j₂ z = Γ b (level e) → σ b (level e) = z :=
    fun b e z h => hg.injective_right
      ((hσ b _ (by cases e <;> simp [level])).trans h.symm)
  have hφT : ∀ b e, ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < min (1 / 3) (u₀ b e) →
      tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ ⟨σ b s, fr b s⟩ =
        ⟨Γ b s, (r b e * (1 + l b e * |s - level e|)) •
          endFrame P P' V b (d₀ b + s * (d₁ b - d₀ b))⟩ := fun b e s hs hs' => by
    refine Bundle.TotalSpace.ext (hσ b s hs) (heq_of_eq ?_)
    show (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b s) (fr b s) :
      EuclideanSpace ℝ (Fin (2 + 1))) = _
    rw [hfr b s, hφe b e s hs (hs'.trans_le (min_le_left _ _))]
  let T' : BordismRibbons L (P'.marked false) W :=
    { graph :=
        { ribbons := n
          coupons := 0
          dir := fun r => (q.symm r).isLeft
          annular := fun _ => false
          legs := fun c _ => c.elim0
          legs_nodup := fun c => c.elim0
          legs_disjoint := fun c => c.elim0
          annular_not_leg := fun _ _ c => c.elim0 }
      colouring := ⟨fun r => col (q.symm r), fun c => c.elim0⟩
      strand := fun r => σ (q.symm r)
      framing := fun r => fr (q.symm r)
      plaque := fun c => c.elim0
      annular_eq := fun _ => rfl
      strand_contMDiffOn := fun r => hσsm _
      framing_contMDiffOn := fun r => hfrsm _
      framing_independent := fun r => hind _
      plaque_contMDiffOn := fun c => c.elim0
      plaque_immersion := fun c => c.elim0
      plaque_interior := fun c => c.elim0
      strand_interior := fun r t ht hfree => by
        have hf : ∀ e, t ≠ level e := fun e => hfree e ⟨rfl, fun c => c.elim0⟩
        exact hbd _ t ⟨ht.1.lt_of_ne' (by simpa [level] using hf false),
          ht.2.lt_of_ne (by simpa [level] using hf true)⟩
      strand_injective := fun r r' t ht t' ht' h => by
        have h' := congrArg j₂ h
        rw [hσ _ t ht, hσ _ t' ht'] at h'
        obtain ⟨hb, hv⟩ := hdisj _ _ _ (haff _ t ht) _ (haff _ t' ht') h'
        obtain rfl := q.symm.injective hb
        exact ⟨rfl, mul_right_cancel₀ (sub_ne_zero.2 (hne _).symm) (add_left_cancel hv)⟩
      plaque_injective := fun c => c.elim0
      strand_plaque := fun _ c => c.elim0
      legs_attached := fun c => c.elim0
      free_end := fun be _ => by
        obtain ⟨r', e⟩ := be
        have hlev' : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
        rcases hmk (q.symm r') e with ⟨m, hm, hmc, hmp, hs⟩ | ⟨m, hm, hmc, hmp, hs⟩
        · refine ⟨false, m, hm, hmc, hmp, ?_, min (1 / 3) (u₀ (q.symm r') e),
            lt_min (by norm_num) (hu₀ _ _), κ' (q.symm r') e, hκ' _ _, fun s hs₁ hs₂ => htan ?_⟩
          · refine hat _ e _ ?_
            have h := congrArg Bundle.TotalSpace.proj
              (hs (level e) hlev' (by simpa using hu₀ _ _))
            simp only [sub_self, abs_zero, mul_zero] at h
            exact h
          · exact (hφT _ e s hs₁ hs₂).trans (hs s hs₁ (hs₂.trans_le (min_le_right _ _))).symm
        · refine ⟨true, m, hm, hmc, hmp, ?_, min (1 / 3) (u₀ (q.symm r') e),
            lt_min (by norm_num) (hu₀ _ _), κ' (q.symm r') e, hκ' _ _, fun s hs₁ hs₂ => htan ?_⟩
          · refine hat _ e _ ?_
            have h := congrArg Bundle.TotalSpace.proj
              (hs (level e) hlev' (by simpa using hu₀ _ _))
            simp only [sub_self, abs_zero, mul_zero] at h
            exact h
          · exact (hφT _ e s hs₁ hs₂).trans (hs s hs₁ (hs₂.trans_le (min_le_right _ _))).symm
      marks_bottom := fun m hm => by
        suffices h : ∃ (b : (Fin P.count ⊕ Fin P'.count)) (e : Bool),
            β (0, m.pt) = endLine P P' V b (d₀ b + level e * (d₁ b - d₀ b)) by
          obtain ⟨b, e, h⟩ := h
          refine ⟨(q b, e), ⟨rfl, fun c => c.elim0⟩, ?_⟩
          show σ (q.symm (q b)) (level e) = _
          rw [q.symm_apply_apply]
          exact hat b e _ ((hin₀ m.pt).trans h)
        rcases hcov m hm with ⟨i, h⟩ | ⟨b, h⟩
        · exact ⟨.inl i, false, by simpa [level, hd₀, segStart] using h⟩
        · rcases b with i | i
          · exact ⟨.inl i, true, by simpa [level, hd₀, hd₁, segStart, segStop] using h⟩
          · exact ⟨.inr i, false, by simpa [level, hd₀, segStart] using h⟩
      marks_top := fun m hm => by
        obtain ⟨i, rfl⟩ := hm
        refine ⟨(q (.inr i), true), ⟨rfl, fun c => c.elim0⟩, ?_⟩
        show σ (q.symm (q (.inr i))) (level true) = _
        rw [q.symm_apply_apply]
        refine hat _ true _ ?_
        obtain ⟨e₁, he₁, hout⟩ := hg.2.2.2.2.2.2.2
        refine (hout (halfLineMk 0, (P'.mark false i).pt) (by
          show (halfLineMk 0).1 0 < e₁
          rw [show (halfLineMk 0).1 0 = 0 from halfLineCoord_mk_of_nonneg le_rfl]; exact he₁)).trans ?_
        simp [Γ, level, hd₀, hd₁, segStart, segStop, endLine, endCollar, CircleModel.mark] }
  have hbdEnd : ∀ b e, σ b (level e) ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun b e => by
    have hlev' : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    rw [W.boundary_eq]
    rcases hmk b e with ⟨m, -, -, -, hs⟩ | ⟨m, -, -, -, hs⟩ <;>
      have h := congrArg Bundle.TotalSpace.proj (hs (level e) hlev' (by simpa using hu₀ _ _)) <;>
      simp only [sub_self, abs_zero, mul_zero] at h <;>
      rw [hat b e _ h]
    exacts [Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩,
      Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩]
  obtain ⟨T, hT, -⟩ := T'.exists_cobordismGraph
  refine ⟨T, ?_, ?_⟩
  · rw [hT]
    show _ '' T'.figure.2 = ∅
    rw [image_eq_empty]
    exact eq_empty_of_forall_notMem fun _ ⟨c, _⟩ => c.elim0
  rw [hT]
  have hpiece : ∀ b : (Fin P.count ⊕ Fin P'.count), curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b) (endFrame P P' V b) (col b)
      ((fun t => d₀ b + t * (d₁ b - d₀ b)) '' Ioo 0 1) =
      pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂
        {z | ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ a' > (0 : ℝ), ∃ c : ℝ,
          z = ⟨σ b t, ((a * outward b.isLeft) •
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (σ b) (Icc 0 1) t (1 : ℝ),
            a' • fr b t + c • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (σ b) (Icc 0 1) t (1 : ℝ),
            col b)⟩} := by
    intro b
    set Δ : ℝ := d₁ b - d₀ b
    have hΔ : 0 < outward b.isLeft * Δ := by
      rcases b with i | i <;> simp [outward, Δ, hd₀, hd₁, segStart, segStop] <;> linarith
    have hΔ0 : Δ ≠ 0 := fun h => by simp [h] at hΔ
    have hpush : ∀ t ∈ Ioo (0 : ℝ) 1, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (σ b) (Icc 0 1) t (1 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        Δ • curveVel (𝓡∂ (2 + 1)) (endLine P P' V b) (d₀ b + t * Δ) := by
      intro t ht
      rw [hvel b t (Ioo_subset_Icc_self ht), mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      have hd : HasDerivAt (fun x : ℝ => d₀ b + x * Δ) Δ t := by
        simpa using ((hasDerivAt_id t).mul_const Δ).const_add (d₀ b)
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (endLine P P' V b) (d₀ b + t * Δ) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ halfLineMk (d₀ b + t * Δ) := by
          rw [contMDiffAt_iff_halfLineCoord_comp]
          refine contMDiffAt_id.congr_of_eventuallyEq ?_
          filter_upwards [eventually_gt_nhds (hpos b t ht)] with x hx
          exact halfLineCoord_mk_of_nonneg hx.le
        exact (((isLocalDiffeomorph_endMap P P' V b).contMDiff.contMDiffAt.comp _
          (h1.prodMk contMDiffAt_const))).mdifferentiableAt (by simp)
      have h := mfderiv_comp_apply t hγ hd.differentiableAt.mdifferentiableAt (1 : ℝ)
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
      let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (endLine P P' V b) (d₀ b + t * Δ)
      refine h.trans ?_
      show A (ContinuousLinearMap.toSpanSingleton ℝ Δ 1) = Δ • A 1
      rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, a', ha', c, rfl⟩
      refine ⟨_, ⟨t, ht, a / (outward b.isLeft * Δ), div_pos ha hΔ, a' / φ b t,
        div_pos ha' (hφp b t (Ioo_subset_Icc_self ht)), c / Δ, rfl⟩, ?_⟩
      let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)
      refine sigma_figure_ext (I := 𝓡∂ (2 + 1)) (hσ b t (Ioo_subset_Icc_self ht)) ?_ ?_ _
      · show A ((_ : ℝ) • _) = _
        refine (map_smul A _ _).trans ?_
        rw [show A _ = _ from hpush t ht, smul_smul]
        congr 1
        have : outward b.isLeft ≠ 0 := left_ne_zero_of_mul hΔ.ne'
        field_simp
      · show A ((_ : ℝ) • _ + (_ : ℝ) • _) = _
        refine ((map_add A _ _).trans (congrArg₂ (· + ·) (map_smul A _ _) (map_smul A _ _))).trans ?_
        rw [show A _ = _ from hpush t ht, show A _ = _ from hfr b t,
          smul_smul, smul_smul, div_mul_cancel₀ _ (hφp b t (Ioo_subset_Icc_self ht)).ne',
          div_mul_cancel₀ _ hΔ0]
    · rintro ⟨_, ⟨t, ht, a, ha, a', ha', c, rfl⟩, rfl⟩
      refine ⟨_, ⟨t, ht, rfl⟩, a * (outward b.isLeft * Δ), mul_pos ha hΔ, a' * φ b t,
        mul_pos ha' (hφp b t (Ioo_subset_Icc_self ht)), c * Δ, ?_⟩
      let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (σ b t)
      refine sigma_figure_ext (I := 𝓡∂ (2 + 1)) (hσ b t (Ioo_subset_Icc_self ht)) ?_ ?_ _
      · show A ((_ : ℝ) • _) = _
        refine (map_smul A _ _).trans ?_
        rw [show A _ = _ from hpush t ht, smul_smul, mul_assoc]
      · show A ((_ : ℝ) • _ + (_ : ℝ) • _) = _
        refine ((map_add A _ _).trans (congrArg₂ (· + ·) (map_smul A _ _) (map_smul A _ _))).trans ?_
        rw [show A _ = _ from hpush t ht, show A _ = _ from hfr b t, smul_smul, smul_smul]
  have himg : ∀ b : (Fin P.count ⊕ Fin P'.count), (fun t => d₀ b + t * (d₁ b - d₀ b)) '' Ioo 0 1 =
      Ioo (min (d₀ b) (d₁ b)) (max (d₀ b) (d₁ b)) := by
    intro b
    rw [show (fun t => d₀ b + t * (d₁ b - d₀ b)) = fun t : ℝ => d₀ b + t • (d₁ b - d₀ b) from rfl,
      ← openSegment_eq_image', openSegment_eq_Ioo' (hne b)]
  refine Eq.trans (Set.ext fun z => ?_) (b := ⋃ b, curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b)
    (endFrame P P' V b) (col b) ((fun t => d₀ b + t * (d₁ b - d₀ b)) '' Ioo 0 1)) ?_
  · simp only [hpiece, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨r', t, ht, a, ha, a', ha', c, hint, rfl⟩, rfl⟩
      have hne' : ∀ e, t ≠ level e := fun e he => by
        subst he
        rw [← compl_compl ((𝓡∂ (2 + 1)).interior W.carrier),
          ModelWithCorners.compl_interior] at hint
        exact hint (hbdEnd _ e)
      have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨ht.1.lt_of_ne' (by simpa [level] using hne' false),
          ht.2.lt_of_ne (by simpa [level] using hne' true)⟩
      exact ⟨q.symm r', _, ⟨t, ht', a, ha, a', ha', c, rfl⟩, rfl⟩
    · rintro ⟨b, x, ⟨t, ht, a, ha, a', ha', c, rfl⟩, rfl⟩
      obtain ⟨r', rfl⟩ := q.symm.surjective b
      exact ⟨_, ⟨r', t, Ioo_subset_Icc_self ht, a, ha, a', ha', c, hbd _ t ht, rfl⟩, rfl⟩
  · rw [iUnion_sum]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun i => ?_) <;>
      · rw [himg]
        simp [hd₀, hd₁, segStart, segStop, hηε.le, hε.le]

end FieldTheoryResults.RTDefect

end
