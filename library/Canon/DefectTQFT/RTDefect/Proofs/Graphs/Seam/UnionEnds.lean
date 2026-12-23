/-
The ends of two glued straight figures with bubbles at the seam.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FlipComposite
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords

/-!
# The ends of a composite with bubbles

The collars at the ends of a glued bordism are those of its two pieces, and the bubbles at the
seam do not reach them.  So two figures straight at the ends of two models give, with bubbles
between them, a figure straight at the ends of the glued model.

## Main results

* `FieldTheoryResults.RTDefect.exists_isStraightAtEnds_flipPieces`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}

section Transport

variable {T T' : BordismB.ExtendedSurface} {A : CircleModel θ T} {B : CircleModel θ T'}
  {V : BordismB S.surface S'.surface} {X : BordismB T.surface T'.surface}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The collar over a circle at one depth is smooth. -/
theorem contMDiff_endCollar (b : Fin P.count ⊕ Fin Q.count) (u : EuclideanHalfSpace 1) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (endCollar P Q V b u) := by
  rcases b with i | i
  · exact V.isLocalDiffeomorph_inCollar.contMDiff.comp
      (contMDiff_const.prodMk (P.isLocalDiffeomorph i).contMDiff)
  · exact V.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk (Q.isLocalDiffeomorph i).contMDiff)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The line over a mark is differentiable off the end. -/
theorem mdifferentiableAt_endLine (b : Fin P.count ⊕ Fin Q.count) {v : ℝ} (hv : 0 < v) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (endLine P Q V b) v := by
  have h : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ halfLineMk v := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hv] with t ht
    exact halfLineCoord_mk_of_nonneg ht.le
  rcases b with i | i
  · exact (V.isLocalDiffeomorph_inCollar.contMDiff.contMDiffAt.comp v
      (h.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  · exact (V.isLocalDiffeomorph_outCollar.contMDiff.contMDiffAt.comp v
      (h.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A map which keeps the collar over a circle carries the line over its mark to that line. -/
theorem pushFigure_endLine {j : V.carrier → X.carrier} {b : Fin P.count ⊕ Fin Q.count}
    {b' : Fin A.count ⊕ Fin B.count} {c : ℝ} (col : C)
    (hj : ∀ v ∈ Ioo 0 c, j ∘ endCollar P Q V b (halfLineMk v) =
      endCollar A B X b' (halfLineMk v))
    (hd : ∀ v ∈ Ioo 0 c, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (endLine P Q V b v)) :
    pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j
        (curveFigure (𝓡∂ (2 + 1)) (endLine P Q V b) (endFrame P Q V b) col (Ioo 0 c)) =
      curveFigure (𝓡∂ (2 + 1)) (endLine A B X b') (endFrame A B X b') col (Ioo 0 c) := by
  have hev : ∀ v ∈ Ioo 0 c, j ∘ endLine P Q V b =ᶠ[𝓝 v] endLine A B X b' ∘ id := fun v hv => by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with t ht
    exact congrFun (hj t ht) (1, 0)
  refine (pushFigure_curveFigure (φ := id) (γ' := endLine A B X b') (w' := endFrame A B X b') hd
    (fun v hv => mdifferentiableAt_endLine b hv.1) (fun v hv => mdifferentiableAt_endLine b' hv.1)
    (fun v _ => ⟨1, one_pos, hasDerivAt_id v⟩) hev fun v hv => ⟨1, one_pos, 0, ?_⟩).trans
    (by rw [image_id])
  rw [one_smul, zero_smul, add_zero]
  refine (mfderiv_comp_apply ((1 : Circle), (0 : ℝ)) (g := j)
    (f := endCollar P Q V b (halfLineMk v)) (hd v hv)
    ((contMDiff_endCollar b _).mdifferentiableAt (by simp))
    ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))).symm.trans ?_
  rw [hj v hv]
  rfl

/-- The part of a straight figure over the incoming end. -/
theorem IsStraightAtEnds.sep_inCollar {M : WallModel k P Q V}
    {G : BordismFigure C V.carrier} {c : ℝ} (hG : IsStraightAtEnds M G c) :
    {z ∈ G.1 | z.1 ∈ V.inCollar '' {q | halfLineCoord q.1 ∈ Iio c}} =
      ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P Q V (.inl i)) (endFrame P Q V (.inl i))
        (P.algebra i).obj (Ioo 0 c) := by
  have hcol : ∀ i, (M.algebra (M.owner (.inl i))).obj = (P.algebra i).obj := fun i =>
    congrArg WallAlgebra.obj (M.algebra_owner (.inl i))
  ext z
  constructor
  · rintro ⟨hz, hzone⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hG.figure_eq.le ⟨hz, Or.inl hzone⟩)
    rcases b with i | i
    · exact mem_iUnion.2 ⟨i, hcol i ▸ hb⟩
    · obtain ⟨v, -, e⟩ := fst_mem_of_mem_curveFigure hb
      obtain ⟨q, -, hq⟩ := hzone
      exact absurd (hq.trans e) (V.inCollar_ne_outCollar _ _)
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨hz', hzone⟩ := hG.figure_eq.ge (mem_iUnion.2 ⟨.inl i, (hcol i).symm ▸ hi⟩)
    refine ⟨hz', hzone.resolve_right ?_⟩
    rintro ⟨q, -, hq⟩
    obtain ⟨v, -, e⟩ := fst_mem_of_mem_curveFigure hi
    exact V.inCollar_ne_outCollar _ _ (e.symm.trans hq.symm)

/-- The part of a straight figure over the outgoing end. -/
theorem IsStraightAtEnds.sep_outCollar {M : WallModel k P Q V}
    {G : BordismFigure C V.carrier} {c : ℝ} (hG : IsStraightAtEnds M G c) :
    {z ∈ G.1 | z.1 ∈ V.outCollar '' {q | halfLineCoord q.1 ∈ Iio c}} =
      ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P Q V (.inr i)) (endFrame P Q V (.inr i))
        (Q.algebra i).obj (Ioo 0 c) := by
  have hcol : ∀ i, (M.algebra (M.owner (.inr i))).obj = (Q.algebra i).obj := fun i =>
    congrArg WallAlgebra.obj (M.algebra_owner (.inr i))
  ext z
  constructor
  · rintro ⟨hz, hzone⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hG.figure_eq.le ⟨hz, Or.inr hzone⟩)
    rcases b with i | i
    · obtain ⟨v, -, e⟩ := fst_mem_of_mem_curveFigure hb
      obtain ⟨q, -, hq⟩ := hzone
      exact absurd (e.symm.trans hq.symm) (V.inCollar_ne_outCollar _ _)
    · exact mem_iUnion.2 ⟨i, hcol i ▸ hb⟩
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨hz', hzone⟩ := hG.figure_eq.ge (mem_iUnion.2 ⟨.inr i, (hcol i).symm ▸ hi⟩)
    refine ⟨hz', hzone.resolve_left ?_⟩
    rintro ⟨q, -, hq⟩
    obtain ⟨v, -, e⟩ := fst_mem_of_mem_curveFigure hi
    exact V.inCollar_ne_outCollar _ _ (hq.trans e)

end Transport

variable {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {M : WallModel k P Q V} {M' : WallModel k Q R V'}
  {N : WallModel k P R X} {f : (Σ i, (M.sheet i).carrier) → Σ i, (N.sheet i).carrier}
  {g : (Σ i, (M'.sheet i).carrier) → Σ i, (N.sheet i).carrier}

/-- **Straight ends glue.**  Below one depth every figure which shows, off the marks at the seam,
two straight figures and squeezed bubbles is straight at the ends of the glued model. -/
theorem exists_isStraightAtEnds_flipPieces (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (hN : IsGluedModel M M' N f g j₁ j₂)
    {G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V}
    {G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'} {c₁ c₂ : ℝ}
    (hG : IsStraightAtEnds M G.figure c₁) (hG' : IsStraightAtEnds M' G'.figure c₂) :
    ∃ c > (0 : ℝ), ∀ (η : ℝ) (φ : ℝ → ℝ) (Φ : BordismFigure C X.carrier),
      {z ∈ Φ.1 | z.1 ∉ flipMarks Q j₁ j₂ η} = (flipPieces Q j₁ j₂ G G' η φ).1 →
      Φ.2 = (flipPieces Q j₁ j₂ G G' η φ).2 → IsStraightAtEnds N Φ c := by
  obtain ⟨e₁, he₁, hin⟩ := hgl.exists_inCollar
  obtain ⟨e₂, he₂, hout⟩ := hgl.exists_outCollar
  set c : ℝ := min (min c₁ c₂) (min e₁ e₂)
  have hc : 0 < c := lt_min (lt_min hG.pos hG'.pos) (lt_min he₁ he₂)
  have hc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hj₁ : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 < c →
      j₁ (V.inCollar p) = X.inCollar p := fun p hp =>
    hin p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
  have hj₂ : ∀ p : EuclideanHalfSpace 1 × S''.surface.carrier, halfLineCoord p.1 < c →
      j₂ (V'.outCollar p) = X.outCollar p := fun p hp =>
    hout p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
  replace hG := hG.mono hc hc₁
  replace hG' := hG'.mono hc hc₂
  -- the zones of the ends in the two pieces
  have hzone₁ : ∀ w, j₁ w ∈ endZone X (Iio c) ↔
      w ∈ V.inCollar '' {q | halfLineCoord q.1 ∈ Iio c} := by
    refine fun w => ⟨?_, ?_⟩
    · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · exact ⟨q, hq, hgl.injective_left ((hj₁ q hq).trans e)⟩
      · obtain ⟨y, -, h⟩ := (hgl.eq_iff _ _).1 (((hj₂ q hq).trans e).symm)
        exact absurd h.symm (V'.inCollar_ne_outCollar _ _)
    · rintro ⟨q, hq, rfl⟩
      exact Or.inl ⟨q, hq, (hj₁ q hq).symm⟩
  have hzone₂ : ∀ w, j₂ w ∈ endZone X (Iio c) ↔
      w ∈ V'.outCollar '' {q | halfLineCoord q.1 ∈ Iio c} := by
    refine fun w => ⟨?_, ?_⟩
    · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      · obtain ⟨y, h, -⟩ := (hgl.eq_iff _ _).1 ((hj₁ q hq).trans e)
        exact absurd h (V.inCollar_ne_outCollar _ _)
      · exact ⟨q, hq, hgl.injective_right ((hj₂ q hq).trans e)⟩
    · rintro ⟨q, hq, rfl⟩
      exact Or.inr ⟨q, hq, (hj₂ q hq).symm⟩
  have hmid : ∀ p, j₂ (V'.inCollar p) ∉ endZone X (Iio c) := fun p h => by
    obtain ⟨q, -, e⟩ := (hzone₂ _).1 h
    exact V'.inCollar_ne_outCollar _ _ e.symm
  refine ⟨c, hc, fun η φ Φ hfst hsnd => ⟨hc, fun b u hu z t => ?_, ?_, ?_⟩⟩
  · rcases b with l | l
    · refine (congrArg (fun p => sigmaBand N (p, t)) (hN.rim_in l (u, z))).trans
        ((hN.band_left _ t).trans ?_)
      show j₁ (M.band _ (M.rim (.inl l) (u, z), t)) = _
      rw [hG.band_eq _ u hu]
      exact hj₁ _ hu
    · refine (congrArg (fun p => sigmaBand N (p, t)) (hN.rim_out l (u, z))).trans
        ((hN.band_right _ t).trans ?_)
      show j₂ (M'.band _ (M'.rim (.inr l) (u, z), t)) = _
      rw [hG'.band_eq _ u hu]
      exact hj₂ _ hu
  · have hcol : ∀ b, (N.algebra (N.owner b)).obj = (Sum.elim P.algebra R.algebra b).obj :=
      fun b => congrArg WallAlgebra.obj (N.algebra_owner b)
    have hmarks : ∀ x ∈ endZone X (Iio c), x ∉ flipMarks Q j₁ j₂ η := by
      rintro x hx (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
      · obtain ⟨q, -, e⟩ := (hzone₁ _).1 hx
        exact V.inCollar_ne_outCollar _ _ e
      · exact hmid _ hx
    have h₁ : {z ∈ (G.figure.map j₁).1 | z.1 ∈ endZone X (Iio c)} =
        ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P R X (.inl i)) (endFrame P R X (.inl i))
          (P.algebra i).obj (Ioo 0 c) := by
      refine Eq.trans (b := pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁
        {z ∈ G.figure.1 | z.1 ∈ V.inCollar '' {q | halfLineCoord q.1 ∈ Iio c}})
        (Set.ext fun z => ⟨?_, ?_⟩) ?_
      · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
        exact ⟨z₀, ⟨hz₀, (hzone₁ _).1 hz⟩, rfl⟩
      · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
        exact ⟨⟨z₀, hz₀, rfl⟩, (hzone₁ _).2 hz⟩
      rw [hG.sep_inCollar, pushFigure, image_iUnion]
      refine iUnion_congr fun i => pushFigure_endLine _ (fun v hv => funext fun q => hj₁ _ ?_)
        fun v hv => (hgl.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)
      · show halfLineCoord (halfLineMk v) < c
        rw [halfLineCoord_mk_of_nonneg hv.1.le]
        exact hv.2
      · rintro ⟨q, -, e⟩
        exact V.inCollar_ne_outCollar _ _ e.symm
    have h₂ : {z ∈ (BordismFigure.map j₂
        ({z ∈ G'.figure.1 | z.1 ∉ V'.inCollar '' {q | halfLineCoord q.1 ≤ η}}, G'.figure.2)).1 |
          z.1 ∈ endZone X (Iio c)} =
        ⋃ i, curveFigure (𝓡∂ (2 + 1)) (endLine P R X (.inr i)) (endFrame P R X (.inr i))
          (R.algebra i).obj (Ioo 0 c) := by
      refine Eq.trans (b := pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂
        {z ∈ G'.figure.1 | z.1 ∈ V'.outCollar '' {q | halfLineCoord q.1 ∈ Iio c}})
        (Set.ext fun z => ⟨?_, ?_⟩) ?_
      · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
        exact ⟨z₀, ⟨hz₀.1, (hzone₂ _).1 hz⟩, rfl⟩
      · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
        refine ⟨⟨z₀, ⟨hz₀, ?_⟩, rfl⟩, (hzone₂ _).2 hz⟩
        rintro ⟨p, -, e⟩
        obtain ⟨q, -, e'⟩ := hz
        exact V'.inCollar_ne_outCollar _ _ (e.trans e'.symm)
      rw [hG'.sep_outCollar, pushFigure, image_iUnion]
      refine iUnion_congr fun i => pushFigure_endLine _ (fun v hv => funext fun q => hj₂ _ ?_)
        fun v hv => (hgl.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
      · show halfLineCoord (halfLineMk v) < c
        rw [halfLineCoord_mk_of_nonneg hv.1.le]
        exact hv.2
      · rintro ⟨q, -, e⟩
        exact V'.inCollar_ne_outCollar _ _ e
    rw [iUnion_sum]
    simp only [hcol, Sum.elim_inl, Sum.elim_inr]
    rw [← h₁, ← h₂]
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      rcases hfst.le ⟨hz, hmarks _ hx⟩ with (h | ⟨z₀, -, rfl⟩) | h
      · exact Or.inl ⟨h, hx⟩
      · exact absurd hx (hmid _)
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨hz, hx⟩ | ⟨hz, hx⟩)
      · exact ⟨(hfst.ge (Or.inl (Or.inl hz))).1, hx⟩
      · exact ⟨(hfst.ge (Or.inr hz)).1, hx⟩
  · intro w hw
    rw [hsnd] at hw
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hx
    rcases hw with (⟨w₀, hw₀, rfl⟩ | ⟨w₀, -, rfl⟩) | ⟨w₀, hw₀, rfl⟩
    · exact disjoint_left.1 (hG.coupon_disjoint w₀ hw₀) (mem_range_self q)
        (Or.inl ((hzone₁ _).1 hx))
    · exact hmid _ hx
    · exact disjoint_left.1 (hG'.coupon_disjoint w₀ hw₀) (mem_range_self q)
        (Or.inr ((hzone₂ _).1 hx))

end FieldTheoryResults.RTDefect

end
