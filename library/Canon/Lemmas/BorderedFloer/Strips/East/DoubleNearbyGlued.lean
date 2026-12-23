/-
Recognising the glued surface of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue

/-!
# Recognising the glued surface

A compact bordered surface over the disc covered by the old source off the inner parts of two
sheets and by the piece of the double cover, glued exactly along the outer annulus, is the glued
surface: the complement of the image of an open set is the image of two compact sets, so open
sets off the seams stay open.

## Main results

* `BorderedFloer.Strips.East.DoublePair.isGlued_of_cover`: such a surface is the glued one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- **Recognition.**  A surface covered by the two parts, glued along the annulus, is glued. -/
theorem isGlued_of_cover (D : DoublePair M t₀) {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
    (hsmall : 0 < s.1 ∧ 0 < s.2 ∧ 8 * s.1 < D.gluingRadius ∧ 8 * s.2 < D.gluingRadius)
    (hR : D.radius ≤ 1 / 2)
    (hshift : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
      M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w)
    (hstrip : ∀ a ∉ Pm ∪ Pp, (M.data.deform b a).re ∈ Icc (0 : ℝ) 1) (hdisj : Disjoint Pm Pp)
    {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
    [CompactSpace X'] [BorderedRiemannSurface X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}
    (hf : IsDiscMap f ∧ IsNowhereConstant f)
    (hbd : ∀ q, q ∈ (𝓡∂ 2).boundary X' ↔ ‖f q‖ = 1)
    (hic : ContinuousOn i D.outer) (hjc : ContinuousOn j (D.piece s))
    (hii : InjOn i D.outer) (hji : InjOn j (D.piece s))
    (hcov : ∀ x, (∃ a ∈ D.outer, i a = x) ∨ ∃ z ∈ D.piece s, j z = x)
    (hfi : ∀ a ∈ D.outer, f (i a) = completion (M.data.deform b) Pm Pp a)
    (hfj : ∀ z ∈ D.piece s, f (j z) = toDisc (eastPoint (t₀ + β) (doubleCover s.1 s.2 z)))
    (hij : ∀ a ∈ D.outer, ∀ z ∈ D.piece s, i a = j z ↔
      D.gluingRadius ≤ ‖doubleCover s.1 s.2 z‖ ∧
        a = D.sheet (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z)) :
    D.IsGlued b β s f i j := by
  obtain ⟨hp, hq, hpr, hqr⟩ := hsmall
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  set r := D.gluingRadius
  have hT2 : T2Space X' := BorderedRiemannSurface.toT2Space
  have hA : IsCompact D.outer := D.isClosed_outer.isCompact
  have hB : IsCompact (D.piece s) := isCompact_doublePiece hp hq (2 * r)
  have hBc : IsClosed (D.piece s) := hB.isClosed
  have hdc : ContinuousOn (fun z => doubleCover s.1 s.2 z) (D.piece s) := fun z hz =>
    (hasDerivAt_doubleCover hz.2.1).continuousAt.continuousWithinAt
  have hmem : ∀ z ∈ D.piece s,
      doubleCover s.1 s.2 z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} := fun z hz =>
    ⟨mem_ball_zero_iff.2 (hz.2.2.trans_lt (by linarith)),
      doubleCover_im_nonneg hp.le hq.le hz.1⟩
  refine ⟨⟨hp, hq, hpr, hqr⟩, hR, hshift, hstrip, hdisj, ⟨inferInstance, inferInstance⟩, hf, hbd,
    hic, hjc, hii, hji, hcov, hfi, hfj, hij, fun O hO hOd => ?_, fun O hO => ?_⟩
  · have hOA : O ⊆ D.outer := fun a ha k hk => disjoint_left.1 (hOd k) ha
      (image_mono (inter_subset_inter_left _ ball_subset_closedBall) hk)
    set B' : Set ℂ := D.piece s ∩ (fun z => ‖doubleCover s.1 s.2 z‖) ⁻¹' Ici r
    have hB' : IsClosed B' := hdc.norm.preimage_isClosed_of_isClosed hBc isClosed_Ici
    set g : ℂ → X := fun z => D.sheet (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z)
    have hg : ContinuousOn g B' := by
      rintro z ⟨hz, hzr : r ≤ ‖doubleCover s.1 s.2 z‖⟩
      refine ((((D.continuousOn_sheet (sheetIndex s.1 s.2 z)) _ (hmem z hz)).comp (hdc z hz)
        fun y hy => hmem y hy).mono inter_subset_left).congr_of_eventuallyEq ?_ rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_sheetIndex_eq hp hq hz.1 hz.2.1
        (by linarith) (by linarith))] with y hy
      show D.sheet (sheetIndex s.1 s.2 y) (doubleCover s.1 s.2 y) = _
      rw [hy]
      rfl
    set K : Set ℂ := (D.piece s ∩ (fun z => ‖doubleCover s.1 s.2 z‖) ⁻¹' Iic r) ∪ B' ∩ g ⁻¹' Oᶜ
    have hK : IsClosed K := (hdc.norm.preimage_isClosed_of_isClosed hBc isClosed_Iic).union
      (hg.preimage_isClosed_of_isClosed hB' hO.isClosed_compl)
    have hKB : K ⊆ D.piece s := fun z hz => hz.elim And.left fun h => h.1.1
    rw [← isClosed_compl_iff]
    convert ((((D.isClosed_outer.sdiff hO).isCompact).image_of_continuousOn
      (hic.mono sdiff_subset)).union ((hB.of_isClosed_subset hK hKB).image_of_continuousOn
        (hjc.mono hKB))).isClosed using 1
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · rcases hcov x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
      · exact .inl (mem_image_of_mem i ⟨ha, fun haO => hx (mem_image_of_mem i haO)⟩)
      · refine .inr (mem_image_of_mem j ?_)
        rcases le_or_gt ‖doubleCover s.1 s.2 z‖ r with h | h
        · exact .inl ⟨hz, h⟩
        · exact .inr ⟨⟨hz, h.le⟩, fun hgO => hx ⟨g z, hgO, (hij _ (hOA hgO) z hz).2 ⟨h.le, rfl⟩⟩⟩
    · rintro (⟨a, ⟨ha, haO⟩, rfl⟩ | ⟨z, hz, rfl⟩) ⟨a', ha', he⟩
      · exact haO (hii (hOA ha') ha he ▸ ha')
      · obtain ⟨hwr, hag⟩ := (hij a' (hOA ha') z (hKB hz)).1 he
        rcases hz with ⟨hzB, hzr⟩ | ⟨-, hgO⟩
        · refine disjoint_left.1 (hOd (sheetIndex s.1 s.2 z)) ha' (hag ▸ mem_image_of_mem _ ?_)
          exact ⟨mem_closedBall_zero_iff.2 hzr, (hmem z hzB).2⟩
        · exact hgO (show D.sheet _ _ ∈ O from hag ▸ ha')
  · set Ω : Set ℂ := {w | 8 * max s.1 s.2 < ‖w‖ ∧ ‖w‖ < 2 * r}
    have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsm : ∀ w ∈ Ω, s.1 < ‖w‖ / 8 ∧ s.2 < ‖w‖ / 8 := fun w hw => by
      have := hw.1
      constructor <;> linarith [le_max_left s.1 s.2, le_max_right s.1 s.2]
    have hmax : 8 * max s.1 s.2 < r := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_lt hpr hqr
    set N : Bool → Set ℂ := fun k => Ω ∩ sheetRoot s.1 s.2 k ⁻¹' O
    have hN : ∀ k, IsOpen (N k) := fun k => ContinuousOn.isOpen_inter_preimage
      (fun w hw => (continuousAt_sheetRoot hp hq (hsm w hw).1 (hsm w hw).2 k).continuousWithinAt)
      hΩ hO
    set S : Set X := ⋃ k, D.sheet k '' (ball 0 D.radius ∩ {w | 0 ≤ w.im} ∩ N k)
    have hS : IsOpen S := isOpen_iUnion fun k => D.isOpen_sheet_image k le_rfl (hN k)
    set K : Set ℂ := D.piece s ∩ Oᶜ ∪
      D.piece s ∩ (fun z => ‖doubleCover s.1 s.2 z‖) ⁻¹' Ici (2 * r)
    have hK : IsClosed K := (hBc.inter hO.isClosed_compl).union
      (hdc.norm.preimage_isClosed_of_isClosed hBc isClosed_Ici)
    have hKB : K ⊆ D.piece s := fun z hz => hz.elim And.left And.left
    rw [← isClosed_compl_iff]
    convert ((((D.isClosed_outer.sdiff hS).isCompact).image_of_continuousOn
      (hic.mono sdiff_subset)).union ((hB.of_isClosed_subset hK hKB).image_of_continuousOn
        (hjc.mono hKB))).isClosed using 1
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · rcases hcov x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
      · refine .inl (mem_image_of_mem i ⟨ha, fun haS => hx ?_⟩)
        obtain ⟨k, w, ⟨⟨-, hwi⟩, hwΩ, hwO⟩, rfl⟩ := mem_iUnion.1 haS
        obtain ⟨h1, h2, h3, h4⟩ := sheetRoot_spec hp hq (hsm w hwΩ).1 (hsm w hwΩ).2 hwi k
        have hzB : sheetRoot s.1 s.2 k w ∈ D.piece s := ⟨h1, h2, by rw [h3]; exact hwΩ.2.le⟩
        refine ⟨_, ⟨hzB, hwO, by rw [h3]; exact hwΩ.2⟩, ((hij _ ha _ hzB).2 ⟨?_, ?_⟩).symm⟩
        · rw [h3]
          exact not_lt.1 fun hlt' => ha k ⟨w, ⟨mem_ball_zero_iff.2 hlt', hwi⟩, rfl⟩
        · rw [h3, h4]
      · refine .inr (mem_image_of_mem j ?_)
        by_cases hzO : z ∈ O
        · exact .inr ⟨hz, not_lt.1 fun h => hx ⟨z, ⟨hz, hzO, h⟩, rfl⟩⟩
        · exact .inl ⟨hz, hzO⟩
    · rintro (⟨a, ⟨ha, haS⟩, rfl⟩ | ⟨z, hz, rfl⟩) ⟨z', ⟨hz', hzO, hz2⟩, he⟩
      · obtain ⟨hwr, rfl⟩ := (hij a ha z' hz').1 he.symm
        refine haS (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨hmem z' hz', ⟨?_, hz2⟩, ?_⟩⟩)
        · linarith
        · show sheetRoot s.1 s.2 _ _ ∈ O
          rwa [← eq_sheetRoot hp hq hz'.1 hz'.2.1 (by linarith) (by linarith)]
      · obtain rfl := hji hz' (hKB hz) he
        exact hz.elim (fun h => h.2 hzO) fun h => (show 2 * r ≤ _ from h.2).not_gt hz2

end BorderedFloer.Strips.East.DoublePair

end
