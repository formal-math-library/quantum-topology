/-
Straightening one collar against another without moving a ribbon graph.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DefectTQFT.Collar.GermLines
import Canon.Lemmas.DefectTQFT.Collar.RibbonImage
import Canon.Lemmas.DefectTQFT.Manifold.CollarGermSlide

/-!
# Exchanging two straightening collars

Let a ribbon graph be straight near an end in a collar `c`, and let its figure contain the
straight ribbons of another collar `c'` of the same end.  Then a diffeomorphism of the bordism
which is the identity off a given neighbourhood of the end, carries `c'` to `c` near the end and
preserves the orientation carries the figure to itself.

## Main results

* `DefectTQFT.exists_diffeomorph_straighten`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

/-- The identity does not move a figure. -/
theorem figure_map_id {C : Type u} [Category.{v} C] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) : T.map id = T := by
  refine Prod.ext ?_ ((image_congr fun w _ => rfl).trans (image_id T.2))
  show _ '' T.1 = T.1
  conv_rhs => rw [← image_id' T.1]
  exact image_congr fun z _ => BordismFigure.map_point_eq_self z (EventuallyEq.refl _ _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {F : ClosedOrientedManifold 2}

/-- Two collars in which a graph is straight are exchanged by a diffeomorphism which carries the
figure to itself. -/
theorem exists_diffeomorph_straighten (T : CobordismGraph (S := S) (S' := S') W)
    {c c' : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
    {P : Set (MarkedPoint C F)} (hP : P.Finite) (hpt : InjOn MarkedPoint.pt P) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hS : T.IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') (hinj' : Injective c')
    (h0 : ∀ x, c' (halfLineMk 0, x) = c (halfLineMk 0, x))
    (hsub : ribbonsOver (collarLine c' top) P {v | -outward top * v ∈ Ioo 0 ε'} ⊆ T.figure.1) :
    ∃ (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (δ : ℝ), 0 < δ ∧
      (∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 < δ → Φ (c' q) = c q) ∧
      (∀ w, w ∉ c '' {q | halfLineCoord q.1 < ε} → Φ w = w) ∧
      (∀ (oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × F.carrier))
        (o : Manifold.Orientation (𝓡∂ (2 + 1)) W.carrier),
        oP.Preserves o c → o.Preserves o Φ) ∧
      T.figure.map Φ = T.figure := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  -- the germ `c⁻¹ ∘ c'` and its inverse
  set g : EuclideanHalfSpace 1 × F.carrier → EuclideanHalfSpace 1 × F.carrier :=
    fun q => if h : ∃ r, c r = c' q then h.choose else q
  set h : EuclideanHalfSpace 1 × F.carrier → EuclideanHalfSpace 1 × F.carrier :=
    fun q => if h : ∃ r, c' r = c q then h.choose else q
  have hgspec : ∀ q ∈ c' ⁻¹' range c, c (g q) = c' q := fun q (hq : ∃ r, c r = c' q) => by
    simp only [g, dif_pos hq]
    exact hq.choose_spec
  have hhspec : ∀ q ∈ c ⁻¹' range c', c' (h q) = c q := fun q (hq : ∃ r, c' r = c q) => by
    simp only [h, dif_pos hq]
    exact hq.choose_spec
  have hUo : IsOpen (c' ⁻¹' range c) := hc.isOpen_range.preimage hc'.contMDiff.continuous
  have hVo : IsOpen (c ⁻¹' range c') := hc'.isOpen_range.preimage hc.contMDiff.continuous
  have hU0 : ∀ x, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × F.carrier) ∈ c' ⁻¹' range c :=
    fun x => ⟨(halfLineMk 0, x), (h0 x).symm⟩
  have hV0 : ∀ x, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × F.carrier) ∈ c ⁻¹' range c' :=
    fun x => ⟨(halfLineMk 0, x), h0 x⟩
  have hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hinj ((hgspec _ (hU0 x)).trans (h0 x))
  have hh0 : ∀ x, h (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hinj' ((hhspec _ (hV0 x)).trans (h0 x).symm)
  have hgloc : ∀ q ∈ c' ⁻¹' range c,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ g q := fun q hq => by
    refine isLocalDiffeomorphAt_of_comp_left hinj (hc (g q)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc' q) ?_
    filter_upwards [hUo.mem_nhds hq] with r hr using (hgspec r hr).symm
  have hhloc : ∀ q ∈ c ⁻¹' range c',
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ h q := fun q hq => by
    refine isLocalDiffeomorphAt_of_comp_left hinj' (hc' (h q)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc q) ?_
    filter_upwards [hVo.mem_nhds hq] with r hr using (hhspec r hr).symm
  obtain ⟨δ₀, hδ₀, hδ₀U, hlines⟩ := exists_germ_keeps_lines hP hpt hε hε' hS hc hinj hc' hsub
    hUo hU0 hgloc hgspec hg0
  -- restrict the germ to the strip in which the lines are kept
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × F.carrier => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  set U : Set (EuclideanHalfSpace 1 × F.carrier) := {q | halfLineCoord q.1 < δ₀}
  set V : Set (EuclideanHalfSpace 1 × F.carrier) := c ⁻¹' range c' ∩ h ⁻¹' U
  have hVopen : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hhloc q hq).contMDiffAt.continuousAt.continuousWithinAt) hVo
    (isOpen_lt hcoord continuous_const)
  obtain ⟨Γ, τ, δ₁, R, hδ₁, hnear, hfar, hτ, hτU, hslide⟩ :=
    exists_diffeomorph_eq_germ_slide (g := g) (h := h) (U := U) (V := V)
    (isOpen_lt hcoord continuous_const) hVopen
    (fun x => show halfLineCoord (halfLineMk 0) < δ₀ by rw [hzero]; exact hδ₀)
    (fun x => ⟨hV0 x, show h (halfLineMk 0, x) ∈ U by
      rw [hh0]
      show halfLineCoord (halfLineMk 0) < δ₀
      rw [hzero]
      exact hδ₀⟩)
    (fun q hq => hinj' ((hhspec (g q) ⟨q, (hgspec q (hδ₀U q hq)).symm⟩).trans
      (hgspec q (hδ₀U q hq))))
    (fun q hq => hinj ((hgspec _ (hδ₀U _ hq.2)).trans (hhspec q hq.1)))
    (fun q hq => hgloc q (hδ₀U q hq)) (fun q hq => hhloc q hq.1) hg0
  -- push the support into the straight part
  obtain ⟨s, hsmono, -, hsnear, hsfar, hsymmnear, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 4) (b := ε / 2) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := max R 0 + 1) (by linarith)
    one_pos one_pos (by linarith [le_max_right R 0])
  have hs0 : s 0 = 0 := by rw [hsnear 0 (by linarith), one_mul, add_zero]
  have hs_nn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht => hs0 ▸ hsmono.monotone ht
  have hsymm0 : s.symm 0 = 0 := (congrArg s.symm hs0).symm.trans (s.symm_apply_apply 0)
  have hsymm_nn : ∀ t, 0 ≤ t → 0 ≤ s.symm t := fun t ht => by
    refine (hsmono.le_iff_le).1 ?_
    rw [hs0, s.apply_symm_apply]
    exact ht
  let σ : (EuclideanHalfSpace 1 × F.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (EuclideanHalfSpace 1 × F.carrier) :=
    { toFun := fun q => (halfLineMk (s (halfLineCoord q.1)), q.2)
      invFun := fun q => (halfLineMk (s.symm (halfLineCoord q.1)), q.2)
      left_inv := fun q => Prod.ext (halfLine_ext (by
        rw [halfLineCoord_mk_of_nonneg (hsymm_nn _ (halfLineCoord_nonneg _)),
          halfLineCoord_mk_of_nonneg (hs_nn _ (halfLineCoord_nonneg _)), s.symm_apply_apply])) rfl
      right_inv := fun q => Prod.ext (halfLine_ext (by
        rw [halfLineCoord_mk_of_nonneg (hs_nn _ (halfLineCoord_nonneg _)),
          halfLineCoord_mk_of_nonneg (hsymm_nn _ (halfLineCoord_nonneg _)),
          s.apply_symm_apply])) rfl
      contMDiff_toFun := (contMDiff_halfLineMk_comp (s.contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_fst))
        (fun q => hs_nn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_halfLineMk_comp (s.symm.contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_fst))
        (fun q => hsymm_nn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd }
  have hσnear : ∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 ≤ ε / 4 → σ q = q :=
    fun q hq => by
      show (halfLineMk (s (halfLineCoord q.1)), q.2) = q
      rw [hsnear _ hq, one_mul, add_zero, halfLineMk_coord]
  have hσsymm : ∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 ≤ ε / 4 →
      σ.symm q = q := fun q hq => by
    show (halfLineMk (s.symm (halfLineCoord q.1)), q.2) = q
    rw [hsymmnear _ (by linarith), sub_zero, div_one, halfLineMk_coord]
  set Γ' := (σ.trans Γ).trans σ.symm
  have hfar' : ∀ q : EuclideanHalfSpace 1 × F.carrier, ε / 2 ≤ halfLineCoord q.1 → Γ' q = q := by
    intro q hq
    show σ.symm (Γ (σ q)) = q
    rw [hfar (σ q) ?_, σ.symm_apply_apply]
    show R ≤ halfLineCoord (halfLineMk (s (halfLineCoord q.1)))
    rw [halfLineCoord_mk_of_nonneg (hs_nn _ (halfLineCoord_nonneg _)), hsfar _ hq]
    linarith [halfLineCoord_nonneg q.1, le_max_left R 0]
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < ε / 4} ∩ {q | halfLineCoord q.1 < min δ₁ (ε / 4)})
    ((ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (hgloc q (hδ₀U q hq)).contMDiffAt.continuousAt.continuousWithinAt)
      (isOpen_lt hcoord continuous_const) (isOpen_lt hcoord continuous_const)).inter
      (isOpen_lt hcoord continuous_const))
    (fun x => ⟨⟨show halfLineCoord (halfLineMk 0) < δ₀ by rw [hzero]; exact hδ₀,
      show halfLineCoord (g (halfLineMk 0, x)).1 < ε / 4 by rw [hg0, hzero]; linarith⟩,
      show halfLineCoord (halfLineMk 0) < min δ₁ (ε / 4) by
        rw [hzero]; exact lt_min hδ₁ (by linarith)⟩)
  have hnear' : ∀ q : EuclideanHalfSpace 1 × F.carrier, halfLineCoord q.1 < δ → Γ' q = g q := by
    intro q hq
    obtain ⟨⟨-, hgq⟩, hq'⟩ := hδO q hq
    show σ.symm (Γ (σ q)) = g q
    rw [hσnear q (le_of_lt (hq'.trans_le (min_le_right _ _))),
      hnear q (hq'.trans_le (min_le_left _ _)), hσsymm _ (le_of_lt hgq)]
  have hslide' : ∀ t x, 0 ≤ t → (Γ' (halfLineMk t, x)).2 = (g (halfLineMk (τ (s t)), x)).2 := by
    intro t x ht
    show (Γ (σ (halfLineMk t, x))).2 = _
    rw [hslide]
    show (g (halfLineMk (τ (halfLineCoord (halfLineMk (s (halfLineCoord (halfLineMk t)))))), x)).2
      = _
    rw [halfLineCoord_mk_of_nonneg ht, halfLineCoord_mk_of_nonneg (hs_nn t ht)]
  have hτI : ∀ t (_ : F.carrier), 0 ≤ t → τ (s t) ∈ Ico (0 : ℝ) δ₀ := fun t x ht => by
    refine ⟨(hτ _ (hs_nn t ht)).1, ?_⟩
    have h' : halfLineCoord (halfLineMk (τ (s t))) < δ₀ := hτU (s t) x (hs_nn t ht)
    rwa [halfLineCoord_mk_of_nonneg (hτ _ (hs_nn t ht)).1] at h'
  have hfix := figure_map_collarMapDiffeomorph T hS hc hinj Γ' (by linarith) hfar'
    (fun x => (hnear' _ (show halfLineCoord (halfLineMk 0) < δ by rw [hzero]; exact hδ)).trans
      (hg0 x))
    (fun p hp t ht => by rw [hslide' t _ ht]; exact (hlines p hp _ (hτI t p.pt ht)).1)
    (fun p hp t ht => by
      obtain ⟨b, hb, e⟩ := (hlines p hp _ (hτI t p.pt ht.le)).2
      refine ⟨b, hb, Eq.trans ?_ e⟩
      rw [show (fun y => (Γ' (halfLineMk t, y)).2) =
        fun y => (g (halfLineMk (τ (s t)), y)).2 from funext fun y => hslide' t y ht.le]
      rfl)
  refine ⟨(collarMapDiffeomorph hc hinj Γ' hfar').symm, δ, hδ, fun q hq => ?_, fun w hw => ?_,
    fun oP o ho => (Manifold.Orientation.preserves_collarMapDiffeomorph hc hinj ho Γ'
      hfar').diffeomorph_symm, ?_⟩
  · refine (collarMapDiffeomorph hc hinj Γ' hfar').toEquiv.symm_apply_eq.2 ?_
    show c' q = collarMap c Γ' (c q)
    rw [collarMap_apply hinj, hnear' q hq, hgspec q (hδ₀U q (hδO q hq).1.1)]
  · refine (collarMapDiffeomorph hc hinj Γ' hfar').toEquiv.symm_apply_eq.2 ?_
    show w = collarMap c Γ' w
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [collarMap_apply hinj, hfar' q (by
        by_contra hq
        exact hw ⟨q, show halfLineCoord q.1 < ε by linarith [not_le.1 hq], rfl⟩)]
    · exact (collarMap_of_notMem_range hr Γ').symm
  · conv_lhs => rw [← hfix]
    rw [BordismFigure.map_map_of_mem _ _ _
      (fun z _ => (collarMapDiffeomorph hc hinj Γ' hfar').mdifferentiable (by simp) _)
      (fun z _ => (collarMapDiffeomorph hc hinj Γ' hfar').symm.mdifferentiable (by simp) _),
      show (collarMapDiffeomorph hc hinj Γ' hfar').symm ∘ collarMapDiffeomorph hc hinj Γ' hfar' =
        id from funext (collarMapDiffeomorph hc hinj Γ' hfar').symm_apply_apply, figure_map_id]

end DefectTQFT

end
