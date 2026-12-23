/-
A ribbon graph in a bordism with a chart continued through a box.
-/
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A graph with a chart continued through a compact set

The chart of a graph agrees, through a map `P` of space, with another chart off a compact set `L`
of the domain of `P`.  If the drawing avoids the image of `L` and the graph avoids what the other
chart shows of `L`, the graph has the same drawing in a chart that is the other one on all of
the image of `P`.

## Main results

* `DGGPR.CobordismGraph.exists_extendedChart`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- A product end survives the loss of a compact part of the cube and of a closed part of the
bordism off the end. -/
theorem IsProductEnd.mono_off {F : BordismB.ClosedOrientedManifold 2} {X : Type*}
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × F.carrier → X} {N N' : Set (ℝ × ℝ × ℝ)}
    {φ φ' : ℝ × ℝ × ℝ → X} {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKc : K ⊆ openCube) {A : Set X} (hA : IsClosed A) (hc : Continuous c)
    (hend : ∀ y, c (Manifold.halfLineMk 0, y) ∉ A)
    (hN : ∀ x ∈ N, x ∉ K → φ x ∉ A → x ∈ N' ∧ φ' x = φ x) :
    IsProductEnd c N' φ' top a p := by
  obtain ⟨hcol, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  have hm : Continuous Manifold.halfLineMk := Manifold.continuous_halfLineMk
  -- near the end the collar avoids the closed part
  obtain ⟨ε, hε, hcA⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) ε, ∀ y,
      c (Manifold.halfLineMk u, y) ∉ A := by
    have ho : IsOpen ((fun q : ℝ × F.carrier => c (Manifold.halfLineMk q.1, q.2)) ⁻¹' Aᶜ) :=
      hA.isOpen_compl.preimage (hc.comp ((hm.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨I, J, hI, -, h0, hJ, hIJ⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_univ (X := F.carrier)) ho (by rintro ⟨u, y⟩ ⟨rfl, -⟩; exact hend y)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI 0 (h0 rfl)
    refine ⟨ε, hε, fun u hu y => hIJ (a := (u, y)) ⟨hb ?_, hJ (mem_univ y)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2
  -- near the end the heights avoid the compact part
  obtain ⟨ζ, hζ, hkK⟩ : ∃ ζ > (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) ζ, ∀ q : ℝ × ℝ, (q.1, q.2, k u) ∉ K := by
    have hZ : IsClosed ((fun x : ℝ × ℝ × ℝ => x.2.2) '' K) :=
      (hK.image (continuous_snd.comp continuous_snd)).isClosed
    have hl : level top ∉ (fun x : ℝ × ℝ × ℝ => x.2.2) '' K := by
      rintro ⟨x, hx, e⟩
      obtain ⟨h1, h2⟩ := (hKc hx).2
      change x.2.2 = level top at e
      cases top <;> simp [level] at e <;> linarith
    obtain ⟨ζ, hζ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hklim (hZ.isOpen_compl.mem_nhds hl))
    exact ⟨ζ, hζ, fun u hu q hq' => hsub hu ⟨_, hq', rfl⟩⟩
  have h₁ : Ioo 0 (min δ (min ε ζ)) ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_left _ _)
  refine ⟨hcol, hs, g, k, U, min δ (min ε ζ), hU, haU, lt_min hδ (lt_min hε hζ), hk.mono h₁,
    fun u hu => hk01 u (h₁ hu), hklim, hg, hdg, fun q hqU u hu => ?_⟩
  obtain ⟨hmem, he⟩ := hq q hqU u (h₁ hu)
  obtain ⟨hmem', he'⟩ := hN _ hmem (hkK u ⟨hu.1, hu.2.trans_le ((min_le_right _ _).trans
    (min_le_right _ _))⟩ q) (he ▸ hcA u ⟨hu.1, hu.2.trans_le ((min_le_right _ _).trans
    (min_le_left _ _))⟩ (g q))
  exact ⟨hmem', he'.trans he⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface}

namespace CobordismGraph

/-- **The chart continued through a compact set.** -/
theorem exists_extendedChart (T : CobordismGraph (S := S) (S' := S') W) (hne : T.nhd.Nonempty)
    {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p)
    {V L : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) (hLU : L ⊆ U)
    (hL : IsCompact L) {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hPi : InjOn P V)
    (hdet : ∀ v ∈ V, 0 < det3 (fderiv ℝ P v (1, 0, 0)) (fderiv ℝ P v (0, 1, 0))
      (fderiv ℝ P v (0, 0, 1)))
    (hPL : P '' L ⊆ openCube)
    (hagree : ∀ v ∈ V \ L, P v ∈ T.nhd ∧ T.chart hne (P v) = χ v)
    (hsupp : ∀ x ∈ T.diagram.support, x ∉ P '' L)
    (hgraph : ∀ x ∈ T.diagram.support ∩ openCube, T.chart hne x ∉ χ '' L) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W, T'.figure = T.figure ∧ T'.nhd.Nonempty ∧
      T'.diagram.figure.2 ⊆ T.diagram.figure.2 ∧
      ∀ h', ∀ v ∈ V, P v ∈ T'.nhd ∧ T'.chart h' (P v) = χ v := by
  classical
  set φ := T.chart hne with hφdef
  have hK : IsCompact (P '' L) := hL.image hP.continuous
  have hA : IsClosed (χ '' L) := (hL.image_of_continuousOn (hχ.continuousOn.mono hLU)).isClosed
  set N₁ := (T.nhd \ P '' L) ∩ φ ⁻¹' (χ '' L)ᶜ with hN₁def
  set N₂ := P '' V with hN₂def
  set Q := invFunOn P V
  set φ' : ℝ × ℝ × ℝ → W.carrier := N₂.piecewise (χ ∘ Q) φ with hφ'def
  have hN₁ : IsOpen N₁ := ((T.contMDiffOn_chart hne).continuousOn.mono
    sdiff_subset).isOpen_inter_preimage (T.isOpen_nhd.sdiff hK.isClosed) hA.isOpen_compl
  have hPpos : ∀ v ∈ V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) P v := fun v hv =>
    preservesAt_space_of_det3_pos (hdet v hv)
  have hPloc : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ P v :=
    fun v hv => (hPpos v hv).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => hP.contMDiff.contMDiffAt)
  have hN₂ : IsOpen N₂ := Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hPloc
  have hQ : ∀ v ∈ V, Q (P v) = v := fun v hv => hPi.leftInvOn_invFunOn hv
  have heq₂ : ∀ v ∈ V, φ' (P v) = χ v := fun v hv => by
    rw [hφ'def, piecewise_eq_of_mem _ _ _ (mem_image_of_mem P hv), comp_apply, hQ v hv]
  have heq₁ : ∀ x ∈ N₁, φ' x = φ x := fun x hx => by
    by_cases h : x ∈ N₂
    · obtain ⟨v, hv, rfl⟩ := h
      rw [heq₂ v hv]
      exact (hagree v ⟨hv, fun hvL => hx.1.2 (mem_image_of_mem P hvL)⟩).2.symm
    · exact piecewise_eq_of_notMem _ _ _ h
  have hev₁ : ∀ x ∈ N₁, φ' =ᶠ[𝓝 x] φ := fun x hx =>
    eventually_of_mem (hN₁.mem_nhds hx) heq₁
  have hev₂ : ∀ x ∈ N₂, φ' =ᶠ[𝓝 x] χ ∘ Q := fun x hx =>
    eventually_of_mem (hN₂.mem_nhds hx) fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hQloc : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Q (P v) :=
    fun v hv => Manifold.isLocalDiffeomorphAt_invFunOn hV hPi hv (hPloc v hv)
  have hQpos : ∀ v ∈ V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Q (P v) := fun v hv =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := P) (ψ := Q) (w := v) (hPpos v hv)
      ((Manifold.Orientation.preservesAt_id _ v).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hv) fun y hy => (hQ y hy).symm))
      ((hQloc v hv).mdifferentiableAt (by simp)) ((hPloc v hv).mdifferentiableAt (by simp))
  have hsub : T.diagram.support ∩ openCube ⊆ N₁ := fun x hx =>
    ⟨⟨T.support_subset_nhd hx, hsupp x hx.1⟩, hgraph x hx⟩
  have hχd : ∀ v ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ v := fun v hv =>
    hχ.contMDiffAt (hU.mem_nhds (hVU hv))
  have hends : ∀ {F : BordismB.ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
      {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F} {h : T.nhd.Nonempty},
      IsProductEnd c T.nhd (T.chart h) top a p → Continuous c →
      (∀ y, c (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) →
      IsProductEnd c (N₁ ∪ N₂) φ' top a p := fun {F c top a p h} he hc hb =>
    he.mono_off hK hPL hA hc (fun y => by
      rintro ⟨v, hv, e⟩
      have hvU := hLU hv
      have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (χ v) :=
        MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
          ((hχ.contMDiffAt (hU.mem_nhds hvU)).mdifferentiableAt (by simp))
          (by
            obtain ⟨A, hA', -⟩ := hpos v hvU
            intro w
            obtain ⟨u, hu⟩ := A.surjective w
            exact ⟨u, (hA' u).symm.trans hu⟩)
          BoundarylessManifold.isInteriorPoint
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
        (e ▸ hb y))
      fun x hx hxK hxA => ⟨Or.inl ⟨⟨hx, hxK⟩, hxA⟩, heq₁ x ⟨⟨hx, hxK⟩, hxA⟩⟩
  have hbd : ∀ y, W.boundaryMap y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun y =>
    W.range_boundaryMap ▸ mem_range_self y
  let T' : CobordismGraph (S := S) (S' := S') W :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := N₁ ∪ N₂
      chart := fun _ => φ'
      isOpen_nhd := hN₁.union hN₂
      support_subset_nhd := fun x hx => Or.inl (hsub hx)
      contMDiffOn_chart := fun _ x hx => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        rcases hx with hx | hx
        · exact ((T.contMDiffOn_chart hne).contMDiffAt
            (T.isOpen_nhd.mem_nhds hx.1.1)).congr_of_eventuallyEq (hev₁ x hx)
        · obtain ⟨v, hv, rfl⟩ := hx
          exact (ContMDiffAt.comp (g := χ) (P v) ((hQ v hv).symm ▸ hχd v hv)
            (hQloc v hv).contMDiffAt).congr_of_eventuallyEq (hev₂ _ (mem_image_of_mem P hv))
      injOn_chart := fun _ => by
        have mixed : ∀ x ∈ N₁, ∀ v ∈ V, φ' x = φ' (P v) → x = P v := fun x hx v hv e => by
          rw [heq₁ x hx, heq₂ v hv] at e
          by_cases hvL : v ∈ L
          · exact absurd ⟨v, hvL, e.symm⟩ hx.2
          · obtain ⟨h1, h2⟩ := hagree v ⟨hv, hvL⟩
            exact T.injOn_chart hne hx.1.1 h1 (e.trans h2.symm)
        rintro x (hx | ⟨v, hv, rfl⟩) y (hy | ⟨w, hw, rfl⟩) e
        · rw [heq₁ x hx, heq₁ y hy] at e
          exact T.injOn_chart hne hx.1.1 hy.1.1 e
        · exact mixed x hx w hw e
        · exact (mixed y hy v hv e.symm).symm
        · rw [heq₂ v hv, heq₂ w hw] at e
          rw [hinj (hVU hv) (hVU hw) e]
      preservesAt_chart := fun _ x hx => by
        rcases hx with hx | hx
        · exact (T.preservesAt_chart hne x hx.1.1).congr_of_eventuallyEq (hev₁ x hx).symm
        · obtain ⟨v, hv, rfl⟩ := hx
          exact (Manifold.Orientation.PreservesAt.comp (g := χ) ((hQ v hv).symm ▸ hpos v (hVU hv))
            (hQpos v hv) ((hQ v hv).symm ▸ (hχd v hv).mdifferentiableAt (by simp))
            ((hQloc v hv).mdifferentiableAt (by simp))).congr_of_eventuallyEq
              (hev₂ _ (mem_image_of_mem P hv)).symm
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := T.bottom_end a ha
        exact ⟨p, hp, hVne.image P |>.mono subset_union_right,
          hends he W.isLocalDiffeomorph_inCollar.contMDiff.continuous fun y => hbd (.inl y)⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, he⟩ := T.marks_bottom p hp
        exact ⟨a, ha, hVne.image P |>.mono subset_union_right,
          hends he W.isLocalDiffeomorph_inCollar.contMDiff.continuous fun y => hbd (.inl y)⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := T.top_end a ha
        exact ⟨p, hp, hVne.image P |>.mono subset_union_right,
          hends he W.isLocalDiffeomorph_outCollar.contMDiff.continuous fun y => hbd (.inr y)⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, he⟩ := T.marks_top p hp
        exact ⟨a, ha, hVne.image P |>.mono subset_union_right,
          hends he W.isLocalDiffeomorph_outCollar.contMDiff.continuous fun y => hbd (.inr y)⟩ }
  have hne' : T'.nhd.Nonempty := hVne.image P |>.mono subset_union_right
  refine ⟨T', Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_), hne', subset_rfl,
    fun _ v hv => ⟨Or.inr (mem_image_of_mem P hv), heq₂ v hv⟩⟩
  · rw [T'.mem_figure_fst_iff, T.mem_figure_fst_iff]
    have key : ∀ w ∈ T.diagram.figure.1, w.1 ∈ openCube → pushPoint φ' w = pushPoint φ w := by
      rintro w ⟨r, s, hs, a, -, b, -, c, rfl⟩ hc
      exact DGGPR.pushPoint_congr _
        (hev₁ _ (hsub ⟨T.diagram.strand_mem_support r hs, hc⟩))
    constructor
    · rintro ⟨h, w, hw, hc, e⟩
      exact ⟨hne, w, hw, hc, (key w hw hc).symm.trans e⟩
    · rintro ⟨h, w, hw, hc, e⟩
      exact ⟨hne', w, hw, hc, (key w hw hc).trans e⟩
  · rw [T'.mem_figure_snd_iff, T.mem_figure_snd_iff]
    have key : ∀ w ∈ T.diagram.figure.2, φ' ∘ w.1 = φ ∘ w.1 := by
      rintro w ⟨c, rfl⟩
      exact funext fun q => heq₁ _ (hsub
        ⟨T.diagram.plaque_mem_support c q.2, T.diagram.plaque_mem_openCube c q q.2⟩)
    constructor
    · rintro ⟨h, w, hw, e, hs⟩
      exact ⟨hne, w, hw, e, key w hw ▸ hs⟩
    · rintro ⟨h, w, hw, e, hs⟩
      exact ⟨hne', w, hw, e, (key w hw).symm ▸ hs⟩

end CobordismGraph

end DGGPR

end
