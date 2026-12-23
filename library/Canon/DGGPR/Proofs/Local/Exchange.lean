/-
The contents of a cube of a ribbon graph in a bordism replaced by another picture.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.CubeRedraw
import Canon.DGGPR.Proofs.Local.UprightCube
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.RibbonDiagram.Compressible

/-!
# Exchanging the contents of a cube in a bordism

A ribbon graph in a bordism shows in an oriented cube a picture that can be pressed into every
neighbourhood of it.  Then there is a graph that shows in the cube any other picture between the
same rows and agrees with the given graph outside the cube.

## Main results

* `DGGPR.Spanning.exists_exchange`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter FurtherTheory.Orbifold

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- An injective map that fixes the points outside a part of `A` keeps the points of `A` in `A`, and
the others outside. -/
theorem mem_iff_of_fix {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Function.Injective f)
    {K A : Set (ℝ × ℝ × ℝ)} (hKA : K ⊆ A) (hfix : ∀ x ∉ K, f x = x) {x : ℝ × ℝ × ℝ} :
    f x ∈ A ↔ x ∈ A := by
  refine ⟨fun h => by_contra fun hx => hx (hfix x (fun h' => hx (hKA h')) ▸ h),
    fun h => by_contra fun hx => hx ?_⟩
  rwa [hf (hfix _ fun h' => hx (hKA h'))]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {β : ℝ × ℝ × ℝ → W.carrier}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Every figure is the image of a figure under a given diffeomorphism of space. -/
theorem exists_map_eq (κ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hκ : ∀ x, 0 < det3 (fderiv ℝ κ x (1, 0, 0)) (fderiv ℝ κ x (0, 1, 0)) (fderiv ℝ κ x (0, 0, 1)))
    (E : Figure C) :
    ∃ G : Figure C, G.map κ = E ∧ (∀ z, z ∈ G.1 ↔
      (κ z.1, fderiv ℝ κ z.1 z.2.1, fderiv ℝ κ z.1 z.2.2.1, z.2.2.2) ∈ E.1) ∧
        ∀ w, w ∈ G.2 ↔ (κ ∘ w.1, w.2) ∈ E.2 := by
  refine ⟨((fun z => (κ z.1, fderiv ℝ κ z.1 z.2.1, fderiv ℝ κ z.1 z.2.2.1, z.2.2.2)) ⁻¹' E.1,
    (fun w => (κ ∘ w.1, w.2)) ⁻¹' E.2), Prod.ext (image_preimage_eq _ fun z => ?_)
      (image_preimage_eq _ fun w => ?_), fun z => Iff.rfl, fun w => Iff.rfl⟩
  · obtain ⟨x, hx⟩ := κ.surjective z.1
    have hs : Function.Surjective (fderiv ℝ κ x) :=
      LinearMap.surjective_of_injective (f := (fderiv ℝ κ x).toLinearMap)
        (injective_of_det3_pos _ (hκ x))
    obtain ⟨u, hu⟩ := hs z.2.1
    obtain ⟨v, hv⟩ := hs z.2.2.1
    exact ⟨(x, u, v, z.2.2.2), Prod.ext hx (Prod.ext hu (Prod.ext hv rfl))⟩
  · exact ⟨(κ.symm ∘ w.1, w.2), Prod.ext (funext fun q => κ.apply_symm_apply _) rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An oriented cube moved in itself is an oriented cube. -/
theorem isOrientedCube_comp (hβ : IsOrientedCube W.orientation β)
    (m : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) {K : Set (ℝ × ℝ × ℝ)}
    (hK : K ⊆ openCube) (hfix : ∀ x ∉ K, m x = x)
    (hm : ∀ x, 0 < det3 (fderiv ℝ m x (1, 0, 0)) (fderiv ℝ m x (0, 1, 0))
      (fderiv ℝ m x (0, 0, 1))) : IsOrientedCube W.orientation (β ∘ m) :=
  ⟨hβ.1.comp m.contMDiff, fun p => (hβ.2.1 (m p)).comp (preservesAt_space_of_det3_pos (hm p))
    ((hβ.1 _).mdifferentiableAt (by simp)) (m.mdifferentiable (by simp) p),
    hβ.2.2.comp m.injective.injOn fun _ =>
      (mem_iff_of_fix m.injective (hK.trans openCube_subset_Icc) hfix).2⟩

/-- The part of a cube that lies in the chart of a graph. -/
def chartPart (T : CobordismGraph (S := S) (S' := S') W) (β : ℝ × ℝ × ℝ → W.carrier) :
    Set (ℝ × ℝ × ℝ) :=
  {p | ∃ h, β p ∈ T.chart h '' (T.nhd ∩ openCube)}

/-- This part is open. -/
theorem isOpen_chartPart (T : CobordismGraph (S := S) (S' := S') W) (hβ : Continuous β) :
    IsOpen (chartPart T β) := by
  have e : chartPart T β = ⋃ h, β ⁻¹' (T.chart h '' (T.nhd ∩ openCube)) := by
    ext p
    simp [chartPart]
  rw [e]
  exact isOpen_iUnion fun h => (Manifold.isOpen_image_of_isLocalDiffeomorphAt
    (T.isOpen_nhd.inter isOpen_openCube) fun z hz => (isLocalDiffeomorphAt_chart T.isOpen_nhd
      (T.contMDiffOn_chart h) (T.preservesAt_chart h) hz.1).1).preimage hβ

/-- The picture that a graph shows in a cube lies in its chart. -/
theorem mem_chartPart {T : CobordismGraph (S := S) (S' := S') W} {K : Set W.carrier} {E : Figure C}
    (hT : ManifoldFigure.part T.figure K = Figure.image (𝓡∂ (2 + 1)) β E) :
    (∀ z ∈ E.1, z.1 ∈ chartPart T β) ∧ ∀ w ∈ E.2, ∀ q, w.1 q ∈ chartPart T β := by
  refine ⟨fun z hz => ?_, fun w hw q => ?_⟩
  · obtain ⟨h, w, hw, hwc, e⟩ := (T.mem_figure_fst_iff _).1
      ((congrArg Prod.fst hT).ge ⟨z, hz, rfl⟩).1
    exact ⟨h, w.1, ⟨T.mem_nhd_of_mem_figure hw hwc, hwc⟩, congrArg Sigma.fst e⟩
  · obtain ⟨h, w₀, hw₀, -, hs⟩ := (T.mem_figure_snd_iff (β ∘ w.1, w.2)).1
      ((congrArg Prod.snd hT).ge ⟨w, hw, rfl, .refl _⟩).1
    obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q)
    refine ⟨h, w₀.1 q', ⟨T.mem_nhd_of_mem_coupon hw₀ q', ?_⟩, hq'⟩
    obtain ⟨c, rfl⟩ := hw₀
    exact T.diagram.plaque_mem_openCube c q' q'.2

/-- A compact part of a cube that lies in the chart of a graph is drawn there by a map of space. -/
theorem exists_draws (T : CobordismGraph (S := S) (S' := S') W)
    (hβ : IsOrientedCube W.orientation β) {N : Set (ℝ × ℝ × ℝ)} (hN : IsCompact N)
    (h : T.nhd.Nonempty) (hV : N ⊆ chartPart T β) : ∃ Q, T.Draws h β Q N := by
  set O := T.nhd ∩ openCube
  have hVo := isOpen_chartPart T hβ.1.continuous
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Function.invFunOn (T.chart h) O ∘ β
  have hf : ∀ x ∈ chartPart T β, f x ∈ O ∧ T.chart h (f x) = β x := fun x ⟨_, hx⟩ =>
    ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hfs : ContDiffOn ℝ ∞ f (chartPart T β) := fun x hx => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (Function.invFunOn (T.chart h) O) (T.chart h (f x)) :=
      Manifold.isLocalDiffeomorphAt_invFunOn (T.isOpen_nhd.inter isOpen_openCube)
        ((T.injOn_chart h).mono inter_subset_left) (hf x hx).1 (isLocalDiffeomorphAt_chart
          T.isOpen_nhd (T.contMDiffOn_chart h) (T.preservesAt_chart h) (hf x hx).1.1).1
    rw [(hf x hx).2] at h1
    exact (h1.contMDiffAt.comp x (hβ.1 x)).contDiffAt.contDiffWithinAt
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hN hVo hV
  refine ⟨fun x => χ x • f x, DiracSystem.contDiff_smul_of_contDiffOn hVo hχ ?_ hfs, fun hp => ?_⟩
  · have hs : Function.support χ ⊆ K := fun x hx => by_contra fun hn => hx (hχ0 x hn)
    exact (closure_minimal hs hK.isClosed).trans hKV
  · filter_upwards [hVo.mem_nhds (hV hp), eventually_nhdsSet_iff_forall.1 hχ1 _ hp] with q hq hq'
    rw [hq', one_smul]
    exact ⟨(hf q hq).1.1, (hf q hq).1.2, (hf q hq).2⟩

/-- A picture in a cube that was moved in itself can be moved back. -/
theorem exists_graph_of_comp (hβ : IsOrientedCube W.orientation β)
    (κ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hKo : K ⊆ openCube) (hfix : ∀ x ∉ K, κ x = x)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ κ x (1, 0, 0)) (fderiv ℝ κ x (0, 1, 0))
      (fderiv ℝ κ x (0, 0, 1))) {rest : BordismFigure C W.carrier}
    (h₁ : ∀ z ∈ rest.1, z.1 ∉ β '' Icc 0 1)
    (h₂ : ∀ w ∈ rest.2, Disjoint (range w.1) (β '' Icc 0 1)) {F : Figure C}
    (hF : ∀ z ∈ F.1, z.1 ∈ Icc 0 1) (hF' : ∀ w ∈ F.2, ∀ q, w.1 q ∈ Icc 0 1)
    (T : CobordismGraph (S := S) (S' := S') W)
    (hT : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) (β ∘ κ) F) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) β F := by
  obtain ⟨U, hU, hIU, hinj⟩ := exists_open_injOn hβ.1 hβ.2.1 isCompact_Icc hβ.2.2
  have hKI := hKo.trans openCube_subset_Icc
  obtain ⟨H, hH, hHβ, hκU, hHid⟩ := exists_chartDiffeo hU hβ.1.contMDiffOn hinj
    (fun p _ => hβ.2.1 p) κ hdet hK (hKI.trans hIU) hfix
  have hκd : Differentiable ℝ κ := κ.contMDiff.contDiff.differentiable (by simp)
  have e := map_sup_figureImage hU hβ.1.contMDiffOn hκd hκU hK (hKI.trans hIU) H hHβ hHid rest
    (fun z hz h => h₁ z hz (image_mono hKI h))
    (fun w hw q h => disjoint_left.1 (h₂ w hw) (mem_range_self q) (image_mono hKI h)) F
    (fun z hz => hIU (hF z hz)) fun w hw q => hIU (hF' w hw q)
  rw [figureImage_map (fun z _ => (hβ.1 _).mdifferentiableAt (by simp)) hκd, ← hT] at e
  refine ⟨T.map H.symm hH.symm, ?_⟩
  rw [CobordismGraph.figure_map, ← e, BordismFigure.map_map_eq _ _ _
    (H.mdifferentiable (by simp)) (H.symm.mdifferentiable (by simp)),
    show ⇑H.symm ∘ ⇑H = id from funext H.symm_apply_apply, BordismFigure.map_id_eq]

variable {X Y : FreeMonoidalCategory (C × Bool)}

/-- **The contents of a cube exchanged.** -/
theorem exists_exchange (T : CobordismGraph (S := S) (S' := S') W)
    (hβ : IsOrientedCube W.orientation β) {E : RibbonDiagramB C X Y} (hE : E.IsCompressible)
    (hT : ManifoldFigure.part T.figure (β '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) β E.figure) (F : RibbonDiagramB C X Y) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      ManifoldFigure.part T'.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β F.figure ∧
        ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
          ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ := by
  obtain ⟨D, hD⟩ := F.isDrawn
  obtain ⟨DE, hDE⟩ := E.isDrawn
  obtain ⟨δ₁, hδ₁, hs⟩ := D.exists_isStraightOff
  obtain ⟨δ₂, hδ₂, hp⟩ := D.exists_isCollarPush
  obtain ⟨η, ⟨hη, hη'⟩, k, ⟨K, hK, hKo, hkfix⟩, hkd, hkV, hkE, hkE'⟩ :=
    hE _ (isOpen_chartPart T hβ.1.continuous) (mem_chartPart hT).1 (mem_chartPart hT).2
      (min (min (δ₁ / 4) δ₂) (1 / 8)) (by positivity)
  obtain ⟨⟨hη₁, hη₂⟩, hη8⟩ := (lt_min_iff.1 hη').imp_left lt_min_iff.1
  obtain ⟨b, hb⟩ := hp η ⟨hη, hη₂⟩
  have hc : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ innerCube η := by
    have h : (1 / 2 : ℝ) ∈ Icc η (1 - η) := ⟨by linarith, by linarith⟩
    exact ⟨h, h, h⟩
  -- the middle of the cube drawn in the chart, with upright coupons
  have hβk := isOrientedCube_comp hβ k hKo hkfix hkd
  obtain ⟨h, -⟩ := hkV _ hc
  obtain ⟨Q, hQ⟩ := exists_draws T hβk (isCompact_innerCube η) h hkV
  obtain ⟨m, ⟨L, hL, hLμ, hmfix⟩, hmd, hup⟩ := exists_upright hQ.contDiff (hQ.det_pos hβk hc)
    (μ := 2 * η) (μ' := 3 * η) (by linarith) (by linarith) D (hs (3 * η) (by linarith)).2
  have hLη : L ⊆ innerCube η :=
    hLμ.trans (interior_subset.trans (innerCube_subset_innerCube (by linarith)))
  have hLo : L ⊆ openCube := hLη.trans (innerCube_subset_openCube hη)
  have hQm : T.Draws h ((β ∘ k) ∘ m) (Q ∘ m) (innerCube η) :=
    ⟨hQ.contDiff.comp m.contMDiff.contDiff, fun hp => m.continuous.continuousAt.eventually
      (hQ.eventually ((mem_iff_of_fix m.injective hLη hmfix).2 hp))⟩
  -- the whole move of the cube
  set κ := m.trans k with hκ
  have hκx : ∀ x, κ x = k (m x) := fun x => rfl
  have hKL : K ∪ L ⊆ openCube := union_subset hKo hLo
  have hκfix : ∀ x ∉ K ∪ L, κ x = x := fun x hx => by
    rw [hκx, hmfix x fun h => hx (Or.inr h), hkfix x fun h => hx (Or.inl h)]
  have hκd : Differentiable ℝ κ := κ.contMDiff.contDiff.differentiable (by simp)
  have hκdet : ∀ x, 0 < det3 (fderiv ℝ κ x (1, 0, 0)) (fderiv ℝ κ x (0, 1, 0))
      (fderiv ℝ κ x (0, 0, 1)) := fun x => by
    rw [show ⇑κ = k ∘ m from rfl, fderiv_comp x (k.contMDiff.contDiff.differentiable (by simp) _)
      (m.contMDiff.contDiff.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (hkd _) (hmd x)
  have hκI : ∀ {x}, κ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    mem_iff_of_fix κ.injective (hKL.trans openCube_subset_Icc) hκfix
  have himg : (β ∘ k) ∘ m '' Icc 0 1 = β '' Icc 0 1 := by
    rw [show (β ∘ k) ∘ m = β ∘ κ from rfl, image_comp]
    refine congrArg _ (Subset.antisymm (image_subset_iff.2 fun x hx => hκI.2 hx) fun x hx =>
      ⟨κ.symm x, hκI.1 (by rwa [κ.apply_symm_apply]), κ.apply_symm_apply x⟩)
  -- the contents of the moved cube
  obtain ⟨G, hGE, hG1, hG2⟩ := exists_map_eq κ hκdet E.figure
  have hGoff : G.IsStraightOff (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y) (2 * η) := by
    refine ⟨fun z hz hz' => ?_, fun w hw q => ?_⟩
    · have e : ⇑κ =ᶠ[𝓝 z.1] k := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hz' (interior_subset (hLμ h))]
          with x hx
        rw [hκx, hmfix x hx]
      rw [hG1, e.self_of_nhds, e.fderiv_eq,
        hkE z hz fun h => hz' (interior_subset (interior_innerCube _ ▸ h))]
      exact exists_congr fun top => by cases top <;> rfl
    · obtain ⟨y, hy, e⟩ := hkE' _ ((hG2 w).1 hw) q
      rw [← interior_innerCube] at hy
      exact (mem_iff_of_fix m.injective hLμ hmfix).1 (k.injective e ▸ hy)
  -- the new graph
  set rest := ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ with hrest
  have h₁ : ∀ z ∈ rest.1, z.1 ∉ β '' Icc 0 1 := fun z hz => hz.2
  have h₂ : ∀ w ∈ rest.2, Disjoint (range w.1) (β '' Icc 0 1) := fun w hw => by
    by_contra hn
    obtain ⟨w₀, hw₀, -, hs⟩ := (congrArg Prod.snd hT).le
      (show w ∈ (ManifoldFigure.part T.figure (β '' Icc 0 1)).2 from
        ⟨hw.1, not_disjoint_iff_nonempty_inter.1 hn⟩)
    obtain ⟨x, hx, hx'⟩ := hw.2
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact hx' (mem_image_of_mem β (DE.mem_Icc_of_mem_figure.2 w₀ (hDE ▸ hw₀) q))
  obtain ⟨T₂, hT₂⟩ := CobordismGraph.exists_redrawn (E := G) (rest := rest)
    (isOrientedCube_comp hβk m hLo hmfix hmd) hη hQm hGoff
    (fun z hz => hκI.1 (DE.mem_Icc_of_mem_figure.1 _ (hDE ▸ (hG1 z).1 hz))) (by rwa [himg])
    (by rwa [himg]) (by
      rw [show (β ∘ k) ∘ m = β ∘ κ from rfl,
        ← figureImage_map (fun z _ => (hβ.1 _).mdifferentiableAt (by simp)) hκd, hGE, ← hT,
        part_compl_sup_part]) (hs (2 * η) (by linarith)) hb hup
  obtain ⟨T', hT'⟩ := exists_graph_of_comp hβ κ (hK.union hL) hKL hκfix hκdet h₁ h₂
    D.mem_Icc_of_mem_figure.1 D.mem_Icc_of_mem_figure.2 T₂ hT₂
  obtain ⟨h, h'⟩ := ManifoldFigure.part_sup (F₀ := rest)
    (F := Figure.image (𝓡∂ (2 + 1)) β D.figure) (K := β '' Icc 0 1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem β (D.mem_Icc_of_mem_figure.1 z hz))
    (by
      rintro w ⟨w₀, hw₀, -, hs⟩
      rw [hs.range_eq]
      rintro _ ⟨q, rfl⟩
      exact mem_image_of_mem β (D.mem_Icc_of_mem_figure.2 w₀ hw₀ q))
    (fun z hz hz' => absurd hz' hz.2) h₂
  exact ⟨T', by rw [hT', h, hD], by rw [hT', h', hrest, part_part_of_subset _ subset_rfl]⟩

end DGGPR.Spanning

end
