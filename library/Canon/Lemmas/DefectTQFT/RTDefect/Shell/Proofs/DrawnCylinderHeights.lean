/-
Changes of heights in a cylinder over a sphere in which a ribbon graph is drawn.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Time
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.Ribbonisation
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.RibbonGraph.StackProfile

/-!
# Heights in drawn cylinders

A ribbon graph between two rows of points consists of vertical ribbons near its ends.  So its
heights may be changed when it is drawn in a cylinder, and the collars of the cylinder stay.

## Main results

* `CGP.IsCylinderMap.exists_changeHeights`: changes of heights in a cylinder.
* `DefectTQFT.RTDefect.isDrawnCylinder_drawnCylinder`: the cylinder with a graph.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR Filter Function Supplements
  MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- The heights in a cylinder may be changed away from its ends. -/
theorem _root_.CGP.IsCylinderMap.exists_changeHeights {m : ℕ}
    {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N} {f : M.carrier → N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : CGP.IsCylinderMap W f ψ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t)
    (k0 : ∀ᶠ t in 𝓝 0, κ t = t) (k1 : ∀ᶠ t in 𝓝 1, κ t = t) :
    ∃ ψ' : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier),
      CGP.IsCylinderMap W f ψ' ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        ψ'.symm (projIcc 0 1 zero_le_one t, x) = ψ.symm (projIcc 0 1 zero_le_one (κ t), x) := by
  obtain ⟨K, -, hK⟩ := ComplementaryLemmas.OpenCellular.exists_diffeomorph_mul_eq (g := κ)
    hκ.contDiffOn (fun t ht => by
      rw [(hκ.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
      exact hκ' t) k0.self_of_nhds
  have hK (t : Icc (0 : ℝ) 1) : (K t : ℝ) = κ t := by
    have := hK t
    rwa [k1.self_of_nhds, one_mul] at this
  obtain ⟨δ₀, hδ₀, k0⟩ := Metric.eventually_nhds_iff.1 k0
  obtain ⟨δ₁, hδ₁, k1⟩ := Metric.eventually_nhds_iff.1 k1
  have hK' (t : Icc (0 : ℝ) 1) (ht : κ t = t) : K.symm t = t :=
    K.injective ((K.apply_symm_apply t).trans (Subtype.ext ((hK t).trans ht)).symm)
  have hK₀ (t : Icc (0 : ℝ) 1) (ht : (t : ℝ) < δ₀) : K.symm t = t := hK' t (k0 (by
    rwa [Real.dist_0_eq_abs, abs_of_nonneg t.2.1]))
  have hK₁ (t : Icc (0 : ℝ) 1) (ht : 1 - (t : ℝ) < δ₁) : K.symm t = t := hK' t (k1 (by
    rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 t.2.2)]))
  have hor : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) K.symm :=
    Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) _ K.symm
      (D := univ) (C := {u : Icc (0 : ℝ) 1 | δ₀ ≤ (u : ℝ)}) isPreconnected_univ
      (isClosed_le continuous_const continuous_subtype_val) (subset_univ _)
      (fun u hu => hK₀ u (not_le.1 hu)) (x₀ := 0) (mem_univ _) (not_le.2 hδ₀)
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  refine ⟨ψ.trans (K.symm.prodCongr (Diffeomorph.refl (𝓡 m) N.carrier ∞)), ⟨?_, min ε (min δ₀ δ₁),
    lt_min hε (lt_min hδ₀ hδ₁), fun p hp => ?_, fun p hp => ?_⟩, fun t ht x => ?_⟩
  · exact ho.diffeomorph_trans (Manifold.Orientation.Preserves.prodMap hor
      (Manifold.Orientation.Preserves.id _) (K.symm.mdifferentiable (by simp)) mdifferentiable_id)
  · obtain ⟨h₁, h₂⟩ := hin p (hp.trans_le (min_le_left _ _))
    have hp₀ : 0 ≤ p.1.1 0 := p.1.2
    exact ⟨(congrArg Subtype.val (hK₀ _ (h₁.trans_lt ((div_le_self hp₀ (by linarith)).trans_lt
      (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))))))).trans h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hout p (hp.trans_le (min_le_left _ _))
    have hp₀ : 0 ≤ p.1.1 0 := p.1.2
    have h₃ : 1 - ((ψ (W.outCollar p)).1 : ℝ) ≤ p.1.1 0 := by
      rw [h₁, sub_sub_cancel]
      exact div_le_self hp₀ (by linarith)
    exact ⟨(congrArg Subtype.val (hK₁ _ (h₃.trans_lt (hp.trans_le ((min_le_right _ _).trans
      (min_le_right _ _)))))).trans h₁, h₂⟩
  · refine congrArg (fun s => ψ.symm (s, x)) (Subtype.ext ?_)
    show (K (projIcc 0 1 zero_le_one t) : ℝ) = _
    have hm := (strictMono_of_deriv_pos hκ').monotone
    have h0 : κ 0 = 0 := k0 (by simpa using hδ₀)
    have h1 : κ 1 = 1 := k1 (by simpa using hδ₁)
    rw [hK, projIcc_of_mem _ ht, projIcc_of_mem _ ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩]

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {X Y : FreeMonoidalCategory (B × Bool)}

omit [MonoidalCategory B] [RightRigidCategory B] in
/-- A figure at new heights in a cylinder. -/
theorem _root_.Supplements.PlaneDisc.image_openPart_heightMap
    {F : BordismB.ClosedOrientedManifold 2} (d : PlaneDisc F) (T : Figure B) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t) (h0 : κ 0 = 0) (h1 : κ 1 = 1) :
    Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart κ) (openPart T) =
      Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart id) (openPart (T.map (heightMap κ))) := by
  have hm := strictMono_of_deriv_pos hκ'
  have hI (t : ℝ) : κ t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
    rw [mem_Ioo, ← h0, hm.lt_iff_lt, ← h1, hm.lt_iff_lt, h0, h1, mem_Ioo]
  have h : openPart (T.map (heightMap κ)) = (openPart T).map (heightMap κ) := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨⟨w, hw, rfl⟩, hc⟩
      exact ⟨w, ⟨hw, hc.1, (hI _).1 hc.2⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hc.1, (hI _).2 hc.2⟩
  rw [h, LatticeConjectures.Skein.image_map_of_mdifferentiableAt _ (fun z hz => ?_)
    fun z _ => (contDiff_heightMap hκ).differentiable (by simp) z.1]
  · rfl
  · exact (d.contMDiffAt_cylinderPoint ((hI _).2 hz.2.2)).mdifferentiableAt (by simp)

/-- **The cylinder with a graph** is a drawn cylinder. -/
theorem isDrawnCylinder_drawnCylinder (U : RibbonDiagramB B X Y) : IsDrawnCylinder U
    (SurfaceIso.refl (faceSphere (RibbonDiagramB.boundary Y))).toDiffeomorph (drawnCylinder U) := by
  obtain ⟨D, hD⟩ := U.isDrawn
  obtain ⟨DY, hDY⟩ := (RibbonDiagramB.id Y).isDrawn
  have hβ := exists_isCylinderReparam.choose_spec
  set β := exists_isCylinderReparam.choose
  obtain ⟨hα, hα', hαm⟩ := invFun_isCylinderReparam hβ
  have hst : D.IsStack DY (drawing (U.comp (.id Y))) := by
    have h : (drawing (U.comp (.id Y))).figure = U.figure.map (squeeze false) ⊔
      (RibbonDiagramB.id Y).figure.map (squeeze true) := figure_drawing _
    rw [← hD, ← hDY] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have h0 : invFun β 0 = 0 := by simpa [hβ.apply_zero] using hβ.invFun_apply 0
  have h1 : invFun β 1 = 1 := by simpa [hβ.apply_one] using hβ.invFun_apply 1
  obtain ⟨κ, hκ, hκ', k0, k1, e⟩ := hst.exists_map_heightMap hDY hα hα'
    (fun t => ⟨β t, hβ.invFun_apply t⟩) h0 h1
  obtain ⟨ψ, hψ, h⟩ := (CGP.isCylinderMap_cylinder
    (ClosedOrientedManifold.sphere 2)).exists_changeHeights hκ hκ' k0 k1
  refine ⟨ψ, hψ, (PlaneDisc.figure_cylinderGraph StereoSphere.extended faceDisc hβ _).trans
    ((faceDisc.image_openPart_heightMap _ hα hα' h0 h1).trans ?_), rfl⟩
  rw [e, ← faceDisc.image_openPart_heightMap _ hκ hκ' k0.self_of_nhds k1.self_of_nhds, hD]
  refine (FurtherTheory.FRSCorrelator.image_congr_of_eventuallyEq (fun z hz => ?_)
    fun w hw q => ?_).symm
  · filter_upwards [isOpen_layer.mem_nhds (openCube_subset_layer hz.2)] with p hp
    exact h _ (Ioo_subset_Icc_self hp) _
  · exact h _ (Ioo_subset_Icc_self (D.figure_subset_cube.2 w (hD ▸ hw) q).2) _

end DefectTQFT.RTDefect

end
