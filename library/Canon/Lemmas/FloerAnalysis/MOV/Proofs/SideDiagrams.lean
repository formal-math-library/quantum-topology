/-
A stage at a side is a diagram of the manifold.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Bridge.Proofs.Heegaard.Stable.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.ChartCrossing
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CutDiscs
import Canon.Lemmas.FloerAnalysis.SURG.AxesChart

/-!
# Stages at sides are diagrams of the manifold

A side is carried by flows from the low side of a node, so its closure and its complement are a
Heegaard splitting with the frontier of the side as surface and the carried collar as product
neighbourhood.  The discs of a placed diagram give attaching discs, its orientation is that of
the frontier with the normal out of the side last, and so a stage at a side is a diagram of the
manifold: this is inverse to `FloerAnalysis.MOV.Stage.ofDiagram`.

## Main results

* `FloerAnalysis.MOV.IsPlaced.preserves_collar`: the collar of a placed diagram is oriented.
* `FloerAnalysis.MOV.IsPlaced.exists_sideCollar`: the collar of a diagram placed at a side.
* `FloerAnalysis.MOV.Stage.IsCarried.isSide`, `FloerAnalysis.MOV.Stage.IsBendStep.isSide`.
* `FloerAnalysis.MOV.Stage.isComplexHeegaardDiagram`: a stage at a side is a diagram.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : Canon.ClosedOrientedManifold 3} {D : PointedDiagram} {K U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- A product neighbourhood of the surface of a placed diagram with the side at the negative
heights carries the complex orientation followed by that of the line to that of the manifold. -/
theorem IsPlaced.preserves_collar [ConnectedSpace D.Surface] (hpl : IsPlaced D K U e)
    {oS : _root_.Manifold.Orientation 𝓘(ℝ, ℂ) D.Surface}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {C : D.Surface × ℝ → M.carrier}
    (hC : IsLocalDiffeomorph ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hCe : ∀ x, C (x, 0) = e x) (hU : ∀ p t, C (p, t) ∈ U ↔ t < 0) :
    (oS.prod Diag.lineOrientation).Preserves (_root_.Manifold.Orientation.ofOther M.orientation)
      C := by
  set o := _root_.Manifold.Orientation.ofOther M.orientation
  have hd : ∀ z, Bijective (mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) C z) := fun z => by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC z) (by simp)]
    exact ((hC z).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hs : ContMDiff ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) 1 C := hC.contMDiff.of_le (by simp)
  obtain ⟨x⟩ : Nonempty D.Surface := inferInstance
  set q : D.Surface × ℝ := (x, 0) with hq
  set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) C q with hA
  have hCd := (hC.mdifferentiable (by simp) q).hasMFDerivAt
  -- the height of the collar near the surface
  let h : M.carrier → ℝ := fun y => ((hC q).localInverse y).2
  have hGC := (hC q).localInverse_eventuallyEq_left (n := ∞)
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (C q) :=
    mdifferentiableAt_snd.comp (C q) ((hC q).localInverse_mdifferentiableAt (by simp))
  have hside : ∀ᶠ y in 𝓝 (C q), y ∈ U ↔ h y < 0 := by
    filter_upwards [(hC q).localInverse_eventuallyEq_right] with y hy
    conv_lhs => rw [← show C ((hC q).localInverse y) = y from hy]
    exact hU _ _
  have hdh : ∀ w, differential (𝓡 3) 𝓘(ℝ, ℝ) h (C q) (A w) = w.2 := by
    intro w
    have h1 : HasMFDerivAt ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : D.Surface × ℝ → ℝ) q
        ((differential (𝓡 3) 𝓘(ℝ, ℝ) h (C q)).comp A) :=
      (hh.hasMFDerivAt.comp q hCd).congr_of_eventuallyEq
        (hGC.mono fun p hp => (congrArg Prod.snd hp).symm)
    exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 (hasMFDerivAt_snd q)) w).trans rfl
  have hhor : ∀ a, differential 𝓘(ℝ, ℂ) (𝓡 3) e x a = A (a, 0) := fun a => by
    have hd' : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun p => C (p, 0)) x
        (A.comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) :=
      hCd.comp x ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) x).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) x))
    rw [funext hCe] at hd'
    exact DFunLike.congr_fun hd'.mfderiv a
  have hCq : C q = e x := hCe x
  have hpos := hpl.oriented x (A (0, 1))
    ⟨h, hCq ▸ hh, hCq ▸ hside, by rw [← hCq, hdh]; exact one_pos⟩
  -- the collar preserves the orientation at the point
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by rw [hn']; norm_num⟩⟩
  let ox : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := M.orientation.orient (C q)
  set b : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hb
  set B := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr hn'.symm)).adjustToOrientation ox
  have hox : B.orientation = ox := Basis.orientation_adjustToOrientation _ _
  set bM : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := B.reindex (finCongr hn')
  have hBM : bM.reindex (finCongr hn'.symm) = B := Basis.eq_of_apply_eq fun i => by simp [bM]
  have hdet : 0 < bM.det fun i => A (b i) := by
    have hfr : IsPositiveFrame B.orientation fun i => ![A (1, 0), A (Complex.I, 0), A (0, 1)]
        (Fin.cast finrank_euclideanSpace_fin i) := by
      rw [hox]
      show IsPositiveFrame (M.orientation.orient (C q)) _
      rw [hCq, ← hhor, ← hhor]
      exact hpos
    have := (Canon.Basis.isPositiveFrame_orientation B).1 hfr
    rw [show bM.det (fun i => A (b i)) = B.det ((fun i => A (b i)) ∘ finCongr hn') by
      simp [bM, Basis.det_reindex],
      show (fun i => A (b i)) = ![A (1, 0), A (Complex.I, 0), A (0, 1)] by
        funext i; fin_cases i <;> simp [hb, finSumFinEquiv, Fin.addCases]]
    exact this
  obtain ⟨L, hL, hLo⟩ : (oS.prod Diag.lineOrientation).PreservesAt o C q := by
    let L := LinearEquiv.ofBijective A.toLinearMap (hd q)
    refine ⟨L, fun _ => rfl, ?_⟩
    have h' := (_root_.Manifold.reindex_map_orientation_eq_iff hn hn' L.finrank_eq b bM L).2 hdet
    rw [hBM, hox] at h'
    rw [Diag.prod_orientation_eq hoS (fun _ => rfl) hn q]
    exact h'
  rcases _root_.Manifold.Orientation.eq_or_eq_neg (oS.prod Diag.lineOrientation)
      (o.comap C hs hd) with h0 | h0
  · exact h0 ▸ _root_.Manifold.Orientation.preserves_comap o C hs hd
  · obtain ⟨L', hL', hLo'⟩ := _root_.Manifold.Orientation.preserves_comap o C hs hd q
    obtain rfl : L' = L := LinearEquiv.ext fun v => (hL' v).trans (hL v).symm
    rw [h0] at hLo
    exact absurd ((Equiv.injective _ ((Equiv.injective _) (hLo.trans hLo'.symm))).symm)
      (Module.Ray.ne_neg_self _)

/-- A side is carried to a side. -/
theorem IsSide.map {φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hφ : IsOrientationPreserving M.orientation M.orientation φ) (h : IsSide U) :
    IsSide (φ '' U) := by
  obtain ⟨N, hN⟩ := h
  have := (isFlowMovableKeeping_empty.2 hN).map φ
  rw [image_empty, ← SplittingNode.lowSide_map (N := N) hφ] at this
  exact ⟨N.map φ hφ, isFlowMovableKeeping_empty.1 this⟩

/-- A diagram placed at a side has a product neighbourhood of its surface over one of the middle
surface. -/
theorem IsPlaced.exists_sideCollar (hpl : IsPlaced D K U e) {N : SplittingNode M}
    (hN : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ (d : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ N.middle.surface.carrier)
      (C : N.middle.surface.carrier × ℝ → M.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ (∀ p t, C (p, t) ∈ closure U ↔ t ≤ 0) ∧
        ∀ x, C (d x, 0) = e x := by
  obtain ⟨f, -, hf, -⟩ := Bridge.Stable.exists_isIsotopyEnd_of_isFlowMovable hN
  set m := N.middle
  have hcl : f '' closure m.lowSide = closure U := by
    rw [← hf]
    exact f.toHomeomorph.image_closure _
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ (f.symm ∘ e) := by
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨f.symm.contMDiff.comp hpl.contMDiff, f.symm.injective.comp hpl.isEmbedding.injective,
        fun x => ?_⟩
    rw [mfderiv_comp x (f.symm.contMDiff.mdifferentiable (by simp) _)
      (hpl.contMDiff.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) f.symm (e x)) ?_ (hpl.injective_mfderiv x)
    rw [← f.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (f.symm.mfderivToContinuousLinearEquiv (by simp) (e x)).injective
  have hrange : range (f.symm ∘ e) = frontier m.lowSide := by
    rw [range_comp, hpl.range_eq, ← hf,
      show f '' m.lowSide = f.toHomeomorph '' m.lowSide from rfl,
      ← f.toHomeomorph.image_frontier, image_image]
    simp
  obtain ⟨d, hd⟩ := exists_diffeomorph_level hemb hrange
  refine ⟨d, f ∘ m.collar, f.isLocalDiffeomorph_diffeomorph_comp_iff.2 m.isLocalDiffeomorph,
    f.injective.comp m.injective, fun p t => ?_, fun p t => ?_,
    fun x => (congrArg f (hd x)).trans (f.apply_symm_apply _)⟩
  · rw [← hf]
    exact f.injective.mem_set_image.trans (Bridge.collar_mem_lowSide_iff m p t)
  · rw [← hcl]
    exact f.injective.mem_set_image.trans (Bridge.collar_mem_closure_lowSide_iff m p t)

namespace Stage

variable {A B : Stage M}

/-- Carrying keeps sides. -/
theorem IsCarried.isSide (h : IsCarried A B) (hA : IsSide A.side) : IsSide B.side := by
  obtain ⟨F, φ, hF, -, hside, -⟩ := h
  exact hside ▸ hA.map (isOrientationPreserving_of_isotopic hF)

/-- A stabilisation in a bend keeps sides. -/
theorem IsBendStep.isSide [ConnectedSpace M.carrier] (h : IsBendStep A B) (hA : IsSide A.side) :
    IsSide B.side := by
  obtain ⟨ψ, q, f, hψ, -⟩ := h
  obtain ⟨N, hN⟩ := hA
  obtain ⟨N', -, hN'⟩ := (isBendOff_iff_exists_isBendChart.2 ⟨ψ, hψ⟩).isBend.exists_node hN
  exact ⟨N', hN'.symm⟩

/-- **A stage at a side is a diagram of the manifold**, with the closure of the side as lower
handlebody. -/
theorem isComplexHeegaardDiagram (X : Stage M) (hX : IsSide X.side) :
    HeegaardFloer.IsComplexHeegaardDiagram
      (_root_.Manifold.Orientation.ofOther M.orientation) X.diagram.genus X.diagram.k
      (closure X.side) X.sideᶜ
      (fun i => X.map ∘ X.diagram.lower (Fin.cast X.diagram.genus_add_k_sub_one i))
      (fun i => X.map ∘ X.diagram.upper (Fin.cast X.diagram.genus_add_k_sub_one i))
      (X.map ∘ X.diagram.w) X.map := by
  obtain ⟨N, hN⟩ := hX
  obtain ⟨D, hk, U, hU, e, hpl⟩ := X
  dsimp only at hN ⊢
  obtain ⟨hsm, hmid⟩ := Bridge.Stable.isSmoothHeegaardSplitting_of_isFlowMovable hN
  obtain ⟨d, C₁, hC₁, hinj₁, hlow, hclosed, hlev⟩ := hpl.exists_sideCollar hN
  have hgen : N.genus = D.genus := by
    have hn := N.middle.isSurfaceOfType.of_homeomorph d.toHomeomorph.symm
    obtain ⟨x⟩ : Nonempty D.Surface := inferInstance
    obtain ⟨a⟩ := D.isOfType.nonempty_addEquiv_abelianization_of_closed x
    obtain ⟨b⟩ := hn.firstHomology x
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    change (N.flow.zeros 1).card = D.genus
    omega
  have hH : Manifold3.IsHeegaardSplitting D.genus (closure U) Uᶜ :=
    hgen ▸ Bridge.isHeegaardSplitting_of_smooth hsm
  have hr : range e = closure U ∩ Uᶜ := hpl.range_eq.trans hmid.symm
  have hdisc := hpl.exists_discs hk d (hgen ▸ N.middle.isSurfaceOfType) hH hr
  have : ConnectedSpace N.middle.surface.carrier := N.middle.connectedSpace
  have : ConnectedSpace D.Surface := d.toHomeomorph.symm.surjective.connectedSpace
    d.toHomeomorph.symm.continuous
  -- the collar over the surface of the diagram
  set C : D.Surface × ℝ → M.carrier := C₁ ∘ Prod.map d id
  have hC : IsLocalDiffeomorph ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    (d.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC₁
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation D.Surface
  have hCo := hpl.preserves_collar hoS hC hlev fun p t => hlow _ t
  have hcs : HeegaardFloer.IsSurfaceComplexStructure
      (_root_.Manifold.Orientation.ofOther M.orientation) D.genus (closure U) Uᶜ e := by
    rw [show e = fun p => C (p, 0) from funext fun p => (hlev p).symm]
    refine Diag.isSurfaceComplexStructure_of_collar _ hoS
      (oR := Diag.lineOrientation) (fun _ => rfl) hC (hinj₁.comp (d.injective.prodMap injective_id))
      hCo hH (fun p t => hclosed _ t) (fun p t => ?_) ?_
    · rw [mem_compl_iff]
      exact (not_congr (hlow _ t)).trans not_lt
    · rw [← hr]
      rintro _ ⟨x, rfl⟩
      exact ⟨x, hlev x⟩
  have hsmooth : ∀ {γ : Circle → D.Surface},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (e ∘ γ) := fun {γ} hγ => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hγ
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hpl.contMDiff.comp h1, hpl.isEmbedding.injective.comp h2, fun u => ?_⟩
    rw [mfderiv_comp u (hpl.contMDiff.mdifferentiable (by simp) _)
      (h1.mdifferentiable (by simp) _)]
    exact (hpl.injective_mfderiv (γ u)).comp (h3 u)
  have hl : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞
      (e ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)) := fun i =>
    hsmooth (D.lower_isSmoothEmbedding _)
  have hu : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞
      (e ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) := fun i =>
    hsmooth (D.upper_isSmoothEmbedding _)
  have hsub : ∀ γ : Circle → D.Surface, range (e ∘ γ) ⊆ closure U ∩ Uᶜ := fun γ =>
    hr ▸ range_comp_subset_range γ e
  have hset : ∀ c : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => e ∘ c (Fin.cast D.genus_add_k_sub_one i)) =
        e '' Manifold3.circleSet c := fun c => by
    rw [← Manifold3.circleSet_comp]
    exact (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (e ∘ c i)
  have hsurf : closure U ∩ Uᶜ = e '' univ := by rw [image_univ, hr]
  have hdiff : ∀ s : Set D.Surface, (closure U ∩ Uᶜ) \ e '' s = e '' sᶜ := fun s => by
    rw [hsurf, ← image_sdiff hpl.isEmbedding.injective, compl_eq_univ_sdiff]
  have hcomp : ∀ c : Fin D.d → Circle → D.Surface,
      (∀ p ∉ ⋃ i, range (c i), ∃! m, D.w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      ∀ y ∈ (closure U ∩ Uᶜ) \
          Manifold3.circleSet (fun i => e ∘ c (Fin.cast D.genus_add_k_sub_one i)),
        ∃! m, (e ∘ D.w) m ∈ connectedComponentIn ((closure U ∩ Uᶜ) \
          Manifold3.circleSet fun i => e ∘ c (Fin.cast D.genus_add_k_sub_one i)) y := by
    intro c hc y hy
    rw [hset, hdiff] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := hy
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := e) hpl.isEmbedding rfl p]
    simpa only [comp_apply, hpl.isEmbedding.injective.mem_set_image, Manifold3.circleSet]
      using hc p hp
  refine ⟨?_, hcs, hl, hu, fun i j s t hst => ?_⟩
  · refine
    { isHeegaardSplitting := hH
      lower_isEmbedding := fun i => (hl i).isEmbedding
      upper_isEmbedding := fun i => (hu i).isEmbedding
      lower_subset := fun _ => hsub _
      upper_subset := fun _ => hsub _
      lower_disjoint := fun i j hij => by
        simpa only [range_comp, finCongr_apply] using
          disjoint_image_of_injective hpl.isEmbedding.injective
            (D.lower_disjoint ((finCongr D.genus_add_k_sub_one).injective.ne hij))
      upper_disjoint := fun i j hij => by
        simpa only [range_comp, finCongr_apply] using
          disjoint_image_of_injective hpl.isEmbedding.injective
            (D.upper_disjoint ((finCongr D.genus_add_k_sub_one).injective.ne hij))
      lower_bounds := fun i => ?_
      upper_bounds := fun i => ?_
      transverse := fun y hy => ?_
      basepoint_pos := hk.symm ▸ one_pos
      basepoint_injective := hpl.isEmbedding.injective.comp D.w_injective
      basepoint_mem := fun m => ?_
      lower_component := hcomp _ D.lower_component
      upper_component := hcomp _ D.upper_component }
    · exact hdisc.1 (Fin.cast D.genus_add_k_sub_one i)
    · exact hdisc.2 (Fin.cast D.genus_add_k_sub_one i)
    · rw [hset, hset, ← image_inter hpl.isEmbedding.injective] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨c, hc⟩ := exists_isCrossingChart_of_crosses D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses hp
      rw [hsurf, hset, hset]
      exact ⟨_, hc.imageChart hpl.isEmbedding⟩
    · rw [hset, hset, ← image_union, hdiff]
      exact mem_image_of_mem e (D.w_notMem m)
  · set a := d ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)
    set b := d ∘ D.upper (Fin.cast D.genus_add_k_sub_one j)
    have heq : D.lower (Fin.cast D.genus_add_k_sub_one i) s =
        D.upper (Fin.cast D.genus_add_k_sub_one j) t := hpl.isEmbedding.injective hst
    have ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a :=
      Surgery.isSmoothEmbedding_symm_comp d (D.lower_isSmoothEmbedding _)
    have hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b :=
      Surgery.isSmoothEmbedding_symm_comp d (D.upper_isSmoothEmbedding _)
    have hback : ∀ γ : Circle → D.Surface, d.symm ∘ d ∘ γ = γ := fun γ =>
      funext fun u => d.symm_apply_apply _
    obtain ⟨c, hc, hp, hc0, hA, hB⟩ := Surgery.exists_axesChart_of_velocity d ha hb
      (congrArg d heq) (by rw [hback, hback]; exact D.crosses _ _ _ _ heq)
    obtain ⟨ε, hε⟩ := Diag.exists_isHeegaardCrossing_of_chart
      (_root_.Manifold.Orientation.ofOther M.orientation) hC₁ hinj₁ hH hclosed
      (fun p t => by rw [mem_compl_iff]; exact (not_congr (hlow p t)).trans not_lt)
      ha.isEmbedding hb.isEmbedding (congrArg d heq).symm hc hp hc0 hA hB
    refine ⟨ε, ?_⟩
    rwa [show (fun u => C₁ (a u, 0)) = e ∘ D.lower (Fin.cast D.genus_add_k_sub_one i) from
        funext fun u => hlev _,
      show (fun u => C₁ (b u, 0)) = e ∘ D.upper (Fin.cast D.genus_add_k_sub_one j) from
        funext fun u => hlev _] at hε

end Stage

end FloerAnalysis.MOV

end
