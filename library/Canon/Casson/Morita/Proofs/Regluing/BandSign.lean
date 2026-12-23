/-
The sign of the twist model of a band in a boundary oriented surface.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BoundaryEmbedding
import Canon.Lemmas.FiniteTypeFoundations.Regluing.BandFrame
import Canon.Lemmas.FiniteTypeFoundations.Regluing.CollarChart
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Model
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# The sign of a band

A band which preserves orientation, in a surface embedded in the boundary of the first piece
oriented by the outward normal, has coordinates (angle, height, level) which preserve the
orientation of the manifold.  So the twist model along it has for coefficient minus the number of
turns.

## Main results

* `preservesAt_bandLift_of_isBoundaryOrientedEmbedding`: the coordinates preserve orientation;
* `exists_twistModel_of_isBoundaryOrientedEmbedding`: the model.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ H₂ : Set M} {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {c : ↥(H₁ ∩ H₂) × ℝ → M}

/-- The coordinates of a band which is smooth in a bicollar are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_bandLift
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p)
    {p : ℝ × ℂ} (hp : p ∈ openLift) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (bandLift b c) p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_circleExp p.1)
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp (K := 𝓡 3) (P := M)
    (g := bandMap b c) (isLocalDiffeomorphAt_bandMap hs ⟨mem_univ _, hp.2⟩)

/-- The coordinates of a band on three-space: angle, height from the middle, level. -/
private def bandSpace (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M)
    (v : EuclideanSpace ℝ (Fin 3)) : M :=
  c (b (annulusSquare (planePart v)), v 2)

/-- Three-space read as angle and rectangle coordinate. -/
private def spaceLift (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ := (v 0, ⟨1 / 2 + v 1, v 2⟩)

/-- Reading three-space as angle and rectangle coordinate preserves orientation. -/
private theorem preservesAt_spaceLift (v : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) spaceLift v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        spaceLift v := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
    (p 0).prod (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((p 1).prod (p 2)))
  have hD : HasFDerivAt spaceLift D v := by
    have h := D.hasFDerivAt.const_add ((0, ⟨1 / 2, 0⟩) : ℝ × ℂ) (x := v)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [spaceLift, D, p, Complex.equivRealProdCLM_symm_apply]
  refine ⟨hD.differentiableAt.mdifferentiableAt, ?_⟩
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis ?_ ?_ ?_
  · exact (Basis.orientation_reindex _ _).symm
  · exact Manifold3.stdOrientationRealComplex_eq
  · have key : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) spaceLift v
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = Manifold3.realComplexBasis := by
      funext i
      rw [mfderiv_eq_fderiv, hD.fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show D (EuclideanSpace.single i 1) = _
      fin_cases i <;>
        simp [D, p, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
          Manifold3.realComplexBasis_two,
          Complex.equivRealProdCLM_symm_apply]
    exact lt_of_lt_of_eq one_pos
      ((congrArg Manifold3.realComplexBasis.det key).trans Manifold3.realComplexBasis.det_self).symm

variable [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {e : S → M}
  {bS : Circle × Icc (0 : ℝ) 1 → S}

/-- At the middle of the core of an orientation preserving band, the velocity of a path leaving the
first piece completes the two velocities of the band to a positive basis. -/
private theorem exists_outwardFrame (he : IsBoundaryOrientedEmbedding o oM H₁ e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ bS)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS) :
    let f := e ∘ bS ∘ annulusSquare
    ∃ γ : ℝ → M, γ 0 = f 0 ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∉ H₁) ∧ (∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ interior H₁) ∧
      ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (f 0)),
        B 0 = mfderiv (𝓡 2) (𝓡 3) f 0 (EuclideanSpace.single 0 1) ∧
        B 1 = mfderiv (𝓡 2) (𝓡 3) f 0 (EuclideanSpace.single 1 1) ∧
        B 2 = mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ) ∧
        oM.toFun (f 0) = (B.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation := by
  intro f
  have hes := he.1
  have hinj := he.2.2.2.1
  obtain ⟨hqd, -⟩ := preservesAt_annulusSquare
  let x := bS (annulusSquare 0)
  obtain ⟨bb, hbbo, hbb⟩ : ∃ bb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) x), bb.orientation = o.toFun x ∧ ∀ i, bb i =
        mfderiv (𝓡 2) (𝓡∂ 2) (bS ∘ annulusSquare) 0
          (EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) 1) :=
    exists_positive_frame hsm hor
  have hσd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (bS ∘ annulusSquare) 0 :=
    (hsm.mdifferentiableAt (by simp)).comp (f := annulusSquare) (0 : EuclideanSpace ℝ (Fin 2)) hqd
  have hx : x ∉ (𝓡∂ 2).boundary S := by
    rw [← ModelWithCorners.compl_interior, notMem_compl_iff]
    refine hσd.isInteriorPoint_of_surjective_mfderiv ?_ BoundarylessManifold.isInteriorPoint
    refine (LinearMap.range_eq_top (f := (mfderiv (𝓡 2) (𝓡∂ 2)
      (bS ∘ annulusSquare) 0).toLinearMap)).1 (top_unique ?_)
    rw [← bb.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (hbb i).symm⟩
  obtain ⟨hfr, γ, hγ0, hγd, hγout, hγin, hd, hiff⟩ := he.exists_outwardPath hx
  let de : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡 3) e x
  let bb' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := bb
  let d : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)
  let idx : Fin 2 → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![de (bb' (idx 0)), de (bb' (idx 1)), d]
  have hdu : ∀ j, de (bb' (idx j)) = mfderiv (𝓡 2) (𝓡 3) f 0 (EuclideanSpace.single j 1) :=
    fun j => by
      rw [show f = e ∘ (bS ∘ annulusSquare) from rfl,
        mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) (hes.mdifferentiableAt (by simp)) hσd]
      exact congrArg de (hbb (idx j))
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have hg' : de (g 0 • bb' (idx 0) + g 1 • bb' (idx 1)) + g 2 • d = 0 := by
      rw [map_add, map_smul, map_smul]
      exact hg
    have h2 : g 2 = 0 := by
      by_contra h2
      refine hd ((-(g 2)⁻¹) • (g 0 • bb' (idx 0) + g 1 • bb' (idx 1))) ?_
      show de _ = d
      rw [map_smul, eq_neg_of_add_eq_zero_left hg', smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have h01 : g 0 • bb' (idx 0) + g 1 • bb' (idx 1) = 0 := by
      refine hinj x ?_
      show de _ = de 0
      rw [map_zero]
      simpa [h2] using hg'
    have hli2 := bb'.linearIndependent.comp idx (Equiv.injective _)
    rw [Fintype.linearIndependent_iff] at hli2
    have h := hli2 ![g 0, g 1] (by simpa [Fin.sum_univ_two] using h01)
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h2
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      ((Fintype.card_fin 3).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hBu : ⇑B = u := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨γ, hγ0, hγd, hγout, hγin, B, (congrFun hBu 0).trans (hdu 0),
    (congrFun hBu 1).trans (hdu 1), congrFun hBu 2, ?_⟩
  let σ := (finRotate 3).trans (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  refine Eq.trans ((hiff bb (B.reindex σ) ?_ fun i => ?_).1 hbbo).symm ?_
  · refine (Basis.reindex_apply B σ _).trans ?_
    rw [show σ.symm (Fin.cast hfr 0) = 2 from σ.symm_apply_eq.2 (Fin.ext rfl)]
    exact congrFun hBu 2
  · obtain ⟨j, rfl⟩ : ∃ j, idx j = i :=
      ⟨finCongr finrank_euclideanSpace_fin i, Fin.ext rfl⟩
    refine (Basis.reindex_apply B σ _).trans ?_
    rw [show σ.symm (Fin.cast hfr (idx j).succ) = j.castSucc from
      σ.symm_apply_eq.2 (Fin.ext (by fin_cases j <;> rfl))]
    refine (congrFun hBu _).trans ?_
    fin_cases j <;> rfl
  · refine (Basis.orientation_eq_iff_det_pos (B.reindex σ) _).2 ?_
    rw [Basis.det_reindex']
    have hperm : B.det (fun i => B (finRotate 3 i)) = 1 := by
      rw [show (fun i => B (finRotate 3 i)) = ⇑B ∘ finRotate 3 from rfl,
        AlternatingMap.map_perm, B.det_self, sign_finRotate]
      norm_num
    refine lt_of_lt_of_eq one_pos ((congrArg B.det ?_).trans hperm).symm
    funext i
    refine (Basis.reindex_apply B _ _).trans (congrArg B (Fin.ext ?_))
    rfl

/-- The coordinates of the band are topologically orientation preserving at the middle of the
core. -/
private theorem topPreservesAt_bandSpace (hc : IsBicollar H₁ H₂ c) (hb : IsEmbedding b)
    {f : EuclideanSpace ℝ (Fin 2) → M} (hbf : ∀ v, (b (annulusSquare v) : M) = f v)
    {K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K.source)
    (hKf : ∀ v ∈ K.source, v 2 = 0 → K v = f (planePart v))
    (hKd : MDifferentiableAt (𝓡 3) (𝓡 3) K 0)
    (hKp : (Manifold.Orientation.euclidean 3).PreservesAt oM K 0) {γ : ℝ → M}
    (hγ0 : γ 0 = K 0) (hγc : ContinuousAt γ 0)
    (hq : HasDerivAt (fun t => K.symm (γ t)) (EuclideanSpace.single 2 1) 0)
    (hγout : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∉ H₁) (hγin : ∀ᶠ t in 𝓝[<] (0 : ℝ), γ t ∈ interior H₁) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ 0 ∈ W ∧ ContinuousOn (bandSpace b c) W ∧
      InjOn (bandSpace b c) W ∧
      Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3) oM.toOther
        (bandSpace b c) 0 := by
  set G := bandSpace b c
  have hGc : Continuous G := hc.isOpenEmbedding.continuous.comp
    ((hb.continuous.comp (continuous_annulusSquare.comp planePart.continuous)).prodMk
      (PiLp.continuous_apply 2 _ 2))
  have hGf : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → G v = f (planePart v) := fun v hv => by
    show c (b (annulusSquare (planePart v)), v 2) = _
    rw [hv, hc.apply_zero, hbf]
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun v => |v 0|) ⁻¹' Iio 1 ∩ (fun v => |v 1|) ⁻¹' Iio (1 / 2) ∩ K.source
  have hW : IsOpen W := ((isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 0).abs).inter
    (isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1).abs)).inter K.open_source
  have h0W : (0 : EuclideanSpace ℝ (Fin 3)) ∈ W := ⟨⟨by simp, by simp⟩, h0K⟩
  have hGi : InjOn G W := fun v hv w hw h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective h)
    have h₃ := injOn_annulusSquare (x₁ := planePart v) (x₂ := planePart w)
      (by simpa using hv.1) (by simpa using hw.1) (hb.injective h₁)
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h₃
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h₃
    · exact h₂
  have hGo : IsOpen (G '' W) := by
    rw [image_eq_range]
    exact (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (ι := id) rfl continuous_id Function.injective_id
      (fun p => ⟨@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _
        hW.isOpenEmbedding_subtypeVal ⟨p⟩, mem_univ _⟩)
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) (hGc.comp continuous_subtype_val)
      (injOn_iff_injective.1 hGi)).isOpen_range
  have hG0 : G 0 = K 0 := (hGf 0 (by simp)).trans (hKf 0 h0K (by simp)).symm
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hW.mem_nhds h0W) ((K.continuousAt h0K).preimage_mem_nhds
      (hGo.mem_nhds (hG0 ▸ mem_image_of_mem G h0W))))
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r
  have hUW : U ⊆ W := fun w hw => (hrU hw).1
  have hzero : ∀ w ∈ U, ∀ v ∈ W, G v = K w → v 2 = 0 → w 2 = 0 := fun w hw v hv h h0 => by
    rw [hGf v h0, ← hKf v hv.2 h0] at h
    exact K.injOn hv.2 (hUW hw).2 h ▸ h0
  have hfixed : ∀ w ∈ U, w 2 = 0 → G w = K w := fun w hw h0 => by
    rw [hGf w h0, hKf w (hUW hw).2 h0]
  -- one side of the plane is inside the first piece, the other outside
  let low : Set M := c '' (univ ×ˢ Iio 0)
  let high : Set M := c '' (univ ×ˢ Ioi 0)
  have hlow : ∀ y t, c (y, t) ∈ low ↔ t < 0 := fun y t => by
    simp only [low, hc.isOpenEmbedding.injective.mem_set_image, mem_prod, mem_univ, true_and,
      mem_Iio]
  have hhigh : ∀ y t, c (y, t) ∈ high ↔ 0 < t := fun y t => by
    simp only [high, hc.isOpenEmbedding.injective.mem_set_image, mem_prod, mem_univ, true_and,
      mem_Ioi]
  have hdisj : Disjoint low high := disjoint_left.2 fun _ ⟨⟨y, t⟩, ht, h⟩ h' => by
    rw [← h, hhigh] at h'
    exact absurd ht.2 (not_lt.2 h'.le)
  have hdich : ∀ w ∈ U, w 2 ≠ 0 → K w ∈ low ∪ high := fun w hw h0 => by
    obtain ⟨v, hv, h⟩ := (hrU hw).2
    rcases lt_trichotomy (v 2) 0 with h2 | h2 | h2
    · exact Or.inl (h ▸ (hlow _ _).2 h2)
    · exact absurd (hzero w hw v hv h h2) h0
    · exact Or.inr (h ▸ (hhigh _ _).2 h2)
  have hside : ∀ s : ℝ, ∀ z ∈ U, 0 < s * z 2 → ∀ w ∈ U, 0 < s * w 2 →
      (K z ∈ low → K w ∈ low) ∧ (K z ∈ high → K w ∈ high) := by
    intro s z hz hsz w hw hsw
    let V := U ∩ {w : EuclideanSpace ℝ (Fin 3) | 0 < s * w 2}
    have hV : IsPreconnected (K '' V) :=
      ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        (s • (EuclideanSpace.proj (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap))).isPreconnected.image _
        (K.continuousOn.mono fun a ha => (hUW ha.1).2)
    have hsub : K '' V ⊆ low ∪ high := image_subset_iff.2 fun a ha =>
      hdich a ha.1 fun h => by simpa [h] using ha.2
    have ho : IsOpen low ∧ IsOpen high :=
      ⟨hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio),
        hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)⟩
    exact ⟨fun h => hV.subset_left_of_subset_union ho.1 ho.2 hdisj hsub
        ⟨_, mem_image_of_mem K (show z ∈ V from ⟨hz, hsz⟩), h⟩
        (mem_image_of_mem K (show w ∈ V from ⟨hw, hsw⟩)),
      fun h => hV.subset_right_of_subset_union ho.1 ho.2 hdisj hsub
        ⟨_, mem_image_of_mem K (show z ∈ V from ⟨hz, hsz⟩), h⟩
        (mem_image_of_mem K (show w ∈ V from ⟨hw, hsw⟩))⟩
  -- the velocity decides which side is which
  set q := fun t => K.symm (γ t)
  have hq0 : q 0 = 0 := by
    show K.symm (γ 0) = 0
    rw [hγ0, K.left_inv h0K]
  have hqU : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ U ∧ K (q t) = γ t :=
    ((hq0 ▸ hq.continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hr)).and
    ((hγc.eventually (K.open_target.mem_nhds (hγ0.symm ▸ K.map_source h0K))).mono
      fun t => K.right_inv)
  have hq2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t * q t 2 := by
    have h2 : HasDerivAt (fun t => q t 2) 1 0 := by
      have h := (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
      simpa [Function.comp_def] using h
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds one_pos)] with t ht
    simp only [slope_def_field, hq0, PiLp.zero_apply, sub_zero] at ht
    rcases (div_pos_iff.1 ht) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_pos h₂ h₁
    · exact mul_pos_of_neg_of_neg h₂ h₁
  obtain ⟨t, ⟨htU, htK⟩, htH, htq, ht⟩ := ((hqU.filter_mono nhdsWithin_le_nhds).and
    (hγout.and ((hq2.filter_mono (nhdsWithin_mono _ fun t h => ne_of_gt h)).and
      self_mem_nhdsWithin))).exists
  have hqt : 0 < q t 2 := pos_of_mul_pos_right htq (le_of_lt ht)
  have hthigh : K (q t) ∈ high := (hdich _ htU hqt.ne').resolve_left fun ⟨⟨y, a⟩, ha, h⟩ =>
    htH (htK ▸ h ▸ (hc.mem_fst_iff y a).2 (le_of_lt ha.2))
  obtain ⟨t', ⟨htU', htK'⟩, htH', htq', ht'⟩ := ((hqU.filter_mono nhdsWithin_le_nhds).and
    (hγin.and ((hq2.filter_mono (nhdsWithin_mono _ fun t h => ne_of_lt h)).and
      self_mem_nhdsWithin))).exists
  have hqt' : q t' 2 < 0 := by
    by_contra! h
    exact absurd htq' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht') h))
  have htlow : K (q t') ∈ low := (hdich _ htU' hqt'.ne).resolve_right fun ⟨⟨y, a⟩, ha, h⟩ =>
    not_lt.2 ((hc.mem_fst_iff y a).1 (h.symm ▸ htK'.symm ▸ interior_subset htH')) ha.2
  let K' := K.restrOpen U Metric.isOpen_ball
  have h0K' : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K'.source := ⟨h0K, Metric.mem_ball_self hr⟩
  have hid : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      (Canon.standardOrientation 3) id (0 : EuclideanSpace ℝ (Fin 3)) :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      continuousOn_id Function.injective_id.injOn mdifferentiableAt_id (by
        rw [← Manifold.Orientation.toOther_euclidean]
        exact ((Manifold.Orientation.euclidean 3).preservesAt_iff_other _ id 0).1
          (Manifold.Orientation.preservesAt_id _ _))
  have hK'p : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      oM.toOther K' 0 :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation K'.open_source h0K'
      K'.continuousOn K'.injOn hKd (by
        rw [← Manifold.Orientation.toOther_euclidean]
        exact ((Manifold.Orientation.euclidean 3).preservesAt_iff_other oM K 0).1 hKp)
  refine ⟨W, hW, h0W, hGc.continuousOn, hGi, ?_⟩
  refine Canon.IsTopologicallyOrientationPreservingAt.of_sameSides (i := 2) (K' := id) hW h0W
    continuousOn_id Function.injective_id.injOn (K := K') h0K' hW h0W hGc.continuousOn hGi
    (fun v _ hv h0 => hfixed v hv.2 h0) (fun v hv hv2 w hw h => ?_)
    (fun v hv hv2 w hw h => ?_) hid hK'p
  · by_contra! hw2
    rcases hw2.eq_or_lt with h0 | h0
    · exact hv2.ne (hGi (hUW hw.2) hv ((hfixed w hw.2 h0.symm).trans h) ▸ h0.symm)
    · have hh := (hside 1 _ htU (by simpa using hqt) w hw.2 (by simpa using h0)).2 hthigh
      rw [show K w = G v from h] at hh
      exact absurd ((hhigh _ _).1 hh) hv2.le.not_gt
  · by_contra! hw2
    rcases hw2.eq_or_lt with h0 | h0
    · exact hv2.ne' (hGi (hUW hw.2) hv ((hfixed w hw.2 h0).trans h) ▸ h0)
    · have hh := (hside (-1) _ htU' (by simpa using hqt') w hw.2 (by simpa using h0)).1 htlow
      rw [show K w = G v from h] at hh
      exact absurd ((hlow _ _).1 hh) hv2.le.not_gt

/-- An orientation preserving band of a boundary oriented surface gives, in a bicollar smooth
along it, coordinates preserving the orientation. -/
theorem preservesAt_bandLift_of_isBoundaryOrientedEmbedding
    (he : IsBoundaryOrientedEmbedding o oM H₁ e) (hc : IsBicollar H₁ H₂ c) (hb : IsEmbedding b)
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ bS)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS)
    (hbS : ∀ p, (b p : M) = e (bS p)) :
    ∀ p ∈ openLift,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
        ).PreservesAt oM (bandLift b c) p := by
  obtain ⟨γ, hγ0, hγd, hγout, hγin, B, hB0, hB1, hB2, hB⟩ := exists_outwardFrame he hsm hor
  have hf : Continuous (e ∘ bS ∘ annulusSquare) :=
    he.1.continuous.comp (hsm.continuous.comp continuous_annulusSquare)
  have hfs : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (e ∘ bS ∘ annulusSquare) 0 :=
    (he.1.comp hsm).contMDiffAt.comp (0 : EuclideanSpace ℝ (Fin 2))
      (contMDiffAt_annulusSquare (by simp))
  obtain ⟨K, h0K, hK0, hKf, hKd, hKp, hKγ⟩ := exists_collarChart hf hfs hB0 hB1 hB2 hB
  obtain ⟨W, hW, h0W, hGc, hGi, hGp⟩ := topPreservesAt_bandSpace hc hb (fun v => hbS _) h0K hKf
    hKd hKp (hγ0.trans hK0.symm) hγd.continuousAt (hKγ γ hγ0 hγd rfl) hγout hγin
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) oM
      (n := ∞) (by simp) isPreconnected_openLift (fun p hp => isLocalDiffeomorphAt_bandLift hs hp)
    with h | hrev
  · exact h
  -- a point just below the surface contradicts the reversing
  exfalso
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3) oM.toOther
        (bandSpace b c) v ∧ v ∈ W ∧ |v 2| < 1 :=
    (((Canon.IsTopologicallyOrientationPreservingAt.eventually_iff hW hGc hGi h0W
      ).mono fun v hv => hv.2 hGp).and ((hW.eventually_mem h0W).and
        ((PiLp.continuous_apply 2 (fun _ => ℝ) (2 : Fin 3)).abs.continuousAt.eventually
          (Iio_mem_nhds (by simp)))))
  let v (a : ℝ) : EuclideanSpace ℝ (Fin 3) := a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hvc : Tendsto v (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _)
  obtain ⟨a, ⟨hGa, haW, ha1⟩, ha⟩ :=
    (((hvc.eventually hev).filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
      self_mem_nhdsWithin).exists
  have hv : spaceLift (v a) ∈ openLift := by
    simp only [spaceLift, v, openLift, mem_prod, mem_univ, true_and, Complex.mem_reProdIm, mem_Ioo]
    simp [abs_lt, v] at ha1 ⊢
    refine ⟨by norm_num, ?_, mem_Iio.1 ha⟩
    linarith [ha1.1]
  obtain ⟨hld, hlp⟩ := preservesAt_spaceLift (v a)
  have hbd := (isLocalDiffeomorphAt_bandLift hs hv).mdifferentiableAt (by simp)
  have hGe : bandSpace b c = bandLift b c ∘ spaceLift := by
    funext w
    simp [bandSpace, bandLift, bandMap, spaceLift, annulusSquare]
  have hneg : (Manifold.Orientation.euclidean 3).PreservesAt (-oM) (bandSpace b c) (v a) := by
    rw [hGe]
    exact (hrev _ hv).comp hlp hbd hld
  have htop : Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3)
      (-oM.toOther) (bandSpace b c) (v a) :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hW haW hGc hGi
      (by rw [hGe]; exact hbd.comp (v a) hld) (by
        rw [← Manifold.Orientation.toOther_euclidean]
        exact ((Manifold.Orientation.euclidean 3).preservesAt_iff_other (-oM) _ (v a)).1 hneg)
  have h' := htop.neg
  rw [neg_neg] at h'
  exact hGa.not_neg_left (hGc.continuousAt (hW.mem_nhds haW)) h'

/-- The twist model of an orientation preserving band in a boundary oriented surface has for
coefficient minus the number of turns. -/
theorem exists_twistModel_of_isBoundaryOrientedEmbedding [T2Space M] {k : ℤˣ}
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (he : IsBoundaryOrientedEmbedding o oM H₁ e)
    (hc : IsBicollar H₁ H₂ c) (hτ : IsTwistBand b k τ)
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ bS)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS)
    (hbS : ∀ p, (b p : M) = e (bS p)) :
    ∃ D : TwistModel oM H₁ H₂ τ, D.knot.carrier = bandKnot b c ∧ D.q = -(k : ℤ) ∧
      ∀ B : Set ↥(H₁ ∩ H₂), IsOpen B → IsPathConnected B → closure B ≠ univ →
        frontier B = bandCore b → D.IsSpanned c B := by
  obtain ⟨D, hD, hq, hsp⟩ := exists_twistModel oM hc hτ hs
  refine ⟨D, hD, ?_, hsp⟩
  rcases hq with ⟨-, hq⟩ | ⟨h, -⟩
  · exact hq
  · have hp : ((0 : ℝ), rectCentre) ∈ openLift := by
      norm_num [openLift, rectCentre, Complex.reProdIm]
    exact absurd (h _ hp) (preservesAt_bandLift_of_isBoundaryOrientedEmbedding he hc
      hτ.isEmbedding hs hsm hor hbS _ hp).not_neg

end FiniteTypeFoundations.Regluing
