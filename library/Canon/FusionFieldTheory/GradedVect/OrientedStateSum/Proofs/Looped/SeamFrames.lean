/-
Structures on bordisms that are prescribed along a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameSimplex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames

/-!
# Frames of a solid along a seam

Let a closed oriented three-manifold be embedded so that a bicollar of a surface in it goes to the
product of the embedded surface with a line. A framing of the surface plus a line gives positive
frames of the manifold over the bicollar, equivariantly, and they extend to the whole manifold,
unchanged near the surface. An equivariant family of positive frames is the structure of a
bordism that has the image of the manifold as its points.

## Main results

* `FusionFieldTheory.solidDeriv`: the differential in Euclidean coordinates.
* `FusionFieldTheory.exists_equivariant_extend_seam`: the frames.
* `FusionFieldTheory.exists_strSimplex_of_positiveFrames`: the structure.
-/

open Bundle Module Set Function Topology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The differential of `j` in the Euclidean space. -/
def solidDeriv {R : ℕ} (j : M → (Fin R → ℝ) × (Fin 3 → ℝ)) (m : M) :
    TangentSpace (𝓡∂ 3) m →ₗ[ℝ] EuclideanSpace ℝ (Fin R ⊕ Fin 3) :=
  (euclid R 3).toLinearEquiv.toLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m).toLinearMap

/-- The action of the rotations on the frames of a solid, found at once. -/
instance {o : Manifold.Orientation (𝓡∂ 3) M} {R : ℕ} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)} :
    SMul (Matrix.rotationGroup 3) (EmbeddedFrames o (solidDeriv j)) :=
  (inferInstance : MulAction (Matrix.rotationGroup 3) (EmbeddedFrames o (solidDeriv j))).toSMul

/-- The orthonormal frames of an immersed solid form an `SO(3)`-bundle. -/
theorem isPrincipalBundle_solidFrames {o : Manifold.Orientation (𝓡∂ 3) M} {R : ℕ}
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j)
    (hd : ∀ m, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m)) :
    IsPrincipalBundle (Matrix.rotationGroup 3)
      (EmbeddedFrames.proj : EmbeddedFrames o (solidDeriv j) → M) :=
  EmbeddedFrames.isPrincipalBundle_proj (fun m => (euclid R 3).injective.comp (hd m))
    ((euclid R 3).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp))))

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ S] in
/-- Along a bicollar on which an embedding is a product, its differential is the differential of
the surface and the height. -/
theorem mfderiv_seam {β : ℝ × S → M} {p : ℝ × S}
    (hβ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p)
    {r R : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j)
    (hjβ : ∀ p : ℝ × S, |p.1| ≤ 3 / 4 → j (β p) = padProd r R 3 (withHeight r (e p.2, p.1)))
    (hp : |p.1| < 3 / 4) (t : ℝ) (u : TangentSpace (𝓡 2) p.2) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j (β p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p (t, u)) =
      padProd r R 3 (withHeight r
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2 u, t)) := by
  have heq : (j ∘ β) =ᶠ[𝓝 p] ((padProd r R 3).comp (withHeight r)) ∘
      fun q : ℝ × S => (e q.2, q.1) := by
    filter_upwards [(isOpen_lt (continuous_fst.abs) continuous_const).mem_nhds hp] with q hq
    exact hjβ q hq.le
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      𝓘(ℝ, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) (fun q : ℝ × S => (e q.2, q.1)) p
      (((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).prod
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
        (fun q : ℝ × S => e q.2) p
        ((mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      (he.mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hasMFDerivAt_snd p)
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun q : ℝ × S => q.1) p
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := hasMFDerivAt_fst p
    exact ⟨h1.1.prodMk h3.1, h1.2.prodMk h3.2⟩
  have h := (ContinuousLinearMap.hasMFDerivAt ((padProd r R 3).comp (withHeight r))).comp p h2
  have h' := ((hj.mdifferentiableAt (by simp) (x := β p)).hasMFDerivAt.comp p hβ.hasMFDerivAt)
  have := DFunLike.congr_fun (hasMFDerivAt_unique h' (h.congr_of_eventuallyEq heq)) (t, u)
  exact this

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [T2Space S] [CompactSpace S]

omit [T2Space S] in
/-- **Positive frames given along a seam extend.** A framing of the surface plus a line gives
positive frames of the manifold over the bicollar; some equivariant family of positive frames of
the manifold agrees with them near the surface. -/
theorem exists_equivariant_extend_seam
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ 3) M) (oS : Manifold.Orientation (𝓡 2) S)
    {β : ℝ × S → M} (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) (hβi : Injective β)
    (hpos : ∀ (p : ℝ × S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2)),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oS.toFun p.2 →
        ∃ c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (β p)),
          (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (β p) ∧
          c 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 0) ∧
          c 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 1) ∧
          c 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
    {r R : ℕ} (hrR : r ≤ R) {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j)
    (hd : ∀ m, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m))
    (hjβ : ∀ p : ℝ × S, |p.1| ≤ 3 / 4 → j (β p) = padProd r R 3 (withHeight r (e p.2, p.1)))
    {g : S → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
    (hA : IsFraming φ oS e g A) :
    ∃ F : C(EmbeddedFrames o (solidDeriv j), PositiveFrame φ),
      (∀ (γ : Matrix.rotationGroup 3) z, F (γ • z) = γ • F z) ∧
      ∀ z (p : ℝ × S), |p.1| ≤ 5 / 8 → EmbeddedFrames.proj z = β p →
        ∀ i v, padProd r R 3 (withHeight r v) = (euclid R 3).symm (EmbeddedFrames.vec z i) →
          (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
            ⟨g p.2, A p.2 v⟩ := by
  classical
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin 3 → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph, hxc⟩
  -- a left inverse of the differential of the seam
  obtain ⟨ψ, hψc, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin R ⊕ Fin 3) →ₗ[ℝ]
      ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ, Continuous ψ ∧
        ∀ v, ψ (euclid R 3 (padProd r R 3 (withHeight r v))) = v := by
    obtain ⟨Λ, hΛ⟩ := ((padProd r R 3).comp (withHeight r)).toLinearMap
      |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun v w h =>
        withHeight_injective (padProd_injective hrR 3 h))
    exact ⟨Λ.comp (euclid R 3).symm.toLinearEquiv.toLinearMap,
      LinearMap.continuous_of_finiteDimensional _, fun v =>
        (congrArg Λ ((euclid R 3).symm_apply_apply _)).trans (LinearMap.congr_fun hΛ v)⟩
  -- the bicollar
  have hemb : IsOpenEmbedding β := hβ.isLocalHomeomorph.isOpenEmbedding_of_injective hβi
  let V : Set M := β '' {p | |p.1| < 3 / 4}
  let K : Set M := β '' {p | |p.1| ≤ 5 / 8}
  have hV : IsOpen V := hemb.isOpenMap _ (isOpen_lt continuous_fst.abs continuous_const)
  have hK : IsCompact K := by
    refine IsCompact.image ?_ hemb.continuous
    have h : {p : ℝ × S | |p.1| ≤ 5 / 8} = Icc (-(5 / 8) : ℝ) (5 / 8) ×ˢ univ := by
      ext p
      simp [abs_le]
    rw [h]
    exact isCompact_Icc.prod isCompact_univ
  have hKV : K ⊆ V := image_mono fun p (hp : |p.1| ≤ 5 / 8) => lt_of_le_of_lt hp (by norm_num)
  -- the frames over the bicollar
  let O := {z : EmbeddedFrames o (solidDeriv j) // EmbeddedFrames.proj z ∈ V}
  let pt : O → ℝ × S := fun z =>
    hemb.isEmbedding.toHomeomorph.symm ⟨EmbeddedFrames.proj z.1, image_subset_range _ _ z.2⟩
  have hpt : ∀ z : O, β (pt z) = EmbeddedFrames.proj z.1 := fun z =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨EmbeddedFrames.proj z.1, image_subset_range _ _ z.2⟩)
  have hptc : Continuous pt := hemb.isEmbedding.toHomeomorph.symm.continuous.comp
    ((EmbeddedFrames.continuous_proj.comp continuous_subtype_val).subtype_mk _)
  have hmem : ∀ z : O, ∃ (q : Q) (C : Matrix (Fin 3) (Fin 3) ℝ), 0 < C.det ∧ ∀ i,
      (⟨g (pt z).2, A (pt z).2 (ψ (EmbeddedFrames.vec z.1 i))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(φ q).proj, ∑ k, C i k • (φ q).basis k⟩ := by
    intro z
    set x := (pt z).2 with hx
    have hlt : |(pt z).1| < 3 / 4 := by
      obtain ⟨p, hp, hpz⟩ := z.2
      rwa [hβi ((hpt z).trans hpz.symm)]
    obtain ⟨b, hbo, hb⟩ := exists_basis_vec z.1 (hpt z).symm
    let e₂ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
      finCongr finrank_euclideanSpace_fin
    obtain ⟨bb, hbb⟩ : ∃ bb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x), bb.orientation = oS.toFun x := by
      have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := e₂.nonempty
      have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
      exact ⟨Orientation.someBasis (oS.toFun x) (Fintype.card_fin _),
        Orientation.someBasis_orientation _ _⟩
    obtain ⟨c, hco, hc0, hc1, hc2⟩ := hpos (pt z) (bb.reindex e₂) (by
      rw [← hbb]
      congr 1
      ext i
      simp [e₂])
    obtain ⟨y, hy⟩ := hA.2.2 x bb hbb
    have hcy : ∀ k, (⟨g x, A x (ψ (solidDeriv j (β (pt z)) (c k)))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec k⟩ := by
      have hseam : ∀ t u, ψ (solidDeriv j (β (pt z))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β (pt z) (t, u))) =
            (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, t) := fun t u =>
        (congrArg ψ (congrArg (euclid R 3) (mfderiv_seam
          ((hβ (pt z)).mdifferentiableAt (by simp)) he hj hjβ hlt t u))).trans (hψ _)
      intro k
      refine Eq.trans ?_ (hy k)
      refine congrArg (TotalSpace.mk _) (congrArg (A x) ?_)
      fin_cases k
      · refine Eq.trans (congrArg (fun w => ψ (solidDeriv j (β (pt z)) w)) hc0) ?_
        refine (hseam 0 (bb.reindex e₂ 0)).trans ?_
        rw [Basis.reindex_apply]
        rfl
      · refine Eq.trans (congrArg (fun w => ψ (solidDeriv j (β (pt z)) w)) hc1) ?_
        refine (hseam 0 (bb.reindex e₂ 1)).trans ?_
        rw [Basis.reindex_apply]
        rfl
      · refine Eq.trans (congrArg (fun w => ψ (solidDeriv j (β (pt z)) w)) hc2) ?_
        exact (hseam 1 0).trans (Prod.ext (map_zero _) rfl)
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => c.repr (b i) k
    have hD : 0 < D.det := by
      have h : D = (c.toMatrix b).transpose := by
        ext i k
        simp [D, Basis.toMatrix_apply]
      rw [h, Matrix.det_transpose, ← Basis.det_apply]
      exact EmbeddedFrames.det_pos_of_orientation_eq hco hbo
    obtain ⟨y', hy'⟩ := y.exists_recombine hD
    obtain ⟨q, C, hC, hq⟩ := y'.exists_coord
    refine ⟨q, C, hC, fun i => Eq.trans ?_ ((hy' i).trans (hq i))⟩
    have hgy : g x = y.proj := congrArg TotalSpace.proj (hcy 0)
    obtain ⟨yp, yv, yh⟩ := y
    subst hgy
    refine congrArg (TotalSpace.mk _) ?_
    rw [← hb i]
    conv_lhs => rw [← c.sum_repr (b i)]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, map_smul, TotalSpace.mk_inj.1 (hcy k)]
    rfl
  let f₀ : EmbeddedFrames o (solidDeriv j) → PositiveFrame φ := fun z =>
    if h : EmbeddedFrames.proj z ∈ V then
      ⟨g (pt ⟨z, h⟩).2, fun i => A (pt ⟨z, h⟩).2 (ψ (EmbeddedFrames.vec z i)), hmem ⟨z, h⟩⟩
    else Classical.arbitrary _
  have hf₀ : ContinuousOn f₀ (EmbeddedFrames.proj ⁻¹' V) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hS : Continuous fun z : O => (pt z).2 := continuous_snd.comp hptc
    have h : (EmbeddedFrames.proj ⁻¹' V).domRestrict f₀ = fun z : O =>
        (⟨g (pt z).2, fun i => A (pt z).2 (ψ (EmbeddedFrames.vec z.1 i)), hmem z⟩ :
          PositiveFrame φ) := funext fun z => dif_pos z.2
    rw [h]
    refine PositiveFrame.isInducing_toProd.continuous_iff.2 ((hA.1.comp hS).prodMk
      (continuous_pi fun i => hA.2.1.comp (hS.prodMk (hψc.comp ((continuous_apply i).comp
        (EmbeddedFrames.continuous_vec.comp continuous_subtype_val))))))
  have hP := isPrincipalBundle_solidFrames (o := o) hj hd
  have hfg₀ : ∀ z, EmbeddedFrames.proj z ∈ V → ∀ γ : Matrix.rotationGroup 3,
      f₀ (γ • z) = γ • f₀ z := by
    intro z hz γ
    have hz' : EmbeddedFrames.proj (γ • z) ∈ V := by rwa [hP.map_smul γ z]
    have hp' : pt ⟨γ • z, hz'⟩ = pt ⟨z, hz⟩ := hβi ((hpt _).trans ((hP.map_smul γ z).trans
      (hpt ⟨z, hz⟩).symm))
    simp only [f₀, dif_pos hz, dif_pos hz']
    refine PositiveFrame.ext_totalSpace (congrArg (fun q : ℝ × S => g q.2) hp') fun i => ?_
    refine (congrArg (fun q : ℝ × S => (⟨g q.2, A q.2 (ψ (EmbeddedFrames.vec (γ • z) i))⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) hp').trans (congrArg (TotalSpace.mk _) ?_)
    change A _ (ψ (EmbeddedFrames.vec (γ • z) i)) = ∑ k, γ.1.1 i k • A _ (ψ _)
    rw [EmbeddedFrames.vec_smul, map_sum, map_sum]
    simp only [map_smul]
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_smul_eqOn hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) hK hV hKV hf₀ hfg₀
  refine ⟨F, hF, fun z p hp hzp i v hv => ?_⟩
  have hzK : EmbeddedFrames.proj z ∈ K := ⟨p, hp, hzp.symm⟩
  have hpt' : pt ⟨z, hKV hzK⟩ = p := hβi ((hpt _).trans hzp)
  have hψv : ψ (EmbeddedFrames.vec z i) = v := by
    rw [← (euclid R 3).apply_symm_apply (EmbeddedFrames.vec z i), ← hv, hψ]
  rw [hFK hzK]
  simp only [f₀]
  rw [dif_pos (hKV hzK)]
  exact (congrArg (fun q : ℝ × S => (⟨g q.2, A q.2 (ψ (EmbeddedFrames.vec z i))⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) hpt').trans
      (congrArg (TotalSpace.mk (g p.2)) (congrArg (A p.2) hψv))

omit [TopologicalSpace Q] [BoundarylessManifold (𝓡∂ 3) M] [T2Space M] in
/-- **The structure of a family of positive frames on a bordism.** An equivariant family of
positive frames on the frames of an embedded manifold is the structure of every bordism of
embedded manifolds whose points are the image. -/
theorem exists_strSimplex_of_positiveFrames {K : Fin 3 → ℕ}
    (o : Manifold.Orientation (𝓡∂ 3) M) {R : ℕ} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ m, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m))
    (τ : PBordSimplex R 3 3 K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0))
    (F : C(EmbeddedFrames o (solidDeriv j), PositiveFrame φ))
    (hF : ∀ (γ : Matrix.rotationGroup 3) z, F (γ • z) = γ • F z) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3 K 0, σ.I = τ.I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E σ.graphInf =
        range (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) ∧
      ∀ z i, (((Total.toInf ((j (EmbeddedFrames.proj z)).1, (j (EmbeddedFrames.proj z)).2,
          ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R 3 ((euclid R 3).symm (EmbeddedFrames.vec z i))),
        (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))) ∈ σ.graphInf := by
  let J : (Fin 0 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ) := fun _ => j
  have hpoint : ∀ q : (Fin 0 → ℝ) × M,
      familyPoint J q = ((j q.2).1, (j q.2).2, ExtSimplex.vertex 0) := fun q =>
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))
  have hrange : τ.M = range (familyPoint J) := by
    rw [hτM]
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨(fun i => i.elim0, m), hpoint _⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.2, (hpoint q).symm⟩
  have hemb : IsEmbedding (familyPoint J) := by
    refine Continuous.isClosedEmbedding ?_ ?_ |>.isEmbedding
    · rw [show familyPoint J = _ from funext hpoint]
      exact (continuous_fst.comp (hj.continuous.comp continuous_snd)).prodMk
        ((continuous_snd.comp (hj.continuous.comp continuous_snd)).prodMk continuous_const)
    · intro q q' h
      rw [hpoint, hpoint] at h
      exact Prod.ext (Subsingleton.elim _ _)
        (hinj (Prod.ext (congrArg (fun y => y.1) h) (congrArg (fun y => y.2.1) h)))
  have hvert : ∀ q : (Fin 0 → ℝ) × M, verticalSpace τ.M (familyPoint J q) = LinearMap.range
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J q.1) q.2).toLinearMap := by
    intro q
    rw [hpoint]
    have hmem : ∀ m, ((j m).1, (j m).2, ExtSimplex.vertex 0) ∈ τ.M := fun m =>
      hτM.ge ⟨m, rfl⟩
    have key : ∀ (U : Submodule ℝ ((Fin R → ℝ) × (Fin 3 → ℝ)))
        (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin R → ℝ) × (Fin 3 → ℝ)), Injective D →
        (∀ v, D v ∈ U) → finrank ℝ U = 3 → U = LinearMap.range D := fun U D hD hle hU =>
      (Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_iff_comap.2
        (eq_top_iff.2 fun v _ => hle v)) (by
          rw [LinearMap.finrank_range_of_inj hD, hU, finrank_euclideanSpace_fin])).symm
    exact key _ _ (hd q.2)
      (fun v => τ.mfderiv_mem_verticalSpace hmem (hj.mdifferentiableAt (by simp)) v)
      (τ.finrank_verticalSpace (hmem q.2))
  have hall : {q | (familyPoint J q).2 ∈ boxFamily τ.I} = univ :=
    eq_univ_of_forall fun q => τ.subset_box _ (hrange.ge (mem_range_self q))
  obtain ⟨σ, hσI, hσM, hσ⟩ := exists_strSimplex_positiveFrames (L := solidDeriv j)
    (fun m => (euclid R 3).injective.comp (hd m))
    ((euclid R 3).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp))))
    τ J (by rw [hall, image_univ, hrange]) (hj.comp contMDiff_snd) hemb (fun q _ => hvert q)
    (fun _ => hd) (F.comp ContinuousMap.fst)
    fun γ z _ => hF γ z
  refine ⟨σ, hσI, hσM.trans ?_, fun z i => ?_⟩
  · rw [hall, image_univ]
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.2, (congrArg Total.toInf (hpoint q)).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(fun i => i.elim0, m), congrArg Total.toInf (hpoint _)⟩
  · obtain ⟨b, -, hb⟩ := exists_basis_vec z rfl
    have h := hσ z (fun i => i.elim0) i (b i) (hb i)
      (hall.ge (mem_univ ((fun i => i.elim0 : Fin 0 → ℝ), _)))
    rw [← hb i]
    have e : (euclid R 3).symm (solidDeriv j (EmbeddedFrames.proj z) (b i)) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j (EmbeddedFrames.proj z) (b i) :=
      (euclid R 3).symm_apply_apply _
    rw [e]
    rwa [hpoint] at h

end FusionFieldTheory
