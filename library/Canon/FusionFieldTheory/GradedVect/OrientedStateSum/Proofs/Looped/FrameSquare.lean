/-
Frames of bands over the square of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandGraph
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantSquare
import Canon.Lemmas.FusionFieldTheory.Closed.SeamEmbedding
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity

/-!
# Frames of bands over a square

Let band frames be given near the rim of a square of parameters: at every parameter and point of
the product of an oriented closed surface with a line, linear maps of the tangent spaces with
positive frames on positive bases.  On the frames of the surface they are equivariant families
of positive frames, whose homotopy groups are trivial, so some band frames at all parameters agree
with the given ones on the rim, over the unit interval of the line.

## Main results

* `FusionFieldTheory.exists_bandFrame_square`: the band frames.
-/

open Bundle Module Set Topology
open HigherBord (euclid)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

/-- **Band frames over a square.** Band frames given near the rim of the square of parameters
agree on the rim, over the unit interval, with band frames given at all parameters. -/
theorem exists_bandFrame_square
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡 2) S) (g : (ℝ × ℝ) × (S × ℝ) → X)
    (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q))
    (hA : ContinuousOn (fun z : (ℝ × ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (z.1, z.2.1)) (A (z.1, z.2.1) z.2.2))
      {z | (z.1.1 < 1 / 3 ∨ 2 / 3 < z.1.1) ∨ z.1.2 < 1 / 3 ∨ 2 / 3 < z.1.2})
    (hpos : ∀ q : (ℝ × ℝ) × (S × ℝ),
      (q.1.1 < 1 / 3 ∨ 2 / 3 < q.1.1) ∨ q.1.2 < 1 / 3 ∨ 2 / 3 < q.1.2 →
        IsBandFrame φ o q.2.1 (A q)) :
    ∃ (g' : (ℝ × ℝ) × (S × ℝ) → X) (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
      Continuous (fun z : (ℝ × ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g' (z.1, z.2.1)) (A' (z.1, z.2.1) z.2.2)) ∧
      (∀ q, IsBandFrame φ o q.2.1 (A' q)) ∧
      ∀ (q : (ℝ × ℝ) × (S × ℝ)), q.1.1 ∈ Icc (0 : ℝ) 1 → q.1.2 ∈ Icc (0 : ℝ) 1 →
        q.2.2 ∈ Icc (0 : ℝ) 1 → ((q.1.1 = 0 ∨ q.1.1 = 1) ∨ q.1.2 = 0 ∨ q.1.2 = 1) → ∀ w,
        (⟨g' q, A' q w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨g q, A q w⟩ := by
  classical
  -- an embedding of the surface, and its differential on the product with the line
  obtain ⟨r, f, hf, -, hdf⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let ι : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hι : Function.Injective ι := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  let e : S → (Fin r → ℝ) × (Fin 2 → ℝ) := ι ∘ f
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e := ι.contMDiff.comp hf
  have hd : ∀ y, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y) := fun y =>
    injective_mfderiv_linear_comp ι hι (hf.mdifferentiableAt (by simp)) (hdf y)
  let L : ∀ q : S × ℝ, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ :=
    fun q => LinearMap.prodMap
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e q.1).toLinearMap LinearMap.id
  have hL : ∀ q, Function.Injective (L q) := fun q u v h =>
    Prod.ext (hd q.1 (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have hLc : Continuous fun ξ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => L ξ.1 ξ.2 := by
    have h₁ : Continuous fun ξ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e ξ.1.1 ξ.2.1 := by
      refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))).continuous).comp
          (((he.continuous_tangentMap (by simp)).comp
            ((contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := S) (N := ℝ)
              (n := ∞)).continuous_tangentMap (by simp))))).congr fun ξ => ?_
      simp [tangentMap, mfderiv_fst]
      rfl
    have h₂ : Continuous fun ξ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (ξ.2.2 : ℝ) := by
      refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
        ((contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := S) (N := ℝ)
          (n := ∞)).continuous_tangentMap (by simp))).congr fun ξ => ?_
      simp [tangentMap, mfderiv_snd]
      rfl
    exact h₁.prodMk h₂
  -- the given frames on the frames of the surface
  let P := EmbeddedFrames o (euclidDeriv e)
  choose b hb hbv _hbi using fun z : P => exists_basis_of_frame z rfl
  let w : P → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun z => ![(b z 0, 0), (b z 1, 0), (0, 1)]
  have hLw : ∀ (z : P) (u : ℝ) i, L (EmbeddedFrames.proj z, u) (w z i) = stabVec z i := by
    intro z u i
    have h : ∀ j, mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (EmbeddedFrames.proj z)
        (b z j) = (euclid r 2).symm (z.vec j) := fun j => by
      rw [← hbv z j]
      exact ((euclid r 2).symm_apply_apply _).symm
    fin_cases i
    · exact Prod.ext (h 0) rfl
    · exact Prod.ext (h 1) rfl
    · exact Prod.ext (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e
        (EmbeddedFrames.proj z)).toLinearMap) rfl
  let O : Set (ℝ × ℝ) := {v | (v.1 < 1 / 3 ∨ 2 / 3 < v.1) ∨ v.2 < 1 / 3 ∨ 2 / 3 < v.2}
  have hmem : ∀ (z : P) (u : ℝ) v, v ∈ O → ∃ (q : Q) (C : Matrix (Fin 3) (Fin 3) ℝ),
      0 < C.det ∧ ∀ i, (⟨g (v, (EmbeddedFrames.proj z, u)),
        A (v, (EmbeddedFrames.proj z, u)) (w z i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨(φ q).proj, ∑ j, C i j • (φ q).basis j⟩ := by
    intro z u v hv
    obtain ⟨y, hy⟩ := hpos (v, (EmbeddedFrames.proj z, u)) hv
      ((b z).reindex (finCongr finrank_euclideanSpace_fin.symm)) (hb z)
    obtain ⟨q, C, hC, hq⟩ := y.exists_coord
    refine ⟨q, C, hC, fun i => Eq.trans ?_ ((hy i).trans (hq i))⟩
    simp [w, Basis.reindex_apply]
    rfl
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  let : MulAction (Matrix.rotationGroup 2) (PositiveFrame φ) := MulAction.compHom _ stabRotation
  have : ContinuousSMul (Matrix.rotationGroup 2) (PositiveFrame φ) :=
    ⟨(continuous_stabRotation.comp continuous_fst).smul continuous_snd⟩
  let fr : P → ℝ → ℝ × ℝ → PositiveFrame φ := fun z u v =>
    if h : v ∈ O then ⟨g (v, (EmbeddedFrames.proj z, u)),
      fun i => A (v, (EmbeddedFrames.proj z, u)) (w z i), hmem z u v h⟩
    else Classical.arbitrary _
  have hfr : ∀ z u v, v ∈ O → ∀ i, (⟨(fr z u v).proj, (fr z u v).vec i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g (v, (EmbeddedFrames.proj z, u)), A (v, (EmbeddedFrames.proj z, u)) (w z i)⟩ := by
    intro z u v h i
    rw [show fr z u v = _ from dif_pos h]
  have hfrc : ContinuousOn (fun y : P × ℝ × (ℝ × ℝ) => fr y.1 y.2.1 y.2.2)
      {y | y.2.2 ∈ O} := by
    have hvec : ∀ i, ContinuousOn (fun y : P × ℝ × (ℝ × ℝ) => (⟨(fr y.1 y.2.1 y.2.2).proj,
        (fr y.1 y.2.1 y.2.2).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
        {y | y.2.2 ∈ O} := by
      intro i
      refine ContinuousOn.congr ?_ fun y hy => hfr y.1 y.2.1 y.2.2 hy i
      exact hA.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_mk_of_comp_injective hL hLc
          (x := fun y : P × ℝ × (ℝ × ℝ) => (EmbeddedFrames.proj y.1, y.2.1))
          ((EmbeddedFrames.continuous_proj.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)) (v := fun y => w y.1 i)
          (((continuous_stabVec i).comp continuous_fst).congr
            fun y => (hLw y.1 y.2.1 i).symm))).continuousOn fun y hy => hy
    refine PositiveFrame.isInducing_toProd.continuousOn_iff.2 (ContinuousOn.prodMk ?_
      (continuousOn_pi.2 hvec))
    exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp_continuousOn (hvec 0)
  have hfrg : ∀ (γ : Matrix.rotationGroup 2) z u v, v ∈ O →
      fr (γ • z) u v = stabRotation γ • fr z u v := by
    intro γ z u v hv
    have hw : ∀ j, w (γ • z) j = ∑ i, (stabRotation γ).1.1 j i • w z i := by
      intro j
      refine hL (EmbeddedFrames.proj z, u) ?_
      rw [map_sum]
      simp only [map_smul, hLw]
      exact (hLw (γ • z) u j).trans (stabVec_smul γ z j)
    rw [show fr (γ • z) u v = _ from dif_pos hv, show fr z u v = _ from dif_pos hv]
    refine PositiveFrame.ext_totalSpace rfl fun j => congrArg (TotalSpace.mk _) ?_
    change A (v, (EmbeddedFrames.proj z, u)) (w (γ • z) j) =
      ∑ i, (stabRotation γ).1.1 j i • A (v, (EmbeddedFrames.proj z, u)) (w z i)
    rw [hw, map_sum]
    simp
  -- the extension over the square, with the line folded onto the unit interval by a circle
  let : MulAction (Matrix.rotationGroup 2) (P × AddCircle (2 : ℝ)) :=
    { smul := fun γ y => (γ • y.1, y.2)
      one_smul := fun y => Prod.ext (one_smul _ y.1) rfl
      mul_smul := fun γ δ y => Prod.ext (mul_smul γ δ y.1) rfl }
  have hP : IsPrincipalBundle (Matrix.rotationGroup 2)
      (Prod.map (EmbeddedFrames.proj : P → S) (id : AddCircle (2 : ℝ) → AddCircle (2 : ℝ))) := by
    refine IsPrincipalBundle.of_leftChart fun x => ?_
    obtain ⟨c, hxc, hc⟩ := (isPrincipalBundle_frames (o := o) he hd).exists_leftChart x.1
    refine ⟨prodSpace c _, ⟨hxc, mem_univ _⟩, fun y hy γ => ?_⟩
    obtain ⟨h1, h2⟩ := hc y.1 hy.1 γ
    refine ⟨⟨h1, mem_univ _⟩, ?_⟩
    change (((c (γ • y.1)).1, y.2), (c (γ • y.1)).2) = _
    rw [h2]
    rfl
  have hchart : ∀ x : S × AddCircle (2 : ℝ),
      ∃ c : OpenPartialHomeomorph (S × AddCircle (2 : ℝ)) (Fin 3 → ℝ), x ∈ c.source := by
    have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
    intro x
    obtain ⟨c₁, hc₁⟩ := exists_chart_fin x.1
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x.2
    refine ⟨(c₁.prod (AddCircle.openPartialHomeomorphCoe (2 : ℝ) (t - 1)).symm).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin 2 → ℝ) × ℝ) (F := Fin 3 → ℝ)
        (by simp)).toHomeomorph, hc₁, ?_⟩
    rw [← ht]
    exact (AddCircle.openPartialHomeomorphCoe (2 : ℝ) (t - 1)).map_source
      (x := t) ⟨by linarith, by linarith⟩
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  have hrim : ∀ v : unitInterval × unitInterval, v ∈ unitSquareRim → (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ) ∈ O := by
    intro v hv
    rcases hv with h | h | h | h
    · exact Or.inl (Or.inl (by rw [h]; norm_num))
    · exact Or.inl (Or.inr (by rw [h]; norm_num))
    · exact Or.inr (Or.inl (by rw [h]; norm_num))
    · exact Or.inr (Or.inr (by rw [h]; norm_num))
  obtain ⟨F, hF, hFrim⟩ := exists_equivariant_square hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ)
    (F₀ := fun y : (P × AddCircle (2 : ℝ)) × unitInterval × unitInterval =>
      fr y.1.1 (circleFold y.1.2) ((y.2.1 : ℝ), (y.2.2 : ℝ)))
    (hfrc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (circleFold.continuous.comp
        (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).continuousOn
      fun y hy => hrim y.2 hy.2)
    fun γ y v hv => hfrg γ _ _ _ (hrim v hv)
  let clamp : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hclamp : Continuous clamp := continuous_projIcc
  have hcoe : Continuous fun y : P × ((ℝ × ℝ) × ℝ) =>
      ((y.1, (((clamp y.2.2 : ℝ)) : AddCircle (2 : ℝ))), (clamp y.2.1.1, clamp y.2.1.2)) :=
    (continuous_fst.prodMk ((AddCircle.continuous_mk' 2).comp (continuous_subtype_val.comp
      (hclamp.comp (continuous_snd.comp continuous_snd))))).prodMk
        ((hclamp.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).prodMk
          (hclamp.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))))
  let F' : C(P × ((ℝ × ℝ) × ℝ), PositiveFrame φ) :=
    ⟨fun y => F ((y.1, (((clamp y.2.2 : ℝ)) : AddCircle (2 : ℝ))),
      (clamp y.2.1.1, clamp y.2.1.2)), F.continuous.comp hcoe⟩
  obtain ⟨G, B, -, hB, hBfr, hBF⟩ :=
    exists_isFraming_of_equivariant he hd F' fun γ z t => hF γ (z, _) _
  refine ⟨fun q => G (q.1, q.2.2) q.2.1, fun q => (B (q.1, q.2.2) q.2.1).comp (L q.2), ?_,
    fun q c hc => ?_, fun q h₁ h₂ hu hr v => ?_⟩
  · exact hB.comp (((continuous_fst.prodMk (continuous_snd.comp
      ((FiberBundle.continuous_proj _ _).comp continuous_snd))).prodMk
        (continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))).prodMk
          (hLc.comp continuous_snd))
  · obtain ⟨y, hy⟩ := (hBfr (q.1, q.2.2)).2.2 q.2.1 c hc
    refine ⟨y, fun i => Eq.trans ?_ (hy i)⟩
    refine congrArg (TotalSpace.mk _) (congrArg (B (q.1, q.2.2) q.2.1) ?_)
    fin_cases i
    · rfl
    · rfl
    · exact Prod.ext (map_zero
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e q.2.1).toLinearMap) rfl
  · obtain ⟨⟨a₁, a₂⟩, x, u⟩ := q
    obtain ⟨z, rfl⟩ := (isPrincipalBundle_frames (o := o) he hd).surjective x
    have hrim' : ((⟨a₁, h₁⟩, ⟨a₂, h₂⟩) : unitInterval × unitInterval) ∈ unitSquareRim := by
      rcases hr with (h | h) | h | h
      exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
        Or.inr (Or.inr (Or.inl (Subtype.ext h))), Or.inr (Or.inr (Or.inr (Subtype.ext h)))]
    have hFz : F' (z, ((a₁, a₂), u)) = fr z u (a₁, a₂) := by
      change F ((z, (((projIcc 0 1 zero_le_one u : unitInterval) : ℝ) : AddCircle (2 : ℝ))),
        (projIcc 0 1 zero_le_one a₁, projIcc 0 1 zero_le_one a₂)) = _
      rw [projIcc_of_mem _ hu, projIcc_of_mem _ h₁, projIcc_of_mem _ h₂, hFrim _ _ hrim']
      change fr z (circleFold (((⟨u, hu⟩ : unitInterval) : ℝ) : AddCircle (2 : ℝ))) _ = _
      rw [circleFold_coe]
    refine (hBF z ((a₁, a₂), u) (L (EmbeddedFrames.proj z, u) v)).trans ?_
    rw [hFz, show fr z u (a₁, a₂) = _ from dif_pos (hrim _ hrim')]
    refine congrArg (TotalSpace.mk _) ?_
    have hv : ∑ i, stabCoord z (L (EmbeddedFrames.proj z, u) v) i • w z i = v := by
      refine hL (EmbeddedFrames.proj z, u) ?_
      rw [map_sum]
      simp only [map_smul, hLw]
      exact sum_stabCoord_smul_stabVec z rfl v.1 v.2
    conv_rhs => rw [← hv, map_sum]
    simp

end FusionFieldTheory
