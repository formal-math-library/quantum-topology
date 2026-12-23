import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The orientation that an `SO(n)`-structure gives

A manifold `W`, possibly with boundary or corners, immersed in the manifold of a structured bordism
of its dimension has its tangent spaces carried onto the fibres of `E` by the structure. When frames
of the fibres are chosen continuously up to rotations, as they are for a classifying pair of the
rotation group, they orient `W`: a local section of the principal bundle gives continuous frames,
and the determinant of the coordinates in them of vectors constant in a chart keeps its sign.

## Main results

* `HigherBord.PBordSimplex.mfderiv_mem_verticalSpace`: the differential of a map into the manifold
  of a bordism without parameters takes vertical tangent vectors as values.
* `HigherBord.StrSimplex.exists_orientation_of_forall_mem`: the orientation.
-/

open Bundle Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d : ℕ} {W : Type*} [TopologicalSpace W]

/-- The differential of a map into the manifold of a simplex of embedded bordisms without
parameters takes its values in the vertical tangent spaces; the source may have a boundary. -/
theorem PBordSimplex.mfderiv_mem_verticalSpace {H : Type*} [TopologicalSpace H] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {I : ModelWithCorners ℝ G H} [ChartedSpace H W]
    {k : Fin d → ℕ} (σ : PBordSimplex r n d k 0)
    {J : W → (Fin r → ℝ) × (Fin d → ℝ)}
    (hmem : ∀ w, ((J w).1, (J w).2, ExtSimplex.vertex 0) ∈ σ.M) {w : W}
    (hJ : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) J w)
    (v : TangentSpace I w) :
    mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) J w v ∈
      verticalSpace σ.M ((J w).1, (J w).2, ExtSimplex.vertex 0) := by
  let L : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] Ambient r d 0 :=
    (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
      (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin 1 → ℝ))
  let emb : ((Fin r → ℝ) × (Fin d → ℝ)) → Ambient r d 0 := fun u =>
    L u + (0, 0, (ExtSimplex.vertex (0 : Fin 1)).1)
  have hemb : ∀ u, emb u = Total.toAmbient (u.1, u.2, ExtSimplex.vertex 0) := fun u => by
    simp [emb, L, Total.toAmbient, Prod.ext_iff]
  refine mem_tangentSpace_iff.2 fun c F hF => ?_
  obtain ⟨hFs, -, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt (fun u => F (emb u)) ((fderiv ℝ F (emb (J w))).comp L) (J w) :=
    ((hFs.differentiable (by simp)) (emb (J w))).hasFDerivAt.comp (J w)
      (L.hasFDerivAt.add_const _)
  have hm := hd.hasMFDerivAt.comp w hJ.hasMFDerivAt
  have hzero : (fun u => F (emb u)) ∘ J =ᶠ[𝓝 w] fun _ => (0 : Fin c → ℝ) := by
    have hc : ContinuousAt (fun w' => emb (J w')) w :=
      (L.continuous.add continuous_const).continuousAt.comp hJ.continuousAt
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (by rw [hemb]; exact hxU))] with w' hw'
    have hin : emb (J w') ∈ Total.toAmbient '' σ.M ∩ U := ⟨⟨_, hmem w', (hemb _).symm⟩, hw'⟩
    rw [hMU] at hin
    exact hin.1
  have h0 : HasMFDerivAt I 𝓘(ℝ, Fin c → ℝ) ((fun u => F (emb u)) ∘ J) w 0 :=
    (hasMFDerivAt_const (0 : Fin c → ℝ) w).congr_of_eventuallyEq hzero
  have h := DFunLike.congr_fun (hasMFDerivAt_unique hm h0) v
  rw [hemb] at h
  exact h

variable [NeZero n] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [ChartedSpace H W] [IsManifold I ∞ W]
  {k : Fin n → ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- A manifold immersed in the manifold of a structured bordism without parameters, for a
classifying pair of the rotation group, has an orientation such that at every point some positive
basis of the tangent space goes, by the structure, to a frame of the pair. -/
theorem StrSimplex.exists_orientation_of_forall_mem
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0)
    {J : W → (Fin r → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ J)
    (hd : ∀ w, Function.Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J w))
    (hmem : ∀ w, ((J w).1, (J w).2, ExtSimplex.vertex 0) ∈ σ.M) :
    ∃ o : Manifold.Orientation I W, ∀ w,
      ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace I w))
        (q : Q), b.orientation = o.toFun w ∧
        ∀ i, ((Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0),
            (extendZero r (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J w (b i)).1,
              (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J w (b i)).2)),
            (⟨OrthonormalFrameB.proj (φ q),
                OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let D : ∀ w, TangentSpace I w →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun w =>
    mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J w
  let x : W → σ.M := fun w => ⟨((J w).1, (J w).2, ExtSimplex.vertex 0), hmem w⟩
  have hJd : ∀ w, MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J w :=
    hJ.mdifferentiable (by simp)
  let f : W → X := fun w => σ.base (x w)
  have hx : Continuous x := Continuous.subtype_mk
    (Continuous.prodMk (continuous_fst.comp hJ.continuous)
      ((continuous_snd.comp hJ.continuous).prodMk continuous_const)) _
  have hf : Continuous f := σ.continuous_base.comp hx
  have hDv : ∀ w v, D w v ∈ verticalSpace σ.M (x w).1 := fun w v =>
    σ.toPBordSimplex.mfderiv_mem_verticalSpace hmem (hJd w) v
  have hA : ∀ w, ∃ A : TangentSpace I w ≃ₗ[ℝ] E (f w),
      ∀ v, A v = σ.triv (x w) ⟨D w v, hDv w v⟩ := by
    intro w
    let L : TangentSpace I w →ₗ[ℝ] verticalSpace σ.M (x w).1 :=
      (D w).toLinearMap.codRestrict _ (hDv w)
    have hL : Function.Injective L := fun a b h => hd w (congrArg Subtype.val h)
    have : FiniteDimensional ℝ (TangentSpace I w) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have hrk : finrank ℝ (TangentSpace I w) = finrank ℝ (verticalSpace σ.M (x w).1) :=
      hn.trans (σ.toPBordSimplex.finrank_verticalSpace (x w).2).symm
    exact ⟨(LinearMap.linearEquivOfInjective L hL hrk).trans (σ.triv (x w)), fun v => rfl⟩
  choose A hA using hA
  have hgraph : ∀ w (v : TangentSpace I w),
      ((Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0),
        (extendZero r (D w v).1, (D w v).2)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f w) (A w v)) ∈ σ.graphInf := fun w v =>
    ⟨⟨((x w).1, D w v), (x w).2, hDv w v⟩, Prod.ext rfl (by rw [hA]; rfl)⟩
  -- a frame of the pair over the label of a point, as a basis of the fibre there
  have hfib : ∀ w q, pr q = f w → ∃ S : OrthonormalBasis (Fin n) ℝ (E (f w)), ∀ i,
      (⟨f w, S i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ := by
    intro w q hq
    have hgen : ∀ (p : OrthonormalFrameB n E) (y : X), p.proj = y →
        ∃ S : OrthonormalBasis (Fin n) ℝ (E y), ∀ i,
          (⟨y, S i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨p.proj, p.basis i⟩ := by
      rintro p _ rfl
      exact ⟨p.basis, fun _ => rfl⟩
    exact hgen (φ q) (f w) ((hφ.2.2.2.1 q).trans hq)
  choose S hS using hfib
  let B : ∀ w q, pr q = f w → Basis (Fin n) ℝ (TangentSpace I w) := fun w q hq =>
    (S w q hq).toBasis.map (A w).symm
  have hB : ∀ w q hq i, A w (B w q hq i) = S w q hq i := fun w q hq i => by simp [B]
  have hfr : ∀ w q hq i, ((Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0),
      (extendZero r (D w ((B w q hq).reindex (finCongr hn.symm) i)).1,
        (D w ((B w q hq).reindex (finCongr hn.symm) i)).2)),
      (⟨OrthonormalFrameB.proj (φ q),
          OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
    intro w q hq i
    have h : TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f w)
        (A w ((B w q hq).reindex (finCongr hn.symm) i)) =
        ⟨OrthonormalFrameB.proj (φ q),
          OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ := by
      rw [Basis.reindex_apply, hB]
      exact hS w q hq _
    exact h ▸ hgraph w _
  have hrot : ∀ q q', OrthonormalFrameB.proj (φ q) = OrthonormalFrameB.proj (φ q') →
      ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
        φ q' = g • φ q := by
    intro q q' hq
    obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq ((hφ.2.2.2.1 q).symm.trans (hq.trans (hφ.2.2.2.1 q')))
    exact ⟨g.1, MonoidHom.mem_ker.1 g.2, by rw [← hg, hφ.2.2.2.2 g q]; rfl⟩
  have hind : ∀ w q hq q' hq', ((B w q hq).reindex (finCongr hn.symm)).orientation =
      ((B w q' hq').reindex (finCongr hn.symm)).orientation := by
    intro w q hq q' hq'
    have hmap : ((B w q hq).reindex (finCongr hn.symm)).map
        (LinearEquiv.refl ℝ (TangentSpace I w)) =
          (B w q hq).reindex (finCongr hn.symm) :=
      DFunLike.ext _ _ fun i => by simp
    rw [← hmap]
    exact σ.orientation_map_eq_of_mem_graphInf hrot _ _ (LinearEquiv.refl ℝ _)
      ((extendZeroProd r n).comp (D w).toLinearMap) (hfr w q hq) (hfr w q' hq')
  choose q₀ hq₀ using fun w => hφ.1.surjective (f w)
  refine ⟨⟨fun w => ((B w (q₀ w) (hq₀ w)).reindex (finCongr hn.symm)).orientation, ?_⟩,
    fun w => ⟨_, q₀ w, rfl, hfr w (q₀ w) (hq₀ w)⟩⟩
  intro w₀
  obtain ⟨e, he, -⟩ := hφ.1 (f w₀)
  have hnhd : ∀ᶠ w in 𝓝 w₀, f w ∈ e.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  let s : W → Q := fun w => e.toOpenPartialHomeomorph.symm (f w, 1)
  have hs : ∀ w, f w ∈ e.baseSet → pr (s w) = f w := fun w hw => e.proj_symm_apply' hw
  have hsc : ContinuousAt s w₀ :=
    (e.toOpenPartialHomeomorph.symm.continuousAt (e.mem_target.2 he)).comp
      (hf.continuousAt.prodMk continuousAt_const)
  let C : Basis (Fin n) ℝ (TangentSpace I w₀) := B w₀ (s w₀) (hs w₀ he)
  -- the vectors constant in the chart at `w₀`
  let u : Fin n → ∀ w, TangentSpace I w := fun i w =>
    tangentCoordChange I w₀ w w (C i)
  have hu₀ : ∀ i, u i w₀ = C i := fun i => tangentCoordChange_self (I := I)
      (mem_extChartAt_source (I := I) w₀)
  have hu : ∀ i, ContinuousAt
      (fun w => (⟨w, u i w⟩ : TangentBundle I W)) w₀ := by
    intro i
    let c : EuclideanSpace ℝ (Fin n) := C i
    refine (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin n))
      (fun w => (⟨w, u i w⟩ : TangentBundle I W)) (x₀ := w₀)).2
        ⟨continuousAt_id, (continuousAt_const (y := c)).congr ?_⟩
    filter_upwards [(chartAt H w₀).open_source.mem_nhds
      (mem_chart_source _ w₀)] with w hw
    exact ((Manifold.tangentCoordChangeEquiv (I := I) hw).apply_symm_apply (C i)).symm
  let M : W → Matrix (Fin n) (Fin n) ℝ := fun w => Matrix.of fun i j =>
    if h : f w ∈ e.baseSet then (inner ℝ (S w (s w) (hs w h) i) (A w (u j w)) : ℝ) else 0
  have hMc : ∀ i j, ContinuousAt (fun w => M w i j) w₀ := by
    intro i j
    let O : Set W := f ⁻¹' e.baseSet
    have hO : IsOpen O := e.open_baseSet.preimage hf
    have hT : ContinuousAt (fun w => tangentMap I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) J
        ⟨w, u j w⟩) w₀ :=
      (hJ.continuous_tangentMap (by simp)).continuousAt.comp (hu j)
    have hD : ContinuousAt (fun w => D w (u j w)) w₀ :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous).continuousAt.comp hT
    have hb : ContinuousAt
        (fun w => (⟨((x w).1, D w (u j w)), (x w).2, hDv w _⟩ : verticalBundle σ.M)) w₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (((continuous_subtype_val.comp hx).continuousAt).prodMk hD)
    have hAv : ContinuousAt (fun w =>
        (⟨f w, A w (u j w)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) w₀ :=
      (σ.continuous_total.continuousAt.comp hb).congr (Eventually.of_forall fun w => by
        exact (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f w))
          (hA w (u j w))).symm)
    have hv : ∀ w : O, pr (s w) = f w := fun w => hs w.1 w.2
    have hval : ContinuousAt (Subtype.val : O → W) ⟨w₀, he⟩ := continuous_subtype_val.continuousAt
    have hso : ContinuousAt (fun w : O => s w.1) ⟨w₀, he⟩ :=
      ContinuousAt.comp (g := s) (f := (Subtype.val : O → W)) (x := (⟨w₀, he⟩ : O)) hsc hval
    have hSv : ContinuousAt (fun w : O =>
        (⟨f w, S w.1 (s w) (hv w) i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ⟨w₀, he⟩ := by
      refine ((((OrthonormalFrameB.continuous_basis_apply (n := n) (E := E) i).comp
        hφ.2.2.1).continuousAt).comp (f := fun w : O => s w.1) hso).congr ?_
      exact Eventually.of_forall fun w => (hS w.1 (s w.1) (hv w) i).symm
    have hAo : ContinuousAt (fun w : O =>
        (⟨f w, A w.1 (u j w.1)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ⟨w₀, he⟩ :=
      ContinuousAt.comp (f := (Subtype.val : O → W)) hAv hval
    have hin : ContinuousAt (fun w : O =>
        (inner ℝ (S w.1 (s w) (hv w) i) (A w.1 (u j w.1)) : ℝ)) ⟨w₀, he⟩ :=
      ContinuousAt.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
        (b := fun w : O => f w) hSv hAo
    have hMO : ContinuousAt (fun w : O => M w.1 i j) ⟨w₀, he⟩ :=
      hin.congr (Eventually.of_forall fun w => by
        simp only [M, Matrix.of_apply]
        rw [dif_pos (show f w.1 ∈ e.baseSet from w.2)])
    exact (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (g := fun w => M w i j)).1 hMO
  have hdetc : ContinuousAt (fun w => (M w).det) w₀ :=
    (Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hMc i j)
  have hM₀ : M w₀ = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, dif_pos he, hu₀]
    rw [hB w₀ (s w₀) (hs w₀ he) j, Matrix.one_apply]
    exact orthonormal_iff_ite.1 (S w₀ (s w₀) (hs w₀ he)).orthonormal i j
  have hpos : ∀ᶠ w in 𝓝 w₀, 0 < (M w).det :=
    hdetc.eventually (lt_mem_nhds (by
      show 0 < (M w₀).det
      rw [hM₀, Matrix.det_one]
      exact one_pos))
  filter_upwards [hpos, hnhd, (chartAt H w₀).open_source.mem_nhds
    (mem_chart_source _ w₀)] with w hw hwe hwc
  refine ⟨Manifold.tangentCoordChangeEquiv hwc, fun v => rfl, ?_⟩
  rw [hind w (q₀ w) (hq₀ w) (s w) (hs w hwe), hind w₀ (q₀ w₀) (hq₀ w₀) (s w₀) (hs w₀ he)]
  have hor : ((C.reindex (finCongr hn.symm)).map
      (Manifold.tangentCoordChangeEquiv hwc).symm).orientation =
      ((B w (s w) (hs w hwe)).reindex (finCongr hn.symm)).orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    have hdet : (B w (s w) (hs w hwe)).det (fun j => u j w) = (M w).det := by
      rw [Basis.det_apply]
      congr 1
      ext i j
      simp only [M, Matrix.of_apply, dif_pos hwe]
      rw [← (S w (s w) (hs w hwe)).repr_apply_apply]
      simp [B, Basis.toMatrix_apply]
    have hcomp : (((C.reindex (finCongr hn.symm)).map
        (Manifold.tangentCoordChangeEquiv hwc).symm : _ → TangentSpace I w) ∘
          finCongr hn.symm) = fun j => u j w := by
      funext j
      simp [u]
      rfl
    rw [hcomp, hdet]
    exact hw
  rw [← hor, Basis.orientation_map, ← Orientation.map_symm]
  exact Equiv.apply_symm_apply _ _

end HigherBord
