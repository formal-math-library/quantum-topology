/-
Positive frames of a manifold pulled back from frames on space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismImage
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean

/-!
# Frames pulled back from space

A part of an oriented manifold that lies in space by an orientation-preserving map takes over the
structure given there by positive frames: a positive frame of the manifold goes to the positive
frame with its coordinates. As positive frames form a contractible space, these frames extend
from a compact part to the whole manifold.

## Main results

* `FusionFieldTheory.exists_pullbackFrames`: the frames.
-/

open Bundle Module Set Function Topology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {L : ∀ m : M, TangentSpace (𝓡∂ 3) m →ₗ[ℝ] W}

omit [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] in
/-- The differential of a map smooth on an open set is continuous on its tangent vectors. -/
theorem continuous_mfderiv_mk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    {U : Set M} (hU : IsOpen U) (hf : ∀ m ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, V) ∞ f m) {Z : Type*}
    [TopologicalSpace Z] {x : Z → M} {v : ∀ z, TangentSpace (𝓡∂ 3) (x z)}
    (hv : Continuous fun z => (⟨x z, v z⟩ : TangentBundle (𝓡∂ 3) M)) (hx : ∀ z, x z ∈ U) :
    Continuous fun z => (mfderiv (𝓡∂ 3) 𝓘(ℝ, V) f (x z) (v z) : V) := by
  have h0 := (ContMDiffOn.continuousOn_tangentMapWithin (I := 𝓡∂ 3) (I' := 𝓘(ℝ, V))
    (f := f) (s := U) (n := ∞) (fun m hm => (hf m hm).contMDiffWithinAt) (by simp)
    hU.uniqueMDiffOn).comp_continuous hv hx
  have h2 := continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp h0)
  refine h2.congr fun z => ?_
  exact congrArg (fun A : TangentSpace (𝓡∂ 3) (x z) →L[ℝ] V => A (v z))
    (mfderivWithin_of_isOpen (I := 𝓡∂ 3) (I' := 𝓘(ℝ, V)) (f := f) hU (hx z))

/-- **Frames pulled back from space.** -/
theorem exists_pullbackFrames
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle (𝓡∂ 3) M => L ξ.1 ξ.2)
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ x, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e x).proj, (e x).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {Ψ : M → EuclideanSpace ℝ (Fin 3)} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hΨ : ∀ m ∈ U, ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m)
    (hΨo : ∀ m ∈ U, o.PreservesAt (Manifold.Orientation.euclidean 3) Ψ m) :
    ∃ F : C(EmbeddedFrames o L, PositiveFrame φ),
      (∀ (g : Matrix.rotationGroup 3) z, F (g • z) = g • F z) ∧
      ∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)), EmbeddedFrames.proj z ∈ K →
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        (⟨(e (Ψ (EmbeddedFrames.proj z))).proj, (e (Ψ (EmbeddedFrames.proj z))).basis.repr.symm
          (mfderiv (𝓡∂ 3) (𝓡 3) Ψ (EmbeddedFrames.proj z) v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(F z).proj, (F z).vec i⟩ := by
  classical
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let : SMul (Matrix.rotationGroup 3) (EmbeddedFrames o L) :=
    (inferInstance : MulAction (Matrix.rotationGroup 3) (EmbeddedFrames o L)).toSMul
  choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
  let dΨ : ∀ z : EmbeddedFrames o L, Fin 3 → EuclideanSpace ℝ (Fin 3) := fun z i =>
    mfderiv (𝓡∂ 3) (𝓡 3) Ψ (EmbeddedFrames.proj z) (b z i)
  let pt : EmbeddedFrames o L → OrthonormalFrameB 3 E := fun z => e (Ψ (EmbeddedFrames.proj z))
  let val : EmbeddedFrames o L → Fin 3 → TotalSpace (EuclideanSpace ℝ (Fin 3)) E := fun z i =>
    ⟨(pt z).proj, (pt z).basis.repr.symm (dΨ z i)⟩
  -- the combination is positive
  have hex : ∀ z, EmbeddedFrames.proj z ∈ U → ∃ y : PositiveFrame φ,
      ∀ i, val z i = ⟨y.proj, y.vec i⟩ := by
    intro z hz
    obtain ⟨A, hA, ho⟩ := hΨo _ hz
    rw [← hbo z] at ho
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => A (b z i) := by
      refine (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
        finrank_euclideanSpace_fin A.finrank_eq (b z) _ A).1 (ho.trans ?_)
      exact (Basis.orientation_reindex _ _).symm
    have hd : 0 < (Matrix.of fun i k => dΨ z i k : Matrix (Fin 3) (Fin 3) ℝ).det := by
      have hdet' : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (dΨ z) :=
        lt_of_lt_of_eq hdet (congrArg _ (funext fun i => hA (b z i)))
      refine lt_of_lt_of_eq hdet' ?_
      rw [Basis.det_apply, ← Matrix.det_transpose]
      congr 1
    obtain ⟨y, hy⟩ := he (Ψ (EmbeddedFrames.proj z))
    obtain ⟨y', hy'⟩ := y.exists_recombine hd
    refine ⟨y', fun i => Eq.trans ?_ (hy' i)⟩
    obtain ⟨x, w, hw⟩ := y
    obtain rfl : (pt z).proj = x := congrArg TotalSpace.proj (hy 0)
    refine congrArg (TotalSpace.mk _) ((((pt z).basis.sum_repr_symm _).symm).trans ?_)
    exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (TotalSpace.mk_inj.1 (hy k))
  choose F₀ hF₀ using hex
  let f₀ : EmbeddedFrames o L → PositiveFrame φ := fun z =>
    if hz : EmbeddedFrames.proj z ∈ U then F₀ z hz else Classical.arbitrary _
  have hf₀v : ∀ z i (v : TangentSpace (𝓡∂ 3) (EmbeddedFrames.proj z)),
      EmbeddedFrames.proj z ∈ U → L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      (⟨(pt z).proj, (pt z).basis.repr.symm
        (mfderiv (𝓡∂ 3) (𝓡 3) Ψ (EmbeddedFrames.proj z) v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(f₀ z).proj, (f₀ z).vec i⟩ := by
    intro z i v hz hv
    obtain rfl : v = b z i := hL _ (hv.trans (hb z i).symm)
    rw [show f₀ z = F₀ z hz from dif_pos hz]
    exact hF₀ z hz i
  -- continuity
  have hf₀c : ContinuousOn f₀ (EmbeddedFrames.proj ⁻¹' U) := by
    refine continuousOn_iff_continuous_domRestrict.2
      (PositiveFrame.isInducing_toProd.continuous_iff.2 ?_)
    let S := EmbeddedFrames.proj (o := o) (L := L) ⁻¹' U
    have hproj : Continuous fun z : S => EmbeddedFrames.proj (o := o) (L := L) z.1 :=
      EmbeddedFrames.continuous_proj.comp continuous_subtype_val
    have hTan : ∀ i, Continuous fun z : S =>
        (⟨EmbeddedFrames.proj z.1, b z.1 i⟩ : TangentBundle (𝓡∂ 3) M) := fun i =>
      continuous_mk_of_comp_injective hL hLc hproj (v := fun z : S => b z.1 i)
        ((((continuous_apply i).comp EmbeddedFrames.continuous_vec).comp
          continuous_subtype_val).congr fun z => (hb z.1 i).symm)
    have hd : ∀ i, Continuous fun z : S => dΨ z.1 i := fun i => by
      exact continuous_mfderiv_mk hU hΨ (hTan i) fun z => z.2
    have hpt : Continuous fun z : S => pt z.1 :=
      e.continuous.comp (ContinuousOn.comp_continuous
        (fun m hm => (hΨ m hm).continuousAt.continuousWithinAt) hproj fun z => z.2)
    have hc : ∀ i, Continuous fun z : S =>
        (⟨(f₀ z.1).proj, (f₀ z.1).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) := fun i => by
      refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 3)) (E := E) Finset.univ
        (f := fun z : S => (pt z.1).proj) (OrthonormalFrameB.continuous_proj.comp hpt)
        (c := fun k z => dΨ z.1 i k) (v := fun k z => (pt z.1).basis k)
        (fun k _ => (PiLp.continuous_apply 2 _ k).comp (hd i))
        (fun k _ => (OrthonormalFrameB.continuous_basis_apply k).comp hpt)).congr fun z => ?_
      refine Eq.trans (congrArg (TotalSpace.mk _) ((pt z.1).basis.sum_repr_symm _)) ?_
      exact hf₀v z.1 i _ z.2 (hb z.1 i)
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp (hc 0)).prodMk
      (continuous_pi hc)
  have hf₀g : ∀ z, EmbeddedFrames.proj z ∈ U → ∀ g : Matrix.rotationGroup 3,
      f₀ (g • z) = g • f₀ z := by
    intro z hz g
    have key : ∀ i, (⟨(f₀ (g • z)).proj, (f₀ (g • z)).vec i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(f₀ z).proj, (g • f₀ z).vec i⟩ := fun i => by
      have hgz : L (EmbeddedFrames.proj z) (∑ k, g.1.1 i k • b z k) =
          EmbeddedFrames.vec (g • z) i := by
        rw [EmbeddedFrames.vec_smul, map_sum]
        simp only [map_smul, hb]
      refine (hf₀v (g • z) i (∑ k, g.1.1 i k • b z k) hz hgz).symm.trans ?_
      have hval := fun k => hf₀v z k (b z k) hz (hb z k)
      have hp0 : (pt z).proj = (f₀ z).proj := congrArg TotalSpace.proj (hval 0)
      rw [PositiveFrame.vec_smul]
      generalize hy : f₀ z = y at hval hp0 ⊢
      obtain ⟨x, w, hw⟩ := y
      obtain rfl : (pt z).proj = x := hp0
      refine congrArg (TotalSpace.mk _) ?_
      refine ((congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _)).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      exact ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)).trans
        (congrArg (_ • ·) (TotalSpace.mk_inj.1 (hval k)))
    exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj (key 0)) key
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin 3 → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph, hxc⟩
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_smul_eqOn hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) hK hU hKU hf₀c hf₀g
  exact ⟨F, hF, fun z i v hz hv => (hf₀v z i v (hKU hz) hv).trans
    (congrArg (fun y : PositiveFrame φ => (⟨y.proj, y.vec i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) (hFK hz).symm)⟩

end FusionFieldTheory
