/-
The connection of the frames and its naturality under isometries.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus

/-!
# The connection of the frames

On the manifold of frames of a framing representation the form `proj (N^* dN)` of the polar
normalisation `N` is smooth, equivariant and reproduces the Lie algebra on the orbits.  An
isometry of Hilbert spaces induces an equivariant smooth map of frames that preserves it.

## Main definitions and results

* `ChernSimons.Universal.frameConnection R K`: the connection form.
* `contMDiff_frameConnection`, `frameConnection_equivariant`, `frameConnection_vertical`: the
  three laws of a connection.
* `FrameSpace.map`: the map of frames of an isometry, `frameConnection_map`: it preserves the
  connection.
* `frameConnection_mfderiv`: the pull back by a map, read on linear maps.
-/

open ContinuousLinearMap MulOpposite Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.Universal

/-- A smooth map to the model space with identity differential sends a tangent vector smoothly to
its base point and the vector itself. -/
theorem contMDiff_val_tangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {M : Type*}
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] {f : M → X}
    (hf : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ f)
    (hd : ∀ m, HasMFDerivAt 𝓘(ℝ, X) 𝓘(ℝ, X) f m (ContinuousLinearMap.id ℝ X)) :
    ContMDiff 𝓘(ℝ, X).tangent 𝓘(ℝ, X × X) ∞
      fun w : TangentBundle 𝓘(ℝ, X) M => (f w.1, @id X w.2) := by
  refine (hf.comp (Bundle.contMDiff_proj _)).prodMk_space ?_
  have h := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) X 𝓘(ℝ, X)).comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))
  refine h.congr fun w => ?_
  show w.2 = mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) f w.1 w.2
  rw [(hd w.1).mfderiv]
  rfl

/-- A function smooth on pairs read on the tangent bundle of an open set of a normed space. -/
theorem contMDiff_comp_val_tangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] {f : M → X}
    (hf : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ f)
    (hd : ∀ m, HasMFDerivAt 𝓘(ℝ, X) 𝓘(ℝ, X) f m (ContinuousLinearMap.id ℝ X))
    {S : Set X} (hS : IsOpen S) (hfS : ∀ m, f m ∈ S) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : X × X → F} (hΦ : ContDiffOn ℝ ∞ Φ {z | z.1 ∈ S}) :
    ContMDiff 𝓘(ℝ, X).tangent 𝓘(ℝ, F) ∞
      fun w : TangentBundle 𝓘(ℝ, X) M => Φ (f w.1, @id X w.2) := fun w =>
  (hΦ.contDiffAt ((hS.preimage continuous_fst).mem_nhds (hfS w.1))).comp_contMDiffAt
    (contMDiff_val_tangent hf hd w)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (R : FrameRep I G) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The connection `proj (N^* dN)` on the frames of `R` in `K`. -/
def frameConnection (F : FrameSpace R K) : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ
    (Fin R.n) →L[ℂ] K) F →L[ℝ] GroupLieAlgebra I G :=
  R.proj ∘L (adjointComp (EuclideanSpace ℂ (Fin R.n)) K
      (normalise F.val) ∘L fderiv ℝ normalise F.val)

/-- The connection is the form of the frames. -/
theorem frameConnection_apply (F : FrameSpace R K)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F) :
    @id E (frameConnection R K F v) = frameForm R.proj F.val v :=
  rfl

/-- The connection is smooth on the tangent bundle. -/
theorem contMDiff_frameConnection :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K).tangent 𝓘(ℝ, E) ∞
      fun w : TangentBundle 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) (FrameSpace R K) => @id E
          (frameConnection R K w.1 w.2) := by
  let J := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
  have hc : ContMDiff J J ∞ (Subtype.val : FrameSpace R K → EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    FrameSpace.contMDiff_coe
  have hm : ∀ F : FrameSpace R K, HasMFDerivAt J J Subtype.val F
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)) := FrameSpace.hasMFDerivAt_coe
  exact contMDiff_comp_val_tangent hc hm (frames (EuclideanSpace ℂ (Fin R.n)) K).isOpen
      (fun F => F.2) (contDiffOn_frameForm R.proj)

/-- The differential of the action of one element is composition with its operator. -/
theorem mfderiv_smul_frame (g : G) (F : FrameSpace R K)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F) :
    @id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (fun q : FrameSpace R K => op g • q) F v) =
      @id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) v ∘L R.rep g := by
  let C : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin R.n)) K).flip
        (R.rep g)).restrictScalars ℝ
  have h : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ
      (Fin R.n) →L[ℂ] K) (fun q : FrameSpace R K => (op g • q).val) F
      (C.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K))) :=
    C.hasFDerivAt.hasMFDerivAt.comp F (FrameSpace.hasMFDerivAt_coe F)
  exact congr($((FrameSpace.mfderiv_coe_comp
    ((FrameSpace.contMDiff_const_smul g F).mdifferentiableAt (by simp))).symm.trans h.mfderiv) v)

/-- The connection is equivariant. -/
theorem frameConnection_equivariant (g : G) (F : FrameSpace R K)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F) :
    frameConnection R K (op g • F) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ
        (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (fun q : FrameSpace R K => op g • q) F v) =
      LieGroup.adjoint I G g⁻¹ (frameConnection R K F v) := by
  show frameForm R.proj (F.val ∘L R.rep g)
    (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (fun q : FrameSpace R K => op g • q) F v)) = _
  rw [mfderiv_smul_frame R K g F v]
  exact frameForm_comp_rep R F.2 g _

/-- The differential of the orbit map at the identity is composition with the differential of the
representation. -/
theorem mfderiv_orbit_frame (F : FrameSpace R K) (ξ : GroupLieAlgebra I G) :
    @id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (fun a : G => op a • F) 1 ξ) = F.val ∘L R.deriv ξ := by
  let C : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) →L[ℝ]
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n))
        (EuclideanSpace ℂ (Fin R.n)) K F.val).restrictScalars ℝ
  have hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      (fun a : G => op a • F) 1 :=
    ((FrameSpace.contMDiff_smul (R := R) (K := K)).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  exact congr($((FrameSpace.mfderiv_coe_comp hd).symm.trans
    (C.hasFDerivAt.hasMFDerivAt.comp (1 : G) R.hasMFDerivAt_rep).mfderiv) ξ)

/-- The connection reproduces the Lie algebra on the orbits. -/
theorem frameConnection_vertical (F : FrameSpace R K) (ξ : GroupLieAlgebra I G) :
    frameConnection R K F (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
        (fun a : G => op a • F) 1 ξ) = ξ := by
  show frameForm R.proj F.val (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) (fun a : G => op a • F) 1 ξ)) = ξ
  rw [mfderiv_orbit_frame R K F ξ]
  exact frameForm_vertical R F.2 ξ

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- The pull back of the connection by a map is read on the linear maps. -/
theorem frameConnection_mfderiv {f : X → FrameSpace R K} {x : X}
    (hf : MDifferentiableAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) f x)
        (v : TangentSpace IX x) :
    @id E (frameConnection R K (f x) (mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) f x v)) =
      frameForm R.proj (f x).val (mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
          (fun y => (f y).val) x v) := by
  rw [FrameSpace.mfderiv_coe_comp hf]
  rfl

variable {R K} (j : K →L[ℂ] K') (hj : adjoint j ∘L j = 1)
include hj

/-- The frames carried by an isometry of Hilbert spaces. -/
def FrameSpace.map (F : FrameSpace R K) : FrameSpace R K' :=
  ⟨j ∘L F.val, by
    show IsUnit (gram (j ∘L F.val))
    rw [gram_isometry_comp j hj]
    exact F.2⟩

/-- The map of frames is composition with the isometry. -/
@[simp]
theorem FrameSpace.coe_map (F : FrameSpace R K) :
    (FrameSpace.map j hj F).val = j ∘L F.val :=
  rfl

/-- The map of frames commutes with the action. -/
theorem FrameSpace.map_smul (g : Gᵐᵒᵖ) (F : FrameSpace R K) :
    FrameSpace.map j hj (g • F) = g • FrameSpace.map j hj F :=
  FrameSpace.ext (ContinuousLinearMap.comp_assoc j F.val (R.rep (unop g))).symm

/-- The map of frames has composition with the isometry as differential. -/
theorem FrameSpace.mfderiv_map (F : FrameSpace R K)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F) :
    @id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K')
        (FrameSpace.map j hj) F v) =
      j ∘L @id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) v := by
  let C : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K') :=
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) K K' j).restrictScalars ℝ
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ
      (Fin R.n) →L[ℂ] K') (FrameSpace.map j hj) F :=
    (FrameSpace.contMDiffAt_iff.2
      ((C.contMDiff.comp (FrameSpace.contMDiff_coe (R := R) (K := K))) F)).mdifferentiableAt
        (by simp)
  have h : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ
      (Fin R.n) →L[ℂ] K') (fun q => (FrameSpace.map (R := R) j hj q).val) F
      (C.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K))) :=
    C.hasFDerivAt.hasMFDerivAt.comp F (FrameSpace.hasMFDerivAt_coe F)
  exact congr($((FrameSpace.mfderiv_coe_comp hd).symm.trans h.mfderiv) v)

/-- The map of frames is smooth. -/
theorem FrameSpace.contMDiff_map :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K') ∞
        (FrameSpace.map (R := R) j hj) :=
  FrameSpace.contMDiff_iff.2
    (((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ
        (Fin R.n)) K K' j).restrictScalars ℝ).contMDiff.comp
      FrameSpace.contMDiff_coe)

/-- The derivative of the normalisation commutes with isometries of the Hilbert space. -/
theorem fderiv_normalise_isometry_comp {F : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K}
    (hF : F ∈ frames (EuclideanSpace ℂ (Fin R.n)) K) (v : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :
    fderiv ℝ normalise (j ∘L F) (j ∘L v) = j ∘L fderiv ℝ normalise F v := by
  let C : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K') :=
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) K K' j).restrictScalars ℝ
  have hjF : j ∘L F ∈ frames (EuclideanSpace ℂ (Fin R.n)) K' :=
      (FrameSpace.map (R := R) j hj ⟨F, hF⟩).2
  have h1 : HasFDerivAt (normalise ∘ C) ((fderiv ℝ normalise (C F)).comp C) F :=
    ((contDiffAt_normalise hjF).differentiableAt (by simp)).hasFDerivAt.comp F C.hasFDerivAt
  have h2 : HasFDerivAt (C ∘ normalise) (C.comp (fderiv ℝ normalise F)) F :=
    C.hasFDerivAt.comp F ((contDiffAt_normalise hF).differentiableAt (by simp)).hasFDerivAt
  have he : normalise ∘ C = C ∘ normalise := funext fun F' => normalise_isometry_comp j hj F'
  rw [he] at h1
  exact congr($(h1.unique h2) v)

/-- The map of frames preserves the connection. -/
theorem frameConnection_map (F : FrameSpace R K)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F) :
    frameConnection R K' (FrameSpace.map j hj F)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K')
            (FrameSpace.map j hj) F v) =
      frameConnection R K F v := by
  show frameForm R.proj (j ∘L F.val)
    (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K')
        (FrameSpace.map j hj) F v)) =
      frameForm R.proj F.val (@id (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) v)
  rw [FrameSpace.mfderiv_map j hj F v, frameForm, frameForm,
    fderiv_normalise_isometry_comp j hj F.2, normalise_isometry_comp j hj, adjoint_comp,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (adjoint j), hj, one_def]
  rfl

end ChernSimons.Universal
