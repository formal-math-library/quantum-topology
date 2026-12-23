/-
The torus with the spin structure of its invariant frames.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Components
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.Model
import Canon.Lemmas.Manifold.FlatTorusSpin
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# The torus with the spin structure of its invariant frames

On the flat torus the frames with constant coordinates are a section of the frame bundle, and
spin structures that are trivial on it are isomorphic.  One of them is pulled back from the
transport of the positive matrices of size three; the exchange of the two coordinates carries it
to the one of the torus with the other orientation.

## Main definitions

* `Manifold.FlatTorus.frameField`
* `Manifold.FlatTorus.IsTrivialOnConstantFrames`
* `Manifold.FlatTorus.lieSpin`, `Canon.SpinTQFT.lieTorus`
* `Manifold.FlatTorus.coordSwap`

## Main results

* `Manifold.RigidSpinStructure.isPullback_id_of_section`
* `Manifold.FlatTorus.isPullback_coordSwap`
-/

open scoped Manifold ContDiff
open Module Function

noncomputable section

namespace Manifold

namespace RigidSpinStructure

open OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M}

/-- Structures with one transport on the loops of a frame field are isomorphic on a connected
manifold. -/
theorem isPullback_id_of_section (q q' : RigidSpinStructure o) (F : C(M, OrientedFrameBundle o))
    (hF : ∀ x, proj (F x) = x)
    (h : ∀ (x : M) (γ : Path x x),
      q.toFun (γ.map F.continuous) = q'.toFun (γ.map F.continuous)) :
    q.IsPullback id q' ∅ := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  rw [isPullback_id_empty_iff_spinStructure_eq (p₀ := F x₀) q q']
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  induction g using Quotient.inductionOn with
  | h ℓ =>
    show q.toFun ℓ = q'.toFun ℓ
    let γ : Path x₀ x₀ := (ℓ.map proj.continuous).cast (hF x₀).symm (hF x₀).symm
    let k : Path (F x₀) (F x₀) := ℓ.trans (γ.map F.continuous).symm
    have hγ : (γ.map F.continuous).map proj.continuous = ℓ.map proj.continuous :=
      Path.ext (funext fun t => hF _)
    have hk : FundamentalGroup.map proj (F x₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk k)) = 1 := by
      show Path.Homotopic.Quotient.mk (k.map proj.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl _)
      refine Path.Homotopic.Quotient.eq.2 ?_
      rw [Path.map_trans, ← Path.map_symm, hγ]
      exact Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩
    have e : q.toFun k = q'.toFun k := SpinStructureB.apply_eq_of_map_proj_eq_one
      (q.spinStructure (F x₀)) (q'.spinStructure (F x₀)) hk
    rw [q.map_trans, q'.map_trans, ← q.transport_toFun (γ.map F.continuous).symm,
      ← q'.transport_toFun (γ.map F.continuous).symm, PathTransport.toFun_symm,
      PathTransport.toFun_symm, q.transport_toFun, q'.transport_toFun, h x₀ γ] at e
    exact mul_right_cancel e

end RigidSpinStructure

namespace FlatTorus

open OrientedFrameBundle

variable {d : ℕ}

/-- A fixed tuple of vectors at a variable point is continuous in the tangent bundle. -/
theorem continuous_mk_tangent (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : FlatTorus d => (⟨x, v⟩ : TangentBundle (𝓡 d) (FlatTorus d)) := by
  refine isQuotientMap_proj.continuous_iff.2 ?_
  have h : ((fun x : FlatTorus d => (⟨x, v⟩ : TangentBundle (𝓡 d) (FlatTorus d))) ∘ proj) =
      fun z => tangentMap (𝓡 d) (𝓡 d) proj ⟨z, v⟩ := funext fun z => by
    show _ = (⟨proj z, mfderiv (𝓡 d) (𝓡 d) proj z v⟩ : TangentBundle (𝓡 d) (FlatTorus d))
    rw [mfderiv_proj]
    rfl
  rw [h]
  exact ((contMDiff_proj 1).continuous_tangentMap le_rfl).comp
    ((tangentBundleModelSpaceHomeomorph (𝓡 d)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- An orientation of the torus is constant when it reads the same at all points. -/
def IsConstantOrientation (o : Orientation (𝓡 d) (FlatTorus d)) : Prop :=
  ∀ x y : FlatTorus d, o.toFun x = o.toFun y

/-- The orientation of the torus is constant. -/
theorem isConstantOrientation_orientation : IsConstantOrientation (orientation d) := fun _ _ => rfl

/-- Constant coordinates of a positive frame give positive frames at all points. -/
theorem isOrientedFrame_const {o : Orientation (𝓡 d) (FlatTorus d)} (ho : IsConstantOrientation o)
    (p : OrientedFrameBundle o) (x : FlatTorus d) :
    IsOrientedFrame o (x, fun i => ⟨x, (vec p i : EuclideanSpace ℝ (Fin d))⟩) := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨b, hb.trans (ho _ _), fun i => ?_⟩
  show (⟨x, (p.1.2 i).2⟩ : TangentBundle (𝓡 d) (FlatTorus d)) = _
  rw [hv i]
  rfl

/-- The frames with the coordinates of a given one. -/
def frameField {o : Orientation (𝓡 d) (FlatTorus d)} (ho : IsConstantOrientation o)
    (p : OrientedFrameBundle o) : C(FlatTorus d, OrientedFrameBundle o) where
  toFun x := ⟨(x, fun i => ⟨x, (vec p i : EuclideanSpace ℝ (Fin d))⟩),
    isOrientedFrame_const ho p x⟩
  continuous_toFun := (continuous_id.prodMk
    (continuous_pi fun _ => continuous_mk_tangent _)).subtype_mk _

/-- The structure is one on the loops of frames whose coordinates are constant. -/
def IsTrivialOnConstantFrames {o : Orientation (𝓡 d) (FlatTorus d)}
    (q : RigidSpinStructure o) : Prop :=
  ∀ (p : OrientedFrameBundle o) (γ : Path p p),
    (∀ t i, (vec (γ t) i : EuclideanSpace ℝ (Fin d)) = vec p i) → q.toFun γ = 1

/-- On a torus structures trivial on constant frames are isomorphic. -/
theorem isPullback_id_of_isTrivialOnConstantFrames [ConnectedSpace (FlatTorus d)]
    {o : Orientation (𝓡 d) (FlatTorus d)} (ho : IsConstantOrientation o)
    (p : OrientedFrameBundle o) {q q' : RigidSpinStructure o}
    (hq : IsTrivialOnConstantFrames q) (hq' : IsTrivialOnConstantFrames q') :
    q.IsPullback id q' ∅ :=
  q.isPullback_id_of_section q' (frameField ho p) (fun _ => rfl) fun _ _ =>
    (hq _ _ fun _ _ => rfl).trans (hq' _ _ fun _ _ => rfl).symm

/-- The spin structure of the invariant frames of the torus of dimension two. -/
def lieSpin : RigidSpinStructure (orientation 2) :=
  RigidSpinStructure.ofTransport
    ((Matrix.exists_transport_detPos (n := 3) rfl).choose.comap frameMatrix) fun p i j h =>
    (PathTransport.toFun_congr _
        ((FundamentalGroup.circleLoop (rotationLoop p i j h)).map frameMatrix.continuous) _
        fun _ => frameMatrix_rotationLoop p i j h _).trans
      ((Matrix.exists_transport_detPos (n := 3) rfl).choose_spec.1 (frameMatrix p)
        (blockIndex i).succ (blockIndex j).succ
        fun e => h (blockIndex.injective (Fin.succ_injective _ e)))

/-- The structure of the invariant frames is trivial on constant frames. -/
theorem isTrivialOnConstantFrames_lieSpin : IsTrivialOnConstantFrames lieSpin := fun p γ h => by
  set τ := (Matrix.exists_transport_detPos (n := 3) rfl).choose
  refine Eq.trans ?_ (τ.map_refl (frameMatrix p))
  refine τ.toFun_congr (γ.map frameMatrix.continuous) _ fun t => Subtype.ext ?_
  show Matrix.succBlock ((frameBasis.toMatrix _).submatrix _ _) =
    Matrix.succBlock ((frameBasis.toMatrix _).submatrix _ _)
  rw [show (fun k => (((γ t).1.2 k).2 : EuclideanSpace ℝ (Fin 2))) =
    fun k => ((p.1.2 k).2 : EuclideanSpace ℝ (Fin 2)) from funext fun i => h t i]

/-- The exchange of the two coordinates of the torus. -/
def coordSwap : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  involutionDiffeo !![0, 1; 1, 0] (by decide)

/-- The exchange carries the orientation to the opposite one. -/
theorem preserves_coordSwap :
    (orientation 2).Preserves (-orientation 2) coordSwap := fun q =>
  Orientation.preservesAt_neg_of_det_mfderiv_neg (orientation_toFun q 0)
    (orientation_toFun (coordSwap q) 0) (mfderiv_involutionDiffeo _ _ q) (by
      rw [det_latticeMap]
      simp [Matrix.det_fin_two])

/-- Trivial structures pull back along the exchange to trivial ones. -/
theorem isTrivialOnConstantFrames_comap_coordSwap {q : RigidSpinStructure (-orientation 2)}
    (hq : IsTrivialOnConstantFrames q) :
    IsTrivialOnConstantFrames
      (RigidSpinStructure.comap preserves_coordSwap (coordSwap.contMDiff.of_le (by simp)) q) :=
  fun p γ h => hq _ _ fun t i => by
    show mfderiv (𝓡 2) (𝓡 2) coordSwap ((γ t).1.2 i).1 ((γ t).1.2 i).2 =
      mfderiv (𝓡 2) (𝓡 2) coordSwap (p.1.2 i).1 (p.1.2 i).2
    rw [show mfderiv (𝓡 2) (𝓡 2) coordSwap ((γ t).1.2 i).1 = _ from
        mfderiv_involutionDiffeo _ _ _,
      show mfderiv (𝓡 2) (𝓡 2) coordSwap (p.1.2 i).1 = _ from mfderiv_involutionDiffeo _ _ _]
    exact congrArg _ (h t i)

/-- The torus is connected. -/
@[instance] theorem connectedSpace : ConnectedSpace (FlatTorus d) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin d)))

/-- A frame of the torus. -/
theorem nonempty_frame : Nonempty (OrientedFrameBundle (orientation 2)) :=
  ⟨⟨((0 : FlatTorus 2), fun i => ⟨0, frameBasis i⟩), frameBasis,
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_reindex _, fun _ => rfl⟩⟩

/-- Up to isomorphism the exchange carries the structure of the invariant frames to any trivial
one on the torus with the opposite orientation. -/
theorem isPullback_coordSwap {q : RigidSpinStructure (-orientation 2)}
    (hq : IsTrivialOnConstantFrames q) : lieSpin.IsPullback coordSwap q ∅ := by
  obtain ⟨p⟩ := nonempty_frame
  obtain ⟨k, hk, e⟩ := RigidSpinStructure.isPullback_id_iff.1
    (isPullback_id_of_isTrivialOnConstantFrames isConstantOrientation_orientation p
      isTrivialOnConstantFrames_lieSpin (isTrivialOnConstantFrames_comap_coordSwap hq))
  exact (RigidSpinStructure.isPullback_iff preserves_coordSwap _).2
    ⟨k, hk, congrArg RigidSpinStructure.transport e⟩

end FlatTorus

end Manifold

namespace Canon.SpinTQFT

open _root_.Manifold

/-- The torus as a closed oriented surface. -/
def torusSurface : BordismB.ClosedOrientedManifold 2 where
  carrier := FlatTorus 2
  orientation := FlatTorus.orientation 2

/-- **The spin surface of the torus with the structure of its invariant frames.** -/
def lieTorus : BordismB.ExtendedSpinSurface :=
  .mk ⟨torusSurface, torusSurface.exists_isLagrangianB.choose,
      torusSurface.exists_isLagrangianB.choose_spec⟩ FlatTorus.lieSpin

end Canon.SpinTQFT

end
