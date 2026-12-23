/-
Diffeomorphisms of `⟨n⟩`-manifolds and preserved orientations: identity, inverse, composition.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Identity, inverse and composition of orientation preserving diffeomorphisms

The identity of an `⟨n⟩`-manifold, the inverse of a diffeomorphism of `⟨n⟩`-manifolds and the
composition of two of them are diffeomorphisms of `⟨n⟩`-manifolds, and they preserve
orientations when the given diffeomorphisms do.
-/

open Set Manifold
open scoped ContDiff

namespace ChartedSpace.JanichStructure.Diffeomorph

variable {m n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanQuadrant m) Z]

/-- The identity of an `⟨n⟩`-manifold, as a diffeomorphism of `⟨n⟩`-manifolds. -/
noncomputable def refl (SX : JanichStructure (m := m) X n) : Diffeomorph SX SX where
  toDiffeomorph := _root_.Diffeomorph.refl (modelWithCornersEuclideanQuadrant m) X ∞
  image_face _ := image_id _

/-- The inverse of a diffeomorphism of `⟨n⟩`-manifolds. -/
noncomputable def symm {SX : JanichStructure (m := m) X n} {SY : JanichStructure (m := m) Y n}
    (f : Diffeomorph SX SY) : Diffeomorph SY SX where
  toDiffeomorph := f.toDiffeomorph.symm
  image_face j := by
    rw [← f.image_face j, ← image_comp]
    convert image_id (SX.face j)
    exact f.toDiffeomorph.symm_apply_apply _

/-- The composition of two diffeomorphisms of `⟨n⟩`-manifolds. -/
noncomputable def trans {SX : JanichStructure (m := m) X n} {SY : JanichStructure (m := m) Y n}
    {SZ : JanichStructure (m := m) Z n} (f : Diffeomorph SX SY) (g : Diffeomorph SY SZ) :
    Diffeomorph SX SZ where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  image_face j := by
    rw [← g.image_face j, ← f.image_face j, ← image_comp]
    rfl

end ChartedSpace.JanichStructure.Diffeomorph

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {m : ℕ}

/-- The identity preserves every orientation. -/
theorem isPreservedBy_diffeomorph_refl (o : TangentOrientation I M m) :
    o.IsPreservedBy o (Diffeomorph.refl I M ∞) := by
  intro x b b' hb
  have hbb : b' = b := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [hb i]
    show mfderiv I I id x (b i) = b i
    rw [mfderiv_id]
    rfl
  rw [hbb]
  rfl

/-- The composition of two diffeomorphisms that preserve orientations preserves them. -/
theorem IsPreservedBy.trans_diffeomorph {o : TangentOrientation I M m}
    {o' : TangentOrientation I N m} {o'' : TangentOrientation I P m} {f : M ≃ₘ^∞⟮I, I⟯ N}
    {g : N ≃ₘ^∞⟮I, I⟯ P} (hf : o.IsPreservedBy o' f) (hg : o'.IsPreservedBy o'' g) :
    o.IsPreservedBy o'' (f.trans g) := by
  intro x b b'' hb
  let L := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let b' : Module.Basis (Fin m) ℝ (TangentSpace I (f x)) := b.map L
  have hb' : ∀ i, b' i = mfderiv I I f x (b i) := fun i => rfl
  refine (hf x b b' hb').trans (hg (f x) b' b'' fun i => ?_)
  have h1 : (mfderiv I I (g ∘ f) x : E →L[ℝ] E) =
      (mfderiv I I g (f x) : E →L[ℝ] E).comp (mfderiv I I f x) :=
    mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))
  have h2 : (b'' i : E) = (mfderiv I I (g ∘ f) x : E →L[ℝ] E) (b i) := hb i
  exact h2.trans (congrArg (fun T : E →L[ℝ] E => T (b i)) h1)

/-- The inverse of a diffeomorphism that preserves orientations preserves them. -/
theorem IsPreservedBy.symm_diffeomorph {o : TangentOrientation I M m}
    {o' : TangentOrientation I N m} {f : M ≃ₘ^∞⟮I, I⟯ N} (hf : o.IsPreservedBy o' f) :
    o'.IsPreservedBy o f.symm := by
  have key : ∀ (x : M) (y : N), f x = y →
      ∀ (b : Module.Basis (Fin m) ℝ E) (b' : Module.Basis (Fin m) ℝ E),
        (∀ i, (b' i : E) = (mfderiv I I f.symm y : E →L[ℝ] E) (b i)) →
          (b.orientation = o'.toFun y ↔ b'.orientation = o.toFun x) := by
    rintro x _ rfl b b' hb
    have h4 : ∀ z, z = x → (mfderiv I I f z : E →L[ℝ] E) = mfderiv I I f x := by
      rintro _ rfl
      rfl
    have h1 : (mfderiv I I (f ∘ f.symm) (f x) : E →L[ℝ] E) =
        (mfderiv I I f (f.symm (f x)) : E →L[ℝ] E).comp (mfderiv I I f.symm (f x)) :=
      mfderiv_comp (f x) (f.contMDiff.mdifferentiableAt (by simp))
        (f.symm.contMDiff.mdifferentiableAt (by simp))
    have h2 : (f ∘ f.symm : N → N) = id := funext f.apply_symm_apply
    have h5 : (mfderiv I I (id : N → N) (f x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      mfderiv_id
    rw [h2, h5, h4 _ (f.symm_apply_apply x)] at h1
    have h := hf x b' b fun i => by
      have h3 := congrArg (fun T : E →L[ℝ] E => T (b i)) h1
      simp only [ContinuousLinearMap.id_apply] at h3
      exact h3.trans (congrArg (mfderiv I I f x : E →L[ℝ] E) (hb i).symm)
    exact h.symm
  intro y b b' hb
  exact key (f.symm y) y (f.apply_symm_apply y) b b' hb

end TangentOrientation
