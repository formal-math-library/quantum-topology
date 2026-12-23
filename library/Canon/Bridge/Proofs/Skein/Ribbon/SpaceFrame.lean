import Canon.Bridge.Proofs.Skein.Ribbon.PictureOf
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Skein.WideStrip

/-!
# Orientation preserving embeddings of open sets of space

An orientation preserving embedding of an open set of space into an oriented three-manifold reads
tangent vectors as pairs of vectors of space, and positive frames as triples of positive
determinant.

## Main definitions and results

* `RibbonSkein.OtherBridge.SpaceChart`: such an embedding.
* `RibbonSkein.OtherBridge.SpaceChart.read`: a tangent vector read in space.
* `RibbonSkein.OtherBridge.SpaceChart.isPositiveFrame_push_iff`: positive frames.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (IsPositiveFrame)
open RibbonGraphB (det3)

/-- A map which is injective on an open set `V` and a local diffeomorphism at a point `x` of `V`
has a smooth inverse near `f x`. -/
private theorem contMDiffAt_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [Nonempty N] {n : WithTop ℕ∞} {f : N → X} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An orientation preserving embedding of an open set of space into `(M, o)`. -/
structure SpaceChart (o : Manifold.Orientation (𝓡 3) M) where
  /-- The open set of space. -/
  nhd : Set (ℝ × ℝ × ℝ)
  /-- The embedding, which matters on this set only. -/
  chart : ℝ × ℝ × ℝ → M
  isOpen_nhd : IsOpen nhd
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ chart nhd
  injOn : InjOn chart nhd
  preservesAt : ∀ p ∈ nhd,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt o
      chart p

namespace SpaceChart

variable {o : Manifold.Orientation (𝓡 3) M} (φ : SpaceChart o)

/-- The image of the open set. -/
def image : Set M := φ.chart '' φ.nhd

/-- The inverse of the embedding on its image. -/
def inv : M → ℝ × ℝ × ℝ := Function.invFunOn φ.chart φ.nhd

/-- The differential of the embedding. -/
def push (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) φ.chart p

/-- The differential of the inverse. -/
def pull (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) φ.inv x

theorem bijective_push {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) : Function.Bijective (φ.push p) := by
  have h := (Manifold.Orientation.preservesAt_iff_other _ o φ.chart p).1 (φ.preservesAt p hp)
  exact h.bijective

theorem isLocalDiffeomorphAt {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ φ.chart p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (φ.bijective_push hp)
  filter_upwards [φ.isOpen_nhd.mem_nhds hp] with y hy
  exact φ.contMDiffOn.contMDiffAt (φ.isOpen_nhd.mem_nhds hy)

theorem isOpen_image : IsOpen φ.image :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt φ.isOpen_nhd fun _ hp =>
    φ.isLocalDiffeomorphAt hp

theorem inv_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) : φ.inv (φ.chart p) = p :=
  φ.injOn.leftInvOn_invFunOn hp

theorem inv_mem {x : M} (hx : x ∈ φ.image) : φ.inv x ∈ φ.nhd :=
  Function.invFunOn_mem hx

theorem chart_inv {x : M} (hx : x ∈ φ.image) : φ.chart (φ.inv x) = x :=
  Function.invFunOn_eq hx

theorem contMDiffOn_inv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ φ.inv φ.image := by
  rintro _ ⟨p, hp, rfl⟩
  exact (contMDiffAt_invFunOn φ.isOpen_nhd φ.injOn hp
    (φ.isLocalDiffeomorphAt hp)).contMDiffWithinAt

theorem mdifferentiableAt_inv {x : M} (hx : x ∈ φ.image) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) φ.inv x :=
  (φ.contMDiffOn_inv.contMDiffAt (φ.isOpen_image.mem_nhds hx)).mdifferentiableAt (by simp)

theorem mdifferentiableAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) φ.chart p :=
  (φ.contMDiffOn.contMDiffAt (φ.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)

theorem pull_push {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) (a : ℝ × ℝ × ℝ) :
    φ.pull (φ.chart p) (φ.push p a) = a := by
  have he : φ.inv ∘ φ.chart =ᶠ[𝓝 p] id := by
    filter_upwards [φ.isOpen_nhd.mem_nhds hp] with q hq using φ.inv_chart hq
  have h := mfderiv_comp p (φ.mdifferentiableAt_inv ⟨p, hp, rfl⟩) (φ.mdifferentiableAt_chart hp)
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h a).symm

theorem push_pull {x : M} (hx : x ∈ φ.image) (v : EuclideanSpace ℝ (Fin 3)) :
    φ.push (φ.inv x) (φ.pull x v) = v := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := (φ.bijective_push hp).2 v
  rw [φ.pull_push hp, φ.inv_chart hp]

theorem injective_pull {x : M} (hx : x ∈ φ.image) : Function.Injective (φ.pull x) :=
  Function.LeftInverse.injective (φ.push_pull hx)

/-- Positive frames at a point of the image are the images of triples of positive determinant. -/
theorem isPositiveFrame_push_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ φ.nhd) (a b c : ℝ × ℝ × ℝ) :
    IsPositiveFrame (o.toFun (φ.chart p))
        (frame3 (x := φ.chart p) (φ.push p a) (φ.push p b) (φ.push p c)) ↔
      0 < det3 a b c := by
  obtain ⟨h, hiff⟩ :=
    (Manifold.Orientation.preservesAt_iff_other _ o φ.chart p).1 (φ.preservesAt p hp)
  let v : Fin (finrank ℝ (ℝ × ℝ × ℝ)) → ℝ × ℝ × ℝ := fun i =>
    ![a, b, c] (Fin.cast RibbonGraphB.finrank_space i)
  have hframe : frame3 (x := φ.chart p) (φ.push p a) (φ.push p b) (φ.push p c) =
      Canon.frameMap (Canon.differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) φ.chart p).toLinearMap h v := by
    funext i
    simp only [frame3, Canon.frameMap, v]
    rw [show Fin.cast RibbonGraphB.finrank_space (Fin.cast h i) =
      Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin i = k
    fin_cases k <;> rfl
  have hspace : IsPositiveFrame RibbonGraphB.spaceOrientation v ↔ 0 < det3 a b c := by
    rw [RibbonGraphB.spaceOrientation, Canon.Basis.isPositiveFrame_orientation,
      Basis.det_reindex, RibbonGraphB.det_spaceBasis]
    rfl
  rw [hframe]
  exact (hiff v).symm.trans hspace

/-- Positivity at a point of the image read in space. -/
theorem isPositiveFrame_iff {x : M} (hx : x ∈ φ.image) (u v w : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame (o.toFun x) (frame3 (x := x) u v w) ↔
      0 < det3 (φ.pull x u) (φ.pull x v) (φ.pull x w) := by
  have h := φ.isPositiveFrame_push_iff (φ.inv_mem hx) (φ.pull x u) (φ.pull x v) (φ.pull x w)
  rw [φ.push_pull hx, φ.push_pull hx, φ.push_pull hx] at h
  rw [← h]
  generalize hy : φ.chart (φ.inv x) = y
  obtain rfl : y = x := hy.symm.trans (φ.chart_inv hx)
  rfl

/-- A tangent vector read in space: its foot and the vector. -/
def read (z : TangentBundle (𝓡 3) M) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (φ.inv z.proj, φ.pull z.proj z.2)

theorem contMDiffOn_read :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ∞ φ.read
      (Bundle.TotalSpace.proj ⁻¹' φ.image) := by
  have hfst : ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : TangentBundle (𝓡 3) M => φ.inv z.proj) (Bundle.TotalSpace.proj ⁻¹' φ.image) :=
    φ.contMDiffOn_inv.comp (Bundle.contMDiff_proj _).contMDiffOn fun z hz => hz
  refine hfst.prodMk_space ?_
  have hT := φ.contMDiffOn_inv.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    φ.isOpen_image.uniqueMDiffOn
  refine ((contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ × ℝ)
    𝓘(ℝ, ℝ × ℝ × ℝ)).comp_contMDiffOn hT).congr fun z hz => ?_
  have h := tangentMapWithin_eq_tangentMap (φ.isOpen_image.uniqueMDiffWithinAt hz)
    (φ.mdifferentiableAt_inv hz)
  change φ.pull z.proj z.2 = (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) φ.inv φ.image z).2
  rw [h]
  rfl

end SpaceChart

end RibbonSkein.OtherBridge
