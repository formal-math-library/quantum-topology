import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction

/-!
# The pull-back of a disk bundle

## Main definitions and results

* `ComplementaryLemmas.DiskBundle.pullback`: the pull-back of a disk bundle along a smooth map.
* `ComplementaryLemmas.DiskBundle.isDiskBundleMap_fromPullback`: the pull-back along `f` maps to the bundle
  over `f`.
* `ComplementaryLemmas.DiskBundle.isDiskBundleMap_toPullback`: a map of disk bundles over `f ∘ s` gives one
  over `s` to the pull-back along `f`.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EB' HB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {J' : ModelWithCorners ℝ EB' HB'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] {d : ℕ}

/-- The pull-back of a disk bundle along a smooth map. -/
def pullback (Z : _root_.DiskBundle J B d) {f : M → B} (hf : ContMDiff I J ∞ f) :
    _root_.DiskBundle I M d where
  ι := Z.ι
  baseSet i := f ⁻¹' Z.baseSet i
  isOpen_baseSet i := (Z.isOpen_baseSet i).preimage hf.continuous
  indexAt x := Z.indexAt (f x)
  mem_baseSet_at x := Z.mem_baseSet_at (f x)
  coordChange i j x := Z.coordChange i j (f x)
  coordChange_self i x := Z.coordChange_self i (f x)
  coordChange_comp i j k x := Z.coordChange_comp i j k (f x)
  contMDiffOn_coordChange i j := (Z.contMDiffOn_coordChange i j).comp
    (hf.prodMap contMDiff_id).contMDiffOn fun _ h ↦ h
  collarRadius := Z.collarRadius
  collarRadius_lt_one := Z.collarRadius_lt_one
  coordChange_collar i j x := Z.coordChange_collar i j (f x)

/-- A map of disk bundles over `f ∘ s` gives a map over `s` to the pull-back along `f`. -/
theorem isDiskBundleMap_toPullback {Z : _root_.DiskBundle J B d} {f : M → B}
    (hf : ContMDiff I J ∞ f) {Z' : _root_.DiskBundle J' B' d} {s : B' → M}
    (hs : ContMDiff J' I ∞ s)
    {Φ : Z'.toFiberBundleCore.TotalSpace → Z.toFiberBundleCore.TotalSpace}
    (hΦ : IsDiskBundleMap Z' Z (f ∘ s) Φ) :
    IsDiskBundleMap Z' (pullback Z hf) s fun x ↦ ⟨s x.proj, (Φ x).2⟩ where
  contMDiff x := by
    refine contMDiffAt_totalSpace.2 ⟨(hs _).comp x (contMDiff_proj _ x), ?_⟩
    refine (contMDiffAt_totalSpace.1 (hΦ.contMDiff x)).2.congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_)
    have key : ∀ (q q₀ : Z.toFiberBundleCore.TotalSpace) (b b₀ : B), q.proj = b → q₀.proj = b₀ →
        (Z.coordChange (Z.indexAt b) (Z.indexAt b₀) b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) q.2 =
          (trivializationAt (EuclideanSpace ℝ (Fin d)) Z.toFiberBundleCore.Fiber q₀.proj q).2 := by
      rintro q q₀ _ _ rfl rfl
      rfl
    exact key (Φ y) (Φ x) _ _ (hΦ.proj y) (hΦ.proj x)
  proj _ := rfl
  fibre := hΦ.fibre

/-- The identity is a map of disk bundles. -/
theorem isDiskBundleMap_id (Z : _root_.DiskBundle J B d) : IsDiskBundleMap Z Z id id where
  contMDiff := contMDiff_id
  proj _ := rfl
  fibre _ := ⟨1, fun _ ↦ rfl⟩

/-- The pull-back of a disk bundle along `f` maps to the bundle over `f`. -/
theorem isDiskBundleMap_fromPullback (Z : _root_.DiskBundle J B d) {f : M → B}
    (hf : ContMDiff I J ∞ f) : IsDiskBundleMap (pullback Z hf) Z f fun x ↦ ⟨f x.proj, x.2⟩ where
  contMDiff x := by
    refine contMDiffAt_totalSpace.2 ⟨(hf _).comp x (contMDiff_proj _ x), ?_⟩
    exact (contMDiffAt_totalSpace.1 (contMDiffAt_id (x := x))).2
  proj _ := rfl
  fibre _ := ⟨1, fun _ ↦ rfl⟩

end ComplementaryLemmas.DiskBundle
