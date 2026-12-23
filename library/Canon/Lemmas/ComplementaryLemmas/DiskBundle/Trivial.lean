import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace

/-!
# The trivial disk bundle

## Main definitions

* `ComplementaryLemmas.DiskBundle.trivial J B d`: the trivial `(D^d, ∂)`-bundle over `B`.
* `ComplementaryLemmas.DiskBundle.trivialDiffeomorph`: its total space is `B × ℝ^d`.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (J : ModelWithCorners ℝ EB HB) (B : Type*) [TopologicalSpace B] [ChartedSpace HB B] (d : ℕ)

/-- The trivial `(D^d, ∂)`-bundle over `B`, with one local trivialisation. -/
def trivial : _root_.DiskBundle J B d where
  ι := Unit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := mem_univ _
  coordChange _ _ _ := 1
  coordChange_self _ _ _ := rfl
  coordChange_comp _ _ _ _ _ := mul_one _
  contMDiffOn_coordChange _ _ := contMDiffOn_snd
  collarRadius _ := 0
  collarRadius_lt_one _ := zero_lt_one
  coordChange_collar _ _ _ _ _ _ := rfl

/-- The total space of the trivial disk bundle is `B × ℝ^d`. -/
def trivialDiffeomorph : Diffeomorph (J.prod (𝓡 d)) (J.prod (𝓡 d)) (B × EuclideanSpace ℝ (Fin d))
    (trivial J B d).toFiberBundleCore.TotalSpace ∞ where
  toFun p := ⟨p.1, p.2⟩
  invFun x := (x.proj, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun _ := Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, contMDiffAt_snd⟩
  contMDiff_invFun x :=
    (Bundle.contMDiff_proj _ x).prodMk (Bundle.contMDiffAt_totalSpace.1 contMDiffAt_id).2

end ComplementaryLemmas.DiskBundle
