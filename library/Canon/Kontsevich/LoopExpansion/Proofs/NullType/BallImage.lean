import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.DGGPR.Proofs.Spanning.Finger.Squash
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# The image of a knot in a small ball

An orientation preserving embedding of an open set of the 3-sphere into the sphere agrees on a
small ball with an orientation preserving diffeomorphism of the sphere, so the image of a knot in
that ball is isotopic to the knot.

## Main results

* `SkeinStructure.NullType.exists_isotopicB_image`
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

/-- **Knots in a small ball keep their type under an orientation preserving embedding.**  Every
non-empty open set `V` has a non-empty open subset `W` such that a map that embeds `V` smoothly
and preserving orientation sends the knots in `W` to isotopic ones. -/
theorem exists_isotopicB_image {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : IsOpen V)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : Knot.stereoInv c ∈ V)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f V) (hinj : InjOn f V)
    (hor : ∀ p ∈ V, (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) f p) :
    ∃ W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ t, K 0 t ∈ W) → (∀ t, K' 0 t = f (K 0 t)) → K'.IsotopicB K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  obtain ⟨r, hr, hrV⟩ :=
    Metric.isOpen_iff.1 (hV.preimage Knot.continuous_stereoInv) c hc
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r with hb
  have hsrc : ∀ v, v ∈ b.source := fun v => by simp [hb, OpenPartialHomeomorph.univBall_source]
  have hbs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  have hmem : ∀ v, c + b v ∈ ball c r := fun v => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff,
      ← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hr]
    exact b.map_source (hsrc v)
  let j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => c + b v
  have hjs : ContDiff ℝ ∞ j := contDiff_const.add hbs
  have hjo : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) j v := fun v =>
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [show j = fun v => c + b v from rfl, fderiv_const_add]
      exact DGGPR.Finger.det_fderiv_univBall_pos hr v)
  let i : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun v => Knot.stereoInv (c + b v)
  have hiV : ∀ v, i v ∈ V := fun v => hrV (hmem v)
  have his : ContMDiff (𝓡 3) (𝓡 3) ∞ i := Knot.contMDiff_stereoInv.comp hjs.contMDiff
  have hinj' : Injective i := fun v w h => b.injOn (hsrc v) (hsrc w)
    (add_left_cancel (Knot.stereoInv_injective h))
  have hio : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.sphereOrientation 3) i v := fun v =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 Knot.preserves_stereoInv (j v))
      (hjo v) (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
      (hjs.differentiable (by simp) v).mdifferentiableAt
  have hfi : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ i) := hf.comp_contMDiff his hiV
  have hfio : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.sphereOrientation 3) (f ∘ i) v := fun v =>
    Manifold.Orientation.PreservesAt.comp (hor _ (hiV v)) (hio v)
      ((hf.contMDiffAt (hV.mem_nhds (hiV v))).mdifferentiableAt (by simp))
      (his.mdifferentiable (by simp) v)
  have hloc : ∀ {g : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      ContMDiff (𝓡 3) (𝓡 3) ∞ g → (∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.sphereOrientation 3) g v) → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    fun hg hgo v => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hg y)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo v))
  obtain ⟨g, hgo, -, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.sphereOrientation 3) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (hloc his hio) hinj'
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 hio) (fun _ => mem_univ _)
    (hloc hfi hfio) (fun v w h => hinj' (hinj (hiV v) (hiV w) h))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 hfio) (fun _ => mem_univ _)
  refine ⟨i '' ball 0 1, (hloc his hio).isOpenMap _ isOpen_ball,
    ⟨i 0, mem_image_of_mem i (mem_ball_self one_pos)⟩,
    image_subset_iff.2 fun v _ => hiV v, fun K K' hK hK' => ?_⟩
  have h : K.mapDiffeo g = K' := Knot.Link.ext fun x t => by
    rw [Subsingleton.elim x 0]
    obtain ⟨v, hv, hvt⟩ := hK t
    show g (K 0 t) = K' 0 t
    rw [hK', ← hvt]
    exact hg v (ball_subset_closedBall hv)
  exact h ▸ Knot.Link.isotopicB_mapDiffeo_sphere K g (hgo _)

end SkeinStructure.NullType

end
