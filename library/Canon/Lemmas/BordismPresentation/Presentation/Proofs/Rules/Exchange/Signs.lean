/-
The signs of corresponding pairs of feet.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleUnique
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# Signs of pairs of feet

An orientation-preserving homeomorphism which carries parametrised planes to parametrised planes
near their centres keeps their signs.  As the two feet of a handle of index one have opposite
signs, two such pairs can only correspond with both planes reflected or neither.

## Main results

* `BordismPresentation.Generation.preserves_iff_of_homeomorphPreserves`: signs are kept.
* `BordismPresentation.Handle.reflect_eq_of_homeomorphPreserves`: the common reflection.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

variable {L L' : ClosedOrientedManifold 2}

/-- A plane is positive as soon as it is so at its centre. -/
theorem preserves_of_preservesAt_zero {f : EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f)
    (h : (Manifold.Orientation.euclidean 2).PreservesAt L.orientation f 0) :
    (Manifold.Orientation.euclidean 2).Preserves L.orientation f := fun x =>
  h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun v _ => hf v) (mem_univ 0) (mem_univ x)

/-- A plane and its reflection are not both positive. -/
theorem not_preserves_comp_reflectPlane {f : EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f)
    (h : (Manifold.Orientation.euclidean 2).Preserves L.orientation f) :
    ¬(Manifold.Orientation.euclidean 2).Preserves L.orientation
      (f ∘ Canon.Cone.reflectPlane) := fun h' => by
  have hr : (Manifold.Orientation.euclidean 2).Preserves (-Manifold.Orientation.euclidean 2)
      Canon.Cone.reflectPlane :=
    (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2
      (Canon.Cone.det_reflectPlane.trans_lt (by norm_num))
  have hneg : (Manifold.Orientation.euclidean 2).Preserves (-L.orientation)
      (f ∘ Canon.Cone.reflectPlane) :=
    Manifold.Orientation.Preserves.comp
      (fun x => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h x)) hr
      (fun x => (hf x).mdifferentiableAt (by simp))
      (Canon.Cone.reflectPlane.toDiffeomorph.contMDiff.mdifferentiable (by simp))
  exact (h' 0).not_neg (hneg 0)

/-- An orientation-preserving homeomorphism which carries a plane to a plane near the centre
carries a positive plane to a positive one. -/
theorem preserves_of_homeomorphPreserves {P : L.carrier ≃ₜ L'.carrier}
    (hP : L.orientation.HomeomorphPreserves L'.orientation P)
    {f : EuclideanSpace ℝ (Fin 2) → L.carrier} {f' : EuclideanSpace ℝ (Fin 2) → L'.carrier}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hf' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f')
    (h : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, P (f v) = f' v)
    (hpos : (Manifold.Orientation.euclidean 2).Preserves L.orientation f) :
    (Manifold.Orientation.euclidean 2).Preserves L'.orientation f' := by
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), P (f v) = f' v :=
    eventually_of_mem (closedBall_mem_nhds _ one_pos) h
  have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P (f 0) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hf 0) (hf' 0) hev
  have hat : L.orientation.PreservesAt L'.orientation P (f 0) :=
    ModularFunctor.preservesAt_of_homeomorphPreserves hP BoundarylessManifold.isInteriorPoint
      (hl.mdifferentiableAt (by simp)) (hl.mfderivToContinuousLinearEquiv (by simp)).injective
  exact preserves_of_preservesAt_zero hf' ((Manifold.Orientation.PreservesAt.comp hat (hpos 0)
    (hl.mdifferentiableAt (by simp)) ((hf 0).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (hev.mono fun v hv => hv))

/-- An orientation-preserving homeomorphism which carries a plane to a plane near the centre keeps
the sign. -/
theorem preserves_iff_of_homeomorphPreserves {P : L.carrier ≃ₜ L'.carrier}
    (hP : L.orientation.HomeomorphPreserves L'.orientation P)
    {f : EuclideanSpace ℝ (Fin 2) → L.carrier} {f' : EuclideanSpace ℝ (Fin 2) → L'.carrier}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hf' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f')
    (h : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, P (f v) = f' v) :
    (Manifold.Orientation.euclidean 2).Preserves L.orientation f ↔
      (Manifold.Orientation.euclidean 2).Preserves L'.orientation f' :=
  ⟨preserves_of_homeomorphPreserves hP hf hf' h,
    preserves_of_homeomorphPreserves
      (hP.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint) hf' hf
      fun v hv => P.symm_apply_eq.2 (h v hv).symm⟩

end Generation

namespace Handle

open Generation

variable {K K' M M' : ClosedOrientedManifold 2} {W : BordismB K M} {W' : BordismB K' M'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier}
  {d' : Bool → EuclideanSpace ℝ (Fin 2) → K'.carrier}

/-- The two feet of a handle of index one have opposite signs. -/
theorem IsOneHandle.preserves_true_iff (hW : IsOneHandle W d) :
    (Manifold.Orientation.euclidean 2).Preserves K.orientation (d true) ↔
      ¬(Manifold.Orientation.euclidean 2).Preserves K.orientation (d false) := by
  have key : ∀ {d : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier}, IsOneHandle W d →
      (Manifold.Orientation.euclidean 2).Preserves K.orientation (d false) →
      ¬(Manifold.Orientation.euclidean 2).Preserves K.orientation (d true) := fun h hf ht =>
    h.not_preservesAt_both ⟨Manifold.Orientation.preserves_iff_forall_preservesAt.1 hf 0,
      Manifold.Orientation.preserves_iff_forall_preservesAt.1 ht 0⟩
  refine ⟨fun ht hf => key hW hf ht, fun hf => ?_⟩
  by_contra ht
  exact key (hW.comp_equiv Canon.Cone.reflectPlane norm_reflectPlane)
    ((preserves_or_preserves_comp_reflectPlane _ (hW.1.isLocalDiffeomorph false)).resolve_left hf)
    ((preserves_or_preserves_comp_reflectPlane _ (hW.1.isLocalDiffeomorph true)).resolve_left ht)

/-- **One reflection for both feet.**  When an orientation-preserving homeomorphism carries the
pair of feet of a handle of index one to that of another, each plane reflected or not, the two
choices agree. -/
theorem reflect_eq_of_homeomorphPreserves (hW : IsOneHandle W d) (hW' : IsOneHandle W' d')
    {P : K.carrier ≃ₜ K'.carrier} (hP : K.orientation.HomeomorphPreserves K'.orientation P)
    {R : Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hR : ∀ i, R i = ContinuousLinearEquiv.refl ℝ _ ∨ R i = Canon.Cone.reflectPlane)
    (h : ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, P (d i v) = d' i (R i v)) :
    R true = R false := by
  have hd := fun i => hW.1.isLocalDiffeomorph i
  have hd' := fun i => hW'.1.isLocalDiffeomorph i
  have hl : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i ∘ R i) := fun i =>
    (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (R i).toDiffeomorph).2 (hd' i)
  have hs : ∀ i, ((Manifold.Orientation.euclidean 2).Preserves K.orientation (d i) ↔
      (Manifold.Orientation.euclidean 2).Preserves K'.orientation (d' i ∘ R i)) := fun i =>
    preserves_iff_of_homeomorphPreserves hP (hd i) (hl i) (h i)
  have hr : ∀ i, ((Manifold.Orientation.euclidean 2).Preserves K'.orientation
      (d' i ∘ Canon.Cone.reflectPlane) ↔
        ¬(Manifold.Orientation.euclidean 2).Preserves K'.orientation (d' i)) := fun i =>
    ⟨fun hp hn => not_preserves_comp_reflectPlane (hd' i) hn hp,
      (preserves_or_preserves_comp_reflectPlane _ (hd' i)).resolve_left⟩
  have h1 := hW.preserves_true_iff
  have h2 := hW'.preserves_true_iff
  rcases hR true with ht | ht <;> rcases hR false with hf | hf
  · rw [ht, hf]
  · exfalso
    have a := hs true
    have b := hs false
    rw [ht] at a
    rw [hf, hr] at b
    change (_ ↔ (Manifold.Orientation.euclidean 2).Preserves K'.orientation (d' true)) at a
    tauto
  · exfalso
    have a := hs true
    have b := hs false
    rw [ht, hr] at a
    rw [hf] at b
    change (_ ↔ (Manifold.Orientation.euclidean 2).Preserves K'.orientation (d' false)) at b
    tauto
  · rw [ht, hf]

end Handle

end BordismPresentation
