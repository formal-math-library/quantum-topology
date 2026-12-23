/-
Flat discs with the framed boundaries of immersed discs.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.FibreReparam
import Canon.Lemmas.DiscEmbedding.Framing.Unique

/-!
# The framed boundaries of the flat discs

Flat discs which over the circles are thickenings squeezed in the fibres can be reparametrised to
the thickenings one started from, where these differ near the rims by rescalings along rays; and
then they have the framed boundaries of the immersed discs.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_rescaledNearRim`: back along rescalings.
* `DiscEmbedding.hasFramedBoundaryOf_of_eq_squeeze`: the framed boundary.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  {ι : Type*}

/-- **Back along rescalings.** Disjoint flat discs squeezed from rescaled thickenings over the
circles give disjoint flat discs squeezed from the thickenings themselves. -/
theorem exists_flatDiscs_of_rescaledNearRim {F F' : ι → Plane × Plane → M}
    (h : ∀ i, IsRescaledNearRim (F i) (F' i)) {e : ι → closedBall (0 : Plane) 1 × Plane → M}
    (he : ∀ i, TopManifold.IsFlatDiscEmbedding (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i)
    (hce : ∀ i (s : sphere (0 : Plane) 1) v, e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
      F' i (s, c i • univUnitBall v)) :
    ∃ e' : ι → closedBall (0 : Plane) 1 × Plane → M,
      (∀ i, TopManifold.IsFlatDiscEmbedding (e' i)) ∧
      (Pairwise fun i j => Disjoint (range (e' i)) (range (e' j))) ∧
      ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ (s : sphere (0 : Plane) 1) v,
        e' i (⟨s, sphere_subset_closedBall s.2⟩, v) = F i (s, d • univUnitBall v) := by
  choose δ σ hδ hσ hσi hσr heq using h
  choose e' d hd he' hr _ hes using fun i => exists_flatDisc_reparam (F := F i) (hσ i) (hσi i)
    (hσr i) (he i) (hc i) fun s v => by
      rw [hce, heq i s (by linarith [hδ i, mem_sphere_zero_iff_norm.1 s.2])
        (mem_sphere_zero_iff_norm.1 s.2).le]
  exact ⟨e', he', fun i j hij => (hdisj hij).mono (hr i) (hr j), fun i => ⟨d i, hd i, hes i⟩⟩

variable [IsManifold (𝓡∂ 4) ∞ M]

/-- **The framed boundary.** A map which over the circle is a squeezed thickening of a disc with
embedded rim has the framed boundary of the disc. -/
theorem hasFramedBoundaryOf_of_eq_squeeze [T2Space M] {f : Plane → M} {F : Plane × Plane → M}
    (hf : InjOn f (sphere 0 1)) (hF : Manifold.IsNormalThickening f F)
    {e : closedBall (0 : Plane) 1 × Plane → M} {c : ℝ} (hc : 0 < c)
    (he : ∀ (s : sphere (0 : Plane) 1) v,
      e (⟨s, sphere_subset_closedBall s.2⟩, v) = F (s, c • univUnitBall v)) :
    TopManifold.HasFramedBoundaryOf e f := by
  have hβ := isNormalThickening_comp_fibre hF
    (β := fun v => c • univUnitBall ((1 : ℝ) • v))
    ((contDiff_univUnitBall.comp ((contDiff_id (E := Plane)).const_smul _)).const_smul _)
    (bijective_fderiv_smul_univUnitBall hc.ne' one_ne_zero) (by simp)
  exact hasFramedBoundaryOf_of_eq_thickening hf hβ one_pos fun s v _ => by simp [he]

end DiscEmbedding
