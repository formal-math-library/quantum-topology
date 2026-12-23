/-
Structures near one whose linearised equation is exact.
-/
import Canon.Lemmas.BareCurves.MapFamily.Evaluation
import Canon.Lemmas.BareCurves.MapFamily.Existence
import Canon.Lemmas.BareCurves.Slice.Exact
import Canon.Lemmas.BareCurves.Slice.HolomorphicMaps

/-!
# Exact equations near an exact one

Isomorphisms between two structures of a surface with boundary are holomorphic maps to its double.
If the linearised equation for them is exact at the identity of the surface, the holomorphic maps
near it are a smooth family over the pairs of structures. So the equation is exact for the
structures near that of the surface, and different ones are not isomorphic near the identity.

## Main result

* `BareCurves.Double.exists_forall_isExactAt`
-/

open Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **Exact linearised equations near an exact one.**  Also, different structures near the one of
the surface are not isomorphic near the identity. -/
theorem exists_forall_isExactAt
    (hj : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      fun x : V × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
    (hj' : ∀ m p b, j m p (j m p b) = -b)
    (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn)
    {Q : Set S} (hQ : Q.Finite) (hQ' : Q ⊆ (𝓡∂ 2).interior S) (h0 : ∀ p, j 0 p = turn)
    (hE : IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j q.2))
      (fun q : V × V => j q.1) Q 0 upper) :
    ∃ r > 0, (∀ m ∈ ball (0 : V) r, IsExactAt (fun _ => {e : ℂ | e.im = 0})
        (fun q _ => upperStructure (j q.2)) (fun q : V × V => j q.1) Q (m, m) upper) ∧
      ∃ D ∈ 𝓝ˢ (diagonal S), ∀ m ∈ ball (0 : V) r, ∀ m' ∈ ball (0 : V) r,
        ∀ g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) g p (j m p b) =
            j m' (g p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p b)) →
          (∀ q ∈ Q, g q = q) → (∀ p, (p, g p) ∈ D) → m = m' ∧ ⇑g = id := by
  have hu (m : V) : IsMapSolution (seam S) (fun _ => upperStructure (j m)) (j m) upper :=
    isMapSolution_upper (Diffeomorph.refl (𝓡∂ 2) S ∞) fun p b => by
      have h : mfderiv (𝓡∂ 2) (𝓡∂ 2) (Diffeomorph.refl (𝓡∂ 2) S ∞) p = .id ℝ _ := mfderiv_id
      rw [h]
      rfl
  have hL := isFlatSet_seam (S := S)
  have hJ : IsSheetFamily (fun q _ => upperStructure (j q.2)) (0 : V × V) (upper : S → Double S) :=
    ⟨fun p => isSmoothFamily_upperStructure (j := fun q : V × V => j q.2)
      (hj.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        (fun q => hj' q.2) (hb.mono fun p hp q => hp q.2) 0, fun p => .of_forall fun _ => rfl⟩
  have hj₀ : IsSurfaceFamily fun q : V × V => j q.1 := ⟨h0, univ, univ_mem, fun q _ => hj' q.1,
    (hj.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn⟩
  obtain ⟨d, r, y, w, h⟩ := exists_isSolutionFamily hL hJ hj₀ (hu 0)
    (fun p _ => existsUnique_real (h0 p)) fun f hf hf' => by
      obtain ⟨x, ⟨hx, -, hx'⟩, -⟩ := hE f hf hf'
      exact ⟨x.1, x.2, hx, hx'⟩
  obtain ⟨O, hO, hOy⟩ := h.exists_eq_of_apply_eq hL hJ h0 hQ hQ' hE
  obtain ⟨D, hD, hDy⟩ := h.exists_mem 0 (mem_ball_self h.pos) _
    (inter_mem hO (h.eventually_isExactAt hL hJ h0 hQ hQ' hE))
  rw [h.apply_zero.1] at hDy
  rw [h.apply_zero.2] at hD
  obtain ⟨r, hr, hry⟩ := Metric.eventually_nhds_iff_ball.1 hDy
  -- the solutions for two structures near that of the surface
  have h1 m (hm : m ∈ ball (0 : V) r) m' (hm' : m' ∈ ball (0 : V) r) :=
    hry (m, m') (by rw [← ball_prod_same]; exact ⟨hm, hm'⟩)
  have h2 m (hm : m ∈ ball (0 : V) r) := h1 m hm m hm upper (hu m) fun p =>
    subset_of_mem_nhdsSet hD (mem_range_self p)
  refine ⟨r, hr, fun m hm => ?_, {x | (x.1, upper x.2) ∈ D}, ?_, fun m hm m' hm' g hg hgQ hgD => ?_⟩
  · obtain ⟨a, ⟨-, ha⟩, hay, haw⟩ := h2 m hm
    have h3 : IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j q.2))
      (fun q : V × V => j q.1) Q (m, y (m, a)) (w (m, a)) := ha
    rwa [hay, haw] at h3
  · have h3 : Continuous fun x : S × S => (x.1, (upper x.2 : Double S)) :=
      continuous_fst.prodMk (isClosedEmbedding_upper.continuous.comp continuous_snd)
    have h4 : MapsTo (fun x : S × S => (x.1, (upper x.2 : Double S))) (diagonal S)
        (range fun p => (p, upper p)) := fun x hx => ⟨x.1, congrArg (fun p => (x.1, upper p)) hx⟩
    exact h3.tendsto_nhdsSet h4 hD
  · obtain ⟨a, ⟨ha, -⟩, hay, haw⟩ := h2 m hm
    obtain ⟨a', ⟨ha', -⟩, hay', haw'⟩ := h1 m hm m' hm' _ (isMapSolution_upper g hg) hgD
    obtain rfl : a = a' := congrArg Prod.snd (hOy _ ha _ ha' rfl fun p hp => by
      rw [haw, haw']
      exact congrArg upper (hgQ p hp).symm)
    exact ⟨hay.symm.trans hay', funext fun p => (isClosedEmbedding_upper.injective
      (congrFun (haw.symm.trans haw') p)).symm⟩

end BareCurves.Double
