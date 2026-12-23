/-
Relative intersection numbers depend on the classes of the surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.Triangular
import Canon.Lemmas.EmbeddedContact.IndexLimits.OtherFrame
import Canon.Lemmas.EmbeddedContact.IndexLimits.Shift
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Beside
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Count

/-!
# Relative intersection numbers depend on the classes of the surfaces

Two punctured surfaces with the same ends and the same class relative to the orbits at them have the
same relative intersection numbers with each third one.  By `HasRelativeIntersection.eq_sum` it is
enough to count the intersections with cylinders over closed orbits.  These are the points of the
surface over a curve beside the orbit, and their number depends on the class only.

## Main results

* `EmbeddedContact.HasRelativeIntersection.eq_sum_of_hasFamilyClass`: intersections of a family of
  surfaces with a cylinder.
* `EmbeddedContact.HasRelativeIntersection.eq_of_hasSameClass`: intersections with a cylinder.
* `EmbeddedContact.hasRelativeIntersection_congr`: intersections with any surface.
* `EmbeddedContact.hasRelativeIntersection_congr₂`: both surfaces may change.
-/

open Filter Manifold3 Metric Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M}
  {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {N : Set M} {κ η : M → ℂ} {u : Parametrisation M}

/-- The coordinate across the orbit is smooth along a surface. -/
theorem IsTubeChart.smoothAt (h : IsTubeChart γ Ψ ρ N κ η) {γ' : ℝ → M} {D : Type*}
    [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D] {u : D → ℝ × M} {x : D}
    (h' : IsOrbitTube α γ' T fun q => Ψ (q.1, η (u x).2 + q.2))
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u x) (hx : (u x).2 ∈ N) :
    SmoothAt (fun x : D => chartAt ℂ x) (fun x => η (u x).2) x := by
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x' : D => ((Real.exp (u x').1 * κ (u x').2, η (u x').2 - η (u x).2) : ℂ × ℂ)) x :=
    ContMDiffAt.comp x (h.contMDiffAt_coordinates h' hx rfl) hu
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2 + η (u x).2 := by fun_prop
  exact contDiffAt_comp_chartAt_symm ((h3.contMDiff.contMDiffAt.comp x h2).congr_of_eventuallyEq
    (.of_forall fun x' => by simp))

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u' : Parametrisation M} {q q' : ℤ}

/-- **Relative intersection numbers with the cylinder over a closed orbit** are linear in the class
of the surface. -/
theorem HasRelativeIntersection.eq_sum_of_hasFamilyClass [CompactSpace M] [T2Space M] {K : Type*}
    [Fintype K] {v : K → Parametrisation M} {d : K → ℕ} {x : K → ℤ} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    (h : HasRelativeIntersection α ψ u (orbitCylinder γ T) q)
    (h' : ∀ k, HasRelativeIntersection α ψ (v k) (orbitCylinder γ T) (x k)) {A : Finset (Set M)}
    (hA : ∀ C ∈ A, C ∈ reebOrbits α) (hc : HasFamilyClass (⋃ C ∈ A, C) u v d) :
    q = ∑ k, d k * x k := by
  obtain ⟨P, hP, -⟩ := h.exists_isMotion hα
  have hψγ : IsFrameOn α ψ (range γ) := by
    obtain ⟨_, _, _, h1, h2, -⟩ := h.2.1.2.2.2.2 _ (mem_punctures_orbitCylinder.2 (.inl rfl))
    exact (h1.unique (isEnd_orbitCylinder_infty hγ)).2.1 ▸ h2
  obtain ⟨Ψ, hΨ, hΨP, -⟩ := exists_isOrbitTube hα hJ hP hγ hψγ
  obtain ⟨ρ, N, κ, η, hη⟩ := hΨ.exists_isTubeChart hγ
  have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨e1, e2⟩, e3, e4⟩ := (((h.eventually_eq_count hα hJ he hγ hP hΨ hΨP hη).and
    (eventually_all.2 fun k => (h' k).eventually_eq_count hα hJ he hγ hP hΨ hΨP hη)).and
      ((h0.eventually (hη.eventually_volume_pos hα hΨ).eventually_nhds).and
        ((Finset.eventually_all A).2 fun C hC =>
          hP.eventually_notMem hα (hA C hC) ⟨γ, T, hγ, rfl⟩ hψγ))).exists
  have hL : IsClosed (⋃ C ∈ A, C) :=
    (A.isCompact_biUnion fun C hC => isCompact_of_mem_reebOrbits hα (hA C hC)).isClosed
  have e5 : ∀ᶠ w in 𝓝 (ε : ℂ), ∀ θ, Ψ (θ, w) ∉ ⋃ C ∈ A, C :=
    hΨ.eventually_forall_mem hL.isOpen_compl fun θ hθ => by
      obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hθ
      rw [hΨP] at h1
      exact e4 C hC _ (mem_range_self _) h1
  obtain ⟨r, hr, hgood⟩ := eventually_nhds_iff_ball.1
    ((e1.and (eventually_all.2 e2)).and (e3.and e5))
  have hr2 : 0 < r / 2 := half_pos hr
  have hball {w : ℂ} (hw : w ∈ ball (ε : ℂ) (r / 2)) : closedBall w (r / 2) ⊆ ball (ε : ℂ) r :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hw])
  have hK {w : ℂ} {s : ℝ} (hw : closedBall w s ⊆ ball (ε : ℂ) r) :
      IsCompact {y ∈ N | η y ∈ closedBall w s} ∧
        {y ∈ N | η y ∈ closedBall w s} ⊆ (⋃ C ∈ A, C)ᶜ := by
    rw [hη.setOf_mem_eq_image fun w' hw' => (hgood w' (hw hw')).2.1.1]
    refine ⟨hΨ.isCompact_image (isCompact_closedBall _ _), ?_⟩
    rintro _ ⟨⟨θ, w'⟩, ⟨-, hw'⟩, rfl⟩
    exact (hgood w' (hw hw')).2.2 θ
  have hs {u : Parametrisation M} [IsManifold 𝓘(ℂ) ω u.Domain] [T2Space u.Domain]
      (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior) {w : ℂ} {s : ℝ}
      (hw : closedBall w s ⊆ ball (ε : ℂ) r) (x : u.Domain) (hx : x ∈ u.interior)
      (hxN : (u.map x).2 ∈ N) (hxw : η (u.map x).2 ∈ closedBall w s) :
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (u.map x).2) x :=
    hη.smoothAt (hΨ.shift hγ.1.ne' (hgood _ (hw hxw)).2.1.2)
      (hu.contMDiffAt (u.isOpen_interior.mem_nhds hx)) hxN
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id h.1
  choose hv1 hv2 hv3 hvs _ using fun k => (h' k).1
  obtain ⟨_, _, f, f', _, _, _, hf, hf', -⟩ := id hc
  have hεr := hball (mem_ball_self hr2)
  obtain ⟨w, hwr, hwu, hwv⟩ := (MeasureTheory.Measure.dense_of_ae
    ((ae_regular_surface (hK hεr).1 (hK hεr).2 (hs hus hεr) hf).and (eventually_all.2 fun k =>
      ae_regular_surface (hK hεr).1 (hK hεr).2 (hs (hvs k) hεr) (hf' k)))).inter_open_nonempty
    (ball (ε : ℂ) (r / 2)) isOpen_ball ⟨_, mem_ball_self hr2⟩
  have hwu := hwu (ball_subset_closedBall hwr)
  have hwv (k) := hwv k (ball_subset_closedBall hwr)
  obtain ⟨⟨e6, e7⟩, -⟩ := hgood w (hball hwr (mem_closedBall_self hr2.le))
  rw [e6 hwu, Finset.sum_congr rfl fun k _ => congrArg ((d k : ℤ) * ·) (e7 k (hwv k))]
  exact hc.count_eq hη.isOpen hη.continuousOn hr2 (hK (hball hwr)).1 (hK (hball hwr)).2
    hus.continuousOn (fun k => (hvs k).continuousOn) (hs hus (hball hwr))
      (fun k => hs (hvs k) (hball hwr)) hwu hwv

/-- **Relative intersection numbers with the cylinder over a closed orbit** depend on the class of
the surface only. -/
theorem HasRelativeIntersection.eq_of_hasSameClass [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    (h : HasRelativeIntersection α ψ u (orbitCylinder γ T) q)
    (h' : HasRelativeIntersection α ψ u' (orbitCylinder γ T) q') {A : Finset (Set M)}
    (hA : ∀ C ∈ A, C ∈ reebOrbits α) (hc : HasSameClass (⋃ C ∈ A, C) u u') : q = q' := by
  simpa using h.eq_sum_of_hasFamilyClass hα hJ he hγ (fun _ => h') hA
    (hasFamilyClass_const_iff.2 hc)

/-- The cylinder over a closed orbit with a frame is framed. -/
theorem exists_isFramedSurface_orbitCylinder (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) {C : Set M}
    (hC : C ∈ reebOrbits α) (hψC : IsFrameOn α ψ C) : ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      IsFramedSurface α ψ (orbitCylinder γ T) := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨h1, h2, -, h3, h4, -⟩ := (isCurve_orbitCylinder hα hJ hγ).1
  refine ⟨γ, T, hγ, rfl, h3, h1, h2, h4, fun p hp => ?_⟩
  rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
  exacts [⟨_, _, _, isEnd_orbitCylinder_infty hγ, hψC, fun y _ => hψ.continuous.continuousAt⟩,
    ⟨_, _, _, isEnd_orbitCylinder_zero hγ, hψC, fun y _ => hψ.continuous.continuousAt⟩]

variable [CompactSpace M] [T2Space M] {v : Parametrisation M} {P P' : Set M →₀ ℕ}

/-- Surfaces with the same ends and the same class have the same relative intersection numbers. -/
theorem HasRelativeIntersection.eq_of_hasEnds (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : HasRelativeIntersection α ψ u v q) (h' : HasRelativeIntersection α ψ u' v q')
    (hu : u.HasEnds α P P') (hu' : u'.HasEnds α P P')
    (hc : HasSameClass (⋃ C ∈ P.support ∪ P'.support, C) u u') : q = q' := by
  obtain ⟨R, hR, -⟩ := h.exists_isMotion hα
  have hψ := hR.contMDiff_field
  obtain ⟨Q, Q', hv⟩ : ∃ Q Q', v.HasEnds α Q Q' := by
    obtain ⟨-, -, -, -, h1⟩ := h.2.1
    choose! σ C k h1 using h1
    exact ⟨_, _, σ, C, k, fun p hp => (h1 p hp).1, rfl, rfl⟩
  have hx (C : Set M) (hC : C ∈ Q'.support) : ∃ x γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ u (orbitCylinder γ T) x ∧
        HasRelativeIntersection α ψ u' (orbitCylinder γ T) x := by
    obtain ⟨h1, h2, -⟩ := h.2.1.isFrameOn hv (Finset.mem_union_right _ hC)
    obtain ⟨γ, T, hγ, hγC, h3⟩ := exists_isFramedSurface_orbitCylinder hα hJ hψ h1 h2
    obtain ⟨x, hx⟩ := exists_hasRelativeIntersection hα he hψ h.1 h3
    obtain ⟨x', hx'⟩ := exists_hasRelativeIntersection hα he hψ h'.1 h3
    exact ⟨x, γ, T, hγ, hγC, hx, hx.eq_of_hasSameClass hα hJ he hγ hx'
      (fun C hC => (h.1.isFrameOn hu hC).1) hc ▸ hx'⟩
  have hy (C : Set M) (hC : C ∈ P.support) : ∃ y γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ v (orbitCylinder γ T) y := by
    obtain ⟨h1, h2, -⟩ := h.1.isFrameOn hu (Finset.mem_union_left _ hC)
    obtain ⟨γ, T, hγ, hγC, h3⟩ := exists_isFramedSurface_orbitCylinder hα hJ hψ h1 h2
    obtain ⟨y, hy⟩ := exists_hasRelativeIntersection hα he hψ h.2.1 h3
    exact ⟨y, γ, T, hγ, hγC, hy⟩
  choose! x hx using hx
  choose! y hy using hy
  exact (h.eq_sum hα hJ he hψ hu hv (fun C hC => by
    obtain ⟨γ, T, h1, h2, h3, -⟩ := hx C hC
    exact ⟨γ, T, h1, h2, h3⟩) hy).trans (h'.eq_sum hα hJ he hψ hu' hv (fun C hC => by
      obtain ⟨γ, T, h1, h2, -, h3⟩ := hx C hC
      exact ⟨γ, T, h1, h2, h3⟩) hy).symm

/-- **The relative intersection number depends on the relative class of a surface**, besides its
ends. -/
theorem hasRelativeIntersection_congr (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hu' : IsFramedSurface α ψ u') (hE : u.HasEnds α P P')
    (hE' : u'.HasEnds α P P') (hc : HasSameClass (⋃ C ∈ P.support ∪ P'.support, C) u u') :
    HasRelativeIntersection α ψ u v q ↔ HasRelativeIntersection α ψ u' v q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ hu' h.2.1
    exact h.eq_of_hasEnds hα hJ he hq' hE hE' hc ▸ hq'
  · obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ hu h.2.1
    exact hq'.eq_of_hasEnds hα hJ he h hE hE' hc ▸ hq'

/-- Both surfaces may change within their relative classes. -/
theorem hasRelativeIntersection_congr₂ {v' : Parametrisation M} {Q Q' : Set M →₀ ℕ}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hu' : IsFramedSurface α ψ u') (hE : u.HasEnds α P P')
    (hE' : u'.HasEnds α P P') (hc : HasSameClass (⋃ C ∈ P.support ∪ P'.support, C) u u')
    (hv : IsFramedSurface α ψ v) (hv' : IsFramedSurface α ψ v') (hF : v.HasEnds α Q Q')
    (hF' : v'.HasEnds α Q Q') (hd : HasSameClass (⋃ C ∈ Q.support ∪ Q'.support, C) v v') :
    HasRelativeIntersection α ψ u v q ↔ HasRelativeIntersection α ψ u' v' q :=
  (hasRelativeIntersection_congr hα hJ he hψ hu hu' hE hE' hc).trans
    ⟨fun h => ((hasRelativeIntersection_congr hα hJ he hψ hv hv' hF hF' hd).1
      (h.symm hα hJ he hψ)).symm hα hJ he hψ,
    fun h => ((hasRelativeIntersection_congr hα hJ he hψ hv hv' hF hF' hd).2
      (h.symm hα hJ he hψ)).symm hα hJ he hψ⟩

end EmbeddedContact
