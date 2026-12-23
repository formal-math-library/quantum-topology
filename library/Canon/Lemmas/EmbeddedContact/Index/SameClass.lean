/-
Surfaces of one relative homology class have the same relative intersection numbers.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.OtherFrame
import Canon.Lemmas.EmbeddedContact.IndexLimits.Shift
import Canon.Lemmas.EmbeddedContact.StandardEnd

/-!
# Relative intersection numbers depend on the classes of the surfaces

A surface in `ℝ × M` with ends at closed orbits has a class in the second homology of `M` relative
to these orbits.  By duality the class is known from the number of intersections of the surface with
the cylinders over the loops off the orbits.  The relative intersection number of two surfaces does
not change if one of them is replaced by another one of its class.

## Main definitions

* `RefinedNotions.HaveSameClass α u v`: the surfaces `u` and `v` have the same class.

## Main results

* `RefinedNotions.HaveSameClass.hasRelativeIntersection_iff`: surfaces of the same classes have the
  same relative intersection number.
* `RefinedNotions.HaveSameClass.of_homotopy`: surfaces that are joined by a homotopy which fixes the
  ends have the same class.
-/

open EmbeddedContact Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u u' v v' : Parametrisation M} {q : ℤ}

variable (α) in
/-- The surfaces `u` and `v` have the *same class* relative to the orbits at their ends: these are
the same, with the same multiplicities, and both surfaces meet the cylinder over each smooth loop
off these orbits equally often. -/
def HaveSameClass (u v : Parametrisation M) : Prop :=
  ∃ P N : Set M →₀ ℕ, u.HasEnds α P N ∧ v.HasEnds α P N ∧
    ∀ (κ : ℝ → M) (T : ℝ), 0 < T → Periodic κ T → ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ →
      (∀ C ∈ P.support ∪ N.support, Disjoint C (range κ)) → ∀ n : ℤ,
        HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder κ T).interior) u.map
          (orbitCylinder κ T).map n ↔
        HasIntersectionNumber α (v.interior ×ˢ (orbitCylinder κ T).interior) v.map
          (orbitCylinder κ T).map n

theorem HaveSameClass.refl (hu : IsFramedSurface α ψ u) : HaveSameClass α u u := by
  obtain ⟨-, -, -, -, h⟩ := hu
  choose! σ C m h using h
  have h1 : u.HasEnds α _ _ := ⟨σ, C, m, fun p hp => (h p hp).1, rfl, rfl⟩
  exact ⟨_, _, h1, h1, fun _ _ _ _ _ _ _ => .rfl⟩

theorem HaveSameClass.symm (h : HaveSameClass α u v) : HaveSameClass α v u := by
  obtain ⟨P, N, hu, hv, h⟩ := h
  exact ⟨P, N, hv, hu, fun κ T hT hp hs hd n => (h κ T hT hp hs hd n).symm⟩

theorem HaveSameClass.trans [T2Space M] (h : HaveSameClass α u v) (h' : HaveSameClass α v v') :
    HaveSameClass α u v' := by
  obtain ⟨P, N, hu, hv, h⟩ := h
  obtain ⟨P', N', hv₁, hv', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := hv.unique hv₁
  exact ⟨P, N, hu, hv', fun κ T hT hp hs hd n =>
    (h κ T hT hp hs hd n).trans (h' κ T hT hp hs hd n)⟩

/-- The cylinder over a closed orbit on which `ψ` is a frame is a framed surface. -/
theorem isFramedSurface_orbitCylinder (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) (h : IsFrameOn α ψ (range γ)) :
    IsFramedSurface α ψ (orbitCylinder γ T) := by
  refine ⟨Canon.Models.RiemannSphereOnePoint.sphere_isManifold,
    inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact (contMDiffAt_orbitCylinder hγ.1 hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1)
      hw).contMDiffWithinAt
  · rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    exacts [⟨1, _, 1, isEnd_orbitCylinder_infty hγ, h, fun _ _ => hψ.continuous.continuousAt⟩,
      ⟨-1, _, 1, isEnd_orbitCylinder_zero hγ, h, fun _ _ => hψ.continuous.continuousAt⟩]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The ends of the cylinder over a loop. -/
theorem exists_tendsToEnd_orbitCylinder {κ : ℝ → M} {T : ℝ} (hT : 0 < T) :
    ∀ p ∈ (orbitCylinder κ T).punctures, ∃ σ : ℤˣ,
      TendsToEnd (fun _ => (orbitCylinder κ T).map) p σ (range κ) := by
  have hmem (x : OnePoint ℂ) : ((orbitCylinder κ T).map x).2 ∈ range κ := by
    induction x using OnePoint.rec <;> exact mem_range_self _
  have hmap (w : ℂ) : ((orbitCylinder κ T).map (w : OnePoint ℂ)).1 =
      T / (2 * Real.pi) * Real.log ‖w‖ := rfl
  have hc : 0 < T / (2 * Real.pi) := by positivity
  intro p hp
  rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
  · refine ⟨1, ⟨fun R => ?_, fun hN => .of_forall fun z t _ => subset_of_mem_nhdsSet hN (hmem z)⟩⟩
    refine (OnePoint.nhdsNE_infty_eq (X := ℂ)).symm ▸ eventually_map.2 ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [((Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).const_mul_atTop
      hc).eventually_gt_atTop R] with w hw t _
    simpa [hmap] using hw
  · refine ⟨-1, ⟨fun R => ?_, fun hN => .of_forall fun z t _ => subset_of_mem_nhdsSet hN (hmem z)⟩⟩
    refine (OnePoint.nhdsWithin_coe {((0 : ℂ) : OnePoint ℂ)}ᶜ 0).symm ▸ eventually_map.2 ?_
    have h1 : ((↑) ⁻¹' {((0 : ℂ) : OnePoint ℂ)}ᶜ : Set ℂ) = {0}ᶜ := by
      ext w
      simp
    rw [h1]
    filter_upwards [((Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot
      hc).eventually_lt_atBot (-R)] with w hw t _
    simpa [hmap] using lt_neg_of_lt_neg hw

variable [CompactSpace M] [T2Space M]

/-- Surfaces of one class have the same relative intersection number with the cylinder over a closed
orbit, since this is the number of intersections with the cylinder over a loop next to the orbit. -/
theorem HaveSameClass.eq_of_orbitCylinder (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : HaveSameClass α u v)
    {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) (hψ : IsFrameOn α ψ (range γ)) {q q' : ℤ}
    (hu : HasRelativeIntersection α ψ u (orbitCylinder γ T) q)
    (hv : HasRelativeIntersection α ψ v (orbitCylinder γ T) q') : q = q' := by
  obtain ⟨Q, hQ, -⟩ := hu.exists_isMotion hα
  obtain ⟨P, N, hPu, hPv, h⟩ := h
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ C ∈ P.support ∪ N.support, ∀ y ∈ range γ, Q ε y ∉ C :=
    (Finset.eventually_all _).2 fun C hC =>
      hQ.eventually_notMem hα (hu.1.isFrameOn hPu hC).1 ⟨γ, T, hγ, rfl⟩ hψ
  obtain ⟨ε, ⟨⟨-, h2⟩, h3⟩, -, h4⟩ := (((hu.eventually_hasIntersectionNumber hα hJ he hQ).and
    h1).and (hv.eventually_hasIntersectionNumber hα hJ he hQ)).exists
  have hQs : ContMDiff (𝓡 3) (𝓡 3) ∞ (Q ε) :=
    hQ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hmap : (orbitCylinder γ T).moved (Q ε) = (orbitCylinder (Q ε ∘ γ) T).map := by
    funext x
    induction x using OnePoint.rec <;> rfl
  have h5 := (h (Q ε ∘ γ) T hγ.1 (hγ.2.2.1.comp _) (hQs.comp (contMDiff_trajectory hα hγ.2.1))
    (fun C hC => disjoint_left.2 (by
      rintro _ hx ⟨t, rfl⟩
      exact h3 C hC _ (mem_range_self t) hx)) q).1 (hmap ▸ h2)
  obtain ⟨⟨_, _, _, hvs, -⟩, ⟨_, _, _, hEs, -⟩, -⟩ := id hv
  exact HasIntersectionNumber.unique hα he
    (v.isOpen_interior.prod (orbitCylinder γ T).isOpen_interior)
    ((hvs.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      ((continuousOn_moved hEs.continuousOn hQs.continuous).comp continuousOn_snd
        fun r hr => hr.2)) (hmap ▸ h5) h4

/-- The relative intersection number depends on the class of the first surface only. -/
theorem HaveSameClass.hasRelativeIntersection_left (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : HaveSameClass α u u') (hu' : IsFramedSurface α ψ u')
    (h : HasRelativeIntersection α ψ u v q) : HasRelativeIntersection α ψ u' v q := by
  obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ hu' h.2.1
  obtain ⟨P, N, hPu, hPu', -⟩ := id hu
  obtain ⟨P', N', hPv⟩ : ∃ P' N', v.HasEnds α P' N' := by
    obtain ⟨-, -, -, -, h1⟩ := h.2.1
    choose! σ C m h1 using h1
    exact ⟨_, _, σ, C, m, fun p hp => (h1 p hp).1, rfl, rfl⟩
  have hx (C) (hC : C ∈ N'.support) : ∃ x : ℤ, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ u (orbitCylinder γ T) x ∧
        HasRelativeIntersection α ψ u' (orbitCylinder γ T) x := by
    obtain ⟨⟨γ, T, hγ, rfl⟩, hC, -⟩ := h.2.1.isFrameOn hPv (Finset.mem_union_right _ hC)
    have h1 := isFramedSurface_orbitCylinder hα hψ hγ hC
    obtain ⟨x, hx⟩ := exists_hasRelativeIntersection hα he hψ h.1 h1
    obtain ⟨x', hx'⟩ := exists_hasRelativeIntersection hα he hψ hu' h1
    exact ⟨x, γ, T, hγ, rfl, hx, hu.eq_of_orbitCylinder hα hJ he hγ hC hx hx' ▸ hx'⟩
  have hy (C) (hC : C ∈ P.support) : ∃ y : ℤ, ∃ γ T, IsReebOrbit α γ T ∧ range γ = C ∧
      HasRelativeIntersection α ψ v (orbitCylinder γ T) y := by
    obtain ⟨⟨γ, T, hγ, rfl⟩, hC, -⟩ := h.1.isFrameOn hPu (Finset.mem_union_left _ hC)
    obtain ⟨y, hy⟩ := exists_hasRelativeIntersection hα he hψ h.2.1
      (isFramedSurface_orbitCylinder hα hψ hγ hC)
    exact ⟨y, γ, T, hγ, rfl, hy⟩
  choose! x hx using hx
  choose! y hy using hy
  have h1 := h.eq_sum hα hJ he hψ hPu hPv (x := x) (y := y) (fun C hC => by
    obtain ⟨γ, T, h1, h2, h3, -⟩ := hx C hC
    exact ⟨γ, T, h1, h2, h3⟩) hy
  have h2 := hq'.eq_sum hα hJ he hψ hPu' hPv (x := x) (y := y) (fun C hC => by
    obtain ⟨γ, T, h1, h2, -, h3⟩ := hx C hC
    exact ⟨γ, T, h1, h2, h3⟩) hy
  exact h1.trans h2.symm ▸ hq'

/-- **The relative intersection number depends on the classes of the surfaces only.** -/
theorem HaveSameClass.hasRelativeIntersection_iff (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : HaveSameClass α u u') (hv : HaveSameClass α v v') (hfu : IsFramedSurface α ψ u)
    (hfv : IsFramedSurface α ψ v) (hfu' : IsFramedSurface α ψ u') (hfv' : IsFramedSurface α ψ v') :
    HasRelativeIntersection α ψ u v q ↔ HasRelativeIntersection α ψ u' v' q := by
  have h1 {u u' v v' : Parametrisation M} (hu : HaveSameClass α u u') (hv : HaveSameClass α v v')
      (hfu' : IsFramedSurface α ψ u') (hfv' : IsFramedSurface α ψ v')
      (h : HasRelativeIntersection α ψ u v q) : HasRelativeIntersection α ψ u' v' q :=
    (hv.hasRelativeIntersection_left hα hJ he hψ hfv' ((hu.hasRelativeIntersection_left hα hJ he hψ
      hfu' h).symm hα hJ he hψ)).symm hα hJ he hψ
  exact ⟨h1 hu hv hfu' hfv', h1 hu.symm hv.symm hfu hfv⟩

omit [CompactSpace M] in
/-- Surfaces joined by a homotopy that keeps the ends near their orbits have the same class. -/
theorem HaveSameClass.of_homotopy (hα : IsContactForm o α) (hu : IsFramedSurface α ψ u)
    {f : u.Domain → ℝ × M} {F : ℝ → u.Domain → ℝ × M}
    (hF : ContinuousOn (fun r : ℝ × u.Domain => F r.1 r.2) (Icc 0 1 ×ˢ u.interior))
    (hF01 : ∀ z ∈ u.interior, F 0 z = u.map z ∧ F 1 z = f z)
    (hend : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m →
      TendsToEnd F p σ C ∧ (u.withMap f).IsEnd α p σ C m) :
    HaveSameClass α u (u.withMap f) := by
  obtain ⟨hu1, hu2, hu3, hus, h1⟩ := id hu
  choose! σ C m h1 using h1
  refine ⟨_, _, ⟨σ, C, m, fun p hp => (h1 p hp).1, rfl, rfl⟩,
    ⟨σ, C, m, fun p hp => (hend p hp _ _ _ (h1 p hp).1).2, rfl, rfl⟩,
    fun κ T hT hκ hs hd n => ?_⟩
  have hE := exists_tendsToEnd_orbitCylinder (κ := κ) hT
  choose! τ hE using hE
  have hEc : ContinuousOn (orbitCylinder κ T).map (orbitCylinder κ T).interior := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact (contMDiffAt_orbitCylinder hT hκ hs hw).continuousAt.continuousWithinAt
  have h2 {F : ℝ → u.Domain → ℝ × M}
      (hF : ContinuousOn (fun r : ℝ × u.Domain => F r.1 r.2) (Icc 0 1 ×ˢ u.interior))
      (hend : ∀ p ∈ u.punctures, TendsToEnd F p (σ p) (C p))
      (h : HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder κ T).interior) (F 0)
        (orbitCylinder κ T).map n) :
      HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder κ T).interior) (F 1)
        (orbitCylinder κ T).map n := by
    have _ : IsManifold 𝓘(ℂ) ω (orbitCylinder κ T).Domain :=
      Canon.Models.RiemannSphereOnePoint.sphere_isManifold
    have _ : CompactSpace (orbitCylinder κ T).Domain := inferInstanceAs (CompactSpace (OnePoint ℂ))
    have _ : T2Space (orbitCylinder κ T).Domain := inferInstanceAs (T2Space (OnePoint ℂ))
    refine h.of_tendsToEnd (H := fun _ => (orbitCylinder κ T).map) hF
      (hEc.comp continuousOn_snd fun r hr => hr.2) (fun p hp => ⟨hend p hp,
        isCompact_of_mem_reebOrbits hα (h1 p hp).1.mem_reebOrbits⟩)
      (fun p hp => ⟨hE p hp, hκ.compact_of_continuous hT.ne' hs.continuous⟩)
      fun p hp p' _ _ => hd _ ?_
    exact Finset.mem_union.2 ((Int.units_eq_one_or (σ p)).imp
      (fun h => mem_support_sum_single (Finset.mem_filter.2 ⟨hp, h⟩) (h1 p hp).1.1)
      fun h => mem_support_sum_single (Finset.mem_filter.2 ⟨hp, h⟩) (h1 p hp).1.1)
  have h3 (p) (hp : p ∈ u.punctures) : TendsToEnd F p (σ p) (C p) :=
    (hend p hp _ _ _ (h1 p hp).1).1
  refine ⟨fun h => (h2 hF h3 (h.congr (fun r hr => (hF01 _ hr.1).1.symm) fun _ _ => rfl)).congr
    (fun r hr => (hF01 _ hr.1).2) fun _ _ => rfl, fun h => ?_⟩
  have h4 := h2 (F := fun t => F (1 - t)) (hF.comp (f := fun r : ℝ × u.Domain => (1 - r.1, r.2))
    (by fun_prop) fun r hr => ⟨⟨sub_nonneg.2 hr.1.2, sub_le_self _ hr.1.1⟩, hr.2⟩)
    (fun p hp => ⟨fun R => ((h3 p hp).height R).mono fun z hz t ht =>
      hz _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, fun hN => ((h3 p hp).near hN).mono
        fun z hz t ht => hz _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩⟩)
    (h.congr (fun r hr => by rw [sub_zero]; exact (hF01 _ hr.1).2.symm) fun _ _ => rfl)
  exact h4.congr (fun r hr => by simpa using (hF01 _ hr.1).1) fun _ _ => rfl

end RefinedNotions
