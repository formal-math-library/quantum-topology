/-
A collar of the boundary made of given collars of its circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Collars from collars of the circles

If disjoint collars of circles cover the boundary of a surface, they are one collar of the
boundary, in the form in which the prescription of world sheets uses collars.

## Main results

* `FieldTheoryResults.RTDefect.exists_boundaryCollar_of_rims`.
-/

open Set Function Filter Topology Manifold DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- **Disjoint collars of the circles of a boundary make one collar**, with their coordinates. -/
theorem exists_boundaryCollar_of_rims {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {ι : Type*}
    {r : ι → EuclideanHalfSpace 1 × Circle → X}
    (hr : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (r i))
    (hinj : Injective fun p : ι × (EuclideanHalfSpace 1 × Circle) => r p.1 p.2)
    (hcov : (𝓡∂ 2).boundary X ⊆ ⋃ i, r i '' {q | halfLineCoord q.1 = 0}) :
    ∃ c : BoundaryCollar X,
      (∀ m, ∃ i z, ∀ u, c.map (u, m) = r i (u, z)) ∧
      ∀ i z, ∃ m, ∀ u, c.map (u, m) = r i (u, z) := by
  classical
  obtain ⟨c₀, -⟩ := BoundaryCollar.exists_avoiding o (K := (∅ : Set X)) isClosed_empty
    (empty_subset _)
  have hzero : ∀ (q : EuclideanHalfSpace 1), halfLineCoord q = 0 → q = halfLineMk 0 := fun q hq =>
    halfLine_ext (by rw [hq, halfLineCoord_mk_of_nonneg le_rfl])
  have hbd : ∀ i z, r i (halfLineMk 0, z) ∈ (𝓡∂ 2).boundary X := fun i z => by
    rw [← ModelWithCorners.compl_interior]
    intro h
    have h' := ((hr i (halfLineMk 0, z)).isInteriorPoint_iff (by simp)).2 h
    change (halfLineMk 0, z) ∈ ((𝓡∂ 1).prod (𝓡 1)).interior _ at h'
    rw [ModelWithCorners.interior_prod] at h'
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h'.1 ?_
    show halfLineMk 0 ∈ (𝓡∂ 1).boundary _
    rw [mem_boundary_euclideanHalfSpace_iff]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have hex : ∀ m, ∃ i z, r i (halfLineMk 0, z) = c₀.point 0 m := fun m => by
    obtain ⟨i, ⟨u, z⟩, hu, h⟩ := mem_iUnion.1 (hcov (c₀.mem_boundary_iff.2 ⟨m, rfl⟩))
    exact ⟨i, z, by rw [← hzero u hu]; exact h⟩
  choose ι₀ ζ hζ using hex
  have hback : ∀ i z, ∃ m, ι₀ m = i ∧ ζ m = z ∧ c₀.point 0 m = r i (halfLineMk 0, z) :=
    fun i z => by
    obtain ⟨m, hm⟩ := c₀.mem_boundary_iff.1 (hbd i z)
    have h := hinj (a₁ := (ι₀ m, (halfLineMk 0, ζ m))) (a₂ := (i, (halfLineMk 0, z)))
      ((hζ m).trans hm)
    simp only [Prod.mk.injEq] at h
    exact ⟨m, h.1, h.2.2, hm⟩
  set slice : c₀.base.carrier → X := fun m => c₀.point 0 m
  have hslice : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ slice :=
    c₀.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hloc : ∀ m, (∀ᶠ m' in 𝓝 m, ι₀ m' = ι₀ m) ∧ IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ ζ m := by
    intro m
    set i := ι₀ m
    set q : EuclideanHalfSpace 1 × Circle := (halfLineMk 0, ζ m)
    have hq : r i q = slice m := hζ m
    have hnhd : ∀ᶠ m' in 𝓝 m, ι₀ m' = i := by
      filter_upwards [hslice.continuous.continuousAt.eventually_mem
        ((hr i).isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds
          (hq ▸ mem_range_self q))] with m' ⟨q', hq'⟩
      exact congrArg Prod.fst (hinj (a₁ := (ι₀ m', (halfLineMk 0, ζ m'))) (a₂ := (i, q'))
        ((hζ m').trans hq'.symm))
    have hζs : ∀ᶠ m' in 𝓝 m, ContMDiffAt (𝓡 1) (𝓡 1) ∞ ζ m' := by
      filter_upwards [hnhd.eventually_nhds] with m' hm'
      have hi : ι₀ m' = i := hm'.self_of_nhds
      have hloc := hr i (halfLineMk 0, ζ m')
      have hpt : r i (halfLineMk 0, ζ m') = slice m' := hi ▸ hζ m'
      refine (contMDiffAt_snd.comp m' ((hpt ▸ hloc.localInverse_contMDiffAt).comp m'
        hslice.contMDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [hm', hslice.continuous.continuousAt.eventually_mem
        (hloc.localInverse.open_source.mem_nhds (hpt ▸ hloc.localInverse_mem_source))] with m'' h h'
      have e : r i (halfLineMk 0, ζ m'') = slice m'' := h ▸ hζ m''
      have e' := hinj (a₁ := (i, hloc.localInverse (slice m''))) (a₂ := (i, (halfLineMk 0, ζ m'')))
        ((hloc.localInverse_right_inv h').trans e.symm)
      exact (congrArg (fun p => p.2.2) e').symm
    refine ⟨hnhd, isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hζs ?_⟩
    -- a left inverse gives bijectivity in dimension one
    have hc := c₀.isLocalDiffeomorph (halfLineMk 0, m)
    set rz : Circle → X := fun z => r i (halfLineMk 0, z)
    set g : Circle → c₀.base.carrier := fun z => (hc.localInverse (rz z)).2
    have hg : MDifferentiableAt (𝓡 1) (𝓡 1) g (ζ m) :=
      (contMDiffAt_snd.comp (ζ m) ((show ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ hc.localInverse
        (rz (ζ m)) from (show rz (ζ m) = slice m from hq) ▸ hc.localInverse_contMDiffAt).comp (ζ m)
          (((hr i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt
            (x := ζ m)))).mdifferentiableAt (by simp)
    have heq : g ∘ ζ =ᶠ[𝓝 m] id := by
      filter_upwards [hnhd, hslice.continuous.continuousAt.eventually_mem
        (hc.localInverse.open_source.mem_nhds hc.localInverse_mem_source)] with m' h h'
      have e : rz (ζ m') = slice m' := by
        show r i (halfLineMk 0, ζ m') = c₀.point 0 m'
        rw [← h]
        exact hζ m'
      show (hc.localInverse (rz (ζ m'))).2 = m'
      rw [e]
      exact congrArg Prod.snd (c₀.injective (hc.localInverse_right_inv h'))
    have hd := (mfderiv_comp m hg (hζs.self_of_nhds.mdifferentiableAt (by simp))).symm.trans
      (heq.mfderiv_eq.trans mfderiv_id)
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) ζ m
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) g (ζ m)
    have hA : Injective A := fun x y hxy => by
      have hx : B (A x) = x := congrArg (fun L => L x) hd
      have hy : B (A y) = y := congrArg (fun L => L y) hd
      rw [← hx, ← hy, hxy]
    exact ⟨hA, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA⟩
  refine ⟨⟨c₀.base, fun p => r (ι₀ p.2) (p.1, ζ p.2), fun p => ?_, fun p p' h => ?_, ?_⟩,
    fun m => ⟨ι₀ m, ζ m, fun u => rfl⟩, fun i z => ?_⟩
  · obtain ⟨u, m⟩ := p
    obtain ⟨hι, hd⟩ := hloc m
    have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ζ) (u, m) :=
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph u).prodMap hd
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ h1 (hr (ι₀ m) (u, ζ m))) ?_
    filter_upwards [(continuous_snd.tendsto (u, m)).eventually hι] with q hq
    show _ = r (ι₀ q.2) (q.1, ζ q.2)
    rw [hq]
    rfl
  · have h' := hinj (a₁ := (ι₀ p.2, (p.1, ζ p.2))) (a₂ := (ι₀ p'.2, (p'.1, ζ p'.2))) h
    simp only [Prod.mk.injEq] at h'
    refine Prod.ext h'.2.1 (c₀.point_injective le_rfl le_rfl ?_).2
    rw [← hζ, ← hζ, h'.1, h'.2.2]
  · refine subset_antisymm (fun x hx => ?_) ?_
    · obtain ⟨i, ⟨u, z⟩, hu, h⟩ := mem_iUnion.1 (hcov hx)
      obtain ⟨m, rfl, rfl, -⟩ := hback i z
      exact ⟨(u, m), hu, h⟩
    · rintro _ ⟨⟨u, m⟩, hu, rfl⟩
      show r (ι₀ m) (u, ζ m) ∈ _
      rw [hzero u hu]
      exact hbd _ _
  · obtain ⟨m, h1, h2, -⟩ := hback i z
    exact ⟨m, fun u => by show r (ι₀ m) (u, ζ m) = _; rw [h1, h2]⟩

end FieldTheoryResults.RTDefect

end
