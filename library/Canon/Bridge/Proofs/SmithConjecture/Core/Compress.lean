/-
Invariant surfaces injective off the axis are simply connected or tori.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Cut
import Canon.Bridge.Proofs.SmithConjecture.Core.EquivariantDisc
import Canon.Bridge.Proofs.SmithConjecture.Core.SideDisc

/-!
# Surfaces injective off the axis

A loop of an invariant surface injective off the axis which is not null-homotopic in it gives an
equivariant compressing disc; it meets the axis, so the symmetry carries it onto itself, and its
rim into the same component.  Cutting along it gives a surface with an axis point and larger Euler
characteristic, again injective off the axis.  As this characteristic is at most two, and a sphere
has at most two axis points, a connected surface with such a loop has Euler characteristic zero and
no axis point.

## Main results

* `SmithConjecture.IsInvariantSurface.exists_band`: the band with invariant cells.
* `SmithConjecture.IsInvariantSurface.exists_invariant_disc`: the compressing disc.
* `SmithConjecture.IsInvariantSurface.homotopic_refl_of_forall_notMem`: components moved off
  themselves are simply connected.
* `SmithConjecture.IsInvariantSurface.exists_torus_disc`: the connected case.
-/

open Set Function Topology Geometry

namespace SmithConjecture

open Canon Canon.TetraComplex Engine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r : ℝ}

namespace IsInvariantSurface

/-- The band of an invariant surface: a width for which the complement of the open band is an
invariant manifold and a union of cells of a periodic subdivision. -/
theorem exists_band (hS : IsInvariantSurface K g p P S) :
    ∃ η r : ℝ, (∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) ∧ 0 < r ∧ r < η ∧
      IsPLManifoldSet 3 (outerPart K P η r S) ∧
      plBoundary 3 (outerPart K P η r S) =
        {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∧
      g '' outerPart K P η r S = outerPart K P η r S ∧
      ∃ K', IsPeriodicPolyhedron K' g p ∧ IsSubdivision K' K ∧
        IsCellUnion K' (outerPart K P η r S) := by
  classical
  have hp := hS.polyhedron
  set V := insert (1 : ℝ) ((hp.finite.toFinset.biUnion id).image fun v ↦ |P v|)
  set η := V.min' ⟨1, Finset.mem_insert_self _ _⟩
  have hη : 0 < η := (Finset.lt_min'_iff _ _).2 fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      exact abs_pos.2 (hS.ne_zero s (hp.finite.mem_toFinset.1 hs) v hvs)
  have hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v| := fun s hs v hv ↦ Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨v, Finset.mem_biUnion.2 ⟨s, hp.finite.mem_toFinset.2 hs, hv⟩, rfl⟩))
  obtain ⟨r, hr, hrη, L, hL, hsub, -, -, hW, hWm, hWb⟩ :=
    exists_band_complement hp.finite hp.manifold hη hP hS.isCompact hS.exists_isOpen
  set W := outerPart K P η r S
  obtain ⟨K', hK', hsd, -, hfull⟩ := hp.exists_invariant_subdivision ∅ hL
  have hU : (⋃ t ∈ {t ∈ L.faces | convexHull ℝ (t : Set E) ⊆ W},
      convexHull ℝ (t : Set E)) = W := by
    refine Subset.antisymm (iUnion₂_subset fun t ht ↦ ht.2) fun y hy ↦ ?_
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace L (hW.subset hy)
    exact mem_iUnion₂.2 ⟨t, ⟨ht, hW.convexHull_subset t ht ⟨y, hyt, hy⟩⟩,
      openFace_subset_convexHull t hyt⟩
  refine ⟨η, r, hP, hr, hrη, hWm, ?_, ?_, K', hK', hsd, ?_⟩
  · exact hWb.trans (by rw [hp.boundary_eq, empty_sdiff, union_empty])
  · refine hp.image_eq_of_mapsTo (SmithConjecture.mapsTo_exterior hp.image_mem hS.map_eq
      (mapsTo_iff_image_subset.2 hS.image_eq.subset) hp.mapsTo (p := p - 1) fun x ↦ ?_)
    rw [Nat.sub_add_cancel hp.prime.one_le]
    exact hp.iterate_eq x
  · refine ⟨fun y hy ↦ hsd.space_eq.superset hy.1, fun s hs hne ↦ ?_⟩
    have := hfull {t ∈ L.faces | convexHull ℝ (t : Set E) ⊆ W} (sep_subset _ _) s hs
    rw [hU] at this
    exact this (.inr hne)

/-- **The invariant compressing disc** of a surface injective off the axis with a loop which is
not null-homotopic in it. -/
theorem exists_invariant_disc (hS : IsInvariantSurface K g p P S)
    (hinj : IsInjectiveOffAxis K.space g S) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hr : 0 < r) (hrη : r < η) (hWm : IsPLManifoldSet 3 (outerPart K P η r S))
    (hWb : plBoundary 3 (outerPart K P η r S) =
      {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r})
    (hWg : g '' outerPart K P η r S = outerPart K P η r S) {K' : SimplicialComplex ℝ E}
    (hK' : IsPeriodicPolyhedron K' g p) (hW : IsCellUnion K' (outerPart K P η r S))
    {a : S} {q : Path a a} (hq : ¬ q.Homotopic (Path.refl a)) :
    ∃ (t : ℝ) (j : (Fin 2 → ℝ) → E), (t = r ∨ t = -r) ∧
      IsPLDiscIn (outerPart K P η r S) (plBoundary 3 (outerPart K P η r S)) j ∧
      IsEssential (plBoundary 3 (outerPart K P η r S)) (ContinuousMap.id _) (j '' plSphere 1) ∧
      IsPLDiscIn (outerPart K P η r S) (bandRim K P η t S) j ∧
      IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1) ∧
      g '' (j '' plBall 2) = j '' plBall 2 ∧ (j '' plBall 2 ∩ axis K.space g).Nonempty := by
  set W := outerPart K P η r S
  obtain ⟨t, ht, f, γ, hf, hfW, hfγ, hγ⟩ := hS.exists_singular_disc hP hr hrη hq
  have hsub : {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t} ⊆ plBoundary 3 W := fun x hx ↦
    hWb.superset ⟨hx.1, hx.2 ▸ abs_rimLevel hr ht⟩
  have hne : ∀ δ : C(plSphere 1, plBoundary 3 W), (∀ w, (δ w : E) = f w) →
      ¬ δ.Nullhomotopic := by
    intro δ hδ hnull
    have : Nonempty (plSphere 1) := ⟨⟨fun _ ↦ 1, fun _ ↦ by simp, ⟨0, by simp⟩⟩⟩
    refine not_nullhomotopic_inclusion_levels (k := vertexMap K P) (t := -t)
      ((isPiecewiseAffineOn_vertexMap hS.polyhedron.finite P).1.mono fun x hx ↦ hx.1)
      (X := levelBand K P η S) ?_ rfl ?_ hsub hγ ?_
    · rcases ht with rfl | rfl <;> intro e <;> linarith
    · intro x hx
      obtain ⟨hxb, hxr⟩ := hWb.subset hx
      exact ⟨hxb, abs_eq_abs.1 (hxr.trans (abs_rimLevel hr ht).symm)⟩
    · convert hnull using 1
      exact ContinuousMap.ext fun w ↦ Subtype.ext ((hδ w).trans (hfγ w)).symm
  obtain ⟨j, hj, hess, -, htr⟩ := exists_equivariant_disc hK' hW hWg hWm hf.continuousOn
    (fun w _ ↦ hfW w) (fun w ↦ hsub (by rw [hfγ w]; exact (γ w).2)) hne
  obtain ⟨t', ht', hj', hess'⟩ := hS.exists_rim_side hr
    (hWb.trans (by rw [hS.polyhedron.boundary_eq, empty_sdiff, union_empty])) hj hess
  have hmeet := hS.nonempty_inter_axis hinj hP hr hrη ht' hj' hess'
  refine ⟨t', j, ht', hj, hess, hj', hess', ?_, hmeet⟩
  obtain ⟨z, hzD, hz⟩ := hmeet
  have h1 := htr 1
  rw [iterate_one] at h1
  exact h1.resolve_right fun hd ↦ Set.disjoint_left.1 hd ⟨z, hzD, hz.2⟩ hzD

/-- **Components moved off themselves**: if the symmetry carries no point of an injective surface
into its own component, every loop of the surface is null-homotopic in it. -/
theorem homotopic_refl_of_forall_notMem (hS : IsInvariantSurface K g p P S)
    (hinj : IsInjectiveOffAxis K.space g S) (hno : ∀ x ∈ S, g x ∉ connectedComponentIn S x)
    (a : S) (q : Path a a) : q.Homotopic (Path.refl a) := by
  by_contra hq
  obtain ⟨η, r, hP, hr, hrη, hWm, hWb, hWg, K', hK', -, hW⟩ := hS.exists_band
  obtain ⟨t, j, -, hj, -, hj', -, hgD, -⟩ :=
    hS.exists_invariant_disc hinj hP hr hrη hWm hWb hWg hK' hW hq
  set W := outerPart K P η r S
  have hp := hS.polyhedron
  set R := j '' plSphere 1
  have hRb : ∀ x ∈ R, x ∈ levelBand K P η S := fun x hx ↦ (hj'.rim_subset hx).1
  have hgR : ∀ x ∈ R, g x ∈ R := fun x hx ↦ by
    have hxb := hWb.subset (hj.rim_subset hx)
    obtain ⟨h1, h2⟩ := mapsTo_levelBand hp.image_mem hS.map_eq
      (mapsTo_iff_image_subset.2 hS.image_eq.subset) hp.mapsTo hxb.1
    refine hj.inter_plBoundary.subset
      ⟨hgD.subset (mem_image_of_mem g (image_mono (plSphere_subset_plBall 1) hx)),
        hWb.superset ⟨h1, by rw [h2]; exact hxb.2⟩⟩
  obtain ⟨e⟩ := exists_homeomorph_circle hj.isPiecewiseAffineOn.1 hj.injOn
  have : ConnectedSpace ↥R := e.surjective.connectedSpace e.continuous
  have hRc : IsPreconnected R := isPreconnected_iff_preconnectedSpace.2 inferInstance
  set x := levelFlow K P (e 1 : E) 0
  have hcont : ContinuousOn (fun y ↦ levelFlow K P y 0) R :=
    (continuousOn_levelFlow hP hp.finite).comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨⟨(hRb y hy).1, (hRb y hy).2.1⟩, trivial⟩
  have himg : (fun y ↦ levelFlow K P y 0) '' R ⊆ connectedComponentIn S x :=
    (hRc.image _ hcont).subset_connectedComponentIn (mem_image_of_mem _ (e 1).2)
      (image_subset_iff.2 fun y hy ↦ (hRb y hy).2.2)
  refine hno x (hRb _ (e 1).2).2.2 (himg ⟨g (e 1 : E), hgR _ (e 1).2, ?_⟩)
  exact levelFlow_symm hp.image_mem hS.map_eq (hRb _ (e 1).2).1 0

/-- A connected invariant surface all whose loops are null-homotopic has characteristic two. -/
theorem euler_eq_two_of_loops (hS : IsInvariantSurface K g p P S) (hSc : _root_.IsConnected S)
    {χ : ℤ} (hχ : HasPLEulerChar S χ)
    (hnull : ∀ (a : S) (q : Path a a), q.Homotopic (Path.refl a)) : χ = 2 := by
  obtain ⟨L, hL, hLs, -⟩ := id hχ
  have : LocallyPathConnectedSpace S := by
    have hunion : S = ⋃ t ∈ hL.toFinset, convexHull ℝ (t : Set E) := by
      rw [← hLs]
      ext y
      simp [SimplicialComplex.mem_space_iff]
    rw [hunion]
    exact locallyPathConnectedSpace_biUnion_convexHull _
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace S :=
    simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, hnull⟩
  exact hS.isLevelPiece.euler_eq_two hχ

/-- **One cut**: a connected injective surface with a loop not null-homotopic in it gives one with
an axis point and larger Euler characteristic. -/
theorem exists_larger (hS : IsInvariantSurface K g p P S) (hSc : _root_.IsConnected S)
    (hinj : IsInjectiveOffAxis K.space g S) {χ : ℤ} (hχ : HasPLEulerChar S χ) {a : S}
    {q : Path a a} (hq : ¬ q.Homotopic (Path.refl a)) :
    ∃ (K' : SimplicialComplex ℝ E) (P' : E → ℝ) (S' : Set E) (χ' : ℤ),
      IsInvariantSurface K' g p P' S' ∧ IsSubdivision K' K ∧ _root_.IsConnected S' ∧
        IsInjectiveOffAxis K.space g S' ∧ HasPLEulerChar S' χ' ∧ χ < χ' ∧ χ' ≤ 2 ∧
        (S' ∩ axis K.space g).Nonempty ∧
        (χ' ≤ 1 ∨ χ = 0 ∧ S ∩ axis K.space g = ∅) := by
  obtain ⟨η, r, hP, hr, hrη, hWm, hWb, hWg, K', hK', -, hW⟩ := hS.exists_band
  obtain ⟨t, j, ht, -, -, hj, hess, hgD, -⟩ :=
    hS.exists_invariant_disc hinj hP hr hrη hWm hWb hWg hK' hW hq
  obtain ⟨K₁, P₁, S₁, χ₁, hS₁, hsd, hc₁, hinj₁, hχ₁, hlt, hne₁, hcase⟩ :=
    hS.exists_cut hSc hinj hχ hP hr hrη ht hK'.finite hW hWm
      (hWb.trans (by rw [hS.polyhedron.boundary_eq, empty_sdiff, union_empty])) hj hess hgD
  have hle := hS₁.isLevelPiece.euler_le_two hc₁ hχ₁
  refine ⟨K₁, P₁, S₁, χ₁, hS₁, hsd, hc₁, hinj₁, hχ₁, hlt, hle, hne₁, ?_⟩
  rcases le_or_gt χ₁ 1 with h1 | h1
  · exact .inl h1
  obtain ⟨he, hk⟩ := hcase.resolve_left h1.not_ge
  obtain rfl : χ₁ = 2 := by omega
  have hsubS₁ : S₁ ⊆ K.space := fun y hy ↦ hsd.space_eq ▸ (hS₁.isLevelPiece.mem_space hy).1
  have h2 := hS₁.ncard_axis_le_two hc₁ hχ₁
  rw [axis_eq_inter hsubS₁] at h2
  have hfin : (S ∩ axis K.space g).Finite :=
    axis_eq_inter (fun y hy ↦ (hS.isLevelPiece.mem_space hy).1) ▸ hS.finite_axis
  exact .inr ⟨by omega, (Set.ncard_eq_zero hfin).1 (by omega)⟩

/-- **No axis points**: a connected injective surface with an axis point has Euler characteristic
two. -/
theorem not_euler_le_one_of_axis (hS : IsInvariantSurface K g p P S)
    (hSc : _root_.IsConnected S) (hinj : IsInjectiveOffAxis K.space g S) {χ : ℤ}
    (hχ : HasPLEulerChar S χ) (hne : (S ∩ axis K.space g).Nonempty) : ¬ χ ≤ 1 := by
  intro hχ1
  induction hn : (2 - χ).toNat using Nat.strong_induction_on generalizing K P S χ with
  | _ n ih =>
    obtain ⟨a, q, hq⟩ : ∃ (a : S) (q : Path a a), ¬ q.Homotopic (Path.refl a) := by
      by_contra! h
      have := hS.euler_eq_two_of_loops hSc hχ h
      omega
    obtain ⟨K₁, P₁, S₁, χ₁, hS₁, hsd, hc₁, hinj₁, hχ₁, hlt, -, hne₁, hcase⟩ :=
      hS.exists_larger hSc hinj hχ hq
    rcases hcase with h1 | ⟨-, h0⟩
    · rw [← hsd.space_eq] at hinj₁ hne₁
      exact ih (2 - χ₁).toNat (by omega) hS₁ hc₁ hinj₁ hχ₁ hne₁ h1 rfl
    · exact (hne.ne_empty h0).elim

/-- **The connected case**: a connected injective surface with a loop not null-homotopic in it has
Euler characteristic zero and no axis point, and an invariant compressing disc meeting the axis. -/
theorem exists_torus_disc (hS : IsInvariantSurface K g p P S) (hSc : _root_.IsConnected S)
    (hinj : IsInjectiveOffAxis K.space g S) {a : S} {q : Path a a}
    (hq : ¬ q.Homotopic (Path.refl a)) :
    HasPLEulerChar S 0 ∧ axis S g = ∅ ∧
      ∃ (η r : ℝ) (j : (Fin 2 → ℝ) → E), (∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) ∧ 0 < r ∧ r < η ∧
        IsPLManifoldSet 3 (outerPart K P η r S) ∧
        plBoundary 3 (outerPart K P η r S) =
          {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∧
        (∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ IsCellUnion L (outerPart K P η r S)) ∧
        IsPLDiscIn (outerPart K P η r S) (plBoundary 3 (outerPart K P η r S)) j ∧
        IsEssential (plBoundary 3 (outerPart K P η r S)) (ContinuousMap.id _) (j '' plSphere 1) ∧
        g '' (j '' plBall 2) = j '' plBall 2 ∧ (j '' plBall 2 ∩ axis K.space g).Nonempty := by
  obtain ⟨P', Z, hχ, -⟩ := hS.isLevelPiece.exists_cells
  obtain ⟨K₁, P₁, S₁, χ₁, hS₁, hsd, hc₁, hinj₁, hχ₁, hlt, hle, hne₁, hcase⟩ :=
    hS.exists_larger hSc hinj hχ hq
  obtain ⟨h0, hempty⟩ : CellCount.euler Z.faces 2 = 0 ∧ S ∩ axis K.space g = ∅ := by
    refine hcase.resolve_left fun h1 ↦ ?_
    rw [← hsd.space_eq] at hinj₁ hne₁
    exact hS₁.not_euler_le_one_of_axis hc₁ hinj₁ hχ₁ hne₁ h1
  refine ⟨h0 ▸ hχ, ?_, ?_⟩
  · rw [axis_eq_inter fun y hy ↦ (hS.isLevelPiece.mem_space hy).1, hempty]
  obtain ⟨η, r, hP, hr, hrη, hWm, hWb, hWg, K', hK', -, hW⟩ := hS.exists_band
  obtain ⟨-, j, -, hj, hess, -, -, hgD, hmeet⟩ :=
    hS.exists_invariant_disc hinj hP hr hrη hWm hWb hWg hK' hW hq
  exact ⟨η, r, j, hP, hr, hrη, hWm, hWb, ⟨K', hK'.finite, hW⟩, hj, hess, hgD, hmeet⟩

end IsInvariantSurface

end SmithConjecture
