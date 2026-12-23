/-
Cells between two discs of a sphere system in a tetrahedron of a mesh.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.PositiveEnd
import Canon.Bridge.Proofs.KneserMilnor.Count.RisingCollar
import Canon.Bridge.Proofs.KneserMilnor.Count.Strips
import Canon.Bridge.Proofs.KneserMilnor.TetraFrame
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.SphereBand
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies

/-!
# Cells in the tetrahedra

In a tetrahedron a disc of a crossed sphere, the strips on its rim and the disc at their other
ends form a sphere.  One vector at each point raises the function and the coordinates of the
facets there, so the sphere is bicollared, and by Brown's theorem it bounds a ball, which is a
cell over the first disc.

* `KneserMilnor.exists_rim_homeomorph`.
* `KneserMilnor.exists_cylinder_extension`.
* `KneserMilnor.exists_cellOver_tetrahedron`.
-/

open Set Metric Filter Topology Geometry Bornology Function Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

/-- A disc with its rim, as a map of the plane. -/
theorem exists_disc_map {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] {A W : Set X}
    (e : closedBall (0 : ℂ) 1 ≃ₜ A) (he : ∀ z, (e z).1 ∈ W ↔ ‖z.1‖ = 1) :
    ∃ (d : ℂ → X) (p : X → ℂ), ContinuousOn d (closedBall 0 1) ∧ ContinuousOn p A ∧
      d '' closedBall 0 1 = A ∧ MapsTo p A (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, p (d z) = z) ∧ (∀ y ∈ A, d (p y) = y) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (d z ∈ W ↔ ‖z‖ = 1) := by
  classical
  let d : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (e ⟨z, hz⟩).1
    else Classical.arbitrary X
  let p : X → ℂ := fun y => if hy : y ∈ A then (e.symm ⟨y, hy⟩).1 else 0
  have hd : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), d z = (e ⟨z, hz⟩).1 := fun z hz => dif_pos hz
  have hp : ∀ y (hy : y ∈ A), p y = (e.symm ⟨y, hy⟩).1 := fun y hy => dif_pos hy
  refine ⟨d, p, ?_, ?_, ?_, fun y hy => hp y hy ▸ (e.symm _).2, fun z hz => ?_, fun y hy => ?_,
    fun z hz => hd z hz ▸ he ⟨z, hz⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun z => (hd z z.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => (hp y y.2).symm
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ⟨(e.symm ⟨y, hy⟩).1,
      (e.symm _).2, ?_⟩
    · show d z ∈ A
      exact hd z hz ▸ (e _).2
    · rw [hd _ (e.symm _).2]; simp
  · rw [hd z hz, hp _ (e _).2]; simp
  · rw [hp y hy, hd _ (e.symm _).2]; simp

/-- An injective map of the unit circle into itself extends to a homeomorphism of the plane which
keeps norms. -/
theorem exists_rim_homeomorph {k : ℂ → ℂ} (hk : ContinuousOn k (sphere 0 1))
    (hki : InjOn k (sphere 0 1)) (hkn : MapsTo k (sphere 0 1) (sphere 0 1)) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ ∀ z ∈ sphere (0 : ℂ) 1, R z = k z := by
  have hmem : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let toC : sphere (0 : ℂ) 1 → Circle := fun z =>
    ⟨z.1, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 z.2)⟩
  let g : Circle → Circle := fun u => toC ⟨k u, hkn (hmem u)⟩
  have hgc : Continuous g := (hk.comp_continuous continuous_subtype_val hmem).subtype_mk _
  have hgi : Injective g := fun u v h =>
    Subtype.ext (hki (hmem u) (hmem v) (congrArg Subtype.val h :))
  let κ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z => ⟨k z, hkn z.2⟩
  have hκc : Continuous κ := (hk.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _
  have hκb : Bijective κ := by
    refine ⟨fun z w h => Subtype.ext (hki z.2 w.2 (congrArg Subtype.val h :)), fun w => ?_⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle hgc hgi (toC w)
    exact ⟨⟨u, hmem u⟩, Subtype.ext (congrArg Subtype.val hu :)⟩
  let κh : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    hκc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb)
  exact ⟨radialHomeomorph κh, norm_radialHomeomorph κh, fun z hz =>
    (radialHomeomorph_coe κh ⟨z, hz⟩).trans rfl⟩

/-- A sphere map of the frontier of a convex body, whose image is the frontier of a ball, extends
to a map of the body onto the ball with the inside going onto the inside. -/
theorem exists_cylinder_extension {C B : Set E3} (hC : Convex ℝ C) (hCk : IsCompact C)
    (hne : (interior C).Nonempty) (χB : B ≃ₜ closedBall (0 : E3) 1)
    (hχB : ∀ x : B, ‖(χB x : E3)‖ = 1 ↔ (x : E3) ∈ frontier B) (hBc : IsClosed B) {q : E3 → E3}
    (hq : ContinuousOn q (frontier C)) (hqi : InjOn q (frontier C))
    (hqB : q '' frontier C = frontier B) :
    ∃ G : E3 → E3, ContinuousOn G C ∧ InjOn G C ∧ EqOn G q (frontier C) ∧
      G '' interior C = interior B ∧ MapsTo G C B := by
  classical
  obtain ⟨χ, hχ⟩ := exists_homeomorph_closedBall_of_convex hC hCk.isClosed hne hCk.isBounded
  let back : E3 → E3 := fun u => if hu : u ∈ closedBall (0 : E3) 1 then (χ.symm ⟨u, hu⟩).1 else 0
  let toB : E3 → E3 := fun x => if hx : x ∈ B then (χB ⟨x, hx⟩).1 else 0
  have hbackc : ContinuousOn back (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp χ.symm.continuous).congr fun u => ?_
    show _ = back u
    rw [show back u = _ from dif_pos u.2]
    rfl
  have htoBc : ContinuousOn toB B := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp χB.continuous).congr fun u => ?_
    show _ = toB u
    rw [show toB u = _ from dif_pos u.2]
    rfl
  have hback : ∀ u ∈ sphere (0 : E3) 1, back u ∈ frontier C := fun u hu => by
    have hu' := sphere_subset_closedBall hu
    have h := (hχ (χ.symm ⟨u, hu'⟩)).1 (by simpa using hu)
    rwa [show back u = _ from dif_pos hu']
  have hqmem : ∀ u ∈ sphere (0 : E3) 1, q (back u) ∈ B := fun u hu =>
    hBc.frontier_subset (hqB.subset (mem_image_of_mem q (hback u hu)))
  obtain ⟨e, hen, hee⟩ := DiscInBall.exists_homeomorph_of_injOn_sphere
    (f := fun u => toB (q (back u)))
    (htoBc.comp (hq.comp (hbackc.mono sphere_subset_closedBall) hback) hqmem)
    (fun u hu v hv h => by
      simp only [toB, dif_pos (hqmem u hu), dif_pos (hqmem v hv)] at h
      have h1 := congrArg Subtype.val (χB.injective (Subtype.ext h))
      have h2 : back u = back v := hqi (hback u hu) (hback v hv) h1
      simp only [back, dif_pos (sphere_subset_closedBall hu),
        dif_pos (sphere_subset_closedBall hv)] at h2
      simpa using congrArg Subtype.val (χ.symm.injective (Subtype.ext h2)))
    fun u hu => by
      have hu' : u ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 hu
      simp only [toB, dif_pos (hqmem u hu')]
      exact (hχB _).2 (hqB.subset (mem_image_of_mem q (hback u hu')))
  have hmem : ∀ x : C, e (χ x) ∈ closedBall (0 : E3) 1 := fun x => by
    rw [mem_closedBall_zero_iff, hen]; exact mem_closedBall_zero_iff.1 (χ x).2
  let G : E3 → E3 := fun x => if hx : x ∈ C then (χB.symm ⟨e (χ ⟨x, hx⟩), hmem _⟩).1 else 0
  have hG : ∀ x (hx : x ∈ C), G x = (χB.symm ⟨e (χ ⟨x, hx⟩), hmem _⟩).1 := fun x hx => dif_pos hx
  have hnorm : ∀ x (hx : x ∈ C), G x ∈ frontier B ↔ x ∈ frontier C := fun x hx => by
    rw [hG x hx, ← hχB, χB.apply_symm_apply, hen, hχ]
  have hint : ∀ {D : Set E3}, IsClosed D → ∀ x, x ∈ interior D ↔ x ∈ D ∧ x ∉ frontier D :=
    fun {D} hD x => by
      rw [hD.frontier_eq]
      exact ⟨fun h => ⟨interior_subset h, fun h' => h'.2 h⟩,
        fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩⟩
  refine ⟨G, ?_, ?_, fun x hx => ?_, ?_, fun x hx => hG x hx ▸ (χB.symm _).2⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (χB.symm.continuous.comp
      ((e.continuous.comp (continuous_subtype_val.comp χ.continuous)).subtype_mk hmem))).congr
        fun x => (hG x x.2).symm
  · intro x hx y hy h
    rw [hG x hx, hG y hy] at h
    exact congrArg Subtype.val (χ.injective (Subtype.ext (e.injective
      (congrArg Subtype.val (χB.symm.injective (Subtype.ext h)) :))))
  · have hxC := hCk.isClosed.frontier_subset hx
    have hu : ‖(χ ⟨x, hxC⟩ : E3)‖ = 1 := (hχ _).2 hx
    have hux : back (χ ⟨x, hxC⟩) = x :=
      (dif_pos (χ ⟨x, hxC⟩).2).trans (congrArg Subtype.val (χ.symm_apply_apply _))
    have hval : e (χ ⟨x, hxC⟩) = toB (q x) := by rw [hee _ hu, hux]
    have hqx : q x ∈ B := hBc.frontier_subset (hqB.subset (mem_image_of_mem q hx))
    rw [hG x hxC, show (⟨e (χ ⟨x, hxC⟩), hmem _⟩ : closedBall (0 : E3) 1) = χB ⟨q x, hqx⟩ from
      Subtype.ext (hval.trans (dif_pos hqx)), χB.symm_apply_apply]
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hxC, hxf⟩ := (hint hCk.isClosed x).1 hx
      exact (hint hBc _).2 ⟨hG x hxC ▸ (χB.symm _).2, fun h => hxf ((hnorm x hxC).1 h)⟩
    · obtain ⟨hyB, hyf⟩ := (hint hBc y).1 hy
      have hm : e.symm (χB ⟨y, hyB⟩) ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, ← hen, e.apply_symm_apply]
        exact mem_closedBall_zero_iff.1 (χB _).2
      set x := χ.symm ⟨_, hm⟩
      have hxy : G x = y := by rw [hG x x.2]; simp [x]
      exact ⟨x, (hint hCk.isClosed _).2 ⟨x.2, fun h => hyf (hxy ▸ (hnorm x x.2).2 h)⟩, hxy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ} {S : Set E}

/-- A sphere in a tetrahedron of a mesh made of zeros and of a band on the facets, on the positive
side near the zeros, is the frontier of a cell. -/
theorem exists_ball_in_tetrahedron (hp : IsPosition K φ h) {T : Finset E} (hT : T ∈ K.faces)
    (h4 : T.card = 4) {Cyl : Set E3} (hCylc : Convex ℝ Cyl) (hCylk : IsCompact Cyl)
    (hCylne : (interior Cyl).Nonempty) {μ : E3 → E} (hμc : ContinuousOn μ (frontier Cyl))
    (hμi : InjOn μ (frontier Cyl)) {D band : Set E} (hμimg : μ '' frontier Cyl = D ∪ band)
    (hDk : IsCompact D) (hbandk : IsCompact band)
    (hDZ : ∀ y ∈ D, h (φ y) = 0 ∧ y ∈ convexHull ℝ (T : Set E)) (hbandrim : band ⊆ faceRim T)
    (hnn : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, z ∈ band → 0 ≤ h (φ z)) :
    ∃ G : E3 → E, ContinuousOn G Cyl ∧ InjOn G Cyl ∧ EqOn G μ (frontier Cyl) ∧
      MapsTo G Cyl (convexHull ℝ (T : Set E)) ∧ (∀ p ∈ interior Cyl, G p ∉ faceRim T) ∧
      ∃ O, IsOpen O ∧ O ∩ convexHull ℝ (T : Set E) = G '' interior Cyl := by
  classical
  have hf := hp.isTransverseTo
  have hrim' : ∀ y, y ∈ faceRim T ↔ ∃ v ∈ T, y ∈ convexHull ℝ ((T : Set E) \ {v}) := fun y => by
    simp only [faceRim, mem_ofPred_eq, Finset.coe_erase]
  -- the tetrahedron in space
  obtain ⟨β, α, ψ, hfr⟩ := exists_tetraFrame hp.isMesh hT h4
  obtain ⟨H, hHs, hHeq, -, hHtr⟩ :=
    hfr.exists_contDiff hp.isMesh hp.isSphereSystem.contMDiff hp.isSphereSystem.regular
  have hHt := hHtr hf
  set Δ := convexHull ℝ (range β)
  have hΔk : IsCompact Δ := (finite_range β).isCompact_convexHull (𝕜 := ℝ)
  have hΔc : Convex ℝ Δ := convex_convexHull ℝ _
  have hαΔ : α '' Δ = convexHull ℝ (T : Set E) := hfr.image_convexHull
  set Q := invFunOn α Δ
  have hαc : Continuous α := hfr.isEmbedding.continuous
  have hαi : InjOn α Δ := hfr.injective.injOn
  have hQc : ContinuousOn Q (convexHull ℝ (T : Set E)) :=
    hαΔ ▸ continuousOn_invFunOn hΔk hαc.continuousOn hαi
  have hαQ : ∀ y ∈ convexHull ℝ (T : Set E), α (Q y) = y ∧ Q y ∈ Δ := fun y hy => by
    rw [← hαΔ] at hy
    exact ⟨invFunOn_eq hy, invFunOn_mem hy⟩
  have hQα : ∀ z ∈ Δ, Q (α z) = z := fun z hz =>
    hαi (hαQ _ (hαΔ ▸ mem_image_of_mem α hz)).2 hz (hαQ _ (hαΔ ▸ mem_image_of_mem α hz)).1
  have hHΔ : ∀ z ∈ Δ, H z = h (φ (α z)) := fun z hz => (hHeq.self_of_nhdsSet hz).trans
    (congrArg h (hfr.eqOn (hfr.subset_source hz)))
  have hsub : D ∪ band ⊆ convexHull ℝ (T : Set E) :=
    union_subset (fun y hy => (hDZ y hy).2) (hbandrim.trans faceRim_subset)
  have hμT : MapsTo μ (frontier Cyl) (convexHull ℝ (T : Set E)) := fun p hp' =>
    hsub (hμimg ▸ mem_image_of_mem μ hp')
  set Sg := (Q ∘ μ) '' frontier Cyl
  have hQμc : ContinuousOn (Q ∘ μ) (frontier Cyl) := hQc.comp hμc hμT
  have hQμi : InjOn (Q ∘ μ) (frontier Cyl) := fun p hp' p' hp'' e => hμi hp' hp''
    (by rw [← (hαQ _ (hμT hp')).1, ← (hαQ _ (hμT hp'')).1]; exact congrArg α e)
  have hSgimg : Sg = Q '' (D ∪ band) := by
    show (Q ∘ μ) '' frontier Cyl = _
    rw [image_comp, hμimg]
  -- the sphere
  obtain ⟨χ, hχ⟩ := exists_homeomorph_closedBall_of_convex hCylc hCylk.isClosed hCylne
    hCylk.isBounded
  have hχS : ∀ u : S2, (χ.symm ⟨u, sphere_subset_closedBall u.2⟩).1 ∈ frontier Cyl := fun u =>
    (hχ _).1 (by rw [χ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 u.2)
  let ι : S2 → Sg := fun u => ⟨_, mem_image_of_mem (Q ∘ μ) (hχS u)⟩
  have hιc : Continuous ι := Continuous.subtype_mk (hQμc.comp_continuous
    (continuous_subtype_val.comp (χ.symm.continuous.comp (by fun_prop))) hχS) _
  have hιb : Bijective ι := by
    refine ⟨fun u v e => ?_, fun y => ?_⟩
    · have h1 := hQμi (hχS u) (hχS v) (congrArg Subtype.val e :)
      exact Subtype.ext (congrArg Subtype.val (χ.symm.injective (Subtype.ext h1)) :)
    · obtain ⟨p, hp', hpy⟩ := y.2
      have hpC : p ∈ Cyl := hCylk.isClosed.frontier_subset hp'
      refine ⟨⟨χ ⟨p, hpC⟩, mem_sphere_zero_iff_norm.2 ((hχ _).2 hp')⟩, Subtype.ext ?_⟩
      simp only [ι, χ.symm_apply_apply, Subtype.coe_eta]
      exact hpy
  let ιh : S2 ≃ₜ Sg := hιc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι hιb)
  -- the pieces with their functions
  let Kp : Option (Fin 4) → Set E3 := fun k =>
    k.elim (Q '' D) fun i => Q '' band ∩ β.coord i ⁻¹' {0}
  let g : Option (Fin 4) → E3 → ℝ := fun k => k.elim H fun i => β.coord i
  have hcoordc : ∀ i, Continuous (β.coord i) := fun i =>
    (β.coord i).continuous_of_finiteDimensional
  have hKp : ∀ k, IsClosed (Kp k) := by
    rintro (_ | i)
    · exact (hDk.image_of_continuousOn (hQc.mono fun y hy => hsub (.inl hy))).isClosed
    · exact (hbandk.image_of_continuousOn
        (hQc.mono (hbandrim.trans faceRim_subset))).isClosed.inter
        (isClosed_singleton.preimage (hcoordc i))
  have hg : ∀ k, ContDiff ℝ 1 (g k) := by
    rintro (_ | i)
    · exact hHs.of_le (by exact_mod_cast le_top)
    · show ContDiff ℝ 1 (β.coord i : E3 → ℝ)
      rw [(β.coord i).decomp]
      exact (β.coord i).linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hcoordd : ∀ i y (v : E3), fderiv ℝ (β.coord i : E3 → ℝ) y v = (β.coord i).linear v := by
    intro i y v
    have : HasFDerivAt (β.coord i : E3 → ℝ) (β.coord i).linear.toContinuousLinearMap y := by
      rw [(β.coord i).decomp]
      exact (β.coord i).linear.toContinuousLinearMap.hasFDerivAt.add_const _
    rw [this.fderiv]; rfl
  have hΔnn : Δ = {y | ∀ i, 0 ≤ β.coord i y} := β.convexHull_eq_nonneg_coord
  have hQA : ∀ {z}, z ∈ Kp none → H z = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hHΔ _ (hαQ y (hsub (.inl hy))).2, (hαQ y (hsub (.inl hy))).1]
    exact (hDZ y hy).1
  have hfacet : ∀ y ∈ faceRim T, ∃ i, β.coord i (Q y) = 0 := fun y hy => by
    have hyT := faceRim_subset hy
    obtain ⟨z, hz, hzy⟩ := hfr.image_frontier.superset ((hrim' y).1 hy)
    have hzΔ : z ∈ Δ := hΔk.isClosed.frontier_subset hz
    rw [← hzy, hQα z hzΔ]
    by_contra! hne
    rw [hΔk.isClosed.frontier_eq, β.interior_convexHull] at hz
    exact hz.2 fun i => (hne i).symm.lt_of_le (hΔnn.subset hzΔ i)
  have hdir : ∀ y ∈ Sg, ∃ v, ∀ k, y ∈ Kp k → 0 < fderiv ℝ (g k) y v := by
    intro y hy
    have hyΔ : y ∈ Δ := by
      rw [hSgimg] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact (hαQ w (hsub hw)).2
    set cen := (Finset.univ : Finset (Fin 4)).centroid ℝ β
    have hcen : ∀ i, β.coord i y = 0 → (β.coord i).linear (cen - y) = 1 / 4 := fun i hi => by
      rw [← vsub_eq_sub, AffineMap.linearMap_vsub,
        β.coord_apply_centroid (Finset.mem_univ i), hi]
      simp
    by_cases hyn : y ∈ Kp none
    · have hH0 := hQA hyn
      set u : Finset E3 := (Finset.univ.filter fun i => 0 < β.coord i y).image β
      have hyu : y ∈ convexHull ℝ (u : Set E3) := by
        have hz : ∀ i, i ∉ Finset.univ.filter (fun i => 0 < β.coord i y) → β.coord i y = 0 :=
          fun i hi => le_antisymm (not_lt.1 fun h' => hi (by simp [h'])) (hΔnn.subset hyΔ i)
        have hsum : ∑ i ∈ Finset.univ.filter (fun i => 0 < β.coord i y), β.coord i y • β i = y := by
          rw [Finset.sum_filter_of_ne fun i _ hne => by
            by_contra hle
            exact hne (by rw [hz i (by simpa using hle), zero_smul])]
          exact β.linear_combination_coord_eq_self y
        rw [← hsum]
        refine (convex_convexHull ℝ _).sum_mem (fun i _ => hΔnn.subset hyΔ i) ?_ fun i hi =>
          subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem β hi))
        rw [Finset.sum_filter_of_ne fun i _ hne => by
          by_contra hle
          exact hne (hz i (by simpa using hle))]
        exact β.sum_coord_apply_eq_one y
      obtain ⟨v, hv, hvH⟩ := hHt u (by simp [u]) y hyu hH0
      have hkill : ∀ i, β.coord i y = 0 → (β.coord i).linear v = 0 := fun i hi => by
        have hm : (β.coord i).linear v ∈
            (vectorSpan ℝ (u : Set E3)).map (β.coord i).linear := Submodule.mem_map_of_mem hv
        rw [AffineMap.map_vectorSpan] at hm
        have hsub0 : (β.coord i : E3 → ℝ) '' (u : Set E3) ⊆ {0} := by
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
          refine β.coord_apply_ne fun e => ?_
          subst e
          exact (Finset.mem_filter.1 hj).2.ne' hi
        simpa [vectorSpan_singleton] using vectorSpan_mono ℝ hsub0 hm
      set c := (1 - fderiv ℝ H y (cen - y)) / fderiv ℝ H y v
      refine ⟨(cen - y) + c • v, fun k hk => ?_⟩
      rcases k with _ | i
      · show 0 < fderiv ℝ H y _
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvH]
        linarith
      · show 0 < fderiv ℝ (β.coord i : E3 → ℝ) y _
        rw [hcoordd, map_add, map_smul, hkill i hk.2, hcen i hk.2]
        norm_num
    · refine ⟨cen - y, fun k hk => ?_⟩
      rcases k with _ | i
      · exact absurd hk hyn
      · show 0 < fderiv ℝ (β.coord i : E3 → ℝ) y _
        rw [hcoordd, hcen i hk.2]
        norm_num
  have hzero : ∀ y ∈ Sg, ∀ᶠ z in 𝓝[Sg] y,
      (∀ k, y ∈ Kp k → 0 ≤ g k z) ∧ ∃ k, y ∈ Kp k ∧ g k z = 0 := by
    intro y hy
    have hev : ∀ᶠ z in 𝓝 y, ∀ k, z ∈ Kp k → y ∈ Kp k := eventually_all.2 fun k => by
      by_cases hk : y ∈ Kp k
      · exact Eventually.of_forall fun z _ => hk
      · filter_upwards [(hKp k).isOpen_compl.mem_nhds hk] with z hz h using absurd h hz
    have hev' : ∀ᶠ z in 𝓝 y, y ∈ Kp none → α z ∈ band → 0 ≤ h (φ (α z)) := by
      by_cases hyn : y ∈ Kp none
      · obtain ⟨w, hw, hwy⟩ := hyn
        have hαy : α y = w := by rw [← hwy]; exact (hαQ w (hsub (.inl hw))).1
        exact ((hαc.tendsto y).eventually (hαy.symm ▸ hnn w hw)).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z h => absurd h hyn
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev, hev'] with z hz hz' hzS
    rw [hSgimg] at hzS
    obtain ⟨w, hw, rfl⟩ := hzS
    obtain ⟨hαw, hwΔ⟩ := hαQ w (hsub hw)
    obtain ⟨k, hk, hk0⟩ : ∃ k, Q w ∈ Kp k ∧ g k (Q w) = 0 := by
      rcases hw with hw | hw
      · exact ⟨none, mem_image_of_mem Q hw, hQA (mem_image_of_mem Q hw)⟩
      · obtain ⟨i, hi⟩ := hfacet w (hbandrim hw)
        exact ⟨some i, ⟨mem_image_of_mem Q hw, hi⟩, hi⟩
    refine ⟨fun k' hk' => ?_, k, hz k hk, hk0⟩
    rcases k' with _ | i
    · rcases hw with hw | hw
      · exact (hQA (mem_image_of_mem Q hw)).ge
      · show 0 ≤ H (Q w)
        rw [hHΔ _ hwΔ]
        exact hz' hk' (hαw.symm ▸ hw)
    · exact hΔnn.subset hwΔ i
  obtain ⟨col, hcol, hcol0⟩ := exists_bicollar_of_rising ιh hKp hg hdir hzero
  obtain ⟨B, hBk, hBfr, hBi, -, hBcl, χB, hχB⟩ :=
    Canon.exists_ball_of_collar one_lt_rank_space hcol
  have hBS : frontier B = (Q ∘ μ) '' frontier Cyl := by
    rw [hBfr]
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨u, rfl⟩
      show col (u, _) ∈ Sg
      rw [hcol0 u]
      exact (ιh u).2
    · obtain ⟨u, hu⟩ := ιh.surjective ⟨y, hy⟩
      exact ⟨u, (hcol0 u).trans (congrArg Subtype.val hu)⟩
  have hBΔ : closure B ⊆ Δ := closure_subset_of_frontier_subset hBk.isBounded hΔc hΔk.isClosed (by
    rw [hBS]
    rintro _ ⟨p, hp', rfl⟩
    exact (hαQ _ (hμT hp')).2)
  have hBint : interior B ⊆ interior Δ := interior_mono (subset_closure.trans hBΔ)
  obtain ⟨G₀, hG₀c, hG₀i, hG₀q, hG₀o, hG₀B⟩ :=
    exists_cylinder_extension hCylc hCylk hCylne χB hχB hBk.isClosed hQμc hQμi hBS.symm
  have hG₀Δ : MapsTo G₀ Cyl Δ := fun p hp' => hBΔ (subset_closure (hG₀B hp'))
  have hαG : ∀ p ∈ frontier Cyl, α (G₀ p) = μ p := fun p hp' => by
    rw [hG₀q hp']; exact (hαQ _ (hμT hp')).1
  obtain ⟨O, hO, hOU⟩ := exists_isOpen_inter_image hΔk hαc.continuousOn hαi isOpen_interior
    (hBint.trans interior_subset)
  refine ⟨fun p => α (G₀ p), hαc.comp_continuousOn hG₀c,
    fun p hp' p' hp'' e => hG₀i hp' hp'' (hfr.injective e), hαG,
    fun p hp' => hαΔ ▸ mem_image_of_mem α (hG₀Δ hp'), fun p hp' h' => ?_, O, hO, ?_⟩
  · obtain ⟨z, hz, he⟩ := hfr.image_frontier.superset ((hrim' _).1 h')
    rw [hfr.injective he] at hz
    exact hz.2 (hBint (hG₀o ▸ mem_image_of_mem G₀ hp'))
  · rw [← hαΔ, hOU, ← hG₀o, image_image]

omit [DecidableEq E] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Beside its two end circles a product over a circle is on the positive side. -/
theorem eventually_nonneg_band (hp : IsPosition K φ h) {T : Finset E} (hT : T ∈ K.faces)
    {F : E × ℝ → E} {C A A' : Set E} (hCk : IsCompact C) (hCp : IsPreconnected C)
    (hCA : C ⊆ A) (hFband : ContinuousOn F (C ×ˢ Icc 0 1))
    (hFT : MapsTo F (C ×ˢ Icc 0 1) (convexHull ℝ (T : Set E)))
    (hF0 : ∀ w ∈ C, F (w, 0) = w) (hF1 : ∀ w ∈ C, F (w, 1) ∈ A')
    (hA : ∀ y ∈ A, h (φ y) = 0 ∧ y ∈ convexHull ℝ (T : Set E) ∧
      connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) y = A)
    (hA' : ∀ y ∈ A', h (φ y) = 0 ∧ y ∈ convexHull ℝ (T : Set E) ∧
      connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E)) y = A')
    (hbandA : ∀ w ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1,
      (F (w, τ) ∈ A → τ = 0) ∧ (F (w, τ) ∈ A' → τ = 1))
    {a : E} (haC : a ∈ C) (ha2 : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < h (φ (F (a, τ)))) :
    ∀ y ∈ A ∪ A', ∀ᶠ z in 𝓝 y, z ∈ F '' (C ×ˢ Icc 0 1) → 0 ≤ h (φ z) := by
  have hf := hp.isTransverseTo
  have hd := hp.isSmoothNear
  intro y hy
  have hGc : ContinuousOn (fun p => h (φ (F p))) (C ×ˢ Icc 0 1) :=
    (hp.continuousOn.mono (K.convexHull_subset_space hT)).comp hFband fun p hp' =>
      hFT hp'
  have hnear : ∀ e, e = (0 : ℝ) ∨ e = 1 → ∀ w ∈ C, ∀ᶠ p in 𝓝[C ×ˢ Icc 0 1] (w, e),
      h (φ (F p)) = 0 → p.2 = e := by
    intro e he w hw
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hw0 : F (w, e) ∈ {z | h (φ z) = 0} ∩ convexHull ℝ (T : Set E) := by
      rcases he with rfl | rfl
      · rw [hF0 w hw]; exact ⟨(hA w (hCA hw)).1, (hA w (hCA hw)).2.1⟩
      · exact ⟨(hA' _ (hF1 w hw)).1, (hA' _ (hF1 w hw)).2.1⟩
    filter_upwards [self_mem_nhdsWithin, (hFband (w, e) ⟨hw, heI⟩).eventually
      (hf.eventually_mem_connectedComponentIn hd hT hw0)] with p hp' hev h0
    have hmem := hev ⟨h0, hFT hp'⟩
    rcases he with rfl | rfl
    · refine (hbandA p.1 hp'.1 p.2 hp'.2).1 ?_
      rw [hF0 w hw] at hmem
      exact (hA w (hCA hw)).2.2.subset hmem
    · exact (hbandA p.1 hp'.1 p.2 hp'.2).2 ((hA' _ (hF1 w hw)).2.2.subset hmem)
  -- the start and the end
  have key : ∀ e, e = (0 : ℝ) ∨ e = 1 → ∀ y, (∀ w ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1,
      F (w, τ) = y → τ = e) → ∀ᶠ z in 𝓝 y, z ∈ F '' (C ×ˢ Icc 0 1) → 0 ≤ h (φ z) := by
    intro e he y hye
    let σ : ℝ → ℝ := fun τ => (1 - 2 * e) * τ + e
    have hσI : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
      rcases he with rfl | rfl <;> constructor <;> simp [σ] <;> linarith [hτ.1, hτ.2]
    have hσσ : ∀ τ, σ (σ τ) = τ := fun τ => by
      rcases he with rfl | rfl <;> simp only [σ] <;> ring
    have hσe : σ e = 0 := by rcases he with rfl | rfl <;> norm_num [σ]
    have hσ0 : σ 0 = e := by simp [σ]
    obtain ⟨η, hη, hpos⟩ := exists_pos_near_start hCk hCp
      (G := fun p => h (φ (F (p.1, σ p.2))))
      (hGc.comp (by fun_prop) fun p hp' => ⟨hp'.1, hσI _ hp'.2⟩)
      (fun w hw => by
        have ht : Tendsto (fun p : E × ℝ => (p.1, σ p.2)) (𝓝[C ×ˢ Icc 0 1] (w, 0))
            (𝓝[C ×ˢ Icc 0 1] (w, e)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun p hp' =>
            ⟨hp'.1, hσI _ hp'.2⟩⟩
          have hc : Continuous fun p : E × ℝ => (p.1, σ p.2) := by fun_prop
          have h1 := (hc.tendsto (w, (0 : ℝ))).mono_left
            (nhdsWithin_le_nhds (s := C ×ˢ Icc (0 : ℝ) 1))
          simpa [hσ0] using h1
        filter_upwards [ht.eventually (hnear e he w hw)] with p hp' h0
        rw [← hσσ p.2, hp' h0, hσe])
      haC (fun τ hτ => ha2 _ (by
        rcases he with rfl | rfl <;> constructor <;> simp [σ] <;> linarith [hτ.1, hτ.2]))
    have hfar : IsClosed (F '' (C ×ˢ (σ '' Icc η 1))) :=
      ((hCk.prod (isCompact_Icc.image (by fun_prop))).image_of_continuousOn
        (hFband.mono (Set.prod_mono subset_rfl (image_subset_iff.2 fun τ hτ =>
          hσI τ ⟨hη.1.le.trans hτ.1, hτ.2⟩)))).isClosed
    have hyfar : y ∉ F '' (C ×ˢ (σ '' Icc η 1)) := by
      rintro ⟨⟨w, -⟩, ⟨hw, τ, hτ, rfl⟩, hwy⟩
      have := hye w hw _ (hσI τ ⟨hη.1.le.trans hτ.1, hτ.2⟩) hwy
      have h2 := congrArg σ this
      rw [hσσ, hσe] at h2
      linarith [hτ.1, hη.1]
    filter_upwards [hfar.isOpen_compl.mem_nhds hyfar] with z hz hzb
    obtain ⟨⟨w, τ⟩, ⟨hw, hτ⟩, rfl⟩ := hzb
    have hστ := hσI τ hτ
    rcases hστ.1.eq_or_lt with h0 | h0
    · have hτe : τ = e := by rw [← hσσ τ, ← h0, hσ0]
      subst hτe
      rcases he with rfl | rfl
      · rw [hF0 w hw, (hA w (hCA hw)).1]
      · exact (hA' _ (hF1 w hw)).1.ge
    · have := hpos w hw (σ τ) ⟨h0, lt_of_not_ge fun hge => hz ⟨(w, τ),
        ⟨hw, σ τ, ⟨hge, hστ.2⟩, hσσ τ⟩, rfl⟩⟩
      simp only [hσσ] at this
      exact this.le
  rcases hy with hy | hy
  · exact key 0 (.inl rfl) y fun w hw τ hτ e => (hbandA w hw τ hτ).1 (e ▸ hy)
  · exact key 1 (.inr rfl) y fun w hw τ hτ e => (hbandA w hw τ hτ).2 (e ▸ hy)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The two discs and the band of a product over the rim of the first make a map of the frontier
of the cylinder. -/
theorem exists_frontier_map {A A' C : Set E} {F : E × ℝ → E} {d d' : ℂ → E} {pA pA' : E → ℂ}
    (R : ℂ ≃ₜ ℂ) (hRn : ∀ z, ‖R z‖ = ‖z‖) (hdc : ContinuousOn d (closedBall 0 1))
    (hd'c : ContinuousOn d' (closedBall 0 1)) (hdA : d '' closedBall 0 1 = A)
    (hd'A : d' '' closedBall 0 1 = A') (hpA : MapsTo pA A (closedBall 0 1))
    (hpA' : MapsTo pA' A' (closedBall 0 1)) (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, pA (d z) = z)
    (hpd' : ∀ z ∈ closedBall (0 : ℂ) 1, pA' (d' z) = z) (hdp : ∀ y ∈ A, d (pA y) = y)
    (hdp' : ∀ y ∈ A', d' (pA' y) = y) (hCA : C ⊆ A)
    (hdrim : ∀ z ∈ closedBall (0 : ℂ) 1, (d z ∈ C ↔ ‖z‖ = 1))
    (hFband : ContinuousOn F (C ×ˢ Icc 0 1)) (hFinj : InjOn F (C ×ˢ Icc 0 1))
    (hF0 : ∀ w ∈ C, F (w, 0) = w) (hRsphere : ∀ z ∈ sphere (0 : ℂ) 1, d' (R z) = F (d z, 1))
    (hAA' : Disjoint A A')
    (hbandA : ∀ w ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1,
      (F (w, τ) ∈ A → τ = 0) ∧ (F (w, τ) ∈ A' → τ = 1))
    {Cyl : Set E3} {L : E3 ≃L[ℝ] ℂ × ℝ}
    (hCyl : Cyl = L ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)) (hCylk : IsCompact Cyl)
    (hfrC : ∀ p, p ∈ frontier Cyl ↔ L p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ((L p).2 = 0 ∨ (L p).2 = 1 ∨ ‖(L p).1‖ = 1)) :
    ∃ μ : E3 → E, ContinuousOn μ (frontier Cyl) ∧ InjOn μ (frontier Cyl) ∧
      μ '' frontier Cyl = A ∪ A' ∪ F '' (C ×ˢ Icc 0 1) ∧
      ∀ p ∈ Cyl, ((L p).2 = 0 → μ p = d (L p).1) ∧ ((L p).2 = 1 → μ p = d' (R (L p).1)) ∧
        (‖(L p).1‖ = 1 → μ p = F (d (L p).1, (L p).2)) := by
  classical
  subst hCyl
  set Cyl : Set E3 := L ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hdC : ∀ {z}, z ∈ sphere (0 : ℂ) 1 → d z ∈ C := fun {z} hz =>
    (hdrim z (sphere_subset_closedBall hz)).2 (mem_sphere_zero_iff_norm.1 hz)
  have hRball : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hRn]; exact mem_closedBall_zero_iff.1 hz
  let μ : E3 → E := fun p => if (L p).2 = 0 then d (L p).1 else
    if (L p).2 = 1 then d' (R (L p).1) else F (d (L p).1, (L p).2)
  have hμeq : ∀ p ∈ Cyl, ((L p).2 = 0 → μ p = d (L p).1) ∧ ((L p).2 = 1 → μ p = d' (R (L p).1)) ∧
      (‖(L p).1‖ = 1 → μ p = F (d (L p).1, (L p).2)) := by
    intro p _
    refine ⟨fun e => if_pos e, fun e => by simp [μ, e], fun e => ?_⟩
    have hz : (L p).1 ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 e
    by_cases e0 : (L p).2 = 0
    · rw [show μ p = d (L p).1 from if_pos e0, e0, hF0 _ (hdC hz)]
    by_cases e1 : (L p).2 = 1
    · rw [show μ p = d' (R (L p).1) by simp [μ, e1], e1, hRsphere _ hz]
    · simp [μ, e0, e1]
  have hband : ∀ p ∈ Cyl, ‖(L p).1‖ = 1 → F (d (L p).1, (L p).2) ∈ F '' (C ×ˢ Icc 0 1) :=
    fun p hp' e => mem_image_of_mem F (mk_mem_prod (hdC (mem_sphere_zero_iff_norm.2 e)) hp'.2)
  set band := F '' (C ×ˢ Icc (0 : ℝ) 1)
  have hμimg : μ '' frontier Cyl = A ∪ A' ∪ band := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp', rfl⟩
      obtain ⟨hpC, e | e | e⟩ := (hfrC p).1 hp'
      · exact .inl (.inl ((hμeq p hpC).1 e ▸ hdA.subset (mem_image_of_mem d hpC.1)))
      · exact .inl (.inr ((hμeq p hpC).2.1 e ▸ hd'A.subset (mem_image_of_mem d' (hRball hpC.1))))
      · exact .inr ((hμeq p hpC).2.2 e ▸ hband p hpC e)
    · rintro y ((hy | hy) | ⟨⟨w, τ⟩, ⟨hw, hτ⟩, rfl⟩)
      · have hm : L (L.symm (pA y, 0)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := by
          rw [L.apply_symm_apply]; exact ⟨hpA hy, by simp⟩
        refine ⟨L.symm (pA y, 0), (hfrC _).2 ⟨hm, .inl (by simp)⟩, ?_⟩
        rw [(hμeq _ hm).1 (by simp), L.apply_symm_apply, hdp y hy]
      · have hm : L (L.symm (R.symm (pA' y), 1)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := by
          rw [L.apply_symm_apply]
          refine ⟨?_, by simp⟩
          rw [mem_closedBall_zero_iff, ← hRn, R.apply_symm_apply]
          exact mem_closedBall_zero_iff.1 (hpA' hy)
        refine ⟨_, (hfrC _).2 ⟨hm, .inr (.inl (by simp))⟩, ?_⟩
        rw [(hμeq _ hm).2.1 (by simp), L.apply_symm_apply, R.apply_symm_apply, hdp' y hy]
      · have hwn : ‖pA w‖ = 1 := (hdrim _ (hpA (hCA hw))).1 ((hdp w (hCA hw)).symm ▸ hw)
        have hm : L (L.symm (pA w, τ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := by
          rw [L.apply_symm_apply]; exact ⟨hpA (hCA hw), hτ⟩
        refine ⟨_, (hfrC _).2 ⟨hm, .inr (.inr (by simpa using hwn))⟩, ?_⟩
        rw [(hμeq _ hm).2.2 (by simpa using hwn), L.apply_symm_apply, hdp w (hCA hw)]
  have hμi : InjOn μ (frontier Cyl) := by
    intro p hp' p' hp'' he
    obtain ⟨hpC, -⟩ := (hfrC p).1 hp'
    obtain ⟨hpC', -⟩ := (hfrC p').1 hp''
    have hcase : ∀ q ∈ frontier Cyl,
        ((L q).2 = 0 ∧ μ q = d (L q).1 ∧ μ q ∈ A) ∨
        ((L q).2 = 1 ∧ μ q = d' (R (L q).1) ∧ μ q ∈ A') ∨
        ((L q).2 ∈ Ioo (0 : ℝ) 1 ∧ (L q).1 ∈ sphere (0 : ℂ) 1 ∧
          μ q = F (d (L q).1, (L q).2) ∧ μ q ∉ A ∧ μ q ∉ A') := by
      intro q hq
      obtain ⟨hqC, hcs⟩ := (hfrC q).1 hq
      by_cases e0 : (L q).2 = 0
      · exact .inl ⟨e0, (hμeq q hqC).1 e0,
          (hμeq q hqC).1 e0 ▸ hdA.subset (mem_image_of_mem d hqC.1)⟩
      by_cases e1 : (L q).2 = 1
      · exact .inr (.inl ⟨e1, (hμeq q hqC).2.1 e1,
          (hμeq q hqC).2.1 e1 ▸ hd'A.subset (mem_image_of_mem d' (hRball hqC.1))⟩)
      have hn : ‖(L q).1‖ = 1 := (hcs.resolve_left e0).resolve_left e1
      have hz : (L q).1 ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hn
      refine .inr (.inr ⟨⟨hqC.2.1.lt_of_ne' e0, hqC.2.2.lt_of_ne e1⟩, hz, (hμeq q hqC).2.2 hn,
        fun hm => e0 ?_, fun hm => e1 ?_⟩) <;> rw [(hμeq q hqC).2.2 hn] at hm
      exacts [(hbandA _ (hdC hz) _ hqC.2).1 hm, (hbandA _ (hdC hz) _ hqC.2).2 hm]
    have hAA' : ∀ y ∈ A, y ∉ A' := fun y hy => disjoint_left.1 hAA' hy
    suffices hL : L p = L p' from L.injective hL
    rcases hcase p hp' with ⟨e, v, m⟩ | ⟨e, v, m⟩ | ⟨e, hz, v, n, n'⟩ <;>
      rcases hcase p' hp'' with ⟨e', v', m'⟩ | ⟨e', v', m'⟩ | ⟨e', hz', v', k, k'⟩
    · refine Prod.ext ?_ (e.trans e'.symm)
      rw [← hpd _ hpC.1, ← hpd _ hpC'.1, ← v, ← v', he]
    · exact absurd (he ▸ m') (hAA' _ m)
    · exact absurd (he ▸ m) k
    · exact absurd (he ▸ m) (hAA' _ m')
    · refine Prod.ext ?_ (e.trans e'.symm)
      have h1 : R (L p).1 = R (L p').1 := by
        rw [← hpd' _ (hRball hpC.1), ← hpd' _ (hRball hpC'.1), ← v, ← v', he]
      exact R.injective h1
    · exact absurd (he ▸ m) k'
    · exact absurd (he.symm ▸ m') n
    · exact absurd (he.symm ▸ m') n'
    · rw [v, v'] at he
      have h1 := hFinj (x₁ := (d (L p).1, (L p).2))
        ⟨hdC hz, Ioo_subset_Icc_self e⟩ (x₂ := (d (L p').1, (L p').2))
        ⟨hdC hz', Ioo_subset_Icc_self e'⟩ he
      refine Prod.ext ?_ (congrArg Prod.snd h1 :)
      rw [← hpd _ hpC.1, ← hpd _ hpC'.1]
      exact congrArg pA (congrArg Prod.fst h1 :)
  have hμc : ContinuousOn μ (frontier Cyl) := by
    have hcl : ∀ (g : E3 → ℝ), Continuous g → ∀ v, IsClosed (Cyl ∩ g ⁻¹' {v}) := fun g hg v =>
      hCylk.isClosed.inter (isClosed_singleton.preimage hg)
    have hL2 : Continuous fun p : E3 => (L p).2 := continuous_snd.comp L.continuous
    have hL1 : Continuous fun p : E3 => ‖(L p).1‖ :=
      continuous_norm.comp (continuous_fst.comp L.continuous)
    refine ContinuousOn.mono (s := ((Cyl ∩ (fun p => (L p).2) ⁻¹' {0}) ∪
      (Cyl ∩ (fun p => (L p).2) ⁻¹' {1})) ∪ (Cyl ∩ (fun p => ‖(L p).1‖) ⁻¹' {1})) ?_
      fun p hp' => by
        obtain ⟨hpC, e | e | e⟩ := (hfrC p).1 hp'
        exacts [.inl (.inl ⟨hpC, e⟩), .inl (.inr ⟨hpC, e⟩), .inr ⟨hpC, e⟩]
    have hfst : ContinuousOn (fun p : E3 => (L p).1) Cyl :=
      (continuous_fst.comp L.continuous).continuousOn
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      (hcl _ hL2 _) (hcl _ hL2 _)) ?_ ((hcl _ hL2 _).union (hcl _ hL2 _)) (hcl _ hL1 _)
    · exact ((hdc.comp hfst fun p hp' => hp'.1).mono inter_subset_left).congr
        fun p hp' => (hμeq p hp'.1).1 hp'.2
    · exact (((hd'c.comp R.continuous.continuousOn hRball).comp hfst fun p hp' => hp'.1).mono
        inter_subset_left).congr fun p hp' => (hμeq p hp'.1).2.1 hp'.2
    · refine ContinuousOn.congr ?_ fun p hp' => (hμeq p hp'.1).2.2 hp'.2
      refine hFband.comp (((hdc.comp hfst fun p hp' => hp'.1).prodMk
        (continuous_snd.comp L.continuous).continuousOn).mono inter_subset_left) fun p hp' => ?_
      exact ⟨hdC (mem_sphere_zero_iff_norm.2 hp'.2), hp'.1.2⟩
  exact ⟨μ, hμc, hμi, hμimg, hμeq⟩

omit [FiniteDimensional ℝ E] in
/-- A map of the cylinder with the values of a product on the frontier gives a cell. -/
theorem exists_cellOver_of_map {T : Finset E} {f : E → ℝ} {A A' : Set E} {F : E × ℝ → E}
    {d d' : ℂ → E} {pA pA' : E → ℂ} (R : ℂ ≃ₜ ℂ) (hRn : ∀ z, ‖R z‖ = ‖z‖)
    (hdc : ContinuousOn d (closedBall 0 1)) (hpAc : ContinuousOn pA A)
    (hdA : d '' closedBall 0 1 = A) (hd'A : d' '' closedBall 0 1 = A')
    (hpA : MapsTo pA A (closedBall 0 1)) (hpA' : MapsTo pA' A' (closedBall 0 1))
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, pA (d z) = z) (hdp : ∀ y ∈ A, d (pA y) = y)
    (hdp' : ∀ y ∈ A', d' (pA' y) = y)
    (hdrim : ∀ z ∈ closedBall (0 : ℂ) 1, (d z ∈ faceRim T ↔ ‖z‖ = 1))
    (hd'rim : ∀ z ∈ closedBall (0 : ℂ) 1, (d' z ∈ faceRim T ↔ ‖z‖ = 1))
    (hA'Z : ∀ z ∈ A', f z = 0 ∧
      connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) z = A')
    (hA'S : Disjoint A' S) {a : E} (haC : a ∈ A ∩ faceRim T) {Cyl : Set E3}
    {L : E3 ≃L[ℝ] ℂ × ℝ} (hCyl : Cyl = L ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hCyli : interior Cyl = L ⁻¹' (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hfrC : ∀ p, p ∈ frontier Cyl ↔ L p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ((L p).2 = 0 ∨ (L p).2 = 1 ∨ ‖(L p).1‖ = 1)) {μ : E3 → E}
    (hμeq : ∀ p ∈ Cyl, ((L p).2 = 0 → μ p = d (L p).1) ∧ ((L p).2 = 1 → μ p = d' (R (L p).1)) ∧
      (‖(L p).1‖ = 1 → μ p = F (d (L p).1, (L p).2)))
    {G₁ : E3 → E} (hG₁c : ContinuousOn G₁ Cyl) (hG₁i : InjOn G₁ Cyl)
    (hG₁eq : EqOn G₁ μ (frontier Cyl)) (hG₁T : MapsTo G₁ Cyl (convexHull ℝ (T : Set E)))
    (hG₁int : ∀ p ∈ interior Cyl, G₁ p ∉ faceRim T) {O : Set E} (hO : IsOpen O)
    (hOU : O ∩ convexHull ℝ (T : Set E) = G₁ '' interior Cyl) :
    ∃ G, IsCellOver f S T A F G := by
  subst hCyl
  set Cyl : Set E3 := L ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hRball : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hRn]; exact mem_closedBall_zero_iff.1 hz
  let Φ : E × ℝ → E3 := fun q => L.symm (pA q.1, q.2)
  have hΦ : ∀ {y : E} {τ : ℝ}, y ∈ A → τ ∈ Icc (0 : ℝ) 1 → Φ (y, τ) ∈ Cyl := fun {y τ} hy hτ => by
    show L (L.symm (pA y, τ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
    rw [L.apply_symm_apply]
    exact ⟨hpA hy, hτ⟩
  have hΦL : ∀ y τ, L (Φ (y, τ)) = (pA y, τ) := fun y τ => L.apply_symm_apply _
  have hΦfr : ∀ {y : E} {τ : ℝ}, y ∈ A → τ ∈ Icc (0 : ℝ) 1 →
      (τ = 0 ∨ τ = 1 ∨ y ∈ faceRim T) → Φ (y, τ) ∈ frontier Cyl := fun {y τ} hy hτ hc => by
    refine (hfrC _).2 ⟨hΦ hy hτ, ?_⟩
    rw [hΦL]
    rcases hc with e | e | e
    exacts [.inl e, .inr (.inl e), .inr (.inr ((hdrim _ (hpA hy)).1 ((hdp y hy).symm ▸ e)))]
  have htop' : ∀ y ∈ A, G₁ (Φ (y, 1)) = d' (R (pA y)) := fun y hy => by
    rw [hG₁eq (hΦfr hy h01 (.inr (.inl rfl))),
      (hμeq _ (hΦ hy h01)).2.1 (by rw [hΦL]), hΦL]
  have htopA : ∀ y ∈ A, G₁ (Φ (y, 1)) ∈ A' := fun y hy =>
    htop' y hy ▸ hd'A.subset (mem_image_of_mem d' (hRball (hpA hy)))
  refine ⟨fun q => G₁ (Φ q), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨a, haC⟩, ?_⟩⟩
  · refine hG₁c.comp (L.symm.continuous.comp_continuousOn
      ((hpAc.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)) ?_
    exact fun q hq => hΦ hq.1 hq.2
  · intro q hq q' hq' he
    have h1 := hG₁i (hΦ hq.1 hq.2) (hΦ hq'.1 hq'.2) he
    have h2 : (pA q.1, q.2) = (pA q'.1, q'.2) := L.symm.injective h1
    refine Prod.ext ?_ (congrArg Prod.snd h2 :)
    rw [← hdp _ hq.1, ← hdp _ hq'.1]
    exact congrArg d (congrArg Prod.fst h2 :)
  · intro q hq
    exact hG₁T (hΦ hq.1 hq.2)
  · rintro y ⟨hy, hyr⟩ τ hτ
    show (G₁ (Φ (y, τ))) = _
    rw [hG₁eq (hΦfr hy hτ (.inr (.inr hyr))),
      (hμeq _ (hΦ hy hτ)).2.2 (by rw [hΦL]; exact (hdrim _ (hpA hy)).1 ((hdp y hy).symm ▸ hyr)),
      hΦL, hdp y hy]
  · rintro y ⟨hy, hyr⟩ τ hτ
    show (G₁ (Φ (y, τ))) ∉ _
    by_cases hτ' : τ ∈ Ioo (0 : ℝ) 1
    · refine hG₁int _ ?_
      rw [hCyli, mem_preimage, hΦL]
      refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hpA hy)).lt_of_ne fun e => hyr ?_),
        hτ'⟩
      rw [← hdp y hy]
      exact (hdrim _ (hpA hy)).2 e
    rcases (show τ = 0 ∨ τ = 1 by
      by_contra hne
      push Not at hne
      exact hτ' ⟨hτ.1.lt_of_ne' hne.1, hτ.2.lt_of_ne hne.2⟩) with rfl | rfl
    · rw [hG₁eq (hΦfr hy hτ (.inl rfl)), (hμeq _ (hΦ hy hτ)).1 (by rw [hΦL]), hΦL, hdp y hy]
      exact hyr
    · rw [htop' y hy, hd'rim _ (hRball (hpA hy)), hRn]
      intro e
      exact hyr ((hdp y hy) ▸ (hdrim _ (hpA hy)).2 e)
  · intro y hy
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    show (G₁ (Φ (y, 0))) = y
    rw [hG₁eq (hΦfr hy h0 (.inl rfl)), (hμeq _ (hΦ hy h0)).1 (by rw [hΦL]), hΦL, hdp y hy]
  · intro y hy
    have hm := htopA y hy
    refine ⟨(hA'Z _ hm).1, disjoint_left.1 hA'S hm, ?_⟩
    rw [(hA'Z _ hm).2]
    refine subset_antisymm (image_subset_iff.2 fun w hw => htopA w hw) fun z hz => ?_
    have hzb : R.symm (pA' z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← hRn, R.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 (hpA' hz)
    have hw : d (R.symm (pA' z)) ∈ A := hdA.subset (mem_image_of_mem d hzb)
    exact ⟨_, hw, by
      show (G₁ (Φ (_, 1))) = z
      rw [htop' _ hw, hpd _ hzb, R.apply_symm_apply, hdp' z hz]⟩
  · refine ⟨O, hO, hOU.trans ?_⟩
    ext z
    constructor
    · rintro ⟨p, hp', rfl⟩
      rw [hCyli] at hp'
      have hb : (L p).1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hp'.1
      have hA' : d (L p).1 ∈ A := hdA.subset (mem_image_of_mem d hb)
      refine ⟨(d (L p).1, (L p).2), ⟨⟨hA', fun hr => ?_⟩, hp'.2⟩, ?_⟩
      · exact (mem_ball_zero_iff.1 hp'.1).ne ((hdrim _ hb).1 hr)
      · show (G₁ (L.symm (pA (d (L p).1), (L p).2))) = _
        rw [hpd _ hb, Prod.mk.eta, L.symm_apply_apply]
    · rintro ⟨⟨y, τ⟩, ⟨⟨hy, hyr⟩, hτ⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [hCyli, mem_preimage, hΦL]
      refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hpA hy)).lt_of_ne fun e => hyr ?_),
        hτ⟩
      rw [← hdp y hy]
      exact (hdrim _ (hpA hy)).2 e
  · rw [show A \ faceRim T = d '' ball 0 1 from ?_]
    · exact (convex_ball (0 : ℂ) 1).isPreconnected.image d (hdc.mono ball_subset_closedBall)
    refine subset_antisymm (fun y hy => ⟨pA y, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hpA hy.1)).lt_of_ne fun e => hy.2 (by
        rw [← hdp y hy.1]; exact (hdrim _ (hpA hy.1)).2 e)), hdp y hy.1⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hdA.subset (mem_image_of_mem d (ball_subset_closedBall hz)), fun hr =>
      (mem_ball_zero_iff.1 hz).ne ((hdrim _ (ball_subset_closedBall hz)).1 hr)⟩
  · intro y hy
    have hsub' : d '' ball 0 1 ⊆ A \ faceRim T := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hdA.subset (mem_image_of_mem d (ball_subset_closedBall hz)), fun hr =>
        (mem_ball_zero_iff.1 hz).ne ((hdrim _ (ball_subset_closedBall hz)).1 hr)⟩
    have hcw := (hdc _ (hpA hy)).mono ball_subset_closedBall
    refine closure_mono hsub' ?_
    rw [← hdp y hy]
    exact hcw.mem_closure_image (by rw [closure_ball _ one_ne_zero]; exact hpA hy)

/-- Over a disc of a crossed sphere in a tetrahedron there is a cell. -/
theorem exists_cellOver_tetrahedron (hp : IsPosition K φ h)
    (hcomp : ∀ t ∈ K.faces, ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (t : Set E)) x ⊆ S)
    (hcross : ∀ t ∈ K.faces, t.card = 4 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      ∃ a ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (t : Set E)) x,
        IsCrossing K (h ∘ φ) a)
    {F : E × ℝ → E} (hF : IsProductOn K (h ∘ φ) S 3 F)
    {T : Finset E} (hT : T ∈ K.faces) (h4 : T.card = 4) {x : E}
    (hx : x ∈ S ∩ convexHull ℝ (T : Set E)) :
    ∃ G, IsCellOver (h ∘ φ) S T
      (connectedComponentIn ({z | (h ∘ φ) z = 0} ∩ convexHull ℝ (T : Set E)) x) F G := by
  classical
  have hf := hp.isTransverseTo
  have hd := hp.isSmoothNear
  set Z : Set E := {z | (h ∘ φ) z = 0} ∩ convexHull ℝ (T : Set E)
  set A := connectedComponentIn Z x
  obtain ⟨a, haA, hac⟩ := hcross T hT h4 x hx
  have hAS : A ⊆ S := hcomp T hT x hx
  have hAZ : A ⊆ Z := connectedComponentIn_subset _ _
  have haS : a ∈ S := hAS haA
  -- the crossing is on the rim
  obtain ⟨-, t₂, ht₂, h2, hat₂⟩ := id hac
  have ht₂T := edge_subset hf ht₂ h2 hT hac.1 hat₂ (hAZ haA).2
  have harim : a ∈ faceRim T := by
    obtain ⟨v, hvT, hvt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show t₂.card < T.card by omega)
    exact ⟨v, hvT, convexHull_mono (Finset.coe_subset.2 fun y hy =>
      Finset.mem_erase.2 ⟨fun (e : y = v) => hvt (e ▸ hy), ht₂T hy⟩) hat₂⟩
  have hrimsk : ∀ {y}, y ∈ convexHull ℝ (T : Set E) → (y ∈ skeleton K 3 ↔ y ∈ faceRim T) :=
    fun {y} hy => mem_skeleton_iff hT h4 (by norm_num) hy
  have hrim' : ∀ y, y ∈ faceRim T ↔ ∃ v ∈ T, y ∈ convexHull ℝ ((T : Set E) \ {v}) := fun y => by
    simp only [faceRim, mem_ofPred_eq, Finset.coe_erase]
  have hFrim : ∀ y ∈ S ∩ faceRim T, ∀ τ ∈ Icc (0 : ℝ) 1, F (y, τ) ∈ faceRim T := by
    rintro y ⟨hyS, v, hv, hyv⟩ τ hτ
    have hc : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
    exact ⟨v, hv, hF.mem_face _ (K.down_closed hT (T.erase_subset v)
      (Finset.card_pos.1 (by omega))) hc.le y ⟨hyS, hyv⟩ τ hτ⟩
  have hAsk : ∀ y ∈ A ∩ faceRim T, y ∈ S ∩ skeleton K 3 := fun y hy =>
    ⟨hAS hy.1, (hrimsk (hAZ hy.1).2).2 hy.2⟩
  have hA : A = connectedComponentIn Z a := connectedComponentIn_eq haA
  obtain ⟨e₀, he₀⟩ := hp.hasDiscRims T hT h4 a (hAZ haA) ((hrim' a).1 harim)
  obtain ⟨d, pA, hdc, hpAc, hdA, hpA, hpd, hdp, hdrim⟩ := exists_disc_map
    (e₀.trans (Homeomorph.setCongr hA.symm)) (W := faceRim T)
    fun z => by rw [hrim']; exact he₀ z
  set C := A ∩ faceRim T
  have hCd : C = d '' sphere 0 1 := by
    refine subset_antisymm (fun y hy => ⟨pA y, mem_sphere_zero_iff_norm.2
      ((hdrim _ (hpA hy.1)).1 ((hdp y hy.1).symm ▸ hy.2)), hdp y hy.1⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hdA.subset (mem_image_of_mem d (sphere_subset_closedBall hz)),
      (hdrim z (sphere_subset_closedBall hz)).2 (mem_sphere_zero_iff_norm.1 hz)⟩
  have hCk : IsCompact C :=
    hCd ▸ (isCompact_sphere _ _).image_of_continuousOn (hdc.mono sphere_subset_closedBall)
  have hCp : IsPreconnected C := hCd ▸ (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) (0 : ℂ)
      zero_le_one).isPreconnected.image d (hdc.mono sphere_subset_closedBall)
  have hFC : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ContinuousOn (fun y => F (y, τ)) C := fun {τ} hτ =>
    hF.continuousOn.comp (by fun_prop) fun y hy => mk_mem_prod (hAsk y hy) hτ
  -- the disc at the other ends
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set b := F (a, 1)
  have haC : a ∈ C := ⟨haA, harim⟩
  have hbrim : b ∈ faceRim T := hFrim a ⟨haS, harim⟩ 1 h01
  have hbZ : b ∈ Z := ⟨(hF.apply_one a (hAsk a haC)).1, faceRim_subset hbrim⟩
  set A' := connectedComponentIn Z b
  have hA'Z : A' ⊆ Z := connectedComponentIn_subset _ _
  have hA'S : Disjoint A' S := disjoint_left.2 fun z hz hzS =>
    (hF.apply_one a (hAsk a haC)).2 (hcomp T hT z ⟨hzS, (hA'Z hz).2⟩
      ((connectedComponentIn_eq hz).le (mem_connectedComponentIn hbZ)))
  obtain ⟨e₁, he₁⟩ := hp.hasDiscRims T hT h4 b hbZ ((hrim' b).1 hbrim)
  obtain ⟨d', pA', hd'c, hpA'c, hd'A, hpA', hpd', hdp', hd'rim⟩ :=
    exists_disc_map (A := A') e₁ (W := faceRim T) fun z => by rw [hrim']; exact he₁ z
  have htop : ∀ y ∈ C, F (y, 1) ∈ A' ∩ faceRim T := fun y hy => by
    refine ⟨?_, hFrim y ⟨hAS hy.1, hy.2⟩ 1 h01⟩
    refine (hCp.image _ (hFC h01)).subset_connectedComponentIn
      (mem_image_of_mem _ haC) ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hF.apply_one w (hAsk w hw)).1, faceRim_subset (hFrim w ⟨hAS hw.1, hw.2⟩ 1 h01)⟩
  have hdC : ∀ {z}, z ∈ sphere (0 : ℂ) 1 → d z ∈ C := fun {z} hz => hCd ▸ mem_image_of_mem d hz
  have hF1i : InjOn (fun y => F (y, (1 : ℝ))) C := fun y hy w hw e => congrArg Prod.fst
    (hF.injOn (x₁ := (y, 1)) ⟨hAsk y hy, h01⟩ (x₂ := (w, 1)) ⟨hAsk w hw, h01⟩ e)
  obtain ⟨R, hRn, hRk⟩ := exists_rim_homeomorph (k := fun z => pA' (F (d z, 1)))
    (hpA'c.comp ((hFC h01).comp (hdc.mono sphere_subset_closedBall) fun z hz => hdC hz)
      fun z hz => (htop _ (hdC hz)).1)
    (fun z hz w hw e => by
      have h1 : F (d z, 1) = F (d w, 1) := by
        rw [← hdp' _ (htop _ (hdC hz)).1, ← hdp' _ (htop _ (hdC hw)).1]; exact congrArg d' e
      rw [← hpd z (sphere_subset_closedBall hz), ← hpd w (sphere_subset_closedBall hw),
        hF1i (hdC hz) (hdC hw) h1])
    fun z hz => by
      have hm := htop _ (hdC hz)
      exact mem_sphere_zero_iff_norm.2 ((hd'rim _ (hpA' hm.1)).1 ((hdp' _ hm.1).symm ▸ hm.2))
  have hRball : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hRn]; exact mem_closedBall_zero_iff.1 hz
  have hRsphere : ∀ z ∈ sphere (0 : ℂ) 1, d' (R z) = F (d z, 1) := fun z hz => by
    rw [hRk z hz]; exact hdp' _ (htop _ (hdC hz)).1
  -- the cylinder and the map of its frontier
  let L : E3 ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  set Cyl : Set E3 := L ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hbox : Convex ℝ (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (convex_closedBall _ _).prod (convex_Icc _ _)
  have hCylc : Convex ℝ Cyl := hbox.linear_preimage L.toLinearEquiv.toLinearMap
  have hCylk : IsCompact Cyl :=
    L.toHomeomorph.isCompact_preimage.2 ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hCyli : interior Cyl = L ⁻¹' (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [show Cyl = L.toHomeomorph ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) from rfl,
      ← L.toHomeomorph.preimage_interior, interior_prod_eq, interior_closedBall _ one_ne_zero,
      interior_Icc]
    rfl
  have hCylne : (interior Cyl).Nonempty :=
    ⟨L.symm ((0 : ℂ), (1 / 2 : ℝ)), by rw [hCyli, mem_preimage, L.apply_symm_apply]; norm_num⟩
  have hfrC : ∀ p, p ∈ frontier Cyl ↔ L p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ((L p).2 = 0 ∨ (L p).2 = 1 ∨ ‖(L p).1‖ = 1) := fun p => by
    rw [hCylk.isClosed.frontier_eq, Set.mem_sdiff, hCyli]
    refine and_congr_right fun hp' => ?_
    simp only [Cyl, mem_preimage, mem_prod, mem_closedBall_zero_iff, mem_Icc] at hp'
    simp only [mem_preimage, mem_prod, mem_ball_zero_iff, mem_Ioo]
    constructor
    · intro hn
      by_contra! hne
      exact hn ⟨hp'.1.lt_of_ne hne.2.2, hp'.2.1.lt_of_ne' hne.1, hp'.2.2.lt_of_ne hne.2.1⟩
    · rintro (e | e | e) ⟨h1, h2, h3⟩ <;> linarith
  set band := F '' (C ×ˢ Icc (0 : ℝ) 1)
  have hFband : ContinuousOn F (C ×ˢ Icc (0 : ℝ) 1) :=
    hF.continuousOn.mono (Set.prod_mono (fun y hy => hAsk y hy) subset_rfl)
  have hbandk : IsCompact band := (hCk.prod isCompact_Icc).image_of_continuousOn hFband
  have hbandrim : band ⊆ faceRim T := by
    rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    exact hFrim y ⟨hAS hy.1, hy.2⟩ τ hτ
  -- a band point on a disc is at its end
  have hbandA : ∀ w ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1,
      (F (w, τ) ∈ A → τ = 0) ∧ (F (w, τ) ∈ A' → τ = 1) := by
    intro w hw τ hτ
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hmC : F (w, τ) ∈ C := ⟨hm, hFrim w ⟨hAS hw.1, hw.2⟩ τ hτ⟩
      have h0 : F (F (w, τ), 0) = F (w, τ) := hF.apply_zero _ (hAsk _ hmC)
      exact congrArg Prod.snd (hF.injOn (x₁ := (w, τ)) ⟨hAsk w hw, hτ⟩
        (x₂ := (F (w, τ), 0)) ⟨hAsk _ hmC, by simp⟩ h0.symm)
    · have hn : pA' (F (w, τ)) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
        ((hd'rim _ (hpA' hm)).1 ((hdp' _ hm).symm ▸ hFrim w ⟨hAS hw.1, hw.2⟩ τ hτ))
      have hz : R.symm (pA' (F (w, τ))) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, ← hRn, R.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 hn
      have h1 := hRsphere _ hz
      rw [R.apply_symm_apply, hdp' _ hm] at h1
      exact congrArg Prod.snd (hF.injOn (x₁ := (w, τ)) ⟨hAsk w hw, hτ⟩
        (x₂ := (d (R.symm (pA' (F (w, τ)))), 1)) ⟨hAsk _ (hdC hz), h01⟩ h1)
  obtain ⟨μ, hμc, hμi, hμimg, hμeq⟩ := exists_frontier_map (C := C) (F := F) R hRn hdc hd'c hdA hd'A
    hpA hpA' hpd hpd' hdp hdp' inter_subset_left
    (fun z hz => ⟨fun hm => (hdrim z hz).1 hm.2, fun e =>
      ⟨hdA.subset (mem_image_of_mem d hz), (hdrim z hz).2 e⟩⟩)
    hFband (hF.injOn.mono (Set.prod_mono (fun y hy => hAsk y hy) subset_rfl))
    (fun w hw => hF.apply_zero w (hAsk w hw)) hRsphere
    (disjoint_left.2 fun y hy hy' => disjoint_left.1 hA'S hy' (hAS hy)) hbandA rfl hCylk hfrC
  have hAA'Z : ∀ y ∈ A ∪ A', h (φ y) = 0 ∧ y ∈ convexHull ℝ (T : Set E) := fun y hy =>
    hy.elim (fun hy => hAZ hy) fun hy => hA'Z hy
  obtain ⟨G₁, hG₁c, hG₁i, hG₁eq, hG₁T, hG₁int, O, hO, hOU⟩ := exists_ball_in_tetrahedron hp hT h4
    hCylc hCylk hCylne hμc hμi hμimg
    ((hdA ▸ (isCompact_closedBall _ _).image_of_continuousOn hdc).union
      (hd'A ▸ (isCompact_closedBall _ _).image_of_continuousOn hd'c))
    hbandk hAA'Z hbandrim
    (eventually_nonneg_band hp hT hCk hCp inter_subset_left hFband
      (fun p hp' => faceRim_subset (hbandrim (mem_image_of_mem F hp')))
      (fun w hw => hF.apply_zero w (hAsk w hw)) (fun w hw => (htop w hw).1)
      (fun y hy => ⟨(hAZ hy).1, (hAZ hy).2, (connectedComponentIn_eq hy).symm⟩)
      (fun y hy => ⟨(hA'Z hy).1, (hA'Z hy).2, (connectedComponentIn_eq hy).symm⟩)
      hbandA haC (hF.pos a ⟨haS, t₂, ht₂, h2.le, hat₂⟩))
  exact exists_cellOver_of_map R hRn hdc hpAc hdA hd'A hpA hpA' hpd hdp hdp' hdrim hd'rim
    (fun z hz => ⟨(hA'Z hz).1, (connectedComponentIn_eq hz).symm⟩) hA'S haC rfl hCyli hfrC hμeq
    hG₁c hG₁i hG₁eq hG₁T hG₁int hO hOU

end KneserMilnor
