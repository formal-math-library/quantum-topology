/-
Surgery along given solid tori: transport along the sphere and uniqueness relative to a compact
part of the exterior.
-/
import Canon.WRT.Pair
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Surgery along given solid tori

The relation `WRT.IsSurgeryOnTori` at the solid tori of a tube is the Dehn surgery with
coefficients `0/1` along the tube together with smoothness and orientation of the exterior map. It
is carried along a diffeomorphism of the sphere that carries one tube onto another, it holds for
the gluings of the other part of the library, and two results of surgery along the same tori are related by an
orientation-preserving diffeomorphism that respects the exterior maps on a given compact set off
the tori.

## Main results

* `WRT.IsSurgeryOnTori.of_isDehnSurgeryVia`, `WRT.IsSurgeryOnTori.exists_isDehnSurgeryVia`
* `WRT.IsSurgeryOnTori.of_diffeomorph`
* `Canon.Link.IsSurgeryGluing.isSurgeryOnTori`
* `WRT.IsSurgeryOnTori.exists_diffeomorph_eqOn`
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace WRT

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
      {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

open Kirby in
/-- A Dehn surgery with coefficients `0/1` along a tube, smooth and oriented on the exterior, is a
surgery on the solid tori of the tube. -/
theorem IsSurgeryOnTori.of_isDehnSurgeryVia {T : Knot.Tube L}
    {γ : Fin n → closedBall (0 : ℂ) 1 × Circle → M}
    (h : Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => g x) γ)
    (hsm : ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ)
    (hor : ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) :
    IsSurgeryOnTori (fun i => T i) M o g := by
  obtain ⟨φ, hφ⟩ := Trace.exists_homeomorph_boundary_tube T h
  exact ⟨φ, fun x hx => hφ ⟨x, hx⟩, hsm, hor⟩

open Kirby in
/-- A surgery on the solid tori of a tube is a Dehn surgery with coefficients `0/1` along it. -/
theorem IsSurgeryOnTori.exists_isDehnSurgeryVia {T : Knot.Tube L}
    (h : IsSurgeryOnTori (fun i => T i) M o g) :
    ∃ γ, Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => g x) γ := by
  obtain ⟨e, hg, -, -⟩ := h
  obtain ⟨c, hc, hfill⟩ := Trace.isDehnSurgeryVia_boundary_tube T
  have h1 := hfill.of_homeomorph_right e.symm
  have hj : (fun x : T.exterior => g x) = e.symm ∘ fun x : T.exterior =>
      Trace.boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))
        (Sum.inl ⟨x.1, (Trace.exterior_tube_arg T).superset x.2⟩) :=
    funext fun x => e.eq_symm_apply.2 (Subtype.ext (hg x.1 x.2))
  rw [← hj] at h1
  exact ⟨_, c, hc, h1⟩

/-- A diffeomorphism of the sphere that preserves orientation and carries the solid tori of a tube
`T` onto those of a tube `T'`, as parametrised up to reflections of the discs, carries a surgery
on the tori of `T` to one on the tori of `T'`. -/
theorem IsSurgeryOnTori.of_diffeomorph {T : Knot.Tube L} {T' : Knot.Tube L'}
    (h : IsSurgeryOnTori (fun i => T i) M o g)
    (Θ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ)
    (hΘ : ∀ i, ∃ b, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Θ (T i (t, w)) = T' i (Knot.Tube.discConjIf b (t, w))) :
    IsSurgeryOnTori (fun i => T' i) M o (g ∘ Θ.symm) := by
  obtain ⟨γ, hγ⟩ := h.exists_isDehnSurgeryVia
  obtain ⟨-, -, hsm, hor⟩ := h
  choose b hb using hΘ
  have himage : ∀ i (S : Set ℂ), S ⊆ closedBall 0 1 →
      (∀ w w' : ℂ, ‖w‖ = ‖w'‖ → w ∈ S → w' ∈ S) →
      ∀ y, Θ.symm y ∈ T i '' (univ ×ˢ S) ↔ y ∈ T' i '' (univ ×ˢ S) := by
    intro i S hS hS' y
    rw [← T'.conjOn_image b i hS']
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hy⟩
      refine ⟨(t, w), ⟨mem_univ _, hw⟩, ?_⟩
      rw [Knot.Tube.conjOn_apply, ← hb i t w (mem_closedBall_zero_iff.1 (hS hw)), hy,
        Θ.apply_symm_apply]
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(t, w), ⟨mem_univ _, hw⟩, ?_⟩
      rw [Knot.Tube.conjOn_apply, ← hb i t w (mem_closedBall_zero_iff.1 (hS hw)),
        Θ.symm_apply_apply]
  have hopen : ∀ y, Θ.symm y ∈ T.openTube ↔ y ∈ T'.openTube := fun y => by
    simp only [Knot.Tube.openTube, mem_iUnion]
    refine exists_congr fun i => himage i _ ball_subset_closedBall (fun w w' hw hw1 => ?_) y
    rw [mem_ball_zero_iff] at hw1 ⊢
    rwa [← hw]
  have hclosed : ∀ y, Θ.symm y ∈ T.closedTube ↔ y ∈ T'.closedTube := fun y => by
    simp only [Knot.Tube.closedTube, mem_iUnion]
    refine exists_congr fun i => himage i _ Subset.rfl (fun w w' hw hw1 => ?_) y
    rw [mem_closedBall_zero_iff] at hw1 ⊢
    rwa [← hw]
  have htorus : ∀ i y, Θ.symm y ∈ T.boundaryTorus i ↔ y ∈ T'.boundaryTorus i := fun i y =>
    himage i _ sphere_subset_closedBall (fun w w' hw hw1 => by
        rw [mem_sphere_zero_iff_norm] at hw1 ⊢
        rwa [← hw]) y
  have hcurve : ∀ i u, Manifold3.tubeCurve T i ((fun _ => 0 : Fin n → ℤ) i)
      ((fun _ => 1 : Fin n → ℤ) i) u =
      Θ.symm (Manifold3.tubeCurve T' i ((fun _ => 0 : Fin n → ℤ) i)
        ((fun _ => 1 : Fin n → ℤ) i) u) := by
    intro i u
    simp only [Manifold3.tubeCurve, zpow_zero, Circle.coe_one]
    have h1 := T'.conjOn_apply_one b
    simp only [Knot.Tube.conjOn_apply] at h1
    rw [← h1, ← hb _ _ _ (by simp), Θ.symm_apply_apply]
  refine .of_isDehnSurgeryVia (g := g ∘ Θ.symm)
    (hγ.comp_ambient_homeomorph Θ.symm.toHomeomorph hopen htorus hcurve)
    (hsm.comp Θ.symm.contMDiff.contMDiffOn fun y hy hm => hy ((hclosed y).1 hm)) fun y hy => ?_
  exact Manifold.Orientation.PreservesAt.comp (hor _ fun hm => hy ((hclosed y).1 hm))
    (hΘo.diffeomorph_symm y)
    ((hsm.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds
      fun hm => hy ((hclosed y).1 hm))).mdifferentiableAt (by simp))
    (Θ.symm.mdifferentiable (by simp) y)

section Unique

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {o' : Manifold.Orientation (𝓡 3) N} {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}

/-- Two results of surgery on the solid tori of one tube are related by an orientation-preserving
diffeomorphism that respects the exterior maps on a given compact set off the closed tori. -/
theorem IsSurgeryOnTori.exists_diffeomorph_eqOn {T : Knot.Tube L}
    (h : IsSurgeryOnTori (fun i => T i) M o g) (h' : IsSurgeryOnTori (fun i => T i) N o' g')
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsCompact C)
    (hCT : Disjoint C T.closedTube) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o' Φ ∧ ∀ x ∈ C, Φ (g x) = g' x := by
  have : ConnectedSpace M := by
    obtain ⟨e, -⟩ := h
    have : ConnectedSpace (Kirby.Trace.surgeredSphere (attachingMaps fun i => T i)) :=
      Kirby.Trace.connectedSpace_boundary_attachingMap T
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨e, he, hsm, hor⟩ := h
  obtain ⟨e', he', hsm', hor'⟩ := h'
  let F : M ≃ₜ N := e.trans e'.symm
  have hopen : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
  have hF : ∀ x, x ∉ T.closedTube → F (g x) = g' x := fun x hx => by
    have hx' : x ∉ T.openTube := fun hm => hx (by rw [T.closedTube_eq]; exact Or.inl hm)
    exact e'.symm_apply_eq.2 (Subtype.ext ((he x hx').trans (he' x hx').symm))
  have hbij : ∀ {X : Type _} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      [IsManifold (𝓡 3) 1 X] {oX : Manifold.Orientation (𝓡 3) X}
      {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (Manifold.sphereOrientation 3).PreservesAt oX f x →
        Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun hx => by
    obtain ⟨D, hD, -⟩ := hx
    convert D.bijective using 1
    exact funext fun v => (hD v).symm
  -- at the exterior points the homeomorphism is a local diffeomorphism preserving orientation
  have key : ∀ x, x ∉ T.closedTube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (g x) ∧
      o.PreservesAt o' F (g x) := fun x hx => by
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x :=
      Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (hopen.mem_nhds hx) hsm (hbij (hor x hx))
    have hl' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g' x :=
      Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (hopen.mem_nhds hx) hsm' (hbij (hor' x hx))
    have hev : F ∘ g =ᶠ[𝓝 x] g' := Filter.eventually_of_mem (hopen.mem_nhds hx) hF
    have hFl := hl.of_comp_right (hl'.congr_of_eventuallyEq hev)
    exact ⟨hFl, Manifold.Orientation.PreservesAt.of_comp_right (hor x hx)
      ((hor' x hx).congr_of_eventuallyEq hev.symm) (hFl.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ T.closedTube :=
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    T.exists_notMem_closedTube
  obtain ⟨K, hK, hKT, hKc⟩ := local_compact_nhds (hopen.mem_nhds hx₀)
  -- a compact part of the exterior on which the diffeomorphism is to agree
  let P : Set M := g '' (C ∪ K)
  have hCK : C ∪ K ⊆ T.closedTubeᶜ :=
    union_subset (fun x hx => disjoint_left.1 hCT hx) hKT
  have hP : IsClosed P := ((hC.union hKc).image_of_continuousOn
    (hsm.continuousOn.mono hCK)).isClosed
  obtain ⟨Φ, hΦ⟩ := Canon.Smoothing.exists_diffeomorph_eqOn F hP (by
    rintro _ ⟨x, hx, rfl⟩
    exact (key x (hCK hx)).1)
  have hKn : g '' K ∈ 𝓝 (g x₀) := by
    obtain ⟨φ, hxφ, hφ⟩ := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      (I := 𝓡 3) (J := 𝓡 3) BoundarylessManifold.isInteriorPoint (hopen.mem_nhds hx₀) hsm
      (hbij (hor x₀ hx₀))
    have h1 : φ.toOpenPartialHomeomorph '' (K ∩ φ.source) ∈
        𝓝 (φ.toOpenPartialHomeomorph x₀) := by
      rw [← φ.toOpenPartialHomeomorph.map_nhds_eq hxφ]
      exact Filter.image_mem_map (Filter.inter_mem hK (φ.open_source.mem_nhds hxφ))
    rw [show φ.toOpenPartialHomeomorph x₀ = g x₀ from (hφ hxφ).symm] at h1
    refine Filter.mem_of_superset h1 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, hφ hz.2⟩
  refine ⟨Φ, fun y => ?_, fun x hx => (hΦ ⟨x, .inl hx, rfl⟩).trans
    (hF x (disjoint_left.1 hCT hx))⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun z _ => Φ.isLocalDiffeomorph z) (mem_univ (g x₀)) ?_
    (mem_univ y)
  refine (key x₀ hx₀).2.congr_of_eventuallyEq ?_
  filter_upwards [hKn] with z hz
  exact (hΦ (image_mono subset_union_right hz)).symm

end Unique

end WRT

namespace Canon.Link.IsSurgeryGluing

open _root_.WRT

variable {n : ℕ} {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery gluing is a surgery on the solid tori of its tube read in the sphere. -/
theorem isSurgeryOnTori (g : L.IsSurgeryGluing o τ ψ σ) (e : Fin n ≃ Fin L.numComponents) :
    IsSurgeryOnTori (fun i => (Knot.Tube.ofPeriodOne g.tubes e).toSphere i) M
      (Manifold.Orientation.ofOther o) ψ := by
  have hout : ∀ x, x ∉ (Knot.Tube.ofPeriodOne g.tubes e).toSphere.closedTube →
      x ∉ L.sphereImage := fun x hx hm => hx <| by
    rw [Knot.Tube.closedTube_eq]
    exact Or.inl (Knot.Tube.sphereImage_subset_openTube g.tubes e hm)
  exact .of_isDehnSurgeryVia (g.isDehnSurgeryVia e)
    (fun x hx => ((g.exterior_localDiffeomorph x (hout x hx)).contMDiffAt).contMDiffWithinAt)
    fun x hx => g.preservesAt_exterior (hout x hx)

end Canon.Link.IsSurgeryGluing
