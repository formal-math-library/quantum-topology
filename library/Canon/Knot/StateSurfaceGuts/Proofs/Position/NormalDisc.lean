/-
Discs bounded in the boundary of a pared manifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# Discs in the boundary of a pared manifold

The core of an annulus of a pared manifold bounds no singular disc.  So a simple closed curve of
`P` off the annuli that bounds a singular disc in the manifold bounds a disc of `P` off them.

## Main results

* `SkeinStructure.Guts.hasPlaneCharts_boundary`.
* `SkeinStructure.Guts.not_exists_disc_core`: cores bound no singular disc.
* `SkeinStructure.Guts.exists_disc_interior_part`: the disc in `P`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The boundary of a 3-manifold is a surface without boundary. -/
theorem hasPlaneCharts_boundary : Canon.HasPlaneCharts (TopManifold.boundary 3 X) := fun x => by
  obtain ⟨Ψ, hx⟩ := TopManifold.exists_chart_boundary (n := 2) x
  exact ⟨Ψ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using hx⟩

/-- The core of a π₁-injective annulus bounds no singular disc. -/
theorem not_exists_disc_core [T2Space X] {A : C(Circle × I, X)} (hA : IsEmbedding A)
    (hinj : Manifold3.IsPi1Injective (range A)) (s : I) :
    ¬ ∃ d : C(closedBall (0 : ℂ) 1, X), ∀ u : Circle, d (Circle.toClosedBall u) = A (u, s) := by
  rintro ⟨d, hd⟩
  have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ u : Circle, Circle.toClosedBall u = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  obtain ⟨g, hg, hgA, hge⟩ := hinj.exists_extension d d.continuous fun z hz => by
    obtain ⟨u, rfl⟩ := hcirc z hz
    exact ⟨_, (hd u).symm⟩
  let p : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => (hA.toHomeomorph.symm ⟨g z, hgA (mem_range_self z)⟩).1,
      continuous_fst.comp (hA.toHomeomorph.symm.continuous.comp (hg.subtype_mk _))⟩
  classical
  let r : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (p ⟨z, hz⟩ : ℂ) else 0
  refine Brouwer.not_exists_retraction (r := r) ?_ (fun z hz => ?_) fun z hz => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp p.continuous).congr fun z => ?_
    show (p z : ℂ) = r z
    simp only [r, dif_pos z.2]
  · simp only [r, dif_pos (mem_closedBall_zero_iff.2 hz)]
    exact Circle.norm_coe _
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨u, hu⟩ := hcirc ⟨z, hz'⟩ hz
    have he : g ⟨z, hz'⟩ = A (u, s) := (hge _ hz).trans (hu ▸ hd u)
    have hp : p ⟨z, hz'⟩ = u := by
      show (hA.toHomeomorph.symm ⟨g ⟨z, hz'⟩, _⟩).1 = u
      rw [show hA.toHomeomorph.symm ⟨g ⟨z, hz'⟩, hgA (mem_range_self _)⟩ = (u, s) from
        hA.toHomeomorph.symm_apply_eq.2 (Subtype.ext he)]
    simp only [r, dif_pos hz', hp]
    exact (congrArg Subtype.val hu :)

/-- **A simple closed curve of `P` off the annuli that bounds a singular disc bounds a disc of
`P` off the annuli.** -/
theorem exists_disc_interior_part (hX : IsPared P) {γ : C(Circle, X)} (hγ : Function.Injective γ)
    (hP : range γ ⊆ P \ parabolic P) {d : C(closedBall (0 : ℂ) 1, X)}
    (hd : ∀ u : Circle, d (Circle.toClosedBall u) = γ u) :
    ∃ g : ℂ → TopManifold.boundary 3 X, Canon.IsDiscMap g ∧
      (fun z => (g z : X)) '' closedBall 0 1 ⊆ P \ parabolic P ∧
      (fun z => (g z : X)) '' sphere 0 1 = range γ := by
  have := hX.t2Space
  classical
  set Y := TopManifold.boundary 3 X
  obtain ⟨e, he, heP, hee⟩ := hX.isPi1Injective.exists_extension d d.continuous fun z hz => by
    have : d z = γ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ := hd ⟨z, _⟩
    exact this ▸ (hP (mem_range_self _)).1
  let y₀ : Y := ⟨γ 1, hX.subset_boundary (hP (mem_range_self _)).1⟩
  let F : ℂ → Y := fun z => if hz : z ∈ closedBall (0 : ℂ) 1
    then ⟨e ⟨z, hz⟩, hX.subset_boundary (heP (mem_range_self _))⟩ else y₀
  have hFv : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), (F z : X) = e ⟨z, hz⟩ := fun z hz => by
    simp only [F, dif_pos hz]
  have hFu : ∀ u : Circle, (F u : X) = γ u := fun u => by
    rw [hFv u (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hee _ (Circle.norm_coe u)]
    exact hd u
  obtain ⟨g, hg, hgs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hasPlaneCharts_boundary (F := F)
    (IsInducing.subtypeVal.continuousOn_iff.2 (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact he.congr fun z => (hFv z z.2).symm))
    fun a ha b hb h => by
      have h' : γ ⟨a, ha⟩ = γ ⟨b, hb⟩ := by
        rw [← hFu ⟨a, ha⟩, ← hFu ⟨b, hb⟩]
        exact congrArg Subtype.val h
      exact congrArg Subtype.val (hγ h')
  have hrim : (fun z => (g z : X)) '' sphere 0 1 = range γ := by
    rw [← image_image (fun y : Y => (y : X)) g, hgs, image_image]
    ext x
    exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, (hFu ⟨z, hz⟩).symm.trans hx⟩,
      fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), (hFu u).trans hu⟩⟩
  refine ⟨g, hg, ?_, hrim⟩
  obtain ⟨k, A, hA, -, hpar, -, hAinj, -⟩ := hX.exists_annuli
  -- the disc misses the annuli
  have hoff : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (g z : X) ∉ range (A i) := by
    intro i z hz hzA
    set S : Set Y := Subtype.val ⁻¹' range (A i)
    have hS : range (A i) ⊆ Y := fun x hx => by
      have hcl : IsClosed Y := TopManifold.isClosed_boundary_of_forall_exists_chart
        fun x => hX.isManifold.exists_halfSpace_chart x
      exact closure_minimal sdiff_subset hcl (hpar.superset (mem_iUnion.2 ⟨i, hx⟩))
    have hoffrim : ∀ w ∈ sphere (0 : ℂ) 1, g w ∉ S := fun w hw h => by
      have h1 := hP (hrim.subset ⟨w, hw, rfl⟩)
      exact h1.2 (hpar.superset (mem_iUnion.2 ⟨i, h⟩))
    have hSc : IsPreconnected S := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hS]
      have : PreconnectedSpace I := inferInstance
      exact (isConnected_range (A i).continuous).isPreconnected
    have hin : S ⊆ g '' ball 0 1 := by
      have hcpt : IsCompact (g '' closedBall (0 : ℂ) 1) :=
        (isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn
      have hsplit : ∀ y ∈ S, y ∈ g '' closedBall (0 : ℂ) 1 → y ∈ g '' ball (0 : ℂ) 1 := by
        rintro _ hy ⟨w, hw, rfl⟩
        exact ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h =>
          hoffrim w (mem_sphere_zero_iff_norm.2 h) hy), rfl⟩
      exact hSc.subset_left_of_subset_union (hg.isOpen_image_ball hasPlaneCharts_boundary)
        hcpt.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
        (fun y hy => or_iff_not_imp_right.2 fun h => hsplit y hy (notMem_compl_iff.1 h))
        ⟨g z, hzA, hsplit _ hzA (mem_image_of_mem g hz)⟩
    -- the core shrinks in the disc
    have hemb : IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict g) := by
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact ((continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).isClosedEmbedding
        fun a b h => Subtype.ext (hg.injOn a.2 b.2 h)).isEmbedding
    have hlift : ∀ u : Circle, (⟨A i (u, 0), hS (mem_range_self _)⟩ : Y) ∈
        range ((closedBall (0 : ℂ) 1).domRestrict g) := fun u => by
      obtain ⟨w, hw, hwe⟩ := hin (show (⟨_, hS (mem_range_self (u, 0))⟩ : Y) ∈ S from
        mem_range_self (u, 0))
      exact ⟨⟨w, ball_subset_closedBall hw⟩, hwe⟩
    let c : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun u => hemb.toHomeomorph.symm ⟨_, hlift u⟩,
        hemb.toHomeomorph.symm.continuous.comp
          ((((A i).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk
            _)⟩
    have hc : ∀ u, (g (c u) : X) = A i (u, 0) := fun u =>
      congrArg (fun y => ((y : Subtype (· ∈ range _)).1 : Y).1)
        (hemb.toHomeomorph.apply_symm_apply ⟨_, hlift u⟩)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨f, hf, hfm, hfe⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic
      (S := (closedBall (0 : ℂ) 1))
      c ((id_nullhomotopic _).comp_left c)
    refine not_exists_disc_core (hA i) (hAinj i) 0 ⟨⟨fun w => g (f w),
      continuous_subtype_val.comp ((hg.continuousOn.comp_continuous
        (hf.comp_continuous continuous_subtype_val fun w => w.2) fun w => hfm w.2))⟩, fun u => ?_⟩
    show (g (f u) : X) = _
    rw [hfe u, ← hc u]
  rintro _ ⟨z, hz, rfl⟩
  have hnp : (g z : X) ∉ parabolic P := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hpar ▸ h)
    exact hoff i z hz hi
  exact ⟨by_contra fun h => hnp (subset_closure ⟨(g z).2, h⟩), hnp⟩

end SkeinStructure.Guts

end
