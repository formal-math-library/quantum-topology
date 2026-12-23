/-
Surfaces that are essential by their fundamental groups are essential tested on discs.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleCircles
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Knot.StateSurface.Proofs.ArcDisc
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.TubularBoundarySheets
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Essential surfaces tested on discs, from fundamental groups

A closed surface of a compact 3-manifold that is injective on fundamental groups and
boundary-incompressible for paths, each component of which has boundary and none of which is a
disc isotopic into the boundary, is essential in the sense of `Manifold3.IsEssentialByDiscs`.

The boundary compressing discs are settled by the arc lemma of
`Canon.Knot.StateSurface.Proofs.ArcDisc`. The excluded components pass to the boundary of the
interval bundle: each of its components covers one of the surface, and a disc among them covers
it once, as the exchange of the two sheets has no fixed point; the segments then carry an isotopy
of that disc to its foot.

## Main results

* `SkeinStructure.StateSurface.isDiscBoundaryIncompressible_of_rel`
* `SkeinStructure.StateSurface.isEssential_of_isTubularBoundary`: both conditions on every
  tubular boundary.
* `SkeinStructure.StateSurface.isEssentialByDiscs_of_isPi1Injective`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace SkeinStructure.StateSurface

open Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- Boundary incompressibility for paths excludes boundary compressing discs. -/
theorem isDiscBoundaryIncompressible_of_rel [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (hbd : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S) :
    IsDiscBoundaryIncompressible S := by
  intro e he hup hlow
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  have hS2 := hS.isTopologicalManifold hM
  have hb2 : ∀ s : S, s ∈ Canon.manifoldBoundary 2 S ↔ (s : M) ∈ TopManifold.boundary 3 M :=
    fun s => by rw [← hS2.boundary_eq_other, hS.mem_boundary_subtype_iff]
  -- the two halves of the circle
  let P : ℝ → I → closedBall (0 : ℂ) 1 := fun r t =>
    ⟨Circle.exp (r * (Real.pi * t)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  have hPc : ∀ r, Continuous (P r) := fun r => Continuous.subtype_mk (by fun_prop) _
  have hPim : ∀ r t, ((P r t : closedBall (0 : ℂ) 1) : ℂ).im = Real.sin (r * (Real.pi * t)) :=
    fun r t => by
      show (Circle.exp (r * (Real.pi * t)) : ℂ).im = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hup' : ∀ t, P 1 t ∈ upperArc := fun t => ⟨Circle.norm_coe _, by
    rw [hPim, one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)⟩
  have hlow' : ∀ t, P (-1) t ∈ lowerArc := fun t => ⟨Circle.norm_coe _, by
    rw [hPim, neg_one_mul, Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)⟩
  have hP0 : ∀ r, P r 0 = P 1 0 := fun r => Subtype.ext (by simp [P])
  have hP1 : P (-1) 1 = P 1 1 := Subtype.ext
    (show (Circle.exp (-1 * (Real.pi * ((1 : I) : ℝ))) : ℂ) =
        Circle.exp (1 * (Real.pi * ((1 : I) : ℝ))) from
      congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-1, by
        rw [Icc.coe_one]
        push_cast
        ring⟩))
  let up : Path (P 1 0) (P 1 1) := ⟨⟨P 1, hPc 1⟩, rfl, rfl⟩
  let low : Path (P 1 0) (P 1 1) := ⟨⟨P (-1), hPc _⟩, hP0 _, hP1⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have heS : ∀ t, e (P 1 t) ∈ S := fun t => hup.ge (hup' t)
  have heB : ∀ t, e (P (-1) t) ∈ TopManifold.boundary 3 M := fun t => hlow.ge (hlow' t)
  let α : Path (⟨_, heS 0⟩ : S) ⟨_, heS 1⟩ :=
    ⟨⟨fun t => ⟨e (P 1 t), heS t⟩, (he.continuous.comp (hPc 1)).subtype_mk _⟩, rfl, rfl⟩
  obtain ⟨β', hβ', hαβ'⟩ := hbd _ _ α (show e (P 1 0) ∈ _ by rw [← hP0 (-1)]; exact heB 0)
    (show e (P 1 1) ∈ _ by rw [← hP1]; exact heB 1)
    ⟨low.map he.continuous, range_subset_iff.2 heB, by
      have := (SimplyConnectedSpace.paths_homotopic up low).map ⟨e, he.continuous⟩
      exact this⟩
  have hinj : Injective α := fun s t h => by
    have h' : Circle.exp (1 * (Real.pi * s)) = Circle.exp (1 * (Real.pi * t)) :=
      Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
        (he.injective (congrArg Subtype.val h)))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h'
    have h1 : ((s : ℝ) - t) = k * 2 := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
    obtain rfl : k = 0 := by
      have h3 : (k : ℝ) < 1 := by linarith [s.2.2, t.2.1]
      have h4 : (-1 : ℝ) < k := by linarith [s.2.1, t.2.2]
      have : k < 1 := by exact_mod_cast h3
      have : -1 < k := by exact_mod_cast h4
      omega
    exact Subtype.ext (by push_cast at h1; linarith)
  obtain ⟨d, hd, hdu, hdl⟩ := exists_disc_of_homotopic_boundary hS2.toOther α β' hinj
    (fun t h0 h1 => not_not.1 fun hb => by
      have : P 1 t ∈ lowerArc := hlow.le ((hb2 _).1 hb)
      have hs : 0 < Real.sin (1 * (Real.pi * t)) := by
        rw [one_mul]
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
          (mul_lt_of_lt_one_right Real.pi_pos h1)
      exact absurd this.2 (not_le.2 (hPim 1 t ▸ hs)))
    (range_subset_iff.2 fun t => (hb2 _).2 (hβ' t)) hαβ'
  refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd, range_subset_iff.2 fun z => (d z).2,
    ?_, ?_⟩
  · rw [image_comp, hdu, ← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨P 1 t, hup' t, rfl⟩) ?_
    rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    refine ⟨⟨Complex.arg z / Real.pi, div_nonneg (Complex.arg_nonneg_iff.2 him) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩, congrArg e (Subtype.ext ?_)⟩
    show (Circle.exp (1 * (Real.pi * (Complex.arg z / Real.pi))) : ℂ) = z
    rw [one_mul, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  · rw [image_comp]
    rintro _ ⟨s, hs, rfl⟩
    exact (hb2 s).1 (hdl hs)

/-- The component of a point in a proper surface, read in the manifold. -/
theorem mem_boundary_component_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {x : M} (hx : x ∈ S)
    (y : connectedComponentIn S x) :
    y ∈ TopManifold.boundary 2 (connectedComponentIn S x) ↔
      (y : M) ∈ TopManifold.boundary 3 M := by
  have hS2 := hS.isTopologicalManifold hM
  rw [TopManifold.boundary_eq_other_of_other (hS2.toOther.connectedComponentIn hx),
    ← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
      (hS2.toOther.isOpenEmbedding_inclusion_component hx) y, ← hS2.boundary_eq_other,
    hS.mem_boundary_subtype_iff]

/-- A space onto which the sphere maps by a local homeomorphism has no boundary points. -/
theorem manifoldBoundary_eq_empty_of_sphere {X : Type*} [TopologicalSpace X]
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hq : IsLocalHomeomorph q)
    (hsurj : Surjective q) : Canon.manifoldBoundary 2 X = ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨v, rfl⟩ := hsurj x
  obtain ⟨φ, hv, hφ⟩ := hq v
  rw [hφ] at hx
  have := (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hv).2 hx
  rw [Canon.manifoldBoundary, Canon.manifoldInterior_eq_univ_of_chartedSpace] at this
  simp at this

/-- A closed surface with the loop condition, each component of which has boundary and none of
which is a disc isotopic into the boundary, is incompressible. -/
theorem isIncompressible_of_components (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hne : S.Nonempty)
    (hl : IsLoopIncompressible S)
    (hmeet : ∀ x ∈ S, ∃ y ∈ connectedComponentIn S x, y ∈ TopManifold.boundary 3 M)
    (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn S x))) : IsIncompressible S := by
  have key : ∀ x ∈ S, ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → connectedComponentIn S x,
      IsLocalHomeomorph q → Surjective q → False := fun x hx q hq hs => by
    obtain ⟨y, hy, hyb⟩ := hmeet x hx
    have := (mem_boundary_component_iff hM hS hx ⟨y, hy⟩).2 hyb
    rw [TopManifold.boundary_eq_other_of_other
      ((hS.isTopologicalManifold hM).toOther.connectedComponentIn hx),
      manifoldBoundary_eq_empty_of_sphere hq hs] at this
    exact this
  refine ⟨hM, hS.isTopologicalManifold hM, fun s hs => (hS.mem_boundary_subtype_iff s).1 hs,
    hS.2.1, hne, fun x hx => ?_, fun x hx => ?_, hdisc, hl⟩
  · rintro ⟨φ⟩
    exact key x hx _ φ.symm.isLocalHomeomorph φ.symm.surjective
  · rintro ⟨q, hq, hfib⟩
    have hcov := (Surface.isQuotientCoveringMap_of_antipodal hq fun a b => by
      rw [hfib, eq_comm, eq_comm (a := a) (b := -b), neg_eq_iff_eq_neg]).isCoveringMap
    exact key x hx q hcov.isLocalHomeomorph hq.surjective

section Tubular

variable [T2Space M] [CompactSpace M] {D : Set M}

omit [CompactSpace M] in
/-- The excluded components of a surface pass to the boundary of its tubular neighbourhood. -/
theorem components_of_isTubularBoundary (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hD : TopManifold.IsProperSubmanifold 3 2 D)
    (hSD : IsTubularBoundary S D)
    (hmeet : ∀ x ∈ S, ∃ y ∈ connectedComponentIn S x, y ∈ TopManifold.boundary 3 M)
    (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn S x))) :
    (∀ x ∈ D, ∃ y ∈ connectedComponentIn D x, y ∈ TopManifold.boundary 3 M) ∧
    ∀ x ∈ D, ¬ (Nonempty (connectedComponentIn D x ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn D x)) := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS0, hfr, -⟩ := hSD
  set p : D → S := TubularBoundary.proj h hS0
  have hpc : Continuous p := TubularBoundary.continuous_proj hh hS0
  have hpop : IsOpenMap p := TubularBoundary.isOpenMap_proj hτ hfix hh hcl hinj hS0
  have hpcl : IsClosedMap p := TubularBoundary.isClosedMap_proj hcl hS0
  have hbd : ∀ z : D, (z : M) ∈ TopManifold.boundary 3 M ↔ h (z, 0) ∈ TopManifold.boundary 3 M :=
    TubularBoundary.coe_mem_boundary_iff hS hD hτ hfix hh hcl hinj hS0
  have hDlc : LocallyPathConnectedSpace D :=
    (hD.isTopologicalManifold hM).locallyPathConnectedSpace
  -- a component goes onto one
  have himg : ∀ z : D, p '' connectedComponent z = connectedComponent (p z) := fun z =>
    Subset.antisymm (hpc.image_connectedComponent_subset z)
      (IsClopen.connectedComponent_subset
        ⟨hpcl _ isClosed_connectedComponent, hpop _ isOpen_connectedComponent⟩
        (mem_image_of_mem p mem_connectedComponent))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hmeet _ (p ⟨x, hx⟩).2
    rw [connectedComponentIn_eq_image (p ⟨x, hx⟩).2] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    rw [← himg] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    exact ⟨z, (connectedComponentIn_eq_image hx).symm ▸ mem_image_of_mem _ hz, (hbd z).2 hyb⟩
  set K := connectedComponentIn D x with hK
  rintro ⟨⟨φ⟩, H, hH, hHe, hH0, hH1, hHb⟩
  have hKD : K ⊆ D := connectedComponentIn_subset D x
  let ι : K → D := Set.inclusion hKD
  have hι : Continuous ι := continuous_inclusion hKD
  have hιcomp : range ι = connectedComponent (⟨x, hx⟩ : D) := by
    ext z
    rw [range_inclusion]
    show (z : M) ∈ connectedComponentIn D x ↔ _
    rw [connectedComponentIn_eq_image hx, Subtype.val_injective.mem_set_image]
  -- the exchange of the sheets moves the component off itself
  have hoff : ∀ k : K, τ (ι k) ∉ range ι := by
    intro k hk
    have hall : ∀ l : K, τ (ι l) ∈ range ι := fun l => by
      rw [hιcomp, connectedComponent_eq (hιcomp ▸ hk)]
      have hl : ι l ∈ connectedComponent (ι k) :=
        connectedComponent_eq (hιcomp ▸ mem_range_self k) ▸ hιcomp ▸ mem_range_self l
      exact hτ.image_connectedComponent_subset _ (mem_image_of_mem τ hl)
    choose g hg using hall
    have hgc : Continuous g :=
      ((IsEmbedding.inclusion hKD).continuous_iff).2 (by
        show Continuous fun l => ι (g l)
        simp only [hg]
        exact hτ.comp hι)
    let F : ℂ → ℂ := Function.extend Subtype.val (fun z => (φ (g (φ.symm z)) : ℂ)) id
    have hF : ∀ z : closedBall (0 : ℂ) 1, F z = φ (g (φ.symm z)) :=
      Subtype.val_injective.extend_apply _ _
    have hFc : ContinuousOn F (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (φ.continuous.comp (hgc.comp φ.symm.continuous))).congr
        fun z => (hF z).symm
    obtain ⟨z, hz, hfixz⟩ := Canon.exists_fixedPoint_closedBall hFc fun z hz => by
      rw [hF ⟨z, hz⟩]
      exact (φ _).2
    rw [hF ⟨z, hz⟩] at hfixz
    have hg' : g (φ.symm ⟨z, hz⟩) = φ.symm ⟨z, hz⟩ :=
      φ.injective ((Subtype.ext hfixz).trans (φ.apply_symm_apply _).symm)
    exact hfix _ ((hg _).symm.trans (congrArg ι hg'))
  have hinjK : Injective (p ∘ ι) := fun a b hab => by
    rcases (TubularBoundary.proj_eq_proj_iff hinj hS0).1 hab with e | e
    · exact (IsEmbedding.inclusion hKD).injective e.symm
    · exact absurd ⟨b, e⟩ (hoff a)
  set C := connectedComponentIn S (p ⟨x, hx⟩ : M)
  have hC : ∀ k : K, (p (ι k) : M) ∈ C := fun k => by
    show _ ∈ connectedComponentIn S _
    rw [connectedComponentIn_eq_image (p ⟨x, hx⟩).2, ← himg, ← hιcomp]
    exact mem_image_of_mem _ (mem_image_of_mem p (mem_range_self k))
  let f : K → C := fun k => ⟨p (ι k), hC k⟩
  have hfb : Bijective f := by
    refine ⟨fun a b hab => hinjK (Subtype.ext (congrArg (fun z : C => (z : M)) hab)), fun y => ?_⟩
    have hy := y.2
    simp only [C, connectedComponentIn_eq_image (p ⟨x, hx⟩).2, ← himg, ← hιcomp] at hy
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk⟩ := hy
    exact ⟨k, Subtype.ext hk⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace K := φ.symm.compactSpace
  let E : K ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
    ((continuous_subtype_val.comp (hpc.comp hι)).subtype_mk hC)
  have hCK : CompactSpace C := E.compactSpace
  refine hdisc _ (p ⟨x, hx⟩).2 ⟨⟨E.symm.trans φ⟩, ?_⟩
  let k : C → D := fun s => ι (E.symm s)
  have hk : Continuous k := hι.comp E.symm.continuous
  have hk0 : ∀ s, h (k s, 0) = s := fun s => congrArg Subtype.val (E.apply_symm_apply s)
  refine ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then h (k q.1, projIcc 0 1 zero_le_one (2 * q.2))
    else H (E.symm q.1, projIcc 0 1 zero_le_one (2 * q.2 - 1)), ?_, fun t => ?_, fun s => ?_,
    fun s => ?_, fun s hs t => ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun q hq => ?_
    · exact hh.comp (((hk.comp continuous_fst)).prodMk (continuous_projIcc.comp (by fun_prop)))
    · exact hH.comp ((E.symm.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projIcc_right, projIcc_left]
      exact (h1 _).trans (hH0 _).symm
  · simp only
    split_ifs with ht
    · have hc : Continuous fun s => h (k s, projIcc 0 1 zero_le_one (2 * (t : ℝ))) :=
        hh.comp (hk.prodMk continuous_const)
      refine (hc.isClosedEmbedding fun a b hab => ?_).isEmbedding
      rcases ((hinj _ _ _ _).1 hab).2 with e | ⟨-, e⟩
      · exact E.symm.injective ((IsEmbedding.inclusion hKD).injective e)
      · exact absurd ⟨_, e⟩ (hoff (E.symm a))
    · exact (hHe _).comp E.symm.isEmbedding
  · simp [projIcc_left, hk0]
  · simp only [Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    exact hH1 _
  · rw [mem_boundary_component_iff hM hS (p ⟨x, hx⟩).2] at hs
    have hks : (k s : M) ∈ TopManifold.boundary 3 M := (hbd (k s)).2 (by rwa [hk0])
    simp only
    split_ifs
    · exact TubularBoundary.segment_mem_boundary hS hD hτ hfix hh hcl h1 hinj hS0 hfr hks _
    · exact hHb _ ((mem_boundary_component_iff hM hD hx _).2 hks) _

/-- **The two conditions on every tubular boundary.** If the surface is injective on fundamental
groups, boundary incompressible for paths and without excluded components, each properly embedded
tubular boundary of it is incompressible and boundary-incompressible, tested on discs. -/
theorem isEssential_of_isTubularBoundary (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hne : S.Nonempty)
    (hinj : Canon.IsPi1Injective S)
    (hbd : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S)
    (hmeet : ∀ x ∈ S, ∃ y ∈ connectedComponentIn S x, y ∈ TopManifold.boundary 3 M)
    (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn S x)))
    (hD : TopManifold.IsProperSubmanifold 3 2 D) (hSD : IsTubularBoundary S D) :
    IsIncompressible D ∧ IsDiscBoundaryIncompressible D := by
  obtain ⟨hmeetD, hdiscD⟩ := components_of_isTubularBoundary hM hS hD hSD hmeet hdisc
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hτh, hS0, hfr, -⟩ := hSD
  have hcov := TubularBoundary.isCoveringMap_proj hD.2.1 hτ hfix hh hcl hτh hS0
  have hDne : D.Nonempty := hne.elim fun y hy => (hS0.ge hy).elim fun z _ => ⟨z.1, z.2⟩
  refine ⟨isIncompressible_of_components hM hD hDne
    (isLoopIncompressible_of_isPi1Injective (hD.isTopologicalManifold hM) ?_) hmeetD hdiscD,
    isDiscBoundaryIncompressible_of_rel hM hD ?_⟩
  · intro x a b hab
    induction a using Path.Homotopic.Quotient.ind with
    | mk α =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk β =>
    exact hcov.injective_path_homotopic_map x x (@hinj (TubularBoundary.proj h hS0 x)
      (Path.Homotopic.Quotient.mk (α.map hcov.continuous))
      (Path.Homotopic.Quotient.mk (β.map hcov.continuous))
      (Path.Homotopic.Quotient.eq.2 ((TubularBoundary.homotopic_foot hh h1 hS0
        (Path.Homotopic.Quotient.eq.1 hab)).trans
        (TubularBoundary.homotopic_foot hh h1 hS0 (Path.Homotopic.refl _)).symm)))
  intro x y α hx hy ⟨β, hβ, hαβ⟩
  have hfoot : ∀ z : D, (z : M) ∈ TopManifold.boundary 3 M →
      h (z, 0) ∈ TopManifold.boundary 3 M := fun z =>
    (TubularBoundary.coe_mem_boundary_iff hS hD hτ hfix hh hcl hτh hS0 z).1
  -- the path of the boundary, carried to the feet
  have hseg : ∀ z : D, (z : M) ∈ TopManifold.boundary 3 M → ∀ s,
      h (z, s) ∈ TopManifold.boundary 3 M := fun z hz =>
    TubularBoundary.segment_mem_boundary hS hD hτ hfix hh hcl h1 hτh hS0 hfr hz
  obtain ⟨γ, hγ, hαγ⟩ := hbd _ _ (α.map hcov.continuous) (hfoot x hx) (hfoot y hy)
    ⟨((TubularBoundary.segmentPath hh h1 hS0 x).symm.trans β).trans (TubularBoundary.segmentPath hh h1 hS0 y), by
      simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨⟨fun s => hseg x hx _, fun s => hβ (mem_range_self s)⟩, fun s => hseg y hy _⟩,
      TubularBoundary.homotopic_foot hh h1 hS0 hαβ⟩
  -- lift it to the tubular boundary
  have h₀ : γ.toContinuousMap 0 = TubularBoundary.proj h hS0 x := γ.source
  have h₁ : (α.map hcov.continuous).toContinuousMap 0 = TubularBoundary.proj h hS0 x :=
    (α.map hcov.continuous).source
  have hlift : hcov.liftPath (α.map hcov.continuous).toContinuousMap x h₁ = α.toContinuousMap :=
    ((hcov.eq_liftPath_iff' h₁).2 ⟨rfl, α.source⟩).symm
  have hend := hcov.liftPath_apply_one_eq_of_homotopicRel hαγ x h₁ h₀
  rw [hlift] at hend
  let Γ : Path x y := ⟨hcov.liftPath γ.toContinuousMap x h₀, hcov.liftPath_zero _ x h₀,
    hend.symm.trans α.target⟩
  have hrel := hcov.homotopicRel_liftPath hαγ x h₁ h₀
  rw [hlift] at hrel
  refine ⟨Γ, fun t => ?_, hrel⟩
  refine (TubularBoundary.coe_mem_boundary_iff hS hD hτ hfix hh hcl hτh hS0 _).2 ?_
  rw [show h (Γ t, 0) = γ t from congrArg Subtype.val
    (congrFun (hcov.liftPath_lifts γ.toContinuousMap x h₀) t)]
  exact hγ t

/-- **Essential surfaces tested on discs, from fundamental groups.** A non-empty closed surface
of a compact 3-manifold with a side chart at each point that is injective on fundamental groups
and boundary incompressible for paths, each component of which meets the boundary and none of
which is a disc isotopic into it, is essential tested on discs, two-sided or not. -/
theorem isEssentialByDiscs_of_isPi1Injective (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : IsClosed S) (hne : S.Nonempty)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hinj : Canon.IsPi1Injective S)
    (hbd : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S)
    (hmeet : ∀ x ∈ S, ∃ y ∈ connectedComponentIn S x, y ∈ TopManifold.boundary 3 M)
    (hdisc : ∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn S x))) : IsEssentialByDiscs S := by
  have hSp := isProperSubmanifold_of_sideCharts hS hflat
  obtain ⟨D, -, -, -, -, -, -, -, -, -, -, htub, hDp, -⟩ := exists_tubularBoundary hM hS hflat
  exact ⟨hM, hSp, hne, ⟨D, htub, hDp⟩, fun D' htub' hDp' =>
    isEssential_of_isTubularBoundary hM hSp hne hinj hbd hmeet hdisc hDp' htub'⟩

end Tubular

end SkeinStructure.StateSurface
