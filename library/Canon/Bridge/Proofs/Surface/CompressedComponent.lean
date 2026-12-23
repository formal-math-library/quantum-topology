/-
Euler characteristics of connected surfaces and of their compressions.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Euler
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The components of a compressed surface

A connected smooth two-sided surface of an oriented manifold is of some type, so it has an Euler
characteristic of at most two.  Compressing raises the characteristic by two and leaves at most
two components, so none of them is more complex than the surface.

## Main results

* `Canon.IsCutAndCap.hasEulerChar_add_two`
* `Canon.IsSmoothTwoSidedSurface.exists_hasEulerChar`
* `Canon.IsCompressionChart.hasEulerChar_add_two`: a compression raises the characteristic by two.
* `Canon.IsCompressionChart.neg_eulerChar_component_le`: a component of a compressed connected
  surface is no more complex.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A plane less a point has Euler characteristic zero. -/
private theorem hasEulerChar_puncturedPlane : HasEulerChar ↥({0}ᶜ : Set ℂ) 0 := by
  have : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi _).contractibleSpace nonempty_Ioi
  exact ((hasEulerChar_circle.of_homeomorph (Homeomorph.setCongr rfl :
    Circle ≃ₜ ↥(sphere (0 : ℂ) 1))).prod_contractible (Y := ↥(Ioi (0 : ℝ)))).of_homeomorph
      (homeomorphUnitSphereProd ℂ).symm

/-- Filling an interior point of a surface raises the Euler characteristic by one. -/
private theorem hasEulerChar_add_one {Y : Type} [TopologicalSpace Y] [T1Space Y] {O : Set Y}
    (hO : IsOpen O) {p : Y} (hp : p ∈ manifoldInterior 2 Y) (hpO : p ∈ O) {a : ℤ}
    (h : HasEulerChar ↥(O \ {p}) a) : HasEulerChar O (a + 1) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hO) (c p)
    ⟨c.map_source hc, by simpa [c.left_inv hc]⟩
  -- a plane round the point
  let b := (OpenPartialHomeomorph.univBall (c p) r).trans c.symm
  have hbO : ∀ v, v ∈ b.source ∧ b v ∈ O := fun v => by
    have hv := (OpenPartialHomeomorph.univBall (c p) r).map_source (x := v) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hr] at hv
    exact ⟨⟨by simp, (hb hv).1⟩, (hb hv).2⟩
  let d : ℂ → Y := b ∘ Complex.orthonormalBasisOneI.repr
  have hd : IsOpenEmbedding d := (b.isOpenEmbedding (eq_univ_of_forall fun v => (hbO v).1)).comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding
  have hd0 : d 0 = p := by simp [d, b, c.left_inv hc]
  have hI : (O \ {p}) ∩ range d = d '' {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨-, hy⟩, v, rfl⟩
      exact ⟨v, fun hv => hy (hd0 ▸ congrArg d hv), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨(hbO _).2, fun h => hv (hd.injective (h.trans hd0.symm))⟩, v, rfl⟩
  have hU : O \ {p} ∪ range d = O := by
    refine Subset.antisymm (union_subset sdiff_subset (range_subset_iff.2 fun v => (hbO _).2))
      fun y hy => ?_
    by_cases h : y = p
    exacts [.inr ⟨0, hd0.trans h.symm⟩, .inl ⟨hy, h⟩]
  have := HasEulerChar.union_of_inter (hO.sdiff isClosed_singleton) hd.isOpen_range h
    (hasEulerChar_of_contractible.of_homeomorph hd.isEmbedding.toHomeomorph) (hI ▸
      hasEulerChar_puncturedPlane.of_homeomorph (hd.isEmbedding.homeomorphImage _))
  rwa [hU, sub_zero] at this

/-- A part of a collar over an interval has Euler characteristic zero. -/
private theorem hasEulerChar_strip {X : Type} [TopologicalSpace X] {e : C(Circle × ℝ, X)}
    (he : IsOpenEmbedding e) {J : Set ℝ} (hJ : Convex ℝ J) (hne : J.Nonempty) :
    HasEulerChar ↥(e '' (univ ×ˢ J)) 0 := by
  have := hJ.contractibleSpace hne
  exact (hasEulerChar_circle.prod_contractible (Y := J)).of_homeomorph
    ((((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl J)).trans
      (Homeomorph.Set.prod _ _).symm).trans (he.isEmbedding.homeomorphImage _))

/-- Cutting a surface along a circle and capping the two sides raises the Euler characteristic
by two. -/
theorem IsCutAndCap.hasEulerChar_add_two {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T1Space Y] {e : C(Circle × ℝ, X)} {he : IsOpenEmbedding e}
    {j : C(Collar.rest e, Y)} {p q : Y} (h : IsCutAndCap he j p q) {a : ℤ}
    (ha : HasEulerChar X a) : HasEulerChar Y (a + 2) := by
  have hU : IsOpen (Collar.rest e) := (isClosed_wall e).isOpen_compl
  have hI : Collar.rest e ∩ range e = e '' (univ ×ˢ Iio 0) ∪ e '' (univ ×ˢ Ioi 0) := by
    rw [← image_union, ← prod_union, Iio_union_Ioi, inter_comm, ← sdiff_eq, ← image_univ,
      ← image_sdiff he.injective]
    congr 1
    ext
    simp
  have hIχ : HasEulerChar ↥(Collar.rest e ∩ range e) (0 + 0) := by
    rw [hI]
    refine (hasEulerChar_strip he (convex_Iio 0) nonempty_Iio).union
      (he.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      ?_ (hasEulerChar_strip he (convex_Ioi 0) nonempty_Ioi)
    rw [disjoint_image_iff he.injective, disjoint_prod]
    exact .inr (disjoint_left.2 fun t (h : t < 0) (h' : 0 < t) => lt_asymm h h')
  have hcov : Collar.rest e ∪ range e = univ :=
    eq_univ_of_forall fun x => (em (x ∈ range e)).symm.imp (fun h ⟨z, _, hz⟩ => h ⟨z, hz⟩) id
  have hV : HasEulerChar ↥(range e) 0 := by
    rw [← image_univ, ← univ_prod_univ]
    exact hasEulerChar_strip he convex_univ univ_nonempty
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover hU he.isOpen_range hcov ha hIχ
  obtain rfl : a = b := by simpa using ha.unique (hb.of_cover hU he.isOpen_range hcov hV hIχ)
  have h2 : HasEulerChar ↥({q}ᶜ \ {p} : Set Y) a :=
    (hb.of_homeomorph h.isOpenEmbedding.isEmbedding.toHomeomorph).of_homeomorph
      (Homeomorph.setCongr (h.range_eq.trans (by ext; simp [and_comm])))
  have h1 := hasEulerChar_add_one isOpen_compl_singleton h.mem_interior_left h.ne h2
  rw [compl_eq_univ_sdiff] at h1
  rw [← one_add_one_eq_two, ← add_assoc]
  exact (hasEulerChar_add_one isOpen_univ h.mem_interior_right trivial h1).of_homeomorph
    (Homeomorph.Set.univ Y)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A connected smooth two-sided surface in an oriented manifold is of some type. -/
theorem IsSmoothTwoSidedSurface.exists_isOfType (o : Manifold.Orientation (𝓡∂ 3) M) {C : Set M}
    (hC : IsSmoothTwoSidedSurface C) (hc : IsConnected C) :
    ∃ g n : ℕ, Surface.IsOfType C g n 0 := by
  obtain ⟨T, e, -, -⟩ := hC.exists_markedSurface hC.1.isCompact o.toOther
  obtain ⟨c, hch⟩ := BordismB.exists_hasChiMinus_of_compact (F := T.carrier)
    (Manifold.Orientation.ofOther T.orientation)
  obtain ⟨k, K, g, n, hopen, hdisj, hcover, htype, -⟩ := hch.of_homeomorph e
  have := isConnected_iff_connectedSpace.1 hc
  obtain ⟨x⟩ := ‹ConnectedSpace C›.toNonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
  have hclopen : IsClopen (K j) := by
    refine ⟨⟨?_⟩, hopen j⟩
    rw [show (K j)ᶜ = ⋃ (i) (_ : i ≠ j), K i by
      ext y
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hy => ?_, fun ⟨i, hij, hi⟩ hy => disjoint_left.1 (hdisj hij) hi hy⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
      exact ⟨i, fun h => hy (h ▸ hi), hi⟩]
    exact isOpen_biUnion fun i _ => hopen i
  exact ⟨g j, n j, (htype j).of_homeomorph
    ((Homeomorph.setCongr (hclopen.eq_univ ⟨x, hj⟩)).trans (Homeomorph.Set.univ C))⟩

/-- A connected smooth two-sided surface in an oriented manifold has an Euler characteristic, at
most two. -/
theorem IsSmoothTwoSidedSurface.exists_hasEulerChar (o : Manifold.Orientation (𝓡∂ 3) M)
    {C : Set M} (hC : IsSmoothTwoSidedSurface C) (hc : IsConnected C) :
    ∃ a : ℤ, HasEulerChar C a ∧ a ≤ 2 := by
  obtain ⟨g, n, h⟩ := hC.exists_isOfType o hc
  exact ⟨_, h.hasEulerChar, by omega⟩

namespace IsCompressionChart

variable {C : Set M} {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [CompactSpace M] in
/-- A smooth compressed surface is the surface cut along the band round the rim and capped. -/
theorem exists_isCutAndCap_of_smooth (he : IsCompressionChart C e)
    (hC' : IsSmoothTwoSidedSurface (compressed C e)) :
    ∃ j p q, IsCutAndCap (Y := compressed C e) he.isOpenEmbedding_bandCollar j p q :=
  he.exists_isCutAndCap fun z hz => by
    refine not_not.1 fun hbz => ?_
    have hzb := (hC'.mem_boundary_iff z).1 hbz
    rw [manifoldBoundary_eq_boundary] at hzb
    refine (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3)).le_bot
      ⟨he.target_subset ?_, hzb⟩
    rcases hz with h | h
    · exact h ▸ e.map_source (he.centre_mem_source (abs_of_pos centreHeight.pos))
    · exact (show (z : M) = _ from h) ▸ e.map_source (he.centre_mem_source
        (by rw [abs_neg, abs_of_pos centreHeight.pos]))

omit [CompactSpace M] in
/-- A compression to a smooth surface raises the Euler characteristic by two. -/
theorem hasEulerChar_add_two (he : IsCompressionChart C e)
    (hC' : IsSmoothTwoSidedSurface (compressed C e)) {a : ℤ} (ha : HasEulerChar C a) :
    HasEulerChar (compressed C e) (a + 2) :=
  have ⟨_, _, _, hcut⟩ := he.exists_isCutAndCap_of_smooth hC'
  hcut.hasEulerChar_add_two ha

/-- **A component of a compressed connected surface is no more complex.** -/
theorem neg_eulerChar_component_le (he : IsCompressionChart C e)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hC : IsSmoothTwoSidedSurface C) (hc : IsConnected C)
    (hC' : IsSmoothTwoSidedSurface (compressed C e)) {a : ℤ} (ha : HasEulerChar C a) {y : M}
    (hy : y ∈ compressed C e) {b : ℤ}
    (hb : HasEulerChar (connectedComponentIn (compressed C e) y) b) : -b ≤ -a := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := isConnected_iff_connectedSpace.1 hc
  have := hC'.locallyConnectedSpace
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  obtain ⟨j, p, q, hcut⟩ := he.exists_isCutAndCap_of_smooth hC'
  let Y := compressed C e
  let A : Set Y := connectedComponent ⟨y, hy⟩
  have hclopen : ∀ z : Y, IsClopen (connectedComponent z) := fun z =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hhom : ∀ z : Y, Nonempty (connectedComponent z ≃ₜ connectedComponentIn Y (z : M)) :=
    fun z => ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image z.2).symm)⟩
  obtain ⟨ψ⟩ := hhom ⟨y, hy⟩
  have hbA : HasEulerChar A b := hb.of_homeomorph ψ.symm
  have htot : HasEulerChar Y (a + 2) := he.hasEulerChar_add_two hC' ha
  by_cases hA : A = univ
  · have h1 : HasEulerChar Y b :=
      hbA.of_homeomorph ((Homeomorph.setCongr hA).trans (Homeomorph.Set.univ Y))
    have := h1.unique htot
    omega
  · obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem A).1 hA
    -- the rest is one component
    have hrest : Aᶜ = connectedComponent w := by
      refine Subset.antisymm (fun z hz => ?_)
        (fun z hz hzA => hw (by
          show w ∈ connectedComponent _
          rw [connectedComponent_eq hzA, ← connectedComponent_eq hz]
          exact mem_connectedComponent))
      have hy' : ∀ {u : Y}, u ∈ A → connectedComponent u = A := fun hu =>
        (connectedComponent_eq hu).symm
      rcases hcut.mem_component_left_or_right w with hwp | hwp <;>
        rcases hcut.mem_component_left_or_right z with hzp | hzp
      · rwa [← connectedComponent_eq hwp]
      · rcases hcut.mem_component_left_or_right ⟨y, hy⟩ with hyp | hyp
        · exact absurd ((connectedComponent_eq hyp).subset hwp) hw
        · exact absurd ((connectedComponent_eq hyp).subset hzp) hz
      · rcases hcut.mem_component_left_or_right ⟨y, hy⟩ with hyp | hyp
        · exact absurd ((connectedComponent_eq hyp).subset hzp) hz
        · exact absurd ((connectedComponent_eq hyp).subset hwp) hw
      · rwa [← connectedComponent_eq hwp]
    obtain ⟨d, hd, hd2⟩ := (hC'.component (w : M)).exists_hasEulerChar o
      (isConnected_connectedComponentIn_iff.2 w.2)
    obtain ⟨ψ'⟩ := hhom w
    have hdA : HasEulerChar ↥(Aᶜ) d :=
      (hd.of_homeomorph ψ'.symm).of_homeomorph (Homeomorph.setCongr hrest.symm)
    have := (HasEulerChar.of_disjoint (hclopen _).isOpen (hclopen _).compl.isOpen
      (union_compl_self A) disjoint_compl_right hbA hdA).unique htot
    omega

end IsCompressionChart

end Canon

end
