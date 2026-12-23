/-
The complement and the exterior of a non-split link in the 3-sphere.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Bridge.Proofs.Knot.Menasco.SplitBallIsotopy
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeScale
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible

/-!
# The complement of a non-split link

A smooth sphere in the complement of a link bounds a smooth ball on each side in the 3-sphere, and
if both hold components then one of them misses the pole and splits the link.  So the complement
of a non-split link is irreducible, as is the exterior of a tube, and neither has second
homotopy, by the sphere theorem.

## Main results

* `Knot.Link.isIrreducible_complement`;
* `Knot.Tube.isIrreducible_exterior`, `Knot.Tube.isOrientableManifold_exterior_link`;
* `Knot.Link.subsingleton_piTwo_complement`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- A component of a link is connected. -/
theorem Link.isConnected_range_apply {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] (L : Link (𝓡 3) M n) (i : Fin n) : IsConnected (range (L i)) :=
  isConnected_range (L.contMDiff i).continuous

/-- An embedded closed ball of the 3-sphere has open open part. -/
theorem isOpen_image_openBall {B : closedBall (0 : E3) 1 → S3} (hB : IsEmbedding B) :
    IsOpen (B '' {p | ‖(p : E3)‖ < 1}) := by
  classical
  let g : E3 → S3 := fun v =>
    if hv : v ∈ closedBall (0 : E3) 1 then B ⟨v, hv⟩ else B ⟨0, mem_closedBall_self zero_le_one⟩
  have hg : ∀ p : closedBall (0 : E3) 1, g p = B p := fun p => dif_pos p.2
  have hgc : ContinuousOn g (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hB.continuous.congr fun p => (hg p).symm)
  have h := (Canon.isOpen_image_and_subset_manifoldInterior
    (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace) (isOpen_ball (x := (0 : E3)) (ε := 1))
    (hgc.mono ball_subset_closedBall) fun a ha b hb e => congrArg Subtype.val (hB.injective
      ((hg ⟨a, ball_subset_closedBall ha⟩).symm.trans
        (e.trans (hg ⟨b, ball_subset_closedBall hb⟩))))).1
  convert h using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.2 hp, hg p⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, (hg _).symm⟩

namespace Link

/-- In the complement of a non-split link smooth spheres bound smooth balls. -/
theorem spheresBoundBalls_complement (L : Link (𝓡 3) E3 n) (hn : 0 < n) (hs : ¬L.IsSplitLink) :
    Canon.Chartwise.SpheresBoundBalls (L.toSphere.complement : Set S3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro U f hU hf hreg hsub hsphere
  set Z := {y | y ∈ U ∧ f y = 0}
  have hZ : Canon.IsLevelSphere Z := ⟨hsphere, U, f, hU, hf, hreg, rfl⟩
  have hdis : ∀ i, Disjoint (range (L.toSphere i)) Z := fun i => disjoint_left.2 <| by
    rintro _ ⟨t, rfl⟩ h
    exact (L.toSphere.mem_complement _).1 (hsub h) i t rfl
  -- the ball bounded by the sphere, seen from a point of a component
  have hb : ∀ i, ∃ Φ : OpenPartialHomeomorph S3 E3,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧
        Φ.target = univ ∧ Z = Φ.symm '' sphere 0 1 ∧ L.toSphere i 0 ∉ Φ.source := by
    intro i
    set x := L.toSphere i 0
    set φ := chartAt E3 (-x)
    have hsrc : φ.source = {x}ᶜ := by
      have : φ = stereographic' 3 (-(-x)) := rfl
      rw [this, stereographic'_source, neg_neg]
    obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hZ.exists_chart (φ := φ) contMDiffOn_chart
      contMDiffOn_chart_symm (stereographic'_target _) fun y hy => hsrc ▸ fun e =>
        disjoint_left.1 (hdis i) (mem_range_self 0)
          ((mem_singleton_iff.1 e : y = L.toSphere i 0) ▸ hy)
    exact ⟨Φ, h1, h2, h3, h5, by simp [h4, hsrc]⟩
  choose Φ h1 h2 h3 h5 h6 using hb
  have hself : ∀ i, Disjoint ((Φ i).symm '' closedBall 0 1) (range (L.toSphere i)) := fun i =>
    Canon.disjoint_closedBall_of_notMem (h3 i)
      (L.toSphere.isConnected_range_apply i).isPreconnected (h5 i ▸ hdis i) (mem_range_self 0)
      (h6 i)
  by_contra hnot
  -- so every ball holds a component
  have hholds : ∀ i, ∃ j, range (L.toSphere j) ⊆ (Φ i).symm '' ball 0 1 := by
    intro i
    by_contra hc
    push Not at hc
    refine hnot ⟨Φ i, h1 i, h2 i, h3 i, h5 i, fun y hy => ?_⟩
    refine (L.toSphere.mem_complement y).2 fun j t ht => ?_
    rcases Canon.subset_ball_or_compl_closedBall (h3 i)
      (L.toSphere.isConnected_range_apply j).isPreconnected (h5 i ▸ hdis j) with h | h
    · exact hc j h
    · exact h ⟨t, ht⟩ hy
  -- a ball that misses the pole splits the link
  have hpole : ∀ i, spherePole ∈ (Φ i).symm '' ball 0 1 := by
    intro i
    by_contra hp
    obtain ⟨j, hj⟩ := hholds i
    refine hs (L.isSplitLink_of_sphere_ball (Φ i) (h1 i) (h2 i) (h3 i) hp
      (S := {a | range (L.toSphere a) ⊆ (Φ i).symm '' ball 0 1}) ⟨j, hj⟩
      ⟨i, fun h => disjoint_left.1 (hself i)
        (image_mono ball_subset_closedBall (h (mem_range_self 0))) (mem_range_self 0)⟩
      (fun a ha t => ha (mem_range_self t)) fun a ha t h => ?_)
    exact (((Canon.subset_ball_or_compl_closedBall (h3 i)
      (L.toSphere.isConnected_range_apply a).isPreconnected (h5 i ▸ hdis a)).resolve_left ha)
        (mem_range_self t)) (image_mono ball_subset_closedBall h)
  -- the two sides are disjoint
  obtain ⟨j, hj⟩ := hholds ⟨0, hn⟩
  let Y := (Φ ⟨0, hn⟩).symm '' ball (0 : E3) 1
  have hYZ : Disjoint Y ((Φ j).symm '' sphere 0 1) := by
    rw [← h5 j, h5 ⟨0, hn⟩]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rw [(Φ ⟨0, hn⟩).symm.injOn (by simp [h3]) (by simp [h3]) hqp] at hq
    exact absurd (mem_sphere_zero_iff_norm.1 hq) (mem_ball_zero_iff.1 hp).ne
  have hY := Canon.disjoint_closedBall_of_notMem (h3 j)
    ((convex_ball (0 : E3) 1).isPreconnected.image _
      ((Φ ⟨0, hn⟩).continuousOn_symm.mono (by simp [h3]))) hYZ (hj (mem_range_self 0)) (h6 j)
  exact disjoint_left.1 hY (image_mono ball_subset_closedBall (hpole j)) (hpole ⟨0, hn⟩)

/-- The complement of a non-split link is irreducible. -/
theorem isIrreducible_complement (L : Link (𝓡 3) E3 n) (hn : 0 < n) (hs : ¬L.IsSplitLink) :
    Canon.IsIrreducible ↥L.toSphere.complement :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (L.spheresBoundBalls_complement hn hs).isIrreducible (Canon.ManifoldOrientation.sphere 3)
    L.toSphere.complement.2

end Link

namespace Tube

variable {L : Link (𝓡 3) S3 n}

/-- The interior points of an exterior are off the closed tubes. -/
theorem notMem_closedTube_of_mem_manifoldInterior (T : Tube L) {x : T.exterior}
    (hx : x ∈ Canon.manifoldInterior 3 T.exterior) : (x : S3) ∉ T.closedTube := by
  rw [T.closedTube_eq]
  rintro (h | h)
  · exact x.2 h
  · refine absurd hx ?_
    show x ∈ Canon.manifoldBoundary 3 T.exterior
    rw [← T.isTopologicalManifold_exterior.boundary_eq_other, T.boundary_exterior]
    exact h

/-- The exterior of a tube of a link in the 3-sphere is orientable. -/
theorem isOrientableManifold_exterior_link (T : Tube L) :
    Canon.IsOrientableManifold 3 ↥T.exterior := by
  have hM := T.isTopologicalManifold_exterior.toOther
  rcases isEmpty_or_nonempty (Canon.manifoldInterior 3 ↥T.exterior) with h | h
  · exact ⟨hM, ∅, fun x hx => (h.false ⟨x, hx⟩).elim, fun _ he => absurd he (notMem_empty _)⟩
  have hsub : T.closedTubeᶜ ⊆ T.exterior := fun x hx hx' =>
    hx (T.closedTube_eq.symm ▸ Or.inl hx')
  have hf : IsOpenEmbedding (inclusion hsub) :=
    IsOpenEmbedding.inclusion hsub (T.isClosed_closedTube.isOpen_compl.preimage
      continuous_subtype_val)
  obtain ⟨⟨x₀, hx₀⟩⟩ := h
  have : Nonempty ↥T.closedTubeᶜ := ⟨⟨x₀, T.notMem_closedTube_of_mem_manifoldInterior hx₀⟩⟩
  have hN : Canon.IsOrientableManifold 3 ↥T.closedTubeᶜ :=
    Canon.isOrientableManifold_sphere.of_isOpenEmbedding
      T.isClosed_closedTube.isOpen_compl.isOpenEmbedding_subtypeVal
  refine Canon.isOrientableManifold_of_partialHomeomorph hM hN
    (hf.toOpenPartialHomeomorph _).symm fun x hx => ?_
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨⟨x, T.notMem_closedTube_of_mem_manifoldInterior hx⟩, rfl⟩

/-- The exterior of a tube of a link with irreducible complement is irreducible. -/
theorem isIrreducible_exterior (T : Tube L) (hirr : Canon.IsIrreducible ↥L.complement) :
    Canon.IsIrreducible ↥T.exterior := by
  have hM := T.isTopologicalManifold_exterior.toOther
  refine ⟨hM, fun S ⟨σ⟩ ⟨c, hc, hc0⟩ => ?_⟩
  have hout : ∀ q, (c q : S3) ∉ T.closedTube := fun q =>
    T.notMem_closedTube_of_mem_manifoldInterior (Canon.mem_manifoldInterior_of_sphere_collar σ hc q)
  have hScl : ∀ x ∈ S, ((x : T.exterior) : S3) ∉ T.closedTube := fun x hx => by
    simpa [hc0] using hout (⟨x, hx⟩, ⟨0, by simp⟩)
  -- the sphere in the complement
  let j : T.exterior → L.complement := T.exteriorInclusion
  have hj : IsEmbedding j := IsEmbedding.of_comp T.exteriorInclusion.continuous
    continuous_subtype_val IsEmbedding.subtypeVal
  let eS : S ≃ₜ j '' S := hj.homeomorphImage S
  let c' : ↥(j '' S) × Ioo (-1 : ℝ) 1 → L.complement := fun p => j (c (eS.symm p.1, p.2))
  have hjc : IsOpenEmbedding fun q => j (c q) := by
    refine .of_comp _ L.complement.2.isOpenEmbedding_subtypeVal
      ⟨IsEmbedding.subtypeVal.comp (hj.comp hc.isEmbedding), ?_⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hc.isOpen_range
    convert hO.inter T.isClosed_closedTube.isOpen_compl using 1
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨hOr.superset (mem_range_self q), hout q⟩
    · rintro ⟨hy, hyT⟩
      have hyE : y ∈ T.exterior := fun h => hyT (T.closedTube_eq.symm ▸ Or.inl h)
      obtain ⟨q, hq⟩ := hOr.subset (show (⟨y, hyE⟩ : T.exterior) ∈ _ from hy)
      exact ⟨q, congrArg Subtype.val hq⟩
  have hc' : IsOpenEmbedding c' :=
    hjc.comp (eS.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  obtain ⟨f, hf, hfS⟩ := hirr.2 (j '' S) ⟨eS.symm.trans σ⟩ ⟨c', hc', fun x => by
    show j (c (eS.symm x, _)) = x
    rw [hc0]
    exact congrArg Subtype.val (eS.apply_symm_apply x)⟩
  -- the open ball is open in the sphere
  let B : closedBall (0 : E3) 1 → S3 := fun p => f p
  have hB : IsEmbedding B := IsEmbedding.subtypeVal.comp hf
  have hopen : IsOpen (B '' {p | ‖(p : E3)‖ < 1}) := isOpen_image_openBall hB
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcl : IsClosed (range B) := (isCompact_range hB.continuous).isClosed
  -- the closed tubes lie outside the ball
  have hBE : ∀ p, B p ∈ T.exterior := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    set K := T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
    have hK : IsPreconnected K := (isPreconnected_univ.prod
      (convex_closedBall (0 : ℂ) 1).isPreconnected).image _ (T.continuous i).continuousOn
    have hKsub : K ⊆ B '' {q | ‖(q : E3)‖ < 1} ∪ (range B)ᶜ := by
      intro y hy
      refine or_iff_not_imp_right.2 fun h => ?_
      obtain ⟨q, rfl⟩ := not_not.1 h
      refine ⟨q, (mem_closedBall_zero_iff.1 q.2).lt_of_ne fun hq => ?_, rfl⟩
      obtain ⟨x, hx, hxe⟩ : f q ∈ j '' S := hfS ▸ mem_image_of_mem f hq
      exact hScl x hx (congrArg Subtype.val hxe ▸ mem_iUnion.2 ⟨i, hy⟩)
    have hcore : L i 0 ∈ K := ⟨(0, 0), ⟨trivial, mem_closedBall_self zero_le_one⟩, T.core i 0⟩
    rcases hK.subset_or_subset hopen hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) hKsub with h | h
    · obtain ⟨q, -, hq⟩ := h hcore
      exact (L.mem_complement _).1 (f q).2 i 0 hq.symm
    · exact h (image_mono (prod_mono le_rfl ball_subset_closedBall) hi) (mem_range_self p)
  refine ⟨fun p => ⟨B p, hBE p⟩, IsEmbedding.of_comp (hB.continuous.subtype_mk _)
    continuous_subtype_val hB, ?_⟩
  refine hj.injective.image_injective ?_
  rw [image_image, ← hfS]
  rfl

end Tube

namespace Link

/-- The exterior of a tube of a link in the 3-sphere is connected. -/
theorem _root_.Knot.Tube.connectedSpace_exterior_link {L : Link (𝓡 3) S3 n} (T : Tube L) :
    ConnectedSpace ↥T.exterior := by
  have := L.pathConnectedSpace_complement_sphere
  exact (show Surjective T.exteriorRetraction from
    fun x => ⟨_, T.exteriorRetraction_exteriorInclusion x⟩).connectedSpace
      T.exteriorRetraction.continuous

/-- The exterior of a tube of a link with irreducible complement has no second homotopy. -/
theorem _root_.Knot.Tube.subsingleton_piTwo_exterior {L : Link (𝓡 3) S3 n} (T : Tube L)
    (hirr : Canon.IsIrreducible ↥L.complement) (x : ↥T.exterior) :
    Subsingleton (π_ 2 ↥T.exterior x) := by
  obtain ⟨cs, hsm, -⟩ := T.exists_linkExteriorAtlas
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior := cs
  have : IsManifold (𝓡∂ 3) ∞ ↥T.exterior := hsm
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  exact (T.isIrreducible_exterior hirr).subsingleton_piTwo T.isOrientableManifold_exterior_link x

/-- Every point of the complement of a link lies in the exterior of a tube. -/
theorem exists_tube_mem_exterior {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] {L : Link (𝓡 3) M n} (T : Tube L) {x : M} (hx : x ∈ L.complement) :
    ∃ T' : Tube L, x ∈ T'.exterior := by
  by_cases hT : x ∈ T.openTube
  · obtain ⟨i, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 hT
    have hw : w ≠ 0 := fun h => (L.mem_complement _).1 hx i t (by rw [h, T.core])
    have hc : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨T.scale ‖w‖ hc, fun h => ?_⟩
    have he : T.scale ‖w‖ hc i (t, (‖w‖ : ℂ)⁻¹ * w) = T i (t, w) := by
      rw [T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc)]
    rw [← he, Tube.apply_mem_openTube_iff, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hc] at h
    exact lt_irrefl _ h
  · exact ⟨T, hT⟩

/-- The complement of a link with irreducible complement has no second homotopy. -/
theorem subsingleton_piTwo_complement (L : Link (𝓡 3) S3 n) (T : Tube L)
    (hirr : Canon.IsIrreducible ↥L.complement) (x : ↥L.complement) :
    Subsingleton (π_ 2 ↥L.complement x) := by
  obtain ⟨T', hx⟩ := exists_tube_mem_exterior T x.2
  let y : ↥T'.exterior := ⟨x, hx⟩
  have hxy : T'.exteriorInclusion y = x := rfl
  -- push the loops into the exterior, keeping the base point
  suffices h : ∀ g : Ω^ (Fin 2) ↥L.complement x, GenLoop.Homotopic g GenLoop.const from
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ((h a).trans (h b).symm)⟩
  intro g
  let G : Ω^ (Fin 2) ↥T'.exterior y := ⟨T'.exteriorRetraction.comp g.1, fun t ht => by
    show T'.exteriorRetraction (g t) = y
    rw [GenLoop.boundary g t ht, ← hxy, T'.exteriorRetraction_exteriorInclusion]⟩
  obtain ⟨H⟩ : GenLoop.Homotopic G GenLoop.const := Quotient.exact
    ((T'.subsingleton_piTwo_exterior hirr y).elim (Quotient.mk _ G) (Quotient.mk _ GenLoop.const))
  let g' : Ω^ (Fin 2) ↥L.complement x :=
    ⟨T'.exteriorInclusion.comp G.1, fun t ht => congrArg T'.exteriorInclusion (G.2 t ht)⟩
  have h1 : GenLoop.Homotopic g g' :=
    ⟨{ toFun := fun q => T'.shrinkHomotopy (q.1, g q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun t => Subtype.ext (T'.shrink_zero _)
       map_one_left := fun t => rfl
       prop' := fun s t ht => by
         show T'.shrinkHomotopy (s, g t) = g t
         rw [GenLoop.boundary g t ht]
         exact Subtype.ext (T'.shrink_of_mem_exterior s.2.2 hx) }⟩
  have h2 : GenLoop.Homotopic g' GenLoop.const := ⟨H.compContinuousMap T'.exteriorInclusion⟩
  exact h1.trans h2

end Link

end Knot

end
