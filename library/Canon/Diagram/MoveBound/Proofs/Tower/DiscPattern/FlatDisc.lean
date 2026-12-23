/-
A flat properly embedded disc as a piecewise linear disc of bounded size.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.FlatDiscs
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListedRim
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc

/-!
# Flat discs as piecewise linear discs

The flat surface of numbers of at most `w` is the union of boundedly many hulls of four points.
When it is a properly embedded disc of the listed space it is a piecewise linear proper disc.

## Main results

* `LowDimensionalTopology.Tower.exists_hulls_flatSet`: the hulls.
* `LowDimensionalTopology.Tower.plBoundary_tetrahedraSpace`: the two boundaries of a listed manifold.
* `LowDimensionalTopology.Tower.exists_isPLDiscIn_of_flat`: the disc.
-/

open Set Metric Topology Canon Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {τ : Type} [Fintype τ] {V : τ → Fin 4 → Fin (d.1 + 1)}
  {y : τ × Fin 10 → ℕ} {w : ℕ}

/-- The flat surface of numbers of at most `w` is the union of few hulls of four points. -/
theorem exists_hulls_flatSet (hw : ∀ i, y i ≤ w)
    (hmem : ∀ t, ∀ v ∈ stdSimplex ℝ (Fin 4), placeMap V t v ∈ tetrahedraSpace d) :
    ∃ (m : ℕ) (Q : Fin m → Fin 4 → Fin (d.1 + 1) → ℝ),
      m ≤ Fintype.card τ * (7 * w * 200 ^ 12) ∧
      Subtype.val '' flatSet V y = ⋃ i, convexHull ℝ (range (Q i)) := by
  classical
  choose f hf using fun t => exists_discLevel_affine (x := y) (t := t)
  obtain ⟨α, c, hα⟩ := exists_affineMap_corners fun i : Fin 4 => (Pi.single i 1 : Fin 4 → ℝ)
  rw [convexHull_range_single] at hα
  let I := Σ t : τ, Σ k : Fin 7, Fin (y (t, k.castLE (by norm_num)))
  have hslice : ∀ p : I, ∃ s ≤ 200 ^ 12, ∃ T : Fin s → Fin 4 → Fin (d.1 + 1) → ℝ,
      placeMap V p.1 '' (stdSimplex ℝ (Fin 4) ∩
        {v | discLevel y p.1 p.2.1 v - ((p.2.2 : ℕ) + 1) = 0}) =
      ⋃ i, convexHull ℝ (range (T i)) := fun p => by
    obtain ⟨s, hs, T, hT⟩ := isPolyhedronWith_slice c
      ((f p.1 p.2.1 - AffineMap.const ℝ (Fin 4 → ℝ) (((p.2.2 : ℕ) : ℝ) + 1)).comp α)
    refine ⟨s, hs, fun i j => placeMap V p.1 (α (T i j)), ?_⟩
    rw [← hα, ← image_inter_preimage, ← image_comp]
    have hset : α ⁻¹' {v | discLevel y p.1 p.2.1 v - ((p.2.2 : ℕ) + 1) = 0} =
        {x | ((f p.1 p.2.1 - AffineMap.const ℝ (Fin 4 → ℝ) (((p.2.2 : ℕ) : ℝ) + 1)).comp α) x
          = 0} := by
      ext x
      simp [hf]
    rw [hset, hT, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_comp, α.image_convexHull, ← range_comp,
      ← LinearMap.coe_toAffineMap (f := placeMap V p.1), AffineMap.image_convexHull, ← range_comp]
    rfl
  choose s hs T hT using hslice
  let e := Fintype.equivFin (Σ p : I, Fin (s p))
  refine ⟨_, fun i => T (e.symm i).1 (e.symm i).2, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => hs p).trans ?_
    rw [smul_eq_mul, Finset.card_univ, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (7 * w) fun t _ => ?_).trans
      (by rw [smul_eq_mul, Finset.card_univ])
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ w fun k _ => ?_).trans (by simp)
    rw [Fintype.card_fin]
    exact hw _
  · ext z
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨t, v, ⟨k, j, hj, he⟩, hv⟩, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hT ⟨t, k, ⟨j, hj⟩⟩).subset
        ⟨v, ⟨v.2, mem_singleton_iff.1 he⟩, hv⟩)
      exact ⟨e ⟨_, i⟩, by rwa [Equiv.symm_apply_apply]⟩
    · rintro ⟨i, hi⟩
      obtain ⟨v, ⟨hv, he⟩, rfl⟩ := (hT _).symm.subset (mem_iUnion_of_mem _ hi)
      exact ⟨⟨_, hmem _ v hv⟩, ⟨_, ⟨v, hv⟩, ⟨_, _, (e.symm i).1.2.2.2,
        mem_singleton_iff.2 he⟩, rfl⟩, rfl⟩

/-- The boundary of a listed manifold as a polyhedron is its boundary. -/
theorem plBoundary_tetrahedraSpace
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) :
    plBoundary 3 (tetrahedraSpace d) =
      Subtype.val '' manifoldBoundary 3 (tetrahedraSpace d) := by
  ext p
  constructor
  · exact fun hp => ⟨⟨p, hp.1⟩,
      (mem_plBoundary_iff_mem_manifoldBoundary (isPLManifoldSet_tetrahedraSpace hM) ⟨p, hp.1⟩).1 hp,
      rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (mem_plBoundary_iff_mem_manifoldBoundary (isPLManifoldSet_tetrahedraSpace hM) q).2 hq

/-- The rim of a disc that is a polyhedron runs in the edges. -/
theorem rim_subset_edges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {δ : C((closedBall (0 : ℂ) 1), K.space)} (hδ : Function.Bijective δ) :
    (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} ⊆
      ⋃ e ∈ {e ∈ K.faces | e.card ≤ 2}, convexHull ℝ (e : Set E) := by
  classical
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K (δ z).2
  refine mem_iUnion₂.2 ⟨s, ⟨hs, not_lt.1 fun hlt => ?_⟩, openFace_subset_convexHull s hzs⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hlt
  obtain ⟨u, hu, hu1, hux⟩ := hzs
  -- a flat piece of plane in the open face
  let δab : E → ℝ := fun p => (if p = b then (1 : ℝ) else 0) - if p = a then 1 else 0
  let δac : E → ℝ := fun p => (if p = c then (1 : ℝ) else 0) - if p = a then 1 else 0
  let U : ℂ → E → ℝ := fun v p => u p + v.re * δab p + v.im * δac p
  let π : ℂ → E := fun v => ∑ p ∈ s, U v p • p
  let W : Set ℂ := {v | ∀ p ∈ s, 0 < U v p}
  have hsumab : ∑ p ∈ s, δab p = 0 := by
    simp [δab, Finset.sum_sub_distrib, ha, hb]
  have hsumac : ∑ p ∈ s, δac p = 0 := by
    simp [δac, Finset.sum_sub_distrib, ha, hc]
  have hsum : ∀ v, ∑ p ∈ s, U v p = 1 := fun v => by
    simp [U, Finset.sum_add_distrib, ← Finset.mul_sum, hsumab, hsumac, hu1]
  have hW : IsOpen W := by
    rw [show W = ⋂ p ∈ s, {v | 0 < U v p} by ext v; simp [W]]
    exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (by fun_prop)
  have h0 : (0 : ℂ) ∈ W := fun p hp => by simpa [U] using hu p hp
  have hmaps : MapsTo π W (range fun z => (δ z : E)) := fun v hv => by
    obtain ⟨q, hq⟩ := hδ.2 ⟨π v, openFace_subset_space hs ⟨U v, hv, hsum v, rfl⟩⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  have hinj : InjOn π W := fun v _ v' _ h => by
    have hz : ∀ p ∈ s, U v p - U v' p = 0 := by
      intro p hp
      refine (affineIndependent_iff.1 (K.indep hs)) Finset.univ
        (fun q : s => U v q - U v' q) ?_ ?_ ⟨p, hp⟩ (Finset.mem_univ _)
      · rw [Finset.univ_eq_attach, Finset.sum_attach s fun q => U v q - U v' q,
          Finset.sum_sub_distrib, hsum, hsum, sub_self]
      · rw [Finset.univ_eq_attach, Finset.sum_attach s fun q => (U v q - U v' q) • q]
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 h
    refine Complex.ext ?_ ?_
    · have := hz b hb
      simp [U, δab, δac, hab.symm, hbc] at this
      linarith
    · have := hz c hc
      simp [U, δab, δac, hac.symm, hbc.symm] at this
      linarith
  refine notMem_rim_of_plane (δ := δ) hδ.1 hW (by fun_prop : Continuous π).continuousOn hinj
    hmaps h0 ⟨z, hz, ?_⟩
  simp [π, U, hux]

/-- **A flat properly embedded disc is a piecewise linear proper disc of few hulls.** -/
theorem exists_isPLDiscIn_of_flat
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    (hmem : ∀ t, ∀ v ∈ stdSimplex ℝ (Fin 4), placeMap V t v ∈ tetrahedraSpace d)
    (hw : ∀ i, y i ≤ w) (hD : Manifold3.IsProperDisc (flatSet V y))
    {R : Set (Fin (d.1 + 1) → ℝ)}
    (hR : ∀ p ∈ flatSet V y, p ∈ manifoldBoundary 3 (tetrahedraSpace d) →
      (p : Fin (d.1 + 1) → ℝ) ∈ R) :
    ∃ (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
      (Q : Fin m → Fin 4 → Fin (d.1 + 1) → ℝ),
      IsPLDiscIn (tetrahedraSpace d) R j ∧
      j '' plSphere 1 = Subtype.val '' (flatSet V y ∩ manifoldBoundary 3 (tetrahedraSpace d)) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i)) ∧
      m ≤ Fintype.card τ * (7 * w * 200 ^ 12) := by
  classical
  obtain ⟨m, Q, hm, hQ⟩ := exists_hulls_flatSet hw hmem
  obtain ⟨T, -, hT, hcap, hun, -⟩ := exists_complex_of_hulls (d := 4)
    (fun i => Finset.univ.image (Q i))
    (fun i => Finset.card_image_le.trans (Finset.card_fin 4).le)
    (fun i : Empty => i.elim)
  let K : Geometry.SimplicialComplex ℝ (Fin (d.1 + 1) → ℝ) :=
    { faces := T
      isRelLowerSet_faces := fun s hs => ⟨(hT s hs).1, fun u hu hne => (hT s hs).2.2.2.1 u hu hne⟩
      indep := fun hs => (hT _ hs).2.2.1
      inter_subset_convexHull := fun hs hu => hcap _ hs _ hu }
  have hspace : K.space = Subtype.val '' flatSet V y := by
    rw [hQ]
    refine Eq.trans ?_ (hun.symm.trans (iUnion_congr fun i => by
      rw [Finset.coe_image, Finset.coe_univ, image_univ]))
    ext p
    simp [Geometry.SimplicialComplex.mem_space_iff, K]
  obtain ⟨g, hg, hgD, hgb⟩ := hD
  have hgK : ∀ z, ((g z : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) ∈ K.space := fun z =>
    hspace.symm ▸ mem_image_of_mem _ (hgD ▸ mem_range_self z)
  let δ : C((closedBall (0 : ℂ) 1), K.space) :=
    ⟨fun z => ⟨_, hgK z⟩, (continuous_subtype_val.comp hg.continuous).subtype_mk _⟩
  have hδ : Function.Bijective δ := by
    refine ⟨fun a b h => hg.injective (Subtype.ext (congrArg Subtype.val h :)), fun p => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hspace.subset p.2
    obtain ⟨z, rfl⟩ := hgD.symm.subset hq
    exact ⟨z, Subtype.ext hqp⟩
  have hrange : (range fun z => (δ z : Fin (d.1 + 1) → ℝ)) = Subtype.val '' flatSet V y := by
    rw [← hgD, ← range_comp]
    rfl
  have hK2 : TopManifold.IsTopologicalManifold 2 K.space :=
    (TopManifold.isTopologicalManifold_complexClosedBall).of_homeomorph
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective δ hδ) δ.continuous)
  obtain ⟨j, hj, hjr⟩ := exists_bijOn_plBall_of_disc hK2 T.finite_toSet hδ.1 (rim_subset_edges hδ)
  rw [hrange] at hj
  have hrim : j '' plSphere 1 =
      Subtype.val '' (flatSet V y ∩ manifoldBoundary 3 (tetrahedraSpace d)) := by
    rw [hjr, ← TopManifold.boundary_eq_other_of_other hM]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨g z, ⟨hgD ▸ mem_range_self z, (hgb.superset hz : _)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hgD.symm.subset hq
      exact ⟨z, hgb.subset hqb, rfl⟩
  refine ⟨j, m, Q, ⟨hj.isPiecewiseAffineOn, hj.bijOn.injOn, fun x hx => ?_, ?_, ?_⟩, hrim,
    hj.bijOn.image_eq.trans hQ, hm⟩
  · obtain ⟨q, -, hq⟩ := hj.bijOn.mapsTo hx
    exact hq ▸ q.2
  · rw [hj.bijOn.image_eq, hrim, plBoundary_tetrahedraSpace hM,
      image_inter Subtype.val_injective]
  · rw [hrim]
    rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
    exact hR q hq hqb

end LowDimensionalTopology.Tower
