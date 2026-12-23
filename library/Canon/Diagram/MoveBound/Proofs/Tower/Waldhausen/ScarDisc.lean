/-
A bounded compressing disc off scars.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Main
import Canon.Diagram.MoveBound.Proofs.Tower.PushOff
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport

/-!
# A compressing disc off scars

Scars are marked triangles of the boundary of a list that make up finitely many disjoint closed
sets with push neighbourhoods in the boundary, such as discs.  When the boundary is compressible
there is an essential null curve off the scars, so a bounded spanning disc off their edges.  Its
rim is connected and essential, so it lies in no open triangle and is off the scars.

## Main definitions

* `LowDimensionalTopology.Tower.scarSet`, `LowDimensionalTopology.Tower.IsScarring`.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_off_scars`: the flat disc.
-/

open Set Topology
open Canon Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}

/-- The points supported in one of the marked sets of labels. -/
def scarSet (d : ℕ × List (List ℕ)) (G : Finset (Finset (Fin (d.1 + 1)))) :
    Set (tetrahedraSpace d) :=
  {p | ∃ s ∈ G, ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s}

/-- The marked sets are faces of members with at most three labels, their points lie in the
boundary, and there they make up disjoint closed sets with push neighbourhoods. -/
structure IsScarring (d : ℕ × List (List ℕ)) (G : Finset (Finset (Fin (d.1 + 1)))) : Prop where
  card_le : ∀ s ∈ G, s.card ≤ 3
  exists_member : ∀ s ∈ G, ∃ l ∈ d.2, ∀ i ∈ s, (i : ℕ) ∈ l
  subset_boundary : scarSet d G ⊆ manifoldBoundary 3 (tetrahedraSpace d)
  exists_parts : ∃ (n : ℕ) (E : Fin n → Set (manifoldBoundary 3 (tetrahedraSpace d))),
    (∀ k, IsClosed (E k)) ∧ Pairwise (fun k l => Disjoint (E k) (E l)) ∧
      (∀ k, HasPushNhds (E k)) ∧ Subtype.val ⁻¹' scarSet d G = ⋃ k, E k

/-- The edges of the marked sets as pairs of labels. -/
def scarPairs (d : ℕ × List (List ℕ)) (G : Finset (Finset (Fin (d.1 + 1)))) : List (ℕ × ℕ) :=
  (G.biUnion fun s => s ×ˢ s).toList.map fun q => ((q.1 : ℕ), (q.2 : ℕ))

/-- The lines of the edges of the marked sets lie in the scars. -/
theorem avoidedLines_scarPairs_subset :
    Subtype.val ⁻¹' avoidedLines (d.1 + 1) (scarPairs d G) ⊆ scarSet d G := by
  rintro p ⟨q, hq, hp⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
  obtain ⟨s, hs, hm⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hab)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hm
  exact ⟨s, hs, fun i hi => (hp i hi).elim (fun e => Fin.ext e ▸ ha) fun e => Fin.ext e ▸ hb⟩

/-- A point supported in two labels at most of a marked set lies on a line of the marked edges. -/
theorem mem_avoidedLines_scarPairs {s t : Finset (Fin (d.1 + 1))} (hs : s ∈ G) (hts : t ⊆ s)
    (ht : t.card ≤ 2) {p : tetrahedraSpace d}
    (hp : ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ t) :
    (p : Fin (d.1 + 1) → ℝ) ∈ avoidedLines (d.1 + 1) (scarPairs d G) := by
  classical
  obtain ⟨a, b, ha, hb, hsub⟩ : ∃ a b, a ∈ t ∧ b ∈ t ∧ t ⊆ {a, b} := by
    interval_cases h : t.card
    · obtain ⟨l, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 p.2
      have h0 : ∀ i, (p : Fin (d.1 + 1) → ℝ) i = 0 := fun i => not_not.1 fun hi => by
        simpa [Finset.card_eq_zero.1 h] using hp i hi
      simp [h0] at h1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, by simp⟩
  refine ⟨((a : ℕ), (b : ℕ)), List.mem_map.2 ⟨(a, b), Finset.mem_toList.2
    (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_product.2 ⟨hts ha, hts hb⟩⟩), rfl⟩, fun i hi => ?_⟩
  simpa [Fin.ext_iff] using hsub (hp i hi)

/-- A point of the boundary of a listed manifold has weight at three labels at most. -/
theorem exists_three_of_mem_boundary
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) {p : tetrahedraSpace d}
    (hp : p ∈ manifoldBoundary 3 (tetrahedraSpace d)) :
    ∃ s : Finset (Fin (d.1 + 1)), s.card ≤ 3 ∧ ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s := by
  classical
  have := compactSpace_tetrahedraSpace (d := d)
  set T := listTriangulation d
  set x := T.spaceHomeo.symm p with hx
  have hxb : (x : Fin _ → ℝ) ∈ plBoundary 3 T.geometricComplex.space :=
    (T.mem_plBoundary_iff hM x).2 (by rwa [hx, Homeomorph.apply_symm_apply])
  obtain ⟨F, hF, hxF⟩ :=
    Canon.Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary
      (T.isPLManifoldSet_geometricComplex hM) hxb
  refine ⟨F.image labelAt, Finset.card_image_le.trans ?_, fun i hi => ?_⟩
  · obtain ⟨s, -, -, h3⟩ := (TetraComplex.mem_triangles _).1 hF.1
    exact h3.le
  · obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 p.2
    obtain ⟨k, rfl⟩ := exists_labelAt_eq hl (Finset.mem_filter.1
      (by_contra fun hn => hi (hpl.2 i hn))).2
    refine Finset.mem_image_of_mem labelAt (by_contra fun hk => hi ?_)
    have := hxF.2 k hk
    exact this

/-- **A spanning disc off the edges of scars is off the scars.** -/
theorem disjoint_scarSet_of_spanning (hG : IsScarring d G) {D : Set (tetrahedraSpace d)}
    (hD : IsSpanningDisc D)
    (hoff : ∀ p ∈ D, (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) (scarPairs d G)) :
    Disjoint D (scarSet d G) := by
  classical
  obtain ⟨⟨hM, -⟩, -, -, c, -, hrange, hn⟩ := hD
  refine disjoint_left.2 fun p hpD ⟨s, hs, hps⟩ => ?_
  -- off the lines a point of the scar has weight on the whole of a triangle
  have hfull : ∀ q ∈ D, (∀ i, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s) →
      ∀ i ∈ s, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 := fun q hq hqs i hi hqi => by
    refine hoff q hq (mem_avoidedLines_scarPairs hs (Finset.erase_subset i s) ?_ fun j hj =>
      Finset.mem_erase.2 ⟨fun e => hj (e ▸ hqi), hqs j hj⟩)
    rw [Finset.card_erase_of_mem hi]
    have := hG.card_le s hs
    omega
  obtain ⟨z₀, hz₀⟩ : (⟨p, hG.subset_boundary ⟨s, hs, hps⟩⟩ :
      manifoldBoundary 3 (tetrahedraSpace d)) ∈ range c := hrange.superset hpD
  have hcD : ∀ z, (c z).1 ∈ D := fun z => hrange.subset ⟨z, rfl⟩
  -- the rim stays in the open triangle
  set A := {z | ∀ i, ((c z).1 : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s} with hA
  have hcont : ∀ i, Continuous fun z => ((c z).1 : Fin (d.1 + 1) → ℝ) i := fun i =>
    (continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp c.continuous))
  have hclosed : IsClosed A := by
    rw [hA, show {z | ∀ i, ((c z).1 : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s} =
      ⋂ i ∈ {i | i ∉ s}, {z | ((c z).1 : Fin (d.1 + 1) → ℝ) i = 0} by
        ext z
        simp only [mem_iInter, mem_ofPred_eq]
        exact forall_congr' fun i => ⟨fun h hi => not_not.1 fun h' => hi (h h'),
          fun h hi => not_not.1 fun hi' => hi (h hi')⟩]
    exact isClosed_biInter fun i _ => isClosed_eq (hcont i) continuous_const
  have hopen : IsOpen A := by
    have e : A = ⋂ i ∈ s, {z | ((c z).1 : Fin (d.1 + 1) → ℝ) i ≠ 0} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h => hfull _ (hcD z) h, fun h i hi => ?_⟩
      obtain ⟨s', hs', hsub⟩ := exists_three_of_mem_boundary hM (c z).2
      have hp0 : ∀ j ∈ s, (p : Fin (d.1 + 1) → ℝ) j ≠ 0 := hfull p hpD hps
      have h3 : 3 ≤ s.card := by
        by_contra hlt
        exact hoff p hpD (mem_avoidedLines_scarPairs hs subset_rfl (by omega) hps)
      have : s = s' := Finset.eq_of_subset_of_card_le (fun j hj => hsub j (h j hj))
        (le_trans ‹s'.card ≤ 3› h3)
      exact this ▸ hsub i hi
    rw [e]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (hcont i) continuous_const
  have : ConnectedSpace Circle := inferInstance
  have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨z₀, by
    show ∀ i, ((c z₀).1 : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ s
    rw [hz₀]
    exact hps⟩
  -- so it is null-homotopic along segments
  obtain ⟨l, hl, hsl⟩ := hG.exists_member s hs
  have hq : ∀ q : unitInterval × Circle, ∀ i, i ∉ s →
      ((1 - (q.1 : ℝ)) • ((c q.2).1 : Fin (d.1 + 1) → ℝ) + (q.1 : ℝ) • p.1) i = 0 :=
    fun q i hi => by
      have h1 : ((c q.2).1 : Fin (d.1 + 1) → ℝ) i = 0 :=
        not_not.1 fun h => hi ((huniv.symm.subset (mem_univ q.2) : q.2 ∈ A) i h)
      simp [h1, not_not.1 fun h => hi (hps i h)]
  have hmem : ∀ q : unitInterval × Circle,
      (1 - (q.1 : ℝ)) • ((c q.2).1 : Fin (d.1 + 1) → ℝ) + (q.1 : ℝ) • p.1 ∈ tetrahedraSpace d :=
    fun q => by
      obtain ⟨_, -, h1, -⟩ := mem_iUnion₂.1 (c q.2).1.2
      obtain ⟨_, -, h2, -⟩ := mem_iUnion₂.1 p.2
      refine mem_iUnion₂.2 ⟨l, hl, (convex_stdSimplex ℝ _) h1 h2 (sub_nonneg.2 q.1.2.2) q.1.2.1
        (sub_add_cancel 1 _), fun i hi => hq q i fun his => hi ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hsl i his⟩
  let H : C(unitInterval × Circle, manifoldBoundary 3 (tetrahedraSpace d)) :=
    ⟨fun q => ⟨⟨_, hmem q⟩, hG.subset_boundary ⟨s, hs, fun i hi =>
      by_contra fun his => hi (hq q i his)⟩⟩, by fun_prop⟩
  exact hn ⟨⟨p, hG.subset_boundary ⟨s, hs, hps⟩⟩, ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp [H]))
    map_one_left := fun z => Subtype.ext (Subtype.ext (by simp [H])) }⟩⟩

/-- **A bounded compressing disc off scars.**  A connected listed manifold without involutions in
its group whose boundary is compressible has flat numbers, at most exponential in its tetrahedra,
whose surface is a properly embedded essential disc off given scars. -/
theorem exists_disc_off_scars (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hG : IsScarring d G)
    (hcomp : ¬ Canon.IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace d))) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧
      IsEssentialDisc (flatSet V y) ∧ Canon.IsProperlyEmbeddedSurface (flatSet V y) ∧
      Disjoint (flatSet V y) (scarSet d G) := by
  obtain ⟨x, hx⟩ := not_forall.1 hcomp
  obtain ⟨γ₀, -, hγ₀, hnull₀⟩ := exists_circleMap_of_not_injective _ hx
  obtain ⟨n, E, hEc, hEd, hEp, hEU⟩ := hG.exists_parts
  obtain ⟨γ, hγE, hγ, hnull⟩ := exists_circleMap_off Finset.univ (E := E) (fun k _ => hEc k)
    (fun k _ l _ hkl => hEd hkl) (fun k _ => hEp k) _ hγ₀ hnull₀
  have hγz : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) (scarPairs d G) :=
    fun t ht => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hEU.subset
        (show γ t ∈ Subtype.val ⁻¹' scarSet d G from avoidedLines_scarPairs_subset ht))
      exact hγE t k (Finset.mem_univ k) hk
  obtain ⟨D, v, hD, hDv, hbound, hoff⟩ := exists_spanning_disc_off hd hX hno
    (avoidedLines_scarPairs_subset.trans hG.subset_boundary) hγz hγ hnull
  obtain ⟨V, y, φ, hV, hy, hle, hess, hsupp, himg⟩ := exists_bounded_flat_disc hd hX hD hDv hbound
  refine ⟨V, y, hV, hy, hle, hess, himg ▸ hD.2.1.image φ, himg ▸ ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨s, hs, hps⟩
  exact disjoint_left.1 (disjoint_scarSet_of_spanning hG hD hoff) hp
    ⟨s, hs, fun i hi => hps i fun h => hi ((hsupp p i).1 h)⟩

end LowDimensionalTopology.Tower
