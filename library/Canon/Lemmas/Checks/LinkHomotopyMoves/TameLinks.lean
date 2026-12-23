/-
Tame links are ambient isotopic to closed polygons with equally many vertices.
-/
import Canon.Knot.Polygonal
import Canon.Lemmas.Checks.LinkHomotopyMoves.Sampling
import Canon.Lemmas.Knot.LinkAmbientOrient

/-!
# Tame links as polygons with given vertices

A polygonal link is a union of disjoint simple closed polygons.  It consists of the curves
`Checks.LinkHomotopyMoves.polygonLink w` for suitable vertices `w`, with the same number of vertices
on every component.  A link that an ambient isotopy carries to a polygonal link as a subset is
therefore isotopic to such curves, with the numbers and the directions of its components.

## Main results

* `Checks.LinkHomotopyMoves.exists_polygonLink`
* `Checks.LinkHomotopyMoves.exists_orderedLinkAmbientIsotopic_polygonLink`
-/

open Set Real AffineMap Knot

namespace Checks.LinkHomotopyMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A simple closed polygon is run through by a curve with given vertices. -/
theorem exists_polygonLink_one {K : Set E} (hK : IsPolygonal K) :
    ∃ (N : ℕ) (_ : NeZero N) (v : Unit × ZMod N → E), AreDisjointCircles (polygonLink v) ∧
      range (polygonLink v ()) = K := by
  obtain ⟨n, v, hv, rfl⟩ := hK
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hedge : ∀ (k : ℤ) (r : ℝ), 0 ≤ r → r ≤ 1 →
      polygonLink (N := n + 1) (fun z : Unit × ZMod (n + 1) => v z.2) ()
        ((k + r) / (n + 1 : ℕ) * (2 * π)) = polygonPath v ((k : ZMod (n + 1)), r) :=
    fun k r h0 h1 => polygonLink_edge _ () k h0 h1
  refine ⟨n + 1, inferInstance, fun z => v z.2, fun i j s t e => ⟨rfl, ?_⟩, ?_⟩
  · obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := n + 1) s
    obtain ⟨l, r', h0', h1', rfl⟩ := exists_edge_right (N := n + 1) t
    have h2 := @hv ((k : ZMod (n + 1)), r) ⟨mem_univ _, h0, h1⟩ ((l : ZMod (n + 1)), r')
      ⟨mem_univ _, h0', h1'⟩ ((hedge k r h0 h1.le).symm.trans (e.trans (hedge l r' h0' h1'.le)))
    obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (N := n + 1) (congrArg (fun z => z.1) h2) r
    have h3 : r = r' := congrArg (fun z => z.2) h2
    exact ⟨m, by rw [← h3]; linarith⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := n + 1) s
      exact ⟨((k : ZMod (n + 1)), r), ⟨mem_univ _, h0, h1⟩, (hedge k r h0 h1.le).symm⟩
    · rintro _ ⟨⟨k, r⟩, ⟨-, h0, h1⟩, rfl⟩
      obtain ⟨l, hl⟩ := ZMod.intCast_surjective (n := n + 1) k
      refine ⟨(l + r) / (n + 1 : ℕ) * (2 * π), ?_⟩
      rw [hedge l r h0 h1.le, hl]

/-- **Polygonal links.**  A polygonal link consists of closed polygons with equally many
vertices. -/
theorem exists_polygonLink {m : ℕ} {P : Set E} (hP : IsPolygonalLink P m) :
    ∃ (N : ℕ) (_ : NeZero N) (w : Fin m × ZMod N → E), AreDisjointCircles (polygonLink w) ∧
      ⋃ i, range (polygonLink w i) = P := by
  obtain ⟨K, hK, hdis, rfl⟩ := hP
  choose n hn v hv hvK using fun i => exists_polygonLink_one (hK i)
  have hN : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.2 fun i _ => (hn i).out⟩
  refine ⟨∏ i, n i, hN, samples (∏ i, n i) fun i => polygonLink (v i) (), ?_⟩
  have hsame : ∀ i, polygonLink (samples (∏ i, n i) fun i => polygonLink (v i) ()) i =
      polygonLink (v i) () := fun i =>
    congrFun (polygonLink_samples (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) (v i)) ()
  refine ⟨fun i j s t e => ?_, iUnion_congr fun i => by rw [hsame, hvK]⟩
  rw [hsame, hsame] at e
  have hij : i = j := by
    by_contra hij
    have h1 : polygonLink (v i) () s ∈ K i := hvK i ▸ mem_range_self s
    have h2 : polygonLink (v j) () t ∈ K j := hvK j ▸ mem_range_self t
    exact Set.disjoint_left.1 (hdis hij) h1 (e ▸ h2)
  subst hij
  exact ⟨rfl, (hv i () () s t e).2⟩

/-- The union of disjoint closed polygons without double points is a polygonal link. -/
theorem isPolygonalLink_polygonLink {m N : ℕ} [hN : NeZero N] {w : Fin m × ZMod N → E}
    (hw : AreDisjointCircles (polygonLink w)) :
    IsPolygonalLink (⋃ i, range (polygonLink w i)) m := by
  refine ⟨fun i => range (polygonLink w i), fun i => ?_, fun i j hij => ?_, rfl⟩
  · obtain _ | n := N
    · exact absurd rfl hN.out
    have hedge : ∀ (k : ℤ) (r : ℝ), 0 ≤ r → r ≤ 1 →
        polygonLink w i ((k + r) / (n + 1 : ℕ) * (2 * π)) =
          polygonPath (fun l : Fin (n + 1) => w (i, l)) ((k : ZMod (n + 1)), r) :=
      fun k r h0 h1 => polygonLink_edge w i k h0 h1
    refine ⟨n, fun l => w (i, l), ?_, Subset.antisymm ?_ ?_⟩
    · rintro ⟨k, r⟩ ⟨-, h0, h1⟩ ⟨l, r'⟩ ⟨-, h0', h1'⟩ e
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := n + 1) k
      obtain ⟨l, rfl⟩ := ZMod.intCast_surjective (n := n + 1) l
      obtain ⟨-, j, hj⟩ := hw i i _ _
        ((hedge k r h0 h1.le).trans (e.trans (hedge l r' h0' h1'.le).symm))
      obtain ⟨e1, e2⟩ := cast_eq_of_sub_eq (N := n + 1) h0 h1 h0' h1' hj
      exact Prod.ext e1 e2
    · rintro _ ⟨⟨k, r⟩, ⟨-, h0, h1⟩, rfl⟩
      obtain ⟨l, rfl⟩ := ZMod.intCast_surjective (n := n + 1) k
      exact ⟨(l + r) / (n + 1 : ℕ) * (2 * π), hedge l r h0 h1.le⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := n + 1) s
      exact ⟨((k : ZMod (n + 1)), r), ⟨mem_univ _, h0, h1⟩, (hedge k r h0 h1.le).symm⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    exact hij (hw j i t s e).1.symm

/-- **Tame links.**  Disjoint closed curves whose union is carried to a polygonal link by an ambient
isotopy are ambient isotopic, as ordered oriented links, to closed polygons. -/
theorem exists_orderedLinkAmbientIsotopic_polygonLink {m : ℕ} {γ : Fin m → ℝ → E}
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * π))
    (hγ : AreDisjointCircles γ) {P : Set E} (hP : IsPolygonalLink P m)
    (h : AmbientIsotopic (⋃ i, range (γ i)) P) :
    ∃ (N : ℕ) (_ : NeZero N) (w : Fin m × ZMod N → E), AreDisjointCircles (polygonLink w) ∧
      OrderedLinkAmbientIsotopic γ (polygonLink w) := by
  obtain ⟨N, hN, w, hw, rfl⟩ := exists_polygonLink hP
  obtain ⟨ε, g, σ, θ, hg, hθ, hgθ⟩ := exists_flip_orientedLinkAmbientIsotopic hc hp hγ
    (fun i => (arePolygons_polygonLink w).continuous i) (periodic_polygonLink w) hw h
  -- the polygons in the order and with the directions of the given curves
  let w' : Fin m × ZMod N → E := fun z =>
    w (σ.symm z.1, bif ε (σ.symm z.1) then -z.2 else z.2)
  have hw' : ∀ i t, polygonLink w' i t = polygonLink w (σ.symm i) (Link.flip (ε (σ.symm i)) t) := by
    intro i t
    obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N) t
    rw [polygonLink_edge w' i k h0 h1.le]
    cases hε : ε (σ.symm i)
    · rw [Link.flip_false, polygonLink_edge w _ k h0 h1.le]
      simp only [w', hε, cond_false]
    · have e : -((k + r) / N * (2 * π)) = (((-k - 1 : ℤ) : ℝ) + (1 - r)) / N * (2 * π) := by
        push_cast
        ring
      rw [Link.flip_true, e, polygonLink_edge w _ _ (by linarith) (by linarith),
        lineMap_apply_one_sub]
      have h2 : ((-k - 1 : ℤ) : ZMod N) = -((k : ZMod N) + 1) := by
        push_cast
        ring
      have h3 : -((k : ZMod N) + 1) + 1 = -(k : ZMod N) := by ring
      simp only [w', hε, cond_true, h2, h3]
  refine ⟨N, hN, w', fun i j s t e => ?_, g.symm, fun i => (θ (σ.symm i)).symm, isotopicB_symm hg,
    fun i t => ?_, fun i t => ?_⟩
  · rw [hw', hw'] at e
    obtain ⟨h1, k, hk⟩ := hw _ _ _ _ e
    have h2 := σ.symm.injective h1
    subst h2
    refine ⟨rfl, ?_⟩
    cases hε : ε (σ.symm i)
    · rw [hε, Link.flip_false, Link.flip_false] at hk
      exact ⟨k, hk⟩
    · rw [hε, Link.flip_true, Link.flip_true] at hk
      exact ⟨-k, by push_cast; linarith⟩
  · rw [OrderIso.symm_apply_eq, hθ, OrderIso.apply_symm_apply]
  · rw [hw', Homeomorph.symm_apply_eq, hgθ, OrderIso.apply_symm_apply, Equiv.apply_symm_apply]

end Checks.LinkHomotopyMoves
