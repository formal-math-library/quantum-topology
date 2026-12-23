/-
Contractibility of the realisation of a diagram on the cube from its two-vertex parts in one
direction.
-/
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.Burnside.CubeRestrictCofibre
import Canon.Lemmas.Topology.CollapseExtension

/-!
# Dévissage of a diagram on the cube along one coordinate

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n` whose parts
form cofibre sequences, and let `i` be a coordinate. The vertices of the cube come in pairs
`{v, w}`, where `v` has the coordinate `i` equal to `1` and `w` is `v` with this coordinate set
to `0`. If the part of the realisation of `G` over every such pair is contractible, so is the
realisation of `G`, and so is its part over every convex set of vertices that is a union of
pairs.

The proof is an induction on the number of vertices of the set `S`. A pair of `S` whose first
vertex has the least number of coordinates `1` is closed in `S` under the morphisms of the
cube, so that the part over the pair, the part over `S` and the part over the rest of `S` form
a cofibre sequence, whose outer terms are contractible.

## Main definitions

* `Burnside.CubePlus.restrictHocolimUnivHomeomorph`: the part of the realisation over the set
  of all vertices is the realisation.

## Main results

* `Burnside.Cube.isForwardClosedIn_pair`: a pair of least weight is closed under the morphisms.
* `Burnside.CubePlus.exists_contraction_restrictHocolim_of_pairs`: the part of the realisation
  over a convex union of pairs is contractible.
* `Burnside.CubePlus.exists_contraction_hocolim_extend_of_pairs`: the realisation is
  contractible.
* `Burnside.SpatialRefinement.hasCofibreSequences_diagram`: the parts of the realisation of a
  spatial refinement form cofibre sequences.
-/

universe u w

open CategoryTheory HomotopyCoherentDiagram Topology unitInterval

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- The pair of a vertex `v` whose coordinate `i` is `1` and of the vertex `v` with this
coordinate set to `0` consists of the vertices with the coordinates of `v` away from `i`. -/
theorem pair_eq_setOf {v : Cube n} {i : Fin n} (hv : v.vertex i = true) :
    ({v, ⟨Function.update v.vertex i false⟩} : Set (Cube n)) =
      {w | ∀ j, j ≠ i → w.vertex j = v.vertex j} := by
  ext w
  constructor
  · rintro (rfl | rfl)
    · exact fun _ _ => rfl
    · exact fun j hj => Function.update_of_ne hj _ _
  · intro hw
    obtain ⟨w⟩ := w
    obtain ⟨v⟩ := v
    cases hwi : w i
    · refine Or.inr (congrArg Cube.mk (funext fun j => ?_))
      by_cases hj : j = i
      · rw [hj, Function.update_self, hwi]
      · rw [Function.update_of_ne hj]
        exact hw j hj
    · refine Or.inl (congrArg Cube.mk (funext fun j => ?_))
      by_cases hj : j = i
      · rw [hj, hwi]
        exact hv.symm
      · exact hw j hj

/-- **A pair of least weight is closed under the morphisms.** Let `S` be a set of vertices of
the cube that contains, with a vertex, the vertices obtained by changing its coordinate `i`.
Let `v` be a vertex of `S` whose coordinate `i` is `1` and which has the least number of
coordinates `1` among these. Then every morphism from `v`, or from `v` with the coordinate `i`
set to `0`, to a vertex of `S` ends at one of these two vertices. -/
theorem isForwardClosedIn_pair {S : Set (Cube n)} {i : Fin n}
    (hsat : ∀ w ∈ S, ∀ b, (⟨Function.update w.vertex i b⟩ : Cube n) ∈ S) {v : Cube n}
    (hvS : v ∈ S) (hv : v.vertex i = true)
    (hmin : ∀ w ∈ S, w.vertex i = true → v.weight ≤ w.weight) :
    IsForwardClosedIn ({v, ⟨Function.update v.vertex i false⟩} : Set (Cube n)) S := by
  rw [pair_eq_setOf hv]
  refine ⟨fun w hw => ?_, fun x y hxy hx hy j hj => ?_⟩
  · rw [← pair_eq_setOf hv] at hw
    rcases hw with rfl | rfl
    · exact hvS
    · exact hsat v hvS false
  · obtain ⟨f⟩ := hxy
    have hle : ∀ l, (Function.update y.vertex i true) l ≤ v.vertex l := fun l => by
      by_cases hl : l = i
      · rw [hl, Function.update_self, hv]
      · rw [Function.update_of_ne hl, ← hx l hl]
        exact f.down.down l
    have g : v ⟶ (⟨Function.update y.vertex i true⟩ : Cube n) := ⟨⟨hle⟩⟩
    have hw := hmin _ (hsat y hy true) (Function.update_self i true y.vertex)
    have heq : v = (⟨Function.update y.vertex i true⟩ : Cube n) := by
      by_contra hne
      exact absurd (weight_lt_of_hom g fun h => absurd h hne) (not_lt.2 hw)
    have hj' := congrArg (fun u : Cube n => u.vertex j) heq
    exact ((Function.update_of_ne hj true y.vertex).symm.trans hj'.symm)

end Cube

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

/-- The part of the realisation of a diagram on the cube over the set of all vertices is the
realisation: the homotopy colimit of the extension of the diagram to `2^n_+`. -/
noncomputable def restrictHocolimUnivHomeomorph :
    (restrictHocolim G Set.univ isConvex_univ).right ≃ₜ (Hocolim (extend G)).right :=
  hocolimHomeomorph (G.restrict Set.univ isConvex_univ) G
    (fun v => RestrictSpace.homeomorphOfMem (Set.mem_univ v)) (fun _ => rfl)
    fun p t a => (restrictMap_of_mem G p (Set.mem_univ _) (Set.mem_univ _) t a).symm

/-- The homeomorphism between the part of the realisation over all vertices and the realisation
keeps the base points. -/
theorem restrictHocolimUnivHomeomorph_pt :
    restrictHocolimUnivHomeomorph G (restrictHocolim G Set.univ isConvex_univ).pt =
      (Hocolim (extend G)).pt :=
  rfl

/-- **The part of the realisation over a convex union of pairs is contractible.** Let `G` be a
diagram on the cube `2^n` whose parts form cofibre sequences and `i` a coordinate such that the
part of the realisation of `G` over every pair of a vertex with the coordinate `i` equal to `1`
and of the same vertex with this coordinate set to `0` is contracted to its base point by a
homotopy fixing the base point. Then so is the part over every convex set of vertices that
contains, with a vertex, the vertices obtained by changing its coordinate `i`. -/
theorem exists_contraction_restrictHocolim_of_pairs (i : Fin n) (hcof : HasCofibreSequences G)
    (hlayer : ∀ (v w : Cube n) (hS : IsConvex ({v, w} : Set (Cube n))), v.vertex i = true →
      w.vertex = Function.update v.vertex i false →
      ∃ K : C(I × (restrictHocolim G {v, w} hS).right, (restrictHocolim G {v, w} hS).right),
        (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (restrictHocolim G {v, w} hS).pt) ∧
          ∀ u, K (u, (restrictHocolim G {v, w} hS).pt) = (restrictHocolim G {v, w} hS).pt)
    (S : Set (Cube n)) (hS : IsConvex S)
    (hsat : ∀ w ∈ S, ∀ b, (⟨Function.update w.vertex i b⟩ : Cube n) ∈ S) :
    ∃ K : C(I × (restrictHocolim G S hS).right, (restrictHocolim G S hS).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (restrictHocolim G S hS).pt) ∧
        ∀ u, K (u, (restrictHocolim G S hS).pt) = (restrictHocolim G S hS).pt := by
  have hempty : ∀ hE : IsConvex (∅ : Set (Cube n)),
      ∃ K : C(I × (restrictHocolim G ∅ hE).right, (restrictHocolim G ∅ hE).right),
        (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (restrictHocolim G ∅ hE).pt) ∧
          ∀ u, K (u, (restrictHocolim G ∅ hE).pt) = (restrictHocolim G ∅ hE).pt := fun hE =>
    ⟨⟨fun z => z.2, continuous_snd⟩, fun _ => rfl,
      fun _ => (subsingleton_restrictHocolim_empty G hE).elim _ _, fun _ => rfl⟩
  suffices key : ∀ (m : ℕ) (S : Set (Cube n)) (hS : IsConvex S),
      (∀ w ∈ S, ∀ b, (⟨Function.update w.vertex i b⟩ : Cube n) ∈ S) → S.ncard ≤ m →
      ∃ K : C(I × (restrictHocolim G S hS).right, (restrictHocolim G S hS).right),
        (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (restrictHocolim G S hS).pt) ∧
          ∀ u, K (u, (restrictHocolim G S hS).pt) = (restrictHocolim G S hS).pt from
    key S.ncard S hS hsat le_rfl
  intro m
  induction m with
  | zero =>
    intro S hS _ hm
    obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).1 (Nat.le_zero.1 hm)
    exact hempty hS
  | succ m ih =>
    intro S hS hsat hm
    rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact hempty hS
    -- a vertex of `S` with the coordinate `i` equal to `1` and of least weight
    obtain ⟨v, ⟨hvS, hv⟩, hmin⟩ := Set.exists_min_image {w | w ∈ S ∧ w.vertex i = true}
      Cube.weight (Set.toFinite _)
      ⟨⟨Function.update w₀.vertex i true⟩, hsat w₀ hw₀ true,
        (Function.update_self i true w₀.vertex : Function.update w₀.vertex i true i = true)⟩
    have hfc := Cube.isForwardClosedIn_pair hsat hvS hv fun w hw hwi => hmin w ⟨hw, hwi⟩
    have hT := hfc.isConvex hS
    have hU := hfc.isConvex_diff hS
    obtain ⟨hi, hA, hc⟩ := hcof _ S _ hT hS hU hfc.isRestrictable hfc.isRestrictable_diff
      hfc.1 rfl
    -- the rest of `S` is a smaller union of pairs
    have hsatU : ∀ w ∈ S \ ({v, ⟨Function.update v.vertex i false⟩} : Set (Cube n)), ∀ b,
        (⟨Function.update w.vertex i b⟩ : Cube n) ∈
          S \ ({v, ⟨Function.update v.vertex i false⟩} : Set (Cube n)) := by
      intro w hw b
      refine ⟨hsat w hw.1 b, fun hmem => hw.2 ?_⟩
      rw [Cube.pair_eq_setOf hv] at hmem ⊢
      exact fun j hj => (Function.update_of_ne hj b w.vertex).symm.trans (hmem j hj)
    have hcard : (S \ ({v, ⟨Function.update v.vertex i false⟩} : Set (Cube n))).ncard ≤ m := by
      have hlt := Set.ncard_lt_ncard (s := S \ ({v, ⟨Function.update v.vertex i false⟩} :
        Set (Cube n))) (t := S)
        ⟨Set.sdiff_subset, fun h => (h hvS).2 (Set.mem_insert v _)⟩ (Set.toFinite S)
      omega
    obtain ⟨K, hK0, hK1, hKb⟩ := hlayer v ⟨Function.update v.vertex i false⟩ hT hv rfl
    obtain ⟨L, hL0, hL1, hLb⟩ := ih _ hU hsatU hcard
    exact exists_contraction_of_collapse _ hi (restrictHocolimMap_pt G hT hS _) hA _ hc
      (restrictHocolimMap_pt G hS hU _) K hK0 hK1 hKb L hL0 hL1 hLb

/-- **Dévissage along a coordinate.** Let `G` be a diagram on the cube `2^n` whose parts form
cofibre sequences and `i` a coordinate such that the part of the realisation of `G` over every
pair of a vertex with the coordinate `i` equal to `1` and of the same vertex with this
coordinate set to `0` is contracted to its base point by a homotopy fixing the base point.
Then the realisation of `G`, the homotopy colimit of the extension of `G` to `2^n_+`, is
contracted to its base point by a homotopy fixing the base point. -/
theorem exists_contraction_hocolim_extend_of_pairs (i : Fin n) (hcof : HasCofibreSequences G)
    (hlayer : ∀ (v w : Cube n) (hS : IsConvex ({v, w} : Set (Cube n))), v.vertex i = true →
      w.vertex = Function.update v.vertex i false →
      ∃ K : C(I × (restrictHocolim G {v, w} hS).right, (restrictHocolim G {v, w} hS).right),
        (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (restrictHocolim G {v, w} hS).pt) ∧
          ∀ u, K (u, (restrictHocolim G {v, w} hS).pt) = (restrictHocolim G {v, w} hS).pt) :
    ∃ K : C(I × (Hocolim (extend G)).right, (Hocolim (extend G)).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (Hocolim (extend G)).pt) ∧
        ∀ u, K (u, (Hocolim (extend G)).pt) = (Hocolim (extend G)).pt := by
  obtain ⟨K, hK0, hK1, hKb⟩ := exists_contraction_restrictHocolim_of_pairs G i hcof hlayer
    Set.univ isConvex_univ fun _ _ _ => Set.mem_univ _
  let e := restrictHocolimUnivHomeomorph G
  refine ⟨⟨fun z => e (K (z.1, e.symm z.2)), by fun_prop⟩, fun z => ?_, fun z => ?_, fun u => ?_⟩
  · change e (K (0, e.symm z)) = z
    rw [hK0, e.apply_symm_apply]
  · change e (K (1, e.symm z)) = _
    rw [hK1]
    rfl
  · change e (K (u, e.symm (Hocolim (extend G)).pt)) = _
    rw [← restrictHocolimUnivHomeomorph_pt G, e.symm_apply_apply, hKb]

end CubePlus

namespace SpatialRefinement

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- The parts of the realisation of a spatial refinement of a diagram on the cube in the
Burnside category form cofibre sequences: the wedges of spheres are compact Hausdorff spaces
with cofibred base points. -/
theorem hasCofibreSequences_diagram (R : SpatialRefinement F k) :
    CubePlus.HasCofibreSequences R.diagram :=
  haveI := compactSpace_wedge F k
  CubePlus.hasCofibreSequences R.diagram fun _ => BoxMap.Wedge.cofibred_singleton_base

end SpatialRefinement

end Burnside
