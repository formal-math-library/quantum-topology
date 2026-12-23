/-
Dotted cobordisms placed into the holes of a planar arc diagram: dots as handles, identities,
composition and degree.
-/
import Canon.BarNatan.DottedPlanar
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.PlanarMapId

/-!
# Planar composition of dotted cobordisms

Replacing every dot by `N` handles (`BarNatan.DottedCobordism.weigh N`) commutes with the
operation of a planar arc diagram: the dots of a glued component are the dots of its pieces, and
each of them lowers the weight of the component by `2 * N`.  Since the cobordisms `C.weigh N`
determine the dotted cobordism `C`, the laws of the planar composition of cobordisms pass to
dotted cobordisms.

## Main results

* `BarNatan.ArcDiagram.weigh_dotMap`: replacing dots by handles commutes with planar
  composition.
* `BarNatan.ArcDiagram.toCobordism_dotMap`, `BarNatan.ArcDiagram.dotMap_ofCobordism`: forgetting
  the dots, and cobordisms without dots.
* `BarNatan.ArcDiagram.dotMap_id`, `BarNatan.ArcDiagram.dotMap_comp`: planar composition of
  dotted cobordisms preserves identities and composition.
* `BarNatan.ArcDiagram.deg_dotMap`: the degree is additive under planar composition.
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' O'' : ∀ i, Smoothing (ks i)}

/-- The weight of a glued component of the cobordisms `(C i).weigh N`: each dot of the component
lowers it by `2 * N`. -/
theorem mapWeight_weigh (D : ArcDiagram ι ks k) (N : ℕ) (C : ∀ i, DottedCobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O')) :
    D.mapWeight (fun i => (C i).weigh N) K =
      D.mapWeight (fun i => (C i).toCobordism) K - 2 * N * (D.mapDots C K : ℕ) := by
  have h : ∀ i, ∀ r ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈ K).image
      (C i).toCobordism.cls,
      partWeight (O i) (O' i) (r.sup ((C i).weigh N).genus) r =
        partWeight (O i) (O' i) (r.sup (C i).toCobordism.genus) r -
          2 * N * (r.sup (C i).dots : ℕ) := by
    intro i r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    exact DottedCobordism.partWeight_weigh N (C i) p
  unfold mapDots
  change ∑ i, (∑ r ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈ K).image
      (C i).toCobordism.cls, partWeight (O i) (O' i) (r.sup ((C i).weigh N).genus) r) = _
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (h i)]
  unfold mapWeight
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The genus of a glued component of the cobordisms `(C i).weigh N` in a planar arc diagram:
each dot of the component adds `N` handles. -/
theorem mapGenus_weigh (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (N : ℕ)
    (C : ∀ i, DottedCobordism (O i) (O' i)) (u : D.MapVertex O O') :
    D.mapGenus (fun i => (C i).weigh N) (D.mapCls (fun i => (C i).toCobordism) u) =
      D.mapGenus (fun i => (C i).toCobordism) (D.mapCls (fun i => (C i).toCobordism) u) +
        N * D.mapDots C (D.mapCls (fun i => (C i).toCobordism) u) := by
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  have h1 := D.two_mul_mapGenus t ht (hD.smoothing_pair O) (hD.smoothing_pair O')
    (fun i => (C i).weigh N) u
  have h2 := D.two_mul_mapGenus t ht (hD.smoothing_pair O) (hD.smoothing_pair O')
    (fun i => (C i).toCobordism) u
  have h3 := D.mapWeight_weigh N C (D.mapCls (fun i => (C i).toCobordism) u)
  have h4 : D.mapCls (fun i => (C i).weigh N) u = D.mapCls (fun i => (C i).toCobordism) u := rfl
  rw [h4, h3] at h1
  have h5 : (2 : ℤ) * N * (D.mapDots C (D.mapCls (fun i => (C i).toCobordism) u) : ℕ) =
      2 * ((N * D.mapDots C (D.mapCls (fun i => (C i).toCobordism) u) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h5] at h1
  omega

/-- **Replacing dots by handles commutes with planar composition**: the dotted cobordisms `C i`
placed into the holes of a planar arc diagram, with every dot replaced by `N` handles, are the
cobordisms `(C i).weigh N` placed into the holes. -/
theorem weigh_dotMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (N : ℕ)
    (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (D.dotMap C).weigh N = D.map fun i => (C i).weigh N := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
  · exact (D.mapGenus_weigh hD N C (D.outPort O O' x)).symm
  · change (∑ i, (C i).closed).map (fun c : ℕ × ℕ => c.1 + N * c.2) =
      ∑ i, (C i).closed.map fun c : ℕ × ℕ => c.1 + N * c.2
    exact map_sum (Multiset.mapAddMonoidHom fun c : ℕ × ℕ => c.1 + N * c.2) _ _

/-- Forgetting the dots commutes with planar composition. -/
theorem toCobordism_dotMap (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (D.dotMap C).toCobordism = D.map fun i => (C i).toCobordism := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_
  change (∑ i, (C i).closed).map Prod.fst = ∑ i, (C i).closed.map Prod.fst
  exact map_sum (Multiset.mapAddMonoidHom Prod.fst) _ _

/-- Cobordisms without dots placed into the holes of an arc diagram form the cobordism glued
from them, without dots. -/
theorem dotMap_ofCobordism (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) :
    D.dotMap (fun i => DottedCobordism.ofCobordism (C i)) =
      DottedCobordism.ofCobordism (D.map C) := by
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) ?_
  · change D.mapDots (fun i => DottedCobordism.ofCobordism (C i)) _ = 0
    unfold mapDots
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    exact Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
  · change ∑ i, (C i).closed.map (fun g => (g, 0)) = (∑ i, (C i).closed).map fun g => (g, 0)
    exact (map_sum (Multiset.mapAddMonoidHom fun g : ℕ => (g, 0)) _ _).symm

/-- **Planar composition of dotted cobordisms preserves identities.**  Placing the product
cobordisms `O i × I` into the holes of a planar arc diagram `D` gives the product cobordism of
the smoothing `D.smoothing O`. -/
theorem dotMap_id (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    D.dotMap (fun i => DottedCobordism.id (O i)) = DottedCobordism.id (D.smoothing O) :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [D.weigh_dotMap hD, DottedCobordism.weigh_id]
    exact (congrArg D.map (funext fun i => DottedCobordism.weigh_id N (O i))).trans
      (D.map_id (hD.smoothing_pair O))

/-- **The interchange law of planar and vertical composition of dotted cobordisms.**  In a
planar arc diagram, placing the composites of the dotted cobordisms `C i` and `C' i` into the
holes gives the composite of the dotted cobordism with the `C i` in the holes and the dotted
cobordism with the `C' i` in the holes. -/
theorem dotMap_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (C : ∀ i, DottedCobordism (O i) (O' i)) (C' : ∀ i, DottedCobordism (O' i) (O'' i)) :
    D.dotMap (fun i => (C i).comp (C' i)) = (D.dotMap C).comp (D.dotMap C') :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
    rw [D.weigh_dotMap hD, DottedCobordism.weigh_comp, D.weigh_dotMap hD, D.weigh_dotMap hD]
    exact (congrArg D.map (funext fun i => DottedCobordism.weigh_comp N (C i) (C' i))).trans
      (D.map_comp t ht (hD.smoothing_pair O) (hD.smoothing_pair O') (hD.smoothing_pair O'') _ _)

/-- The degree of dotted cobordisms, in the form with handles, is additive under planar
composition. -/
theorem degree_dotMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (D.dotMap C).degree = ∑ i, (C i).degree := by
  unfold DottedCobordism.degree
  rw [D.weigh_dotMap hD, D.degree_map hD]

/-- **The degree of dotted cobordisms is additive under planar operations**: the dotted
cobordism obtained by placing the dotted cobordisms `C i` into the cylinders over the holes of a
planar arc diagram has degree the sum of the degrees of the `C i`, every dot counting `-2`. -/
theorem deg_dotMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (D.dotMap C).deg = ∑ i, (C i).deg := by
  rw [DottedCobordism.deg_eq_degree, D.degree_dotMap hD]
  exact Finset.sum_congr rfl fun i _ => ((C i).deg_eq_degree).symm

end ArcDiagram

end BarNatan
