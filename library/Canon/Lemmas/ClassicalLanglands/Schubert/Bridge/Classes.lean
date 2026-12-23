/-
Classes modulo coroots in the lattice model.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.UpperBound
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SemiInfinite

/-!
# Classes modulo coroots

A property of coweights that only depends on the class modulo coroots cuts out an ind-closed set
of loops, the union of the cells, or of the semi-infinite orbits, of the coweights with it.  The
union of the semi-infinite orbits below `l` is the set of the bound by upper half spaces in the
class of `l`.

## Main definitions

* `HopfAlgebra.CellDatum.classSet`: the loops in the cells of the coweights with a property.

## Main results

* `HopfAlgebra.WeightRep.isIndClosed_classSet`: it is ind-closed.
* `HopfAlgebra.WeightRep.mem_semiOrbitLE_iff`: the union below a coweight.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u v w

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (b : D.P.Base) [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

/-- The loops in the cells of the coweights with a property. -/
def classSet (p : Y → Prop) : Set (LoopGroup k H k) :=
  {g | ∃ x, p x ∧ g ∈ (D.iwahoriDatum b).cell x}

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] (hsurj : Function.Surjective D.torus)
  {p : Y → Prop} (hp : ∀ x y, y - x ∈ b.corootLattice → p x → p y)
include V hsurj hp

/-- The class set reads semi-infinite orbits as it reads cells. -/
theorem mem_classSet_iff {g : LoopGroup k H k} {η : Y} (hg : g ∈ D.semiOrbit b η) :
    g ∈ D.classSet b p ↔ p η := by
  refine ⟨fun ⟨x, hx, hgx⟩ => hp x η (V.sub_mem_corootLattice_of_mem_cell b hsurj hgx hg) hx,
    fun hη => ?_⟩
  obtain ⟨x, hx⟩ := (D.iwahoriDatum b).exists_cell g
  refine ⟨x, hp η x ?_ hη, hx⟩
  rw [← neg_sub]
  exact neg_mem (V.sub_mem_corootLattice_of_mem_cell b hsurj hx hg)

/-- The class set is ind-closed. -/
theorem isIndClosed_classSet : V.IsIndClosed (D.classSet b p) := by
  classical
  refine ⟨fun g ⟨x, hx, hg⟩ c hc => ⟨x, hx, ?_⟩, fun N e => ?_⟩
  · obtain ⟨i, hi, c', hc', rfl⟩ := (D.mem_cell_iff b).1 hg
    exact (D.mem_cell_iff b).2 ⟨i, hi, c' * c, mul_mem hc' hc, by group⟩
  choose F hF using fun x : Y => V.exists_isClosedSet_cells b hsurj x
  set s := (V.finite_setOf_cell_inter_band b hsurj N e).toFinset.filter p
  have heq : D.classSet b p ∩ V.band N e = ⋃ x ∈ s, D.cells b (F x) ∩ V.band N e := by
    ext g
    simp only [Set.mem_iUnion₂, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨⟨x, hx, hg⟩, hgb⟩
      exact ⟨x, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨g, hg, hgb⟩, hx⟩,
        ⟨x, (hF x).2.1, hg⟩, hgb⟩
    · rintro ⟨x, hxs, ⟨z, hz, hgz⟩, hgb⟩
      exact ⟨⟨z, hp x z ((hF x).2.2 z hz) (Finset.mem_filter.1 hxs).2, hgz⟩, hgb⟩
  rw [heq]
  exact V.isClosedSet_biUnion (e := e) s _ (fun x _ => (hF x).1.inter_band V b N e)
    fun _ _ g hg => hg.2.2

omit hp in
/-- The union below `l` is the bound by upper half spaces in the class of `l`. -/
theorem mem_semiOrbitLE_iff {g : LoopGroup k H k} {η l : Y} (hg : g ∈ D.semiOrbit b η) :
    g ∈ D.semiOrbitLE b l ↔
      V.IsBelow b l η ∧ g ∈ D.classSet b (fun x => x - l ∈ b.corootLattice) := by
  rw [V.mem_classSet_iff b hsurj (fun x y h hx => ?_) hg]
  · refine ⟨fun ⟨η', hη', hg'⟩ => ?_, fun ⟨h, hlat⟩ =>
      ⟨η, (V.isBelow_iff b hsurj hlat).1 h, hg⟩⟩
    obtain rfl := D.semiOrbit_unique b hsurj hg hg'
    have hlat : η - l ∈ b.corootLattice := by
      rw [← neg_sub]
      exact neg_mem (corootCone_le_corootLattice b hη')
    exact ⟨(V.isBelow_iff b hsurj hlat).2 hη', hlat⟩
  · simpa using add_mem h hx

end HopfAlgebra.WeightRep
