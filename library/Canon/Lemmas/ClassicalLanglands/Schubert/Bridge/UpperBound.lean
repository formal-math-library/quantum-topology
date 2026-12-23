/-
Closed subfunctors of `LG/L⁺G` bounding semi-infinite orbits from above.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.ColumnBound
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightSymmetry

/-!
# Upper bounds on semi-infinite orbits

The bounds on column minors at the upper half spaces of all dominant coweights give a closed
subfunctor of `LG/L⁺G` whose `k`-points are the semi-infinite orbits `S_ν` with partial sums of
exponents at most those of `l`.  Within a class modulo coroots these are the `S_ν` with `ν ≤ l`.

## Main results

* `HopfAlgebra.WeightRep.exists_subfunctor_isBelow`: the closed subfunctor of `IsBelow l`.
* `HopfAlgebra.WeightRep.isBelow_iff`: the meaning within a class.
-/

noncomputable section

open CategoryTheory
open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup IsClosedLoopCondition loopQuotientPoint loopQuotient
  IsClosedSubfunctor)

universe u v w

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base)

/-- The partial sums of the exponents of `ν` over the weights in upper half spaces of dominant
coweights are at most those of `l`. -/
def IsBelow (l ν : Y) : Prop :=
  ∀ y, b.IsDominantCoweight y → ∀ c : ℤ, ∑ q with c ≤ V.exps y q, V.exps (ν - l) q ≤ 0

/-- The exponents of a difference. -/
theorem exps_sub (y z : Y) (q : Fin n) : V.exps (y - z) q = V.exps y q - V.exps z q :=
  map_sub _ _ _

variable [Finite ι] [D.P.IsReduced] [NeZero (2 : k)]

/-- Being below `l` is a closed condition on the `k`-points. -/
theorem exists_subfunctor_isBelow (l : Y) :
    ∃ Z : Subfunctor (loopQuotient k H), IsClosedSubfunctor Z ∧
      ∀ u ∈ D.loopUnipotent b, ∀ (ν : Y) (a : ArcGroup k H k),
        loopQuotientPoint k H (CommAlgCat.of k k)
            (u * D.tpow (ofAdd ν) * ArcGroup.toLoopGroup k H k a) ∈ Z.obj (CommAlgCat.of k k) ↔
          V.IsBelow b l ν := by
  obtain ⟨Z, hZ, hmem⟩ := IsClosedLoopCondition.exists_subfunctor
    (IsClosedLoopCondition.forall_index fun p : {y : Y // b.IsDominantCoweight y} × ℤ =>
      V.isClosedLoopCondition_hasColumnBound (fun q : {q // p.2 ≤ V.exps p.1.1 q} => q.1)
        (-∑ q with p.2 ≤ V.exps p.1.1 q, V.exps l q))
    (fun R g a h p => V.hasColumnBound_mul_arc _ _ R g a (h p))
  refine ⟨Z, hZ, fun u hu ν a => (hmem _ _).trans ?_⟩
  refine ⟨fun h y hy c => ?_, fun h p => (V.hasColumnBound_iff b p.1.2 _ _ hu a).2 ?_⟩
  · have h1 : ∑ q with c ≤ V.exps y q, V.exps ν q ≤
        -(-∑ q with c ≤ V.exps y q, V.exps l q) :=
      (V.hasColumnBound_iff b hy _ _ hu a).1 (h ⟨⟨y, hy⟩, c⟩)
    simp only [exps_sub, Finset.sum_sub_distrib]
    omega
  · have h1 := h p.1.1 p.1.2 p.2
    simp only [exps_sub, Finset.sum_sub_distrib] at h1
    omega

variable (hsurj : Function.Surjective D.torus)

omit [NeZero (2 : k)] in
include hsurj in
/-- Within a class modulo coroots being below means being smaller. -/
theorem isBelow_iff {l ν : Y} (h : ν - l ∈ b.corootLattice) :
    V.IsBelow b l ν ↔ l - ν ∈ b.corootCone := by
  refine ⟨fun hb => ?_, fun hc y hy c => ?_⟩
  · rw [← neg_sub]
    refine V.neg_mem_corootCone b hsurj ?_ hb
    rwa [b.span_int_coroot_support]
  · have h1 := V.sum_exps_nonneg b hc hy c
    simp only [exps_sub, Finset.sum_sub_distrib] at h1 ⊢
    omega

end HopfAlgebra.WeightRep
