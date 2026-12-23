/-
The operation of a planar arc diagram on the dotted cobordisms of degree `0` and on the formal
complexes over them.
-/
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.DottedPlanar
import Canon.BarNatan.DottedShifted
import Canon.Lemmas.BarNatan.DottedPlanarFunctor

/-!
# The operation of a planar arc diagram on complexes of dotted cobordisms

A planar arc diagram `D` acts on smoothings, by placing them into its holes, and on the
morphisms of the categories `Cob³•/l` of dotted cobordisms modulo the local relations, by
placing them into the cylinders over its holes (`BarNatan.ArcDiagram.dotlMap`).  This operation
adds the degrees of homogeneous morphisms, so it sends morphisms of degree `0` between smoothings
with degree shifts to a morphism of degree `0` between the glued smoothings, when these are
given the sum of the shifts.  The resulting functor between the categories
`BarNatan.ShiftedDotted` is additive in each hole, and acts on the formal complexes over them
in the manner of a tensor product of complexes.

## Main definitions

* `BarNatan.ArcDiagram.shiftedDotOp`: the functor
  `(∀ i, ShiftedDotted R (ks i)) ⥤ ShiftedDotted R k` of a planar arc diagram.
* `BarNatan.PlanarArcDiagram.dottedComplexOp`: the operation of a planar arc diagram on the
  formal complexes over the dotted cobordisms of degree `0`.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R]

/-- The operation of a planar arc diagram sends morphisms of degree `0` between shifted
smoothings, one in each hole, to a morphism of degree `0` from the glued smoothing of the
sources to the glued smoothing of the targets, each with the sum of the shifts: planar
composition adds degrees. -/
theorem ArcDiagram.dotlMap_mem_shiftedHom {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, FormalShift (Cob3Dotl R (ks i))} (f : ∀ i, (X i).obj ⟶ (Y i).obj)
    (hf : ∀ i, f i ∈ Cob3Dotl.shiftedHom R (X i) (Y i)) :
    D.dotlMap R hD f ∈ Cob3Dotl.shiftedHom R
      ⟨Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i).obj), ∑ i, (X i).shift⟩
      ⟨Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (Y i).obj), ∑ i, (Y i).shift⟩ := by
  have h := D.dotlMap_mem_homDeg R hD (fun i => (X i).shift - (Y i).shift) f fun i =>
    Cob3Dotl.homogeneous_eq_homDeg (R := R) _ _ _ ▸ hf i
  rw [Finset.sum_sub_distrib, ← Cob3Dotl.homogeneous_eq_homDeg] at h
  exact h

/-- The operation of a planar arc diagram `D` on the categories of the dotted cobordisms of
degree `0` between smoothings with degree shifts: the functor from the product of the categories
`ShiftedDotted R (ks i)` of the holes of `D` to `ShiftedDotted R k` that sends a family of
shifted smoothings `Oᵢ{mᵢ}` to the smoothing obtained by placing the `Oᵢ` into the holes of `D`,
shifted by the sum of the `mᵢ`, and a family of morphisms of degree `0` to the morphism obtained
by placing them into the cylinders over the holes of `D`, which has degree `0` because planar
composition adds degrees. -/
noncomputable def ArcDiagram.shiftedDotOp {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, ShiftedDotted R (ks i)) ⥤ ShiftedDotted R k where
  obj X := ShiftedDotted.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i).obj.obj)
    (∑ i, (X i).obj.shift)
  map f := ShiftedDotted.homMk R (D.dotlMap R hD fun i => (f i).hom)
    (D.dotlMap_mem_shiftedHom hD _ fun i => (f i).property)
  map_id X := WideSubcategory.hom_ext _ (D.dotlMap_id R hD fun i => (X i).obj.obj)
  map_comp f g := WideSubcategory.hom_ext _
    (D.dotlMap_comp R hD (fun i => (f i).hom) fun i => (g i).hom)

/-- The complex that a planar wiring diagram `D` makes of formal complexes `Ω i` over the formal
direct sums of shifted smoothings and dotted cobordisms of degree `0`, one for every hole: the
formal complex formed like a tensor product of complexes from the operation
`D.shiftedDotOp hD` of `D` on the categories `ShiftedDotted`. -/
noncomputable def ArcDiagram.dottedComplexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) : Kom (Mat_ (ShiftedDotted R k)) :=
  complexOperation (D.shiftedDotOp hD) Ω

/-- The **operation of a planar arc diagram on formal complexes of dotted cobordisms**, the
complex `D(Ω₁, …, Ω_d)` over `Cob³•/l` with its gradings: for a planar arc diagram `D` with `d`
holes, the hole `i` with `ks i` marked points and the outer circle with `k`, and formal complexes
`Ω i` over the formal direct sums of objects of `ShiftedDotted R (ks i)`, the smoothings with
degree shifts and the dotted cobordisms of degree `0` modulo the local relations, it is the
formal complex over the formal direct sums of objects of `ShiftedDotted R k` formed like a
tensor product of complexes.

* The chain object in degree `r` is the formal direct sum of the objects
  `D(Ω₁^{r₁}, …, Ω_d^{r_d})` over all multidegrees with `r₁ + ⋯ + r_d = r`, where `D` is applied
  to formal direct sums summand by summand: it places the smoothings `Oᵢ` of shifted smoothings
  `Oᵢ{mᵢ}` into its holes, and the smoothing obtained is shifted by the sum of the `mᵢ`.
* On the summand of multidegree `(r₁, …, r_d)` the differential is the sum over the holes `i`
  of `(-1)^(r₁ + ⋯ + r_{i-1})` times `D` applied to the differential of `Ω i` in the hole `i`
  and to identities in the other holes, where `D` is applied to matrices of morphisms entry by
  entry, placing dotted cobordisms into the cylinders over its holes.

The diagram enters through its wiring diagram only, that is, through the arcs between its marked
points and the number of its closed arcs: dotted cobordisms are abstract surfaces with dots, for
which the regions in which the closed arcs of `D` and its pieces not joined to the rest lie play
no role.

Convention: this is the operation of Section 5 formed over the dotted cobordisms of degree `0` of Sections 10.3 and 11.2, over any commutative ring; multidegrees with a zero chain object are left out of the sums; all differentials would be zero if the prescribed maps did not compose to zero, which they do.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def PlanarArcDiagram.dottedComplexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    Kom (Mat_ (ShiftedDotted R k)) :=
  D.toArcDiagram.dottedComplexOp D.planar Ω

end BarNatan
