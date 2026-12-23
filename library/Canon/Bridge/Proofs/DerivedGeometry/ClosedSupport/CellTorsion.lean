import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellConservative
import Canon.Lemmas.DerivedGeometry.ClosedSupport.TorsionBaseChange

/-!
# Torsion objects in the family of modules

An object of the modules over `R` is torsion at a function `c` exactly when its transport to the
point `R[t, e]`, `d e = c t - 1`, is zero.  Torsion is invariant under isomorphism and kept by
every transport, and an object torsion at functions generating the unit ideal is zero.

* `DerivedGeometry.isZeroVertex_transport_openPointIncl_iff`: the test for torsion.
* `DerivedGeometry.isTorsionAt_transport`: transports keep torsion.
* `DerivedGeometry.isZeroVertex_of_isTorsionAt`: the unit ideal.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat CommDGAlgCat

namespace DerivedGeometry

/-- Torsion passes to retracts on homology. -/
theorem DGModule.IsTorsionAt.of_maps {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M)
    (hgh : ∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n)
    {c : A.carrier} (hc : c ∈ A.deg 0) (hdc : A.d c = 0) (hN : N.IsTorsionAt c) :
    M.IsTorsionAt c := fun n z hz => by
  obtain ⟨j, hj⟩ := hN n _ (DGModule.map_mem_cycles g hz)
  refine ⟨j, ?_⟩
  have := sub_mem (DGModule.map_mem_boundaries h hj)
    (DGModule.smul_mem_boundaries (pow_mem_zero hc hdc j).1 (pow_mem_zero hc hdc j).2 (hgh n z hz))
  rwa [map_smul, smul_sub, sub_sub_cancel] at this

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Isomorphic objects are torsion at the same functions. -/
theorem isTorsionAt_fibreModule_of_iso
    {x y : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (i : SSet.hoObj x ≅ SSet.hoObj y) {c : zeroCycles R.1}
    (hx : (fibreModule x).toDGModule.IsTorsionAt c.1) :
    (fibreModule y).toDGModule.IsTorsionAt c.1 := by
  let j := (SSet.hoFunctor.map (moduleFibreIso (algebraVertex R)).hom).toFunctor.mapIso i
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract
    (x := (moduleFibreIso (algebraVertex R)).hom.app _ y)
    (y := (moduleFibreIso (algebraVertex R)).hom.app _ x)
    { i := j.inv, r := j.hom, retract := j.inv_hom_id }
  exact hx.of_maps g h hgh c.2.1 c.2.2

/-- **Transports keep torsion.** -/
theorem isTorsionAt_transport {φ : R.1 ⟶ S.1}
    {f : SSet.Edge (algebraVertex R) (algebraVertex S)} (hf : f.edge = (algebraEdge φ).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex S)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F) (c : zeroCycles R.1)
    {x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (hx : (fibreModule x).toDGModule.IsTorsionAt c.1) :
    (fibreModule (F.app _ x)).toDGModule.IsTorsionAt (zeroCyclesMap φ c).1 := by
  obtain ⟨i⟩ := nonempty_hoObj_iso_transport hf hF x
  refine isTorsionAt_fibreModule_of_iso i.symm ?_
  rw [fibreModule_fibreObject]
  exact isTorsionAt_baseChange φ c hx

/-- **An object is torsion at `c` exactly when its transport to `R[t, e]` is zero.** -/
theorem isZeroVertex_transport_openPointIncl_iff (c : zeroCycles R.1)
    {f : SSet.Edge (algebraVertex R) (algebraVertex ⟨openPoint c, isSemifree_openPoint R.2 c⟩)}
    (hf : f.edge = (algebraEdge (R := R) (S := ⟨openPoint c, isSemifree_openPoint R.2 c⟩)
      (openPointIncl c)).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex ⟨openPoint c, isSemifree_openPoint R.2 c⟩)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k)
        (algebraVertex ⟨openPoint c, isSemifree_openPoint R.2 c⟩) : SSet.{u + 1}) (F.app _ x) ↔
      (fibreModule x).toDGModule.IsTorsionAt c.1 :=
  (isZeroVertex_transport_iff hf hF x).trans (isAcyclic_baseChange_openPointIncl_iff c _)

/-- A zero object is torsion at every function. -/
theorem isTorsionAt_of_isZeroVertex
    {x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) x)
    (c : zeroCycles R.1) : (fibreModule x).toDGModule.IsTorsionAt c.1 :=
  ((isZeroVertex_moduleOne_iff x).1 hx).isTorsionAt c.1

/-- **An object torsion at functions generating the unit ideal of `H₀` is zero.** -/
theorem isZeroVertex_of_isTorsionAt {ι : Type*} {c : ι → zeroCycles R.1}
    (hc : Ideal.span (Set.range fun a => CommDGAlgCat.toZeroHomology R.1 (c a)) = ⊤)
    {x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ a, (fibreModule x).toDGModule.IsTorsionAt (c a).1) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) x :=
  (isZeroVertex_moduleOne_iff x).2 (DGModule.isAcyclic_of_span_eq_top hc hx)

end DerivedGeometry
