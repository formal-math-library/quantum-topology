import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.ReplacementBaseChange

/-!
# Replacements over resolved algebras of extensions of scalars

For a map `f` of discrete algebras, an invertible point over the target and a quasi-isomorphism of
complexes of comodules, a semilinear map between semifree replacements over the resolved algebras
that covers the map of extensions of scalars given by this data becomes a quasi-isomorphism after
base change.

## Main results

* `DerivedGeometry.ComoduleComplex.quasiIsomorphisms_baseChangeLift_replacement`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

section Resolution

variable {k : Type u} [Field k] [CharZero k]

/-- The resolution of a discrete algebra maps onto it in each degree. -/
theorem exists_resolutionProj_eq (A : CommAlgCat.{u} k) (n : ℤ)
    (b : (CommDGAlgCat.ofAlgebra k A).obj.carrier)
    (hb : b ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg n) :
    ∃ a ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.deg n,
      (resolutionProj (CommDGAlgCat.ofAlgebra k A)).hom.toAlgHom a = b :=
  CellExtension.Factorization.exists_proj_eq (fromGround _)
    (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc) n b hb

/-- Cycles in the kernel of the resolution of a discrete algebra bound in it. -/
theorem exists_resolutionProj_primitive (A : CommAlgCat.{u} k) (m : ℤ)
    (a : (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.carrier)
    (ha : a ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.deg (m - 1))
    (h : (resolutionProj (CommDGAlgCat.ofAlgebra k A)).hom.toAlgHom a = 0)
    (hda : (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.d a = 0) :
    ∃ c ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.deg m,
      (resolutionProj (CommDGAlgCat.ofAlgebra k A)).hom.toAlgHom c = 0 ∧
        (semifreeResolution (CommDGAlgCat.ofAlgebra k A)).obj.d c = a := by
  obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround _)
    groundAlgebra_deg_eq_zero (m - 1) a ha h hda
  exact ⟨c, (sub_add_cancel m 1) ▸ hc, hc₀, hdc⟩

end Resolution

namespace ComoduleComplex

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [Bialgebra k H]
  {M N : ComoduleComplex k H} {R S : CommAlgCat.{u} k}

/-- A semilinear map of replacements covering a twisted quasi-isomorphism becomes one after base
change. -/
theorem quasiIsomorphisms_baseChangeLift_replacement (f : R ⟶ S)
    {u : M.toDGModule ⟶ N.toDGModule}
    (hu : DGModule.quasiIsomorphisms (groundAlgebra k).obj u) {g g' : H →ₐ[k] S}
    (h : WithConv.toConv g' * WithConv.toConv g = 1)
    (h' : WithConv.toConv g * WithConv.toConv g' = 1)
    {P : SemifreeModule (semifreeResolution (CommDGAlgCat.ofAlgebra k R)).obj}
    {Q : DGModule (semifreeResolution (CommDGAlgCat.ofAlgebra k S)).obj}
    {p : P.toDGModule ⟶
      (M.extension R).restrictScalars (resolutionProj (CommDGAlgCat.ofAlgebra k R)).hom}
    (hp : DGModule.quasiIsomorphisms _ p)
    {q : Q ⟶ (N.extension S).restrictScalars (resolutionProj (CommDGAlgCat.ofAlgebra k S)).hom}
    (hq : DGModule.quasiIsomorphisms _ q)
    {G : P.toDGModule ⟶
      Q.restrictScalars (resolutionMap (CommDGAlgCat.ofAlgebraMap f.hom)).hom}
    {T : M.extension R ⟶ (N.extension S).restrictScalars (CommDGAlgCat.ofAlgebraMap f.hom).hom}
    (hT : ∀ x, T.toLinearMap (M.toExtension R x) = N.twist g (u.toLinearMap x))
    (comm : ∀ i, q.toLinearMap (G.toLinearMap (P.gen i).val) =
      T.toLinearMap (p.toLinearMap (P.gen i).val)) :
    DGModule.quasiIsomorphisms (semifreeResolution (CommDGAlgCat.ofAlgebra k S)).obj
      (DGModule.baseChangeLift (resolutionMap (CommDGAlgCat.ofAlgebraMap f.hom)).hom G) :=
  DGModule.quasiIsomorphisms_baseChangeLift_of_square
    (congrArg InducedCategory.Hom.hom (resolutionMap_proj (CommDGAlgCat.ofAlgebraMap f.hom)))
    (exists_resolutionProj_eq R) (exists_resolutionProj_primitive R)
    (exists_resolutionProj_eq S) (exists_resolutionProj_primitive S)
    (M := M.model.baseChange (unitMap R)) hp hq comm
    (quasiIsomorphisms_baseChangeLift_twist u hu h h' f hT)

end ComoduleComplex

end DerivedGeometry
