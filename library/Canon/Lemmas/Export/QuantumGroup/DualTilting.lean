/-
Duals of filtered modules over a Hopf algebra with a pivotal element.
-/
import Canon.Lemmas.Tilting.DualTilting

/-!
# Duals of filtrations by duals

Over a Hopf algebra with a pivotal element a finite-dimensional module is isomorphic to its
double dual.  So the dual of a finite-dimensional module filtered by duals of members of a family
is filtered by the members themselves (`Export.HasFiltration.of_dual`).  For the family of Weyl
modules this turns a dual Weyl filtration of `X` into a Weyl filtration of `X*`.
-/

noncomputable section

open Tilting

namespace Export

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, Module A (W i)] [∀ i, IsScalarTower k A (W i)]
  {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- For a pivotal element, a finite-dimensional module is isomorphic to its double dual as a
module over the Hopf algebra. -/
theorem nonempty_linearEquiv_doubleDual {g : A} (hg : Hopf.IsPivotalElem k g) {M : Type*}
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Module.Finite k M] :
    letI := dualModule k A M
    haveI := isScalarTower_dualModule k A M
    letI := dualModule k A (Module.Dual k M)
    Nonempty (M ≃ₗ[A] Module.Dual k (Module.Dual k M)) := by
  let _ := dualModule k A M
  have := isScalarTower_dualModule k A M
  let _ := dualModule k A (Module.Dual k M)
  exact ⟨{ (doubleDualEquiv hg (Algebra.lsmul k k M)).toAddEquiv with
    map_smul' := fun a m => (isRepHom_doubleDualEquiv hg (Algebra.lsmul k k M)).apply a m }⟩

/-- If there is a pivotal element, the dual of a finite-dimensional module with a filtration by
duals of members of a family has a filtration by members of the family. -/
theorem HasFiltration.of_dual {g : A} (hg : Hopf.IsPivotalElem k g) [Module.Finite k V]
    (h : letI : ∀ i, Module A (Module.Dual k (W i)) := fun i => dualModule k A (W i)
      HasFiltration A (fun i => Module.Dual k (W i)) V) :
    letI := dualModule k A V
    HasFiltration A W (Module.Dual k V) := by
  let _ : ∀ i, Module A (Module.Dual k (W i)) := fun i => dualModule k A (W i)
  have tW : ∀ i, IsScalarTower k A (Module.Dual k (W i)) := fun i =>
    isScalarTower_dualModule k A (W i)
  let _ : ∀ i, Module A (Module.Dual k (Module.Dual k (W i))) := fun i =>
    dualModule k A (Module.Dual k (W i))
  let _ := dualModule k A V
  have hdual : HasFiltration A (fun i => Module.Dual k (Module.Dual k (W i))) (Module.Dual k V) :=
    Tilting.HasFiltration.dual (k := k) h
  refine hdual.of_forall_exists_linearEquiv ?_
  rintro i ⟨N, N', ⟨e⟩⟩
  have := isScalarTower_dualModule k A V
  have := isScalarTower_dualModule k A (Module.Dual k (W i))
  have hfin : Module.Finite k (Module.Dual k (Module.Dual k (W i))) :=
    finite_of_subquotient_linearEquiv e
  have : Module.Finite k (W i) :=
    (Module.finite_dual_iff k).1 ((Module.finite_dual_iff k).1 hfin)
  obtain ⟨e'⟩ := nonempty_linearEquiv_doubleDual hg (M := W i)
  exact ⟨i, ⟨e'.symm⟩⟩

end Export
