import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.SemifreeOperators.Sanity
import Canon.DerivedGeometry.Representation.VectorSpaces

/-!
# Tests for complexes of vector spaces as complexes of comodules

The coaction is trivial, the homology is unchanged, the functor on operator categories is fully
faithful and matches the quasi-isomorphisms, and the ground algebra gives the unit complex, a
line in degree zero.
-/

namespace DerivedGeometry.RepresentationVectorSpacesSanity

universe u

open CategoryTheory Simplicial InfinityCat
open scoped TensorProduct

variable {k : Type u} [Field k]

/-- The coaction is trivial. -/
theorem coact_ofDGModule (N : DGModule (groundAlgebra k).obj)
    (v : (ComoduleComplex.ofDGModule N).toComod.carrier) :
    (ComoduleComplex.ofDGModule N).toComod.coact v = v ⊗ₜ[k] (1 : k) :=
  rfl

/-- The homology is that of the complex. -/
theorem homologyVanishes_iff (N : DGModule (groundAlgebra k).obj) (n : ℤ) :
    (ComoduleComplex.ofDGModule N).toDGModule.HomologyVanishes n ↔ N.HomologyVanishes n :=
  Iff.rfl

/-- Maps of semifree tuples are all maps of the complexes of comodules, each once. -/
theorem bijective_map (X Y : SemifreeOperators (groundAlgebra k)) :
    Function.Bijective
      ((SemifreeOperators.toComoduleTuple k).map : (X ⟶ Y) → _) := by
  refine ⟨fun F G h => Subtype.ext (congrArg Subtype.val h :), fun f => ⟨⟨f.1, ?_⟩, rfl⟩⟩
  exact InducedCategory.hom_ext (DGAlgCat.Hom.ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))

/-- The quasi-isomorphisms correspond. -/
theorem quasiIso_iff {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y) :
    ModuleTuple.IsQuasiIso F.1 ↔ ModuleTuple.IsQuasiIso
      ((ComoduleTuple.forget k k).map ((SemifreeOperators.toComoduleTuple k).map F)) :=
  Iff.rfl

/-- The ground algebra gives a line in degree zero: its homology vanishes exactly elsewhere. -/
theorem homologyVanishes_ground_iff (n : ℤ) :
    (ComoduleComplex.ofDGModule (DGModule.self (groundAlgebra k).obj)).toDGModule.HomologyVanishes
      n ↔ n ≠ 0 := by
  refine ⟨fun h hn => ?_, fun hn x hx => ?_⟩
  · subst hn
    have h1 : (1 : k) ∈ (DGModule.self (groundAlgebra k).obj).cycles 0 :=
      ⟨show (1 : k) ∈ groundDeg k 0 by simp [groundDeg], rfl⟩
    obtain ⟨y, -, hy⟩ := h h1
    exact one_ne_zero (α := k) hy.symm
  · have h0 : x = (0 : k) := eq_zero_of_mem_groundDeg k hn hx.1
    subst h0
    exact zero_mem _

/-- Forgetting the coaction gives the complex back, differential included. -/
theorem toDGModule_ofDGModule (N : DGModule (groundAlgebra k).obj) :
    (ComoduleComplex.ofDGModule N).toDGModule = N :=
  rfl

/-- Forgetting the coactions gives back the tuples of semifree complexes. -/
theorem forget_obj (X : SemifreeOperators (groundAlgebra k)) :
    (ComoduleTuple.forget k k).obj ((SemifreeOperators.toComoduleTuple k).obj X) =
      X.toModuleTuple :=
  rfl

/-- Forgetting the coactions gives back the maps. -/
theorem forget_map {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y) :
    (ComoduleTuple.forget k k).map ((SemifreeOperators.toComoduleTuple k).map F) = F.1 :=
  rfl

/-- The cone of the identity of the ground line: generators in degrees zero and one, the
differential of the second being the first. -/
noncomputable def cone (k : Type u) [Field k] : SemifreeModule (groundAlgebra k).obj where
  basis := ULift.{u} Bool
  degree i := if i.down then 1 else 0
  rank i := if i.down then 1 else 0
  differential i := if i.down then Finsupp.single ⟨false⟩ 1 else 0
  differential_mem i j := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> simp [groundDeg]
  rank_lt i j h := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> simp_all
  differential_sq i := by
    rcases i with ⟨_ | _⟩
    · simp
    · rw [if_pos rfl, SemifreeModule.extendD_single, if_neg (by simp), smul_zero, add_zero,
        show (groundAlgebra k).obj.d (1 : k) = (0 : k) from rfl]
      exact Finsupp.single_zero _

/-- In the image of the cone the differential takes the second generator to the first. -/
theorem d_cone :
    (((SemifreeOperators.toComoduleTuple k).obj ⟨FinPtd.of 1, fun _ => cone k⟩).obj
        (0 : Fin 1)).toDGModule.d (Finsupp.single ⟨true⟩ (1 : k) : ULift.{u} Bool →₀ k) =
      (Finsupp.single ⟨false⟩ (1 : k) : ULift.{u} Bool →₀ k) := by
  show SemifreeModule.extendD (groundAlgebra k).obj (cone k).differential
    (Finsupp.single (⟨true⟩ : ULift.{u} Bool) (1 : k)) = _
  refine (SemifreeModule.extendD_single (A := (groundAlgebra k).obj) (ι := ULift.{u} Bool)
    (cone k).differential ⟨true⟩ (1 : k)).trans ?_
  show (Finsupp.single (⟨true⟩ : ULift.{u} Bool) (0 : k) +
    Twist.twist (groundAlgebra k).obj (1 : k) • Finsupp.single ⟨false⟩ (1 : k)) = _
  rw [Twist.twist_apply (show (1 : k) ∈ groundDeg k 0 by simp [groundDeg])]
  simp

open SemifreeOperatorsSanity in
/-- The image of the multiplication of two copies of the unit takes two ones to one. -/
theorem product_one_one
    (x : ∀ a : Fin 2, ((copies k (unitModule k) 2).toModuleTuple.obj a).Homog)
    (hx : ∀ a, coeff k (x a) = 1) :
    (((SemifreeOperators.toComoduleTuple k).map (productHom k)).1.maps (0 : Fin 1)).toFun x =
      (Finsupp.single PUnit.unit (1 : k) : PUnit.{u + 1} →₀ k) := by
  show (Finsupp.single PUnit.unit (coeff k (x 0) * coeff k (x 1)) : PUnit.{u + 1} →₀ k) = _
  rw [hx, hx, mul_one]

open SemifreeOperatorsSanity in
/-- The multiplication lies over the fold of the two positions. -/
theorem product_indexHom :
    ((SemifreeOperators.toComoduleTuple k).map (productHom k)).1.indexHom =
      fun _ : Fin 2 => some (0 : Fin 1) :=
  rfl

end DerivedGeometry.RepresentationVectorSpacesSanity
