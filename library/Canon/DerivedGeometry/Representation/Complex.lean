import Canon.Comodule.Category
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Module
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Complexes of comodules

For a bialgebra `H` over a field `k`, a complex of `H`-comodules is a comodule that is the direct
sum of the subcomodules of its degrees, with a differential of degree `-1` that is a map of
comodules of square zero.  When `H` is the algebra of functions on an affine group `G` these are
the complexes of representations of `G` of any dimension; forgetting the coaction gives complexes
of `k`-modules, the dg modules over the ground algebra.

Degrees are homological, as for dg modules.

## Main definitions

* `DerivedGeometry.ComoduleComplex k H`: complexes of comodules;
* `DerivedGeometry.ComoduleComplex.toDGModule`: the underlying complex of vector spaces;
* `DerivedGeometry.ComoduleComplex.HasFiniteTotalCohomology`: finite total cohomology;
* `DerivedGeometry.ComoduleComplex.restrict`: change of the bialgebra along a map.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace DerivedGeometry

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- A *complex of comodules* over a bialgebra `H` over a field `k`: a comodule, of any dimension,
that is the direct sum of pieces `deg n`, `n ∈ ℤ`, each of which the coaction preserves, with a
comodule map `d` of degree `-1` and square zero.

See more: standard textbooks
Convention: degrees are homological, the cohomological degree i being the homological degree -i; a complex is given by the direct sum of its terms. -/
structure ComoduleComplex where
  /-- The comodule. -/
  toComod : Comod.{u, u, u} k H
  /-- The piece of degree `n`. -/
  deg : ℤ → Submodule k toComod.carrier
  /-- The comodule is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal deg
  /-- The coaction preserves the pieces. -/
  coact_mem : ∀ {n : ℤ} {x : toComod.carrier}, x ∈ deg n →
    toComod.coact x ∈ LinearMap.range ((deg n).subtype.rTensor H)
  /-- The differential, a map of comodules. -/
  d : toComod ⟶ toComod
  /-- The differential lowers degrees by one. -/
  d_mem : ∀ {n : ℤ} {x : toComod.carrier}, x ∈ deg n → Comod.Hom.toLinearMap d x ∈ deg (n - 1)
  /-- The differential has square zero. -/
  d_d : d ≫ d = 0

namespace ComoduleComplex

variable {k H}

/-- The differential, as a linear map. -/
abbrev diff (M : ComoduleComplex k H) : M.toComod.carrier →ₗ[k] M.toComod.carrier :=
  Comod.Hom.toLinearMap M.d

theorem diff_diff (M : ComoduleComplex k H) (x : M.toComod.carrier) : M.diff (M.diff x) = 0 :=
  LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap M.d_d) x

/-- The complex of vector spaces underlying a complex of comodules, as a dg module over the
ground algebra.

See more: standard textbooks -/
noncomputable abbrev toDGModule (M : ComoduleComplex k H) :
    DGModule (groundAlgebra k).obj where
  carrier := M.toComod.carrier
  deg n := (M.deg n).toAddSubgroup
  isInternal := M.isInternal
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      rw [zero_add]
      exact (M.deg n).smul_mem a hx
    · rw [eq_zero_of_mem_groundDeg k hm ha, zero_smul]
      exact zero_mem _
  d := M.diff.toAddMonoidHom
  d_mem := M.d_mem
  d_d := M.diff_diff
  d_smul {m a} x ha := by
    change M.diff (a • x) = (0 : k) • x + (m.negOnePow : ℤ) • (a • M.diff x)
    rw [zero_smul, zero_add, map_smul]
    by_cases hm : m = 0
    · simp [hm]
    · simp [eq_zero_of_mem_groundDeg k hm ha]

/-- A complex of comodules has *finite total cohomology* if its cycles modulo its boundaries,
the sum of its cohomology in all degrees, form a finite-dimensional vector space: the cohomology
is finite-dimensional in every degree and zero in all but finitely many.

See more: standard textbooks -/
def HasFiniteTotalCohomology (M : ComoduleComplex k H) : Prop :=
  Module.Finite k
    (LinearMap.ker M.diff ⧸ (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype)

section restrict

/-- Maps in the two factors of a tensor product commute with one another. -/
theorem lTensor_rTensor {V W P Q : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] [AddCommMonoid P] [Module k P] [AddCommMonoid Q] [Module k Q]
    (g : P →ₗ[k] Q) (f : V →ₗ[k] W) (t : V ⊗[k] P) :
    f.rTensor Q (g.lTensor V t) = g.lTensor W (f.rTensor P t) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

variable {H' : Type u} [CommRing H'] [Bialgebra k H']

/-- The comodule over `H'` of a comodule over `H`, along a map of bialgebras `H → H'`: the
coaction followed by the map on the algebra factor. -/
noncomputable def restrictComod (f : H →ₐc[k] H') (M : Comod.{u, u, u} k H) :
    Comod.{u, u, u} k H' where
  carrier := M.carrier
  coact := (f : H →ₗ[k] H').lTensor M.carrier ∘ₗ M.coact
  coassoc := by
    refine LinearMap.ext fun v => ?_
    have h₁ : ∀ z : (M.carrier ⊗[k] H) ⊗[k] H,
        TensorProduct.assoc k M.carrier H' H'
          (TensorProduct.map ((f : H →ₗ[k] H').lTensor M.carrier) (f : H →ₗ[k] H') z) =
        (TensorProduct.map (f : H →ₗ[k] H') (f : H →ₗ[k] H')).lTensor M.carrier
          (TensorProduct.assoc k M.carrier H H z) := fun z =>
      LinearMap.congr_fun (TensorProduct.ext_threefold fun m a b => by simp :
        (TensorProduct.assoc k M.carrier H' H').toLinearMap ∘ₗ
            TensorProduct.map ((f : H →ₗ[k] H').lTensor M.carrier) (f : H →ₗ[k] H') =
          (TensorProduct.map (f : H →ₗ[k] H') (f : H →ₗ[k] H')).lTensor M.carrier ∘ₗ
            (TensorProduct.assoc k M.carrier H H).toLinearMap) z
    have h₂ : ∀ z : M.carrier ⊗[k] H,
        ((f : H →ₗ[k] H').lTensor M.carrier ∘ₗ M.coact).rTensor H'
            ((f : H →ₗ[k] H').lTensor M.carrier z) =
          TensorProduct.map ((f : H →ₗ[k] H').lTensor M.carrier) (f : H →ₗ[k] H')
            (M.coact.rTensor H z) := fun z =>
      LinearMap.congr_fun (TensorProduct.ext' fun m a => by simp :
        ((f : H →ₗ[k] H').lTensor M.carrier ∘ₗ M.coact).rTensor H' ∘ₗ
            (f : H →ₗ[k] H').lTensor M.carrier =
          TensorProduct.map ((f : H →ₗ[k] H').lTensor M.carrier) (f : H →ₗ[k] H') ∘ₗ
            M.coact.rTensor H) z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h₂, h₁, M.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      CoalgHomClass.map_comp_comul f, LinearMap.lTensor_comp, LinearMap.comp_apply]
  counit := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, CoalgHomClass.counit_comp f]
    exact M.counit

/-- The complex over `H'` of a complex of comodules over `H` along a map of bialgebras `H → H'`:
for affine groups, restriction of representations along the homomorphism of groups.  Along the
counit it forgets the action, and along the unit of `H'` it makes a complex of vector spaces a
complex of trivial representations.

See more: standard textbooks -/
noncomputable def restrict (f : H →ₐc[k] H') (M : ComoduleComplex k H) :
    ComoduleComplex k H' where
  toComod := restrictComod f M.toComod
  deg := M.deg
  isInternal := M.isInternal
  coact_mem {n x} hx := by
    obtain ⟨t, ht⟩ := M.coact_mem hx
    exact ⟨(f : H →ₗ[k] H').lTensor (M.deg n) t,
      (lTensor_rTensor (f : H →ₗ[k] H') (M.deg n).subtype t).trans
        (congrArg ((f : H →ₗ[k] H').lTensor M.toComod.carrier) ht)⟩
  d := Comod.ofHom M.diff (by
    refine LinearMap.ext fun v : M.toComod.carrier => ?_
    exact (congrArg ((f : H →ₗ[k] H').lTensor M.toComod.carrier)
      (Comod.Hom.comm_apply M.d v)).trans
        (lTensor_rTensor (f : H →ₗ[k] H') M.diff (M.toComod.coact v)).symm)
  d_mem := M.d_mem
  d_d := Comod.hom_ext (LinearMap.ext M.diff_diff)

end restrict

end ComoduleComplex

end DerivedGeometry
