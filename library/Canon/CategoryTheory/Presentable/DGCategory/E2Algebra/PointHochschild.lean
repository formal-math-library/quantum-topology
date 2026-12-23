import Canon.Lemmas.ComplementaryLemmas.InftyCat.LocalizationMaps
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Ind-coherent sheaves on the group scheme of a point

For a vector space `V` the ind-coherent sheaves on `G_{pt/V} = pt ×_V pt` are the modules over the
differential graded algebra `Sym(V[-2])`.  A linear map `f : V₁ → V₂` gives a map of these algebras,
and the functor `(f_G)^!` restricts the scalars along it.

## Main definitions

* `ComplementaryLemmas.shiftedSym k V`: the differential graded algebra `Sym(V[-2])`;
* `ComplementaryLemmas.derivedModules A`: the infinity-category of modules over such an algebra;
* `AlgebraicGeometry.pointHochschildMap f`: the map of algebras of a linear map;
* `AlgebraicGeometry.pointHochschildShriek f`: the functor `(f_G)^!`.
-/

universe u

open CategoryTheory DirectSum Limits SSet InfinityCat DerivedGeometry

namespace ComplementaryLemmas

section Algebra

variable (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V]

/-- The part of `Sym(V[-2])` of homological degree `n`.  A product of `j` elements of `V` has degree
`-2j`. -/
def shiftedSymDegree (n : ℤ) : Submodule k (SymmetricAlgebra k V) :=
  ⨆ (j : ℕ) (_ : (j : ℤ) * -2 = n), LinearMap.range (SymmetricAlgebra.ι k V) ^ j

variable {k V}

theorem shiftedSymDegree_mul (j : ℕ) :
    shiftedSymDegree k V (j * -2) = LinearMap.range (SymmetricAlgebra.ι k V) ^ j :=
  le_antisymm (iSup₂_le fun i hi => by rw [show i = j by omega]) (le_iSup₂_of_le j rfl le_rfl)

theorem ι_mem_shiftedSymDegree (v : V) : SymmetricAlgebra.ι k V v ∈ shiftedSymDegree k V (-2) := by
  have h := shiftedSymDegree_mul (k := k) (V := V) 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact h ▸ LinearMap.mem_range_self _ v

instance : SetLike.GradedMonoid (shiftedSymDegree k V) where
  one_mem := by
    have h := shiftedSymDegree_mul (k := k) (V := V) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact h ▸ Submodule.one_le.1 le_rfl
  mul_mem m n x y hx hy := by
    refine (?_ : shiftedSymDegree k V m * shiftedSymDegree k V n ≤ shiftedSymDegree k V (m + n))
      (Submodule.mul_mem_mul hx hy)
    simp only [shiftedSymDegree, Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
    rw [← pow_add]
    exact le_iSup₂_of_le (j + i) (by rw [Nat.cast_add, add_mul, hi, hj]) le_rfl

variable (k V) in
/-- The generators of `Sym(V[-2])`, in the direct sum of its parts. -/
noncomputable def shiftedSymι : V →ₗ[k] ⨁ n, shiftedSymDegree k V n :=
  lof k ℤ (fun n => shiftedSymDegree k V n) (-2) ∘ₗ
    (SymmetricAlgebra.ι k V).codRestrict _ ι_mem_shiftedSymDegree

theorem of_shiftedSymDegree {m n : ℤ} (h : m = n) (x : shiftedSymDegree k V m) :
    DirectSum.of (fun n => shiftedSymDegree k V n) m x =
      DirectSum.of (fun n => shiftedSymDegree k V n) n ⟨x, h ▸ x.2⟩ := by
  subst h
  rfl

theorem lift_shiftedSymι (j : ℕ) {x : SymmetricAlgebra k V}
    (hx : x ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ j) :
    SymmetricAlgebra.lift (shiftedSymι k V) x =
      DirectSum.of (fun n => shiftedSymDegree k V n) (j * -2)
        ⟨x, (shiftedSymDegree_mul j).ge hx⟩ := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, DirectSum.algebraMap_apply]
    exact of_shiftedSymDegree (by rw [Nat.cast_zero, zero_mul]) _
  | add x y i hx hy ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply]
    exact (DirectSum.of_mul_of _ _).trans (of_shiftedSymDegree (by push_cast; ring) _)

theorem lift_shiftedSymι_coe {n : ℤ} (x : shiftedSymDegree k V n) :
    SymmetricAlgebra.lift (shiftedSymι k V) x =
      DirectSum.of (fun n => shiftedSymDegree k V n) n x := by
  by_cases h : ∃ j : ℕ, (j : ℤ) * -2 = n
  · obtain ⟨j, rfl⟩ := h
    exact lift_shiftedSymι j ((shiftedSymDegree_mul j).le x.2)
  · have h₀ : shiftedSymDegree k V n = ⊥ := eq_bot_iff.2 (iSup₂_le fun j hj => (h ⟨j, hj⟩).elim)
    have hx : x = 0 := Subtype.ext ((Submodule.mem_bot k).1 (h₀ ▸ x.2))
    rw [hx, map_zero, ZeroMemClass.coe_zero, map_zero]

noncomputable instance : GradedAlgebra (shiftedSymDegree k V) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (shiftedSymι k V))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun v => by
      change DirectSum.coeAlgHom _ (SymmetricAlgebra.lift (shiftedSymι k V)
        (SymmetricAlgebra.ι k V v)) = SymmetricAlgebra.ι k V v
      rw [SymmetricAlgebra.lift_ι_apply]
      exact DirectSum.coeAlgHom_of _ _ _)
    fun _ => lift_shiftedSymι_coe

variable (k V) in
/-- The differential graded algebra `Sym(V[-2])`: the polynomials on `V`, with `V` in homological
degree `-2` and with differential zero. -/
noncomputable def shiftedSym : DGAlgCat.{u} k where
  carrier := SymmetricAlgebra k V
  deg := shiftedSymDegree k V
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp only [LinearMap.zero_apply, zero_mul, mul_zero, smul_zero, add_zero]

end Algebra

section Modules

variable {k : Type u} [CommRing k] (A : DGAlgCat.{u} k)

/-- The infinity-category of modules over a differential graded algebra `A`: the differential graded
modules over `A`, with the quasi-isomorphisms made invertible. -/
noncomputable def derivedModules : SSet.{u + 1} :=
  relativeLocalization (terminal.from (nerve (DGModule A)))
    {e | nerveEdges (DGModule.quasiIsomorphisms A) e}

/-- The map to the infinity-category of modules from the category of differential graded modules. -/
noncomputable def toDerivedModules : nerve (DGModule A) ⟶ derivedModules A :=
  relativeLocalization.unit _ _

variable {A} {B : DGAlgCat.{u} k} (φ : A ⟶ B)

theorem exists_derivedRestriction : ∃ F : derivedModules B ⟶ derivedModules A,
    toDerivedModules B ≫ F = nerveMap (DGModule.restrictFunctor φ) ≫ toDerivedModules A := by
  have : Quasicategory (derivedModules A) := quasicategory_relativeLocalization
  exact exists_unit_comp_eq _ fun e he => isInvertibleEdge_unit
    (W := {e | nerveEdges (DGModule.quasiIsomorphisms A) e})
    (DGModule.quasiIsomorphisms_restrictHom φ he)

/-- Restriction of scalars along a map `φ : A ⟶ B` of differential graded algebras, from the modules
over `B` to those over `A`.  It is chosen with restriction of differential graded modules as its
values, which determines it up to equivalence. -/
noncomputable def derivedRestriction : derivedModules B ⟶ derivedModules A :=
  (exists_derivedRestriction φ).choose

theorem toDerivedModules_derivedRestriction : toDerivedModules B ≫ derivedRestriction φ =
    nerveMap (DGModule.restrictFunctor φ) ≫ toDerivedModules A :=
  (exists_derivedRestriction φ).choose_spec

end Modules

end ComplementaryLemmas

namespace AlgebraicGeometry

open ComplementaryLemmas

variable {k V₁ V₂ : Type u} [CommRing k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂]

/-- The map `f_HC : HC(pt/V₁) → HC(pt/V₂)` of a linear map `f : V₁ → V₂`, where `HC(pt/V)` is the
differential graded algebra `Sym(V[-2])`.  It sends a vector `v` to `f v`. -/
noncomputable def pointHochschildMap (f : V₁ →ₗ[k] V₂) : shiftedSym k V₁ ⟶ shiftedSym k V₂ where
  toAlgHom := SymmetricAlgebra.lift (SymmetricAlgebra.ι k V₂ ∘ₗ f)
  map_mem {n x} hx := by
    refine (iSup₂_le fun j hj => ?_ : shiftedSymDegree k V₁ n ≤ (shiftedSymDegree k V₂ n).comap
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι k V₂ ∘ₗ f)).toLinearMap) hx
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_pow]
    refine (pow_le_pow_left' (?_ : _ ≤ LinearMap.range (SymmetricAlgebra.ι k V₂)) j).trans
      (le_iSup₂_of_le j hj le_rfl)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k V₂ ∘ₗ f) v).symm⟩
  map_d _ := map_zero _

/-- The functor `(f_G)^! : IndCoh(G_{pt/V₂}) → IndCoh(G_{pt/V₁})` of a linear map `f : V₁ → V₂`,
where `G_{pt/V} = pt ×_V pt`.  By Koszul duality the ind-coherent sheaves on `G_{pt/V}` are the
modules over `HC(pt/V)`, and this is how they are given here.  The functor restricts the scalars
along `f_HC`.

See more: arinkin-gaitsgory-singular-support p.43
Convention: IndCoh of the group is, by (5.2) of the source, the dg modules over Sym(V[-2]), here as an ∞-category without its DG structure; `f` is the derivative, at the chosen point, of the source's map of smooth schemes; `k` is any commutative ring, there a field of characteristic zero. -/
noncomputable def pointHochschildShriek (f : V₁ →ₗ[k] V₂) :
    derivedModules (shiftedSym k V₂) ⟶ derivedModules (shiftedSym k V₁) :=
  derivedRestriction (pointHochschildMap f)

end AlgebraicGeometry
