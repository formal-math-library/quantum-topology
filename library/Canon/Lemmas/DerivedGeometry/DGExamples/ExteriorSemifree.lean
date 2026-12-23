import Canon.DerivedGeometry.DG.AlgebraVertex
import Canon.Lemmas.DerivedGeometry.SupportConditions.ExteriorKernel
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The exterior algebra as a semifree algebra

The exterior algebra on a free module `V`, in degree one and with zero differential, is a semifree
commutative dg algebra.  Its maps to another algebra are the linear maps from `V` to the cycles of
degree one with square zero.  Hence the exterior algebra on `V × W` is the coproduct of those on
`V` and `W`.

## Main results

* `DerivedGeometry.DGExamples.isSemifree_exteriorDG`.
* `DerivedGeometry.DGExamples.existsUnique_exteriorMap_comp`.
-/

universe u

open CategoryTheory Simplicial CommDGAlgCat

namespace DerivedGeometry.DGExamples

open SupportConditions

variable {k : Type u} [CommRing k] {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The finite sets are the exponents at most one. -/
noncomputable def finsetEquivExponent (ι : Type u) :
    Finset ι ≃ {e : ι →₀ ℕ // ∀ i, Odd 1 → e i ≤ 1} := by
  classical
  exact
  { toFun := fun s => ⟨Finsupp.indicator s fun _ _ => 1, fun i _ => by
      rw [Finsupp.indicator_apply]; split_ifs <;> omega⟩
    invFun := fun e => e.1.support
    left_inv := fun s => by ext i; simp [Finsupp.indicator_apply]
    right_inv := fun e => Subtype.ext (Finsupp.ext fun i => by
      have := e.2 i odd_one
      by_cases h : e.1 i = 0
      · simp [Finsupp.indicator_apply, h]
      · simp only [Finsupp.indicator_apply, Finsupp.mem_support_iff, h, not_false_eq_true,
          dite_true, ne_eq]
        omega) }

/-- The exterior algebra on a free module is semifree on a basis of the module. -/
theorem isSemifree_exteriorDG [Module.Free k V] : IsSemifree (exteriorDG k k V) := by
  classical
  obtain ⟨ι, b⟩ := Module.Free.exists_basis k V
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  refine ⟨ι, inferInstance, fun i => ExteriorAlgebra.ι k (b i), fun _ => 1,
    fun i => ι_mem_exteriorDG _, fun i _ => ExteriorAlgebra.ι_sq_zero _,
    b.ExteriorAlgebra.reindex (finsetEquivExponent ι), fun e => ?_⟩
  obtain ⟨s, rfl⟩ := (finsetEquivExponent ι).surjective e
  have hs : (finsetEquivExponent ι s).1.support = s := (finsetEquivExponent ι).symm_apply_apply s
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, ExteriorAlgebra.basis_apply_ofCard b rfl,
    orderedMonomial, hs]
  refine (ExteriorAlgebra.ιMulti_apply _).trans (congrArg List.prod
    (List.ext_getElem (by simp) fun i hi hi' => ?_))
  have hi : s.sort[i]'(by simpa using hi') ∈ s := by
    rw [← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem _
  have he : (finsetEquivExponent ι s).1 (s.sort[i]'(by simpa using hi')) = 1 := by
    simp [finsetEquivExponent, Finsupp.indicator_apply, hi]
  rw [List.getElem_ofFn, List.getElem_map, he, pow_one]
  rfl

variable (k V) in
/-- The elements of the module, in the exterior algebra. -/
noncomputable def exteriorGen : V →ₗ[k] (exteriorDG k k V).obj.carrier :=
  ExteriorAlgebra.ι k

theorem exteriorGen_mem (v : V) : exteriorGen k V v ∈ (exteriorDG k k V).obj.deg 1 :=
  ι_mem_exteriorDG v

theorem exteriorGen_mul_self (v : V) : exteriorGen k V v * exteriorGen k V v = 0 :=
  ExteriorAlgebra.ι_sq_zero v

theorem exteriorGen_d (v : V) : (exteriorDG k k V).obj.d (exteriorGen k V v) = 0 :=
  rfl

section Desc

variable {A : CommDGAlgCat.{u} k} {f : V →ₗ[k] A.obj.carrier} (hf : ∀ v, f v ∈ A.obj.deg 1)
  (hsq : ∀ v, f v * f v = 0)
include hf

theorem lift_mem_deg {n : ℕ} {x : ExteriorAlgebra k V} (hx : x ∈ ⋀[k]^n V) :
    ExteriorAlgebra.lift k ⟨f, hsq⟩ x ∈ A.obj.deg (n : ℤ) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (SetLike.one_mem_graded A.obj.deg)
  | add x y i _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ExteriorAlgebra.lift_ι_apply, Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (hf v) hx

/-- The map out of the exterior algebra given by cycles of degree one with square zero that depend
linearly on an element of the module. -/
noncomputable def exteriorDesc (hd : ∀ v, A.obj.d (f v) = 0) : exteriorDG k k V ⟶ A :=
  ObjectProperty.homMk
    { toAlgHom := ExteriorAlgebra.lift k ⟨f, hsq⟩
      map_mem := fun {n x} hx => by
        rcases lt_or_ge n 0 with hn | hn
        · rw [eq_zero_of_mem_exteriorDeg k k V hn hx, map_zero]
          exact zero_mem _
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        exact lift_mem_deg hf hsq (mem_exteriorDeg.1 hx)
      map_d := fun x => by
        refine (map_zero _).trans (Eq.symm ?_)
        induction x using CliffordAlgebra.left_induction with
        | algebraMap r =>
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
        | ι_mul x v hx =>
          rw [map_mul]
          refine (congrArg (fun a => A.obj.d (a * _))
            (ExteriorAlgebra.lift_ι_apply k f hsq v)).trans ?_
          rw [A.obj.d_mul _ (hf v), hd, zero_mul, hx, mul_zero, smul_zero, add_zero] }

theorem exteriorDesc_gen (hd : ∀ v, A.obj.d (f v) = 0) (v : V) :
    (exteriorDesc hf hsq hd).hom.toAlgHom (exteriorGen k V v) = f v :=
  ExteriorAlgebra.lift_ι_apply k f hsq v

omit hf in
/-- A map out of the exterior algebra is known on the module. -/
theorem exterior_hom_ext {g h : exteriorDG k k V ⟶ A}
    (H : ∀ v, g.hom.toAlgHom (exteriorGen k V v) = h.hom.toAlgHom (exteriorGen k V v)) : g = h :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (ExteriorAlgebra.hom_ext (LinearMap.ext H)))

end Desc

/-- The map of exterior algebras induced by a linear map. -/
noncomputable def exteriorMap (φ : V →ₗ[k] W) : exteriorDG k k V ⟶ exteriorDG k k W :=
  exteriorDesc (f := exteriorGen k W ∘ₗ φ) (fun _ => exteriorGen_mem _)
    (fun _ => exteriorGen_mul_self _) fun _ => exteriorGen_d _

theorem exteriorMap_comp_gen {A : CommDGAlgCat.{u} k} (φ : V →ₗ[k] W) (h : exteriorDG k k W ⟶ A)
    (v : V) : (exteriorMap φ ≫ h).hom.toAlgHom (exteriorGen k V v) =
      h.hom.toAlgHom (exteriorGen k W (φ v)) :=
  congrArg h.hom.toAlgHom (exteriorDesc_gen (f := exteriorGen k W ∘ₗ φ)
    (fun _ => exteriorGen_mem _) (fun _ => exteriorGen_mul_self _) (fun _ => exteriorGen_d _) v)

/-- A map out of the exterior algebra on `V × W` is a pair of maps out of those on `V` and on
`W`. -/
theorem existsUnique_exteriorMap_comp {A : CommDGAlgCat.{u} k} (f : exteriorDG k k V ⟶ A)
    (g : exteriorDG k k W ⟶ A) :
    ∃! h : exteriorDG k k (V × W) ⟶ A,
      exteriorMap (LinearMap.inl k V W) ≫ h = f ∧ exteriorMap (LinearMap.inr k V W) ≫ h = g := by
  have hf : ∀ v, f.hom.toAlgHom (exteriorGen k V v) ∈ A.obj.deg 1 := fun v =>
    f.hom.map_mem (exteriorGen_mem v)
  have hg : ∀ w, g.hom.toAlgHom (exteriorGen k W w) ∈ A.obj.deg 1 := fun w =>
    g.hom.map_mem (exteriorGen_mem w)
  let l : V × W →ₗ[k] A.obj.carrier := (f.hom.toAlgHom.toLinearMap ∘ₗ exteriorGen k V).coprod
    (g.hom.toAlgHom.toLinearMap ∘ₗ exteriorGen k W)
  have hl : ∀ x, l x = f.hom.toAlgHom (exteriorGen k V x.1) +
    g.hom.toAlgHom (exteriorGen k W x.2) := fun x => rfl
  have hl₁ : ∀ x, l x ∈ A.obj.deg 1 := fun x => add_mem (hf x.1) (hg x.2)
  have hsq : ∀ x, l x * l x = 0 := fun x => by
    have h := A.property (hf x.1) (hg x.2)
    rw [hl, add_mul, mul_add, mul_add, ← map_mul f.hom.toAlgHom, ← map_mul g.hom.toAlgHom,
      exteriorGen_mul_self, exteriorGen_mul_self, h]
    simp
  have hd : ∀ x, A.obj.d (l x) = 0 := fun x => by
    rw [hl, map_add, ← f.hom.map_d, ← g.hom.map_d, exteriorGen_d, exteriorGen_d, map_zero,
      map_zero, add_zero]
  refine ⟨exteriorDesc hl₁ hsq hd,
    ⟨exterior_hom_ext fun v => ?_, exterior_hom_ext fun w => ?_⟩,
    fun h ⟨h₁, h₂⟩ => exterior_hom_ext fun x => ?_⟩
  · rw [exteriorMap_comp_gen, exteriorDesc_gen, hl]
    simp
  · rw [exteriorMap_comp_gen, exteriorDesc_gen, hl]
    simp
  · rw [exteriorDesc_gen, hl, ← h₁, ← h₂, exteriorMap_comp_gen, exteriorMap_comp_gen, ← map_add,
      ← map_add]
    simp

/-- The exterior algebra on a free module, as an object of `DGAlgebra k`. -/
noncomputable abbrev exteriorVertex (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] :
    (DGAlgebra k) _⦋0⦌ :=
  algebraVertex ⟨exteriorDG k k V, isSemifree_exteriorDG⟩

end DerivedGeometry.DGExamples
