/-
The decomposition of a cosemisimple coalgebra into matrix coefficients.
-/
import Canon.Lemmas.Comodule.ActSemisimple
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Matrix coefficients of the simple comodules

Over an algebraically closed field the matrix coefficients of pairwise non-isomorphic simple
comodules are independent: a simple submodule of the kernel of the coefficient map would give,
by Schur's lemma, a functional on one of them with zero coefficient map. If every comodule is
semisimple and every simple one occurs, they span the coalgebra.

## Main results

* `FDComod.coeffTensor`: the map `N^* ⊗ N → A`, `ξ ⊗ v ↦ (x ↦ ξ (x v))`.
* `FDComod.comul_coeffMap`: this map is equivariant on the right.
* `FDComod.bijective_coeffTensor_directSum`: the decomposition of the coalgebra.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The map sending `ξ ⊗ v` to the matrix coefficient of `ξ` and `v`. -/
def coeffTensor (N : FDComod k A) : Module.Dual k N ⊗[k] N →ₗ[k] A :=
  TensorProduct.lift
    { toFun := fun ξ ↦ coeffMap N ξ
      map_add' := fun ξ η ↦ LinearMap.ext fun v ↦ by
        simp [coeffMap_apply, LinearMap.rTensor_add]
      map_smul' := fun c ξ ↦ LinearMap.ext fun v ↦ by
        simp [coeffMap_apply, LinearMap.rTensor_smul] }

/-- The value on a pure tensor. -/
@[simp]
theorem coeffTensor_tmul (N : FDComod k A) (ξ : Module.Dual k N) (v : N) :
    coeffTensor N (ξ ⊗ₜ v) = coeffMap N ξ v :=
  rfl

/-- The coproduct of a matrix coefficient: the coefficient map is a map of comodules to the
regular one. -/
theorem comul_coeffMap (N : FDComod k A) (ξ : N →ₗ[k] k) (v : N) :
    Coalgebra.comul (R := k) (coeffMap N ξ v) = (coeffMap N ξ).rTensor A (N.coact v) := by
  rw [coeffMap_apply, comul_lid_rTensor, ← coassoc_apply]
  induction N.coact v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w a =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, coeffMap_apply]
    induction N.coact w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul p q => simp [TensorProduct.smul_tmul']

/-- Coefficients of the image of a map of comodules are coefficients of the source. -/
theorem coeffMap_comp {M N : FDComod k A} (f : M ⟶ N) (ξ : N →ₗ[k] k) (v : M) :
    coeffMap N ξ (Hom.toLinearMap f v) = coeffMap M (ξ ∘ₗ Hom.toLinearMap f) v := by
  rw [coeffMap_apply, coeffMap_apply, Hom.comm_apply, ← LinearMap.rTensor_comp_apply]

section AlgClosed

variable [IsAlgClosed k]

attribute [local instance] actModule regModule

/-- **Schur's lemma**: an endomorphism of a simple comodule is a scalar. -/
theorem exists_eq_smul_of_simple (Z : FDComod k A) [Simple Z]
    (f : Z →ₗ[FreeAlgebra k (A →ₗ[k] k)] Z) : ∃ c : k, ∀ z, f z = c • z := by
  have : Nontrivial Z :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple Z))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars k : Module.End k Z)
  have hst : ∀ φ : A →ₗ[k] k, ∀ w ∈ Module.End.eigenspace (f.restrictScalars k) c,
      act φ Z w ∈ Module.End.eigenspace (f.restrictScalars k) c := fun φ w hw ↦ by
    rw [Module.End.mem_eigenspace_iff, LinearMap.restrictScalars_apply] at hw ⊢
    rw [← ι_smul, map_smul, hw, ι_smul, ι_smul, map_smul]
  refine ⟨c, fun z ↦ ?_⟩
  rcases eq_bot_or_eq_top_of_simple Z _ hst with h | h
  · exact absurd h hc
  · exact Module.End.mem_eigenspace_iff.1 (h ▸ trivial :
      z ∈ Module.End.eigenspace (f.restrictScalars k : Module.End k Z) c)

variable {ι : Type*} (W : ι → FDComod k A) [∀ j, Simple (W j)]

open Classical in
/-- The matrix coefficients of a family of comodules in bases, as one map of modules. -/
def basisCoeff : (Π₀ t : Σ j, Fin (Module.finrank k (W j)), W t.1)
    →ₗ[FreeAlgebra k (A →ₗ[k] k)] A :=
  DFinsupp.lsum ℕ fun t ↦ coeffLinearMap (W t.1) ((Module.finBasis k (W t.1)).coord t.2)

/-- There are no relations between the matrix coefficients of pairwise non-isomorphic simple
comodules. -/
theorem injective_basisCoeff (hW : ∀ i j, Nonempty (W i ≅ W j) → i = j) :
    Function.Injective (basisCoeff W) := by
  classical
  have : ∀ j, IsSimpleModule (FreeAlgebra k (A →ₗ[k] k)) (W j) :=
    fun j ↦ isSimpleModule_of_simple (W j)
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨⟨j, i₀⟩, ht₀⟩ : ∃ t, x t ≠ 0 := not_forall.1 fun h ↦ hx0 (DFinsupp.ext h)
  set K := LinearMap.ker (basisCoeff W)
  let p : K →ₗ[FreeAlgebra k (A →ₗ[k] k)] W j := DFinsupp.lapply (⟨j, i₀⟩ : Σ j, Fin (Module.finrank k (W j))) ∘ₗ K.subtype
  obtain ⟨s', hs'⟩ := IsSemisimpleModule.lifting_property p
    (LinearMap.surjective_of_ne_zero fun h ↦ ht₀ (LinearMap.congr_fun h ⟨x, hx⟩)) LinearMap.id
  let e := K.subtype ∘ₗ s'
  have he₀ : ∀ z, e z ⟨j, i₀⟩ = z := fun z ↦ LinearMap.congr_fun hs' z
  have hev : ∀ t : Σ j, Fin (Module.finrank k (W j)), t.1 ≠ j → ∀ z, e z t = 0 := fun t ht z ↦ by
    by_contra hz
    have hbij := LinearMap.bijective_of_ne_zero
      (f := DFinsupp.lapply t ∘ₗ e) fun h ↦ hz (LinearMap.congr_fun h z)
    exact ht (hW _ _ ⟨(isoOfBijective (homOfActLinearMap (DFinsupp.lapply t ∘ₗ e)) hbij).symm⟩)
  have hscalar : ∀ i, ∃ c : k, ∀ z, e z (⟨j, i⟩ : Σ j, Fin (Module.finrank k (W j))) = c • z :=
    fun i ↦ exists_eq_smul_of_simple (W j)
      (DFinsupp.lapply (⟨j, i⟩ : Σ j, Fin (Module.finrank k (W j))) ∘ₗ e)
  choose c hc using hscalar
  set b := Module.finBasis k (W j)
  have hrel : ∀ z, ∑ i, c i * b.coord i z = 0 := fun z ↦ by
    have hker : basisCoeff W (e z) = 0 := (s' z).2
    have hez : e z = ∑ i, DFinsupp.single (⟨j, i⟩ : Σ j, Fin (Module.finrank k (W j))) (c i • z) := by
      refine DFinsupp.ext fun t ↦ ?_
      rw [DFinsupp.finsetSum_apply]
      obtain ⟨j', i'⟩ := t
      by_cases hj : j' = j
      · subst hj
        rw [Finset.sum_eq_single i' (fun i _ hi ↦ DFinsupp.single_eq_of_ne
          (by simpa [Sigma.ext_iff] using hi.symm)) (fun h ↦ absurd (Finset.mem_univ _) h),
          DFinsupp.single_eq_same, hc]
      · rw [hev _ hj, Finset.sum_eq_zero fun i _ ↦ DFinsupp.single_eq_of_ne
          (by simp [hj])]
    rw [hez, map_sum] at hker
    have h := congrArg (Coalgebra.counit (R := k)) hker
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisCoeff, DFinsupp.lsum_single, coeffLinearMap_apply, counit_coeffMap, map_smul,
      smul_eq_mul]
  have h0 : c i₀ = 0 := by simpa [Finsupp.single_apply] using hrel (b i₀)
  have h1 := hc i₀ (b i₀)
  rw [he₀, h0, zero_smul] at h1
  exact b.ne_zero i₀ h1

omit [IsAlgClosed k] [∀ j, Simple (W j)] in
/-- If all simple comodules occur in the family, the coefficients of an act-semisimple comodule
are coefficients of the family. -/
theorem coeffSpan_le_iSup (hall : ∀ Z : FDComod k A, Simple Z → ∃ j, Nonempty (Z ≅ W j))
    (N : FDComod k A) (hN : IsActSemisimple N) : coeffSpan N ≤ ⨆ j, coeffSpan (W j) := by
  have := (isSemisimpleModule_iff_isActSemisimple N).2 hN
  refine iSup_le fun ξ ↦ ?_
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ sSup {S : Submodule (FreeAlgebra k (A →ₗ[k] k)) N |
      IsSimpleModule (FreeAlgebra k (A →ₗ[k] k)) S} :=
    IsSemisimpleModule.sSup_simples_eq_top (FreeAlgebra k (A →ₗ[k] k)) N ▸ Submodule.mem_top
  rw [sSup_eq_iSup'] at hv
  refine Submodule.iSup_induction _
    (motive := fun v ↦ coeffMap N ξ v ∈ ⨆ j, coeffSpan (W j)) hv ?_
    (by simp) fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy
  rintro ⟨S, hS⟩ x hx
  have hst : ∀ φ : A →ₗ[k] k, ∀ w ∈ S.restrictScalars k,
      act φ N w ∈ S.restrictScalars k := fun φ w hw ↦ act_mem_of_mem N S φ w hw
  have hsim : Simple (ofStable N _ hst) := by
    have hS' : IsSimpleModule (FreeAlgebra k (A →ₗ[k] k)) S := hS
    have : Nontrivial S := IsSimpleModule.nontrivial (FreeAlgebra k (A →ₗ[k] k)) S
    have : Nontrivial (ofStable N _ hst) := ‹Nontrivial S›
    refine simple_of_forall_act_stable _ fun U hU ↦ ?_
    let U' := (actSubmodule (ofStable N _ hst) U hU).map (actLinearMapOfHom (ofStableι N _ hst))
    have hle : U' ≤ S := by rintro _ ⟨u, _, rfl⟩; exact u.2
    rcases (isSimpleModule_iff_isAtom.1 hS').le_iff.1 hle with h | h
    · exact Or.inl (eq_bot_iff.2 fun u hu ↦ Subtype.ext (show Hom.toLinearMap (ofStableι N _ hst) u = 0 by
        exact (Submodule.eq_bot_iff _).1 h _ ⟨u, hu, rfl⟩))
    · refine Or.inr (eq_top_iff.2 fun u _ ↦ ?_)
      obtain ⟨w, hw, hwu⟩ : Hom.toLinearMap (ofStableι N _ hst) u ∈ U' := by rw [h]; exact u.2
      exact (Subtype.ext hwu : w = u) ▸ hw
  obtain ⟨j, ⟨f⟩⟩ := hall _ hsim
  refine Submodule.mem_iSup_of_mem j ?_
  have hfx : ∀ y : ofStable N _ hst,
      Hom.toLinearMap f.inv (Hom.toLinearMap f.hom y) = y := fun y ↦ by
    rw [← LinearMap.comp_apply, ← toLinearMap_comp, f.hom_inv_id, toLinearMap_id,
      LinearMap.id_apply]
  obtain ⟨y, rfl⟩ : ∃ y : ofStable N _ hst, Hom.toLinearMap (ofStableι N _ hst) y = x :=
    ⟨⟨x, hx⟩, rfl⟩
  rw [coeffMap_comp, ← hfx y, coeffMap_comp]
  exact coeffMap_mem_coeffSpan _ _ _

open DirectSum in
/-- **Matrix coefficients.** Let every comodule be semisimple, every element a matrix coefficient,
and let `W` list the simple comodules without repetition. Then the coefficient maps identify the
coalgebra with the direct sum of the `W j^* ⊗ W j`. -/
theorem bijective_coeffTensor_directSum [DecidableEq ι]
    (hW : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (hall : ∀ Z : FDComod k A, Simple Z → ∃ j, Nonempty (Z ≅ W j))
    (hss : ∀ N : FDComod k A, IsActSemisimple N)
    (hcoeff : ∀ a : A, ∃ N : FDComod k A, a ∈ coeffSpan N) :
    Function.Bijective (DirectSum.toModule k ι A fun j ↦ coeffTensor (W j)) := by
  classical
  let b := fun j ↦ Module.finBasis k (W j)
  let E : (⨁ j, Module.Dual k (W j) ⊗[k] W j) →ₗ[k]
      (Π₀ t : Σ j, Fin (Module.finrank k (W j)), W t.1) :=
    DirectSum.toModule k ι _ fun j ↦ ∑ i,
      DFinsupp.lsingle (⟨j, i⟩ : Σ j, Fin (Module.finrank k (W j))) ∘ₗ
        (TensorProduct.lid k (W j)).toLinearMap ∘ₗ
          (LinearMap.applyₗ (b j i)).rTensor (W j)
  let F : (Π₀ t : Σ j, Fin (Module.finrank k (W j)), W t.1) →ₗ[k]
      ⨁ j, Module.Dual k (W j) ⊗[k] W j :=
    DFinsupp.lsum ℕ fun t ↦ DirectSum.lof k ι _ t.1 ∘ₗ
      TensorProduct.mk k _ _ ((b t.1).coord t.2)
  have hFE : ∀ j (ξ : Module.Dual k (W j)) (v : W j),
      F (E (DirectSum.lof k ι _ j (ξ ⊗ₜ v))) = DirectSum.lof k ι _ j (ξ ⊗ₜ v) := fun j ξ v ↦ by
    have hξ : ∑ i, ξ (b j i) • (b j).coord i = ξ := (b j).sum_dual_apply_smul_coord ξ
    conv_rhs => rw [← hξ, TensorProduct.sum_tmul, map_sum]
    simp only [E, DirectSum.toModule_lof, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F, TensorProduct.smul_tmul]
  have hcomp : ∀ y, DirectSum.toModule k ι A (fun j ↦ coeffTensor (W j)) (F y) = basisCoeff W y := by
    intro y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha t z y _ _ hy =>
      rw [map_add, map_add, map_add, hy, basisCoeff]
      simp only [F, b, DFinsupp.lsum_single, LinearMap.comp_apply, DirectSum.toModule_lof,
        TensorProduct.mk_apply, coeffTensor_tmul]
      refine congrArg (· + _) ?_
      rw [DFinsupp.lsum_apply_apply]
      exact (DFinsupp.sumAddHom_single (fun i : Σ j, Fin (Module.finrank k (W j)) ↦
        ((W i.1).coeffLinearMap ((Module.finBasis k (W i.1)).coord i.2)).toAddMonoidHom) t z).symm
  refine ⟨fun y y' h ↦ ?_, fun a ↦ ?_⟩
  · have hFE' : F ∘ₗ E = LinearMap.id :=
      DirectSum.linearMap_ext k fun j ↦ TensorProduct.ext' fun ξ v ↦ hFE j ξ v
    have h' : E y = E y' := injective_basisCoeff W hW (by
      rw [← hcomp, ← hcomp, ← LinearMap.comp_apply F, ← LinearMap.comp_apply F, hFE']
      exact h)
    simpa [← LinearMap.comp_apply F, hFE'] using congrArg F h'
  · obtain ⟨N, ha⟩ := hcoeff a
    have ha' := coeffSpan_le_iSup W hall N (hss N) ha
    refine Submodule.iSup_induction _ (motive := fun a ↦ a ∈ LinearMap.range
      (DirectSum.toModule k ι A fun j ↦ coeffTensor (W j))) ha' (fun j a hj ↦ ?_) (zero_mem _)
      fun _ _ ↦ add_mem
    refine Submodule.iSup_induction _ (motive := fun a ↦ a ∈ LinearMap.range
      (DirectSum.toModule k ι A fun j ↦ coeffTensor (W j))) hj ?_ (zero_mem _)
      fun _ _ ↦ add_mem
    rintro ξ _ ⟨v, rfl⟩
    exact ⟨DirectSum.lof k ι _ j (ξ ⊗ₜ v), by simp⟩

end AlgClosed

end FDComod
