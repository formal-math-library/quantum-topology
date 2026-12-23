/-
The differential of the cobar complex by recursion, and the maps of cobar complexes.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Canon.RingTheory.HopfAlgebra.Comodule.Cobar

/-!
# The cobar complex by recursion

The cobar complex of a right comodule `M` and a left comodule `N` over a coalgebra `C` has the
terms `M ⊗ (C ⊗ (C ⊗ ⋯ ⊗ N))`.  Its differential is the coaction of `M`, less the differential of
the factors to the right of `M`, and so it is given by recursion.

## Main definitions

* `LeftComodule.cobarDiff Q n`: the differential of the factors to the right of `M`.
* `RightComodule.cobarMap hf hg`: the map of cobar complexes given by two equivariant maps.

## Main results

* `RightComodule.cobarDifferential_eq_sub`, `RightComodule.cobarComplex_d`: the recursion.
-/

open CategoryTheory Coalgebra
open scoped TensorProduct

universe u

noncomputable section

variable {R C M N M' N' : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N']

/-- The differential of the cobar complex on the factors `C ⊗ (C ⊗ ⋯ ⊗ N)` to the right of the
first one, by recursion. -/
def LeftComodule.cobarDiff (Q : LeftComodule R C N) :
    ∀ n, cobarTensor R C N n →ₗ[R] C ⊗[R] cobarTensor R C N n
  | 0 => Q.coact
  | n + 1 => (RightComodule.self R C).cobarCofaceZero (cobarTensor R C N n) -
      (cobarDiff Q n).lTensor C

/-- An alternating sum whose terms, but for the first one, are tensored maps. -/
private theorem altSum_eq_sub {L X Y : Type u} [AddCommGroup L] [Module R L] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (n : ℕ) (f : ℕ → X →ₗ[R] Y)
    (F : ℕ → L ⊗[R] X →ₗ[R] L ⊗[R] Y) (h : ∀ j, F (j + 1) = (f j).lTensor L) :
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F j =
      F 0 - (∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • f j).lTensor L := by
  simp_rw [Fin.sum_univ_succ, ← LinearMap.coe_lTensorHom, map_sum, map_zsmul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, h]
  simp

theorem LeftComodule.cobarDiff_eq_sum (Q : LeftComodule R C N) : ∀ n : ℕ,
    Q.cobarDiff n = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • Q.cobarTensorCoface n j
  | 0 => by
    rw [Fin.sum_univ_one]
    exact (one_smul ℤ Q.coact).symm
  | n + 1 =>
    (congrArg (fun f : cobarTensor R C N n →ₗ[R] C ⊗[R] cobarTensor R C N n =>
      (RightComodule.self R C).cobarCofaceZero (cobarTensor R C N n) - f.lTensor C)
        (cobarDiff_eq_sum Q n)).trans
      (altSum_eq_sub (n + 1) (Q.cobarTensorCoface n) (Q.cobarTensorCoface (n + 1))
        fun _ => rfl).symm

/-- **The differential of the cobar complex** is the coaction of the first factor, less the
differential of the others. -/
theorem RightComodule.cobarDifferential_eq_sub (P : RightComodule R C M) (Q : LeftComodule R C N)
    (n : ℕ) : P.cobarDifferential Q n =
      P.cobarCofaceZero (cobarTensor R C N n) - (Q.cobarDiff n).lTensor M := by
  rw [Q.cobarDiff_eq_sum]
  refine Eq.trans ?_ (altSum_eq_sub (n + 1) (Q.cobarTensorCoface n) (fun j => j.casesOn
    (P.cobarCofaceZero (cobarTensor R C N n)) fun j => (Q.cobarTensorCoface n j).lTensor M)
      fun _ => rfl)
  exact Finset.sum_congr rfl fun i _ => congrArg _ (i.cases rfl fun _ => rfl)

theorem RightComodule.cobarComplex_d (P : RightComodule R C M) (Q : LeftComodule R C N) (n : ℕ) :
    (P.cobarComplex Q).d n (n + 1) = ModuleCat.ofHom
      (P.cobarCofaceZero (cobarTensor R C N n) - (Q.cobarDiff n).lTensor M) := by
  rw [← cobarDifferential_eq_sub]
  simp only [cobarComplex, CochainComplex.of_d]
  rfl

theorem RightComodule.cobarCofaceZero_comp_map {P : RightComodule R C M}
    {P' : RightComodule R C M'} {f : M →ₗ[R] M'} (hf : P.IsEquivariant P' f) {X Y : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (t : X →ₗ[R] Y) :
    P'.cobarCofaceZero Y ∘ₗ TensorProduct.map f t =
      TensorProduct.map f (t.lTensor C) ∘ₗ P.cobarCofaceZero X := by
  refine TensorProduct.ext' fun m x => ?_
  change TensorProduct.assoc R M' C Y (P'.coact (f m) ⊗ₜ t x) =
    TensorProduct.map f (t.lTensor C) (TensorProduct.assoc R M C X (P.coact m ⊗ₜ x))
  rw [← hf.apply]
  induction P.coact m with
  | zero => simp
  | tmul a c => simp
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

/-- A map of the first factor and one of the others commute with the differential. -/
theorem RightComodule.cobarCofaceZero_sub_comp_map {P : RightComodule R C M}
    {P' : RightComodule R C M'} {f : M →ₗ[R] M'} (hf : P.IsEquivariant P' f) {X Y : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] {t : X →ₗ[R] Y}
    {δ : X →ₗ[R] C ⊗[R] X} {ε : Y →ₗ[R] C ⊗[R] Y} (ht : ε ∘ₗ t = t.lTensor C ∘ₗ δ) :
    (P'.cobarCofaceZero Y - ε.lTensor M') ∘ₗ TensorProduct.map f t =
      TensorProduct.map f (t.lTensor C) ∘ₗ (P.cobarCofaceZero X - δ.lTensor M) := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, cobarCofaceZero_comp_map hf,
    LinearMap.lTensor_comp_map, ht, LinearMap.map_comp_lTensor]

theorem LeftComodule.cobarDiff_comp_cobarTensorMap {Q : LeftComodule R C N}
    {Q' : LeftComodule R C N'} {g : N →ₗ[R] N'} (hg : Q'.coact ∘ₗ g = g.lTensor C ∘ₗ Q.coact) :
    ∀ n, Q'.cobarDiff n ∘ₗ cobarTensorMap .id g n =
      (cobarTensorMap .id g n).lTensor C ∘ₗ Q.cobarDiff n
  | 0 => hg
  | n + 1 => RightComodule.cobarCofaceZero_sub_comp_map (P := .self R C) (P' := .self R C)
      (f := .id) (by simp [RightComodule.IsEquivariant]) (cobarDiff_comp_cobarTensorMap hg n)

/-- **The map of cobar complexes** given by two equivariant maps. -/
def RightComodule.cobarMap {P : RightComodule R C M} {P' : RightComodule R C M'} {f : M →ₗ[R] M'}
    (hf : P.IsEquivariant P' f) {Q : LeftComodule R C N} {Q' : LeftComodule R C N'}
    {g : N →ₗ[R] N'} (hg : Q'.coact ∘ₗ g = g.lTensor C ∘ₗ Q.coact) :
    P.cobarComplex Q ⟶ P'.cobarComplex Q' :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (TensorProduct.map f (cobarTensorMap .id g n)))
    fun n => by
      rw [cobarComplex_d, cobarComplex_d]
      exact congrArg ModuleCat.ofHom
        (cobarCofaceZero_sub_comp_map hf (LeftComodule.cobarDiff_comp_cobarTensorMap hg n))
