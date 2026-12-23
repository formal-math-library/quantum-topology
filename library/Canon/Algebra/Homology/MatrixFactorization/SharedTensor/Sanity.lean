/-
Tests for the tensor product of matrix factorizations over shared variables.
-/
import Canon.Algebra.Homology.MatrixFactorization.SharedTensor
import Canon.Lemmas.MatrixFactorization.EvenUnit
import Canon.Lemmas.MatrixFactorization.PowerSeriesNotFree
import Canon.Lemmas.MatrixFactorization.SquareDifference
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Tests for `MatrixFactorization.HomotopyCategory.tensorShared`

* The completed tensor product: a scalar of the base ring may be moved across it; the completed
  tensor product of `A` and `B` themselves is `S`, and that of `K[[x, y]]` and `K[[y, z]]` over
  `K[[y]]` is `K[[x, y, z]]`; the completed tensor product with a zero module is zero; the
  completed tensor product of free modules is free on the products of the basis elements, while
  `K[[x, y, z]]` is not free over `K[[x, z]]`; without shared variables the inclusion of
  `K[[x, z]]` in `K[[x, y, z]]` is bijective; restriction of scalars along a homomorphism
  `R → S` preserves free modules when it is bijective, and when `S` is free over `R`; over a
  field, without outer variables, every module over `K[[x, z]]` is free.
* The tensor product of duplexes: the tensor product of a zero homomorphism with any
  homomorphism is zero; the differential of the tensor product of two rank-one factorizations,
  and a criterion for that tensor product not to be contractible.
* The tensor product `M ⊗_y N` over shared variables: the differential on elementary tensors in
  the four pairs of degrees; the action of `K[[x, z]]`; the modules are restrictions of free
  modules over `K[[x, y, z]]`; they are free over `K[[x, z]]` when there are no shared
  variables, and whenever `K[[x, y, z]]` is free over `K[[x, z]]`, for instance over a field
  without outer variables, so that `M ⊗_y N` is then a matrix factorization, as in the source;
  the images of the variables in `K[[x, y, z]]`, and a shared variable moves across the tensor
  product; the functor on homotopy classes of homomorphisms; if `M` or `N` is contractible, so
  is `M ⊗_y N`; if `M` and `N` are concentrated in even degree, so is `M ⊗_y N`.
* Iteration: `M ⊗_y N` is an admissible first argument of the tensor product of duplexes, and
  the differential of `(M ⊗_y N) ⊗_z P` on `a ⊗ p` is `d a ⊗ p + a ⊗ d p` for `a` even and
  `d a ⊗ p - a ⊗ d p` for `a` odd.
* An example: for `M = {x - y, x + y}`, a factorization of `x² - y²`, and
  `N = {y - z, y + z}`, a factorization of `y² - z²`, the differential of `M ⊗_y N` on the four
  basis elements; `M ⊗_y N` is not contractible, so it is not a zero object of the homotopy
  category.
* The degrees: for the factorizations `E` of `0(x) - 0(y)` and `E'` of `0(y) - 0(z)` with
  `E⁰ = K[[x, y]]`, `E'⁰ = K[[y, z]]` and zero odd parts, the even part of `E ⊗_y E'` is not
  zero and its odd part is zero.
-/

namespace MatrixFactorization.SharedTensorSanity

open CategoryTheory TensorProduct MatrixFactorization.HomotopyCategory.tensorShared

attribute [local instance] tensorModule tensorAlgebra restrictedModule_isScalarTower
  algebraSharedLeft algebraSharedRight algebraSharedTotal algebraLeftTotal algebraRightTotal
  isScalarTower_sharedLeft isScalarTower_sharedRight
attribute [local instance 10] restrictedModule

noncomputable section

section Completed

variable {C A B S : Type} [CommRing C] [CommRing A] [CommRing B] [CommRing S]
  [Algebra C A] [Algebra C B] [Algebra C S] [Algebra A S] [Algebra B S]
  [IsScalarTower C A S] [IsScalarTower C B S]

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module C M] [Module C N]
  [Module A M] [Module B N] [IsScalarTower C A M] [IsScalarTower C B N]

/-- The completed tensor product is balanced over the base ring `C`: a scalar of `C` may be moved
from the first factor to the second, and acts as its image in `S`. -/
theorem tmul_smul_comm (s : S) (c : C) (m : M) (n : N) :
    (CompletedTensor.tmul s (c • m) n : CompletedTensor C A B S M N) =
        CompletedTensor.tmul s m (c • n) ∧
      (CompletedTensor.tmul s (c • m) n : CompletedTensor C A B S M N) =
        algebraMap C S c • CompletedTensor.tmul s m n := by
  have h₁ : c • m = algebraMap C A c • m := (algebraMap_smul A c m).symm
  have h₂ : c • n = algebraMap C B c • n := (algebraMap_smul B c n).symm
  rw [h₁, h₂, CompletedTensor.tmul_smul_mid, CompletedTensor.tmul_smul_right,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact ⟨rfl, rfl⟩

/-- The completed tensor product of `A` and `B` themselves is `S`: the multiplication map
`s ⊗ (a ⊗ b) ↦ s a b` is an isomorphism of `S`-modules. -/
theorem exists_linearEquiv_self :
    ∃ e : CompletedTensor C A B S A B ≃ₗ[S] S, ∀ (s : S) (a : A) (b : B),
      e (CompletedTensor.tmul s a b) = s * (algebraMap A S a * algebraMap B S b) := by
  have h : LinearMap.toSpanSingleton S (CompletedTensor C A B S A B)
      (CompletedTensor.tmul 1 1 1) ∘ₗ CompletedTensor.mulMap C A B S = LinearMap.id := by
    refine CompletedTensor.hom_ext fun a b => ?_
    rw [LinearMap.comp_apply, CompletedTensor.mulMap_tmul, LinearMap.toSpanSingleton_apply,
      LinearMap.id_apply, one_mul, mul_smul]
    have ha : (CompletedTensor.tmul 1 a b : CompletedTensor C A B S A B) =
        CompletedTensor.tmul 1 (a • (1 : A)) (b • (1 : B)) := by
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [ha, CompletedTensor.tmul_smul_mid, CompletedTensor.tmul_smul_right]
  refine ⟨LinearEquiv.ofLinearMap (CompletedTensor.mulMap C A B S)
    (LinearMap.toSpanSingleton S _ (CompletedTensor.tmul 1 1 1)) ?_ h, fun s a b =>
      CompletedTensor.mulMap_tmul s a b⟩
  refine LinearMap.ext fun s => ?_
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, CompletedTensor.smul_tmul,
    CompletedTensor.mulMap_tmul, map_one, map_one, mul_one, mul_one, mul_one, LinearMap.id_apply]

/-- The element `s ⊗ (m ⊗ n)` is zero when `m` is zero. -/
theorem tmul_zero_mid (s : S) (n : N) :
    (CompletedTensor.tmul s (0 : M) n : CompletedTensor C A B S M N) = 0 := by
  have h := CompletedTensor.tmul_smul_mid (C := C) (B := B) s (0 : A) (0 : M) n
  rwa [zero_smul, map_zero, zero_smul] at h

/-- The element `s ⊗ (m ⊗ n)` is zero when `n` is zero. -/
theorem tmul_zero_right (s : S) (m : M) :
    (CompletedTensor.tmul s m (0 : N) : CompletedTensor C A B S M N) = 0 := by
  have h := CompletedTensor.tmul_smul_right (C := C) (A := A) s (0 : B) m (0 : N)
  rwa [zero_smul, map_zero, zero_smul] at h

/-- The completed tensor product of a zero module with any module is zero. -/
theorem subsingleton_completedTensor_left [Subsingleton M] :
    Subsingleton (CompletedTensor C A B S M N) := by
  have h : (LinearMap.id : CompletedTensor C A B S M N →ₗ[S] CompletedTensor C A B S M N) = 0 :=
    CompletedTensor.hom_ext fun m n => by
      rw [LinearMap.id_apply, LinearMap.zero_apply, Subsingleton.elim m 0, tmul_zero_mid]
  exact ⟨fun x y => (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩

/-- The completed tensor product of any module with a zero module is zero. -/
theorem subsingleton_completedTensor_right [Subsingleton N] :
    Subsingleton (CompletedTensor C A B S M N) := by
  have h : (LinearMap.id : CompletedTensor C A B S M N →ₗ[S] CompletedTensor C A B S M N) = 0 :=
    CompletedTensor.hom_ext fun m n => by
      rw [LinearMap.id_apply, LinearMap.zero_apply, Subsingleton.elim n 0, tmul_zero_right]
  exact ⟨fun x y => (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩

/-- The completed tensor product of free modules is free: for a basis `bM` of `M` over `A` and
a basis `bN` of `N` over `B`, the elements `1 ⊗ (bM i ⊗ bN j)` form a basis over `S`. -/
theorem exists_basis {ι κ : Type} (bM : Module.Basis ι A M) (bN : Module.Basis κ B N) :
    ∃ b : Module.Basis (ι × κ) S (CompletedTensor C A B S M N),
      ∀ i j, b (i, j) = CompletedTensor.tmul 1 (bM i) (bN j) := by
  classical
  let v : ι × κ → CompletedTensor C A B S M N := fun p => CompletedTensor.tmul 1 (bM p.1) (bN p.2)
  let c : ι × κ → CompletedTensor C A B S M N →ₗ[S] S := fun p =>
    CompletedTensor.mulMap C A B S ∘ₗ CompletedTensor.map C A B S (bM.coord p.1) (bN.coord p.2)
  have hc : ∀ p q, c p (v q) = if q = p then 1 else 0 := by
    intro p q
    change CompletedTensor.mulMap C A B S (CompletedTensor.map C A B S (bM.coord p.1)
      (bN.coord p.2) (CompletedTensor.tmul 1 (bM q.1) (bN q.2))) = _
    rw [CompletedTensor.map_tmul, CompletedTensor.mulMap_tmul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply,
      one_mul]
    by_cases h₁ : q.1 = p.1
    · by_cases h₂ : q.2 = p.2
      · rw [if_pos h₁, if_pos h₂, if_pos (Prod.ext h₁ h₂), map_one, map_one, one_mul]
      · rw [if_neg h₂, if_neg fun h => h₂ (congrArg Prod.snd h), map_zero, mul_zero]
    · rw [if_neg h₁, if_neg fun h => h₁ (congrArg Prod.fst h), map_zero, zero_mul]
  have hli : LinearIndependent S v := by
    refine linearIndependent_iff'.2 fun t g hg p hp => ?_
    have h := congrArg (c p) hg
    rw [map_sum, map_zero] at h
    rw [← h, Finset.sum_eq_single p]
    · rw [map_smul, hc, if_pos rfl, smul_eq_mul, mul_one]
    · intro q _ hq
      rw [map_smul, hc, if_neg hq, smul_zero]
    · intro hp'
      exact absurd hp hp'
  have hsp : ⊤ ≤ Submodule.span S (Set.range v) := by
    have h₁ : ∀ (i : ι) (n : N), (CompletedTensor.tmul 1 (bM i) n :
        CompletedTensor C A B S M N) ∈ Submodule.span S (Set.range v) := by
      intro i n
      refine Submodule.span_induction (p := fun n _ => (CompletedTensor.tmul 1 (bM i) n :
        CompletedTensor C A B S M N) ∈ Submodule.span S (Set.range v)) ?_ ?_ ?_ ?_ (bN.mem_span n)
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      · rw [tmul_zero_right]
        exact Submodule.zero_mem _
      · intro n n' _ _ hn hn'
        rw [CompletedTensor.tmul_add_right]
        exact Submodule.add_mem _ hn hn'
      · intro b n _ hn
        rw [CompletedTensor.tmul_smul_right]
        exact Submodule.smul_mem _ _ hn
    have h₂ : ∀ (m : M) (n : N), (CompletedTensor.tmul 1 m n :
        CompletedTensor C A B S M N) ∈ Submodule.span S (Set.range v) := by
      intro m n
      refine Submodule.span_induction (p := fun m _ => (CompletedTensor.tmul 1 m n :
        CompletedTensor C A B S M N) ∈ Submodule.span S (Set.range v)) ?_ ?_ ?_ ?_ (bM.mem_span m)
      · rintro _ ⟨i, rfl⟩
        exact h₁ i n
      · rw [tmul_zero_mid]
        exact Submodule.zero_mem _
      · intro m m' _ _ hm hm'
        rw [CompletedTensor.tmul_add_mid]
        exact Submodule.add_mem _ hm hm'
      · intro a m _ hm
        rw [CompletedTensor.tmul_smul_mid]
        exact Submodule.smul_mem _ _ hm
    intro x _
    have key : ∀ x : S ⊗[A ⊗[C] B] (M ⊗[C] N), x ∈ Submodule.span S (Set.range v) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul s t =>
        induction t using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
        | tmul m n =>
          have e : s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n) =
              s • (CompletedTensor.tmul 1 m n : CompletedTensor C A B S M N) := by
            rw [CompletedTensor.smul_tmul, mul_one]
            rfl
          rw [e]
          exact Submodule.smul_mem _ _ (h₂ m n)
        | add t t' ht ht' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ht ht'
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    exact key x
  exact ⟨Module.Basis.mk hli hsp, fun i j => Module.Basis.mk_apply hli hsp (i, j)⟩

/-- The completed tensor product of free modules is a free module over `S`. -/
theorem free_completedTensor [Module.Free A M] [Module.Free B N] :
    Module.Free S (CompletedTensor C A B S M N) := by
  obtain ⟨b, -⟩ := exists_basis (C := C) (S := S) (Module.Free.chooseBasis A M)
    (Module.Free.chooseBasis B N)
  exact Module.Free.of_basis b

end Completed

section PowerSeriesRing

variable {K X Y Z : Type} [CommRing K]

/-- The completed tensor product of `K[[x, y]]` and `K[[y, z]]` over `K[[y]]` is `K[[x, y, z]]`:
the map `s ⊗ (f ⊗ g) ↦ s f g` is an isomorphism of modules over `K[[x, y, z]]`. -/
theorem exists_linearEquiv_mvPowerSeries :
    ∃ e : CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (Y ⊕ Z) K)
        (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (Y ⊕ Z) K) ≃ₗ[
          MvPowerSeries (X ⊕ Y ⊕ Z) K] MvPowerSeries (X ⊕ Y ⊕ Z) K,
      ∀ (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (f : MvPowerSeries (X ⊕ Y) K)
        (g : MvPowerSeries (Y ⊕ Z) K), e (CompletedTensor.tmul s f g) =
          s * (algebraMap (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) f *
            algebraMap (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) g) :=
  exists_linearEquiv_self

/-- The ring `K[[x, y, z]]`, restricted to `K[[x, z]]`, is not a free module as soon as there are
a variable `x_i` and a shared variable `y_j` and `K` is not the zero ring: the modules of
`M ⊗_y N`, which are free over `K[[x, y, z]]`, are in general not free over `K[[x, z]]`. -/
theorem not_free_restrictScalars_outerInclusion [Nontrivial K] (i : X) (j : Y) :
    ¬ Module.Free (MvPowerSeries (X ⊕ Z) K)
      ((ModuleCat.restrictScalars (outerInclusion K X Y Z)).obj
        (ModuleCat.of (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K))) :=
  MvPowerSeries.not_free_of_notMem_range (K := K)
    (Function.Embedding.sumMap (Function.Embedding.refl X)
      (Function.Embedding.inr : Z ↪ Y ⊕ Z)) (Sum.inl i) (t := Sum.inr (Sum.inl j))
    (by rintro ⟨a | a, h⟩ <;> simp at h)

/-- Restriction of scalars along a bijective ring homomorphism preserves free modules. -/
theorem free_restrictScalars_of_bijective {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) (P : ModuleCat.{0} S) [Module.Free S P] :
    Module.Free R ((ModuleCat.restrictScalars φ).obj P) := by
  let _ : Module S ((ModuleCat.restrictScalars φ).obj P) := P.isModule
  have b : Module.Basis (Module.Free.ChooseBasisIndex S P) S
      ((ModuleCat.restrictScalars φ).obj P) := Module.Free.chooseBasis S P
  exact Module.Free.of_basis (b.mapCoeffs (RingEquiv.ofBijective φ hφ).symm fun c x => by
    show φ ((RingEquiv.ofBijective φ hφ).symm c) • x = c • x
    rw [show φ ((RingEquiv.ofBijective φ hφ).symm c) = c from
      (RingEquiv.ofBijective φ hφ).apply_symm_apply c])

/-- Without shared variables the inclusion of `K[[x, z]]` in `K[[x, y, z]]` is bijective. -/
theorem outerInclusion_bijective [IsEmpty Y] : Function.Bijective (outerInclusion K X Y Z) :=
  (MvPowerSeries.renameEquiv K
    (Equiv.sumCongr (Equiv.refl X) (Equiv.emptySum Y Z).symm)).bijective

/-- Restriction of scalars along a ring homomorphism `φ : R → S` preserves free modules when `S`
itself, restricted along `φ`, is a free `R`-module. -/
theorem free_restrictScalars_of_free {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Module.Free R ((ModuleCat.restrictScalars φ).obj (ModuleCat.of S S)))
    (P : ModuleCat.{0} S) [Module.Free S P] :
    Module.Free R ((ModuleCat.restrictScalars φ).obj P) := by
  let _ : Module R S := Module.compHom S φ
  let _ : Module S ((ModuleCat.restrictScalars φ).obj P) := P.isModule
  have : IsScalarTower R S ((ModuleCat.restrictScalars φ).obj P) :=
    ⟨fun r s x => mul_smul (φ r) s (show (P : Type) from x)⟩
  have c : Module.Basis (Module.Free.ChooseBasisIndex R
      ((ModuleCat.restrictScalars φ).obj (ModuleCat.of S S))) R S :=
    Module.Free.chooseBasis R ((ModuleCat.restrictScalars φ).obj (ModuleCat.of S S))
  have b : Module.Basis (Module.Free.ChooseBasisIndex S P) S
      ((ModuleCat.restrictScalars φ).obj P) := Module.Free.chooseBasis S P
  exact Module.Free.of_basis (c.smulTower b)

/-- Over a field `F`, without the outer variables `x` and `z`, every module over `F[[x, z]]` is
free: `F[[x, z]]` is then the field `F` itself. -/
theorem free_of_isEmpty_of_field {F : Type} [Field F] [IsEmpty X] [IsEmpty Z]
    (P : ModuleCat.{0} (MvPowerSeries (X ⊕ Z) F)) : Module.Free (MvPowerSeries (X ⊕ Z) F) P := by
  let e : MvPowerSeries (X ⊕ Z) F ≃+* F := (MvPowerSeries.isEmptyEquiv (X ⊕ Z) F).toRingEquiv
  let _ : Module F P := Module.compHom P e.symm.toRingHom
  have b : Module.Basis (Module.Free.ChooseBasisIndex F P) F P := Module.Free.chooseBasis F P
  exact Module.Free.of_basis (b.mapCoeffs e.symm fun c x => by
    show e.symm c • x = c • x
    rfl)

end PowerSeriesRing

section DuplexLevel

variable {C A B S R : Type} [CommRing C] [CommRing A] [CommRing B] [CommRing S] [CommRing R]
  [Algebra C A] [Algebra C B] [Algebra C S] [Algebra A S] [Algebra B S]
  [IsScalarTower C A S] [IsScalarTower C B S]

variable {M N M' N' : Type} [AddCommGroup M] [AddCommGroup N] [Module C M] [Module C N]
  [Module A M] [Module B N] [IsScalarTower C A M] [IsScalarTower C B N]
  [AddCommGroup M'] [AddCommGroup N'] [Module C M'] [Module C N']
  [Module A M'] [Module B N'] [IsScalarTower C A M'] [IsScalarTower C B N']

/-- The map of completed tensor products induced by the zero map and any map is zero. -/
theorem map_zero_left (g : N →ₗ[B] N') :
    CompletedTensor.map C A B S (0 : M →ₗ[A] M') g = 0 :=
  CompletedTensor.hom_ext fun m n => by
    rw [CompletedTensor.map_tmul, LinearMap.zero_apply, tmul_zero_mid, LinearMap.zero_apply]

/-- The map of completed tensor products induced by any map and the zero map is zero. -/
theorem map_zero_right (f : M →ₗ[A] M') :
    CompletedTensor.map C A B S f (0 : N →ₗ[B] N') = 0 :=
  CompletedTensor.hom_ext fun m n => by
    rw [CompletedTensor.map_tmul, LinearMap.zero_apply, tmul_zero_right, LinearMap.zero_apply]

variable {a : A} {b : B} {P P' : Duplex.{0} A a} {Q Q' : Duplex.{0} B b} (φ : R →+* S) {w : R}

/-- The tensor product of the zero homomorphism with any homomorphism of duplexes is zero. -/
theorem completedTensorHom_zero_left (g : Q ⟶ Q')
    (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.completedTensorHom C φ (0 : P ⟶ P') g hw = 0 := by
  refine Duplex.Hom.ext ?_ ?_
  · refine LinearMap.ext fun x => ?_
    change ((CompletedTensor.map C A B S (0 : P.X₀ →ₗ[A] P'.X₀) g.f₀).prodMap
      (CompletedTensor.map C A B S (0 : P.X₁ →ₗ[A] P'.X₁) g.f₁)) x = 0
    rw [map_zero_left, map_zero_left, LinearMap.prodMap_zero]
    rfl
  · refine LinearMap.ext fun x => ?_
    change ((CompletedTensor.map C A B S (0 : P.X₀ →ₗ[A] P'.X₀) g.f₁).prodMap
      (CompletedTensor.map C A B S (0 : P.X₁ →ₗ[A] P'.X₁) g.f₀)) x = 0
    rw [map_zero_left, map_zero_left, LinearMap.prodMap_zero]
    rfl

/-- The tensor product of any homomorphism of duplexes with the zero homomorphism is zero. -/
theorem completedTensorHom_zero_right (f : P ⟶ P')
    (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.completedTensorHom C φ f (0 : Q ⟶ Q') hw = 0 := by
  refine Duplex.Hom.ext ?_ ?_
  · refine LinearMap.ext fun x => ?_
    change ((CompletedTensor.map C A B S f.f₀ (0 : Q.X₀ →ₗ[B] Q'.X₀)).prodMap
      (CompletedTensor.map C A B S f.f₁ (0 : Q.X₁ →ₗ[B] Q'.X₁))) x = 0
    rw [map_zero_right, map_zero_right, LinearMap.prodMap_zero]
    rfl
  · refine LinearMap.ext fun x => ?_
    change ((CompletedTensor.map C A B S f.f₀ (0 : Q.X₁ →ₗ[B] Q'.X₁)).prodMap
      (CompletedTensor.map C A B S f.f₁ (0 : Q.X₀ →ₗ[B] Q'.X₀))) x = 0
    rw [map_zero_right, map_zero_right, LinearMap.prodMap_zero]
    rfl

variable (C) (a₀ a₁ : A) (b₀ b₁ : B) {wa : A} {wb : B} (ha : a₀ * a₁ = wa) (hb : b₀ * b₁ = wb)

/-- The tensor product of the rank-one factorizations `{a₀, a₁}` and `{b₀, b₁}`, whose modules
are copies of `A` and of `B`: the differential sends `m ⊗ n ∈ M⁰ ⊗ N⁰` to
`b₀ (m ⊗ n) ∈ M⁰ ⊗ N¹` plus `a₀ (m ⊗ n) ∈ M¹ ⊗ N⁰`, and `m ⊗ n ∈ M¹ ⊗ N¹` to
`a₁ (m ⊗ n) ∈ M⁰ ⊗ N¹` minus `b₁ (m ⊗ n) ∈ M¹ ⊗ N⁰`. -/
theorem completedTensor_rankOne_d₀ (hw : algebraMap A S wa + algebraMap B S wb = φ w) (s : S)
    (m : (Duplex.rankOne a₀ a₁ ha).X₀) (n : (Duplex.rankOne b₀ b₁ hb).X₀) :
    (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).d₀
        (CompletedTensor.tmul (C := C) s m n, 0) =
      (CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₀ * s) m n,
        CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₀ * s) m n) ∧
    (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).d₀
        (0, CompletedTensor.tmul (C := C) s m n) =
      (CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₁ * s) m n,
        -CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₁ * s) m n) := by
  have eA : ∀ a : A, CompletedTensor.tmul (C := C) (B := B) s (a • m) n =
      CompletedTensor.tmul (algebraMap A S a * s) m n := fun a =>
    (CompletedTensor.tmul_smul_mid s a m n).trans (CompletedTensor.smul_tmul _ _ _ _)
  have eB : ∀ b : B, CompletedTensor.tmul (C := C) (A := A) s m (b • n) =
      CompletedTensor.tmul (algebraMap B S b * s) m n := fun b =>
    (CompletedTensor.tmul_smul_right s b m n).trans (CompletedTensor.smul_tmul _ _ _ _)
  constructor
  · change tensorD₀ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb)
      (CompletedTensor.tmul (C := C) s m n, 0) = _
    simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
      map_zero, add_zero]
    exact Prod.ext (eB b₀) (eA a₀)
  · change tensorD₀ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb)
      (0, CompletedTensor.tmul (C := C) s m n) = _
    simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
      map_zero, zero_add, LinearMap.neg_apply]
    exact Prod.ext (eA a₁) (congrArg Neg.neg (eB b₁))

/-- The tensor product of the rank-one factorizations `{a₀, a₁}` and `{b₀, b₁}`: the differential
sends `m ⊗ n ∈ M⁰ ⊗ N¹` to `b₁ (m ⊗ n) ∈ M⁰ ⊗ N⁰` plus `a₀ (m ⊗ n) ∈ M¹ ⊗ N¹`, and
`m ⊗ n ∈ M¹ ⊗ N⁰` to `a₁ (m ⊗ n) ∈ M⁰ ⊗ N⁰` minus `b₀ (m ⊗ n) ∈ M¹ ⊗ N¹`. -/
theorem completedTensor_rankOne_d₁ (hw : algebraMap A S wa + algebraMap B S wb = φ w) (s : S)
    (m : (Duplex.rankOne a₀ a₁ ha).X₀) (n : (Duplex.rankOne b₀ b₁ hb).X₀) :
    (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).d₁
        (CompletedTensor.tmul (C := C) s m n, 0) =
      (CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₁ * s) m n,
        CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₀ * s) m n) ∧
    (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).d₁
        (0, CompletedTensor.tmul (C := C) s m n) =
      (CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₁ * s) m n,
        -CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₀ * s) m n) := by
  have eA : ∀ a : A, CompletedTensor.tmul (C := C) (B := B) s (a • m) n =
      CompletedTensor.tmul (algebraMap A S a * s) m n := fun a =>
    (CompletedTensor.tmul_smul_mid s a m n).trans (CompletedTensor.smul_tmul _ _ _ _)
  have eB : ∀ b : B, CompletedTensor.tmul (C := C) (A := A) s m (b • n) =
      CompletedTensor.tmul (algebraMap B S b * s) m n := fun b =>
    (CompletedTensor.tmul_smul_right s b m n).trans (CompletedTensor.smul_tmul _ _ _ _)
  constructor
  · change tensorD₁ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb)
      (CompletedTensor.tmul (C := C) s m n, 0) = _
    simp only [tensorD₁, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
      map_zero, add_zero]
    exact Prod.ext (eB b₁) (eA a₀)
  · change tensorD₁ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb)
      (0, CompletedTensor.tmul (C := C) s m n) = _
    simp only [tensorD₁, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
      map_zero, zero_add, LinearMap.neg_apply]
    exact Prod.ext (eA a₁) (congrArg Neg.neg (eB b₀))

/-- The tensor product of the rank-one factorizations `{a₀, a₁}` and `{b₀, b₁}`: the component
in `M⁰ ⊗ N⁰` of the differential of any element is the sum of a multiple of `b₁` and a multiple
of `a₁`. -/
theorem completedTensor_rankOne_d₁_fst (hw : algebraMap A S wa + algebraMap B S wb = φ w)
    (u : (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).X₁) :
    ∃ p q : CompletedTensor C A B S (Duplex.rankOne a₀ a₁ ha).X₀ (Duplex.rankOne b₀ b₁ hb).X₀,
      ((Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb) hw).d₁
        u).1 = algebraMap B S b₁ • p + algebraMap A S a₁ • q := by
  refine ⟨CompletedTensor.map C A B S LinearMap.id
      (LinearMap.id : (Duplex.rankOne b₀ b₁ hb).X₁ →ₗ[B] (Duplex.rankOne b₀ b₁ hb).X₀) u.1,
    CompletedTensor.map C A B S
      (LinearMap.id : (Duplex.rankOne a₀ a₁ ha).X₁ →ₗ[A] (Duplex.rankOne a₀ a₁ ha).X₀)
      LinearMap.id u.2, ?_⟩
  have e₁ : CompletedTensor.map C A B S
        (LinearMap.id : (Duplex.rankOne a₀ a₁ ha).X₀ →ₗ[A] (Duplex.rankOne a₀ a₁ ha).X₀)
        (Duplex.rankOne b₀ b₁ hb).d₁ =
      algebraMap B S b₁ • CompletedTensor.map C A B S LinearMap.id
        (LinearMap.id : (Duplex.rankOne b₀ b₁ hb).X₁ →ₗ[B] (Duplex.rankOne b₀ b₁ hb).X₀) :=
    CompletedTensor.map_smul_right b₁ _ _
  have e₂ : CompletedTensor.map C A B S (Duplex.rankOne a₀ a₁ ha).d₁
        (LinearMap.id : (Duplex.rankOne b₀ b₁ hb).X₀ →ₗ[B] (Duplex.rankOne b₀ b₁ hb).X₀) =
      algebraMap A S a₁ • CompletedTensor.map C A B S
        (LinearMap.id : (Duplex.rankOne a₀ a₁ ha).X₁ →ₗ[A] (Duplex.rankOne a₀ a₁ ha).X₀)
        LinearMap.id :=
    CompletedTensor.map_smul_left a₁ _ _
  change (CompletedTensor.map C A B S LinearMap.id (Duplex.rankOne b₀ b₁ hb).d₁) u.1 +
    (CompletedTensor.map C A B S (Duplex.rankOne a₀ a₁ ha).d₁ LinearMap.id) u.2 = _
  rw [e₁, e₂]
  rfl

/-- A criterion against contractibility: if the identity of a duplex `T` is homotopic to zero,
an additive map `Ψ` on `T⁰` that kills the multiples of `r` and the boundaries takes the same
value on `a` and `b` whenever the differential of `a - b` is a multiple of `r`. -/
theorem map_eq_of_homotopy_id_zero {T : Duplex.{0} R w} (h : Duplex.Homotopy (𝟙 T) 0)
    {L : Type} [AddCommGroup L] (Ψ : T.X₀ →+ L) (r : R) (hr : ∀ t : T.X₀, Ψ (r • t) = 0)
    (hd : ∀ u : T.X₁, Ψ (T.d₁ u) = 0) (a b : T.X₀) (c : T.X₁)
    (hab : T.d₀ a - T.d₀ b = r • c) : Ψ a = Ψ b := by
  have e := LinearMap.congr_fun h.eq₀ (a - b)
  rw [Duplex.id_f₀, Duplex.zero_f₀, sub_zero, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_sub, hab, map_smul] at e
  have e' := congrArg Ψ e
  rw [map_sub, map_add, hr, hd, add_zero, sub_eq_zero] at e'
  exact e'

/-- A criterion against contractibility for the tensor product of the rank-one factorizations
`{a₀, a₁}` and `{b₀, b₁}`.  Suppose that `b₀ - a₁` and `-(a₀ + b₁)` have the same image `-r` in
`S`, with `r` in `R`, and that a ring homomorphism `χ` on `S` kills `r`, `a₁` and `b₁`.  If a
linear map `Φ` on `M⁰ ⊗ N⁰` has `χ (Φ (1 ⊗ (m ⊗ n))) ≠ 0`, then the identity of the tensor
product is not homotopic to zero. -/
theorem completedTensor_rankOne_not_contractible
    (hw : algebraMap A S wa + algebraMap B S wb = φ w) {L : Type} [CommRing L] (χ : S →+* L)
    (r : R) (h₀ : algebraMap B S b₀ - algebraMap A S a₁ = -φ r)
    (h₁ : algebraMap A S a₀ + algebraMap B S b₁ = φ r) (hr : χ (φ r) = 0)
    (ha₁ : χ (algebraMap A S a₁) = 0) (hb₁ : χ (algebraMap B S b₁) = 0)
    (Φ : CompletedTensor C A B S (Duplex.rankOne a₀ a₁ ha).X₀ (Duplex.rankOne b₀ b₁ hb).X₀ →ₗ[S]
      S)
    (m : (Duplex.rankOne a₀ a₁ ha).X₀) (n : (Duplex.rankOne b₀ b₁ hb).X₀)
    (hΦ : χ (Φ (CompletedTensor.tmul 1 m n)) ≠ 0) :
    ¬ Duplex.homotopic (𝟙 (Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha)
      (Duplex.rankOne b₀ b₁ hb) hw)) 0 := by
  rintro ⟨h⟩
  refine hΦ ?_
  have main := map_eq_of_homotopy_id_zero h
    (χ.toAddMonoidHom.comp (Φ.toAddMonoidHom.comp (AddMonoidHom.fst _ _))) r ?_ ?_
    (CompletedTensor.tmul (C := C) 1 m n, 0) (0, CompletedTensor.tmul (C := C) 1 m n)
    (-CompletedTensor.tmul (C := C) (A := A) (B := B) 1 m n,
      CompletedTensor.tmul (C := C) (A := A) (B := B) 1 m n) ?_
  · exact main.trans (by
      show χ (Φ 0) = 0
      rw [map_zero, map_zero])
  · intro t
    show χ (Φ (φ r • t.1)) = 0
    rw [map_smul, smul_eq_mul, map_mul, hr, zero_mul]
  · intro u
    obtain ⟨p, q, hpq⟩ := completedTensor_rankOne_d₁_fst C φ a₀ a₁ b₀ b₁ ha hb hw u
    show χ (Φ ((Duplex.completedTensor C φ (Duplex.rankOne a₀ a₁ ha) (Duplex.rankOne b₀ b₁ hb)
      hw).d₁ u).1) = 0
    rw [hpq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hb₁, ha₁, zero_mul, zero_mul, add_zero]
  · obtain ⟨e₁, e₂⟩ := completedTensor_rankOne_d₀ C φ a₀ a₁ b₀ b₁ ha hb hw 1 m n
    rw [e₁, e₂]
    refine Prod.ext ?_ ?_
    · show CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₀ * 1) m n -
        CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₁ * 1) m n =
          φ r • (-CompletedTensor.tmul (C := C) (A := A) (B := B) 1 m n)
      rw [← CompletedTensor.smul_tmul, ← CompletedTensor.smul_tmul, ← sub_smul, h₀, neg_smul]
      exact (smul_neg _ _).symm
    · show CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap A S a₀ * 1) m n -
        -CompletedTensor.tmul (C := C) (A := A) (B := B) (algebraMap B S b₁ * 1) m n =
          φ r • CompletedTensor.tmul (C := C) (A := A) (B := B) 1 m n
      rw [sub_neg_eq_add, ← CompletedTensor.smul_tmul, ← CompletedTensor.smul_tmul, ← add_smul,
        h₁]
      rfl

end DuplexLevel

section PowerSeries

variable {K X Y Z : Type} [CommRing K] (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K)
  (w₃ : MvPowerSeries Z K)
  (M : MatrixFactorization.{0} (MvPowerSeries (X ⊕ Y) K)
    (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
      MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂))
  (N : MatrixFactorization.{0} (MvPowerSeries (Y ⊕ Z) K)
    (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
      MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃))

/-- The differential on `m ⊗ n` with `m ∈ M⁰`, `n ∈ N⁰` is `d m ⊗ n + m ⊗ d n`. -/
theorem tensorShared_d₀_tmul_even (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₀)
    (n : N.obj.X₀) :
    ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₀
        (CompletedTensor.tmul s m n, 0) =
      (CompletedTensor.tmul s m (N.obj.d₀ n), CompletedTensor.tmul s (M.obj.d₀ m) n) := by
  change tensorD₀ M.obj N.obj (CompletedTensor.tmul s m n, 0) = _
  simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    add_zero, CompletedTensor.map_tmul, LinearMap.id_apply]

/-- The differential on `m ⊗ n` with `m ∈ M¹`, `n ∈ N¹` is `d m ⊗ n - m ⊗ d n`. -/
theorem tensorShared_d₀_tmul_odd (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₁)
    (n : N.obj.X₁) :
    ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₀
        (0, CompletedTensor.tmul s m n) =
      (CompletedTensor.tmul s (M.obj.d₁ m) n, -CompletedTensor.tmul s m (N.obj.d₁ n)) := by
  change tensorD₀ M.obj N.obj (0, CompletedTensor.tmul s m n) = _
  simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    zero_add, CompletedTensor.map_tmul, LinearMap.id_apply, LinearMap.neg_apply]

/-- The differential on `m ⊗ n` with `m ∈ M⁰`, `n ∈ N¹` is `d m ⊗ n + m ⊗ d n`. -/
theorem tensorShared_d₁_tmul_even (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₀)
    (n : N.obj.X₁) :
    ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₁
        (CompletedTensor.tmul s m n, 0) =
      (CompletedTensor.tmul s m (N.obj.d₁ n), CompletedTensor.tmul s (M.obj.d₀ m) n) := by
  change tensorD₁ M.obj N.obj (CompletedTensor.tmul s m n, 0) = _
  simp only [tensorD₁, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    add_zero, CompletedTensor.map_tmul, LinearMap.id_apply]

/-- The differential on `m ⊗ n` with `m ∈ M¹`, `n ∈ N⁰` is `d m ⊗ n - m ⊗ d n`. -/
theorem tensorShared_d₁_tmul_odd (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₁)
    (n : N.obj.X₀) :
    ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₁
        (0, CompletedTensor.tmul s m n) =
      (CompletedTensor.tmul s (M.obj.d₁ m) n, -CompletedTensor.tmul s m (N.obj.d₀ n)) := by
  change tensorD₁ M.obj N.obj (0, CompletedTensor.tmul s m n) = _
  simp only [tensorD₁, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    zero_add, CompletedTensor.map_tmul, LinearMap.id_apply, LinearMap.neg_apply]

/-- A power series in the outer variables `x`, `z` acts on the tensor product through its image
in `K[[x, y, z]]`. -/
theorem tensorShared_smul (r : MvPowerSeries (X ⊕ Z) K)
    (t : ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀) :
    (r • t).1 = MvPowerSeries.rename (Function.Embedding.sumMap (Function.Embedding.refl X)
        (Function.Embedding.inr : Z ↪ Y ⊕ Z)) r • t.1 ∧
      (r • t).2 = MvPowerSeries.rename (Function.Embedding.sumMap (Function.Embedding.refl X)
        (Function.Embedding.inr : Z ↪ Y ⊕ Z)) r • t.2 :=
  ⟨rfl, rfl⟩

/-- The modules of `M ⊗_y N` are the restrictions to `K[[x, z]]` of free modules over
`K[[x, y, z]]`: the tensor product is a factorization with free modules over `K[[x, y, z]]`,
regarded over `K[[x, z]]`. -/
theorem tensorShared_exists_free :
    ∃ P₀ P₁ : ModuleCat.{0} (MvPowerSeries (X ⊕ Y ⊕ Z) K),
      Module.Free (MvPowerSeries (X ⊕ Y ⊕ Z) K) P₀ ∧
      Module.Free (MvPowerSeries (X ⊕ Y ⊕ Z) K) P₁ ∧
      ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀ =
        (ModuleCat.restrictScalars (outerInclusion K X Y Z)).obj P₀ ∧
      ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁ =
        (ModuleCat.restrictScalars (outerInclusion K X Y Z)).obj P₁ := by
  have h₀ := M.property.1
  have h₁ := M.property.2
  have k₀ := N.property.1
  have k₁ := N.property.2
  have f : ∀ (P : ModuleCat.{0} (MvPowerSeries (X ⊕ Y) K))
      (Q : ModuleCat.{0} (MvPowerSeries (Y ⊕ Z) K)),
      Module.Free (MvPowerSeries (X ⊕ Y) K) P → Module.Free (MvPowerSeries (Y ⊕ Z) K) Q →
      Module.Free (MvPowerSeries (X ⊕ Y ⊕ Z) K) (CompletedTensor (MvPowerSeries Y K)
        (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) P Q) :=
    fun P Q _ _ => free_completedTensor
  have f₀₀ := f _ _ h₀ k₀
  have f₁₁ := f _ _ h₁ k₁
  have f₀₁ := f _ _ h₀ k₁
  have f₁₀ := f _ _ h₁ k₀
  exact ⟨ModuleCat.of _ (CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₀ N.obj.X₀ ×
        CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
          (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₁ N.obj.X₁),
    ModuleCat.of _ (CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₀ N.obj.X₁ ×
        CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
          (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₁ N.obj.X₀),
    Module.Free.prod _ _ _, Module.Free.prod _ _ _, rfl, rfl⟩

/-- Without shared variables the tensor product is a matrix factorization, as in the source: if
the set `y` is empty, the modules of `M ⊗_y N` are free over `K[[x, z]]`. -/
theorem tensorShared_free_of_isEmpty [IsEmpty Y] :
    Module.Free (MvPowerSeries (X ⊕ Z) K)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀ ∧
      Module.Free (MvPowerSeries (X ⊕ Z) K)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁ := by
  obtain ⟨P₀, P₁, h₀, h₁, e₀, e₁⟩ := tensorShared_exists_free w₁ w₂ w₃ M N
  rw [e₀, e₁]
  exact ⟨free_restrictScalars_of_bijective _ outerInclusion_bijective P₀,
    free_restrictScalars_of_bijective _ outerInclusion_bijective P₁⟩

/-- The source's target, where its claim of freeness holds: if `K[[x, y, z]]` is a free module
over `K[[x, z]]`, the modules of `M ⊗_y N` are free over `K[[x, z]]`, so that `M ⊗_y N` is a
matrix factorization of `w₁(x) - w₃(z)`. -/
theorem tensorShared_free_of_free
    (h : Module.Free (MvPowerSeries (X ⊕ Z) K)
      ((ModuleCat.restrictScalars (outerInclusion K X Y Z)).obj
        (ModuleCat.of (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K)))) :
    Module.Free (MvPowerSeries (X ⊕ Z) K)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀ ∧
      Module.Free (MvPowerSeries (X ⊕ Z) K)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁ := by
  obtain ⟨P₀, P₁, h₀, h₁, e₀, e₁⟩ := tensorShared_exists_free w₁ w₂ w₃ M N
  rw [e₀, e₁]
  exact ⟨free_restrictScalars_of_free _ h P₀, free_restrictScalars_of_free _ h P₁⟩

/-- The degrees add: if `M` and `N` are concentrated in even degree, that is `M¹ = 0` and
`N¹ = 0`, then so is `M ⊗_y N`: its odd part `(M⁰ ⊗̂ N¹) ⊕ (M¹ ⊗̂ N⁰)` is zero. -/
theorem tensorShared_subsingleton_X₁ [Subsingleton M.obj.X₁] [Subsingleton N.obj.X₁] :
    Subsingleton ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁ := by
  have h₁ : Subsingleton (CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₀ N.obj.X₁) :=
    subsingleton_completedTensor_right
  have h₂ : Subsingleton (CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₁ N.obj.X₀) :=
    subsingleton_completedTensor_left
  exact inferInstanceAs (Subsingleton (CompletedTensor (MvPowerSeries Y K)
    (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K)
      M.obj.X₀ N.obj.X₁ × CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
        (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₁ N.obj.X₀))

/-- The inclusion of `K[[x, y]]` in `K[[x, y, z]]` sends every variable to itself. -/
theorem algebraMap_left_X (v : X ⊕ Y) :
    algebraMap (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries.X v) =
      MvPowerSeries.X (Sum.map id Sum.inl v) :=
  MvPowerSeries.rename_X _ _

/-- The inclusion of `K[[y, z]]` in `K[[x, y, z]]` sends every variable to itself; in
particular the variable `y_j` of `K[[y, z]]` and the variable `y_j` of `K[[x, y]]` have the same
image. -/
theorem algebraMap_right_X (v : Y ⊕ Z) :
    algebraMap (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries.X v) =
      MvPowerSeries.X (Sum.inr v) :=
  MvPowerSeries.rename_X _ _

/-- A shared variable `y_j` may be moved across the tensor product: `y_j m ⊗ n = m ⊗ y_j n`. -/
theorem tmul_X_smul_comm (j : Y) (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₀)
    (n : N.obj.X₀) :
    (CompletedTensor.tmul s ((MvPowerSeries.X (Sum.inr j) : MvPowerSeries (X ⊕ Y) K) • m) n :
        CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (Y ⊕ Z) K)
          (MvPowerSeries (X ⊕ Y ⊕ Z) K) M.obj.X₀ N.obj.X₀) =
      CompletedTensor.tmul s m ((MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Y ⊕ Z) K) • n) := by
  rw [CompletedTensor.tmul_smul_mid, CompletedTensor.tmul_smul_right, algebraMap_left_X,
    algebraMap_right_X]
  rfl

variable {w₁ w₂ w₃ M N}
variable {M' : MatrixFactorization.{0} (MvPowerSeries (X ⊕ Y) K)
    (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
      MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂)}
  {N' : MatrixFactorization.{0} (MvPowerSeries (Y ⊕ Z) K)
    (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
      MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃)}

/-- On homotopy classes the tensor product is the class of `f ⊗ g`. -/
theorem tensorShared_map (f : M ⟶ M') (g : N ⟶ N') :
    (HomotopyCategory.tensorShared w₁ w₂ w₃).map
        (Prod.mkHom ((toHomotopyCategory _ _).map f) ((toHomotopyCategory _ _).map g)) =
      (CategoryTheory.Quotient.functor _).map
        ((tensorSharedFunctor w₁ w₂ w₃).map (Prod.mkHom f g)) := by
  have e : (Prod.mkHom f g : (M, N) ⟶ (M', N')) =
      Prod.mkHom f (𝟙 N) ≫ Prod.mkHom (𝟙 M') g := by
    rw [prod_comp, Category.comp_id, Category.id_comp]
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

/-- The homomorphism `f ⊗ g` sends `m ⊗ n` to `f m ⊗ g n` for `m ∈ M⁰` and `n ∈ N⁰`. -/
theorem tensorSharedFunctor_map_f₀_tmul_fst (f : M ⟶ M') (g : N ⟶ N')
    (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₀) (n : N.obj.X₀) :
    ((tensorSharedFunctor w₁ w₂ w₃).map (Prod.mkHom f g)).f₀ (CompletedTensor.tmul s m n, 0) =
      (CompletedTensor.tmul s (f.hom.f₀ m) (g.hom.f₀ n), 0) :=
  Prod.ext rfl (map_zero (CompletedTensor.map (MvPowerSeries Y K) _ _ _ f.hom.f₁ g.hom.f₁))

/-- The homomorphism `f ⊗ g` sends `m ⊗ n` to `f m ⊗ g n` for `m ∈ M¹` and `n ∈ N¹`. -/
theorem tensorSharedFunctor_map_f₀_tmul_snd (f : M ⟶ M') (g : N ⟶ N')
    (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₁) (n : N.obj.X₁) :
    ((tensorSharedFunctor w₁ w₂ w₃).map (Prod.mkHom f g)).f₀ (0, CompletedTensor.tmul s m n) =
      (0, CompletedTensor.tmul s (f.hom.f₁ m) (g.hom.f₁ n)) :=
  Prod.ext (map_zero (CompletedTensor.map (MvPowerSeries Y K) _ _ _ f.hom.f₀ g.hom.f₀)) rfl

/-- The homomorphism `f ⊗ g` sends `m ⊗ n` to `f m ⊗ g n` for `m ∈ M⁰` and `n ∈ N¹`. -/
theorem tensorSharedFunctor_map_f₁_tmul_fst (f : M ⟶ M') (g : N ⟶ N')
    (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₀) (n : N.obj.X₁) :
    ((tensorSharedFunctor w₁ w₂ w₃).map (Prod.mkHom f g)).f₁ (CompletedTensor.tmul s m n, 0) =
      (CompletedTensor.tmul s (f.hom.f₀ m) (g.hom.f₁ n), 0) :=
  Prod.ext rfl (map_zero (CompletedTensor.map (MvPowerSeries Y K) _ _ _ f.hom.f₁ g.hom.f₀))

/-- The homomorphism `f ⊗ g` sends `m ⊗ n` to `f m ⊗ g n` for `m ∈ M¹` and `n ∈ N⁰`. -/
theorem tensorSharedFunctor_map_f₁_tmul_snd (f : M ⟶ M') (g : N ⟶ N')
    (s : MvPowerSeries (X ⊕ Y ⊕ Z) K) (m : M.obj.X₁) (n : N.obj.X₀) :
    ((tensorSharedFunctor w₁ w₂ w₃).map (Prod.mkHom f g)).f₁ (0, CompletedTensor.tmul s m n) =
      (0, CompletedTensor.tmul s (f.hom.f₁ m) (g.hom.f₀ n)) :=
  Prod.ext (map_zero (CompletedTensor.map (MvPowerSeries Y K) _ _ _ f.hom.f₀ g.hom.f₁)) rfl

/-- The tensor product of a contractible factorization `M` with any factorization `N` is
contractible. -/
theorem tensorShared_contractible_left (h : Duplex.homotopic (𝟙 M.obj) 0) :
    Duplex.homotopic (𝟙 ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as) 0 := by
  have h' := Duplex.homotopic_completedTensorHom_left (MvPowerSeries Y K) (outerInclusion K X Y Z)
    h N.obj (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)
  have e₁ := (Duplex.completedTensorFunctor (MvPowerSeries Y K) (outerInclusion K X Y Z)
    (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)).map_id (M.obj, N.obj)
  have e₂ : Duplex.completedTensorHom (MvPowerSeries Y K) (outerInclusion K X Y Z)
      (0 : M.obj ⟶ M.obj) (𝟙 N.obj) (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃) = 0 :=
    completedTensorHom_zero_left _ _ _
  rw [e₂] at h'
  exact e₁ ▸ h'

/-- The tensor product of any factorization `M` with a contractible factorization `N` is
contractible. -/
theorem tensorShared_contractible_right (h : Duplex.homotopic (𝟙 N.obj) 0) :
    Duplex.homotopic (𝟙 ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as) 0 := by
  have h' := Duplex.homotopic_completedTensorHom_right (MvPowerSeries Y K)
    (outerInclusion K X Y Z) M.obj h (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)
  have e₁ := (Duplex.completedTensorFunctor (MvPowerSeries Y K) (outerInclusion K X Y Z)
    (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)).map_id (M.obj, N.obj)
  have e₂ : Duplex.completedTensorHom (MvPowerSeries Y K) (outerInclusion K X Y Z)
      (𝟙 M.obj) (0 : N.obj ⟶ N.obj) (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃) = 0 :=
    completedTensorHom_zero_right _ _ _
  rw [e₂] at h'
  exact e₁ ▸ h'

/-- In the homotopy categories: if `M` is a zero object, so is `M ⊗_y N`. -/
theorem tensorShared_isZero_left
    (P : HomotopyCategory.{0} (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
        MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂))
    (Q : HomotopyCategory.{0} (MvPowerSeries (Y ⊕ Z) K)
      (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
        MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃))
    (h : Limits.IsZero P) :
    Limits.IsZero ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (P, Q)) := by
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  obtain ⟨M⟩ := P
  obtain ⟨N⟩ := Q
  have h₁ : MatrixFactorization.homotopic (𝟙 M) 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff _ (𝟙 M) 0).1 h
  exact CategoryTheory.Quotient.sound _ (tensorShared_contractible_left (N := N) h₁)

/-- In the homotopy categories: if `N` is a zero object, so is `M ⊗_y N`. -/
theorem tensorShared_isZero_right
    (P : HomotopyCategory.{0} (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
        MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂))
    (Q : HomotopyCategory.{0} (MvPowerSeries (Y ⊕ Z) K)
      (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
        MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃))
    (h : Limits.IsZero Q) :
    Limits.IsZero ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (P, Q)) := by
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  obtain ⟨M⟩ := P
  obtain ⟨N⟩ := Q
  have h₁ : MatrixFactorization.homotopic (𝟙 N) 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff _ (𝟙 N) 0).1 h
  exact CategoryTheory.Quotient.sound _ (tensorShared_contractible_right (M := M) h₁)

end PowerSeries

section OverField

variable {F X Y Z : Type} [Field F] (w₁ : MvPowerSeries X F) (w₂ : MvPowerSeries Y F)
  (w₃ : MvPowerSeries Z F)
  (M : MatrixFactorization.{0} (MvPowerSeries (X ⊕ Y) F)
    (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
      MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂))
  (N : MatrixFactorization.{0} (MvPowerSeries (Y ⊕ Z) F)
    (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
      MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃))

/-- Over a field `F` and without outer variables, with any set `y` of shared variables, the
tensor product `M ⊗_y N` is a matrix factorization, as in the source: its modules are free
over `F[[x, z]]`, which is then the field `F`. -/
theorem tensorShared_free_of_field [IsEmpty X] [IsEmpty Z] :
    Module.Free (MvPowerSeries (X ⊕ Z) F)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀ ∧
      Module.Free (MvPowerSeries (X ⊕ Z) F)
        ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁ :=
  tensorShared_free_of_free w₁ w₂ w₃ M N (free_of_isEmpty_of_field _)

end OverField

section Iterated

variable {K X Y Z U : Type} [CommRing K] (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K)
  (w₃ : MvPowerSeries Z K) (w₄ : MvPowerSeries U K)
  (M : MatrixFactorization.{0} (MvPowerSeries (X ⊕ Y) K)
    (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
      MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂))
  (N : MatrixFactorization.{0} (MvPowerSeries (Y ⊕ Z) K)
    (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
      MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃))
  (P : MatrixFactorization.{0} (MvPowerSeries (Z ⊕ U) K)
    (MvPowerSeries.rename (Function.Embedding.inl : Z ↪ Z ⊕ U) w₃ -
      MvPowerSeries.rename (Function.Embedding.inr : U ↪ Z ⊕ U) w₄))

/-- The tensor product can be iterated: `M ⊗_y N`, a duplex over `K[[x, z]]`, is an admissible
first argument of the tensor product of duplexes over the variables `z`, and for a factorization
`P` of `w₃(z) - w₄(u)` the differential of `(M ⊗_y N) ⊗_z P` on `a ⊗ p`, with `a` in the even
part of `M ⊗_y N` and `p ∈ P⁰`, is `d a ⊗ p + a ⊗ d p`; for `a = m ⊗ n` with `m ∈ M⁰` and
`n ∈ N⁰` this is `(d m ⊗ n + m ⊗ d n) ⊗ p + (m ⊗ n) ⊗ d p`. -/
theorem tensorShared_iterated_d₀_even (s : MvPowerSeries (X ⊕ Z ⊕ U) K)
    (a : ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₀) (p : P.obj.X₀) :
    ((Duplex.completedTensorFunctor (MvPowerSeries Z K) (outerInclusion K X Z U)
        (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₃ w₄)).obj
          (((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as, P.obj)).d₀
        (CompletedTensor.tmul s a p, 0) =
      (CompletedTensor.tmul s a (P.obj.d₀ p), CompletedTensor.tmul s
        (((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₀ a) p) := by
  change tensorD₀ ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as P.obj
    (CompletedTensor.tmul s a p, 0) = _
  simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    add_zero, CompletedTensor.map_tmul, LinearMap.id_apply]

/-- The Koszul sign in the iterated tensor product: on `a ⊗ p`, with `a` in the odd part of
`M ⊗_y N` and `p ∈ P¹`, the differential of `(M ⊗_y N) ⊗_z P` is `d a ⊗ p - a ⊗ d p`. -/
theorem tensorShared_iterated_d₀_odd (s : MvPowerSeries (X ⊕ Z ⊕ U) K)
    (a : ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.X₁) (p : P.obj.X₁) :
    ((Duplex.completedTensorFunctor (MvPowerSeries Z K) (outerInclusion K X Z U)
        (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₃ w₄)).obj
          (((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as, P.obj)).d₀
        (0, CompletedTensor.tmul s a p) =
      (CompletedTensor.tmul s
          (((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as.d₁ a) p,
        -CompletedTensor.tmul s a (P.obj.d₁ p)) := by
  change tensorD₀ ((HomotopyCategory.tensorShared w₁ w₂ w₃).obj (⟨M⟩, ⟨N⟩)).as P.obj
    (0, CompletedTensor.tmul s a p) = _
  simp only [tensorD₀, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, map_zero,
    zero_add, CompletedTensor.map_tmul, LinearMap.id_apply, LinearMap.neg_apply]

end Iterated

section Example

variable {K X Y Z : Type} [CommRing K] (i : X) (j : Y) (k : Z)

/-- For `M = {x - y, x + y}` and `N = {y - z, y + z}`, factorizations of `x² - y²` and of
`y² - z²` whose modules are copies of `K[[x, y]]` and of `K[[y, z]]`, the differential of
`M ⊗_y N` sends `m ⊗ n ∈ M⁰ ⊗ N⁰` to `(y - z) (m ⊗ n) ∈ M⁰ ⊗ N¹` plus
`(x - y) (m ⊗ n) ∈ M¹ ⊗ N⁰`, and `m ⊗ n ∈ M¹ ⊗ N¹` to `(x + y) (m ⊗ n) ∈ M⁰ ⊗ N¹` minus
`(y + z) (m ⊗ n) ∈ M¹ ⊗ N⁰`. -/
theorem tensorShared_squareDifference_d₀ (s : MvPowerSeries (X ⊕ Y ⊕ Z) K)
    (m : (squareDifference K i j).obj.X₀) (n : (squareDifference K j k).obj.X₀) :
    ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2) (MvPowerSeries.X j ^ 2)
        (MvPowerSeries.X k ^ 2)).obj
          (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)).as.d₀
        (CompletedTensor.tmul (C := MvPowerSeries Y K) s m n, 0) =
      (CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inr (Sum.inl j)) - MvPowerSeries.X (Sum.inr (Sum.inr k))) * s)
          m n,
        CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inl i) - MvPowerSeries.X (Sum.inr (Sum.inl j))) * s) m n) ∧
    ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2) (MvPowerSeries.X j ^ 2)
        (MvPowerSeries.X k ^ 2)).obj
          (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)).as.d₀
        (0, CompletedTensor.tmul (C := MvPowerSeries Y K) s m n) =
      (CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr (Sum.inl j))) * s) m n,
        -CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inr (Sum.inl j)) + MvPowerSeries.X (Sum.inr (Sum.inr k))) * s)
          m n) := by
  have h := completedTensor_rankOne_d₀ (MvPowerSeries Y K) (outerInclusion K X Y Z)
    _ _ _ _ (squareDifference_mul K i j) (squareDifference_mul K j k)
    (algebraMap_add_algebraMap_eq_outerInclusion _ _ _) s m n
  rw [map_sub, map_sub, map_add, map_add, algebraMap_left_X, algebraMap_left_X,
    algebraMap_right_X, algebraMap_right_X] at h
  exact h

/-- For the same `M` and `N`, the differential of `M ⊗_y N` sends `m ⊗ n ∈ M⁰ ⊗ N¹` to
`(y + z) (m ⊗ n) ∈ M⁰ ⊗ N⁰` plus `(x - y) (m ⊗ n) ∈ M¹ ⊗ N¹`, and `m ⊗ n ∈ M¹ ⊗ N⁰` to
`(x + y) (m ⊗ n) ∈ M⁰ ⊗ N⁰` minus `(y - z) (m ⊗ n) ∈ M¹ ⊗ N¹`. -/
theorem tensorShared_squareDifference_d₁ (s : MvPowerSeries (X ⊕ Y ⊕ Z) K)
    (m : (squareDifference K i j).obj.X₀) (n : (squareDifference K j k).obj.X₀) :
    ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2) (MvPowerSeries.X j ^ 2)
        (MvPowerSeries.X k ^ 2)).obj
          (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)).as.d₁
        (CompletedTensor.tmul (C := MvPowerSeries Y K) s m n, 0) =
      (CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inr (Sum.inl j)) + MvPowerSeries.X (Sum.inr (Sum.inr k))) * s)
          m n,
        CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inl i) - MvPowerSeries.X (Sum.inr (Sum.inl j))) * s) m n) ∧
    ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2) (MvPowerSeries.X j ^ 2)
        (MvPowerSeries.X k ^ 2)).obj
          (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)).as.d₁
        (0, CompletedTensor.tmul (C := MvPowerSeries Y K) s m n) =
      (CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr (Sum.inl j))) * s) m n,
        -CompletedTensor.tmul (C := MvPowerSeries Y K) (A := MvPowerSeries (X ⊕ Y) K)
          (B := MvPowerSeries (Y ⊕ Z) K)
          ((MvPowerSeries.X (Sum.inr (Sum.inl j)) - MvPowerSeries.X (Sum.inr (Sum.inr k))) * s)
          m n) := by
  have h := completedTensor_rankOne_d₁ (MvPowerSeries Y K) (outerInclusion K X Y Z)
    _ _ _ _ (squareDifference_mul K i j) (squareDifference_mul K j k)
    (algebraMap_add_algebraMap_eq_outerInclusion _ _ _) s m n
  rw [map_sub, map_sub, map_add, map_add, algebraMap_left_X, algebraMap_left_X,
    algebraMap_right_X, algebraMap_right_X] at h
  exact h

/-- For `M = {x - y, x + y}` and `N = {y - z, y + z}` the tensor product `M ⊗_y N` is not
contractible: its identity is not homotopic to zero, so it is not a zero object of the
homotopy category. -/
theorem tensorShared_squareDifference_not_contractible [Nontrivial K] :
    ¬ Duplex.homotopic (𝟙 ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2)
      (MvPowerSeries.X j ^ 2) (MvPowerSeries.X k ^ 2)).obj
        (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)).as) 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_mvPowerSeries (K := K) (X := X) (Y := Y) (Z := Z)
  have hφ : ∀ v : X ⊕ Z, outerInclusion K X Y Z (MvPowerSeries.X v) =
      MvPowerSeries.X (Sum.map id Sum.inr v) := fun v => MvPowerSeries.rename_X _ _
  refine completedTensor_rankOne_not_contractible (MvPowerSeries Y K) (outerInclusion K X Y Z)
    _ _ _ _ (squareDifference_mul K i j) (squareDifference_mul K j k)
    (algebraMap_add_algebraMap_eq_outerInclusion _ _ _) MvPowerSeries.constantCoeff
    (MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr k)) ?_ ?_ ?_ ?_ ?_ e.toLinearMap
    (1 : MvPowerSeries (X ⊕ Y) K) (1 : MvPowerSeries (Y ⊕ Z) K) ?_
  · rw [map_sub, map_add, map_add, algebraMap_left_X, algebraMap_left_X, algebraMap_right_X,
      algebraMap_right_X, hφ, hφ]
    simp only [Sum.map_inl, Sum.map_inr, id]
    ring
  · rw [map_sub, map_add, map_add, algebraMap_left_X, algebraMap_left_X, algebraMap_right_X,
      algebraMap_right_X, hφ, hφ]
    simp only [Sum.map_inl, Sum.map_inr, id]
    ring
  · rw [map_add, hφ, hφ, map_add, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X,
      add_zero]
  · rw [map_add, algebraMap_left_X, algebraMap_left_X, map_add, MvPowerSeries.constantCoeff_X,
      MvPowerSeries.constantCoeff_X, add_zero]
  · rw [map_add, algebraMap_right_X, algebraMap_right_X, map_add, MvPowerSeries.constantCoeff_X,
      MvPowerSeries.constantCoeff_X, add_zero]
  · have e₁ := he 1 1 1
    rw [map_one, map_one, mul_one, mul_one] at e₁
    intro h
    refine one_ne_zero (α := K) ?_
    rw [← map_one (MvPowerSeries.constantCoeff (σ := X ⊕ Y ⊕ Z) (R := K)), ← e₁]
    exact h

/-- In the homotopy category, `{x - y, x + y} ⊗_y {y - z, y + z}` is not a zero object. -/
theorem tensorShared_squareDifference_not_isZero [Nontrivial K] :
    ¬ Limits.IsZero ((HomotopyCategory.tensorShared (MvPowerSeries.X i ^ 2)
      (MvPowerSeries.X j ^ 2) (MvPowerSeries.X k ^ 2)).obj
        (⟨squareDifference K i j⟩, ⟨squareDifference K j k⟩)) := by
  intro h
  rw [Limits.IsZero.iff_id_eq_zero] at h
  exact tensorShared_squareDifference_not_contractible i j k
    ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h)

end Example

section Degrees

variable {K X Y Z : Type} [CommRing K]

/-- A value that tells the even part from the odd part.  Let `E` be the factorization of
`0(x) - 0(y)` with `E⁰ = K[[x, y]]` and `E¹ = 0`, and `E'` the factorization of `0(y) - 0(z)`
with `E'⁰ = K[[y, z]]` and `E'¹ = 0`.  Then `E ⊗_y E'` is concentrated in even degree: its even
part, which contains `K[[x, y]] ⊗̂ K[[y, z]] = K[[x, y, z]]`, is not zero, and its odd part is
zero. -/
theorem tensorShared_evenUnit [Nontrivial K] :
    Nontrivial ((HomotopyCategory.tensorShared (0 : MvPowerSeries X K) (0 : MvPowerSeries Y K)
        (0 : MvPowerSeries Z K)).obj (⟨evenUnit K X Y⟩, ⟨evenUnit K Y Z⟩)).as.X₀ ∧
      Subsingleton ((HomotopyCategory.tensorShared (0 : MvPowerSeries X K)
        (0 : MvPowerSeries Y K) (0 : MvPowerSeries Z K)).obj
          (⟨evenUnit K X Y⟩, ⟨evenUnit K Y Z⟩)).as.X₁ := by
  have := evenUnit_subsingleton_X₁ K X Y
  have := evenUnit_subsingleton_X₁ K Y Z
  refine ⟨?_, tensorShared_subsingleton_X₁ _ _ _ _ _⟩
  let t : CompletedTensor (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y) K)
        (MvPowerSeries (Y ⊕ Z) K) := CompletedTensor.tmul 1 1 1
  have ht : t ≠ 0 := fun h => by
    have h' := congrArg (CompletedTensor.mulMap (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K)) h
    rw [CompletedTensor.mulMap_tmul, map_one, map_one, mul_one, mul_one, map_zero] at h'
    exact one_ne_zero h'
  exact ⟨⟨(t, 0), 0, fun h => ht (congrArg Prod.fst h)⟩⟩

end Degrees

end

end MatrixFactorization.SharedTensorSanity
