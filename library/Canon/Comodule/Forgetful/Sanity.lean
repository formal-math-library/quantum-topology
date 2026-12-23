import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the forgetful functor of finite-dimensional comodules

* It keeps dimensions and vectors: a scalar map of a comodule acts by that scalar, the tensor
  product of two vectors goes to itself and the unit to `1`.
* It is exact and faithful, and sends the symmetry to the plain exchange of vector spaces, without a
  sign. Linear maps to `V` are the same as maps of comodules to the extended comodule `V ⊗ A`.
* The coaction of a tensor product of vectors multiplies their coefficients.
* The coalgebra comes back from it: its natural endomorphisms are the linear functionals, and the
  monoidal ones are the points of the affine monoid scheme, each acting in exactly one way.
* It is not full: over the monoid algebra of `ℕ` the identity of `k` is no map of comodules from
  the unit to the line of weight one. This line has no fixed vectors, but its space is a line.
-/

noncomputable section

namespace FDComod.ForgetfulSanity

universe u v

open scoped TensorProduct

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k]

section Coalgebra

variable {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The underlying space has the dimension of the comodule. -/
theorem finrank_forgetModule (M : FDComod k A) :
    Module.finrank k (forgetModule.obj M) = Module.finrank k M :=
  rfl

/-- A scalar endomorphism acts on the underlying space by that scalar. -/
theorem forgetModule_map_smul_id (M : FDComod k A) (c : k) (v : M) :
    (forgetModule.map (c • 𝟙 M)).hom v = c • v :=
  rfl

/-- Two maps of comodules with equal underlying linear maps are equal. -/
theorem forgetModule_map_injective {M N : FDComod k A} {f g : M ⟶ N}
    (h : forgetModule.map f = forgetModule.map g) : f = g :=
  hom_ext (congrArg ModuleCat.Hom.hom h)

/-- Adjunction with the extended comodules `V ⊗ A`, of any dimension, on which `A` coacts by its
comultiplication: a linear map `f` from the space of `M` to `V` comes from exactly one map of
comodules `g` to `V ⊗ A`. -/
theorem existsUnique_extended (M : FDComod k A) (V : ModuleCat.{u} k) (f : forgetModule.obj M ⟶ V) :
    ∃! g : M →ₗ[k] V ⊗[k] A,
      (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ g =
          (TensorProduct.assoc k V A A).toLinearMap ∘ₗ g.rTensor A ∘ₗ M.coact ∧
        TensorProduct.rid k V ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ g = f.hom := by
  let φ : M →ₗ[k] V := f.hom
  let ε := (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor V
  have h1 : ∀ t : M ⊗[k] A, (Coalgebra.comul (R := k) (A := A)).lTensor V (φ.rTensor A t) =
      φ.rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor M t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ t : (M ⊗[k] A) ⊗[k] A, φ.rTensor (A ⊗[k] A) (TensorProduct.assoc k M A A t) =
      TensorProduct.assoc k V A A ((φ.rTensor A).rTensor A t) := fun t =>
    LinearMap.congr_fun (TensorProduct.ext_threefold (g := φ.rTensor (A ⊗[k] A) ∘ₗ
      (TensorProduct.assoc k M A A).toLinearMap) (h := (TensorProduct.assoc k V A A).toLinearMap ∘ₗ
      (φ.rTensor A).rTensor A) fun m a b => by simp) t
  have h3 : ∀ t : M ⊗[k] A, ε (φ.rTensor A t) =
      φ (TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := A)).lTensor M t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp [ε]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h4 : ∀ t : V ⊗[k] A, ε.rTensor A ((TensorProduct.assoc k V A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor V t)) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v a =>
      have h : ∀ s : A ⊗[k] A, ε.rTensor A ((TensorProduct.assoc k V A A).symm (v ⊗ₜ[k] s)) =
          v ⊗ₜ[k] TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A s) :=
        fun s => by
          induction s using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [ε, TensorProduct.smul_tmul]
          | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      rw [LinearMap.lTensor_tmul, h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
        one_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨φ.rTensor A ∘ₗ M.coact, ⟨LinearMap.ext fun m => ?_, LinearMap.ext fun m => ?_⟩,
    fun g hg => LinearMap.ext fun m => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, ← M.coassoc_apply, h2, LinearMap.rTensor_comp]
    rfl
  · refine (h3 (M.coact m)).trans ?_
    rw [M.counit_apply, TensorProduct.rid_tmul, one_smul]
  · have h5 := LinearMap.congr_fun hg.1 m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h5
    rw [← h4 (g m), h5, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply (ε.rTensor A),
      ← LinearMap.rTensor_comp]
    exact congrArg (fun p : M →ₗ[k] V => p.rTensor A (M.coact m)) hg.2

/-- The forgetful functor is exact. -/
theorem shortExact_map {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]
    {S : ShortComplex (FDComod k A)} (hS : S.ShortExact) : (S.map forgetModule).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hker : LinearMap.ker (Hom.toLinearMap S.g) ≤ LinearMap.range (Hom.toLinearMap S.f) := by
    rw [← range_kernel_ι, ← ker_cokernel_π S.f]
    exact range_le_ker_of_comp _ _ (S.exact_iff_kernel_ι_comp_cokernel_π_zero.1 hS.exact)
  have hmono : Mono (S.map forgetModule).f :=
    (ModuleCat.mono_iff_injective _).2 (injective_of_mono S.f)
  have hepi : Epi (S.map forgetModule).g :=
    (ModuleCat.epi_iff_surjective _).2 (surjective_of_epi S.g)
  exact ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (le_antisymm (range_le_ker_of_comp S.f S.g S.zero) hker)⟩

end Coalgebra

section Bialgebra

variable {A : Type v} [Semiring A] [Bialgebra k A]

/-- The ground field with the trivial coaction is one-dimensional. -/
theorem finrank_forgetModule_unit :
    Module.finrank k (forgetModule.obj (unitObj k A)) = 1 :=
  Module.finrank_self k

/-- Dimensions multiply in tensor products. -/
theorem finrank_forgetModule_tensor (M N : FDComod k A) :
    Module.finrank k (forgetModule.obj (M ⊗ N)) =
      Module.finrank k (forgetModule.obj M) * Module.finrank k (forgetModule.obj N) :=
  Module.finrank_tensorProduct

/-- The tensorator sends a product of vectors to that product. -/
theorem μ_tmul (M N : FDComod k A) (m : M) (n : N) :
    (Functor.LaxMonoidal.μ (forgetModule (k := k) (A := A)) M N).hom (m ⊗ₜ[k] n) = m ⊗ₜ[k] n :=
  rfl

/-- The unit map sends `1` to `1`. -/
theorem ε_one :
    (Functor.LaxMonoidal.ε (forgetModule (k := k) (A := A))).hom (1 : k) = (1 : k) :=
  rfl

/-- A tensor product of maps of comodules acts factor by factor. -/
theorem forgetModule_map_tensorHom {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N')
    (m : M) (n : N) : (forgetModule.map (f ⊗ₘ g)).hom (m ⊗ₜ[k] n) =
      (forgetModule.map f).hom m ⊗ₜ[k] (forgetModule.map g).hom n :=
  rfl

/-- The coaction on the space of a tensor product multiplies the coefficients. -/
theorem coact_tmul (M N : FDComod k A) {ι κ : Type*} {s : Finset ι} {t : Finset κ} {x : ι → M}
    {a : ι → A} {y : κ → N} {b : κ → A} {m : M} {n : N} (hm : M.coact m = ∑ i ∈ s, x i ⊗ₜ a i)
    (hn : N.coact n = ∑ j ∈ t, y j ⊗ₜ b j) :
    (M ⊗ N : FDComod k A).coact (m ⊗ₜ[k] n) =
      ∑ i ∈ s, ∑ j ∈ t, (x i ⊗ₜ[k] y j) ⊗ₜ[k] (a i * b j) := by
  refine (tensorCoact_tmul M N m n).trans ?_
  rw [hm, hn, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => mulTensor_tmul k M N A _ _ _ _

end Bialgebra

section Tannaka

/-- The natural endomorphisms of the forgetful functor are the linear functionals on the
coalgebra: `φ` sends `m` with coaction `∑ mᵢ ⊗ aᵢ` to `∑ φ(aᵢ) mᵢ`. -/
theorem existsUnique_functional {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]
    (η : forgetModule (k := k) (A := A) ⟶ forgetModule) :
    ∃! φ : A →ₗ[k] k, ∀ (M : FDComod k A) (m : M),
      (η.app M).hom m = TensorProduct.rid k M (φ.lTensor M (M.coact m)) := by
  obtain ⟨φ, hφ⟩ := exists_act_eq (fun M => (η.app M).hom) fun {_ _} f =>
    congrArg ModuleCat.Hom.hom (η.naturality f).symm
  exact ⟨φ, fun M m => LinearMap.congr_fun (hφ M) m, fun ψ hψ =>
    act_injective fun M => (LinearMap.ext (hψ M)).symm.trans (hφ M)⟩

variable {A : Type v} [Ring A] [Bialgebra k A]

/-- The monoidal endomorphisms of the forgetful functor are the points of the affine monoid
scheme of the bialgebra (Deligne and Milne, Proposition 2.8). -/
theorem existsUnique_point (η : forgetModule (k := k) (A := A) ⟶ forgetModule)
    [NatTrans.IsMonoidal η] :
    ∃! χ : A →ₐ[k] k, ∀ (M : FDComod k A) (m : M),
      (η.app M).hom m = TensorProduct.rid k M (χ.toLinearMap.lTensor M (M.coact m)) := by
  obtain ⟨χ, hχ⟩ := exists_algHom_of_monoidal (fun M => (η.app M).hom)
    (fun {_ _} f => congrArg ModuleCat.Hom.hom (η.naturality f).symm)
    (fun M N => congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.tensor (τ := η) M N))
    (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.unit (τ := η)))
  exact ⟨χ, fun M m => LinearMap.congr_fun (hχ M) m, fun ψ hψ =>
    AlgHom.toLinearMap_injective
      (act_injective fun M => (LinearMap.ext (hψ M)).symm.trans (hχ M))⟩

/-- The action of a point on the underlying spaces. -/
def pointAct (χ : A →ₐ[k] k) : forgetModule (k := k) (A := A) ⟶ forgetModule where
  app M := ModuleCat.ofHom (act χ.toLinearMap M)
  naturality _ _ f := ModuleCat.hom_ext (act_comm χ.toLinearMap f).symm

/-- Every point acts by a monoidal endomorphism of the forgetful functor. -/
theorem isMonoidal_pointAct (χ : A →ₐ[k] k) : NatTrans.IsMonoidal (pointAct χ) where
  unit := ModuleCat.hom_ext (act_unit χ)
  tensor M N := ModuleCat.hom_ext (act_tensor χ M N)

end Tannaka

/-- The symmetry of representations of an affine monoid scheme is the plain exchange. -/
theorem forgetModule_map_braiding {A : Type v} [CommSemiring A] [Bialgebra k A]
    (M N : FDComod k A) (m : M) (n : N) :
    (forgetModule.map (β_ M N).hom).hom (m ⊗ₜ[k] n) = n ⊗ₜ[k] m :=
  rfl

/-- The line on which the bialgebra `k[ℕ]` coacts by the element of weight one. -/
def weightOneLine (k : Type u) [Field k] : FDComod k (AddMonoidAlgebra k ℕ) where
  carrier := k
  coact := (TensorProduct.mk k k (AddMonoidAlgebra k ℕ)).flip (AddMonoidAlgebra.single 1 1)
  coassoc := LinearMap.ext_ring (by simp)
  counit := LinearMap.ext_ring (by simp)

/-- The line of weight one has no fixed vectors but zero, and its underlying space is a line. -/
theorem finrank_forgetModule_weightOneLine :
    (∀ v : weightOneLine k, (weightOneLine k).coact v = v ⊗ₜ[k] (1 : AddMonoidAlgebra k ℕ) →
      v = 0) ∧
      Module.finrank k (forgetModule.obj (weightOneLine k)) = 1 := by
  refine ⟨fun (v : k) (hv : v ⊗ₜ[k] AddMonoidAlgebra.single (R := k) (1 : ℕ) (1 : k) =
    v ⊗ₜ[k] (1 : AddMonoidAlgebra k ℕ)) => ?_, Module.finrank_self k⟩
  have h := congrArg (TensorProduct.lid k (AddMonoidAlgebra k ℕ)) hv
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, AddMonoidAlgebra.one_def] at h
  refine not_not.1 fun hv0 : v ≠ (0 : k) => one_ne_zero
    ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 (smul_right_injective _ hv0 h))

/-- Non-example: the forgetful functor is not full. -/
theorem not_full : ¬ (forgetModule (k := k) (A := AddMonoidAlgebra k ℕ)).Full := by
  intro h
  obtain ⟨f, hf⟩ := h.map_surjective (X := unitObj k (AddMonoidAlgebra k ℕ))
    (Y := weightOneLine k) (ModuleCat.ofHom LinearMap.id)
  have hl : Hom.toLinearMap f = LinearMap.id := congrArg ModuleCat.Hom.hom hf
  have h1 := Hom.comm_apply f (1 : k)
  rw [hl] at h1
  have h2 : (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single (R := k) (1 : ℕ) (1 : k) =
      (1 : k) ⊗ₜ[k] (1 : AddMonoidAlgebra k ℕ) := h1
  have h3 := congrArg (TensorProduct.lid k (AddMonoidAlgebra k ℕ)) h2
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul,
    AddMonoidAlgebra.one_def] at h3
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h3)

end FDComod.ForgetfulSanity

end
