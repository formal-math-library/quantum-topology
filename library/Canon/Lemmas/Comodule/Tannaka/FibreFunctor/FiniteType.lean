/-
Finite generation of the algebra of a fibre functor.
-/
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.TorsorAlgebra
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The algebra of a fibre functor is finitely generated

If the bialgebra `A` is generated as an algebra by a finite-dimensional stable subspace `W`
containing one, the powers of `W` exhaust `A`, so by right exactness the classes of `F` at `W`
generate the algebra of `F` at the regular comodule.
-/

open scoped TensorProduct Classical

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u v

noncomputable section

namespace FDComod

open StableSub

section StableSub

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- Every finite set of elements lies in a finite-dimensional stable subspace. -/
theorem exists_stableSub_forall_mem (s : Finset A) : ∃ W : StableSub k A, ∀ a ∈ s, a ∈ W.1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _, by simp⟩
  | insert a s _ ih =>
    obtain ⟨W, hW⟩ := ih
    let V : StableSub k A :=
      ⟨orbitSpan a, inferInstance, fun φ _ hw => regAct_mem_orbitSpan a φ hw⟩
    refine ⟨W.sup V, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact le_sup_right W V (self_mem_orbitSpan _)
    · exact le_sup_left W V (hW b hb)

end StableSub

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor powers of the comodule of a stable subspace, each with the product of the
counits. -/
def powFun (W : StableSub k A) : ℕ → Σ M : FDComod k A, (M →ₗ[k] k)
  | 0 => ⟨𝟙_ (FDComod k A), LinearMap.id⟩
  | n + 1 => ⟨(powFun W n).1 ⊗ W.comod, tensorFun (powFun W n).2 W.counitFun⟩

/-- The matrix coefficients of a tensor power: the span of the products. -/
def powSub (W : StableSub k A) (n : ℕ) : StableSub k A := ofCoeff (powFun W n).1 (powFun W n).2

theorem one_mem_powSub_zero (W : StableSub k A) : (1 : A) ∈ (powSub W 0).1 := by
  refine ⟨(1 : k), ?_⟩
  change TensorProduct.lid k A ((LinearMap.id : k →ₗ[k] k).rTensor A ((1 : k) ⊗ₜ[k] (1 : A))) = 1
  simp

theorem mul_mem_powSub_succ {W : StableSub k A} {n : ℕ} {a b : A} (ha : a ∈ (powSub W n).1)
    (hb : b ∈ W.1) : a * b ∈ (powSub W (n + 1)).1 := by
  obtain ⟨v, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := exists_regularSubIncl_eq W.1 W.2.2 hb
  exact ⟨v ⊗ₜ[k] y, by
    rw [← coeffMap_counitFun]
    exact coeffMap_tensor _ _ (powFun W n).2 W.counitFun v y⟩

theorem powSub_mono {W : StableSub k A} (hone : (1 : A) ∈ W.1) {m n : ℕ} (h : m ≤ n) :
    powSub W m ≤ powSub W n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun a ha => mul_one a ▸ mul_mem_powSub_succ ha hone

/-- A finite-dimensional subspace lies in some power of a generating stable subspace containing
one. -/
theorem exists_le_powSub {W : StableSub k A} (hone : (1 : A) ∈ W.1)
    (hgen : Algebra.adjoin k (W.1 : Set A) = ⊤) (V : StableSub k A) : ∃ n, V ≤ powSub W n := by
  have hle : (⊤ : Submodule k A) ≤ ⨆ n, (powSub W n).1 := by
    rw [← Algebra.top_toSubmodule, ← hgen, Algebra.adjoin_eq_span, Submodule.span_le]
    intro a ha
    suffices ∃ n, a ∈ (powSub W n).1 by
      obtain ⟨n, hn⟩ := this
      exact Submodule.mem_iSup_of_mem n hn
    induction ha using Submonoid.closure_induction_right with
    | one => exact ⟨0, one_mem_powSub_zero W⟩
    | mul_right x _ y hy ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, mul_mem_powSub_succ hn hy⟩
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 V.2.1
  have hdir : Directed (· ≤ ·) fun n => (powSub W n).1 := fun m n =>
    ⟨max m n, powSub_mono hone (le_max_left m n), powSub_mono hone (le_max_right m n)⟩
  have hmem : ∀ a : A, ∃ n, a ∈ (powSub W n).1 := fun a =>
    (Submodule.mem_iSup_of_directed _ hdir).1 (hle Submodule.mem_top)
  choose n hn using hmem
  refine ⟨t.sup n, show V.1 ≤ _ from ht ▸ Submodule.span_le.2 fun a ha => ?_⟩
  exact powSub_mono hone (Finset.le_sup ha) (hn a)

variable (F : FDComod k A ⥤ ModuleCat.{u} k) [F.Monoidal] [F.Additive] [F.Linear k]

omit [F.Additive] [F.Linear k] in
/-- The algebra of a fibre functor on a finitely generated bialgebra is finitely generated. -/
theorem finiteType_regularValue [F.PreservesEpimorphisms] [Algebra.FiniteType k A]
    [∀ M, Module.Finite k (F.obj M)] : Algebra.FiniteType k (RegularValue F) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hW⟩ := exists_stableSub_forall_mem (k := k) (insert 1 s)
  have hone : (1 : A) ∈ W.1 := hW 1 (Finset.mem_insert_self _ _)
  have hgen : Algebra.adjoin k (W.1 : Set A) = ⊤ :=
    eq_top_iff.2 (hs ▸ Algebra.adjoin_mono fun a ha => hW a (Finset.mem_insert_of_mem ha))
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule k (F.obj W.comod)).FG)
  let R : Subalgebra k (RegularValue F) :=
    Algebra.adjoin k ↑(t.image (coeffClass F W.comod W.counitFun))
  have hgenW : ∀ y, coeffClass F W.comod W.counitFun y ∈ R := by
    intro y
    have hy : y ∈ Submodule.span k (t : Set (F.obj W.comod)) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hz)
    | zero => rw [map_zero]; exact R.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact R.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact R.smul_mem ha c
  have hpow : ∀ n z, coeffClass F (powFun W n).1 (powFun W n).2 z ∈ R := by
    intro n
    induction n with
    | zero =>
      intro z
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (ε F)).1 inferInstance z
      rw [show c = c • (1 : k) from (mul_one c).symm]
      change coeffClass F (𝟙_ (FDComod k A)) LinearMap.id ((ε F).hom (c • (1 : k))) ∈ R
      exact (((coeffClass F (𝟙_ (FDComod k A)) LinearMap.id ∘ₗ (ε F).hom).map_smul c 1).symm ▸
        R.smul_mem R.one_mem c :
          (coeffClass F (𝟙_ (FDComod k A)) LinearMap.id ∘ₗ (ε F).hom) (c • (1 : k)) ∈ R)
    | succ n ih =>
      intro z
      obtain ⟨w, rfl⟩ :=
        (ModuleCat.epi_iff_surjective (μ F (powFun W n).1 W.comod)).1 inferInstance z
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact (map_zero (coeffClass F _ _)).symm ▸ R.zero_mem
      | tmul a b =>
        exact coeffClass_mul F (powFun W n).2 W.counitFun a b ▸ R.mul_mem (ih a) (hgenW b)
      | add a b ha hb =>
        rw [map_add]
        exact ((coeffClass F _ _).map_add _ _).symm ▸ R.add_mem ha hb
  refine ⟨⟨t.image (coeffClass F W.comod W.counitFun), ?_⟩⟩
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨V, x, rfl⟩ := exists_eq_coeffClass F z
  obtain ⟨n, hn⟩ := exists_le_powSub hone hgen V
  have hVn := ofCoeff_counitFun_le hn
  let p := coeffHom (powFun W n).2 (le_refl (powSub W n))
  have : Epi p := by
    refine epi_of_surjective fun y => ?_
    obtain ⟨v, hv⟩ := regularSubIncl_mem (powSub W n).1 (powSub W n).2.2 y
    exact ⟨v, regularSubIncl_injective _ (powSub W n).2.2
      ((regularSubIncl_coeffHom _ _ v).trans hv)⟩
  obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (F.map p)).1 inferInstance
    ((F.map (coeffHom V.counitFun hVn)).hom x)
  have h1 : coeffClass F V.comod V.counitFun x = coeffClass F (powFun W n).1 (powFun W n).2 u := by
    rw [coeffClass_eq F _ hVn, coeffClass_eq F _ (le_refl (powSub W n))]
    exact congrArg _ hu.symm
  exact h1 ▸ hpow n u

end FDComod
