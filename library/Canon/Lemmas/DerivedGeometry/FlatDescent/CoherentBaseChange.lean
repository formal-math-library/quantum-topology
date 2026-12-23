import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic

/-!
# Coherence along flat base change

The homology of a flat base change is the base change of the homology, so base change keeps
coherence, and finitely many such base changes reflect it when together they see every prime of
`H₀`.

## Main results

* `DerivedGeometry.SemifreeModule.isCoherent_baseChange`: flat base change keeps coherence.
* `DerivedGeometry.SemifreeModule.isCoherent_of_baseChange`: finitely many flat base changes that
  see every prime reflect it.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

namespace SemifreeModule

variable {f : A ⟶ B} (hf : CommDGAlgCat.IsFlatMap f) {M : SemifreeModule A.obj}
include hf

/-- The homology of a flat base change is a tensor product. -/
theorem exists_linearEquiv_homology_baseChange (M : SemifreeModule A.obj) (n : ℤ) :
    letI := (CommDGAlgCat.zeroHomologyMap f).toRingHom.toAlgebra
    Nonempty (CommDGAlgCat.zeroHomology B ⊗[CommDGAlgCat.zeroHomology A] M.toDGModule.homology n
      ≃ₗ[CommDGAlgCat.zeroHomology B] (M.baseChange f.hom).toDGModule.homology n) := by
  let := (CommDGAlgCat.zeroHomologyMap f).toRingHom.toAlgebra
  let := Module.compHom ((M.baseChange f.hom).toDGModule.homology n)
    (CommDGAlgCat.zeroHomologyMap f).toRingHom
  have : IsScalarTower (CommDGAlgCat.zeroHomology A) (CommDGAlgCat.zeroHomology B)
      ((M.baseChange f.hom).toDGModule.homology n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ⟨IsBaseChange.equiv (isSemilinearBaseChange_baseChangeHomology hf M n)⟩

/-- Flat base change keeps coherence. -/
theorem isCoherent_baseChange (hM : M.toDGModule.IsCoherent) :
    (M.baseChange f.hom).toDGModule.IsCoherent := by
  let := (CommDGAlgCat.zeroHomologyMap f).toRingHom.toAlgebra
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := hM
  refine ⟨⟨a, b, fun n hn => ?_⟩, fun n => ?_⟩
  all_goals obtain ⟨e⟩ := exists_linearEquiv_homology_baseChange hf M n
  · have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hab n hn)
    exact (DGModule.homologyVanishes_iff_subsingleton n).2 e.toEquiv.symm.subsingleton
  · have := (DGModule.hasFiniteHomology_iff_finite n).1 (hfin n)
    exact (DGModule.hasFiniteHomology_iff_finite n).2 (Module.Finite.equiv e)

end SemifreeModule

/-- Flat base changes that see every prime reflect the vanishing of a module. -/
theorem subsingleton_of_forall_tensorProduct {R : Type*} [CommRing R] {ι : Type*}
    {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (hsurj : ∀ P : PrimeSpectrum R, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    {M : Type*} [AddCommGroup M] [Module R M] (h : ∀ i, Subsingleton (S i ⊗[R] M)) :
    Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun m => by_contra fun hm => ?_
  let I := LinearMap.ker (LinearMap.toSpanSingleton R M m)
  have hI : I ≠ ⊤ := fun h₀ => hm <| by
    have : (1 : R) ∈ I := h₀ ▸ Submodule.mem_top
    simpa [I] using this
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨i, Q, hQ⟩ := hsurj ⟨P, hP.isPrime⟩
  have := h i
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S i)
    (I.liftQ (LinearMap.toSpanSingleton R M m) le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have : Subsingleton (S i ⊗[R] (R ⧸ I)) := hinj.subsingleton
  have : Subsingleton (S i ⧸ I • (⊤ : Submodule R (S i))) :=
    (TensorProduct.tensorQuotEquivQuotSMul (S i) I).symm.toEquiv.subsingleton
  rw [Submodule.Quotient.subsingleton_iff, Ideal.smul_top_eq_map,
    Submodule.restrictScalars_eq_top_iff] at this
  refine Q.isPrime.ne_top (top_le_iff.1 (this ▸ Ideal.map_le_iff_le_comap.2 ?_))
  rw [← PrimeSpectrum.comap_asIdeal, hQ]
  exact hle

/-- Finitely many flat base changes that see every prime reflect finite generation. -/
theorem finite_of_forall_tensorProduct {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (hsurj : ∀ P : PrimeSpectrum R, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    {M : Type*} [AddCommGroup M] [Module R M] (h : ∀ i, Module.Finite (S i) (S i ⊗[R] M)) :
    Module.Finite R M := by
  choose g hg using fun i => (h i).fg_top
  choose N hN hgN using fun i =>
    TensorProduct.exists_finite_submodule_right_of_setFinite (R := R) (↑(g i) : Set (S i ⊗[R] M))
      (g i).finite_toSet
  have hle := fun i => le_iSup N i
  suffices Subsingleton (M ⧸ ⨆ i, N i) from
    ⟨Submodule.Quotient.subsingleton_iff.1 this ▸
      Submodule.fg_iSup _ fun i => Module.Finite.iff_fg.1 (hN i)⟩
  refine subsingleton_of_forall_tensorProduct hsurj fun i => ?_
  let q := TensorProduct.AlgebraTensorModule.lTensor (S i) (S i) (⨆ i, N i).mkQ
  have hz : q = 0 := by
    refine LinearMap.ext_on (hg i) fun x hx => ?_
    obtain ⟨y, rfl⟩ := hgN i hx
    show (⨆ i, N i).mkQ.lTensor (S i) ((N i).subtype.lTensor (S i) y) = 0
    rw [← LinearMap.lTensor_comp_apply, show (⨆ i, N i).mkQ ∘ₗ (N i).subtype = 0 from
      LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2 (hle i z.2)]
    simp
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (S i) (Submodule.mkQ_surjective _) x
  exact LinearMap.congr_fun hz y

namespace SemifreeModule

/-- Finitely many flat base changes that see every prime reflect coherence. -/
theorem isCoherent_of_baseChange {ι : Type*} [Finite ι] {S : ι → CommDGAlgCat.{u} k}
    (ψ : ∀ i, A ⟶ S i) (hf : ∀ i, CommDGAlgCat.IsFlatMap (ψ i))
    (hsurj : ∀ P : PrimeSpectrum (CommDGAlgCat.zeroHomology A), ∃ i, P ∈
      Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (ψ i)).toRingHom))
    {M : SemifreeModule A.obj} (hM : ∀ i, (M.baseChange (ψ i).hom).toDGModule.IsCoherent) :
    M.toDGModule.IsCoherent := by
  let := fun i => (CommDGAlgCat.zeroHomologyMap (ψ i)).toRingHom.toAlgebra
  have : ∀ i, Module.Flat (CommDGAlgCat.zeroHomology A) (CommDGAlgCat.zeroHomology (S i)) :=
    fun i => (hf i).flat_zeroHomologyMap
  have := Fintype.ofFinite ι
  choose a b hab using fun i => (hM i).1
  refine ⟨⟨-∑ i, |a i|, ∑ i, |b i|, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).2
    (subsingleton_of_forall_tensorProduct hsurj fun i => ?_)⟩, fun n =>
    (DGModule.hasFiniteHomology_iff_finite n).2 (finite_of_forall_tensorProduct hsurj fun i => ?_)⟩
  · obtain ⟨e⟩ := exists_linearEquiv_homology_baseChange (hf i) M n
    have ha := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have hb := Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    have := neg_abs_le (a i)
    have := le_abs_self (b i)
    have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hab i n (by omega))
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := exists_linearEquiv_homology_baseChange (hf i) M n
    have := (DGModule.hasFiniteHomology_iff_finite n).1 ((hM i).2 n)
    exact Module.Finite.equiv e.symm

end SemifreeModule

end DerivedGeometry
