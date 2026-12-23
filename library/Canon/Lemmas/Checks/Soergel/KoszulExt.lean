/-
`Ext` of the polynomial ring, over its enveloping algebra, by Koszul cochains.
-/
import Canon.Lemmas.Checks.Soergel.KoszulResolution
import Canon.Lemmas.Soergel.Rasmussen.Wedge
import Canon.Soergel.Hochschild
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# `Ext` over the enveloping algebra by Koszul cochains

Let `R` be the polynomial ring in `n` variables and `N` a module over `R ⊗ R`.  The group
`Ext_{R ⊗ R}(R, N)` of degree `j` is the group of the families `φ` of elements of `N` indexed by the
sets of `j` variables that the Koszul differential kills, modulo the images of the families indexed
by the sets of `j - 1` variables.

## Main results

* `Checks.Hochschild.extClass`: the class of a cocycle.
* `Checks.Hochschild.extClass_surjective`, `Checks.Hochschild.extClass_eq_zero_iff`.
-/

open CategoryTheory Limits Abelian TensorProduct Soergel BimoduleComplex

noncomputable section

namespace Checks.Hochschild

section Pairing

variable {A : Type} [CommRing A] {n : ℕ} {V : Type} [AddCommGroup V] [Module A V]

/-- The differential of the cochains is dual to the differential of the chains. -/
theorem sum_koszulDiff_smul (r : Fin n → A) (g : Finset (Fin n) → A) (φ : Finset (Fin n) → V) :
    ∑ J, koszulDiff (fun i => LinearMap.mulLeft A (r i)) g J • φ J =
      ∑ I, g I • koszulWedge (fun i => LinearMap.lsmul A V (r i)) φ I := by
  simp only [koszulWedge_apply, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul,
    Finset.smul_sum, LinearMap.mulLeft_apply, LinearMap.lsmul_apply, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
    (by simp) (by simp) ?_ ?_ ?_
  · rintro ⟨J, i⟩ hp
    have hi : i ∉ J := by simpa using hp
    simp [Finset.erase_insert hi]
  · rintro ⟨I, i⟩ hp
    have hi : i ∈ I := by simpa using hp
    simp [Finset.insert_erase hi]
  · rintro ⟨J, i⟩ hp
    have hi : i ∉ J := by simpa using hp
    simp only [Finset.erase_insert hi, koszulSign]
    rw [smul_assoc, mul_comm, mul_smul, smul_comm]

/-- A sum over the sets of `j` variables as a sum over all sets. -/
theorem sum_extend_smul {j : ℕ} (f : Sets n j → A) (φ : Finset (Fin n) → V) :
    ∑ J, extend A A n j f J • φ J = ∑ J : Sets n j, f J • φ J := by
  rw [← Finset.sum_filter_of_ne (p := fun J : Finset (Fin n) => J.card = j) fun J _ h =>
    not_imp_comm.1 (fun hJ => by rw [extend_of_ne f hJ, zero_smul]) h,
    Finset.sum_subtype (p := fun J : Finset (Fin n) => J.card = j) _ (by simp)]
  exact Finset.sum_congr rfl fun J _ => congrArg (· • φ J) (extend_apply (A := A) f J)

/-- The differential of a cochain supported on the sets of `j` variables is supported on the sets of
`j + 1` variables. -/
theorem koszulWedge_of_ne (θ : Fin n → V →ₗ[A] V) {j : ℕ} {φ : Finset (Fin n) → V}
    (hφ : ∀ I, I.card ≠ j → φ I = 0) {I : Finset (Fin n)} (hI : I.card ≠ j + 1) :
    koszulWedge θ φ I = 0 := by
  rw [koszulWedge_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hφ _ fun h => hI (by rw [← Finset.card_erase_add_one hi, h]), map_zero, smul_zero]

end Pairing

/-- In degree zero no nonzero cocycle is a coboundary. -/
theorem extMk_eq_zero_iff_eq_zero {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C}
    (P : ProjectiveResolution X) (f : P.complex.X 0 ⟶ Y) (hf : P.complex.d 1 0 ≫ f = 0) :
    P.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [← P.extEquivCohomologyClass.apply_eq_iff_eq, P.extEquivCohomologyClass_extMk,
    P.extEquivCohomologyClass_zero, CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by simp)] at h
  obtain ⟨g, hg⟩ := h
  rw [(P.cochainComplex.isZero_of_isStrictlyLE 0 1).eq_zero_of_src g, comp_zero] at hg
  exact (cancel_epi _).1 (hg.symm.trans comp_zero.symm)

section Ext

open MvPolynomial
open scoped ModuleCat.Algebra

variable {k : Type} [CommRing k] {n : ℕ} (N : ModuleCat.{0} (Env k n))

/-- The generator of the Koszul resolution that belongs to a set of `j` variables. -/
def generator {j : ℕ} (I : Sets n j) : (koszulResolution k n).complex.X j :=
  (Pi.single I 1 : Sets n j → Env k n)

/-- Maps from a term of the Koszul resolution agree as soon as they agree on the generators. -/
theorem hom_ext {N : ModuleCat.{0} (Env k n)} {j : ℕ}
    {f g : (koszulResolution k n).complex.X j ⟶ N}
    (h : ∀ I : Sets n j, f (generator I) = g (generator I)) : f = g :=
  ModuleCat.hom_ext ((Pi.basisFun (Env k n) (Sets n j)).ext fun I => by
    rw [Pi.basisFun_apply]
    exact h I)

/-- The map of bimodules from the Koszul resolution given by a family of elements. -/
def cochainMap (j : ℕ) (φ : Finset (Fin n) → N) : (koszulResolution k n).complex.X j ⟶ N :=
  ModuleCat.ofHom (Fintype.linearCombination (Env k n) fun I : Sets n j => φ I)

/-- The map of a family of elements takes the generator of a set of variables to the element of this
set. -/
@[simp]
theorem cochainMap_generator {j : ℕ} (φ : Finset (Fin n) → N) (I : Sets n j) :
    cochainMap N j φ (generator I) = φ I :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)

/-- Composed with the differential of the Koszul resolution, the map of a family is the map of its
Koszul differential. -/
theorem d_cochainMap (j : ℕ) (φ : Finset (Fin n) → N) :
    (koszulResolution k n).complex.d (j + 1) j ≫ cochainMap N j φ =
      cochainMap N (j + 1) (koszulWedge (commutator N) φ) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (g : Sets n (j + 1) → Env k n) => ?_)
  change cochainMap N j φ ((koszulComplex k n).d (j + 1) j g) = _
  rw [koszulComplex_d]
  change ∑ J : Sets n j, diff (difference k n) j g J • φ J =
    ∑ I : Sets n (j + 1), g I • koszulWedge (commutator N) φ I
  rw [← sum_extend_smul, ← sum_extend_smul, ← koszulDiff_extend]
  exact sum_koszulDiff_smul _ _ _

/-- The map of a cocycle vanishes after the differential of the Koszul resolution. -/
theorem d_cochainMap_eq_zero (j : ℕ) {φ : Finset (Fin n) → N}
    (hφ : koszulWedge (commutator N) φ = 0) :
    (koszulResolution k n).complex.d (j + 1) j ≫ cochainMap N j φ = 0 := by
  refine (d_cochainMap N j φ).trans (hom_ext fun I => ?_)
  rw [cochainMap_generator, hφ]
  rfl

/-- The class in `Ext` of a Koszul cocycle. -/
def extClass (j : ℕ) (φ : Finset (Fin n) → N) (hφ : koszulWedge (commutator N) φ = 0) :
    Ext (ringModule k n) N j :=
  (koszulResolution k n).extMk (cochainMap N j φ) (j + 1) rfl (d_cochainMap_eq_zero N j hφ)

/-- The class of a sum of cocycles is the sum of their classes. -/
theorem extClass_add (j : ℕ) {φ ψ : Finset (Fin n) → N} (hφ : koszulWedge (commutator N) φ = 0)
    (hψ : koszulWedge (commutator N) ψ = 0) :
    extClass N j (φ + ψ) (by rw [map_add, hφ, hψ, add_zero]) =
      extClass N j φ hφ + extClass N j ψ hψ := by
  rw [extClass, extClass, extClass, ProjectiveResolution.add_extMk]
  congr 1
  exact hom_ext fun I => by simp

/-- A map of bimodules acts on the classes of cocycles by composition. -/
theorem extClass_comp_mk₀ {N N' : ModuleCat.{0} (Env k n)} (g : N ⟶ N') (j : ℕ)
    {φ : Finset (Fin n) → N} (hφ : koszulWedge (commutator N) φ = 0)
    {ψ : Finset (Fin n) → N'} (hψ : koszulWedge (commutator N') ψ = 0) (h : ∀ I, g (φ I) = ψ I) :
    (extClass N j φ hφ).comp (Ext.mk₀ g) (add_zero j) = extClass N' j ψ hψ := by
  rw [extClass, extClass, ProjectiveResolution.extMk_comp_mk₀]
  congr 1
  exact hom_ext fun I => by simp [h]

/-- The class of a multiple of a cocycle is the multiple of its class. -/
theorem extClass_smul (j : ℕ) (c : k) {φ ψ : Finset (Fin n) → N}
    (hφ : koszulWedge (commutator N) φ = 0) (hψ : koszulWedge (commutator N) ψ = 0)
    (h : ∀ I, ψ I = algebraMap k (Env k n) c • φ I) :
    extClass N j ψ hψ = c • extClass N j φ hφ := by
  rw [Ext.smul_eq_comp_mk₀]
  exact (extClass_comp_mk₀ _ j hφ hψ fun I => (h I).symm).symm

/-- The family of elements that belongs to a map of bimodules from the Koszul resolution. -/
def cochainOf {j : ℕ} (f : (koszulResolution k n).complex.X j ⟶ N) : Finset (Fin n) → N :=
  extend (Env k n) N n j fun I => f (generator I)

/-- The family of a map from the term of degree `j` vanishes on the sets that do not have `j`
variables. -/
theorem cochainOf_of_ne {j : ℕ} (f : (koszulResolution k n).complex.X j ⟶ N)
    {I : Finset (Fin n)} (hI : I.card ≠ j) : cochainOf N f I = 0 :=
  extend_of_ne (A := Env k n) _ hI

/-- The map of the family of a map is the given map. -/
theorem cochainMap_cochainOf {j : ℕ} (f : (koszulResolution k n).complex.X j ⟶ N) :
    cochainMap N j (cochainOf N f) = f :=
  hom_ext fun I => by
    rw [cochainMap_generator]
    exact extend_apply (A := Env k n) _ I

/-- The family of the map of a family on the sets of `j` variables is the given family. -/
theorem cochainOf_cochainMap {j : ℕ} {φ : Finset (Fin n) → N} (hφ : ∀ I, I.card ≠ j → φ I = 0) :
    cochainOf N (cochainMap N j φ) = φ := by
  funext I
  by_cases hI : I.card = j
  · exact (extend_apply (A := Env k n) _ (⟨I, hI⟩ : Sets n j)).trans
      (cochainMap_generator N φ ⟨I, hI⟩)
  · rw [cochainOf_of_ne N _ hI, hφ I hI]

/-- The Koszul differential of the family of a map is the family of its composite with the
differential of the Koszul resolution. -/
theorem koszulWedge_cochainOf {j : ℕ} (f : (koszulResolution k n).complex.X j ⟶ N) :
    koszulWedge (commutator N) (cochainOf N f) =
      cochainOf N ((koszulResolution k n).complex.d (j + 1) j ≫ f) := by
  have h := cochainOf_cochainMap N fun _ =>
    koszulWedge_of_ne (commutator N) fun _ => cochainOf_of_ne N f
  rw [← d_cochainMap, cochainMap_cochainOf] at h
  exact h.symm

/-- Every class in `Ext` is the class of a cocycle. -/
theorem extClass_surjective {j : ℕ} (x : Ext (ringModule k n) N j) :
    ∃ (φ : Finset (Fin n) → N) (hφ : koszulWedge (commutator N) φ = 0),
      (∀ I, I.card ≠ j → φ I = 0) ∧ extClass N j φ hφ = x := by
  obtain ⟨f, hf, rfl⟩ := (koszulResolution k n).extMk_surjective x (j + 1) rfl
  refine ⟨cochainOf N f, ?_, fun I => cochainOf_of_ne N f, ?_⟩
  · rw [koszulWedge_cochainOf, hf]
    exact map_zero (extend (Env k n) N n (j + 1))
  · rw [extClass]
    congr 1
    exact cochainMap_cochainOf N f

/-- The class of a cocycle vanishes if and only if the cocycle is a coboundary. -/
theorem extClass_eq_zero_iff {j : ℕ} {φ : Finset (Fin n) → N}
    (hφ : koszulWedge (commutator N) φ = 0) (h : ∀ I, I.card ≠ j → φ I = 0) :
    extClass N j φ hφ = 0 ↔
      ∃ ψ : Finset (Fin n) → N, (∀ I, I.card + 1 ≠ j → ψ I = 0) ∧
        koszulWedge (commutator N) ψ = φ := by
  rcases j with - | j
  · rw [extClass, extMk_eq_zero_iff_eq_zero]
    refine ⟨fun h0 => ⟨0, fun _ _ => rfl, ?_⟩, ?_⟩
    · rw [map_zero, ← cochainOf_cochainMap N h, h0]
      exact (map_zero (extend (Env k n) N n 0)).symm
    · rintro ⟨ψ, hψ, rfl⟩
      rw [show ψ = 0 from funext fun I => hψ I (Nat.succ_ne_zero _), map_zero]
      exact hom_ext fun I => by simp
  · rw [extClass, (koszulResolution k n).extMk_eq_zero_iff _ _ _ _ j rfl]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨cochainOf N g, fun I hI => cochainOf_of_ne N g fun h => hI (congrArg _ h), ?_⟩
      rw [koszulWedge_cochainOf, hg, cochainOf_cochainMap N h]
    · rintro ⟨ψ, -, rfl⟩
      exact ⟨cochainMap N j ψ, d_cochainMap N j ψ⟩

end Ext

end Checks.Hochschild
