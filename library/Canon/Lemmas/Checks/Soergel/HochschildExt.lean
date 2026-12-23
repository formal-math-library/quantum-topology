/-
Hochschild cohomology of complexes of graded bimodules is `Ext` over the enveloping algebra.
-/
import Canon.Lemmas.Checks.Soergel.BimoduleTerms
import Canon.Lemmas.Checks.Soergel.DegreeParts
import Canon.Lemmas.Checks.Soergel.GradedSubquotient
import Canon.Lemmas.Checks.Soergel.KoszulExt

/-!
# Hochschild cohomology as `Ext`

The Hochschild cohomology of a complex `M` of graded bimodules over the polynomial ring `R`, defined
by Koszul cochains, is `Ext_{R ⊗ R}(R, -)` of the terms of `M`: the sum over all internal degrees of
the parts of Hochschild degree `j` is the group of degree `j`, and the differential of `M` induces
the same maps on both.

## Main definitions

* `Checks.Hochschild.cohomologyEquivExt`.
-/

open CategoryTheory Abelian TensorProduct DirectSum Soergel BimoduleComplex
open scoped ModuleCat.Algebra

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

attribute [local instance] envModule

/-- The Koszul differential of the cochains with values in a term is the one of the complex of
bimodules. -/
theorem coe_koszulWedge {b : ℤ} (φ : Finset (Fin n) → termSubmodule M b) (I : Finset (Fin n)) :
    (koszulWedge (commutator (term M b)) φ I : termSubmodule M b).1 =
      M.koszulD (fun J => (φ J).1) I := by
  refine (congrArg Subtype.val (koszulWedge_apply _ φ I)).trans
    ((map_sum (termSubmodule M b).subtype _ I).trans ?_)
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans (koszulWedge_apply M.theta _ I).symm)
  exact congrArg (koszulSign I i • ·) (coe_commutator M i (φ (I.erase i)))

variable (j : ℕ) (b : ℤ)

/-- The cocycles on the sets of `j` variables with values in the term of homological degree `b`. -/
def termCocycles : Submodule k (Finset (Fin n) → M.carrier) :=
  termFamilies M b (· = j) ⊓ LinearMap.ker M.koszulD

/-- The coboundaries on the sets of `j` variables with values in the term of homological degree
`b`. -/
def termCoboundaries : Submodule k (Finset (Fin n) → M.carrier) :=
  (termFamilies M b (· + 1 = j)).map M.koszulD

variable {M j b}

/-- A cocycle with values in a term is one for the Koszul differential of this term. -/
theorem koszulWedge_toTerm {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ termCocycles M j b) :
    koszulWedge (commutator (term M b)) (toTerm hφ.1) = 0 :=
  funext fun I => Subtype.ext ((coe_koszulWedge M (toTerm hφ.1) I).trans (congrFun hφ.2 I))

variable (M j b)

/-- The class in `Ext` of a cocycle with values in a term. -/
def cocycleToExt : termCocycles M j b →ₗ[k] Ext (ringModule k n) (term M b) j where
  toFun φ := extClass (term M b) j (toTerm φ.2.1) (koszulWedge_toTerm φ.2)
  map_add' φ ψ := extClass_add (term M b) j (koszulWedge_toTerm φ.2) (koszulWedge_toTerm ψ.2)
  map_smul' c φ := extClass_smul (term M b) j c (koszulWedge_toTerm φ.2)
    (koszulWedge_toTerm (c • φ).2) fun I => Subtype.ext (algebraMap_smul_apply M c (φ.1 I)).symm

/-- Every class in `Ext` comes from a cocycle with values in the term. -/
theorem cocycleToExt_surjective : Function.Surjective (cocycleToExt M j b) := by
  intro x
  obtain ⟨φ, hφ, h, rfl⟩ := extClass_surjective (term M b) x
  have hφ' : koszulWedge (commutator (term M b)) φ = 0 := hφ
  refine ⟨⟨fun I => (φ I : termSubmodule M b).1, fun I => ⟨(φ I : termSubmodule M b).2, fun hI =>
    congrArg (Subtype.val : termSubmodule M b → M.carrier) (h I hI)⟩, ?_⟩, rfl⟩
  exact funext fun I => (coe_koszulWedge M φ I).symm.trans
    (congrArg (Subtype.val : termSubmodule M b → M.carrier) (congrFun hφ' I))

/-- A cocycle has the class zero in `Ext` exactly when it is a coboundary. -/
theorem ker_cocycleToExt : LinearMap.ker (cocycleToExt M j b) =
    (termCoboundaries M j b).submoduleOf (termCocycles M j b) := by
  ext φ
  refine (extClass_eq_zero_iff (term M b) (koszulWedge_toTerm φ.2)
    fun I hI => Subtype.ext ((φ.2.1 I).2 hI)).trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, h⟩
    refine ⟨fun I => (ψ I : termSubmodule M b).1, fun I => ⟨(ψ I : termSubmodule M b).2, fun hI =>
      congrArg (Subtype.val : termSubmodule M b → M.carrier) (hψ I hI)⟩, ?_⟩
    exact funext fun I => (coe_koszulWedge M ψ I).symm.trans
      (congrArg (Subtype.val : termSubmodule M b → M.carrier) (congrFun h I))
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨toTerm hψ, fun I hI => Subtype.ext ((hψ I).2 hI),
      funext fun I => Subtype.ext ((coe_koszulWedge M (toTerm hψ) I).trans (congrFun h I))⟩

/-- The cocycles with values in a term modulo the coboundaries are `Ext_{R ⊗ R}(R, -)` of the
term. -/
def cocycleEquivExt : (termCocycles M j b ⧸
    (termCoboundaries M j b).submoduleOf (termCocycles M j b)) ≃ₗ[k]
      Ext (ringModule k n) (term M b) j :=
  (Submodule.quotEquivOfEq _ _ (ker_cocycleToExt M j b).symm).trans
    ((cocycleToExt M j b).quotKerEquivOfSurjective (cocycleToExt_surjective M j b))

/-- The Hochschild cocycles of one internal degree are cocycles with values in the term. -/
theorem hochschildCocycle_le (a : ℤ) : M.hochschildCocycle a j b ≤ termCocycles M j b :=
  fun _ hφ => ⟨fun I => ⟨Submodule.mem_iSup_of_mem (a + 2 * j) (hφ.1 I).1, fun hI =>
    (hφ.1 I).2 (mod_cast hI)⟩, hφ.2⟩

/-- The Hochschild coboundaries of one internal degree are coboundaries with values in the term. -/
theorem hochschildCoboundary_le (a : ℤ) : M.hochschildCoboundary a j b ≤ termCoboundaries M j b :=
  Submodule.map_mono fun _ hφ I => ⟨Submodule.mem_iSup_of_mem _ (hφ I).1, fun hI =>
    (hφ I).2 fun h => hI (by lia)⟩

/-- The Hochschild cohomology of internal degree `a` inside the cocycles of all internal degrees
modulo the coboundaries. -/
def cohomologyInclusion (a : ℤ) : M.hochschildCohomology a j b →ₗ[k]
    termCocycles M j b ⧸ (termCoboundaries M j b).submoduleOf (termCocycles M j b) :=
  subquotientMap LinearMap.id (hochschildCocycle_le M j b a) (hochschildCoboundary_le M j b a)

/-- The Hochschild cohomologies of all internal degrees together are the cocycles modulo the
coboundaries. -/
theorem bijective_toModule_cohomologyInclusion :
    Function.Bijective (DirectSum.toModule k ℤ _ (cohomologyInclusion M j b)) := by
  refine bijective_toModule_subquotientMap _ _ _ (fun a => degreePart M (a + 2 * j) b)
    (fun a φ hφ => ⟨fun I => ⟨part_mem _ _ _, fun hI => ?_⟩, ?_⟩) ?_
    (fun φ hφ => ?_) (fun a φ hφ => funext fun I => part_of_mem (hφ.1 I).1)
    (fun a a' h φ hφ => funext fun I => part_of_mem_ne (by simpa using h) (hφ.1 I).1)
  · exact (congrArg (part M (a + 2 * j) b) ((hφ.1 I).2 (mod_cast hI))).trans (map_zero _)
  · exact (koszulD_degreePart _ _ φ).trans ((congrArg _ hφ.2).trans (map_zero _))
  · rintro a _ ⟨ψ, hψ, rfl⟩
    refine ⟨degreePart M (a + 2 * (j - 1)) b ψ, fun I => ⟨part_mem _ _ _, fun hI => ?_⟩, ?_⟩
    · exact (congrArg (part M _ b) ((hψ I).2 fun h => hI (by lia))).trans (map_zero _)
    · rw [koszulD_degreePart, show a + 2 * ((j : ℤ) - 1) + 2 = a + 2 * j by ring]
  · obtain ⟨s, hs⟩ := exists_sum_degreePart fun I => (hφ.1 I).1
    refine ⟨s.map (Equiv.subRight (2 * (j : ℤ))).toEmbedding, ?_⟩
    rw [Finset.sum_map]
    simpa using hs

/-- **Hochschild cohomology is `Ext`.** The sum over the internal degrees of the Hochschild
cohomology of Hochschild degree `j` of the term of homological degree `b` of a complex of graded
bimodules over the polynomial ring `R` is `Ext_{R ⊗ R}(R, -)` of this term, in degree `j`. -/
def cohomologyEquivExt :
    (⨁ a : ℤ, M.hochschildCohomology a j b) ≃ₗ[k] Ext (ringModule k n) (term M b) j :=
  (LinearEquiv.ofBijective _ (bijective_toModule_cohomologyInclusion M j b)).trans
    (cocycleEquivExt M j b)

variable {M j b}

/-- The isomorphism with `Ext` sends a class of internal degree `a` to the class in `Ext` of the
cocycle that represents it. -/
theorem cohomologyEquivExt_lof (a : ℤ) (x : M.hochschildCohomology a j b) :
    cohomologyEquivExt M j b (DirectSum.lof k ℤ _ a x) =
      cocycleEquivExt M j b (cohomologyInclusion M j b a x) := by
  rw [cohomologyEquivExt, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    DirectSum.toModule_lof]

/-- The differential takes the values of a cocycle to those of a cocycle. -/
theorem compLeft_d_mem_termCocycles {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ termCocycles M j b) :
    LinearMap.compLeft M.d (Finset (Fin n)) φ ∈ termCocycles M j (b + 1) :=
  ⟨fun I => ⟨mem_iSup_of_degree (p := 0) (fun a m hm => by rw [add_zero]; exact M.d_mem a b m hm)
    (hφ.1 I).1, fun hI => (congrArg M.d ((hφ.1 I).2 hI)).trans (map_zero _)⟩,
    (M.compLeft_d_koszulD φ).symm.trans ((congrArg _ hφ.2).trans (map_zero _))⟩

/-- Composition with the differential on `Ext`, on the classes of cocycles. -/
theorem cocycleToExt_comp_termD (φ : termCocycles M j b) (ψ : termCocycles M j (b + 1))
    (h : ∀ I, ψ.1 I = M.d (φ.1 I)) :
    (cocycleToExt M j b φ).comp (Ext.mk₀ (termD M b)) (add_zero j) =
      cocycleToExt M j (b + 1) ψ :=
  extClass_comp_mk₀ (termD M b) j (koszulWedge_toTerm φ.2) (koszulWedge_toTerm ψ.2)
    fun I => Subtype.ext (h I).symm

/-- The map that the differential induces on Hochschild cohomology is composition with the
differential on `Ext`. -/
theorem cohomologyEquivExt_lof_hochschildMap (a : ℤ) (x : M.hochschildCohomology a j b) :
    cohomologyEquivExt M j (b + 1)
        (DirectSum.lof k ℤ _ a (M.hochschildMap a j b (b + 1) rfl x)) =
      (cohomologyEquivExt M j b (DirectSum.lof k ℤ _ a x)).comp (Ext.mk₀ (termD M b))
        (add_zero j) := by
  rw [cohomologyEquivExt_lof, cohomologyEquivExt_lof]
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (cocycleToExt_comp_termD ⟨φ.1, hochschildCocycle_le M j b a φ.2⟩
    ⟨_, hochschildCocycle_le M j (b + 1) a
      (M.compLeft_d_mem_hochschildCocycle a j b (b + 1) rfl φ.1 φ.2)⟩ fun I => rfl).symm

end Checks.Hochschild
