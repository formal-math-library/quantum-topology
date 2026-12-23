/-
Hochschild homology of complexes of graded bimodules is `Tor` over the enveloping algebra.
-/
import Canon.Lemmas.Checks.Soergel.BimoduleTerms
import Canon.Lemmas.Checks.Soergel.DegreeParts
import Canon.Lemmas.Checks.Soergel.GradedHomology
import Canon.Lemmas.Checks.Soergel.KoszulTor

/-!
# Hochschild homology as `Tor`

The Hochschild homology of a complex `M` of graded bimodules over the polynomial ring `R`, defined
by Koszul chains, is `Tor^{R ⊗ R}(R, -)` of the terms of `M`: the sum over all polynomial degrees of
the parts of Hochschild degree `i` is the group of degree `i`, and the differential of `M` induces
the same maps on both.  So the triply graded homology of `M` is the homology of the complexes of
these groups.

## Main definitions

* `Checks.Hochschild.homologyEquivTor`: Hochschild homology is `Tor`.
* `Checks.Hochschild.tripleEquivTor`: triply graded homology is the homology of `Tor` of the terms.
-/

open CategoryTheory TensorProduct DirectSum Soergel BimoduleComplex
open scoped ModuleCat.Algebra

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

attribute [local instance] envModule

/-- The Koszul differential of the chains with values in a term is the Hochschild differential of
the complex of bimodules. -/
theorem coe_koszulDiff {b : ℤ} (f : Finset (Fin n) → termSubmodule M b) (J : Finset (Fin n)) :
    (koszulDiff (commutator (term M b)) f J : termSubmodule M b).1 =
      M.hochschildDiff (fun I => (f I).1) J :=
  (map_sum (termSubmodule M b).subtype _ Jᶜ).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (((-1 : ℤ) ^ ((insert i J).filter fun j => j < i).card) • ·)
      (coe_commutator M i (f (insert i J))))

variable (i : ℕ) (b : ℤ)

/-- The cycles on the sets of `i` variables with values in the term of homological degree `b`. -/
def termCycles : Submodule k (Finset (Fin n) → M.carrier) :=
  termFamilies M b (· = i) ⊓ LinearMap.ker M.hochschildDiff

/-- The boundaries on the sets of `i` variables with values in the term of homological degree
`b`. -/
def termBoundaries : Submodule k (Finset (Fin n) → M.carrier) :=
  (termFamilies M b (· = i + 1)).map M.hochschildDiff

variable {M i b}

/-- A cycle with values in a term is one for the Koszul differential of this term. -/
theorem koszulDiff_toTerm {f : Finset (Fin n) → M.carrier} (hf : f ∈ termCycles M i b) :
    koszulDiff (commutator (term M b)) (toTerm hf.1) = 0 :=
  funext fun J => Subtype.ext ((coe_koszulDiff M (toTerm hf.1) J).trans (congrFun hf.2 J))

variable (M i b)

/-- The class in `Tor` of a cycle with values in a term. -/
def cycleToTor : termCycles M i b →ₗ[k] (torFunctor k n i).obj (term M b) where
  toFun f := torClass (term M b) i (toTerm f.2.1) (koszulDiff_toTerm f.2)
  map_add' f g := torClass_add (term M b) i (koszulDiff_toTerm f.2) (koszulDiff_toTerm g.2)
    (koszulDiff_toTerm (f + g).2)
  map_smul' c f := torClass_smul (term M b) i (algebraMap k (Env k n) c) (koszulDiff_toTerm f.2)
    (koszulDiff_toTerm (c • f).2) fun I => Subtype.ext (algebraMap_smul_apply M c (f.1 I)).symm

/-- Every class in `Tor` comes from a cycle with values in the term. -/
theorem cycleToTor_surjective : Function.Surjective (cycleToTor M i b) := by
  intro x
  obtain ⟨f, hf, h, rfl⟩ := torClass_surjective (term M b) x
  have hf' : koszulDiff (commutator (term M b)) f = 0 := hf
  refine ⟨⟨fun I => (f I : termSubmodule M b).1, fun I => ⟨(f I : termSubmodule M b).2, fun hI =>
    congrArg (Subtype.val : termSubmodule M b → M.carrier) (h I hI)⟩, ?_⟩, rfl⟩
  exact funext fun I => (coe_koszulDiff M f I).symm.trans
    (congrArg (Subtype.val : termSubmodule M b → M.carrier) (congrFun hf' I))

/-- A cycle has the class zero in `Tor` exactly when it is a boundary. -/
theorem ker_cycleToTor : LinearMap.ker (cycleToTor M i b) =
    (termBoundaries M i b).submoduleOf (termCycles M i b) := by
  ext f
  refine (torClass_eq_zero_iff (term M b) (koszulDiff_toTerm f.2)
    fun I hI => Subtype.ext ((f.2.1 I).2 hI)).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨fun I => (g I : termSubmodule M b).1, fun I => ⟨(g I : termSubmodule M b).2, fun hI =>
      congrArg (Subtype.val : termSubmodule M b → M.carrier) (hg I hI)⟩, ?_⟩
    exact funext fun I => (coe_koszulDiff M g I).symm.trans
      (congrArg (Subtype.val : termSubmodule M b → M.carrier) (congrFun h I))
  · rintro ⟨g, hg, h⟩
    exact ⟨toTerm hg, fun I hI => Subtype.ext ((hg I).2 hI),
      funext fun I => Subtype.ext ((coe_koszulDiff M (toTerm hg) I).trans (congrFun h I))⟩

/-- The cycles with values in a term modulo the boundaries are `Tor^{R ⊗ R}(R, -)` of the term. -/
def cycleEquivTor : (termCycles M i b ⧸ (termBoundaries M i b).submoduleOf (termCycles M i b)) ≃ₗ[k]
    (torFunctor k n i).obj (term M b) :=
  (Submodule.quotEquivOfEq _ _ (ker_cycleToTor M i b).symm).trans
    ((cycleToTor M i b).quotKerEquivOfSurjective (cycleToTor_surjective M i b))

/-- The Koszul chains of one polynomial degree are families of elements of the term. -/
theorem koszulChains_le (p : ℤ) : M.koszulChains i p b ≤ termFamilies M b (· = i) := by
  intro f hf I
  have h := M.mem_koszulChains.1 hf I
  refine ⟨?_, fun hI => h.2 (mod_cast hI)⟩
  by_cases hI : (I.card : ℤ) = i
  · exact Submodule.mem_iSup_of_mem p (h.1 hI)
  · exact h.2 hI ▸ zero_mem _

/-- The Hochschild cycles of one polynomial degree are cycles with values in the term. -/
theorem hochschildCycles_le (p : ℤ) : M.hochschildCycles i p b ≤ termCycles M i b :=
  inf_le_inf_right _ (koszulChains_le M i b p)

/-- The Hochschild boundaries of one polynomial degree are boundaries with values in the term. -/
theorem hochschildBoundaries_le (p : ℤ) : M.hochschildBoundaries i p b ≤ termBoundaries M i b :=
  Submodule.map_mono (mod_cast koszulChains_le M (i + 1) b (p - 2))

/-- The Hochschild homology of polynomial degree `p` inside the cycles of all polynomial degrees
modulo the boundaries. -/
def homologyInclusion (p : ℤ) : hochschildHomology M i p b →ₗ[k]
    termCycles M i b ⧸ (termBoundaries M i b).submoduleOf (termCycles M i b) :=
  subquotientMap LinearMap.id (hochschildCycles_le M i b p) (hochschildBoundaries_le M i b p)

/-- The Hochschild homologies of all polynomial degrees together are the cycles modulo the
boundaries. -/
theorem bijective_toModule_homologyInclusion :
    Function.Bijective (DirectSum.toModule k ℤ _ (homologyInclusion M i b)) := by
  refine bijective_toModule_subquotientMap _ _ _ (fun p => degreePart M p b)
    (fun p f hf => ⟨M.mem_koszulChains.2 fun I => ⟨fun _ => part_mem _ _ _, fun hI => ?_⟩, ?_⟩) ?_
    (fun f hf => exists_sum_degreePart fun I => (hf.1 I).1) (fun p f hf => funext fun I => ?_)
    (fun p p' h f hf => funext fun I => ?_)
  · exact (congrArg (part M p b) ((hf.1 I).2 (mod_cast hI))).trans (map_zero _)
  · exact (hochschildDiff_degreePart _ _ f).trans ((congrArg _ hf.2).trans (map_zero _))
  · rintro p _ ⟨g, hg, rfl⟩
    refine ⟨degreePart M (p - 2) b g, M.mem_koszulChains.2 fun I =>
      ⟨fun _ => part_mem _ _ _, fun hI => ?_⟩, ?_⟩
    · exact (congrArg (part M _ b) ((hg I).2 (mod_cast hI))).trans (map_zero _)
    · rw [hochschildDiff_degreePart, sub_add_cancel]
  · have h := M.mem_koszulChains.1 hf.1 I
    by_cases hI : (I.card : ℤ) = i
    · exact part_of_mem (h.1 hI)
    · exact (congrArg (part M p b) (h.2 hI)).trans ((map_zero _).trans (h.2 hI).symm)
  · have h' := M.mem_koszulChains.1 hf.1 I
    by_cases hI : (I.card : ℤ) = i
    · exact part_of_mem_ne h (h'.1 hI)
    · exact (congrArg (part M p b) (h'.2 hI)).trans (map_zero _)

/-- **Hochschild homology is `Tor`.** The sum over the polynomial degrees of the Hochschild homology
of Hochschild degree `i` of the term of homological degree `b` of a complex of graded bimodules over
the polynomial ring `R` is `Tor^{R ⊗ R}(R, -)` of this term, in degree `i`. -/
def homologyEquivTor :
    (⨁ p : ℤ, hochschildHomology M i p b) ≃ₗ[k] (torFunctor k n i).obj (term M b) :=
  (LinearEquiv.ofBijective _ (bijective_toModule_homologyInclusion M i b)).trans
    (cycleEquivTor M i b)

variable {M i b}

/-- The isomorphism with `Tor` sends a class of polynomial degree `p` to the class in `Tor` of the
cycle that represents it. -/
theorem homologyEquivTor_lof (p : ℤ) (x : hochschildHomology M i p b) :
    homologyEquivTor M i b (lof k ℤ _ p x) = cycleEquivTor M i b (homologyInclusion M i b p x) := by
  rw [homologyEquivTor, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, toModule_lof]

/-- The map of `Tor` given by the differential, on the classes of cycles. -/
theorem map_termD_cycleToTor (f : termCycles M i b) (g : termCycles M i (b + 1))
    (h : ∀ I, g.1 I = M.d (f.1 I)) :
    (torFunctor k n i).map (termD M b) (cycleToTor M i b f) = cycleToTor M i (b + 1) g :=
  map_torClass (termD M b) i (koszulDiff_toTerm f.2) (koszulDiff_toTerm g.2)
    fun I => Subtype.ext (h I).symm

/-- The map that the differential induces on Hochschild homology is its map on `Tor`. -/
theorem homologyEquivTor_lof_hochschildHomologyMap (p : ℤ) (x : hochschildHomology M i p b) :
    homologyEquivTor M i (b + 1) (lof k ℤ _ p (hochschildHomologyMap M i p b (b + 1) rfl x)) =
      (torFunctor k n i).map (termD M b) (homologyEquivTor M i b (lof k ℤ _ p x)) := by
  rw [homologyEquivTor_lof, homologyEquivTor_lof]
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (map_termD_cycleToTor ⟨f.1, hochschildCycles_le M i b p f.2⟩
    ⟨_, hochschildCycles_le M i (b + 1) p
      (M.compLeft_d_mem_hochschildCycles rfl f.1 f.2)⟩ fun I => rfl).symm

variable (M i)

/-- The complex `Tor^{R ⊗ R}(R, M)`, for the terms of a complex `M` of bimodules. -/
def torComplex : CochainComplex (ModuleCat.{0} k) ℤ :=
  ((torFunctor k n i ⋙ ModuleCat.restrictScalars (algebraMap k (Env k n))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (termComplex M)

/-- The differential of the complex `Tor^{R ⊗ R}(R, M)` is the map that the differential of `M`
induces on Hochschild homology. -/
theorem torComplex_d_apply (p b b' : ℤ) (hb : b + 1 = b') (x : hochschildHomology M i p b) :
    (torComplex M i).d b b' (homologyEquivTor M i b (lof k ℤ _ p x)) =
      homologyEquivTor M i b' (lof k ℤ _ p (hochschildHomologyMap M i p b b' hb x)) := by
  subst hb
  exact (congrArg (fun f => (torFunctor k n i).map f _) (termComplex_d M b)).trans
    (homologyEquivTor_lof_hochschildHomologyMap p x).symm

/-- **Triply graded homology from `Tor`.** The sum over the polynomial degrees of the triply graded
homology of Hochschild degree `i` and cohomological degree `b` of a complex of graded bimodules is
the cohomology, in degree `b`, of the complex that `Tor^{R ⊗ R}(R, -)` of degree `i` makes of it. -/
def tripleEquivTor (b : ℤ) : (⨁ p : ℤ, tripleHomology M i p b) ≃ₗ[k] (torComplex M i).homology b :=
  directSumEquivHomology (fun p b b' hb => hochschildHomologyMap M i p b b' hb)
    (homologyEquivTor M i) (torComplex_d_apply M i) b

end Checks.Hochschild
