/-
Triply graded homology, one internal degree at a time, from `Ext` groups of graded bimodules.
-/
import Canon.Lemmas.Checks.Soergel.GradedHomology
import Canon.Lemmas.Checks.Soergel.HochschildExt
import Canon.Lemmas.GradedModule.KoszulExt
import Canon.Lemmas.GradedModule.TensorGrading
import Canon.Lemmas.Links3.PDG.HomogeneousMaps
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.PolynomialDegree
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Triply graded homology from `Ext` of graded bimodules

Let `R` be the polynomial ring in `n` variables of degree two. A graded bimodule over `R` is a
graded module over `R ⊗ R`. The Hochschild cohomology of internal degree `a` of a graded bimodule
`N` is the group `Ext` of `R` by `N(a)` in the category of graded bimodules and maps of degree zero,
where `N(a)` is `N` with its elements of degree `a` in degree zero. Hence the triply graded homology
of internal degree `a` of a complex of graded bimodules is the homology of the complex of these
groups.

## Main definitions

* `Checks.Hochschild.gradedTermComplex M`: the cochain complex of the terms of `M`, in the category
  of graded modules over `R ⊗ R`.
* `Checks.Hochschild.gradedExtComplex M a j`: the complex of the groups `Ext` of degree `j` of `R`
  by the terms, with their elements of degree `a` in degree zero.
* `Checks.Hochschild.homologyEquivGradedExt`: the homology of this complex is `HHH M a j`.
-/

open CategoryTheory Abelian TensorProduct Soergel BimoduleComplex GradedModuleCatB

noncomputable section

namespace Checks.Hochschild

section Ring

variable (k : Type) [CommRing k] (n : ℕ)

/-- The elements of degree `a` of the enveloping algebra `R ⊗ R`: the sums of tensors `f ⊗ g` of
homogeneous polynomials whose degrees add up to `a`. -/
abbrev envPiece (a : ℤ) : Submodule k (Env k n) :=
  Submodule.tensorGrading (polyPiece k n) (polyPiece k n) a

instance : GradedAlgebra (envPiece k n) :=
  letI : GradedAlgebra (polyPiece k n) := MvPolynomial.weightedGradedAlgebra k fun _ => (2 : ℤ)
  Submodule.tensorGrading.instGradedAlgebra (polyPiece k n) (polyPiece k n)

variable {k n} in
/-- The multiplication `R ⊗ R → R` preserves the degree. -/
theorem mulHom_mem_polyPiece {a : ℤ} {t : Env k n} (ht : t ∈ envPiece k n a) :
    mulHom k n t ∈ polyPiece k n a := by
  refine (Submodule.span_le (p := (polyPiece k n a).comap (mulHom k n).toLinearMap)).2 ?_ ht
  rintro _ ⟨b, c, rfl, f, hf, g, hg, rfl⟩
  exact mul_mem_polyPiece k n b c f g hf hg

/-- The difference `x i ⊗ 1 - 1 ⊗ x i` of the two copies of a variable. -/
def variableDifference (i : Fin n) : Env k n :=
  MvPolynomial.X i ⊗ₜ 1 - 1 ⊗ₜ MvPolynomial.X i

/-- The difference of the two copies of a variable has degree two. -/
theorem variableDifference_mem_envPiece (i : Fin n) : variableDifference k n i ∈ envPiece k n 2 :=
  sub_mem
    (Submodule.subset_span
      ⟨2, 0, add_zero 2, _, X_mem_polyPiece k n i, _, one_mem_polyPiece k n, rfl⟩)
    (Submodule.subset_span
      ⟨0, 2, zero_add 2, _, one_mem_polyPiece k n, _, X_mem_polyPiece k n i, rfl⟩)

/-- The polynomial ring as a graded bimodule over itself. -/
def gradedRing : GradedModuleCatB (envPiece k n) where
  carrier := MvPolynomial (Fin n) k
  isModule := Module.compHom _ (mulHom k n).toRingHom
  deg a := (polyPiece k n a).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) (isInternal_polyPiece k n)
  smul_mem ht hf := mul_mem_polyPiece k n _ _ _ _ (mulHom_mem_polyPiece ht) hf

/-- The unit of the polynomial ring. -/
def ringUnit : gradedRing k n := (1 : MvPolynomial (Fin n) k)

variable {k n} in
/-- An element of `R ⊗ R` takes the unit to its product. -/
theorem smul_ringUnit (t : Env k n) : t • ringUnit k n = mulHom k n t :=
  mul_one (mulHom k n t)

/-- The Koszul complex of the differences of the two copies of the variables resolves the polynomial
ring by free graded bimodules. -/
theorem isKoszulResolved_ringUnit :
    IsKoszulResolved (𝒜 := envPiece k n) (variableDifference k n) 2 (ringUnit k n) where
  mem := variableDifference_mem_envPiece k n
  gen_mem := one_mem_polyPiece k n
  smul_gen i := (smul_ringUnit _).trans (by simp [variableDifference]; rfl)
  exists_smul (f : MvPolynomial (Fin n) k) := ⟨(f ⊗ₜ 1 : Env k n),
    (smul_ringUnit _).trans ((Algebra.TensorProduct.lmul'_apply_tmul f 1).trans (mul_one f))⟩
  exact f hf h0 := exists_koszulDiff_difference_eq k n hf ((smul_ringUnit _).symm.trans h0)

end Ring

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

section Terms

attribute [local instance] envModule

variable {M} in
/-- An element of degree `i` of `R ⊗ R` raises the internal degree by `i`. -/
theorem smul_mem_piece {i a b : ℤ} {t : Env k n} (ht : t ∈ envPiece k n i) {m : M.carrier}
    (hm : m ∈ M.piece a b) : t • m ∈ M.piece (i + a) b := by
  refine (Submodule.span_le (p := (M.piece (i + a) b).comap
    ((action M).toLinearMap.flip m))).2 ?_ ht
  rintro _ ⟨p, q, rfl, f, hf, g, hg, rfl⟩
  have h := polyAct_mem M.xl M.xl_comm (M.piece · b) (fun i a => M.xl_mem i a b) hf
    (polyAct_mem M.xr M.xr_comm (M.piece · b) (fun i a => M.xr_mem i a b) hg hm)
  rw [add_assoc, add_comm a, add_comm q] at h
  exact (congrArg (· ∈ M.piece (p + q + a) b) (smul_tmul_apply M f g m)).mpr h

/-- The term of homological degree `b` of a complex of graded bimodules, as a graded module over the
enveloping algebra. -/
def gradedTerm (b : ℤ) : GradedModuleCatB (envPiece k n) where
  carrier := termSubmodule M b
  isModule := (termSubmodule M b).module
  deg a := ((M.piece a b).submoduleOf (⨆ a, M.piece a b)).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) <|
    Submodule.isInternal_comap_iSup <| M.isInternal.submodule_iSupIndep.comp
      (f := fun a => (a, b)) fun _ _ h => congrArg Prod.fst h
  smul_mem {_ _ _ m} ht hm := by exact smul_mem_piece (m := m.1) ht hm

/-- The differential from one term to the next. -/
def gradedTermD (b : ℤ) : gradedTerm M b ⟶ gradedTerm M (b + 1) :=
  ⟨(termD M b).hom, fun a m hm => M.d_mem a b m.1 hm⟩

/-- The cochain complex of the terms of a complex of graded bimodules, in the category of graded
bimodules and maps of degree zero. -/
def gradedTermComplex : CochainComplex (GradedModuleCatB (envPiece k n)) ℤ :=
  CochainComplex.of (gradedTerm M) (gradedTermD M) fun _ =>
    GradedModuleCatB.hom_ext_apply fun m => Subtype.ext (M.d_d_apply m.1)

end Terms

attribute [local instance] GradedModuleCatB.hasExt

section Functor

variable (k : Type) [CommRing k] (n : ℕ) (a : ℤ) (j : ℕ)

/-- The functor that takes a graded bimodule `N` over the polynomial ring `R` to the group `Ext` of
degree `j` of `R` by `N(a)`, in the category of graded bimodules and maps of degree zero: the
elements of degree `a` of `N` have degree zero in `N(a)`. -/
def gradedExtFunctor : GradedModuleCatB (envPiece k n) ⥤ ModuleCat.{0} k where
  obj N := ModuleCat.of k (Ext.{0} (gradedRing k n) (N⟦-a⟧) j)
  map f := ModuleCat.ofHom (Ext.postcompOfLinear
    (Ext.mk₀ ((shiftFunctor (GradedModuleCatB (envPiece k n)) (-a)).map f)) k (gradedRing k n)
    (add_zero j))
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun x => by simp)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by simp)

instance : (gradedExtFunctor k n a j).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x =>
    let F := shiftFunctor (GradedModuleCatB (envPiece k n)) (-a)
    (congrArg (fun y => Ext.comp x y (add_zero j)) (Ext.mk₀_add (F.map f) (F.map g))).trans
      (Ext.comp_add _ _ _ _))

end Functor

variable (a : ℤ) (j : ℕ)

/-- The complex of the groups `Ext` of degree `j` of the polynomial ring by the terms of a complex
of graded bimodules, with their elements of degree `a` in degree zero. -/
def gradedExtComplex : CochainComplex (ModuleCat.{0} k) ℤ :=
  ((gradedExtFunctor k n a j).mapHomologicalComplex (ComplexShape.up ℤ)).obj (gradedTermComplex M)

section Cochains

variable {M} {a i b : ℤ}

variable (M a b) in
/-- The term of homological degree `b` with its elements of degree `a` in degree zero. -/
abbrev twistedTerm : GradedModuleCatB (envPiece k n) :=
  (gradedTerm M b)⟦-a⟧

/-- The values of a cochain of internal degree `a`, as elements of the term. -/
def toTwistedTerm {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a i b)
    (I : Finset (Fin n)) : twistedTerm M a b :=
  (⟨φ I, Submodule.mem_iSup_of_mem (a + 2 * i) (hφ I).1⟩ : termSubmodule M b)

/-- The Koszul differential of the values of a cochain. -/
theorem coe_koszulWedge_toTwistedTerm {φ : Finset (Fin n) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a i b) (I : Finset (Fin n)) :
    (koszulWedge (IsKoszulResolved.operator (variableDifference k n) (twistedTerm M a b))
      (toTwistedTerm hφ) I : termSubmodule M b).1 = M.koszulD φ I :=
  coe_koszulWedge M (toTwistedTerm hφ) I

/-- The values of a cocycle are a Koszul cocycle. -/
theorem koszulWedge_toTwistedTerm {φ : Finset (Fin n) → M.carrier}
    (hφ : φ ∈ M.hochschildCocycle a i b) :
    koszulWedge (IsKoszulResolved.operator (variableDifference k n) (twistedTerm M a b))
      (toTwistedTerm hφ.1) = 0 :=
  funext fun I => Subtype.ext ((coe_koszulWedge_toTwistedTerm hφ.1 I).trans (congrFun hφ.2 I))

/-- The values of a cochain are homogeneous. -/
theorem toTwistedTerm_mem {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a i b)
    {I : Finset (Fin n)} {j : ℕ} (hj : j = i) :
    toTwistedTerm hφ I ∈ (twistedTerm M a b).deg (j * 2) := by
  have h := (hφ I).1
  rw [← hj, show a + 2 * (j : ℤ) = j * 2 - -a by ring] at h
  exact h

/-- A family of homogeneous elements on the sets of `i` variables consists of the values of a
cochain. -/
theorem exists_toTwistedTerm_eq {ψ : Finset (Fin n) → twistedTerm M a b}
    (hψ : ∀ I, (I.card : ℤ) = i → ψ I ∈ (twistedTerm M a b).deg (I.card * 2))
    (hs : ∀ I, (I.card : ℤ) ≠ i → ψ I = 0) :
    ∃ (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCochain a i b),
      toTwistedTerm hφ = ψ := by
  refine ⟨fun I => (ψ I : termSubmodule M b).1, fun I => ?_, rfl⟩
  by_cases hI : (I.card : ℤ) = i
  · have h : (ψ I : termSubmodule M b).1 ∈ M.piece (I.card * 2 - -a) b := hψ I hI
    rw [hI, show i * 2 - -a = a + 2 * i by ring] at h
    exact ⟨h, fun h' => absurd hI h'⟩
  · have h : (ψ I : termSubmodule M b).1 = 0 := congrArg Subtype.val (hs I hI)
    exact ⟨(congrArg (· ∈ M.piece (a + 2 * i) b) h).mpr (zero_mem _), fun _ => h⟩

end Cochains

variable (b : ℤ)

/-- The class in `Ext` of a cocycle. -/
def cocycleToGradedExt : M.hochschildCocycle a j b →ₗ[k]
    Ext.{0} (gradedRing k n) (twistedTerm M a b) j where
  toFun φ := (isKoszulResolved_ringUnit k n).extClass j (toTwistedTerm φ.2.1)
    (fun _ _ => toTwistedTerm_mem φ.2.1 rfl) (koszulWedge_toTwistedTerm φ.2)
  map_add' φ ψ := (isKoszulResolved_ringUnit k n).extClass_add
    (fun _ _ => toTwistedTerm_mem φ.2.1 rfl) (koszulWedge_toTwistedTerm φ.2)
    (fun _ _ => toTwistedTerm_mem ψ.2.1 rfl) (koszulWedge_toTwistedTerm ψ.2)
  map_smul' c φ := (isKoszulResolved_ringUnit k n).extClass_smul c
    (fun _ _ => toTwistedTerm_mem φ.2.1 rfl) (koszulWedge_toTwistedTerm φ.2)
    (fun _ _ => toTwistedTerm_mem (c • φ).2.1 rfl) (koszulWedge_toTwistedTerm (c • φ).2)
    fun I => Subtype.ext (algebraMap_smul_apply M c (φ.1 I)).symm

/-- Every class in `Ext` is the class of a cocycle. -/
theorem cocycleToGradedExt_surjective : Function.Surjective (cocycleToGradedExt M a j b) := by
  intro x
  obtain ⟨ψ, hψ, h0, hs, rfl⟩ := (isKoszulResolved_ringUnit k n).extClass_surjective x
  obtain ⟨φ, hφ, rfl⟩ := exists_toTwistedTerm_eq (i := j) (ψ := ψ)
    (fun I hI => by
      have hI' : I.card = j := by lia
      exact hI' ▸ hψ I hI') fun I hI => hs I (by lia)
  exact ⟨⟨φ, hφ, funext fun I => (coe_koszulWedge_toTwistedTerm hφ I).symm.trans
    (congrArg Subtype.val (congrFun h0 I))⟩, rfl⟩

/-- The class of a cocycle vanishes exactly when it is a coboundary. -/
theorem ker_cocycleToGradedExt : LinearMap.ker (cocycleToGradedExt M a j b) =
    (M.hochschildCoboundary a j b).submoduleOf (M.hochschildCocycle a j b) := by
  ext φ
  refine ((isKoszulResolved_ringUnit k n).extClass_eq_zero_iff
    (fun _ _ => toTwistedTerm_mem φ.2.1 rfl) (koszulWedge_toTwistedTerm φ.2)
    fun I hI => Subtype.ext ((φ.2.1 I).2 (by lia))).trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, hs, h⟩
    obtain ⟨χ, hχ, rfl⟩ := exists_toTwistedTerm_eq (i := j - 1) (ψ := ψ)
      (fun I hI => hψ I (by lia)) fun I hI => hs I (by lia)
    exact ⟨χ, hχ, funext fun I => (coe_koszulWedge_toTwistedTerm hχ I).symm.trans
      (congrArg Subtype.val (congrFun h I))⟩
  · rintro ⟨χ, hχ, h⟩
    exact ⟨toTwistedTerm hχ, fun I hI => toTwistedTerm_mem hχ (by lia),
      fun I hI => Subtype.ext ((hχ I).2 (by lia)),
      funext fun I => Subtype.ext ((coe_koszulWedge_toTwistedTerm hχ I).trans (congrFun h I))⟩

/-- **Hochschild cohomology is `Ext` of graded bimodules.** The Hochschild cohomology of internal
degree `a` and Hochschild degree `j` of the term of homological degree `b` of a complex of graded
bimodules is the group `Ext` of degree `j` of the polynomial ring by this term with its elements of
degree `a` in degree zero, in the category of graded bimodules and maps of degree zero. -/
def cohomologyEquivGradedExt : M.hochschildCohomology a j b ≃ₗ[k] (gradedExtComplex M a j).X b :=
  (Submodule.quotEquivOfEq _ _ (ker_cocycleToGradedExt M a j b).symm).trans
    ((cocycleToGradedExt M a j b).quotKerEquivOfSurjective (cocycleToGradedExt_surjective M a j b))

/-- The isomorphism with `Ext` is compatible with the maps that the differential induces. -/
theorem gradedExtComplex_d_apply (b b' : ℤ) (hb : b + 1 = b') (x : M.hochschildCohomology a j b) :
    (gradedExtComplex M a j).d b b' (cohomologyEquivGradedExt M a j b x) =
      cohomologyEquivGradedExt M a j b' (M.hochschildMap a j b b' hb x) := by
  subst hb
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hd : (gradedTermComplex M).d b (b + 1) = gradedTermD M b :=
    CochainComplex.of_d (gradedTerm M) (gradedTermD M) b
  have h := M.compLeft_d_mem_hochschildCocycle a j b (b + 1) rfl φ.1 φ.2
  exact (congrArg (fun f => (gradedExtFunctor k n a j).map f _) hd).trans
    ((isKoszulResolved_ringUnit k n).extClass_comp_mk₀
      ((shiftFunctor (GradedModuleCatB (envPiece k n)) (-a)).map (gradedTermD M b))
      (fun _ _ => toTwistedTerm_mem φ.2.1 rfl) (koszulWedge_toTwistedTerm φ.2)
      (fun _ _ => toTwistedTerm_mem h.1 rfl) (koszulWedge_toTwistedTerm h) fun _ => rfl)

/-- **Triply graded homology from `Ext` of graded bimodules.** In internal degree `a`, Hochschild
degree `j` and homological degree `b` it is the homology, in degree `b`, of the complex of the
groups `Ext` of degree `j` of the polynomial ring by the terms, with their elements of degree `a` in
degree zero. -/
def homologyEquivGradedExt : HHH M a j b ≃ₗ[k] (gradedExtComplex M a j).homology b :=
  (subquotientEquiv (cohomologyEquivGradedExt M a j b) _ _ _ _
    (map_ker_of_comm _ _ _ _ (gradedExtComplex_d_apply M a j b (b + 1) rfl))
    (map_range_of_comm _ _ _ _
      (gradedExtComplex_d_apply M a j (b - 1) b (sub_add_cancel b 1)))).trans
    (homologyEquiv (gradedExtComplex M a j) (sub_add_cancel b 1) rfl).symm

end Checks.Hochschild
