import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic

universe u

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.AbelianScheme

variable {R : Type u} [CommRing R] (A : Over (Spec (.of R)))

/-- The `R`-algebra `Γ(A, U)`, through `R ≅ Γ(Spec R) → Γ(A) → Γ(A, U)`.
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-def-de-rham-cohomology. -/
@[instance_reducible]
def sectionsAlgebra (U : A.left.Opens) : Algebra R Γ(A.left, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (A.hom : A.left ⟶ Spec (.of R)).appTop ≫
    A.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

attribute [local instance] sectionsAlgebra

/-- The restriction `Ω_{Γ(A,U)/R} → Ω_{Γ(A,V)/R}` of Kähler forms, for `V ≤ U`.
See more: clay-harmonic-analysis-trace-formula, §6.3.1, unnumbered.
Catalogue: nt-def-hodge-filtration-on-the-de-rham-cohomology-of-an-abelian-sch. -/
def restrictKaehler {U V : A.left.Opens} (h : V ≤ U) :
    Ω[Γ(A.left, U)⁄R] →ₗ[R] Ω[Γ(A.left, V)⁄R] :=
  letI := (A.left.presheaf.map (homOfLE h).op).hom.toAlgebra
  haveI : IsScalarTower R Γ(A.left, U) Γ(A.left, V) := .of_algebraMap_eq' <| by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, ← Functor.map_comp]; rfl
  (KaehlerDifferential.map R R Γ(A.left, U) Γ(A.left, V)).restrictScalars R

/-- The Hodge bundle `ω_A = Γ(A, Ω¹_{A/S}) = a_* Ω¹_{A/S}`: families of Kähler forms on the
affine opens of `A`, compatible under restriction.
See more: clay-harmonic-analysis-trace-formula, §6.3.1, unnumbered.
Catalogue: nt-def-hodge-filtration-on-the-de-rham-cohomology-of-an-abelian-sch. -/
def globalOneForms : Submodule R ((U : A.left.affineOpens) → Ω[Γ(A.left, U.1)⁄R]) where
  carrier := {ω | ∀ (U V : A.left.affineOpens) (h : V.1 ≤ U.1), restrictKaehler A h (ω U) = ω V}
  add_mem' hω hη U V h := by simp only [Pi.add_apply, map_add, hω U V h, hη U V h]
  zero_mem' U V h := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c ω hω U V h := by simp only [Pi.smul_apply, map_smul, hω U V h]

end AlgebraicGeometry.AbelianScheme

namespace ComplementaryLemmas.DeRham

open AlgebraicGeometry AbelianScheme KaehlerDifferential

section Algebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The map `a ↦ da ∧ db` from `S` to the exterior algebra of `Ω_{S/R}`. -/
def wedgeD (b : S) : S →ₗ[R] ExteriorAlgebra S Ω[S⁄R] :=
  (LinearMap.mulRight S (ExteriorAlgebra.ι S (D R S b)) ∘ₗ ExteriorAlgebra.ι S).restrictScalars R ∘ₗ
    (D R S).toLinearMap

theorem wedgeD_apply (a b : S) :
    wedgeD R S b a = ExteriorAlgebra.ι S (D R S a) * ExteriorAlgebra.ι S (D R S b) := rfl

theorem lsum_wedgeD_single (a b : S) : Finsupp.lsum R (wedgeD R S) (Finsupp.single b a) =
    ExteriorAlgebra.ι S (D R S a) * ExteriorAlgebra.ι S (D R S b) :=
  (Finsupp.lsum_single ..).trans (wedgeD_apply ..)

theorem lsum_wedgeD_of_mem (x : S →₀ S) (hx : x ∈ kerTotal R S) :
    Finsupp.lsum R (wedgeD R S) x = 0 := by
  have key (s : S) (y : S →₀ S) : Finsupp.lsum R (wedgeD R S) (s • y) =
      s • Finsupp.lsum R (wedgeD R S) y + ExteriorAlgebra.ι S (D R S s) *
        ExteriorAlgebra.ι S (Finsupp.linearCombination S (D R S) y) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [smul_add, map_add, hy, hz, map_add, map_add, map_add, mul_add, smul_add]; abel
    | single b a => simp [wedgeD_apply, add_mul]
  rw [kerTotal] at hx
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul s y hy h =>
    have : Finsupp.linearCombination S (D R S) y = 0 := by
      rw [← LinearMap.mem_ker, kerTotal_eq]; exact hy
    rw [key, h, this, smul_zero, map_zero, mul_zero, add_zero]
  | mem y hy =>
    obtain (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨r, rfl⟩ := hy
    · dsimp only
      rw [map_sub, map_add]
      simp only [lsum_wedgeD_single, Derivation.map_one_eq_zero, map_zero, zero_mul, add_zero,
        sub_zero]
    · dsimp only
      rw [map_sub, map_add]
      simp only [lsum_wedgeD_single, Derivation.map_one_eq_zero, map_zero, zero_mul, sub_zero]
      exact ExteriorAlgebra.ι_add_mul_swap _ _
    · rw [lsum_wedgeD_single, Derivation.map_one_eq_zero, map_zero, zero_mul]

/-- The exterior derivative `Ω_{S/R} → ⋀ Ω_{S/R}`, `d(a db) = da ∧ db`. -/
def exteriorDerivative : Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R] :=
  (((kerTotal R S).restrictScalars R).liftQ (Finsupp.lsum R (wedgeD R S))
      (lsum_wedgeD_of_mem R S) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (kerTotal R S)).symm.toLinearMap) ∘ₗ
      (quotKerTotalEquiv R S).symm.toLinearMap.restrictScalars R

theorem exteriorDerivative_smul_D (a b : S) : exteriorDerivative R S (a • D R S b) =
    ExteriorAlgebra.ι S (D R S a) * ExteriorAlgebra.ι S (D R S b) := by
  have h : (quotKerTotalEquiv R S).symm (a • D R S b) =
      (kerTotal R S).mkQ (Finsupp.single b a) := by
    rw [LinearEquiv.symm_apply_eq]
    simp [quotKerTotalEquiv]
  rw [exteriorDerivative, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, h]
  exact lsum_wedgeD_single R S a b

end Algebra

section Scheme

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] (X : Over (Spec (.of R)))

/-- Restriction of functions, as a map of `R`-algebras. -/
def restrictSections {U V : X.left.Opens} (h : V ≤ U) : Γ(X.left, U) →ₐ[R] Γ(X.left, V) :=
  { (X.left.presheaf.map (homOfLE h).op).hom with
    commutes' := RingHom.congr_fun (f := (X.left.presheaf.map (homOfLE h).op).hom.comp
        (algebraMap R Γ(X.left, U))) (g := algebraMap R Γ(X.left, V)) <| by
      simp only [RingHom.algebraMap_toAlgebra]
      rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, ← Functor.map_comp]; rfl }

variable {ι : Type*} (U : ι → X.left.Opens)

/-- The Čech differential `(g_i) ↦ (g_j - g_i)` of functions on a family of opens. -/
def cechZero : ((i : ι) → Γ(X.left, U i)) →ₗ[R] (i j : ι) → Γ(X.left, U i ⊓ U j) where
  toFun g i j := restrictSections X inf_le_right (g j) - restrictSections X inf_le_left (g i)
  map_add' f g := by ext; simp only [Pi.add_apply, map_add]; abel
  map_smul' c f := by ext; simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- The Čech differential `(f_ij) ↦ (f_jk - f_ik + f_ij)` of functions on a family of opens. -/
def cechOne : ((i j : ι) → Γ(X.left, U i ⊓ U j)) →ₗ[R]
    (i j k : ι) → Γ(X.left, U i ⊓ U j ⊓ U k) where
  toFun f i j k := restrictSections X (inf_le_inf_right _ inf_le_right) (f j k) -
    restrictSections X (inf_le_inf_right _ inf_le_left) (f i k) +
      restrictSections X inf_le_left (f i j)
  map_add' f g := by ext; simp only [Pi.add_apply, map_add]; abel
  map_smul' c f := by ext; simp only [Pi.smul_apply, map_smul, smul_add, smul_sub, RingHom.id_apply]

/-- The first Čech cohomology of the structure sheaf for a family of opens. -/
def CechCohomologyOne : Type _ :=
  LinearMap.ker (cechOne X U) ⧸
    (LinearMap.range (cechZero X U)).submoduleOf (LinearMap.ker (cechOne X U))

instance : AddCommGroup (CechCohomologyOne X U) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance : Module R (CechCohomologyOne X U) := inferInstanceAs (Module R (_ ⧸ _))

/-- The class of a Čech cocycle of functions. -/
def CechCohomologyOne.mk : LinearMap.ker (cechOne X U) →ₗ[R] CechCohomologyOne X U :=
  Submodule.mkQ _

/-- The differential `(g_i) ↦ ((d g_i), (g_j - g_i))` of the Čech–de Rham complex. -/
def differentialZero : ((i : ι) → Γ(X.left, U i)) →ₗ[R]
    ((i : ι) → Ω[Γ(X.left, U i)⁄R]) × ((i j : ι) → Γ(X.left, U i ⊓ U j)) :=
  (LinearMap.piMap fun i => (D R Γ(X.left, U i)).toLinearMap).prod (cechZero X U)

/-- The differential `((w_i), (f_ij)) ↦ ((d w_i), (w_j - w_i - d f_ij), (f_jk - f_ik + f_ij))` of
the Čech–de Rham complex. -/
def differentialOne : ((i : ι) → Ω[Γ(X.left, U i)⁄R]) × ((i j : ι) → Γ(X.left, U i ⊓ U j)) →ₗ[R]
    ((i : ι) → ExteriorAlgebra Γ(X.left, U i) Ω[Γ(X.left, U i)⁄R]) ×
      ((i j : ι) → Ω[Γ(X.left, U i ⊓ U j)⁄R]) × ((i j k : ι) → Γ(X.left, U i ⊓ U j ⊓ U k)) where
  toFun c := (fun i => exteriorDerivative R _ (c.1 i),
    fun i j => restrictKaehler X inf_le_right (c.1 j) - restrictKaehler X inf_le_left (c.1 i) -
      D R _ (c.2 i j), cechOne X U c.2)
  map_add' c c' := by
    ext
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
    · simp only [Prod.snd_add, Pi.add_apply, map_add]
  map_smul' r c := by
    ext
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub,
        Derivation.map_smul]
    · simp only [Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The first cohomology of the Čech–de Rham complex for a family of opens. -/
def CohomologyOne : Type _ :=
  LinearMap.ker (differentialOne X U) ⧸
    (LinearMap.range (differentialZero X U)).submoduleOf (LinearMap.ker (differentialOne X U))

instance : AddCommGroup (CohomologyOne X U) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance : Module R (CohomologyOne X U) := inferInstanceAs (Module R (_ ⧸ _))

/-- The class of a cocycle of the Čech–de Rham complex. -/
def CohomologyOne.mk : LinearMap.ker (differentialOne X U) →ₗ[R] CohomologyOne X U :=
  Submodule.mkQ _

theorem cechOne_eq_zero_of_mem_ker {c} (hc : c ∈ LinearMap.ker (differentialOne X U)) :
    cechOne X U c.2 = 0 :=
  congrArg (fun t => t.2.2) (LinearMap.mem_ker.1 hc)

/-- The map `H¹_dR → H¹(O)`, `((w_i), (f_ij)) ↦ (f_ij)`. -/
def toCechCohomologyOne : CohomologyOne X U →ₗ[R] CechCohomologyOne X U :=
  Submodule.mapQ _ _ ((LinearMap.snd R _ _).restrict fun _ hc => cechOne_eq_zero_of_mem_ker X U hc)
    (by
      rintro ⟨_, _⟩ ⟨g, rfl⟩
      exact ⟨g, rfl⟩)

end Scheme

end ComplementaryLemmas.DeRham
