import Canon.CategoryTheory.Triangulated.Singularity
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

universe w u

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [IsTriangulated C]
  (P : ObjectProperty C) [P.IsTriangulated]

/-- Every object of `P` becomes a zero object in the Verdier quotient `C/P`.
Catalogue: rt-con-verdier-quotient. -/
theorem isZero_verdierQuotientFunctor_obj {X : C} (hX : P X) :
    IsZero (P.verdierQuotientFunctor.obj X) := by
  have h : P.trW (0 : (0 : C) ⟶ X) := ⟨X, 𝟙 X, 0, contractible_distinguished₁ X, hX⟩
  have : IsIso (P.verdierQuotientFunctor.map (0 : (0 : C) ⟶ X)) :=
    Localization.inverts P.verdierQuotientFunctor P.trW _ h
  exact IsZero.of_iso (P.verdierQuotientFunctor.map_isZero (isZero_zero C))
    (asIso (P.verdierQuotientFunctor.map (0 : (0 : C) ⟶ X))).symm

omit [IsTriangulated C] [P.IsTriangulated] in
/-- Universal property: a functor out of `C` inverting every morphism with cone in `P` factors
through the projection `C ⥤ C/P`.
Catalogue: rt-con-verdier-quotient. -/
theorem exists_verdierQuotient_lift {E : Type*} [Category* E] (F : C ⥤ E)
    (hF : P.trW.IsInvertedBy F) :
    ∃ G : P.VerdierQuotient ⥤ E, Nonempty (P.verdierQuotientFunctor ⋙ G ≅ F) :=
  ⟨Localization.lift F hF P.verdierQuotientFunctor, ⟨Localization.fac F hF _⟩⟩

/-- The projection `C ⥤ C/P` is a triangulated (exact) functor.
Catalogue: rt-con-verdier-quotient. -/
theorem verdierQuotientFunctor_isTriangulated : P.verdierQuotientFunctor.IsTriangulated :=
  inferInstance

end CategoryTheory.ObjectProperty

namespace DerivedCategory

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

instance : (perfectOver R).IsClosedUnderIsomorphisms where
  of_iso e hX P h₁ h₂ h₃ h₄ := h₃.of_iso e (hX P h₁ h₂ h₃ h₄)

/-- `Perf(R)` is a triangulated subcategory of `D(R)`.
Catalogue: rt-def-category-singularities. -/
theorem perfect_isTriangulated : (perfectOver R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun P _ _ _ _ => P.prop_of_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n :=
    ⟨fun X hX P _ _ _ h => P.le_shift n X (hX P inferInstance inferInstance inferInstance h)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ P _ _ _ h =>
    P.ext_of_isTriangulatedClosed₂ T hT (h₁ P inferInstance inferInstance inferInstance h)
      (h₃ P inferInstance inferInstance inferInstance h)

instance : (perfectOver R).IsTriangulated := perfect_isTriangulated R

/-- Every shift `R[n]` of the complex `R` concentrated in degree `0` is perfect.
Catalogue: rt-def-category-singularities. -/
theorem perfect_shift_unit (n : ℤ) :
    perfectOver R (((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦n⟧) :=
  (perfectOver R).le_shift n _ (fun _ _ _ _ h => h)

/-- The homology of `M[0]` in `D(R)` is the homology of the single complex.
Catalogue: rt-def-category-singularities. -/
noncomputable def homologySingleIso (M : ModuleCat.{u} R) (n : ℤ) :
    (homologyFunctor (ModuleCat.{u} R) n).obj ((singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M).homology n :=
  (homologyFunctorFactors (ModuleCat.{u} R) n).app _

/-- A finitely generated module in degree `0` is a bounded coherent complex.
Catalogue: rt-def-category-singularities. -/
theorem boundedCoh_single (M : ModuleCat.{u} R) [Module.Finite R M] :
    boundedCoh R ((singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  refine ⟨⟨0, 0, fun n hn => ?_⟩, fun n => ?_⟩
  · exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M n
      (by omega)).of_iso (homologySingleIso R M n)
  · by_cases hn : n = 0
    · subst hn
      exact Module.Finite.equiv ((homologySingleIso R M 0 ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).toLinearEquiv.symm)
    · have := ModuleCat.isZero_iff_subsingleton.1
        ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M n hn).of_iso
          (homologySingleIso R M n))
      infer_instance

/-- Non-instance: over a nontrivial ring, the polynomial module `R[X]` in degree `0` is not
bounded coherent (its cohomology is not finitely generated).
Catalogue: rt-def-category-singularities. -/
theorem not_boundedCoh_polynomial [Nontrivial R] :
    ¬ boundedCoh R ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (Polynomial R))) := by
  rintro ⟨-, h⟩
  have := h 0
  exact Polynomial.not_finite (Module.Finite.equiv
    ((homologySingleIso R (ModuleCat.of R (Polynomial R)) 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
        (ModuleCat.of R (Polynomial R))).toLinearEquiv))

instance : (perfectOver R).IsStableUnderRetracts where
  of_retract e hX P h₁ h₂ h₃ h₄ := h₂.of_retract e (hX P h₁ h₂ h₃ h₄)

/-- Objects of `D(R)` with cohomology vanishing outside a finite interval (no finiteness). -/
def cohomologicallyBounded : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun X =>
  ∃ a b : ℤ, ∀ n : ℤ, n < a ∨ b < n → IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj X)

instance : (cohomologicallyBounded R).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨a, b, h⟩ => ⟨a, b, fun n hn =>
    (h n hn).of_iso ((homologyFunctor (ModuleCat.{u} R) n).mapIso e.symm)⟩

instance : (cohomologicallyBounded R).IsStableUnderRetracts where
  of_retract e := fun ⟨a, b, h⟩ => ⟨a, b, fun n hn => by
    have r := e.map (homologyFunctor (ModuleCat.{u} R) n)
    rw [IsZero.iff_id_eq_zero, ← r.retract, (h n hn).eq_of_tgt r.i 0, zero_comp]⟩

/-- The objects with bounded cohomology form a triangulated subcategory of `D(R)` (the homology
long exact sequence). -/
theorem cohomologicallyBounded_isTriangulated : (cohomologicallyBounded R).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, 0, fun n _ =>
    (homologyFunctor (ModuleCat.{u} R) n).map_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun X ⟨a, b, h⟩ => ⟨a - n, b - n, fun k hk =>
    (h (n + k) (by omega)).of_iso
      (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso n k (n + k) rfl).app X)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨a₁, b₁, h₁⟩ ⟨a₃, b₃, h₃⟩ =>
    ⟨min a₁ a₃, max b₁ b₃, fun n hn =>
      (HomologySequence.exact₂ T hT n).isZero_X₂
        ((h₁ n (by omega)).eq_of_src _ _) ((h₃ n (by omega)).eq_of_tgt _ _)⟩

instance : (cohomologicallyBounded R).IsTriangulated := cohomologicallyBounded_isTriangulated R

/-- Perfect complexes have bounded cohomology: `Perf(R)` lies in the thick subcategory of objects
with bounded cohomology, which contains `R[0]`.
Catalogue: rt-def-category-singularities. -/
theorem perfectOver_le_cohomologicallyBounded : perfectOver R ≤ cohomologicallyBounded R :=
  fun _ hX => hX _ inferInstance inferInstance inferInstance
    (boundedCoh_single R (ModuleCat.of R R)).1

/-- The cochain complex with `R` in every degree and zero differential. -/
def zeroDifferentialComplex : CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R R
  d _ _ := 0

/-- Non-instance: over a nontrivial ring, the complex with `R` in every degree and zero
differential (unbounded cohomology) is not perfect.
Catalogue: rt-def-category-singularities. -/
theorem not_perfectOver_zeroDifferentialComplex [Nontrivial R] :
    ¬ perfectOver R (Q.obj (zeroDifferentialComplex R)) := by
  intro h
  obtain ⟨a, b, hab⟩ := perfectOver_le_cohomologicallyBounded R _ h
  have h₀ := (hab (a - 1) (Or.inl (by omega))).of_iso
    ((homologyFunctorFactors (ModuleCat.{u} R) (a - 1)).app _).symm
  change IsZero ((zeroDifferentialComplex R).homology (a - 1)) at h₀
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h₀
  have h₁ := ModuleCat.isZero_iff_subsingleton.1 (h₀.isZero_X₂ rfl rfl)
  exact not_subsingleton R h₁

variable [IsNoetherianRing R]

/-- An object of the singularity category represented by a perfect complex is zero.
Catalogue: rt-def-category-singularities. -/
theorem isZero_singularityCategory_of_perfect (Y : SingularityCategory R)
    {X : DerivedCategory (ModuleCat.{u} R)} (hX : perfectOver R X)
    (e : Y.obj ≅ (perfectOver R).verdierQuotientFunctor.obj X) : IsZero Y :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) Y
    (IsZero.of_iso ((perfectOver R).isZero_verdierQuotientFunctor_obj hX) e)

/-- The structure sheaf `R[0]` (a coherent object) is zero in the singularity category.
Catalogue: rt-def-category-singularities. -/
theorem isZero_singularityCategory_unit :
    IsZero (⟨(perfectOver R).verdierQuotientFunctor.obj
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)),
      _, boundedCoh_single R (ModuleCat.of R R), ⟨Iso.refl _⟩⟩ : SingularityCategory R) :=
  isZero_singularityCategory_of_perfect R _ (fun _ _ _ _ h => h) (Iso.refl _)

end DerivedCategory

namespace DerivedCategory

variable (K : Type u) [Field K] [HasDerivedCategory.{w} (ModuleCat.{u} K)]

/-- `Perf(K)` is closed under binary biproducts. -/
theorem perfectOver_biprod {X Y : DerivedCategory (ModuleCat.{u} K)} (hX : perfectOver K X)
    (hY : perfectOver K Y) : perfectOver K (X ⊞ Y) :=
  (perfectOver K).ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished X Y) hX hY

/-- `K^n` in degree `0` is perfect. -/
theorem perfectOver_single_pi (n : ℕ) :
    perfectOver K ((singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K (Fin n → K))) := by
  induction n with
  | zero =>
    refine (perfectOver K).prop_of_isZero ((singleFunctor _ 0).map_isZero ?_)
    exact ModuleCat.isZero_of_subsingleton _
  | succ n ih =>
    have e : ModuleCat.of K (Fin (n + 1) → K) ≅ ModuleCat.of K K ⊞ ModuleCat.of K (Fin n → K) :=
      (Fin.consLinearEquiv K (fun _ : Fin (n + 1) => K)).symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of K K) (ModuleCat.of K (Fin n → K))).symm
    have := preservesBinaryBiproducts_of_preservesBiproducts (singleFunctor (ModuleCat.{u} K) 0)
    exact (perfectOver K).prop_of_iso
      ((singleFunctor _ 0).mapIso e ≪≫ (singleFunctor _ 0).mapBiprod _ _).symm
      (perfectOver_biprod K (fun _ _ _ _ h => h) ih)

/-- A finite-dimensional vector space in any single degree is perfect. -/
theorem perfectOver_single (M : ModuleCat.{u} K) [Module.Finite K M] (a : ℤ) :
    perfectOver K ((singleFunctor (ModuleCat.{u} K) a).obj M) := by
  have h₀ : perfectOver K ((singleFunctor (ModuleCat.{u} K) 0).obj M) :=
    (perfectOver K).prop_of_iso
      ((singleFunctor _ 0).mapIso (Module.finBasis K M).equivFun.toModuleIso).symm
      (perfectOver_single_pi K _)
  exact (perfectOver K).prop_of_iso
    (((singleFunctors (ModuleCat.{u} K)).shiftIso (-a) a 0 (by omega)).app M)
    ((perfectOver K).le_shift (-a) _ h₀)

/-- Every cohomology space of `X` is finite-dimensional. -/
abbrev HasFiniteCohomology (X : DerivedCategory (ModuleCat.{u} K)) : Prop :=
  ∀ n : ℤ, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) n).obj X)

/-- An object concentrated in one degree with finite-dimensional cohomology is perfect. -/
theorem perfectOver_of_isGE_of_isLE_self (X : DerivedCategory (ModuleCat.{u} K)) (a : ℤ)
    [X.IsGE a] [X.IsLE a] (hX : HasFiniteCohomology K X) : perfectOver K X := by
  obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE a
  have : Module.Finite K Y := Module.Finite.equiv
    (((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} K) a).app Y).symm ≪≫
      (homologyFunctor _ a).mapIso e.symm).toLinearEquiv.symm
  exact (perfectOver K).prop_of_iso e.symm (perfectOver_single K Y a)

/-- Induction on the cohomological amplitude `d`, through the truncation triangles
`τ≤a X ⟶ X ⟶ τ≥a+1 X ⟶` of the canonical t-structure. -/
theorem perfectOver_of_isGE_of_isLE (d : ℕ) : ∀ (a : ℤ) (X : DerivedCategory (ModuleCat.{u} K)),
    X.IsGE a → X.IsLE (a + d) → HasFiniteCohomology K X → perfectOver K X := by
  induction d with
  | zero =>
    intro a X _ h hX
    have : X.IsLE a := by simpa using h
    exact perfectOver_of_isGE_of_isLE_self K X a hX
  | succ d ih =>
    intro a X _ _ hX
    let T := (TStructure.t.triangleLEGE a (a + 1) rfl).obj X
    have hT : T ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished a (a + 1) rfl X
    have : X.IsLE ((a + 1) + d) := by
      have : (a + 1) + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; infer_instance
    have h₁ : T.obj₁.IsGE a :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE a).obj X) a)
    have h₁' : T.obj₁.IsLE a :=
      inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE a).obj X) a)
    have h₃ : T.obj₃.IsGE (a + 1) :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (a + 1)).obj X) (a + 1))
    have h₃' : T.obj₃.IsLE ((a + 1) + d) :=
      inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE (a + 1)).obj X) ((a + 1) + d))
    refine (perfectOver K).ext_of_isTriangulatedClosed₂ T hT
      (perfectOver_of_isGE_of_isLE_self K T.obj₁ a fun n => ?_)
      (ih (a + 1) T.obj₃ h₃ h₃' fun n => ?_)
    · have : Module.Finite K ((homologyFunctor (ModuleCat.{u} K) n).obj T.obj₂) := hX n
      have hδ := HomologySequence.exact₁ T hT (n - 1) n (by omega)
      by_cases hn : n ≤ a
      · have : Mono ((homologyFunctor _ n).map T.mor₁) :=
          hδ.mono_g ((T.obj₃.isZero_of_isGE (a + 1) (n - 1) (by omega)).eq_of_src _ _)
        exact Module.Finite.of_injective ((homologyFunctor _ n).map T.mor₁).hom
          ((ModuleCat.mono_iff_injective _).1 this)
      · have := ModuleCat.isZero_iff_subsingleton.1 (T.obj₁.isZero_of_isLE a n (by omega))
        infer_instance
    · have : Module.Finite K ((homologyFunctor (ModuleCat.{u} K) n).obj T.obj₂) := hX n
      have hδ := HomologySequence.exact₃ T hT n (n + 1) rfl
      by_cases hn : a + 1 ≤ n
      · have : Epi ((homologyFunctor _ n).map T.mor₂) :=
          hδ.epi_f ((T.obj₁.isZero_of_isLE a (n + 1) (by omega)).eq_of_tgt _ _)
        exact Module.Finite.of_surjective ((homologyFunctor _ n).map T.mor₂).hom
          ((ModuleCat.epi_iff_surjective _).1 this)
      · have := ModuleCat.isZero_iff_subsingleton.1
          (T.obj₃.isZero_of_isGE (a + 1) n (by omega))
        infer_instance

/-- Over a field every bounded coherent complex is perfect: `D^b_coh(K) ⊆ Perf(K)`.
Catalogue: rt-def-category-singularities. -/
theorem boundedCoh_le_perfectOver : boundedCoh K ≤ perfectOver K := by
  rintro X ⟨⟨a, b, hab⟩, hfin⟩
  have : X.IsGE a := (X.isGE_iff a).2 fun i hi => hab i (Or.inl hi)
  have : X.IsLE (a + ((max a b - a).toNat : ℕ)) :=
    (X.isLE_iff _).2 fun i hi => hab i (Or.inr (by omega))
  exact perfectOver_of_isGE_of_isLE K (max a b - a).toNat a X inferInstance inferInstance hfin

/-- Test (smooth implies zero): the singularity category of a field vanishes.
Catalogue: rt-def-category-singularities. -/
theorem isZero_singularityCategory_of_field (Y : SingularityCategory K) : IsZero Y := by
  obtain ⟨X, hX, ⟨e⟩⟩ := Y.property
  exact isZero_singularityCategory_of_perfect K Y (boundedCoh_le_perfectOver K X hX) e.symm

end DerivedCategory

namespace CategoryTheory.Pretriangulated.LinearStructure

open MonoidalCategory MonoidalLeftAction

variable {𝒯 : Type*} [Category* 𝒯] [MonoidalCategory 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor 𝒯 n)] [Pretriangulated 𝒯]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] (L : LinearStructure 𝒯 C)

/-- Acting by any `t` on a zero object gives a zero object.
Catalogue: rt-def-s-linear-structure-triangulated-category. -/
theorem isZero_act_of_isZero_right (t : 𝒯) {X : C} (hX : IsZero X) :
    letI := L.action; IsZero ((actionLeft C t).obj X) :=
  letI := L.action
  letI := L.commShift.commShiftObj t
  haveI : (actionLeft C t).IsTriangulated := L.isTriangulatedLeft t
  (actionLeft C t).map_isZero hX

/-- A zero object of `𝒯` acts by zero.
Catalogue: rt-def-s-linear-structure-triangulated-category. -/
theorem isZero_act_of_isZero_left {t : 𝒯} (ht : IsZero t) (X : C) :
    letI := L.action; IsZero ((actionLeft C t).obj X) :=
  letI := L.action
  letI := L.commShift.commShiftFlipObj X
  haveI : (actionRight 𝒯 X).IsTriangulated := L.isTriangulatedRight X
  (actionRight 𝒯 X).map_isZero ht

end CategoryTheory.Pretriangulated.LinearStructure

namespace CategoryTheory.Functor

/-- Degenerate case: the identity functor is semilinear over the identity of `A`.
Catalogue: rt-def-lift-affine-groupoid-action-scheme-linear-category. -/
theorem isSemilinear_id_id {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] : (𝟭 C).IsSemilinear (RingHom.id A) :=
  fun _ _ _ _ => rfl

/-- Non-instance: the identity of `ℚ × ℚ`-modules is not semilinear over the swap of factors.
Catalogue: rt-def-lift-affine-groupoid-action-scheme-linear-category. -/
theorem not_isSemilinear_id_swap :
    ¬ (𝟭 (ModuleCat.{0} (ℚ × ℚ))).IsSemilinear
      (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom := by
  intro h
  have := congrArg (fun g => g.hom (1 : ℚ × ℚ))
    (h (X := ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) ((1, 0) : ℚ × ℚ) (𝟙 _))
  simp [RingEquiv.coe_prodComm] at this
  have h' : ((1, 0) : ℚ × ℚ) = (0, 1) * 1 := this
  simp at h'

end CategoryTheory.Functor

namespace CategoryTheory.Linear.GroupActionLift

variable {Γ : Type*} [Group Γ] {A : Type*} [CommRing A] [MulSemiringAction Γ A]
  {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear A C]

/-- The unit `T_1` of a lift is `A`-linear.
Catalogue: rt-def-lift-affine-groupoid-action-scheme-linear-category. -/
theorem isSemilinear_one (L : GroupActionLift Γ A C) :
    letI := L.shift
    (shiftFunctor C (Additive.ofMul (MulOpposite.op (1 : Γ)))).IsSemilinear (RingHom.id A) :=
  letI := L.shift
  fun _ _ a f => (L.semilinear 1 a f).trans (by
    rw [show MulSemiringAction.toRingHom Γ A 1 a = a from one_smul Γ a]
    rfl)

/-- Non-instance: for the tautological action of `Aut(ℚ × ℚ)`, no lift to `ℚ × ℚ`-modules has
an `A`-linear (untwisted) functor for the swap.
Catalogue: rt-def-lift-affine-groupoid-action-scheme-linear-category. -/
theorem not_linear_swap
    (L : GroupActionLift (RingAut (ℚ × ℚ)) (ℚ × ℚ) (ModuleCat.{0} (ℚ × ℚ))) :
    letI := L.shift
    ¬ (shiftFunctor (ModuleCat.{0} (ℚ × ℚ))
      (Additive.ofMul (MulOpposite.op (RingEquiv.prodComm : RingAut (ℚ × ℚ))))).IsSemilinear
        (RingHom.id (ℚ × ℚ)) :=
  letI := L.shift
  by
  intro h
  set F := shiftFunctor (ModuleCat.{0} (ℚ × ℚ))
    (Additive.ofMul (MulOpposite.op (RingEquiv.prodComm : RingAut (ℚ × ℚ))))
  let X := ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)
  have hσ : MulSemiringAction.toRingHom (RingAut (ℚ × ℚ)) (ℚ × ℚ) RingEquiv.prodComm (1, 0) =
      ((0, 1) : ℚ × ℚ) := rfl
  have e : ((0, 1) : ℚ × ℚ) • 𝟙 (F.obj X) = ((1, 0) : ℚ × ℚ) • 𝟙 (F.obj X) := by
    have h₁ := L.semilinear (RingEquiv.prodComm : RingAut (ℚ × ℚ)) ((1, 0) : ℚ × ℚ) (𝟙 X)
    have h₂ := h ((1, 0) : ℚ × ℚ) (𝟙 X)
    rw [hσ, F.map_id] at h₁
    rw [F.map_id, RingHom.id_apply] at h₂
    exact h₁.symm.trans h₂
  have u : ((-1, 1) : ℚ × ℚ) • 𝟙 (F.obj X) = 0 := by
    rw [show ((-1, 1) : ℚ × ℚ) = (0, 1) - (1, 0) by ext <;> norm_num, sub_smul, e, sub_self]
  have hid : 𝟙 (F.obj X) = 0 := by
    rw [← one_smul (ℚ × ℚ) (𝟙 (F.obj X)),
      show (1 : ℚ × ℚ) = (-1, 1) * (-1, 1) by ext <;> norm_num, mul_smul, u, smul_zero]
  have hzero : F.map (0 : X ⟶ X) = 0 := by
    have h₀ := h (0 : ℚ × ℚ) (𝟙 X)
    rwa [zero_smul, RingHom.id_apply, zero_smul] at h₀
  have h1 : 𝟙 X = (0 : X ⟶ X) := F.map_injective (by rw [F.map_id, hid, hzero])
  have := congrArg (fun g => g.hom (1 : ℚ × ℚ)) h1
  simp [X] at this

end CategoryTheory.Linear.GroupActionLift

namespace CategoryTheory.Pretriangulated.EvenGradedAction

variable {T : Type*} [Category* T] [Preadditive T] [HasShift T ℤ]
  {A : Type*} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜] (ρ : EvenGradedAction T 𝒜)

/-- Degenerate case: every object is `1`-local (`η_1` is the identity).
Catalogue: rt-con-support-triangulated-category. -/
theorem isLocal_one (X : T) : ρ.IsLocal (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) X := by
  dsimp only [IsLocal]
  rw [ρ.act_one]
  exact Iso.isIso_hom ((shiftFunctorZero' T (2 * (0 : ℕ) : ℤ) (by simp)).app X).symm

/-- Only zero objects are `0`-local (`η_0 = 0`).
Catalogue: rt-con-support-triangulated-category. -/
theorem isZero_of_isLocal_zero {n : ℕ} {X : T} (hX : ρ.IsLocal (0 : 𝒜 n) X) : IsZero X := by
  have h0 : ρ.act n 0 = 0 := by simpa using ρ.act_add n 0 0
  have : IsIso (0 : X ⟶ (shiftFunctor T (2 * n : ℤ)).obj X) := by
    have h := hX
    dsimp only [IsLocal] at h
    rwa [h0, NatTrans.app_zero] at h
  exact IsZero.of_mono_zero X ((shiftFunctor T (2 * n : ℤ)).obj X)

/-- `T_{Y_1} = 0`: an object supported on the empty zero set of `1` is zero.
Catalogue: rt-con-support-triangulated-category. -/
theorem isZero_of_torsion_one {X : T} (hX : ρ.torsion (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) X) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (hX (𝟙 X) (ρ.isLocal_one X))

/-- `T_{Y_0} = T`: every object is supported on the zero set of `0`, i.e. on `Spec A`.
Catalogue: rt-con-support-triangulated-category. -/
theorem torsion_zero {n : ℕ} (X : T) : ρ.torsion (0 : 𝒜 n) X :=
  fun _ f hY => (ρ.isZero_of_isLocal_zero hY).eq_of_tgt f 0

/-- `T_∅ = 0`.
Catalogue: rt-con-support-triangulated-category. -/
theorem isZero_of_supportedOn_empty {X : T} (hX : ρ.supportedOn ∅ X) : IsZero X :=
  ρ.isZero_of_torsion_one (hX 0 _ (Set.empty_subset _))

/-- `T_Y` grows with `Y`.
Catalogue: rt-con-support-triangulated-category. -/
theorem supportedOn_mono {Y Y' : Set (PrimeSpectrum A)} (h : Y ⊆ Y') :
    ρ.supportedOn Y ≤ ρ.supportedOn Y' :=
  fun _ hX n a ha => hX n a (h.trans ha)

/-- `T_{Spec(A) - ∅} = T`.
Catalogue: rt-con-support-triangulated-category. -/
theorem supportedOff_empty (X : T) : ρ.supportedOff ∅ X :=
  fun _ f hY => (ρ.isZero_of_supportedOn_empty hY).eq_of_src f 0

/-- `T_{Spec(A) - Y}` shrinks as `Y` grows.
Catalogue: rt-con-support-triangulated-category. -/
theorem supportedOff_anti {Y Y' : Set (PrimeSpectrum A)} (h : Y ⊆ Y') :
    ρ.supportedOff Y' ≤ ρ.supportedOff Y :=
  fun _ hX _ f hZ => hX f (ρ.supportedOn_mono h _ hZ)

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace CategoryTheory.Pretriangulated.EvenGradedAction

/-- The trivial grading of `ℤ`: everything sits in degree `0`. -/
def intGrading : ℕ → AddSubgroup ℤ
  | 0 => ⊤
  | _ + 1 => ⊥

theorem eq_zero_of_mem_intGrading_succ {n : ℕ} {a : ℤ} (ha : a ∈ intGrading (n + 1)) : a = 0 :=
  (AddSubgroup.mem_bot).1 ha

instance : SetLike.GradedMonoid intGrading where
  one_mem := AddSubgroup.mem_top _
  mul_mem := by
    rintro (_ | i) (_ | j) a b ha hb
    · exact AddSubgroup.mem_top _
    · rw [eq_zero_of_mem_intGrading_succ hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_intGrading_succ ha, zero_mul]; exact zero_mem _
    · rw [eq_zero_of_mem_intGrading_succ ha, zero_mul]; exact zero_mem _

instance : GradedRing intGrading where
  decompose' a := DirectSum.of (fun i => intGrading i) 0 ⟨a, AddSubgroup.mem_top a⟩
  left_inv a := by simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => exact map_zero (DirectSum.of (fun i => intGrading i) 0)
    | of i y =>
      rcases i with _ | i
      · simp
      · obtain ⟨y, hy⟩ := y
        obtain rfl := eq_zero_of_mem_intGrading_succ hy
        simp only [show (⟨0, hy⟩ : intGrading (i + 1)) = 0 from rfl, map_zero]
        exact map_zero (DirectSum.of (fun i => intGrading i) 0)
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      dsimp only
      rw [← map_add]
      congr 1
      ext
      simp

variable (T : Type*) [Category* T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor T n)]

/-- `η_a = a • id` for `a ∈ ℤ` in degree `0`; nothing in positive degree. -/
noncomputable def intAct : (n : ℕ) → intGrading n → (𝟭 T ⟶ shiftFunctor T (2 * n : ℤ))
  | 0, a => (a : ℤ) • (shiftFunctorZero' T (2 * ((0 : ℕ) : ℤ)) (by simp)).inv
  | _ + 1, _ => 0

omit [Preadditive T] [∀ n : ℤ, Functor.Additive (shiftFunctor T n)] in
theorem shiftFunctorZero'_inv_comp (z : ℤ) (hz : z = 0) (X : T) :
    (shiftFunctorZero' T z hz).inv.app X ≫ (shiftFunctorZero' T z hz).inv.app (X⟦z⟧) ≫
      (shiftFunctorAdd' T z z z (by simp [hz])).inv.app X =
        (shiftFunctorZero' T z hz).inv.app X := by
  subst hz
  have h := (shiftFunctorZero T ℤ).inv.naturality ((shiftFunctorZero T ℤ).hom.app X)
  dsimp at h
  simp [shiftFunctorZero', shiftFunctorAdd'_zero_add_inv_app, ← h]

omit [Preadditive T] [∀ n : ℤ, Functor.Additive (shiftFunctor T n)] in
theorem shiftFunctorZero'_inv_shift (z : ℤ) (hz : z = 0) (X : T) :
    (shiftFunctorZero' T z hz).inv.app (X⟦(1 : ℤ)⟧) =
      ((shiftFunctorZero' T z hz).inv.app X)⟦(1 : ℤ)⟧' ≫ (shiftFunctorComm T z 1).hom.app X := by
  subst hz
  simp only [shiftFunctorZero', Iso.trans_inv, eqToIso_refl, Iso.refl_inv, Category.comp_id]
  rw [shiftFunctorZero_inv_app_shift, ← shiftFunctorComm_symm T 1 0, Iso.symm_hom]

/-- The action of `ℤ`, placed in degree `0`, on `T` by integer multiples of the identity. -/
noncomputable def intAction : EvenGradedAction T intGrading where
  act := intAct T
  act_add := by
    rintro (_ | n) a b
    · exact add_smul _ _ _
    · exact (add_zero 0).symm
  act_one := one_smul _ _
  act_mul := by
    rintro (_ | m) (_ | n) a b
    · ext X
      simp only [intAct, NatTrans.comp_app, NatTrans.app_zsmul, Functor.whiskerLeft_app,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      rw [smul_smul, mul_comm (b : ℤ) (a : ℤ)]
      congr 1
      exact (shiftFunctorZero'_inv_comp T _ _ X).symm
    all_goals
      ext X
      simp [intAct]
  act_shift := by
    rintro (_ | n) a X
    · simp only [intAct, NatTrans.app_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp]
      rw [shiftFunctorZero'_inv_shift]
    · simp [intAct]

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace CategoryTheory.Pretriangulated.EvenGradedAction

/-- Degenerate witness: `ℤ`, concentrated in degree `0`, acting on the homotopy category of
complexes of abelian groups by integer multiples of the identity (no operator of positive degree).
Catalogue: rt-con-support-triangulated-category. -/
noncomputable def intOnK :
    EvenGradedAction (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) intGrading :=
  intAction _

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace CategoryTheory.Pretriangulated.LinearStructure

open MonoidalCategory MonoidalLeftAction

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor 𝒯 n)] [Pretriangulated 𝒯] (h : ∀ X : 𝒯, IsZero X)
include h

/-- The monoidal structure on a category all of whose objects are zero. -/
@[instance_reducible]
noncomputable def zeroMonoidal : MonoidalCategory 𝒯 where
  tensorObj _ _ := 0
  whiskerLeft _ _ _ _ := 0
  whiskerRight _ _ := 0
  tensorHom _ _ := 0
  tensorUnit := 0
  associator _ _ _ := Iso.refl 0
  leftUnitor X := (h X).isoZero.symm
  rightUnitor X := (h X).isoZero.symm
  tensorHom_def _ _ := (h _).eq_of_tgt _ _
  id_tensorHom_id _ _ := (h _).eq_of_tgt _ _
  tensorHom_comp_tensorHom _ _ _ _ := (h _).eq_of_tgt _ _
  whiskerLeft_id _ _ := (h _).eq_of_tgt _ _
  id_whiskerRight _ _ := (h _).eq_of_tgt _ _
  associator_naturality _ _ _ := (h _).eq_of_tgt _ _
  leftUnitor_naturality _ := (h _).eq_of_tgt _ _
  rightUnitor_naturality _ := (h _).eq_of_tgt _ _
  pentagon _ _ _ _ := (h _).eq_of_tgt _ _
  triangle _ _ := (h _).eq_of_tgt _ _

/-- Every endofunctor of a category of zero objects commutes with shifts. -/
@[instance_reducible]
noncomputable def commShiftOfIsZero (F : 𝒯 ⥤ 𝒯) : F.CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents (fun _ => (h _).iso (h _)) (fun _ => (h _).eq_of_tgt _ _)
  commShiftIso_zero := by ext; exact (h _).eq_of_tgt _ _
  commShiftIso_add _ _ := by ext; exact (h _).eq_of_tgt _ _

/-- Every bifunctor on a category of zero objects commutes with shifts in both variables. -/
@[instance_reducible]
noncomputable def commShift₂OfIsZero (G : 𝒯 ⥤ 𝒯 ⥤ 𝒯) : G.CommShift₂Int where
  commShiftObj _ := commShiftOfIsZero h _
  commShift_map {X₁ Y₁} _ :=
    letI := commShiftOfIsZero h (G.obj X₁); letI := commShiftOfIsZero h (G.obj Y₁)
    ⟨fun _ => by ext; exact (h _).eq_of_tgt _ _⟩
  commShiftFlipObj _ := commShiftOfIsZero h _
  commShift_flip_map {X₂ Y₂} _ :=
    letI := commShiftOfIsZero h (G.flip.obj X₂); letI := commShiftOfIsZero h (G.flip.obj Y₂)
    ⟨fun _ => by ext; exact (h _).eq_of_tgt _ _⟩
  comm _ _ _ _ := (h _).eq_of_tgt _ _

/-- Every triangle in a pretriangulated category of zero objects is distinguished. -/
theorem distinguished_of_isZero (T : Triangle 𝒯) : T ∈ distTriang 𝒯 :=
  isomorphic_distinguished _ (contractible_distinguished (0 : 𝒯)) _
    (Triangle.isoMk _ _ ((h _).iso (h _)) ((h _).iso (h _)) ((h _).iso (h _))
      ((h _).eq_of_tgt _ _) ((h _).eq_of_tgt _ _) ((h _).eq_of_tgt _ _))

/-- Every shift-commuting endofunctor of a category of zero objects is triangulated. -/
theorem isTriangulated_of_isZero (F : 𝒯 ⥤ 𝒯) (c : F.CommShift ℤ) :
    letI := c; F.IsTriangulated :=
  letI := c; ⟨fun _ _ => distinguished_of_isZero h _⟩

omit h

/-- Every object of the homotopy category of complexes of modules over the zero ring is zero. -/
theorem isZero_homotopyCategory_punit
    (X : HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ)) : IsZero X := by
  have hK : IsZero X.as := (IsZero.iff_id_eq_zero _).2 (by
    ext i x
    exact (Module.subsingleton PUnit.{1} (X.as.X i)).elim _ _)
  exact (HomotopyCategory.quotient _ _).map_isZero hK

/-- The degenerate monoidal structure on `K(0-Mod)`, all of whose objects are zero. -/
@[instance_reducible]
noncomputable def homotopyPUnitMonoidal :
    MonoidalCategory (HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ)) :=
  zeroMonoidal isZero_homotopyCategory_punit

attribute [local instance] homotopyPUnitMonoidal

/-- Degenerate witness: the zero category `K(0-Mod)` (homotopy category of modules over the zero
ring), with its unique monoidal structure, acting on itself.
Catalogue: rt-def-s-linear-structure-triangulated-category. -/
noncomputable def zeroSelf :
    LinearStructure (HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ))
      (HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ)) where
  action := selfLeftAction _
  commShift := commShift₂OfIsZero isZero_homotopyCategory_punit _
  isTriangulatedLeft _ := isTriangulated_of_isZero isZero_homotopyCategory_punit _ _
  isTriangulatedRight _ := isTriangulated_of_isZero isZero_homotopyCategory_punit _ _

end CategoryTheory.Pretriangulated.LinearStructure

namespace CategoryTheory.Linear.GroupActionLift

variable (Γ : Type*) [Group Γ] (A : Type u) [CommRing A] [MulSemiringAction Γ A]

/-- The ring automorphism `a ↦ γ⁻¹ • a` attached to `i = γ` (pull-back of functions along `γ`). -/
def restrictionTwist (i : Additive Γᵐᵒᵖ) : A →+* A :=
  MulSemiringAction.toRingHom Γ A (i.toMul.unop)⁻¹

/-- The twist of `0` is the identity. -/
theorem restrictionTwist_zero : restrictionTwist Γ A 0 = RingHom.id A := by
  ext a; simp [restrictionTwist]

/-- The twist is multiplicative: `T_{γδ} = T_γ ∘ T_δ` on the level of rings. -/
theorem restrictionTwist_add (i j : Additive Γᵐᵒᵖ) :
    restrictionTwist Γ A (i + j) = (restrictionTwist Γ A i).comp (restrictionTwist Γ A j) := by
  ext a; simp [restrictionTwist, mul_smul]

/-- Transport along an equality of twists is the identity on elements. -/
theorem eqToHom_restrictScalars_apply {i j : Additive Γᵐᵒᵖ} (h : i = j) (X : ModuleCat.{w} A)
    (h' : (ModuleCat.restrictScalars (restrictionTwist Γ A i)).obj X =
      (ModuleCat.restrictScalars (restrictionTwist Γ A j)).obj X) (x : X) :
    (eqToHom h').hom x = x := by
  subst h; rfl

/-- The coherent family `γ ↦ γ_*` of restriction-of-scalars functors on `A`-modules. -/
noncomputable def restrictionShiftCore : ShiftMkCore (ModuleCat.{w} A) (Additive Γᵐᵒᵖ) where
  F i := ModuleCat.restrictScalars (restrictionTwist Γ A i)
  zero := ModuleCat.restrictScalarsId' _ (restrictionTwist_zero Γ A)
  add i j := ModuleCat.restrictScalarsComp' (restrictionTwist Γ A j) (restrictionTwist Γ A i) _
    (restrictionTwist_add Γ A i j)
  assoc_hom_app i j k X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (add_assoc i j k)]
    rfl
  zero_add_hom_app i X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.restrictScalarsId'_inv_app,
      ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (zero_add i)]
    rfl
  add_zero_hom_app i X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.restrictScalarsId'_inv_app,
      ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (add_zero i)]
    rfl

/-- The canonical lift to `QCoh(Spec A) = A-Mod` of an action of `Γ` on `Spec A`: `T_γ = γ_*`,
restriction of scalars along `a ↦ γ⁻¹ • a`, which is semilinear over `a ↦ γ • a`. -/
noncomputable def restrictionLift : Linear.GroupActionLift Γ A (ModuleCat.{w} A) where
  shift := hasShiftMk _ _ (restrictionShiftCore Γ A)
  semilinear γ X Y a f := by
    ext x
    change (a • f).hom x = ((MulSemiringAction.toRingHom Γ A γ⁻¹)
      (MulSemiringAction.toRingHom Γ A γ a)) • f.hom x
    simp [← mul_smul]
    rfl

/-- Example: the lift of the tautological action of `Aut(ℚ × ℚ)` on `Spec(ℚ × ℚ)` (two
points, swapped by the non-trivial automorphism) to `QCoh(Spec(ℚ × ℚ)) = (ℚ × ℚ)-Mod`:
`T_σ = σ_*`. By `not_linear_swap`, `T_swap` is genuinely twisted.
Catalogue: rt-def-lift-affine-groupoid-action-scheme-linear-category. -/
noncomputable def ratProdLift :
    Linear.GroupActionLift (RingAut (ℚ × ℚ)) (ℚ × ℚ) (ModuleCat.{0} (ℚ × ℚ)) :=
  restrictionLift _ _

end CategoryTheory.Linear.GroupActionLift

