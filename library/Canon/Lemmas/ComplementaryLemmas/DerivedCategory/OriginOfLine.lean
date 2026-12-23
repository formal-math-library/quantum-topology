import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.KProjectiveResolution
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The origin of a line

The inclusion `i` of the origin in the affine line over `ℚ`, on derived categories of modules: `i_*`
is restriction of scalars along `ℚ[X] → ℚ`, with right adjoint `i^!`. As `Ext¹(ℚ, ℚ)` is not zero
over `ℚ[X]`, the functor `i_*` is not full, and neither `i^! i_*` nor `i^* i_*` is the identity. It
has no functor adjoint to it on both sides.
-/

noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w w' v v' u u'

namespace ComplementaryLemmas

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]

/-- A projective object has no nonzero map to a shifted object in the derived category. -/
theorem eq_zero_of_projective_shift {P Y : A} [Projective P]
    (φ : (singleFunctor A 0).obj P ⟶ ((singleFunctor A 0).obj Y)⟦(1 : ℤ)⟧) : φ = 0 := by
  rw [← cancel_mono (((singleFunctors A).shiftIso 1 (-1) 0 (by lia)).hom.app _), zero_comp]
  exact from_singleFunctor_obj_eq_zero_of_projective
    (L := (CochainComplex.singleFunctor A (-1)).obj Y) (n := -1) _ (by lia)

/-- An extension with class zero is split. -/
theorem isSplitEpi_of_singleδ_eq_zero {S : ShortComplex B} (hS : S.ShortExact)
    (h : hS.singleδ = 0) : IsSplitEpi S.g := by
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished
    (𝟙 ((singleFunctor B 0).obj S.X₃)) ((Category.id_comp _).trans h)
  obtain ⟨t, ht⟩ := (singleFunctor B 0).map_surjective s
  exact ⟨⟨t, (singleFunctor B 0).map_injective (((singleFunctor B 0).map_comp t S.g).trans
    ((congrArg (· ≫ _) ht).trans (hs.symm.trans ((singleFunctor B 0).map_id _).symm)))⟩⟩

variable {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor carries the class of a non-split extension of images to a nonzero map. -/
theorem exists_map_ne_zero {P Y : A} {M : B} {f : F.obj Y ⟶ M} {g : M ⟶ F.obj P} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hg : ¬ IsSplitEpi g) :
    ∃ φ : F.mapDerivedCategory.obj ((singleFunctor A 0).obj P) ⟶
      F.mapDerivedCategory.obj (((singleFunctor A 0).obj Y)⟦(1 : ℤ)⟧), φ ≠ 0 := by
  let e (X : A) := (F.mapDerivedCategorySingleFunctor 0).app X
  refine ⟨(e P).hom ≫ hS.singleδ ≫ (shiftFunctor _ (1 : ℤ)).map (e Y).inv ≫
    (F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app _, fun h =>
      hg (isSplitEpi_of_singleδ_eq_zero hS ?_)⟩
  rw [← cancel_epi (e P).hom, ← cancel_mono ((shiftFunctor _ (1 : ℤ)).map (e Y).inv ≫
    (F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app _), Category.assoc, h, comp_zero, zero_comp]

/-- An exact functor is left exact for the t-structures. -/
theorem isGE_mapDerivedCategory_obj (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (X : DerivedCategory A) (n : ℤ) [X.IsGE n] :
    (F.mapDerivedCategory.obj X).IsGE n := by
  obtain ⟨K, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE X n
  exact ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩

section Adjoint

variable {G : DerivedCategory B ⥤ DerivedCategory A} (a : G ⊣ F.mapDerivedCategory)

include a

/-- A left adjoint of an exact functor is right exact. -/
theorem isLE_obj_of_adjunction (X : DerivedCategory B) (n : ℤ) [X.IsLE n] : (G.obj X).IsLE n :=
  (TStructure.t.isLE_iff_orthogonal n (n + 1) rfl _).2 fun Z φ _ => (a.homEquiv _ _).injective (by
    have := isGE_mapDerivedCategory_obj F Z (n + 1)
    rw [TStructure.t.zero (a.homEquiv _ _ φ) n (n + 1) (by lia), a.homEquiv_unit,
      Functor.map_zero, comp_zero])

variable {P Y : A} {φ : F.mapDerivedCategory.obj ((singleFunctor A 0).obj P) ⟶
  F.mapDerivedCategory.obj (((singleFunctor A 0).obj Y)⟦(1 : ℤ)⟧)}

/-- An exact functor with its left adjoint on the right gives no new maps from a projective object
to shifts. -/
theorem eq_zero_of_adjunctions [Projective P] (b : F.mapDerivedCategory ⊣ G) : φ = 0 := by
  let N := ((singleFunctor A 0).obj Y)⟦(1 : ℤ)⟧
  have : N.IsLE (-1) := TStructure.t.isLE_shift _ 0 1 (-1) (by lia)
  have := Adjunction.isLE_mapDerivedCategory_obj (F := F) N (-1)
  have := isLE_obj_of_adjunction a (F.mapDerivedCategory.obj N) (-1)
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE (G.obj (F.mapDerivedCategory.obj N)) (-1)
  have h : b.homEquiv _ _ φ = 0 := by
    rw [← cancel_mono e.hom, zero_comp]
    exact from_singleFunctor_obj_eq_zero_of_projective (L := L) (n := -1) _ (by lia)
  rw [← (b.homEquiv _ _).symm_apply_apply φ, h, b.homEquiv_counit, Functor.map_zero, zero_comp]

/-- An exact functor with an exact left adjoint gives no new maps to shifts. -/
theorem eq_zero_of_isGE (hA : ∀ V : A, Projective V)
    [(G.obj (F.mapDerivedCategory.obj ((singleFunctor A 0).obj P))).IsGE 0] : φ = 0 := by
  have := Adjunction.isLE_mapDerivedCategory_obj (F := F) ((singleFunctor A 0).obj P) 0
  have := isLE_obj_of_adjunction a (F.mapDerivedCategory.obj ((singleFunctor A 0).obj P)) 0
  obtain ⟨V, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (G.obj (F.mapDerivedCategory.obj ((singleFunctor A 0).obj P))) 0
  have h : (a.homEquiv _ _).symm φ = 0 := by
    have := hA V
    rw [← cancel_epi e.inv, comp_zero]
    exact eq_zero_of_projective_shift _
  rw [← (a.homEquiv _ _).apply_symm_apply φ, h, a.homEquiv_unit, Functor.map_zero, comp_zero]

end Adjoint

namespace OriginOfLine

open Polynomial

/-- The inclusion of the origin in the affine line over `ℚ`, on functions: `p ↦ p(0)`. -/
abbrev toPoint : ℚ[X] →+* ℚ := evalRingHom 0

/-- The functions on the first order neighbourhood of the origin: `p ↦ p(0) + p'(0) ε`. -/
abbrev toNeighbourhood : ℚ[X] →+* DualNumber ℚ := (aeval DualNumber.eps : ℚ[X] →ₐ[ℚ] _).toRingHom

theorem fst_toNeighbourhood (p : ℚ[X]) : (toNeighbourhood p).fst = toPoint p := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (aeval DualNumber.eps) = aeval (0 : ℚ) := by
    ext
    simp
  exact (DFunLike.congr_fun h p).trans (by rw [coe_aeval_eq_eval]; rfl)

/-- The module `ℚ` over `ℚ[X]`, at the origin. -/
abbrev pointModule : ModuleCat.{0} ℚ[X] := (ModuleCat.restrictScalars toPoint).obj (.of ℚ ℚ)

/-- The module `ℚ[ε]` over `ℚ[X]`, with `X` acting by `ε`. -/
abbrev neighbourhoodModule : ModuleCat.{0} ℚ[X] :=
  (ModuleCat.restrictScalars toNeighbourhood).obj (.of (DualNumber ℚ) (DualNumber ℚ))

/-- `ℚ → ℚ[ε]`, `a ↦ a ε`, over `ℚ[X]`. -/
def inr : pointModule ⟶ neighbourhoodModule :=
  ModuleCat.ofHom (X := (pointModule : Type)) (Y := (neighbourhoodModule : Type))
    { toFun := fun a : ℚ => (TrivSqZeroExt.inr a : DualNumber ℚ)
      map_add' := fun a b => TrivSqZeroExt.inr_add ℚ (a : ℚ) (b : ℚ)
      map_smul' := fun p (a : ℚ) => by
        change (TrivSqZeroExt.inr (toPoint p * a) : DualNumber ℚ) =
          toNeighbourhood p * TrivSqZeroExt.inr a
        rw [← fst_toNeighbourhood]
        ext <;> simp [mul_comm] }

/-- `ℚ[ε] → ℚ`, `a + b ε ↦ a`, over `ℚ[X]`. -/
def fst : neighbourhoodModule ⟶ pointModule :=
  ModuleCat.ofHom (X := (neighbourhoodModule : Type)) (Y := (pointModule : Type))
    { toFun := fun a : DualNumber ℚ => a.fst
      map_add' := fun a b => TrivSqZeroExt.fst_add (a : DualNumber ℚ) (b : DualNumber ℚ)
      map_smul' := fun p (a : DualNumber ℚ) => by
        change (toNeighbourhood p * a).fst = toPoint p * a.fst
        rw [← fst_toNeighbourhood, TrivSqZeroExt.fst_mul] }

theorem inr_fst : inr ≫ fst = 0 := by
  ext a
  exact TrivSqZeroExt.fst_inr ℚ (a : ℚ)

/-- The extension `0 → ℚ → ℚ[ε] → ℚ → 0` of modules over `ℚ[X]`. -/
theorem shortExact : (ShortComplex.mk inr fst inr_fst).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (a : DualNumber ℚ) ha
    exact ⟨(a.snd : ℚ), TrivSqZeroExt.ext ((TrivSqZeroExt.fst_inr ℚ _).trans
      (show a.fst = 0 from ha).symm) (TrivSqZeroExt.snd_inr ℚ _)⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 fun (a : ℚ) (b : ℚ) h =>
    TrivSqZeroExt.inr_injective (R := ℚ) h
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun (a : ℚ) =>
    ⟨(TrivSqZeroExt.inl a : DualNumber ℚ), TrivSqZeroExt.fst_inl ℚ a⟩

/-- The extension does not split: `X` acts on `ℚ[ε]` by `ε`, and on `ℚ` by zero. -/
theorem not_isSplitEpi : ¬ IsSplitEpi fst := fun ⟨⟨s, hs⟩⟩ => by
  have h1 : (show DualNumber ℚ from s.hom (1 : ℚ)).fst = 1 :=
    congrArg (fun t : pointModule ⟶ pointModule => (t.hom (1 : ℚ) : ℚ)) hs
  have h2 : (show DualNumber ℚ from s.hom (toPoint X * (1 : ℚ) : ℚ)) =
      toNeighbourhood X * (show DualNumber ℚ from s.hom (1 : ℚ)) :=
    s.hom.map_smul (X : ℚ[X]) (1 : ℚ)
  have h3 : (toPoint X * (1 : ℚ) : ℚ) = 0 := by simp
  rw [h3] at h2
  have h4 : (show DualNumber ℚ from s.hom (0 : ℚ)) = 0 := s.hom.map_zero
  rw [h4] at h2
  have h5 := congrArg TrivSqZeroExt.snd h2
  have h6 : toNeighbourhood X = DualNumber.eps := aeval_X _
  rw [h6, TrivSqZeroExt.snd_mul, h1] at h5
  simp at h5

attribute [local instance] HasDerivedCategory.standard

theorem exists_isKInjective (R : Type) [Ring R] (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ∃ (I : CochainComplex (ModuleCat.{0} R) ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f := by
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{0} (ModuleCat.{0} R)
  exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

theorem isLeftAdjoint_Qh_moduleCat (R : Type) [Ring R] :
    (Qh (C := ModuleCat.{0} R)).IsLeftAdjoint :=
  isLeftAdjoint_Qh (exists_isKInjective R)

/-- `i_* : D(ℚ) → D(ℚ[X])`, restriction of scalars. -/
def push : DerivedCategory (ModuleCat.{0} ℚ) ⥤ DerivedCategory (ModuleCat.{0} ℚ[X]) :=
  (ModuleCat.restrictScalars toPoint).mapDerivedCategory

instance additive_coextendScalars_toPoint : (ModuleCat.coextendScalars toPoint).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj toPoint).right_adjoint_additive

/-- `i^! : D(ℚ[X]) → D(ℚ)`, the derived functor of `M ↦ Hom(ℚ, M)`. -/
def shriek : DerivedCategory (ModuleCat.{0} ℚ[X]) ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
  have := isLeftAdjoint_Qh_moduleCat ℚ[X]
  kInjectiveDerived (ModuleCat.coextendScalars toPoint)

/-- `i_* ⊣ i^!`. -/
def pushAdjunction : push ⊣ shriek :=
  have := isLeftAdjoint_Qh_moduleCat ℚ[X]
  (ModuleCat.restrictCoextendScalarsAdj toPoint).mapDerivedCategory

/-- `i_*` has a left adjoint `i^*`, the derived tensor product. -/
theorem isRightAdjoint_push : push.IsRightAdjoint := by
  have := isLeftAdjoint_Qh_moduleCat ℚ
  have : (Qh (C := ModuleCat.{0} ℚ[X])).IsRightAdjoint :=
    isRightAdjoint_Qh CochainComplex.exists_isKProjective_quasiIso
  have : (ModuleCat.extendScalars toPoint).Additive :=
    (ModuleCat.extendRestrictScalarsAdj toPoint).left_adjoint_additive
  exact ((ModuleCat.extendRestrictScalarsAdj toPoint).kDerived.ofNatIsoRight
    (kInjectiveDerivedIsoOfExact _ (exists_isKInjective ℚ)).symm).isRightAdjoint

theorem projective_moduleCat_rat (V : ModuleCat.{0} ℚ) : Projective V :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ V)

/-- `Ext¹(ℚ, ℚ)` is not zero over `ℚ[X]`. -/
theorem exists_map_push_ne_zero : ∃ φ : push.obj ((singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) ⟶
    push.obj (((singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ))⟦(1 : ℤ)⟧), φ ≠ 0 :=
  exists_map_ne_zero (F := ModuleCat.restrictScalars toPoint) shortExact not_isSplitEpi

/-- `i_*` is not full: `Ext¹(ℚ, ℚ)` is zero over `ℚ`, but not over `ℚ[X]`. -/
theorem not_full_push : ¬ push.Full := fun _ => by
  obtain ⟨φ, hφ⟩ := exists_map_push_ne_zero
  have := projective_moduleCat_rat
  exact hφ (by rw [← push.map_preimage φ, eq_zero_of_projective_shift (push.preimage φ),
    Functor.map_zero])

variable {G : DerivedCategory (ModuleCat.{0} ℚ[X]) ⥤ DerivedCategory (ModuleCat.{0} ℚ)}
  (a : G ⊣ push)

include a

/-- No functor is adjoint to `i_*` on both sides. -/
theorem isEmpty_push_adjunction : IsEmpty (push ⊣ G) := ⟨fun b => by
  obtain ⟨φ, hφ⟩ := exists_map_push_ne_zero
  have := projective_moduleCat_rat
  exact hφ (eq_zero_of_adjunctions a b)⟩

/-- The origin is not flat over the line: `i^*` is not exact. -/
theorem not_isGE_obj_push :
    ¬ (G.obj (push.obj ((singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)))).IsGE 0 := fun h => by
  obtain ⟨φ, hφ⟩ := exists_map_push_ne_zero
  exact hφ (@eq_zero_of_isGE _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ projective_moduleCat_rat h)

end OriginOfLine

end ComplementaryLemmas
