/-
Tests for symmetric monoidal functors on admissible decorated cobordisms.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.DGGPR.CobordismOperations.Sanity
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.VanishingPeriod
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.Lemmas.Supplements.DGGPR.TotalColour
import Canon.Lemmas.Supplements.DGGPR.TwistedUnit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for symmetric monoidal functors on admissible decorated cobordisms

* The constant functor at the unit is an example, for every category of colours.
* A constant value other than the identity fails on the identity cylinder of the empty surface.
* The indicator of the weight `0` fails on the gluing of the empty cobordisms of weights `1`, `-1`.
* A unit isomorphism other than the identity fails the unit conditions.
* The parity of the weight fails on a gluing along the torus, where the Maslov index is odd.
* Products twisted by a sign of the Lagrangian subspaces fail naturality.
* On surfaces coloured by an abelian group, products twisted by a function of the two total colours
  give a functor exactly when the function is a normalised symmetric 2-cocycle.
* A functor is determined on diffeomorphism classes and multiplicative on the empty cobordisms.
* The notion is that of a symmetric monoidal functor on the category of admissible decorated
  cobordisms: a braided monoidal functor on it gives such data, and such data come from one.
-/

noncomputable section

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2
open DGGPR.DecoratedCobordism

namespace DGGPR.CobordismFunctorTest

/-- The constant functor at the unit is a symmetric monoidal functor. -/
theorem isAdmissibleTQFT_const {V : Type} [Category.{0} V] [MonoidalCategory V]
    [SymmetricCategory V] :
    IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ V) (fun _ _ => 𝟙 (𝟙_ V))
      (fun _ _ => λ_ (𝟙_ V)) (Iso.refl (𝟙_ V)) where
  map_congr _ _ _ _ _ := rfl
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ _ _ := (Category.comp_id _).symm
  μ_natural _ _ _ _ _ _ _ := by simp
  associativity _ _ _ _ _ _ := by simp [unitors_equal]
  left_unitality _ _ _ _ := by simp
  right_unitality _ _ _ _ := by simp [unitors_equal]
  braided _ _ _ _ _ := by
    rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

/-- The empty cobordism of weight `0` is the identity cylinder of the empty surface. -/
theorem isMappingCylinder_empty :
    (empty (C := WeightModuleB 2) 0).IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty :
        DecoratedSurface (WeightModuleB 2)).surface.carrier ∞) := by
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x.2 },
    ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      1, one_pos, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩, ?_, rfl⟩
  refine Prod.ext ?_ ?_
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

/-- The empty cobordisms glue by adding their weights. -/
theorem isGluing_empty (n₁ n₂ : ℤ) :
    (empty (C := WeightModuleB 2) n₁).IsGluing (empty n₂) (empty (n₁ + n₂)) := by
  obtain ⟨j₁, j₂, hj, -⟩ := CGP.DecoratedCobordism.isGluing_empty (r := 2) n₁ n₂
  obtain ⟨β, hβ, -⟩ := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface
    |>.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
  refine ⟨j₁, j₂, hj, Subsingleton.elim _ _, ?_, ?_, β, hβ, ?_⟩
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  · have hsub := CGP.DecoratedCobordism.subsingleton_singularCohomology_surface
      (CGP.DecoratedSurface.empty 2)
    have hsub' : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).surface.carrier ℝ 1) :=
      hsub
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- The constant map with the value `0` is not a functor: identity cylinders need the identity. -/
theorem not_isAdmissibleTQFT_zero :
    ¬ IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ _ => 0)
      (fun _ _ => λ_ _) (Iso.refl _) := fun h => by
  have h1 := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (h.map_id _ _ (isAdmissible_empty 0) isMappingCylinder_empty))
    (1 : ℚ)
  exact (zero_ne_one : (0 : ℚ) ≠ 1) h1

/-- The indicator of the weight `0` is not a functor: composites must go to composites. -/
theorem not_isAdmissibleTQFT_indicator :
    ¬ IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ))
      (fun M _ => if M.weight = 0 then 𝟙 _ else 0) (fun _ _ => λ_ _) (Iso.refl _) := fun h => by
  have h1 := h.map_comp _ _ _ (isAdmissible_empty 1) (isAdmissible_empty (-1))
    (isAdmissible_empty _) (isGluing_empty 1 (-1))
  simp only [DecoratedCobordism.empty, plain] at h1
  norm_num at h1
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (1 : ℚ)
  exact (one_ne_zero : (1 : ℚ) ≠ 0) h2

/-- A functor is multiplicative on the empty cobordisms, which compose by adding weights. -/
theorem map_empty_add {V : Type} [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V]
    {obj : DecoratedSurface (WeightModuleB 2) → V}
    {map : ∀ {S T : DecoratedSurface (WeightModuleB 2)} (M : DecoratedCobordism S T),
      M.IsAdmissible → (obj S ⟶ obj T)}
    {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)} {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}
    (h : IsAdmissibleTQFT obj map μ ε) (n m : ℤ) :
    map (empty (n + m)) (isAdmissible_empty _) =
        map (empty n) (isAdmissible_empty _) ≫ map (empty m) (isAdmissible_empty _) ∧
      map (empty 0) (isAdmissible_empty _) = 𝟙 (obj DecoratedSurface.empty) :=
  ⟨h.map_comp _ _ _ _ _ _ (isGluing_empty n m), h.map_id _ _ _ isMappingCylinder_empty⟩

/-- The unit conditions fix the unit isomorphism of the constant functor. -/
theorem not_isAdmissibleTQFT_neg :
    ¬ IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ _ => 𝟙 _)
      (fun _ _ => λ_ _)
      ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩ := fun h => by
  let S : DecoratedSurface (WeightModuleB 2) := DecoratedSurface.empty
  have hS : (S.sum S).marks = ∅ := marks_empty_sum_empty
  have : IsEmpty S.surface.carrier :=
    inferInstanceAs (IsEmpty (DecoratedSurface.empty (C := WeightModuleB 2)).surface.carrier)
  have : IsEmpty (DecoratedSurface.empty.sum S).surface.carrier :=
    inferInstanceAs (IsEmpty (S.surface.carrier ⊕ S.surface.carrier))
  let L : DecoratedCobordism (DecoratedSurface.empty.sum S) S :=
    plain hS rfl (emptyBordism _ _) 0
  have : IsEmpty L.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  have hL : L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) := by
    refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
              contMDiff_toFun := fun x => isEmptyElim x
              contMDiff_invFun := fun x => isEmptyElim x.2 },
      ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
        1, one_pos, fun p _ => isEmptyElim (α := (DecoratedSurface.empty.sum S).surface.carrier) p.2,
        fun p _ => isEmptyElim p.2⟩, ?_, rfl⟩
    refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  have h1 := h.left_unitality S L (fun x => isEmptyElim x) hL
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simp at h2
  have h3 : (1 : ℚ) = -1 := h2
  norm_num at h3

/-- Every component of a cylinder over the torus meets the incoming end. -/
theorem isAdmissible_torusCylinder
    {u v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hv : v ≠ 0) (n : ℤ) : (torusCylinder (C := WeightModuleB 2) hu hv n).IsAdmissible :=
  fun x hx => (CGP.not_disjoint_connectedComponent_cylinder_flatTorus x hx).elim

/-- The parity of the weight respects empty cobordisms but not composites along the torus. -/
theorem not_isAdmissibleTQFT_parity :
    ¬ IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ))
      (fun M _ => ((-1 : ℚ) ^ M.weight) • 𝟙 _) (fun _ _ => λ_ _) (Iso.refl _) := fun h => by
  have h1 := h.map_comp _ _ _ (isAdmissible_torusCylinder _ _ 0) (isAdmissible_torusCylinder _ _ 0)
    (isAdmissible_torusCylinder _ _ 1)
    ((CobordismOperationsTest.isGluing_torusCylinder_iff 0 0 1).2 rfl)
  simp [torusCylinder, plain] at h1
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (1 : ℚ)
  have h3 : (-1 : ℚ) = 1 := by simpa using h2
  norm_num at h3

open Classical in
/-- The sign `-1` when both Lagrangian subspaces have a torus with a vanishing period. -/
def periodSign (S T : DecoratedSurface (WeightModuleB 2)) :
    𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
  if Manifold.FlatTorus.HasVanishingPeriod S.lagrangian ∧
      Manifold.FlatTorus.HasVanishingPeriod T.lagrangian then
    ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  else Iso.refl _

/-- Products which satisfy the unit and associativity conditions but are not natural fail: the
cylinder over the torus changes the sign. -/
theorem not_isAdmissibleTQFT_periodSign :
    ¬ IsAdmissibleTQFT (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ _ => 𝟙 _)
      (fun S T => λ_ _ ≪≫ periodSign S T) (Iso.refl _) := fun h => by
  classical
  have hu := Manifold.FlatTorus.windingClassTwo_ne_zero ℝ
  have hw := Manifold.FlatTorus.windingClassOne_add_sqrt_two_smul_ne_zero
  let M := torusCylinder (C := WeightModuleB 2) hw hu 0
  let M' := torusCylinder (C := WeightModuleB 2) hu hu 0
  let X : DecoratedCobordism ((torusLine (C := WeightModuleB 2) hw).sum (torusLine hu))
      ((torusLine hu).sum (torusLine hu)) :=
    plain (by refine Set.eq_empty_of_forall_notMem ?_; rintro p (⟨q, hq, -⟩ | ⟨q, hq, -⟩) <;> exact hq)
      (by refine Set.eq_empty_of_forall_notMem ?_; rintro p (⟨q, hq, -⟩ | ⟨q, hq, -⟩) <;> exact hq)
      (M.toBordismB.sum M'.toBordismB) 0
  have hX : X.IsAdmissible := fun x hx =>
    (BordismB.not_disjoint_connectedComponent_sum
      CGP.not_disjoint_connectedComponent_cylinder_flatTorus
      CGP.not_disjoint_connectedComponent_cylinder_flatTorus x hx).elim
  have hM : ∀ {S S' : DecoratedSurface (WeightModuleB 2)} (hS : S.marks = ∅) (hS' : S'.marks = ∅)
      (W : BordismB S.surface S'.surface) (n : ℤ), (plain hS hS' W n).graph.figure = (∅, ∅) :=
    fun hS hS' W _ => CobordismGraph.figure_withoutRibbons hS hS' W
  have hU : M.IsDisjointUnion M' X := by
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, ?_, rfl⟩
    · exact CobordismOperationsTest.eq_union_image_of_empty (congrArg Prod.fst (hM _ _ _ _))
        (congrArg Prod.fst (hM _ _ _ _)) (congrArg Prod.fst (hM _ _ _ _)) _ _
    · exact CobordismOperationsTest.eq_union_image_of_empty (congrArg Prod.snd (hM _ _ _ _))
        (congrArg Prod.snd (hM _ _ _ _)) (congrArg Prod.snd (hM _ _ _ _)) _ _
  have h1 := h.μ_natural M M' X (isAdmissible_torusCylinder _ _ 0)
    (isAdmissible_torusCylinder _ _ 0) hX hU
  have e1 : periodSign (torusLine hw) (torusLine hu) = Iso.refl _ :=
    if_neg fun h => Manifold.FlatTorus.not_hasVanishingPeriod_span_irrational h.1
  have e2 : periodSign (torusLine hu) (torusLine hu) = ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩ :=
    if_pos ⟨Manifold.FlatTorus.hasVanishingPeriod_span_windingClassTwo,
      Manifold.FlatTorus.hasVanishingPeriod_span_windingClassTwo⟩
  rw [e1, e2] at h1
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simp at h2
  have h3 : (-1 : ℚ) = 1 := h2
  norm_num at h3

section Twist

universe w w'

open Supplements GroupColours

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The constant functor at the unit, on surfaces coloured by an abelian group and with products
twisted by a function `f` of the two total colours, is a symmetric monoidal functor exactly when `f`
is a normalised symmetric 2-cocycle. -/
theorem isAdmissibleTQFT_twist_iff {A : Type} [AddCommGroup A] (f : A → A → (𝟙_ V ≅ 𝟙_ V)) :
    IsAdmissibleTQFT (C := GroupColours A) (fun _ => 𝟙_ V) (fun _ _ => 𝟙 (𝟙_ V))
        (fun S T => TwistedUnit.mul (f (total S) (total T))) (Iso.refl (𝟙_ V)) ↔
      (∀ a b c, f a b ≪≫ f (a + b) c = f b c ≪≫ f a (b + c)) ∧
        (∀ a, f 0 a = Iso.refl _ ∧ f a 0 = Iso.refl _) ∧ ∀ a b, f a b = f b a := by
  constructor
  · intro h
    let P (a : A) : DecoratedSurface (GroupColours A) := poleSphere ⟨a⟩
    have hP : ∀ a, total (P a) = a := total_poleSphere
    refine ⟨fun a b c => ?_, fun a => ⟨?_, ?_⟩, fun a b => ?_⟩
    · obtain ⟨X, hX, hm⟩ := exists_isMappingCylinder (SurfaceIso.sumAssoc (P a) (P b) (P c))
      have h1 := h.associativity _ _ _ X hX hm
      rw [Category.comp_id, TwistedUnit.associativity_iff] at h1
      simpa only [total_sum, hP] using h1
    · obtain ⟨X, hX, hm⟩ := exists_isMappingCylinder (SurfaceIso.emptySum (P a))
      have h1 := h.left_unitality _ X hX hm
      rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.comp_id,
        TwistedUnit.left_unitality_iff] at h1
      simpa only [total_empty, hP] using h1
    · obtain ⟨X, hX, hm⟩ := exists_isMappingCylinder (SurfaceIso.sumEmpty (P a))
      have h1 := h.right_unitality _ X hX hm
      rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.comp_id,
        TwistedUnit.right_unitality_iff] at h1
      simpa only [total_empty, hP] using h1
    · obtain ⟨X, hX, hm⟩ := exists_isMappingCylinder (SurfaceIso.sumComm (P a) (P b))
      have h1 := h.braided _ _ X hX hm
      rw [Category.comp_id, TwistedUnit.braided_iff] at h1
      simpa only [hP] using h1
  · rintro ⟨h1, h2, h3⟩
    exact
      { map_comp := fun _ _ _ _ _ _ _ => (Category.comp_id _).symm
        μ_natural := fun M M' _ _ _ _ _ => by
          rw [total_eq M, total_eq M']
          simp
        map_congr := fun _ _ _ _ _ => rfl
        map_id := fun _ _ _ _ => rfl
        associativity := fun S T U _ _ _ => by
          rw [Category.comp_id, TwistedUnit.associativity_iff, total_sum, total_sum]
          exact h1 _ _ _
        left_unitality := fun S _ _ _ => by
          rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.comp_id,
            TwistedUnit.left_unitality_iff, total_empty]
          exact (h2 _).1
        right_unitality := fun S _ _ _ => by
          rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.comp_id,
            TwistedUnit.right_unitality_iff, total_empty]
          exact (h2 _).2
        braided := fun S T _ _ _ => by
          rw [Category.comp_id, TwistedUnit.braided_iff]
          exact h3 _ _ }

end Twist

section Category

universe w w' v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V] {L : CobordismLaws C}

/-- A braided monoidal functor on the category of admissible decorated cobordisms gives data
with the laws. -/
theorem isAdmissibleTQFT_of_functor (F : Cob L ⥤ V) [F.Braided] :
    IsAdmissibleTQFT (fun S => F.obj ⟨S⟩)
      (fun {S T} M h => F.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M h))
      (fun S T => Functor.Monoidal.μIso F ⟨S⟩ ⟨T⟩) (Functor.Monoidal.εIso F) where
  map_comp {S T U} M₁ M₂ X h₁ h₂ h hX := by
    rw [← F.map_comp, Cob.homMk_comp h₁ h₂ h hX]
  μ_natural {S T S' T'} M M' X hM hM' hX hU := by
    refine (Functor.LaxMonoidal.μ_natural F (Cob.homMk (L := L) (S := ⟨S⟩) (T := ⟨T⟩) M hM)
      (Cob.homMk (L := L) (S := ⟨S'⟩) (T := ⟨T'⟩) M' hM')).trans ?_
    exact congrArg (fun f => Functor.LaxMonoidal.μ F _ _ ≫ F.map f)
      (Cob.homMk_tensor (L := L) hM hM' hX hU)
  map_congr {S T} M M' h h' hd := congrArg F.map (Cob.homMk_congr h h' hd)
  map_id S I h hI := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) h hI, Cob.ofIso_refl,
      F.map_id]
  associativity S T U A h hA := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) h hA]
    exact Functor.LaxMonoidal.associativity F (⟨S⟩ : Cob L) ⟨T⟩ ⟨U⟩
  left_unitality S A h hA := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩)
      (SurfaceIso.emptySum S) h hA]
    exact Functor.LaxMonoidal.left_unitality F (⟨S⟩ : Cob L)
  right_unitality S A h hA := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩)
      (SurfaceIso.sumEmpty S) h hA]
    exact Functor.LaxMonoidal.right_unitality F (⟨S⟩ : Cob L)
  braided S T B h hB := by
    rw [← Cob.ofIso_eq_homMk (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩)
      (SurfaceIso.sumComm S T) h hB]
    exact Functor.LaxBraided.braided (F := F) (⟨S⟩ : Cob L) ⟨T⟩

variable {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- The functor of data with the laws. -/
def toFunctor (h : IsAdmissibleTQFT obj map μ ε) : Cob L ⥤ V where
  obj S := obj S.surface
  map {S T} := Quotient.lift (fun M => map M.1 M.2) fun M M' hd => h.map_congr M.1 M'.1 M.2 M'.2 hd
  map_id S := h.map_id S.surface _ _
    (Cob.isMappingCylinder_cylinder (L := L) (SurfaceIso.refl S.surface))
  map_comp {S T U} := by
    rintro ⟨M⟩ ⟨N⟩
    exact h.map_comp M.1 N.1 _ M.2 N.2 _ (Cob.isGluing_glue M N)

/-- Data with the laws are a braided monoidal functor on the category. -/
theorem exists_braided_toFunctor (h : IsAdmissibleTQFT obj map μ ε) :
    ∃ c : (toFunctor (L := L) h).CoreMonoidal,
      (∀ S T : Cob L, (c.μIso S T).hom ≫ (toFunctor h).map (β_ S T).hom =
        (β_ (obj S.surface) (obj T.surface)).hom ≫ (c.μIso T S).hom) ∧
      c.εIso = ε ∧ ∀ S T : Cob L, c.μIso S T = μ S.surface T.surface := by
  have hnat : ∀ {S T S' T' : Cob L} (f : S ⟶ T) (g : S' ⟶ T'),
      ((toFunctor h).map f ⊗ₘ (toFunctor h).map g) ≫ (μ T.surface T'.surface).hom =
        (μ S.surface S'.surface).hom ≫ (toFunctor h).map (f ⊗ₘ g) := by
    intro S T S' T' f g
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact h.μ_natural M.1 N.1 _ M.2 N.2 _ (Cob.isDisjointUnion_union (L := L) M N)
  refine ⟨{ εIso := ε
            μIso := fun S T => μ S.surface T.surface
            μIso_hom_natural_left := fun {X Y} f Z => ?_
            μIso_hom_natural_right := fun {X Y} Z f => ?_
            associativity := fun X Y Z => ?_
            left_unitality := fun X => ?_
            right_unitality := fun X => ?_ }, fun S T => ?_, rfl, fun _ _ => rfl⟩
  · have := hnat f (𝟙 Z)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
  · have := hnat (𝟙 Z) f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
  · exact h.associativity _ _ _ _ _ (Cob.isMappingCylinder_cylinder (L := L) _)
  · exact h.left_unitality _ _ _ (Cob.isMappingCylinder_cylinder (L := L) _)
  · exact h.right_unitality _ _ _ (Cob.isMappingCylinder_cylinder (L := L) _)
  · exact h.braided _ _ _ _ (Cob.isMappingCylinder_cylinder (L := L) _)

end Category

end DGGPR.CobordismFunctorTest

end
