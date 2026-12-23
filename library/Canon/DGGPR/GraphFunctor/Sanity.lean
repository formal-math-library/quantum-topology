/-
Tests for symmetric monoidal functors on all decorated cobordisms.
-/
import Canon.DGGPR.CobordismFunctor.Sanity
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.Supplements.DGGPR.TotalColour
import Canon.Lemmas.Supplements.DGGPR.TwistedUnit
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for symmetric monoidal functors on decorated cobordisms

* Real example: the constant functor at the unit.
* What fails: a constant map that is not the identity, a unit isomorphism other than the
  identity, the product rescaled, the indicator of weight `0`, the parity of the weight, products
  twisted by a sign of the Lagrangian subspaces.
* Surfaces coloured by an abelian group: products twisted by a function of the two total colours
  give a functor exactly when the function is a normalised symmetric 2-cocycle.
* The cobordisms without points: weights multiply, weight `0` gives the identity.
* A graph functor restricts to a functor on admissible cobordisms.
* A non-constant example: the passage to diffeomorphism classes, which separates cobordisms by
  diffeomorphism and so sees the weight.
* The weight rule: over the torus three lines shift the weight of a composite by `1`, in every
  graph functor; the classes refuse the rule that only adds weights.
* The notion given back: braided monoidal functors on the symmetric monoidal category of surfaces
  and all decorated cobordisms are the same as these data.
-/

noncomputable section

universe w w' v u

namespace DGGPR.GraphFunctorTest

open BordismB CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The empty cobordism of weight `n`. -/
abbrev emptyCob (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
  DecoratedCobordism.ofIsEmpty _ _ n

/-- Real example: the constant functor at the unit object. -/
theorem isGraphFunctor_const : IsGraphFunctor (C := C) (fun _ => 𝟙_ V) (fun _ => 𝟙 (𝟙_ V))
    (fun _ _ => λ_ (𝟙_ V)) (Iso.refl (𝟙_ V)) where
  map_congr _ _ _ := rfl
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := (Category.comp_id _).symm
  μ_natural _ _ _ _ := by simp
  associativity _ _ _ _ _ := by simp [unitors_equal]
  left_unitality _ _ _ := by simp
  right_unitality _ _ _ := by simp [unitors_equal]
  braided _ _ _ _ := by simp [unitors_equal, unitors_inv_equal]

variable {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- The empty cobordism of weight `0` is the identity. -/
theorem map_emptyCob_zero (h : IsGraphFunctor obj map μ ε) : map (emptyCob 0) = 𝟙 _ :=
  h.map_id _ _ (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _)

/-- Weights of cobordisms without points add under composition. -/
theorem map_emptyCob_add (h : IsGraphFunctor obj map μ ε) (m n : ℤ) :
    map (emptyCob (m + n)) = map (emptyCob m) ≫ map (emptyCob n) :=
  h.map_comp _ _ _ (DecoratedCobordism.isGluing_ofIsEmpty _ _ _ m n)

/-- What fails: a constant map whose value is not the identity. -/
theorem eq_id_of_isGraphFunctor_const {X : V} {e : X ⟶ X}
    {μ : ∀ _ _ : DecoratedSurface C, X ⊗ X ≅ X} {ε : 𝟙_ V ≅ X}
    (h : IsGraphFunctor (C := C) (fun _ => X) (fun _ => e) μ ε) : e = 𝟙 X :=
  map_emptyCob_zero h

/-- The unit condition at the empty surface. -/
theorem leftUnitor_eq (h : IsGraphFunctor obj map μ ε) :
    (λ_ (obj DecoratedSurface.empty)).hom = (ε.hom ▷ obj DecoratedSurface.empty) ≫
      (μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫
      map (DecoratedCobordism.ofIsEmpty (C := C)
        (DecoratedSurface.empty.sum DecoratedSurface.empty) DecoratedSurface.empty 0) :=
  h.left_unitality _ _ (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _)

/-- What fails: a unit isomorphism other than the identity. -/
theorem eq_refl_of_isGraphFunctor_const {a : 𝟙_ V ≅ 𝟙_ V}
    (h : IsGraphFunctor (C := C) (fun _ => 𝟙_ V) (fun _ => 𝟙 (𝟙_ V))
      (fun _ _ => λ_ (𝟙_ V)) a) : a = Iso.refl (𝟙_ V) := by
  have h1 := leftUnitor_eq h
  rw [Category.comp_id, unitors_equal, rightUnitor_naturality] at h1
  exact Iso.ext ((cancel_epi (ρ_ (𝟙_ V)).hom).1 ((Category.comp_id _).trans h1)).symm

/-- Multiplication by `2` on the rationals. -/
def double : 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) where
  hom := (2 : ℚ) • 𝟙 _
  inv := (2 : ℚ)⁻¹ • 𝟙 _
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

theorem double_ne_refl : double ≠ Iso.refl _ := fun h => by
  have h1 := congrArg (fun e : 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ _ => e.hom.hom (1 : ℚ)) h
  norm_num [double] at h1

/-- What fails: the unit read with the factor `2`. -/
theorem not_isGraphFunctor_double :
    ¬ IsGraphFunctor (C := FGModuleCat ℚ) (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ => 𝟙 _)
      (fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))) double :=
  fun h => double_ne_refl (eq_refl_of_isGraphFunctor_const h)

/-- What fails: `1` at weight `0` and `0` at the other weights. -/
theorem not_isGraphFunctor_weightZero :
    ¬ IsGraphFunctor (C := FGModuleCat ℚ) (fun _ => 𝟙_ (ModuleCat.{0} ℚ))
      (fun M => (if M.weight = 0 then 1 else 0 : ℚ) • 𝟙 _)
      (fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))) (Iso.refl _) := fun h => by
  have h1 := map_emptyCob_add h 1 (-1)
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ => f.hom (1 : ℚ)) h1
  norm_num [emptyCob, DecoratedCobordism.ofIsEmpty] at h2

/-- Agreement with the functors on admissible cobordisms: restriction. -/
theorem isAdmissibleTQFT_restrict (h : IsGraphFunctor obj map μ ε) :
    IsAdmissibleTQFT obj (fun M _ => map M) μ ε where
  map_congr M M' _ _ := h.map_congr M M'
  map_id S I _ := h.map_id S I
  map_comp M₁ M₂ X _ _ _ := h.map_comp M₁ M₂ X
  μ_natural M M' X _ _ _ := h.μ_natural M M' X
  associativity S T U A _ := h.associativity S T U A
  left_unitality S L _ := h.left_unitality S L
  right_unitality S R _ := h.right_unitality S R
  braided S T B _ := h.braided S T B

open QuantumGroup.UnrolledSl2

/-- What fails: the parity of the weight, on a gluing along the torus. -/
theorem not_isGraphFunctor_parity :
    ¬ IsGraphFunctor (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ))
      (fun M => ((-1 : ℚ) ^ M.weight) • 𝟙 _) (fun _ _ => λ_ _) (Iso.refl _) :=
  fun h => CobordismFunctorTest.not_isAdmissibleTQFT_parity (isAdmissibleTQFT_restrict h)

/-- The sign `-1` when both Lagrangian subspaces have a torus with a vanishing period. -/
abbrev periodSign (S T : DecoratedSurface (WeightModuleB 2)) :
    𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
  CobordismFunctorTest.periodSign S T

/-- What fails: products twisted by a sign of the Lagrangian subspaces. -/
theorem not_isGraphFunctor_periodSign :
    ¬ IsGraphFunctor (C := WeightModuleB 2) (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ => 𝟙 _)
      (fun S T => λ_ _ ≪≫ periodSign S T) (Iso.refl _) :=
  fun h => CobordismFunctorTest.not_isAdmissibleTQFT_periodSign (isAdmissibleTQFT_restrict h)

open Supplements GroupColours in
/-- Surfaces coloured by an abelian group: the constant functor at the unit, with products twisted
by a function `f` of the two total colours, is a symmetric monoidal functor exactly when `f` is a
normalised symmetric 2-cocycle. -/
theorem isGraphFunctor_twist_iff {A : Type} [AddCommGroup A] (f : A → A → (𝟙_ V ≅ 𝟙_ V)) :
    IsGraphFunctor (C := GroupColours A) (fun _ => 𝟙_ V) (fun _ => 𝟙 (𝟙_ V))
        (fun S T => TwistedUnit.mul (f (total S) (total T))) (Iso.refl (𝟙_ V)) ↔
      (∀ a b c, f a b ≪≫ f (a + b) c = f b c ≪≫ f a (b + c)) ∧
        (∀ a, f 0 a = Iso.refl _ ∧ f a 0 = Iso.refl _) ∧ ∀ a b, f a b = f b a := by
  refine ⟨fun h => (CobordismFunctorTest.isAdmissibleTQFT_twist_iff f).1
    (isAdmissibleTQFT_restrict h), fun ⟨h1, h2, h3⟩ =>
      { map_comp := fun _ _ _ _ => (Category.comp_id _).symm
        μ_natural := fun M M' _ _ => by
          rw [total_eq M, total_eq M']
          simp
        map_congr := fun _ _ _ => rfl
        map_id := fun _ _ _ => rfl
        associativity := fun S T U _ _ => by
          rw [Category.comp_id, TwistedUnit.associativity_iff, total_sum, total_sum]
          exact h1 _ _ _
        left_unitality := fun S _ _ => by
          rw [Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.comp_id,
            TwistedUnit.left_unitality_iff, total_empty]
          exact (h2 _).1
        right_unitality := fun S _ _ => by
          rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.comp_id,
            TwistedUnit.right_unitality_iff, total_empty]
          exact (h2 _).2
        braided := fun S T _ _ => by
          rw [Category.comp_id, TwistedUnit.braided_iff]
          exact h3 _ _ }⟩

open Manifold.FlatTorus in
/-- The cylinder of weight `n` over the torus from the first line to the second. -/
abbrev firstCylinder (n : ℤ) := DecoratedCobordism.torusCylinder (C := WeightModuleB 2)
  (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) n

open Manifold.FlatTorus in
/-- The cylinder of weight `n` over the torus from the second line to the sum of the two. -/
abbrev secondCylinder (n : ℤ) := DecoratedCobordism.torusCylinder (C := WeightModuleB 2)
  (windingClassTwo_ne_zero ℝ) CGP.windingClassSum_ne_zero n

open Manifold.FlatTorus in
/-- The cylinder of weight `n` over the torus from the first line to the sum of the two. -/
abbrev compositeCylinder (n : ℤ) := DecoratedCobordism.torusCylinder (C := WeightModuleB 2)
  (windingClassOne_ne_zero ℝ) CGP.windingClassSum_ne_zero n

/-- The weight rule in every graph functor: the composite of cylinders of weights `m` and `n` over
the torus has weight `m + n + 1`. -/
theorem map_comp_torusCylinder {obj : DecoratedSurface (WeightModuleB 2) → V}
    {map : ∀ {S T : DecoratedSurface (WeightModuleB 2)}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)} {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}
    (h : IsGraphFunctor obj map μ ε) (m n : ℤ) :
    map (compositeCylinder (m + n + 1)) = map (firstCylinder m) ≫ map (secondCylinder n) :=
  h.map_comp _ _ _ ((CobordismOperationsTest.isGluing_torusCylinder_iff m n _).2 rfl)

open SkeinStructure.GraphBasis

/-- A braided monoidal functor on the category of all decorated cobordisms is a graph functor. -/
theorem isGraphFunctor_of_functor (F : GraphCob C ⥤ V) [F.Braided] :
    IsGraphFunctor (fun S => F.obj ⟨S⟩)
      (fun {S T} M => F.map (GraphCob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M))
      (fun S T => Functor.Monoidal.μIso F ⟨S⟩ ⟨T⟩) (Functor.Monoidal.εIso F) where
  map_comp {S T U} M₁ M₂ X hX := by
    rw [← F.map_comp, GraphCob.homMk_comp hX]
  μ_natural {S T S' T'} M M' X hX := by
    refine (Functor.LaxMonoidal.μ_natural F (GraphCob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M)
      (GraphCob.homMk (S := ⟨S'⟩) (T := ⟨T'⟩) M')).trans ?_
    exact congrArg (fun f => Functor.LaxMonoidal.μ F _ _ ≫ F.map f) (GraphCob.homMk_tensor hX)
  map_congr {S T} M M' hd := congrArg F.map (GraphCob.homMk_congr hd)
  map_id S I hI := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) hI,
      GraphCob.ofIso_refl, F.map_id]
  associativity S T U A hA := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) hA]
    exact Functor.LaxMonoidal.associativity F (⟨S⟩ : GraphCob C) ⟨T⟩ ⟨U⟩
  left_unitality S A hA := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩)
      (SurfaceIso.emptySum S) hA]
    exact Functor.LaxMonoidal.left_unitality F (⟨S⟩ : GraphCob C)
  right_unitality S A hA := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩)
      (SurfaceIso.sumEmpty S) hA]
    exact Functor.LaxMonoidal.right_unitality F (⟨S⟩ : GraphCob C)
  braided S T B hB := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩)
      (SurfaceIso.sumComm S T) hB]
    exact Functor.LaxBraided.braided (F := F) (⟨S⟩ : GraphCob C) ⟨T⟩

/-- A real example which is not constant: the passage from decorated cobordisms to their
classes. -/
theorem isGraphFunctor_classes :
    IsGraphFunctor (C := C) (V := GraphCob C) (fun S => ⟨S⟩) (fun M => GraphCob.homMk M)
      (fun _ _ => Iso.refl _) (Iso.refl _) where
  map_comp _ _ _ hX := (GraphCob.homMk_comp hX).symm
  μ_natural _ _ _ hX := by
    rw [GraphCob.homMk_tensor hX]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_congr _ _ hd := GraphCob.homMk_congr hd
  map_id S _ hI := by
    rw [← GraphCob.ofIso_eq_homMk (SurfaceIso.refl S) hI, GraphCob.ofIso_refl]
  associativity S T U A hA := by
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id]
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) hA]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm)
  left_unitality S A hA := by
    simp only [Iso.refl_hom, id_whiskerRight]
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩)
      (SurfaceIso.emptySum S) hA]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  right_unitality S A hA := by
    simp only [Iso.refl_hom, whiskerLeft_id]
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩)
      (SurfaceIso.sumEmpty S) hA]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  braided S T B hB := by
    rw [← GraphCob.ofIso_eq_homMk (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩)
      (SurfaceIso.sumComm S T) hB]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The example separates cobordisms by diffeomorphism. -/
theorem classes_eq_iff {S T : GraphCob C} (M N : DecoratedCobordism S.surface T.surface) :
    GraphCob.homMk M = GraphCob.homMk N ↔ M.IsDiffeomorphic N :=
  ⟨Quotient.exact, GraphCob.homMk_congr⟩

/-- The example sees the weight. -/
theorem weight_eq_of_classes_eq {S T : GraphCob C} {M N : DecoratedCobordism S.surface T.surface}
    (h : GraphCob.homMk M = GraphCob.homMk N) : M.weight = N.weight := by
  obtain ⟨ψ, -, -, hw⟩ := (classes_eq_iff M N).1 h
  exact hw

/-- What fails in the example: adding the weights over the torus without the Maslov index. -/
theorem classes_comp_torusCylinder_ne (m n : ℤ) :
    GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) (firstCylinder m) ≫
        GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) (secondCylinder n) ≠
      GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) (compositeCylinder (m + n)) := fun h => by
  have h1 := weight_eq_of_classes_eq
    (((map_comp_torusCylinder isGraphFunctor_classes m n)).trans h)
  simp [DecoratedCobordism.torusCylinder, DecoratedCobordism.plain] at h1

/-- The functor of a graph functor. -/
def toFunctor (h : IsGraphFunctor obj map μ ε) : GraphCob C ⥤ V where
  obj S := obj S.surface
  map {S T} := Quotient.lift (fun M => map M) fun M M' hd => h.map_congr M M' hd
  map_id S := h.map_id S.surface _
    (DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S.surface)).choose_spec.2
  map_comp {S T U} f g := by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact h.map_comp M N _ (DecoratedCobordism.exists_isGluing M N).choose_spec

/-- Data with the laws are a braided monoidal functor on the category of all decorated
cobordisms. -/
theorem exists_braided_toFunctor (h : IsGraphFunctor obj map μ ε) :
    ∃ c : (toFunctor h).CoreMonoidal,
      (∀ S T : GraphCob C, (c.μIso S T).hom ≫ (toFunctor h).map (β_ S T).hom =
        (β_ (obj S.surface) (obj T.surface)).hom ≫ (c.μIso T S).hom) ∧
      c.εIso = ε ∧ ∀ S T : GraphCob C, c.μIso S T = μ S.surface T.surface := by
  have hnat : ∀ {S T S' T' : GraphCob C} (f : S ⟶ T) (g : S' ⟶ T'),
      ((toFunctor h).map f ⊗ₘ (toFunctor h).map g) ≫ (μ T.surface T'.surface).hom =
        (μ S.surface S'.surface).hom ≫ (toFunctor h).map (f ⊗ₘ g) := by
    intro S T S' T' f g
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact h.μ_natural M N _ (DecoratedCobordism.exists_isDisjointUnion M N).choose_spec.2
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
  · exact h.associativity _ _ _ _
      (DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumAssoc _ _ _)).choose_spec.2
  · exact h.left_unitality _ _
      (DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.emptySum _)).choose_spec.2
  · exact h.right_unitality _ _
      (DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty _)).choose_spec.2
  · exact h.braided _ _ _
      (DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumComm _ _)).choose_spec.2

end DGGPR.GraphFunctorTest

end
