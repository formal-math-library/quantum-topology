import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# The cohomology of a complex as the maps from a projective generator

In the derived category of an abelian category with a projective generator `P`, the cohomology of a
complex in degree `i` vanishes exactly when there is no map from `P` to the complex shifted by `i`.
So `P` is a line.
-/

universe w v u

open CategoryTheory Limits HomologicalComplex

namespace ComplementaryLemmas.Perverse

open DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {P : A}

/-- If a separator `P` has no map to a complex in the derived category, then the complex has no
cohomology in degree `0`. -/
theorem isZero_homology_of_eq_zero (hP : IsSeparator P) (L : CochainComplex A ℤ)
    (h : ∀ f : (singleFunctor A 0).obj P ⟶ Q.obj L, f = 0) : IsZero (L.homology 0) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (L.homologyπ 0), Category.comp_id, comp_zero]
  apply (Preadditive.isSeparator_iff _).1 hP
  intro z
  let φ : (single A (ComplexShape.up ℤ) 0).obj P ⟶ L :=
    mkHomFromSingle (z ≫ L.iCycles 0) (by simp)
  have h₀ : Q.map φ = 0 := h (Q.map φ)
  have h₁ : homologyMap φ 0 = 0 := by
    have := homologyFunctorFactors_hom_naturality φ 0
    rw [h₀, Functor.map_zero, zero_comp] at this
    exact (cancel_epi ((homologyFunctorFactors A 0).hom.app _)).1 (this.symm.trans comp_zero.symm)
  have h₂ : (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 P).inv ≫ cyclesMap φ 0 = z := by
    rw [← cancel_mono (L.iCycles 0), Category.assoc, cyclesMap_i,
      singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp [φ]
  rw [← h₂, Category.assoc, ← homologyπ_naturality, h₁, comp_zero, comp_zero]

/-- A projective object `P` has no map in the derived category to a complex without cohomology in
degree `0`. -/
theorem eq_zero_of_isZero_homology [Projective P] {K : DerivedCategory A}
    (hK : IsZero ((homologyFunctor A 0).obj K)) (φ : (singleFunctor A 0).obj P ⟶ K) : φ = 0 := by
  obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := TStructure.t.exists_triangle_zero_one K
  have : TStructure.t.IsLE X 0 := ⟨hX⟩
  have : TStructure.t.IsGE Y 1 := ⟨hY⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (singleFunctor A 0).obj P ⟶ X, φ = ψ ≫ f :=
    Pretriangulated.Triangle.coyoneda_exact₂ _ hT φ (TStructure.t.zero (φ ≫ g) 0 1)
  have : X.IsLE (-1) := by
    rw [isLE_iff]
    intro i hi
    rcases eq_or_ne i 0 with rfl | h0
    · exact (HomologySequence.exact₁ _ hT (-1) 0 (by simp)).isZero_X₂
        (((isZero_of_isGE Y 1 (-1) (by simp))).eq_of_src _ _) (hK.eq_of_tgt _ _)
    · exact isZero_of_isLE X 0 i (by omega)
  obtain ⟨L, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE X (-1)
  have h₁ : ψ ≫ e.hom = 0 :=
    from_singleFunctor_obj_eq_zero_of_projective (ψ ≫ e.hom) (-1) (by simp)
  have h₂ : ψ = 0 := by rw [← cancel_mono e.hom, h₁, zero_comp]
  rw [hψ, h₂, zero_comp]

/-- The cohomology in degree `i` vanishes if and only if a projective generator has no map to the
complex shifted by `i`. -/
theorem isZero_homology_iff [Projective P] (hP : IsSeparator P) (K : DerivedCategory A) (i : ℤ) :
    IsZero ((homologyFunctor A i).obj K) ↔
      ∀ φ : (singleFunctor A 0).obj P ⟶ K⟦i⟧, φ = 0 := by
  have e : (homologyFunctor A 0).obj (K⟦i⟧) ≅ (homologyFunctor A i).obj K :=
    ((homologyFunctor A 0).shiftIso i 0 i (by simp)).app K
  refine ⟨fun h φ => eq_zero_of_isZero_homology (h.of_iso e) φ, fun h => ?_⟩
  refine IsZero.of_iso ?_ e.symm
  have h' := isZero_homology_of_eq_zero hP (Q.objPreimage (K⟦i⟧)) fun f => by
    rw [← cancel_mono (Q.objObjPreimageIso (K⟦i⟧)).hom, zero_comp]
    exact h _
  exact h'.of_iso ((homologyFunctor A 0).mapIso (Q.objObjPreimageIso (K⟦i⟧)).symm ≪≫
    (homologyFunctorFactors A 0).app _)

/-- A complex has cohomology in non-positive degrees only if and only if a projective generator has
no map to its shifts by positive integers. -/
theorem le_zero_iff [Projective P] (hP : IsSeparator P) (K : DerivedCategory A) :
    TStructure.t.le 0 K ↔
      ∀ i : ℤ, 0 < i → ∀ φ : (singleFunctor A 0).obj P ⟶ K⟦i⟧, φ = 0 := by
  rw [TStructure.t.le_iff_isLE]
  exact (isLE_iff K 0).trans
    (forall_congr' fun i => imp_congr_right fun _ => isZero_homology_iff hP K i)

/-- A projective generator of an abelian category is a line in the derived category. -/
theorem isLine_singleFunctor [Projective P] (hP : IsSeparator P) (h : ¬ IsZero P) :
    IsLine ((singleFunctor A 0).obj P) where
  not_isZero h' := h (IsZero.of_full_of_faithful_of_isZero (singleFunctor A 0) P h')
  eq_zero i f hi := by
    refine (isZero_homology_iff hP _ i).1 ?_ f
    rcases lt_or_gt_of_ne hi with h | h
    · exact isZero_of_isGE _ 0 i h
    · exact isZero_of_isLE _ 0 i h
  isZero_of_eq_zero K h := by
    have h₀ (i : ℤ) := (isZero_homology_iff hP K i).2 (h i)
    have : K.IsLE 0 := (isLE_iff K 0).2 fun i _ => h₀ i
    have : K.IsGE 1 := (isGE_iff K 1).2 fun i _ => h₀ i
    exact TStructure.t.isZero K 0 1

/-- A ring generates its modules. -/
theorem isSeparator_ring (R : Type u) [Ring R] : IsSeparator (ModuleCat.of R R) := by
  rw [Preadditive.isSeparator_iff]
  intro X Y f h
  ext x
  have := congrArg (fun g => g.hom (1 : R)) (h (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)))
  simpa using this

/-- A ring is a line in the derived category of its modules. -/
theorem isLine_ring (R : Type u) [Ring R] [Nontrivial R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    IsLine ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) :=
  isLine_singleFunctor (isSeparator_ring R) fun h =>
    not_subsingleton R (ModuleCat.subsingleton_of_isZero h)

end ComplementaryLemmas.Perverse
