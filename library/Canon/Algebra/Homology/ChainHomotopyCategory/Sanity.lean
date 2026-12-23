import Canon.Algebra.Homology.ChainHomotopyCategory
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Single

/-!
# Tests for `ChainHomotopyCategory`

The objects of the homotopy category correspond to the chain complexes, one for one, under
the functor `classFunctor`, which is Mathlib's `HomotopyCategory.quotient`.  Every morphism is
the class of a chain map, and two chain maps `f`, `g` have the same class exactly when
morphisms `s i` from degree `i` to degree `i + 1` exist with
`d ∘ s i + s (i - 1) ∘ d = f i - g i` in every degree `i`.  Two chain complexes are isomorphic
in the homotopy category exactly when they are homotopy equivalent.

Examples: in the complex of abelian groups `⋯ → ℤ → ℤ → ℤ → ⋯` whose differentials are
alternately the identity and zero, the identity chain map is not zero, but it is chain
homotopic to zero, so this complex is a zero object of the homotopy category.  The complex
with `ℤ` in degree `0` alone is not: its identity is not chain homotopic to zero.
-/

namespace ChainHomotopyCategory

universe v u

open CategoryTheory

section Laws

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- The functor from the chain complexes in `A` to the homotopy category that sends a chain
complex to itself and a chain map to its class. -/
noncomputable abbrev classFunctor : ChainComplex A ℤ ⥤ ChainHomotopyCategory A :=
  HomotopyCategory.quotient A (ComplexShape.down ℤ)

variable {A}

/-- The objects are exactly the chain complexes: every object of the homotopy category is the
image of one and only one chain complex. -/
theorem existsUnique_classFunctor_obj (X : ChainHomotopyCategory A) :
    ∃! K : ChainComplex A ℤ, (classFunctor A).obj K = X := by
  refine ⟨X.as, rfl, fun K h => ?_⟩
  rw [← h]
  rfl

/-- Every morphism between two chain complexes in the homotopy category is the class of a
chain map. -/
theorem classFunctor_map_surjective (K L : ChainComplex A ℤ) :
    Function.Surjective fun f : K ⟶ L => (classFunctor A).map f :=
  (classFunctor A).map_surjective

/-- Two chain maps `f`, `g` have the same class in the homotopy category exactly when they are
chain homotopic: there are morphisms `s i (i + 1)` raising the degree by one such that
`f i - g i` is `s i (i + 1)` followed by the differential plus the differential followed by
`s (i - 1) i`. -/
theorem classFunctor_map_eq_iff {K L : ChainComplex A ℤ} (f g : K ⟶ L) :
    (classFunctor A).map f = (classFunctor A).map g ↔
      ∃ s : ∀ i j : ℤ, K.X i ⟶ L.X j, ∀ i : ℤ,
        s i (i + 1) ≫ L.d (i + 1) i + K.d i (i - 1) ≫ s (i - 1) i = f.f i - g.f i := by
  constructor
  · intro h
    have H := HomotopyCategory.homotopyOfEq f g h
    refine ⟨H.hom, fun i => ?_⟩
    have h1 := H.comm i
    rw [dNext_eq H.hom (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq H.hom (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)] at h1
    rw [h1]
    abel
  · rintro ⟨s, hs⟩
    refine HomotopyCategory.eq_of_homotopy f g
      { hom := fun i j => if j = i + 1 then s i j else 0
        zero := fun i j hij => if_neg fun h => hij (by simp [h])
        comm := fun i => ?_ }
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    have h1 := hs i
    rw [if_pos rfl, if_pos (by omega)]
    rw [add_comm (K.d i (i - 1) ≫ s (i - 1) i), h1]
    abel

/-- Two chain complexes are isomorphic in the homotopy category exactly when they are homotopy
equivalent: there are chain maps in both directions whose composites are chain homotopic to
the identities. -/
theorem nonempty_iso_classFunctor_obj_iff (K L : ChainComplex A ℤ) :
    Nonempty ((classFunctor A).obj K ≅ (classFunctor A).obj L) ↔
      ∃ (f : K ⟶ L) (g : L ⟶ K), (classFunctor A).map (f ≫ g) = (classFunctor A).map (𝟙 K) ∧
        (classFunctor A).map (g ≫ f) = (classFunctor A).map (𝟙 L) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := (classFunctor A).map_surjective e.hom
    obtain ⟨g, hg⟩ := (classFunctor A).map_surjective e.inv
    refine ⟨f, g, ?_, ?_⟩
    · rw [Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [Functor.map_comp, hf, hg, e.inv_hom_id, CategoryTheory.Functor.map_id]
  · rintro ⟨f, g, h1, h2⟩
    exact ⟨⟨(classFunctor A).map f, (classFunctor A).map g,
      by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id],
      by rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id]⟩⟩

end Laws

section Examples

/-- The chain complex of abelian groups with `ℤ` in every degree whose differential from degree
`i + 1` to degree `i` is the identity when `i` is even and zero when `i` is odd. -/
noncomputable def alternating : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  ChainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun i => if Even i then 𝟙 _ else 0) fun i => by
    by_cases h : Even i
    · have h' : ¬ Even (i + 1) := by simpa [Int.even_add_one] using h
      simp [h']
    · simp [h]

/-- The differential of `alternating` from degree `i + 1` to degree `i`. -/
theorem alternating_d (i : ℤ) :
    alternating.d (i + 1) i = if Even i then 𝟙 (ModuleCat.of ℤ ℤ) else 0 := by
  simp [alternating]

/-- The identity chain map of `alternating` is not the zero chain map. -/
theorem id_alternating_ne_zero : 𝟙 alternating ≠ 0 := by
  intro h
  have h0 : (𝟙 alternating : alternating ⟶ alternating).f 0 = 0 := by rw [h]; rfl
  have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h0
  exact one_ne_zero h1

/-- The identity chain map of `alternating` is chain homotopic to zero: its class in the
homotopy category is the zero morphism. -/
theorem classFunctor_map_id_alternating :
    (classFunctor (ModuleCat.{0} ℤ)).map (𝟙 alternating) = 0 := by
  rw [← Functor.map_zero (classFunctor (ModuleCat.{0} ℤ)), classFunctor_map_eq_iff]
  refine ⟨fun i _ => if Even i then 𝟙 (ModuleCat.of ℤ ℤ) else 0, fun i => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, alternating_d, alternating_d]
  change (if Even (j + 1) then 𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫
      (if Even (j + 1) then 𝟙 (ModuleCat.of ℤ ℤ) else 0) +
        (if Even j then 𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫
          (if Even j then 𝟙 (ModuleCat.of ℤ ℤ) else 0) = 𝟙 (ModuleCat.of ℤ ℤ) - 0
  by_cases h : Even j
  · have h' : ¬ Even (j + 1) := by simpa [Int.even_add_one] using h
    simp [h, h']
  · have h' : Even (j + 1) := by simpa [Int.even_add_one] using h
    simp [h, h']

/-- The functor to the homotopy category is not faithful: different chain maps can have the
same class. -/
theorem not_faithful_classFunctor : ¬ (classFunctor (ModuleCat.{0} ℤ)).Faithful := by
  intro hF
  refine id_alternating_ne_zero (hF.map_injective ?_)
  rw [classFunctor_map_id_alternating, Functor.map_zero]

/-- The complex `alternating` is a zero object of the homotopy category, though it is not a zero
object of the category of chain complexes. -/
theorem isZero_classFunctor_obj_alternating :
    Limits.IsZero ((classFunctor (ModuleCat.{0} ℤ)).obj alternating) ∧
      ¬ Limits.IsZero alternating := by
  refine ⟨?_, fun h => id_alternating_ne_zero ((Limits.IsZero.iff_id_eq_zero _).mp h)⟩
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  exact classFunctor_map_id_alternating

end Examples

section Conventions

/-- The differentials lower the degree: some chain complex of abelian groups has a nonzero
differential from degree `1` to degree `0`. -/
theorem exists_d_one_zero_ne_zero :
    ∃ X : ChainHomotopyCategory (ModuleCat.{0} ℤ), X.as.d 1 0 ≠ 0 := by
  refine ⟨(classFunctor (ModuleCat.{0} ℤ)).obj alternating, fun h => ?_⟩
  have h0 : alternating.d (0 + 1) 0 = 0 := h
  rw [alternating_d, if_pos (by decide)] at h0
  have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h0
  exact one_ne_zero h1

/-- The degrees are all the integers: some chain complex of abelian groups has a nonzero
differential out of a negative degree. -/
theorem exists_d_ne_zero_of_lt_zero :
    ∃ (X : ChainHomotopyCategory (ModuleCat.{0} ℤ)) (i j : _), i < 0 ∧ X.as.d i j ≠ 0 := by
  refine ⟨(classFunctor (ModuleCat.{0} ℤ)).obj alternating, -2 + 1, -2, by decide, fun h => ?_⟩
  have h0 : alternating.d (-2 + 1) (-2) = 0 := h
  rw [alternating_d, if_pos (by decide)] at h0
  have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h0
  exact one_ne_zero h1

end Conventions

section NonExamples

/-- The complex with `ℤ` in degree `0` and zero elsewhere is not a zero object of the homotopy
category: its identity chain map is not chain homotopic to zero. -/
theorem not_isZero_classFunctor_obj_single :
    ¬ Limits.IsZero ((classFunctor (ModuleCat.{0} ℤ)).obj
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of ℤ ℤ))) := by
  intro hZ
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← Functor.map_zero (classFunctor (ModuleCat.{0} ℤ)), classFunctor_map_eq_iff] at hZ
  obtain ⟨s, hs⟩ := hZ
  have h0 := hs 0
  simp only [HomologicalComplex.single_obj_d, Limits.comp_zero, Limits.zero_comp, add_zero,
    HomologicalComplex.id_f, HomologicalComplex.zero_f, sub_zero] at h0
  have hX : Limits.IsZero (((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)
      0).obj (ModuleCat.of ℤ ℤ)).X 0) := (Limits.IsZero.iff_id_eq_zero _).mpr h0.symm
  have hZ' : Limits.IsZero (ModuleCat.of ℤ ℤ) :=
    hX.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have h1 : (1 : ℤ) = 0 :=
    congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1)
      (hZ'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h1

end NonExamples

end ChainHomotopyCategory
