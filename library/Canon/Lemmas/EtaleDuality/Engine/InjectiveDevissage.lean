import Canon.Lemmas.GeometricCanonicalBasis.Generation.ShiftInvertible
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Natural transformations and injective objects

Let `F` and `G` be left exact functors between bounded below derived categories that preserve
distinguished triangles, such as triangulated functors and their shifts. A natural transformation
from `F` to `G` is an isomorphism if it is one for injective objects, because every complex differs
from a bounded complex of injective objects by one in high degrees.
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

namespace EtaleDuality

section Five

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

variable {Φ Ψ : C ⥤ A} [Φ.IsHomological] [Ψ.IsHomological] (β : Φ ⟶ Ψ) {T : Triangle C}
  (hT : T ∈ distTriang C)

include hT

/-- A natural transformation between homological functors, on a triangle: monomorphisms. -/
theorem mono_app_obj₂ [Epi (β.app (T.obj₃⟦(-1 : ℤ)⟧))] [h₁ : Mono (β.app T.obj₁)]
    [h₃ : Mono (β.app T.obj₃)] : Mono (β.app T.obj₂) := by
  let R (Φ : C ⥤ A) : ComposableArrows A 3 :=
    .mk₃ (Φ.map T.invRotate.mor₁) (Φ.map T.mor₁) (Φ.map T.mor₂)
  have hR (Φ : C ⥤ A) [Φ.IsHomological] : (R Φ).Exact :=
    ComposableArrows.exact_of_δ₀
      (Φ.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).exact_toComposableArrows
      (Φ.map_distinguished_exact _ hT).exact_toComposableArrows
  let φ : R Φ ⟶ R Ψ := ComposableArrows.homMk₃ (β.app _) (β.app _) (β.app _) (β.app _)
    (β.naturality _) (β.naturality _) (β.naturality _)
  exact Abelian.mono_of_epi_of_mono_of_mono φ (hR Φ) (hR Ψ)
    (inferInstanceAs (Epi (β.app (T.obj₃⟦(-1 : ℤ)⟧)))) h₁ h₃

/-- A natural transformation between homological functors, on a triangle: epimorphisms. -/
theorem epi_app_obj₂ [h₁ : Epi (β.app T.obj₁)] [h₃ : Epi (β.app T.obj₃)]
    [Mono (β.app (T.obj₁⟦(1 : ℤ)⟧))] : Epi (β.app T.obj₂) := by
  let R (Φ : C ⥤ A) : ComposableArrows A 3 := .mk₃ (Φ.map T.mor₁) (Φ.map T.mor₂) (Φ.map T.mor₃)
  have hR (Φ : C ⥤ A) [Φ.IsHomological] : (R Φ).Exact :=
    ComposableArrows.exact_of_δ₀ (Φ.map_distinguished_exact _ hT).exact_toComposableArrows
      (Φ.map_distinguished_exact _ (rot_of_distTriang _ hT)).exact_toComposableArrows
  let φ : R Φ ⟶ R Ψ := ComposableArrows.homMk₃ (β.app _) (β.app _) (β.app _) (β.app _)
    (β.naturality _) (β.naturality _) (β.naturality _)
  exact Abelian.epi_of_epi_of_epi_of_mono φ (hR Φ) (hR Ψ) h₁ h₃
    (inferInstanceAs (Mono (β.app (T.obj₁⟦(1 : ℤ)⟧))))

/-- The values of a homological functor on a functor that preserves distinguished triangles. -/
instance {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ C) [PreservesTriangles F] :
    (F ⋙ Φ).IsHomological where
  exact T hT := by
    obtain ⟨_, h⟩ := PreservesTriangles.exists_distinguished (Φ := F) hT
    exact Φ.map_distinguished_exact _ h

end Five

section Injective

variable {C : Type*} [Category* C] [Abelian C]

/-- The projection of a complex in degrees at least `n` to its term of degree `n` is a monomorphism
on the cohomology of degree `n`. -/
theorem mono_homologyMap_of_isStrictlyGE {M : CochainComplex C ℤ} (n : ℤ) [M.IsStrictlyGE n]
    {A : C} (f : M ⟶ (CochainComplex.singleFunctor C n).obj A) [Mono (f.f n)] :
    Mono (HomologicalComplex.homologyMap f n) := by
  let S := (CochainComplex.singleFunctor C n).obj A
  have h₁ : IsIso (M.homologyπ n) := M.isIso_homologyπ (n - 1) n (by simp)
    ((M.isZero_of_isStrictlyGE n (n - 1) (by lia)).eq_of_src _ _)
  have h₂ : IsIso (S.pOpcycles n) := S.isIso_pOpcycles (n - 1) n (by simp)
    ((HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)).eq_of_src _ _)
  have h₃ : M.homologyπ n ≫ HomologicalComplex.homologyMap f n ≫ S.homologyι n =
      M.iCycles n ≫ f.f n ≫ S.pOpcycles n := by
    rw [HomologicalComplex.homologyι_naturality, HomologicalComplex.homology_π_ι_assoc,
      HomologicalComplex.p_opcyclesMap]
  have h₄ : Mono (M.homologyπ n ≫ HomologicalComplex.homologyMap f n ≫ S.homologyι n) := by
    rw [h₃]
    infer_instance
  have h₅ : Mono (HomologicalComplex.homologyMap f n ≫ S.homologyι n) := by
    rw [← IsIso.inv_hom_id_assoc (M.homologyπ n) (HomologicalComplex.homologyMap f n ≫ _)]
    infer_instance
  exact mono_of_mono _ (S.homologyι n)

variable [HasDerivedCategory C] [EnoughInjectives C]

/-- A complex in degrees at least `n` has a morphism to an injective object in degree `n` whose
fibre lies in degrees greater than `n`. -/
theorem exists_triangle_injective (K : Plus C) (n : ℤ) [K.IsGE n] :
    ∃ (I : C) (_ : Injective I) (E : Plus C) (_ : E.IsGE (n + 1)) (a : E ⟶ K)
      (b : K ⟶ (Plus.singleFunctor C n).obj I) (c : (Plus.singleFunctor C n).obj I ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang _ := by
  obtain ⟨L, hL, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso K n
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have hM : M.obj.IsStrictlyGE n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 hL
  let f : M.obj ⟶ (CochainComplex.singleFunctor C n).obj (M.obj.X n) :=
    HomologicalComplex.mkHomToSingle (𝟙 _) fun i hi ↦
      (M.obj.isZero_of_isStrictlyGE n i (by simp at hi; lia)).eq_of_src _ _
  have hf : IsIso (f.f n) := (congrArg IsIso (HomologicalComplex.mkHomToSingle_f _ _)).mpr
    (IsIso.comp_isIso' inferInstance (Iso.isIso_inv _))
  let b : Plus.Q.obj M ⟶ (Plus.singleFunctor C n).obj (M.obj.X n) := ObjectProperty.homMk (Q.map f)
  have hb : Mono ((Plus.homologyFunctor C n).map b) := by
    have h₁ := (homologyFunctorFactors C n).hom.naturality f
    have h₂ : Mono ((HomologicalComplex.homologyFunctor C _ n).map f) :=
      mono_homologyMap_of_isStrictlyGE n f
    have h₃ : Mono ((Q ⋙ homologyFunctor C n).map f ≫ (homologyFunctorFactors C n).hom.app _) := by
      rw [h₁]
      infer_instance
    exact @mono_of_mono _ _ _ _ _ _ _ h₃
  obtain ⟨E, a, c, hT⟩ := distinguished_cocone_triangle₁ (e.inv ≫ b)
  refine ⟨M.obj.X n, (L.obj.X n).property, E, (plus_isGE_iff _ _).2 fun i hi ↦ ?_, a, e.inv ≫ b, c,
    hT⟩
  let F := Plus.homologyFunctor C 0
  have h₁ : Mono ((F.shift i).map a) :=
    (F.homologySequence_mono_shift_map_mor₁_iff _ hT (i - 1) i (by lia)).2
      ((Plus.isZero_homology_of_isGE ((Plus.singleFunctor C n).obj (M.obj.X n)) n (i - 1)
        (by lia)).eq_of_src _ _)
  have h₂ : (F.shift i).map a ≫ (F.shift i).map (e.inv ≫ b) = 0 :=
    F.homologySequence_comp _ hT i
  have h₃ : (F.shift i).map a = 0 := by
    obtain hi | rfl := (Int.lt_add_one_iff.1 hi).lt_or_eq
    · exact (Plus.isZero_homology_of_isGE K n i hi).eq_of_tgt _ _
    · have : Mono ((F.shift i).map (e.inv ≫ b)) := by
        rw [Functor.map_comp]
        exact mono_comp' inferInstance hb
      rw [← cancel_mono ((F.shift i).map (e.inv ≫ b)), h₂, zero_comp]
  exact @IsZero.of_mono_eq_zero _ _ _ _ _ ((F.shift i).map a) h₁ h₃

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] {F G : Plus C ⥤ Plus D}
  [PreservesTriangles F] [PreservesTriangles G] (α : F ⟶ G)

/-- A natural transformation between left exact functors on the bounded below derived category that
preserve distinguished triangles is an isomorphism if it is one for injective objects. -/
theorem isIso_app_of_injective (hF : ∀ (K : Plus C) (n : ℤ) [K.IsGE n], (F.obj K).IsGE n)
    (hG : ∀ (K : Plus C) (n : ℤ) [K.IsGE n], (G.obj K).IsGE n)
    (h : ∀ (I : C) [Injective I] (n : ℤ), IsIso (α.app ((Plus.singleFunctor C n).obj I)))
    (K : Plus C) : IsIso (α.app K) := by
  have key (i : ℤ) (r : ℕ) : ∀ (K : Plus C) (n : ℤ) [K.IsGE n],
      (i < n + r → Mono ((Plus.homologyFunctor D i).map (α.app K))) ∧
        (i + 1 < n + r → Epi ((Plus.homologyFunctor D i).map (α.app K))) := by
    induction r with
    | zero =>
      intro K n _
      have := hF K n
      have := hG K n
      exact ⟨fun hi ↦ ⟨fun _ _ _ ↦ (Plus.isZero_homology_of_isGE _ n i (by lia)).eq_of_tgt _ _⟩,
        fun hi ↦ ⟨fun _ _ _ ↦ (Plus.isZero_homology_of_isGE _ n i (by lia)).eq_of_src _ _⟩⟩
    | succ r ih =>
      intro K n _
      obtain ⟨I, _, E, _, a, b, c, hT⟩ := exists_triangle_injective K n
      let β := Functor.whiskerRight α (Plus.homologyFunctor D i)
      have h₀ : IsIso (α.app (((Plus.singleFunctor C n).obj I)⟦(-1 : ℤ)⟧)) :=
        (NatTrans.isIso_app_iff_of_iso α
          (((Plus.singleFunctors C).shiftIso (-1) (n + 1) n (by lia)).app I)).2 (h I (n + 1))
      have h₃ := h I n
      have h₀' : IsIso (β.app ((Triangle.mk a b c).obj₃⟦(-1 : ℤ)⟧)) :=
        Functor.map_isIso (Plus.homologyFunctor D i)
          (α.app (((Plus.singleFunctor C n).obj I)⟦(-1 : ℤ)⟧))
      have h₃' : IsIso (β.app (Triangle.mk a b c).obj₃) :=
        Functor.map_isIso (Plus.homologyFunctor D i) (α.app ((Plus.singleFunctor C n).obj I))
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have h₁ : Mono (β.app (Triangle.mk a b c).obj₁) := (ih E (n + 1)).1 (by lia)
        exact mono_app_obj₂ β hT
      · have h₁ : Epi (β.app (Triangle.mk a b c).obj₁) := (ih E (n + 1)).2 (by lia)
        have : (E⟦(1 : ℤ)⟧).IsGE n := Plus.TStructure.t.isGE_shift E (n + 1) 1 n
        have h₄ : Mono (β.app ((Triangle.mk a b c).obj₁⟦(1 : ℤ)⟧)) := (ih (E⟦(1 : ℤ)⟧) n).1 (by lia)
        exact epi_app_obj₂ β hT
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (Plus.isGE_ι_obj_iff K n).1 hn
  rw [Plus.isIso_iff]
  intro i
  have h₁ := (key i (i + 2 - n).toNat K n).1 (by lia)
  have h₂ := (key i (i + 2 - n).toNat K n).2 (by lia)
  exact isIso_of_mono_of_epi _

end Injective

end EtaleDuality
