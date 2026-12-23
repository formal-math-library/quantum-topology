import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Inverse images of triangulated properties without a triangulated functor

Let a functor `G` of complexes respect quasi-isomorphisms and send degreewise split short exact
sequences to short exact ones, let `H` be triangulated and let `F` be induced by `G` and `H` on
derived categories. Then the inverse image along `F` of a triangulated property is triangulated.
For the partial functors of a bifunctor of complexes, such as a tensor product over a field, this
reduces a property of the values on bounded complexes to single objects in each variable.

## Main results

* `CategoryTheory.sectLFactors`, `CategoryTheory.sectRFactors`
* `DerivedCategory.isTriangulated_inverseImage`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated HomologicalComplex ZeroObject

universe w w' v v' v'' u u' u''

namespace CategoryTheory

variable {A A' B B' T : Type*} [Category A] [Category A'] [Category B] [Category B'] [Category T]
  {QA : A ⥤ A'} {QB : B ⥤ B'} {F : A' × B' ⥤ T} {G : A × B ⥤ T}

/-- A factorisation of a bifunctor gives one of each partial functor in the first variable. -/
def sectLFactors (e : QA.prod QB ⋙ F ≅ G) {b : B} {b' : B'} (i : QB.obj b ≅ b') :
    QA ⋙ Prod.sectL _ b' ⋙ F ≅ Prod.sectL _ b ⋙ G :=
  NatIso.ofComponents (fun a => F.mapIso (Iso.prod (Iso.refl _) i.symm) ≪≫ e.app (a, b))
    fun {a a₁} f => by
      have h := e.hom.naturality (show (a, b) ⟶ (a₁, b) from (f, 𝟙 b))
      change F.map (show (QA.obj a, b') ⟶ (QA.obj a₁, b') from (QA.map f, 𝟙 b')) ≫
          F.map (show (QA.obj a₁, b') ⟶ (QA.obj a₁, QB.obj b) from (𝟙 _, i.inv)) ≫
            e.hom.app (a₁, b) =
        (F.map (show (QA.obj a, b') ⟶ (QA.obj a, QB.obj b) from (𝟙 _, i.inv)) ≫ e.hom.app (a, b)) ≫ G.map (show (a, b) ⟶ (a₁, b) from (f, 𝟙 b))
      change F.map (show (QA.obj a, QB.obj b) ⟶ (QA.obj a₁, QB.obj b) from
        (QA.map f, QB.map (𝟙 b))) ≫ e.hom.app (a₁, b) =
        e.hom.app (a, b) ≫ G.map (show (a, b) ⟶ (a₁, b) from (f, 𝟙 b)) at h
      rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      congr 2
      exact Prod.ext (by simp) (by simp)

/-- A factorisation of a bifunctor gives one of each partial functor in the second variable. -/
def sectRFactors (e : QA.prod QB ⋙ F ≅ G) {a : A} {a' : A'} (i : QA.obj a ≅ a') :
    QB ⋙ Prod.sectR a' _ ⋙ F ≅ Prod.sectR a _ ⋙ G :=
  NatIso.ofComponents (fun b => F.mapIso (Iso.prod i.symm (Iso.refl _)) ≪≫ e.app (a, b))
    fun {b b₁} f => by
      have h := e.hom.naturality (show (a, b) ⟶ (a, b₁) from (𝟙 a, f))
      change F.map (show (a', QB.obj b) ⟶ (a', QB.obj b₁) from (𝟙 a', QB.map f)) ≫
          F.map (show (a', QB.obj b₁) ⟶ (QA.obj a, QB.obj b₁) from (i.inv, 𝟙 _)) ≫
            e.hom.app (a, b₁) =
        (F.map (show (a', QB.obj b) ⟶ (QA.obj a, QB.obj b) from (i.inv, 𝟙 _)) ≫ e.hom.app (a, b)) ≫
          G.map (show (a, b) ⟶ (a, b₁) from (𝟙 a, f))
      change F.map (show (QA.obj a, QB.obj b) ⟶ (QA.obj a, QB.obj b₁) from
        (QA.map (𝟙 a), QB.map f)) ≫ e.hom.app (a, b₁) =
        e.hom.app (a, b) ≫ G.map (show (a, b) ⟶ (a, b₁) from (𝟙 a, f)) at h
      rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      congr 2
      exact Prod.ext (by simp) (by simp)

end CategoryTheory

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory.{w'} E]
  {T : Type u''} [Category.{v''} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {G : CochainComplex C ℤ ⥤ CochainComplex E ℤ} [G.PreservesZeroMorphisms]
  (hqis : ∀ ⦃K L : CochainComplex C ℤ⦄ (φ : K ⟶ L), QuasiIso φ → QuasiIso (G.map φ))
  (hsplit : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ n, (S.map (eval C (ComplexShape.up ℤ) n)).Splitting) → (S.map G).ShortExact)
  (H : DerivedCategory E ⥤ T) [H.CommShift ℤ] [H.IsTriangulated]
  {F : DerivedCategory C ⥤ T} (e : Q ⋙ F ≅ (G ⋙ Q) ⋙ H)

omit [HasDerivedCategory.{w} C] in
include hsplit in
/-- The triangle of the values on a mapping cone. -/
theorem exists_distinguished_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    ∃ (f : H.obj (Q.obj (G.obj L)) ⟶ H.obj (Q.obj (G.obj (CochainComplex.mappingCone φ))))
      (g : H.obj (Q.obj (G.obj (CochainComplex.mappingCone φ))) ⟶ H.obj (Q.obj (G.obj (K⟦(1 : ℤ)⟧))))
      (δ : H.obj (Q.obj (G.obj (K⟦(1 : ℤ)⟧))) ⟶ (H.obj (Q.obj (G.obj L)))⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang T :=
  ⟨_, _, _, H.map_distinguished _ (triangleOfSES_distinguished (hsplit _
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ)))⟩

include hqis hsplit e in
/-- The inverse image of a triangulated property is triangulated. -/
theorem isTriangulated_inverseImage (P : ObjectProperty T) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : (P.inverseImage F).IsTriangulated := by
  have hzero : IsZero (H.obj (Q.obj (G.obj 0))) :=
    H.map_isZero (Q.map_isZero (G.map_isZero (isZero_zero _)))
  have hQ : ∀ X : DerivedCategory C, ∃ K, Nonempty (F.obj X ≅ H.obj (Q.obj (G.obj K))) ∧
      Nonempty (Q.obj K ≅ X) := fun X =>
    ⟨Q.objPreimage X, ⟨F.mapIso (Q.objObjPreimageIso X).symm ≪≫ e.app _⟩,
      ⟨Q.objObjPreimageIso X⟩⟩
  have hacyclic : ∀ K : CochainComplex C ℤ,
      IsZero (H.obj (Q.obj (G.obj (CochainComplex.mappingCone (𝟙 K))))) := fun K => by
    have hK : QuasiIso (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0) :=
      (isIso_Q_map_iff_quasiIso (C := C) _).1 (IsZero.isIso
        (Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 K))
          (inferInstanceAs (IsIso (Q.map (𝟙 K))))) (Q.map_isZero (isZero_zero _)) _)
    have := hqis _ hK
    exact hzero.of_iso (H.mapIso (asIso (Q.map (G.map
      (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0)))))
  have hshift : ∀ X : DerivedCategory C, Nonempty (F.obj (X⟦(1 : ℤ)⟧) ≅ (F.obj X)⟦(1 : ℤ)⟧) :=
    fun X => by
      obtain ⟨K, ⟨eK⟩, ⟨eX⟩⟩ := hQ X
      obtain ⟨f, g, δ, hδ⟩ := exists_distinguished_mappingCone hsplit H (𝟙 K)
      have : IsIso (Triangle.mk f g δ).mor₃ :=
        (Triangle.isZero₂_iff_isIso₃ _ hδ).1 (hacyclic K)
      exact ⟨F.mapIso ((shiftFunctor _ (1 : ℤ)).mapIso eX.symm ≪≫
        ((Q.commShiftIso (1 : ℤ)).app K).symm) ≪≫ e.app (K⟦(1 : ℤ)⟧) ≪≫
        @asIso _ _ _ _ δ this ≪≫ (shiftFunctor T (1 : ℤ)).mapIso eK.symm⟩
  have hiff : ∀ X : DerivedCategory C, P (F.obj (X⟦(1 : ℤ)⟧)) ↔ P (F.obj X) := fun X => by
    refine (P.prop_iff_of_iso (hshift X).some).trans
      ⟨fun h => P.prop_of_iso ((shiftEquiv T (1 : ℤ)).unitIso.app (F.obj X)).symm
        (P.le_shift (-1 : ℤ) _ h), fun h => P.le_shift (1 : ℤ) _ h⟩
  have hall : ∀ (n : ℤ) (X : DerivedCategory C), P (F.obj X) → P (F.obj (X⟦n⟧)) := by
    intro n
    induction n with
    | zero => exact fun X h => P.prop_of_iso (F.mapIso ((shiftFunctorZero _ ℤ).app X).symm) h
    | succ i hi =>
      exact fun X h => P.prop_of_iso
        (F.mapIso ((shiftFunctorAdd' (DerivedCategory C) (i : ℤ) 1 _ rfl).app X).symm)
        ((hiff _).2 (hi X h))
    | pred i hi =>
      exact fun X h => (hiff _).1 (P.prop_of_iso (F.mapIso
        ((shiftFunctorAdd' (DerivedCategory C) (-(i : ℤ) - 1) 1 (-(i : ℤ)) (by omega)).app X))
          (hi X h))
  exact
    { exists_zero := ⟨Q.obj 0, Q.map_isZero (isZero_zero _),
        P.prop_of_iso (e.app 0).symm (P.prop_of_isZero hzero)⟩
      isStableUnderShiftBy := fun n => ⟨fun X h => hall n X h⟩
      ext₂' := fun S hS h₁ h₃ => ObjectProperty.le_isoClosure _ _ (by
        obtain ⟨K, L, φ, ⟨ε⟩⟩ := (mem_distTriang_iff S).1 hS
        obtain ⟨f, g, δ, hδ⟩ := exists_distinguished_mappingCone hsplit H φ
        have hK : P (H.obj (Q.obj (G.obj (K⟦(1 : ℤ)⟧)))) :=
          P.prop_of_iso (F.mapIso ((Q.commShiftIso (1 : ℤ)).app K).symm ≪≫ e.app (K⟦(1 : ℤ)⟧))
            ((hiff (Q.obj K)).2 (P.prop_of_iso (F.mapIso (Triangle.π₁.mapIso ε)) h₁))
        have hC : P (H.obj (Q.obj (G.obj (CochainComplex.mappingCone φ)))) :=
          P.prop_of_iso (F.mapIso (Triangle.π₃.mapIso ε) ≪≫ e.app _) h₃
        exact P.prop_of_iso ((e.app L).symm ≪≫ F.mapIso (Triangle.π₂.mapIso ε).symm)
          (P.ext_of_isTriangulatedClosed₁ _ hδ hC hK)) }

end DerivedCategory
