import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Linear

/-!
# Extensions in a localisation of complexes at quasi-isomorphisms

Let `L` be a localisation of the nerve of complexes in a linear Grothendieck abelian category at
quasi-isomorphisms, with values in a stable infinity-category, `H` the functor it gives on
complexes to the homotopy category, and `K` a complex isomorphic to an object `M` in degree `0`.
The maps from `H K` to its shift by `n` are `Ext^n(M, M)`, scalars acting by the images of the
multiples of the identity of `K`, and there are none if `n` is negative.

## Main results

* `InfinityCat.exists_ext_equiv_of_isLocalizationAt`: the extensions.
* `InfinityCat.subsingleton_hom_shift_of_isLocalizationAt`: negative degrees.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityFoundations
open CategoryTheory.Abelian
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  {C : SSet.{u + 1}} [Quasicategory C] (hC : IsStableCategory C)
  [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  {L : nerve (CochainComplex A ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
  {H : CochainComplex A ℤ ⥤ hoFunctor.obj C}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
  {K : CochainComplex A ℤ} {M : A}
  (e : K ≅ (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)

include hC φ hL hH in
/-- The maps between the value at a complex and its shift are those in the derived category. -/
theorem exists_hom_shift_addEquiv [HasDerivedCategory.{u + 1} A] (N : CochainComplex A ℤ)
    (n : ℤ) :
    ∃ α : (H.obj N ⟶ (H.obj N)⟦n⟧) ≃+
        (DerivedCategory.Q.obj N ⟶ (DerivedCategory.Q.obj N)⟦n⟧),
      ∀ (g : N ⟶ N) f, α (H.map g ≫ f) = DerivedCategory.Q.map g ≫ α f := by
  obtain ⟨E, ⟨θ'⟩, hE⟩ := exists_derived_equivalence_of_isLocalizationAt hL
  let θ : DerivedCategory.Q ⋙ E.functor ≅ H := θ' ≪≫ eqToIso hH
  obtain ⟨a⟩ := (isShift_iff φ hC n _ _).1 (isShift_app_of_derived_iso.{u + 1, u} hC hL
    ((DerivedCategory.Q.commShiftIso n).app N))
  have hobj : ∀ Z, (hoObj (L.app (op ⦋0⦌) (ComposableArrows.mk₀ Z)) : hoFunctor.obj C) =
      H.obj Z := fun Z => by subst hH; rfl
  let b : (H.obj N)⟦n⟧ ≅ E.functor.obj ((DerivedCategory.Q.obj N)⟦n⟧) :=
    eqToIso (by rw [hobj]) ≪≫ a ≪≫ eqToIso (hobj _) ≪≫
      (θ.app (N⟦n⟧)).symm ≪≫ E.functor.mapIso ((DerivedCategory.Q.commShiftIso n).app N)
  let F := E.fullyFaithfulFunctor
  let α : (H.obj N ⟶ (H.obj N)⟦n⟧) ≃
      (DerivedCategory.Q.obj N ⟶ (DerivedCategory.Q.obj N)⟦n⟧) :=
    (Iso.homCongr (θ.app N).symm b).trans F.homEquiv.symm
  have hα : ∀ f, E.functor.map (α f) = θ.hom.app N ≫ f ≫ b.hom := fun f => F.map_preimage _
  refine ⟨AddEquiv.mk' α fun f g => F.map_injective ?_, fun g f => F.map_injective ?_⟩
  · simp only [hα, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · change E.functor.map (α (H.map g ≫ f)) = E.functor.map (DerivedCategory.Q.map g ≫ α f)
    rw [Functor.map_comp, hα, hα, Category.assoc]
    exact ((θ.hom.naturality_assoc g) _).symm

include hC φ hL hH e in
/-- **The maps to a shift are the extensions**, scalars acting by multiples of the identity. -/
theorem exists_ext_equiv_of_isLocalizationAt {R : Type u} [Ring R] [Linear R A] [HasExt.{u} A]
    (n : ℕ) :
    ∃ β : (H.obj K ⟶ (H.obj K)⟦(n : ℤ)⟧) ≃+ Ext M M n,
      ∀ (r : R) f, β (H.map (r • 𝟙 K) ≫ f) = r • β f := by
  let := HasDerivedCategory.standard A
  obtain ⟨α, hα⟩ := exists_hom_shift_addEquiv hC φ hL hH K (n : ℤ)
  let b : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor A 0).obj M :=
    DerivedCategory.Q.mapIso e ≪≫
      ((SingleFunctors.evaluation _ _ 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso A)).symm.app M
  let c : (DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj K)⟦(n : ℤ)⟧) ≃ₗ[R] Ext M M n :=
    (Linear.homCongr R b ((shiftFunctor _ (n : ℤ)).mapIso b)).trans Ext.homLinearEquiv.symm
  refine ⟨α.trans c.toAddEquiv, fun r f => ?_⟩
  change c (α (H.map (r • 𝟙 K) ≫ f)) = r • c (α f)
  rw [hα, ← map_smul, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Category.id_comp]

include hC φ hL hH e in
/-- **There are no maps to a negative shift.** -/
theorem subsingleton_hom_shift_of_isLocalizationAt {n : ℤ} (hn : n < 0) :
    Subsingleton (H.obj K ⟶ (H.obj K)⟦n⟧) := by
  let := HasDerivedCategory.standard A
  obtain ⟨α, -⟩ := exists_hom_shift_addEquiv hC φ hL hH K n
  let b : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor A 0).obj M :=
    DerivedCategory.Q.mapIso e ≪≫
      ((SingleFunctors.evaluation _ _ 0).mapIso
        (DerivedCategory.singleFunctorsPostcompQIso A)).symm.app M
  have : Subsingleton ((DerivedCategory.singleFunctor A 0).obj M ⟶
      ((DerivedCategory.singleFunctor A 0).obj M)⟦n⟧) := by
    have := DerivedCategory.TStructure.t.isGE_shift
      ((DerivedCategory.singleFunctor A 0).obj M) 0 n (-n) (add_neg_cancel n)
    exact subsingleton_of_forall_eq 0 fun g =>
      DerivedCategory.TStructure.t.zero g 0 (-n) (by omega)
  exact (α.toEquiv.trans (Iso.homCongr b ((shiftFunctor _ n).mapIso b))).subsingleton

end InfinityCat

end
