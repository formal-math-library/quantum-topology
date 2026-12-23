import Canon.Lemmas.Algebra.Homology.DerivedCategory.InjectiveTarget
import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.CategoryTheory.Abelian.NoetherianColimit
import Canon.Lemmas.CategoryTheory.Triangulated.FiniteHom

/-!
# Noetherian objects with finitely many morphisms to a complex

Let `K` be a bounded below complex in an abelian category. If the noetherian objects with finitely
many morphisms to every shift of `K` separate morphisms, then all noetherian objects have this
property.
-/

namespace DerivedCategory.Plus

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- If the noetherian objects with finitely many morphisms to the shifts of a complex `K` separate
morphisms, then all noetherian objects have finitely many morphisms to the shifts of `K`. -/
theorem finiteHomTo_single_of_isSeparating {K : Plus C}
    (h : (isNoetherianObject ⊓ (finiteHomTo K).inverseImage (singleFunctor C 0)).IsSeparating)
    (X : C) (hX : isNoetherianObject X) : finiteHomTo K ((singleFunctor C 0).obj X) := by
  let P := isNoetherianObject ⊓ (finiteHomTo K).inverseImage (singleFunctor C 0)
  have : P.ContainsZero := ⟨_, isZero_zero C, isNoetherianObject.prop_of_isZero (isZero_zero C),
    (finiteHomTo K).prop_of_isZero ((singleFunctor C 0).map_isZero (isZero_zero C))⟩
  have : P.IsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ ↦
    ⟨isNoetherianObject.prop_X₂_of_shortExact hS h₁.1 h₃.1,
      (finiteHomTo K).ext_of_isTriangulatedClosed₂ _
        (ComplementaryLemmas.CohomologicalFunctor.singleTriangle_distinguished hS) h₁.2 h₃.2⟩⟩
  obtain ⟨a, ha⟩ := K.property
  have ha : K.IsGE a := ⟨ha.1⟩
  suffices H : ∀ (m : ℕ) (X : C), isNoetherianObject X → ∀ n < a + m,
      Finite ((singleFunctor C 0).obj X ⟶ K⟦n⟧) from
    fun n ↦ H (n + 1 - a).toNat X hX n (by lia)
  intro m
  clear hX
  induction m with
  | zero =>
    refine fun X _ n hn ↦ @Finite.of_subsingleton _ (subsingleton_of_forall_eq 0 fun f ↦ ?_)
    have : (K⟦n⟧).IsGE (a - n) := TStructure.t.isGE_shift K a n _ (by lia)
    exact TStructure.t.zero f 0 (a - n) (by lia)
  | succ m ih =>
    intro X hX n hn
    have : IsNoetherianObject X := ⟨hX⟩
    obtain ⟨G, q, hG, hq⟩ := exists_epi_of_isSeparating (P := P) h (𝟙 X)
    have hS := FurtherTheory.shortExact_kernel (q ≫ 𝟙 X)
    let T := ComplementaryLemmas.CohomologicalFunctor.singleTriangle hS
    have : Finite (T.obj₁⟦(1 : ℤ)⟧ ⟶ K⟦n⟧) := finite_hom_shift
      (ih _ (isNoetherianObject.prop_of_mono (kernel.ι (q ≫ 𝟙 X)) hG.1) (n - 1) (by lia))
    have : Finite (T.obj₂ ⟶ K⟦n⟧) := hG.2 n
    exact finite_of_ker_le_range (f := Preadditive.leftComp (K⟦n⟧) T.mor₃)
      (g := Preadditive.leftComp (K⟦n⟧) T.mor₂) fun f hf ↦ by
        obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T
          (ComplementaryLemmas.CohomologicalFunctor.singleTriangle_distinguished hS) f hf
        exact ⟨g, hg.symm⟩

/-- A class of complexes has finitely many morphisms to the shifts of an injective object if their
cohomology has finitely many morphisms to this object. -/
theorem finiteHomFrom_single_of_injective {I : C} [Injective I] {c : ObjectProperty (Plus C)}
    (h : ∀ L, c L → ∀ n, Finite ((homologyFunctor C n).obj L ⟶ I)) :
    finiteHomFrom c ((singleFunctor C 0).obj I) := fun L hL n ↦
  have : Finite ((homologyFunctor C (-n)).obj L ⟶ (𝟭 C).obj I) := h L hL (-n)
  have : Finite (L ⟶ (singleFunctor C (-n)).obj I) := .of_injective _ (bijective_map_single L).1
  .of_equiv (L ⟶ (singleFunctor C (-n)).obj I) <|
    (Iso.refl L).homCongr (((singleFunctors C).shiftIso n (-n) 0 (by lia)).symm.app I)

/-- There are finitely many extensions if there are finitely many morphisms of complexes. -/
theorem finite_ext [HasExt C] {X Y : C}
    (h : finiteHomTo ((singleFunctor C 0).obj Y) ((singleFunctor C 0).obj X)) (n : ℕ) :
    Finite (Abelian.Ext X Y n) :=
  have := h n
  let F := Functor.FullyFaithful.ofFullyFaithful (ι (C := C))
  .of_equiv ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦(n : ℤ)⟧) <|
    (F.homEquiv.trans ((Iso.refl _).homCongr ((ι.commShiftIso (n : ℤ)).app _))).trans
      Abelian.Ext.homEquiv.symm

end DerivedCategory.Plus
