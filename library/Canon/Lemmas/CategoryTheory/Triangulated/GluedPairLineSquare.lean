import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairSmall
import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallGenerated

/-!
# Glued pairs shaped like projective lines in strictly commuting squares

A glued pair with strict agreement, a functor into it and coordinates on the parts which are
inverse on the intersection has the two twists as compact generators, so the functor has a left
adjoint as soon as the objects of classes are represented.  In a strictly commuting diagram of two
such pairs which keeps the representing arrows and sends coordinates to coordinates, all universal
arrows are kept.

## Main definitions and results

* `CategoryTheory.Triangulated.GluedPair.IsLineAt`: the shape.
* `CategoryTheory.Triangulated.GluedPair.IsLineAt.exists_lineGenerators`: generators.
* `CategoryTheory.Triangulated.GluedPair.IsLineGenerators.isUniversalArrowTo_map`: changes of base.
-/

universe w

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive D] [Preadditive E]

/-- Polynomiality only depends on the functor and the object up to equality. -/
theorem PolynomialAt.of_eq {G G' : D ⥤ E} [G.Additive] [G'.Additive] (hG : G = G') {U U' : D}
    (hU : U = U') {t : End (G.obj U)} {t' : End (G'.obj U')}
    (ht : t' = eqToHom (by rw [hG, hU]) ≫ (t : G.obj U ⟶ G.obj U) ≫ eqToHom (by rw [hG, hU]))
    (h : G.PolynomialAt t) : G'.PolynomialAt t' := by
  subst hG hU
  obtain rfl : t' = t := by simpa using ht
  exact h

/-- Localisation only depends on the object up to equality. -/
theorem LocalizesAt.of_eq {F : D ⥤ E} {X X' : D} (hX : X = X') {a : End X} {a' : End X'}
    (ha : a' = eqToHom hX.symm ≫ (a : X ⟶ X) ≫ eqToHom hX) (h : F.LocalizesAt a) :
    F.LocalizesAt a' := by
  subst hX
  obtain rfl : a' = a := by simpa using ha
  exact h

omit [Preadditive D] [Preadditive E] in
/-- In a commutative square of functors the images of a conjugate agree up to equalities. -/
theorem map_conj_of_eq {C' D' : Type*} [Category* C'] [Category* D'] {B : C ⥤ D} {B' : C' ⥤ D'}
    {w : C ⥤ C'} {w' : D ⥤ D'} (h : w ⋙ B' = B ⋙ w') {X Y : C} {X' Y' : C'} (f : X ⟶ Y)
    (e : X' = w.obj X) (e' : w.obj Y = Y') :
    B'.map (eqToHom e ≫ w.map f ≫ eqToHom e') =
      eqToHom ((congrArg B'.obj e).trans (Functor.congr_obj h X)) ≫ w'.map (B.map f) ≫
        eqToHom ((Functor.congr_obj h Y).symm.trans (congrArg B'.obj e')) := by
  subst e e'
  simpa using Functor.congr_hom h f

omit [Preadditive D] [Preadditive E] in
/-- Arrows with images agreeing up to equalities are pushed to such arrows. -/
theorem agree_conj_of_eq {C₁ C' C₁' D' : Type*} [Category* C₁] [Category* C'] [Category* C₁']
    [Category* D'] {B : C ⥤ D} {B₁ : C₁ ⥤ D} {B' : C' ⥤ D'} {B₁' : C₁' ⥤ D'} {w₀ : C ⥤ C'}
    {w₁ : C₁ ⥤ C₁'} {w : D ⥤ D'} (h₀ : w₀ ⋙ B' = B ⋙ w) (h₁ : w₁ ⋙ B₁' = B₁ ⋙ w) {X Y : C}
    {X₁ Y₁ : C₁} {X' Y' : C'} {X₁' Y₁' : C₁'} {f₀ : X ⟶ Y} {f₁ : X₁ ⟶ Y₁}
    {cY : B.obj Y = B₁.obj Y₁} {cX : B.obj X = B₁.obj X₁}
    (hf : B.map f₀ ≫ eqToHom cY = eqToHom cX ≫ B₁.map f₁)
    (e : X' = w₀.obj X) (e' : w₀.obj Y = Y') (e₁ : X₁' = w₁.obj X₁) (e₁' : w₁.obj Y₁ = Y₁')
    {cY' : B'.obj Y' = B₁'.obj Y₁'} {cX' : B'.obj X' = B₁'.obj X₁'} :
    B'.map (eqToHom e ≫ w₀.map f₀ ≫ eqToHom e') ≫ eqToHom cY' =
      eqToHom cX' ≫ B₁'.map (eqToHom e₁ ≫ w₁.map f₁ ≫ eqToHom e₁') := by
  have hf' : B.map f₀ = eqToHom cX ≫ B₁.map f₁ ≫ eqToHom cY.symm := by
    rw [← reassoc_of% hf]
    simp
  rw [map_conj_of_eq h₀, map_conj_of_eq h₁, hf']
  simp [eqToHom_map]

omit [Preadditive D] [Preadditive E] in
/-- Universal arrows do not change under equalities of their ends. -/
theorem IsUniversalArrowTo.conj_eq {G : C ⥤ D} {M M' : D} {N N' : C} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) (e : M' = M) (e' : N = N') {e'' : G.obj N = G.obj N'} :
    G.IsUniversalArrowTo (eqToHom e ≫ η ≫ eqToHom e'') := by
  subst e e'
  simpa using hη

end CategoryTheory.Functor

namespace CategoryTheory.Triangulated

open Category Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C]
  {C₀ : Type*} [Category* C₀] [Preadditive C₀] {C₁ : Type*} [Category* C₁] [Preadditive C₁]
  {C₀₁ : Type*} [Category* C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type*} [Category* E₀] [Preadditive E₀] {E₁ : Type*} [Category* E₁] [Preadditive E₁]
  {E₀₁ : Type*} [Category* E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}
  [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive]
  [Q₀₁.Additive] [S₀.Additive] [S₁.Additive]
  {D : Type*} [Category* D] [Preadditive D] {F : D ⥤ C} [F.Additive] {U : D}

namespace GluedPair

variable (P : GluedPair R₀ R₁ S₀ S₁) (ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀) (ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁)

/-- A glued pair with strict agreement and coordinates shaped like those of a projective line. -/
structure IsLineAt (F : D ⥤ C) [F.Additive] (U : D) (t : End ((F ⋙ R₀ ⋙ Q₀).obj U))
    (s : End ((F ⋙ R₁ ⋙ Q₁).obj U)) : Prop where
  chartIso_eq : ∀ X, ∃ e, (P.chartIso ν₀ ν₁ X).hom = eqToHom e
  inverse : B₀.map t ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom ≫ B₁.map s =
    (P.chartIso ν₀ ν₁ (F.obj U)).hom
  poly₀ : (F ⋙ R₀ ⋙ Q₀).PolynomialAt t
  poly₁ : (F ⋙ R₁ ⋙ Q₁).PolynomialAt s
  localizes₀ : B₀.LocalizesAt t
  localizes₁ : B₁.LocalizesAt s

omit [Q₀₁.Additive] [S₀.Additive] [S₁.Additive] [Preadditive C₀₁] [B₀.Additive] [B₁.Additive] in
/-- Coordinates with inverse images give a line. -/
theorem IsLineAt.of_comp_eq_id {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)}
    {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)}
    (hP : ∀ X, ∃ e, (P.chartIso ν₀ ν₁ X).hom = eqToHom e)
    (poly₀ : (F ⋙ R₀ ⋙ Q₀).PolynomialAt t) (poly₁ : (F ⋙ R₁ ⋙ Q₁).PolynomialAt s)
    (localizes₀ : B₀.LocalizesAt t) (localizes₁ : B₁.LocalizesAt s) {O : E₀₁}
    (d₀ : B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) = O) (d₁ : B₁.obj ((F ⋙ R₁ ⋙ Q₁).obj U) = O)
    {x y : O ⟶ O} (hx : B₀.map t = eqToHom d₀ ≫ x ≫ eqToHom d₀.symm)
    (hy : B₁.map s = eqToHom d₁ ≫ y ≫ eqToHom d₁.symm) (h : x ≫ y = 𝟙 O) :
    P.IsLineAt ν₀ ν₁ F U t s := by
  refine ⟨hP, ?_, poly₀, poly₁, localizes₀, localizes₁⟩
  obtain ⟨e, he⟩ := hP (F.obj U)
  rw [hx, hy, he]
  simp [reassoc_of% h]

omit [Preadditive C] [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₀]
  [Preadditive E₁] [Preadditive E₀₁] [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive]
  [Q₀.Additive] [Q₁.Additive] [Q₀₁.Additive] [S₀.Additive] [S₁.Additive] in
/-- With strict agreements the values agree strictly on the intersection. -/
theorem exists_chartIso_eqToHom (hP : ∀ M, ∃ e, P.iso M = eqToIso e)
    (h₀ : S₀ ⋙ Q₀₁ = Q₀ ⋙ B₀) (h₁ : S₁ ⋙ Q₀₁ = Q₁ ⋙ B₁) (X : C) :
    ∃ e, (P.chartIso (eqToIso h₀) (eqToIso h₁) X).hom = eqToHom e := by
  obtain ⟨e, he⟩ := hP X
  refine ⟨(Functor.congr_obj h₀ _).symm.trans ((congrArg Q₀₁.obj e).trans
    (Functor.congr_obj h₁ _)), ?_⟩
  simp [chartIso, he, eqToHom_map]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [S₁.IsTriangulated]
  [HasShift D ℤ] [F.CommShift ℤ]

variable {P ν₀ ν₁} {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)}

/-- The two twists, the universal arrow out of the second and the vanishing on the first. -/
structure IsLineGenerators (P : GluedPair R₀ R₁ S₀ S₁) (ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀)
    (ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁) (F : D ⥤ C) [F.Additive] (t : End ((F ⋙ R₀ ⋙ Q₀).obj U))
    [IsIso (B₀.map t)] (G G' : C) (η : G' ⟶ F.obj U) : Prop where
  twist₀ : ∃ g₀ g₁, P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 0) G g₀ g₁
  twist₁ : ∃ g₀ g₁, P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G' g₀ g₁ ∧
    g₀ ≫ Q₀.map (R₀.map η) = 𝟙 _
  universal : F.IsUniversalArrowTo η
  eq_zero : ∀ (W : D) (f : G ⟶ F.obj W), f = 0

omit [S₀.CommShift ℤ] in
/-- **The generators exist** when the objects of classes are represented, also on the
intersection. -/
theorem IsLineAt.exists_lineGenerators (hL : P.IsLineAt ν₀ ν₁ F U t s) [IsIso (B₀.map t)]
    {X₀ : C₀} {X₁ : C₁} {e₀ : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj X₀}
    {e₁ : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj X₁} (h₀ : Q₀.IsUniversalArrowTo e₀)
    (h₁ : Q₁.IsUniversalArrowTo e₁)
    (h₀' : Q₀₁.IsUniversalArrowTo (B₀.map e₀ ≫ ν₀.inv.app X₀))
    (h₁' : Q₀₁.IsUniversalArrowTo (B₁.map e₁ ≫ ν₁.inv.app X₁)) :
    ∃ G G' η, IsLineGenerators P ν₀ ν₁ F t G G' η := by
  obtain ⟨G, a₀, a₁, hG⟩ := P.exists_isTwist ν₀ ν₁ h₀ h₁ h₀' h₁' (P.lineTwist ν₀ ν₁ F t 0)
  obtain ⟨G', b₀, b₁, hG'⟩ := P.exists_isTwist ν₀ ν₁ h₀ h₁ h₀' h₁' (P.lineTwist ν₀ ν₁ F t 1)
  obtain ⟨η, c₀, c₁⟩ := P.exists_arrow_classes ν₀ ν₁ F hG'
  exact ⟨G, G', η, ⟨_, _, hG⟩, ⟨_, _, hG', c₀⟩,
    P.isUniversalArrowTo_of_classes ν₀ ν₁ F hL.inverse hL.poly₀ hL.localizes₀ hL.poly₁ hG' c₀ c₁,
    fun _ f => P.eq_zero_of_lineTwist_zero ν₀ ν₁ F hL.inverse hL.poly₀ hL.localizes₀ hL.poly₁
      hG f⟩

variable [IsIso (B₀.map t)] {G G' : C} {η : G' ⟶ F.obj U}

omit [S₀.CommShift ℤ] [HasShift D ℤ] [F.CommShift ℤ] in
/-- The generators detect zero objects when the classes detect the parts. -/
theorem IsLineGenerators.isZero (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : IsLineGenerators P ν₀ ν₁ F t G G' η)
    (hd₀ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj (X⟦n⟧))), x = 0) →
      IsZero (R₀.obj X))
    (hd₁ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj (X⟦n⟧))), x = 0) →
      IsZero (R₁.obj X))
    (X : C) (hX : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) (hX' : ∀ (n : ℤ) (f : G'⟦n⟧ ⟶ X), f = 0) :
    IsZero X := by
  obtain ⟨_, _, h⟩ := hG.twist₀
  obtain ⟨_, _, h', -⟩ := hG.twist₁
  exact P.isZero_of_lineTwists ν₀ ν₁ F hL.inverse hL.localizes₀ hL.localizes₁ hd₀ hd₁ h h' hX hX'

omit [Preadditive D] [F.Additive] [HasShift D ℤ] [F.CommShift ℤ] [R₀.Additive] [R₁.Additive]
  [Q₀.Additive] [Q₁.Additive] [Q₀₁.Additive] in
/-- Morphisms out of translates of a twist form small sets. -/
theorem IsTwist.small_hom_shift [LocallySmall.{w} E₀] [LocallySmall.{w} E₁]
    [LocallySmall.{w} E₀₁] {O₀ : E₀} {O₁ : E₁} {τ : B₀.obj O₀ ⟶ B₁.obj O₁} {g₀ g₁}
    (hG : P.IsTwist ν₀ ν₁ τ G g₀ g₁) (n : ℤ) (Y : C) : Small.{w} (G⟦n⟧ ⟶ Y) := by
  have h₀ : ∀ Z, Small.{w} (R₀.obj G ⟶ R₀.obj Z) := fun Z =>
    small_of_injective (hG.universal₀ _).1
  have h₁ : ∀ Z, Small.{w} (R₁.obj G ⟶ R₁.obj Z) := fun Z =>
    small_of_injective (hG.universal₁ _).1
  have h₀₁ : ∀ W, Small.{w} (S₀.obj (R₀.obj G) ⟶ W) := fun W =>
    small_of_injective (hG.universal₀₁ _).1
  have : ∀ Z, Small.{w} (G ⟶ Z) := fun Z => by
    have : Small.{w} (S₀.obj (R₀.obj (G⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj Z)) := by
      let ε := ((R₀ ⋙ S₀).commShiftIso (1 : ℤ)).app G
      let δ := (shiftFunctorCompIsoId C₀₁ (1 : ℤ) (-1) (by omega)).app (S₀.obj (R₀.obj G))
      let φ : (S₀.obj (R₀.obj (G⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj Z)) →
          (S₀.obj (R₀.obj G) ⟶ (S₁.obj (R₁.obj Z))⟦(-1 : ℤ)⟧) :=
        fun f => δ.inv ≫ (shiftFunctor C₀₁ (-1 : ℤ)).map (ε.inv ≫ f)
      exact small_of_injective (f := φ) fun f f' h => (cancel_epi ε.inv).1
        ((shiftFunctor C₀₁ (-1 : ℤ)).map_injective ((cancel_epi δ.inv).1 h))
    exact P.small_hom G Z
  let δ := (shiftFunctorCompIsoId C n (-n) (by omega)).app G
  let φ : (G⟦n⟧ ⟶ Y) → (G ⟶ Y⟦-n⟧) := fun f => δ.inv ≫ (shiftFunctor C (-n)).map f
  exact small_of_injective (f := φ) fun f f' h =>
    (shiftFunctor C (-n)).map_injective ((cancel_epi δ.inv).1 h)

section Generate

variable [CategoryTheory.IsTriangulated C] [HasCoproducts.{w} C] [HasCoproducts.{w} C₀]
  [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁] [HasCoproducts.{w} E₀] [HasCoproducts.{w} E₁]
  [HasCoproducts.{w} E₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀₁]
  [LocallySmall.{w} E₀] [LocallySmall.{w} E₁] [LocallySmall.{w} E₀₁]

variable (U s) in
/-- The objects of classes are compact and detect the parts. -/
structure IsCompactDetecting (P : GluedPair R₀ R₁ S₀ S₁) (ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀)
    (F : D ⥤ C) : Prop where
  compact₀ : CompactThick.factorsFiniteSums.{w} E₀ ((F ⋙ R₀ ⋙ Q₀).obj U)
  compact₁ : CompactThick.factorsFiniteSums.{w} E₁ ((F ⋙ R₁ ⋙ Q₁).obj U)
  compact₀₁ : CompactThick.factorsFiniteSums.{w} E₀₁ (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U))
  detect₀ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj (X⟦n⟧))), x = 0) →
    IsZero (R₀.obj X)
  detect₁ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj (X⟦n⟧))), x = 0) →
    IsZero (R₁.obj X)

omit [HasShift D ℤ] [F.CommShift ℤ] in
/-- The generators are compact and give small sets of morphisms. -/
theorem IsLineGenerators.compact_and_small (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : IsLineGenerators P ν₀ ν₁ F t G G' η)
    (hC : IsCompactDetecting.{w} (Q₁ := Q₁) U P ν₀ F) :
    CompactThick.factorsFiniteSums.{w} C G ∧ CompactThick.factorsFiniteSums.{w} C G' ∧
      LocallySmall.{w} C := by
  obtain ⟨_, _, h⟩ := hG.twist₀
  obtain ⟨_, _, h', -⟩ := hG.twist₁
  have k := h.factorsFiniteSums hC.compact₀ hC.compact₁ hC.compact₀₁
  have k' := h'.factorsFiniteSums hC.compact₀ hC.compact₁ hC.compact₀₁
  refine ⟨k, k', ?_⟩
  let T : ULift.{w} (Fin 2) → C := fun i => ![G, G'] i.down
  have : ∀ (i : ULift.{w} (Fin 2)) (n : ℤ) (Y : C), Small.{w} ((T i)⟦n⟧ ⟶ Y) := fun ⟨i⟩ n Y => by
    fin_cases i
    · exact h.small_hom_shift n Y
    · exact h'.small_hom_shift n Y
  refine CompactLocalizing.locallySmall_of_compact_generators T (fun i n => ?_) fun X hX =>
    hG.isZero hL hC.detect₀ hC.detect₁ X (hX ⟨0⟩) (hX ⟨1⟩)
  refine CompactLocalizing.finitelySupported_of_factorsFiniteSums
    ((CompactThick.factorsFiniteSums.{w} C).le_shift n _ ?_)
  obtain ⟨i⟩ := i
  fin_cases i
  · exact k
  · exact k'

variable [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated]

/-- **The left adjoint exists.** -/
theorem IsLineGenerators.isRightAdjoint [HasCoproducts.{w} D] (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : IsLineGenerators P ν₀ ν₁ F t G G' η)
    (hC : IsCompactDetecting.{w} (Q₁ := Q₁) U P ν₀ F) : F.IsRightAdjoint := by
  obtain ⟨k, k', _⟩ := hG.compact_and_small hL hC
  exact F.isRightAdjoint_of_two_generators k k' (hG.isZero hL hC.detect₀ hC.detect₁) hG.eq_zero
    hG.universal

end Generate

section Change

variable {C' : Type*} [Category* C'] [Preadditive C']
  {C₀' : Type*} [Category* C₀'] [Preadditive C₀'] {C₁' : Type*} [Category* C₁'] [Preadditive C₁']
  {C₀₁' : Type*} [Category* C₀₁'] [Preadditive C₀₁']
  {R₀' : C' ⥤ C₀'} {R₁' : C' ⥤ C₁'} {S₀' : C₀' ⥤ C₀₁'} {S₁' : C₁' ⥤ C₀₁'}
  {E₀' : Type*} [Category* E₀'] [Preadditive E₀'] {E₁' : Type*} [Category* E₁'] [Preadditive E₁']
  {E₀₁' : Type*} [Category* E₀₁'] [Preadditive E₀₁']
  {Q₀' : C₀' ⥤ E₀'} {Q₁' : C₁' ⥤ E₁'} {Q₀₁' : C₀₁' ⥤ E₀₁'} {B₀' : E₀' ⥤ E₀₁'}
  {B₁' : E₁' ⥤ E₀₁'}
  [B₀'.Additive] [B₁'.Additive] [R₀'.Additive] [R₁'.Additive] [Q₀'.Additive] [Q₁'.Additive]
  [Q₀₁'.Additive] [S₀'.Additive] [S₁'.Additive] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
  [HasZeroObject C₀'] [HasShift C₀' ℤ] [∀ n : ℤ, (shiftFunctor C₀' n).Additive]
  [Pretriangulated C₀'] [HasZeroObject C₁'] [HasShift C₁' ℤ]
  [∀ n : ℤ, (shiftFunctor C₁' n).Additive] [Pretriangulated C₁']
  [HasZeroObject C₀₁'] [HasShift C₀₁' ℤ] [∀ n : ℤ, (shiftFunctor C₀₁' n).Additive]
  [Pretriangulated C₀₁'] [R₀'.CommShift ℤ] [R₁'.CommShift ℤ] [S₀'.CommShift ℤ]
  [S₁'.CommShift ℤ] [R₀'.IsTriangulated] [R₁'.IsTriangulated] [S₁'.IsTriangulated]
  {D' : Type*} [Category* D'] [Preadditive D'] {F' : D' ⥤ C'} [F'.Additive]
  [HasShift D' ℤ] [F'.CommShift ℤ]
  {P' : GluedPair R₀' R₁' S₀' S₁'} {ν₀' : S₀' ⋙ Q₀₁' ≅ Q₀' ⋙ B₀'} {ν₁' : S₁' ⋙ Q₀₁' ≅ Q₁' ⋙ B₁'}
  {v : C ⥤ C'} {u : D ⥤ D'} {v₀ : C₀ ⥤ C₀'} {v₁ : C₁ ⥤ C₁'} {w₀ : E₀ ⥤ E₀'} {w₁ : E₁ ⥤ E₁'}
  {w₀₁ : E₀₁ ⥤ E₀₁'} {t' : End ((F' ⋙ R₀' ⋙ Q₀').obj (u.obj U))}
  {s' : End ((F' ⋙ R₁' ⋙ Q₁').obj (u.obj U))} [IsIso (B₀'.map t')]

omit [Q₀₁.Additive] [S₀.Additive] [S₁.Additive] [HasZeroObject C] [Preadditive C₀₁]
  [HasShift C ℤ] [HasShift C₀ ℤ] [HasShift C₁ ℤ] [HasShift C₀₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject C₀]
  [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀] [HasZeroObject C₁]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [HasZeroObject C₀₁]
  [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁] [R₀.CommShift ℤ]
  [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated] [R₁.IsTriangulated]
  [S₁.IsTriangulated] [HasShift D ℤ] [F.CommShift ℤ] [S₀'.CommShift ℤ] in
/-- **A change of base pushes the twists to twists**, and the universal arrow to one with
invertible class. -/
theorem IsLineGenerators.map (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hL' : P'.IsLineAt ν₀' ν₁' F' (u.obj U) t' s') (hG : IsLineGenerators P ν₀ ν₁ F t G G' η)
    (e : F ⋙ v = u ⋙ F') (hR₀ : R₀ ⋙ v₀ = v ⋙ R₀') (hR₁ : R₁ ⋙ v₁ = v ⋙ R₁')
    (hQ₀ : Q₀ ⋙ w₀ = v₀ ⋙ Q₀') (hQ₁ : Q₁ ⋙ w₁ = v₁ ⋙ Q₁')
    (hB₀ : w₀ ⋙ B₀' = B₀ ⋙ w₀₁) (hB₁ : w₁ ⋙ B₁' = B₁ ⋙ w₀₁)
    (c₀ : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) = w₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U))
    (c₁ : (F' ⋙ R₁' ⋙ Q₁').obj (u.obj U) = w₁.obj ((F ⋙ R₁ ⋙ Q₁).obj U))
    (ht : w₀.map t = eqToHom c₀.symm ≫ (t' : _ ⟶ _) ≫ eqToHom c₀)
    (k₀ : ∀ (X : C₀) (g : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj X), Q₀.IsUniversalArrowTo g →
      Q₀'.IsUniversalArrowTo (w₀.map g ≫ eqToHom (Functor.congr_obj hQ₀ X)))
    (k₁ : ∀ (X : C₁) (g : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj X), Q₁.IsUniversalArrowTo g →
      Q₁'.IsUniversalArrowTo (w₁.map g ≫ eqToHom (Functor.congr_obj hQ₁ X)))
    (k₀₁ : ∀ (X : C₀') (g : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) ⟶ Q₀'.obj X),
      Q₀'.IsUniversalArrowTo g → Q₀₁'.IsUniversalArrowTo (B₀'.map g ≫ ν₀'.inv.app X)) :
    (∀ (W : D') (f : v.obj G ⟶ F'.obj W), f = 0) ∧
      F'.IsUniversalArrowTo (v.map η ≫ eqToHom (Functor.congr_obj e U)) ∧
      ∃ g : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) ⟶ (R₀' ⋙ Q₀').obj (v.obj G'),
        IsIso (g ≫ (R₀' ⋙ Q₀').map (v.map η ≫ eqToHom (Functor.congr_obj e U))) := by
  have d₀ : ∀ X, w₀.obj (Q₀.obj (R₀.obj X)) = Q₀'.obj (R₀'.obj (v.obj X)) := fun X =>
    (Functor.congr_obj hQ₀ _).trans (congrArg Q₀'.obj (Functor.congr_obj hR₀ X))
  have d₁ : ∀ X, w₁.obj (Q₁.obj (R₁.obj X)) = Q₁'.obj (R₁'.obj (v.obj X)) := fun X =>
    (Functor.congr_obj hQ₁ _).trans (congrArg Q₁'.obj (Functor.congr_obj hR₁ X))
  have cl₀ : ∀ {X : C} (g : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj X)),
      Q₀.IsUniversalArrowTo g →
        Q₀'.IsUniversalArrowTo (eqToHom c₀ ≫ w₀.map g ≫ eqToHom (d₀ X)) := fun {X} g hg => by
    have h := (k₀ _ g hg).conj_eq c₀ (Functor.congr_obj hR₀ X)
      (e'' := congrArg Q₀'.obj (Functor.congr_obj hR₀ X))
    simpa using h
  have cl₁ : ∀ {X : C} (g : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj X)),
      Q₁.IsUniversalArrowTo g →
        Q₁'.IsUniversalArrowTo (eqToHom c₁ ≫ w₁.map g ≫ eqToHom (d₁ X)) := fun {X} g hg => by
    have h := (k₁ _ g hg).conj_eq c₁ (Functor.congr_obj hR₁ X)
      (e'' := congrArg Q₁'.obj (Functor.congr_obj hR₁ X))
    simpa using h
  obtain ⟨ε, hε⟩ := hL'.chartIso_eq (F'.obj (u.obj U))
  obtain ⟨δ, hδ⟩ := hL.chartIso_eq (F.obj U)
  obtain ⟨a₀, a₁, hA⟩ := hG.twist₀
  obtain ⟨b₀, b₁, hB, hη⟩ := hG.twist₁
  constructor
  · obtain ⟨δ', hδ'⟩ := hL.chartIso_eq G
    obtain ⟨ε', hε'⟩ := hL'.chartIso_eq (v.obj G)
    have key : B₀.map ((t : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ _) ≫ a₀) ≫ eqToHom δ' =
        eqToHom δ ≫ B₁.map a₁ := by
      have := sub_eq_zero.1 ((P.chartDifference_apply ν₀ ν₁ _ a₀ a₁).symm.trans hA.agree)
      rw [hδ', lineTwist, Nat.cast_zero, zero_sub, zpow_neg_one, hδ] at this
      rw [B₀.map_comp, assoc, this]
      exact (assoc _ _ _).symm.trans (congrArg (· ≫ B₁.map a₁)
        ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsIso.hom_inv_id (B₀.map t))).trans
          (id_comp _))))
    have push := Functor.agree_conj_of_eq hB₀ hB₁ key c₀ (d₀ G) c₁ (d₁ G) (cX' := ε) (cY' := ε')
    have hconj : eqToHom c₀ ≫ w₀.map ((t : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ _) ≫ a₀) ≫ eqToHom (d₀ G) =
        (t' : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) ⟶ _) ≫ eqToHom c₀ ≫ w₀.map a₀ ≫ eqToHom (d₀ G) := by
      rw [w₀.map_comp, ht]
      simp
    rw [hconj, B₀'.map_comp, assoc, ← hε, ← hε'] at push
    refine fun W f => P'.eq_zero_of_lineTwist_zero ν₀' ν₁' F' hL'.inverse hL'.poly₀
      hL'.localizes₀ hL'.poly₁ ⟨cl₀ a₀ hA.universal₀, cl₁ a₁ hA.universal₁,
        k₀₁ _ _ (cl₀ a₀ hA.universal₀), ?_⟩ f
    rw [chartDifference_apply, sub_eq_zero, lineTwist, Nat.cast_zero, zero_sub, zpow_neg_one,
      assoc, ← cancel_epi (B₀'.map t'), push]
    exact ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsIso.hom_inv_id (B₀'.map t'))).trans
      (id_comp _))).symm
  · obtain ⟨δ', hδ'⟩ := hL.chartIso_eq G'
    obtain ⟨ε', hε'⟩ := hL'.chartIso_eq (v.obj G')
    have key : B₀.map b₀ ≫ eqToHom δ' = eqToHom δ ≫ B₁.map b₁ := by
      have := sub_eq_zero.1 ((P.chartDifference_apply ν₀ ν₁ _ b₀ b₁).symm.trans hB.agree)
      rwa [hδ', lineTwist, Nat.cast_one, sub_self, zpow_zero, Units.val_one, End.one_def, id_comp,
        hδ] at this
    have push := Functor.agree_conj_of_eq hB₀ hB₁ key c₀ (d₀ G') c₁ (d₁ G') (cX' := ε)
      (cY' := ε')
    rw [← hε, ← hε'] at push
    have hT : P'.IsTwist ν₀' ν₁' (P'.lineTwist ν₀' ν₁' F' t' 1) (v.obj G') _ _ :=
      ⟨cl₀ b₀ hB.universal₀, cl₁ b₁ hB.universal₁, k₀₁ _ _ (cl₀ b₀ hB.universal₀), by
        rw [chartDifference_apply, sub_eq_zero, lineTwist, Nat.cast_one, sub_self, zpow_zero,
          Units.val_one, End.one_def, id_comp]
        exact push⟩
    have hcls : (eqToHom c₀ ≫ w₀.map b₀ ≫ eqToHom (d₀ G')) ≫
        Q₀'.map (R₀'.map (v.map η ≫ eqToHom (Functor.congr_obj e U))) = 𝟙 _ := by
      have hm : Q₀'.map (R₀'.map (v.map η)) =
          eqToHom (d₀ G').symm ≫ w₀.map (Q₀.map (R₀.map η)) ≫ eqToHom (d₀ _) := by
        have h₁ := Functor.congr_hom hQ₀ (R₀.map η)
        have h₂ := Functor.congr_hom hR₀ η
        simp only [Functor.comp_map] at h₁ h₂
        rw [h₁, h₂]
        simp [eqToHom_map]
      have hw := congrArg w₀.map hη
      simp only [Functor.map_comp, Functor.map_id] at hw
      simp [hm, eqToHom_map, reassoc_of% hw]
    have : IsIso ((eqToHom c₀ ≫ w₀.map b₀ ≫ eqToHom (d₀ G')) ≫
        Q₀'.map (R₀'.map (v.map η ≫ eqToHom (Functor.congr_obj e U)))) := hcls ▸ inferInstance
    exact ⟨P'.isUniversalArrowTo_of_isIso_class ν₀' ν₁' F' hL'.inverse hL'.poly₀ hL'.localizes₀
      hL'.poly₁ hT _, _, this⟩

variable [CategoryTheory.IsTriangulated C] [HasCoproducts.{w} C] [HasCoproducts.{w} C₀]
  [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁] [HasCoproducts.{w} E₀] [HasCoproducts.{w} E₁]
  [HasCoproducts.{w} E₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀₁]
  [LocallySmall.{w} E₀] [LocallySmall.{w} E₁] [LocallySmall.{w} E₀₁]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D'] [F'.IsTriangulated]
  [v.CommShift ℤ] [v.IsTriangulated] [u.CommShift ℤ] [u.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) v]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) u]
  [HasShift E₀' ℤ] [Q₀'.CommShift ℤ]

omit [S₀'.CommShift ℤ] in
/-- **A change of base keeps all universal arrows.** -/
theorem IsLineGenerators.isUniversalArrowTo_map [F.IsRightAdjoint] [F'.IsRightAdjoint]
    (hL : P.IsLineAt ν₀ ν₁ F U t s) (hL' : P'.IsLineAt ν₀' ν₁' F' (u.obj U) t' s')
    (hG : IsLineGenerators P ν₀ ν₁ F t G G' η) (hC : IsCompactDetecting.{w} (Q₁ := Q₁) U P ν₀ F)
    (e : F ⋙ v = u ⋙ F') (hR₀ : R₀ ⋙ v₀ = v ⋙ R₀') (hR₁ : R₁ ⋙ v₁ = v ⋙ R₁')
    (hQ₀ : Q₀ ⋙ w₀ = v₀ ⋙ Q₀') (hQ₁ : Q₁ ⋙ w₁ = v₁ ⋙ Q₁')
    (hB₀ : w₀ ⋙ B₀' = B₀ ⋙ w₀₁) (hB₁ : w₁ ⋙ B₁' = B₁ ⋙ w₀₁)
    (c₀ : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) = w₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U))
    (c₁ : (F' ⋙ R₁' ⋙ Q₁').obj (u.obj U) = w₁.obj ((F ⋙ R₁ ⋙ Q₁).obj U))
    (ht : w₀.map t = eqToHom c₀.symm ≫ (t' : _ ⟶ _) ≫ eqToHom c₀)
    (k₀ : ∀ (X : C₀) (g : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj X), Q₀.IsUniversalArrowTo g →
      Q₀'.IsUniversalArrowTo (w₀.map g ≫ eqToHom (Functor.congr_obj hQ₀ X)))
    (k₁ : ∀ (X : C₁) (g : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj X), Q₁.IsUniversalArrowTo g →
      Q₁'.IsUniversalArrowTo (w₁.map g ≫ eqToHom (Functor.congr_obj hQ₁ X)))
    (k₀₁ : ∀ (X : C₀') (g : (F' ⋙ R₀' ⋙ Q₀').obj (u.obj U) ⟶ Q₀'.obj X),
      Q₀'.IsUniversalArrowTo g → Q₀₁'.IsUniversalArrowTo (B₀'.map g ≫ ν₀'.inv.app X))
    {M : C} {N : D} {η₁ : M ⟶ F.obj N} (hη₁ : F.IsUniversalArrowTo η₁) :
    F'.IsUniversalArrowTo (v.map η₁ ≫ eqToHom (Functor.congr_obj e N)) := by
  obtain ⟨k, k', _⟩ := hG.compact_and_small hL hC
  obtain ⟨hzero, hξ, g, hg⟩ := hG.map hL hL' e hR₀ hR₁ hQ₀ hQ₁ hB₀ hB₁ c₀ c₁ ht k₀ k₁ k₀₁
  have he : ∀ X, (eqToIso e).hom.app X = eqToHom (Functor.congr_obj e X) := fun X => by simp
  have : IsIso (g ≫ (R₀' ⋙ Q₀').map (v.map η ≫ (eqToIso e).hom.app U)) := by rw [he]; exact hg
  have key := Adjunction.isUniversalArrowTo_map_of_two_generators.{w} F k k'
    (hG.isZero hL hC.detect₀ hC.detect₁) hG.eq_zero F' (eqToIso e) hzero hG.universal
    (by rw [he]; exact hξ) (R₀' ⋙ Q₀') g
    (fun n ρ hρ => @Functor.PolynomialAt.isIso_of_isIso_map_shift _ _ _ _ _ _ _ _ _ _ _ _ _
      hL'.poly₀ _ ρ hρ) hη₁
  rwa [he] at key

end Change

end GluedPair

end CategoryTheory.Triangulated
