import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairCompact
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLine
import Canon.Lemmas.CategoryTheory.Triangulated.LeftAdjointDescent
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowDescent
import Canon.Lemmas.CategoryTheory.UniversalArrowShift

/-!
# The left adjoint on a glued pair shaped like a projective line

On a glued pair shaped like a projective line the two twists are compact when the objects of
classes are, and they generate when these detect the parts.  The functor from the base has
universal arrows out of both, so it has a left adjoint, and a change of base keeps all universal
arrows as soon as it keeps these two.

## Main results

* `CategoryTheory.Functor.PolynomialAt.isIso_of_isIso_map_shift`: detection of isomorphisms.
* `CategoryTheory.Triangulated.GluedPair.IsTwist.factorsFiniteSums`: twists are compact.
* `CategoryTheory.Triangulated.GluedPair.isUniversalArrowTo_of_isIso_class`: recognition of the
  universal arrow.
* `CategoryTheory.Triangulated.GluedPair.isZero_of_lineTwists`: generation.
* `CategoryTheory.Functor.isRightAdjoint_of_two_generators`,
  `CategoryTheory.Adjunction.isUniversalArrowTo_map_of_two_generators`: the left adjoint and its
  changes of base.
-/

universe w

namespace CategoryTheory

open Category Limits Pretriangulated Triangulated
open scoped ZeroObject

namespace Functor.PolynomialAt

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E] {G : D ⥤ E}
  [G.Additive] {U : D} {t : End (G.obj U)}

/-- An endomorphism of `U` that becomes invertible is invertible. -/
theorem isIso_of_isIso_map (h : G.PolynomialAt t) (c : U ⟶ U) [IsIso (G.map c)] : IsIso c := by
  have hmap : ∀ p : ℕ →₀ (U ⟶ U), G.polynomialHom t U p ≫ G.map c =
      G.polynomialHom t U (p.mapRange (· ≫ c) zero_comp) := fun p => by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.mapRange_add fun _ _ => Preadditive.add_comp _ _ _ _ _ _, _root_.map_add,
        _root_.map_add, Preadditive.add_comp, ha, hb]
    | single n f =>
      rw [Finsupp.mapRange_single, G.polynomialHom_single, G.polynomialHom_single, G.map_comp,
        assoc]
  have hsingle : G.polynomialHom t U (Finsupp.single 0 (𝟙 U)) = 𝟙 _ := by
    rw [G.polynomialHom_single, pow_zero, End.one_def, id_comp, G.map_id]
  obtain ⟨p, hp⟩ := (h.bijective U).2 (CategoryTheory.inv (G.map c))
  have h0 : p 0 ≫ c = 𝟙 U := by
    have e := (h.bijective U).1 ((hmap p).symm.trans
      ((congrArg (· ≫ G.map c) hp).trans ((IsIso.inv_hom_id _).trans hsingle.symm)))
    simpa using DFunLike.congr_fun e 0
  refine ⟨p 0, ?_, h0⟩
  have e : G.map (c ≫ p 0) = 𝟙 _ := by
    rw [G.map_comp, ← cancel_mono (G.map c), assoc, ← G.map_comp, h0, G.map_id, comp_id, id_comp]
  refine Finsupp.single_injective 0 ((h.bijective U).1 ?_)
  rw [hsingle, G.polynomialHom_single, pow_zero, End.one_def, id_comp, e]

/-- An endomorphism of a translate of `U` that becomes invertible is invertible. -/
theorem isIso_of_isIso_map_shift [HasShift D ℤ] [HasShift E ℤ] [G.CommShift ℤ]
    (h : G.PolynomialAt t) {n : ℤ} (ρ : U⟦n⟧ ⟶ U⟦n⟧) [IsIso (G.map ρ)] : IsIso ρ := by
  obtain ⟨c, rfl⟩ := (shiftFunctor D n).map_surjective ρ
  have : IsIso ((shiftFunctor E n).map (G.map c)) :=
    (NatIso.isIso_map_iff (G.commShiftIso n) c).1
      (inferInstanceAs (IsIso (G.map ((shiftFunctor D n).map c))))
  have := isIso_of_reflects_iso (G.map c) (shiftFunctor E n)
  have := h.isIso_of_isIso_map c
  infer_instance

end Functor.PolynomialAt

/-- An object represented by a universal arrow out of a compact one is compact. -/
theorem Functor.IsUniversalArrowTo.factorsFiniteSums {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] {Q : C ⥤ E} [Q.Additive] [HasCoproducts.{w} E]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q] {O : E} {X : C} {g : O ⟶ Q.obj X}
    (hg : Q.IsUniversalArrowTo g) (hO : CompactThick.factorsFiniteSums.{w} E O) :
    CompactThick.factorsFiniteSums.{w} C X := fun J Y _ f => by
  obtain ⟨s, hs⟩ := exists_comp_map_sigmaRestrict Q hO Y (g ≫ Q.map f)
  refine ⟨s, (hg _).1 ?_⟩
  simpa using hs

namespace Triangulated.GluedPair

variable {C : Type*} [Category* C] [Preadditive C]
  {C₀ : Type*} [Category* C₀] [Preadditive C₀] {C₁ : Type*} [Category* C₁] [Preadditive C₁]
  {C₀₁ : Type*} [Category* C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type*} [Category* E₀] [Preadditive E₀] {E₁ : Type*} [Category* E₁] [Preadditive E₁]
  {E₀₁ : Type*} [Category* E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}
  {P : GluedPair R₀ R₁ S₀ S₁} {ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀} {ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁}
  [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive]
  [Q₀₁.Additive] [S₀.Additive] [S₁.Additive] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [S₁.IsTriangulated]

section Compact

variable [HasCoproducts.{w} C₀] [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁]
  [HasCoproducts.{w} E₀] [HasCoproducts.{w} E₁] [HasCoproducts.{w} E₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀₁]

omit [R₀.Additive] [R₁.Additive] [S₁.Additive] in
/-- **Twists are compact** when the objects of classes are. -/
theorem IsTwist.factorsFiniteSums {O₀ : E₀} {O₁ : E₁}
    {τ : B₀.obj O₀ ⟶ B₁.obj O₁} {G : C} {g₀ g₁} (hG : P.IsTwist ν₀ ν₁ τ G g₀ g₁)
    (h₀ : CompactThick.factorsFiniteSums.{w} E₀ O₀) (h₁ : CompactThick.factorsFiniteSums.{w} E₁ O₁)
    (h₀₁ : CompactThick.factorsFiniteSums.{w} E₀₁ (B₀.obj O₀)) :
    CompactThick.factorsFiniteSums.{w} C G := by
  refine P.factorsFiniteSums_of_parts (hG.universal₀.factorsFiniteSums h₀)
    (hG.universal₁.factorsFiniteSums h₁) ?_
  exact (CompactThick.factorsFiniteSums.{w} C₀₁).prop_of_iso
    ((S₀.commShiftIso (1 : ℤ)).symm.app (R₀.obj G) ≪≫
      S₀.mapIso ((R₀.commShiftIso (1 : ℤ)).symm.app G))
    ((CompactThick.factorsFiniteSums.{w} C₀₁).le_shift (1 : ℤ) _
      (hG.universal₀₁.factorsFiniteSums h₀₁))

end Compact

variable (P ν₀ ν₁) {D : Type*} [Category* D] [Preadditive D] (F : D ⥤ C) [F.Additive] {U : D}
  {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)} [IsIso (B₀.map t)]
  (hts : B₀.map t ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom ≫ B₁.map s =
    (P.chartIso ν₀ ν₁ (F.obj U)).hom)
  (h₀ : (F ⋙ R₀ ⋙ Q₀).PolynomialAt t) (hB₀ : B₀.LocalizesAt t)

include hts h₀ hB₀

omit [S₀.CommShift ℤ] in
/-- **Recognition of the universal arrow**: an arrow out of the structure sheaf with invertible
class is universal. -/
theorem isUniversalArrowTo_of_isIso_class [HasShift D ℤ] [F.CommShift ℤ]
    (h₁ : (F ⋙ R₁ ⋙ Q₁).PolynomialAt s) {G : C} {g₀ g₁}
    (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G g₀ g₁) (η : G ⟶ F.obj U)
    [IsIso (g₀ ≫ Q₀.map (R₀.map η))] : F.IsUniversalArrowTo η := by
  obtain ⟨η₁, e₀, e₁⟩ := P.exists_arrow_classes ν₀ ν₁ F hG
  have hη₁ := P.isUniversalArrowTo_of_classes ν₀ ν₁ F hts h₀ hB₀ h₁ hG e₀ e₁
  obtain ⟨c, rfl⟩ := (hη₁ U).2 η
  have hc : g₀ ≫ Q₀.map (R₀.map (η₁ ≫ F.map c)) = (F ⋙ R₀ ⋙ Q₀).map c := by
    rw [R₀.map_comp, Q₀.map_comp, reassoc_of% e₀]
    rfl
  have : IsIso ((F ⋙ R₀ ⋙ Q₀).map c) := hc ▸ inferInstance
  have := h₀.isIso_of_isIso_map c
  exact (Functor.IsUniversalArrowTo.postcomp_iff c η₁).2 hη₁

omit [S₀.CommShift ℤ] [R₀.Additive] [R₁.Additive] [Preadditive D] [F.Additive] h₀ in
/-- **Generation**: an object receiving no morphism from any translate of either twist is zero,
when the classes detect the parts. -/
theorem isZero_of_lineTwists (hB₁ : B₁.LocalizesAt s)
    (hd₀ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj (X⟦n⟧))), x = 0) →
      IsZero (R₀.obj X))
    (hd₁ : ∀ X : C, (∀ (n : ℤ) (x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj (X⟦n⟧))), x = 0) →
      IsZero (R₁.obj X))
    {G G' : C} {g₀ g₁ g₀' g₁'} (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 0) G g₀ g₁)
    (hG' : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G' g₀' g₁') {X : C}
    (hX : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) (hX' : ∀ (n : ℤ) (f : G'⟦n⟧ ⟶ X), f = 0) :
    IsZero X := by
  have hshift : ∀ {Y : C}, (∀ (n : ℤ) (f : Y⟦n⟧ ⟶ X), f = 0) →
      ∀ (m : ℤ) (f : Y ⟶ X⟦m⟧), f = 0 := fun {Y} hY m f => by
    apply (shiftFunctor C (-m)).map_injective
    rw [Functor.map_zero,
      ← cancel_mono ((shiftFunctorCompIsoId C m (-m) (by omega)).hom.app X), zero_comp]
    exact hY _ _
  have hone : ∀ {Y : C}, (∀ (n : ℤ) (f : Y⟦n⟧ ⟶ X), f = 0) →
      ∀ (m : ℤ) (f : Y ⟶ (X⟦m⟧)⟦(1 : ℤ)⟧), f = 0 := fun {Y} hY m f => by
    rw [← cancel_mono ((shiftFunctorAdd C m (1 : ℤ)).inv.app X), zero_comp]
    exact hshift hY _ _
  have hzero : ∀ n : ℤ,
      (∀ x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj (X⟦n⟧)), x = 0) ∧
        ∀ x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj (X⟦n⟧)), x = 0 := fun n =>
    P.eq_zero_of_lineTwists ν₀ ν₁ F hts hB₀ hB₁ hG hG' (hshift hX n) (hone hX n) (hshift hX' n)
      (hone hX' n)
  have z₀ := hd₀ X fun n => (hzero n).1
  have z₁ := hd₁ X fun n => (hzero n).2
  have := P.detect (0 : X ⟶ 0) ⟨0, z₀.eq_of_src _ _, (R₀.map_isZero (isZero_zero C)).eq_of_src _ _⟩
    ⟨0, z₁.eq_of_src _ _, (R₁.map_isZero (isZero_zero C)).eq_of_src _ _⟩
  exact (isZero_zero C).of_iso (asIso (0 : X ⟶ 0))

end Triangulated.GluedPair

/-- An object with no morphisms to an image has none out of its translates. -/
theorem Functor.eq_zero_shift_obj {A B : Type*} [Category* A] [Category* B] [Preadditive B]
    [HasShift A ℤ] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] (R : A ⥤ B)
    [R.CommShift ℤ] {X : B} (hX : ∀ (W : A) (f : X ⟶ R.obj W), f = 0) (n : ℤ) (W : A)
    (f : X⟦n⟧ ⟶ R.obj W) : f = 0 := by
  let γ := R.mapIso ((shiftFunctorCompIsoId A (-n) n (by omega)).app W).symm ≪≫
    (R.commShiftIso n).app (W⟦-n⟧)
  obtain ⟨c, hc⟩ := (shiftFunctor B n).map_surjective (f ≫ γ.hom)
  rw [← cancel_mono γ.hom, ← hc, hX _ c, Functor.map_zero, zero_comp]

section Generators

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : D ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  {G G' : C}

omit [HasZeroObject D] [CategoryTheory.IsTriangulated C] [F.CommShift ℤ] [F.IsTriangulated]
  [HasCoproducts.{w} C]
  [LocallySmall.{w} C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- An object with no morphisms to the image has the zero object as universal target. -/
theorem Functor.isUniversalArrowTo_zero {X : C} {Z : D} (hZ : IsZero Z)
    (h : ∀ (W : D) (f : X ⟶ F.obj W), f = 0) (η : X ⟶ F.obj Z) : F.IsUniversalArrowTo η :=
  fun W => ⟨fun _ _ _ => hZ.eq_of_src _ _, fun f => ⟨0, (h W _).trans (h W f).symm⟩⟩

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C] [LocallySmall.{w} C] [HasShift C ℤ] in
/-- A compact object meets finitely many summands. -/
theorem Triangulated.CompactLocalizing.finitelySupported_of_factorsFiniteSums {X : C}
    (hX : CompactThick.factorsFiniteSums.{w} C X) : finitelySupported.{w} C X := fun J Y f => by
  obtain ⟨s, hs⟩ := hX Y f
  refine ⟨s, hs.symm.trans ?_⟩
  rw [CompactThick.sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => (assoc _ _ _).symm

variable (hc : CompactThick.factorsFiniteSums.{w} C G)
  (hc' : CompactThick.factorsFiniteSums.{w} C G')
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) → (∀ (n : ℤ) (f : G'⟦n⟧ ⟶ X), f = 0) →
    IsZero X)
  (hG : ∀ (W : D) (f : G ⟶ F.obj W), f = 0)

include hc hc' hgen hG

/-- **The left adjoint**: a functor has one if it has a universal arrow out of the second of two
compact generators and the first receives nothing from it. -/
theorem Functor.isRightAdjoint_of_two_generators [HasCoproducts.{w} D] {U : D}
    {η : G' ⟶ F.obj U} (hη : F.IsUniversalArrowTo η) : F.IsRightAdjoint := by
  let S : ULift.{w} (Fin 2) → C := fun i => ![G, G'] i.down
  refine F.isRightAdjoint_of_generates.{w} (fun X => ∃ i, X = S i) ?_ fun Q hQ hQi hQc hle => ?_
  · rintro X ⟨⟨i⟩, rfl⟩
    rw [Functor.leftAdjointObjIsDefined_iff_exists_universal]
    fin_cases i
    · exact ⟨0, 0, F.isUniversalArrowTo_zero (isZero_zero D) hG 0⟩
    · exact ⟨U, η, hη⟩
  · refine CompactLocalizing.prop_of_compact_generators.{w} Q S (fun i n => ?_)
      (fun i => hle _ ⟨i, rfl⟩) fun X hX => hgen X (hX ⟨0⟩) (hX ⟨1⟩)
    obtain ⟨i⟩ := i
    refine CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((CompactThick.factorsFiniteSums.{w} C).le_shift n _ ?_)
    fin_cases i
    · exact hc
    · exact hc'

variable {C' D' : Type*} [Category* C'] [Category* D'] [Preadditive C'] [HasZeroObject C']
  [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
  [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D'] (F' : D' ⥤ C') [F'.CommShift ℤ] [F'.IsTriangulated]
  {v : C ⥤ C'} {u : D ⥤ D'} [v.CommShift ℤ] [v.IsTriangulated] [u.CommShift ℤ] [u.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) v]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) u]

/-- **Change of base**: a square pushes all universal arrows to universal arrows when it does so
with that out of the second generator, with invertible class, and the image of the first
receives nothing. -/
theorem Adjunction.isUniversalArrowTo_map_of_two_generators [F.IsRightAdjoint]
    [F'.IsRightAdjoint] (e : F ⋙ v ≅ u ⋙ F') (hG₀ : ∀ (W : D') (f : v.obj G ⟶ F'.obj W), f = 0)
    {U : D} {η : G' ⟶ F.obj U} (hη : F.IsUniversalArrowTo η)
    (hξ : F'.IsUniversalArrowTo (v.map η ≫ e.hom.app U)) {E : Type*} [Category* E] [HasShift E ℤ]
    (K : C' ⥤ E) [K.CommShift ℤ] {O : E} (g : O ⟶ K.obj (v.obj G'))
    [IsIso (g ≫ K.map (v.map η ≫ e.hom.app U))]
    (hK : ∀ (n : ℤ) (ρ : (u.obj U)⟦n⟧ ⟶ (u.obj U)⟦n⟧), IsIso (K.map (F'.map ρ)) → IsIso ρ)
    {M : C} {N : D} {η₁ : M ⟶ F.obj N} (hη₁ : F.IsUniversalArrowTo η₁) :
    F'.IsUniversalArrowTo (v.map η₁ ≫ e.hom.app N) := by
  have hzero : ∀ {X : C}, (∀ (W : D) (f : X ⟶ F.obj W), f = 0) →
      ∀ {Z : D} {ζ : X ⟶ F.obj Z}, F.IsUniversalArrowTo ζ → IsZero Z := fun {X} hX {Z ζ} hζ => by
    rw [IsZero.iff_id_eq_zero]
    exact (hζ Z).1 ((hX Z _).trans (hX Z _).symm)
  let S : ULift.{w} (Fin 2) → C := fun i => ![G, G'] i.down
  refine (Adjunction.ofIsRightAdjoint F).isUniversalArrowTo_map_of_compact_generators.{w}
    (Adjunction.ofIsRightAdjoint F') e S (fun i n => ?_) (fun X hX => hgen X (hX ⟨0⟩) (hX ⟨1⟩))
    (fun i n Z ζ hζ => ?_) hη₁
  · obtain ⟨i⟩ := i
    refine CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((CompactThick.factorsFiniteSums.{w} C).le_shift n _ ?_)
    fin_cases i
    · exact hc
    · exact hc'
  · obtain ⟨i⟩ := i
    fin_cases i
    · refine F'.isUniversalArrowTo_zero (u.map_isZero (hzero (F.eq_zero_shift_obj hG n) hζ))
        (fun W f => ?_) _
      refine (cancel_epi ((v.commShiftIso n).inv.app G)).1 (Eq.trans ?_ comp_zero.symm)
      exact F'.eq_zero_shift_obj hG₀ n W _
    · exact Functor.IsUniversalArrowTo.map_shift K e hη hξ g n (hK n) hζ

end Generators

end CategoryTheory
