import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SliceArrows
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointSlice
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Slices along the Yoneda embedding and elements of presheaves

If evaluation at the identities is an equivalence over `Cᵒᵖ × P(C)` from the maps out of the
values of `j` to the values of presheaves, then at a presheaf `X` the opposite of the slice
`C ×_P P_{/X}` is a homotopy retract of the elements of `X`.  So the slice is filtered when the
elements have filtered opposite, as they have for members of the Ind-category.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.3 and Corollary 5.3.5.4.

## Main results

* `SSet.leftFibrations.exists_retraction_of_homotopyInverse`
* `InfinityCat.isCardinalFiltered_comma_of_isEquivalenceOver`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Cardinal
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_fst_assoc lift_snd_assoc)
open InfinityCat.KanExtensions (comma commaProj)

namespace SSet

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- A homotopy over the base restricts to every fibre. -/
private theorem exists_fibre_homotopy (H : X ⊗ Δ[1] ⟶ X)
    (hH : H ≫ p = fst _ _ ≫ p) (b : (Δ[0] : SSet.{u}) ⟶ B) :
    ∃ H' : pullback p b ⊗ Δ[1] ⟶ pullback p b,
      H' ≫ pullback.fst p b = pullback.fst p b ▷ Δ[1] ≫ H :=
  ⟨pullback.lift (pullback.fst p b ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd p b) (by
    rw [Category.assoc, hH, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      pullback.condition, Category.assoc]), pullback.lift_fst _ _ _⟩

/-- A map of left fibrations with an inverse up to homotopies over the base is part of a homotopy
retraction over the base. -/
theorem leftFibrations.exists_retraction_of_homotopyInverse (hp : leftFibrations p)
    (hq : leftFibrations q) (e : X ⟶ Y) (he : e ≫ q = p) (g : Y ⟶ X) (hg : g ≫ p = q)
    (H : X ⊗ Δ[1] ⟶ X) (H₀ : ι₀ ≫ H = 𝟙 X) (H₁ : ι₁ ≫ H = e ≫ g) (hH : H ≫ p = fst _ _ ≫ p)
    (K : Y ⊗ Δ[1] ⟶ Y) (K₀ : ι₀ ≫ K = g ≫ e) (K₁ : ι₁ ≫ K = 𝟙 Y) (hK : K ≫ q = fst _ _ ≫ q) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X) (Φ : X ⊗ Δ[1] ⟶ X), f ≫ q = p ∧ g ≫ p = q ∧
      ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 X ∧ Φ ≫ p = fst _ _ ≫ p := by
  obtain ⟨g', hg', ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, -⟩ := hp.exists_inverse_over hq e he fun b ↦ by
    let ψ := pullback.map q (SSet.const (X := Δ[0]) b) p (SSet.const b) g (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hg.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
    obtain ⟨H', hH'⟩ := exists_fibre_homotopy H hH (SSet.const b)
    obtain ⟨K', hK'⟩ := exists_fibre_homotopy K hK (SSet.const b)
    let φ := pullback.map p (SSet.const (X := Δ[0]) b) q (SSet.const b) e (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans he.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
    have k₀ : ι₀ ≫ H' = 𝟙 _ := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, hH', ι₀_comp_assoc, H₀, Category.comp_id, Category.id_comp]
    have k₁ : ι₁ ≫ H' = φ ≫ ψ := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, hH', ι₁_comp_assoc, H₁, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.assoc]
    have l₀ : ι₀ ≫ K' = ψ ≫ φ := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, hK', ι₀_comp_assoc, K₀, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.assoc]
    have l₁ : ι₁ ≫ K' = 𝟙 _ := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, hK', ι₁_comp_assoc, K₁, Category.comp_id, Category.id_comp]
    exact HigherCat.isWeakEquivalence_of_homotopyInverse φ ψ
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk H' k₀ k₁
        (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk K' l₀ l₁
        (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim)))
  exact ⟨e, g', Φ, he, hg', hΦ₀, hΦ₁, hΦ⟩

end SSet

namespace InfinityCat

open SSet InfinityFoundations

/-- The elements of a presheaf are isomorphic to the left fibration it classifies. -/
theorem exists_classifiedFibration_elements {C : SSet.{w + 1}} (X : (presheaves.{w} C) _⦋0⦌) :
    ∃ (a : presheaves.elements X ⟶ classifiedFibration (homOfVertex X))
      (b : classifiedFibration (homOfVertex X) ⟶ presheaves.elements X),
      b ≫ a = 𝟙 _ ∧ a ≫ b = 𝟙 _ := by
  let F := homOfVertex X
  let c : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w} := SSet.const kanComplexNerve.point
  have hc₀ : ι₀ ≫ commaCylinder (𝟙 (presheaves.elements X)) = SSet.const kanComplexNerve.point := by
    rw [ι₀_commaCylinder]
    simp only [comp_const]
  obtain ⟨a₂, ha₂⟩ := altSlice.exists_family_eq _ hc₀
  have ha : (comma.toProd c F ≫ snd _ _) ≫ F = a₂ ≫ altSlice.forget _ := by
    rw [← altSlice.ι₁_family, ha₂, ι₁_commaCylinder, Category.id_comp, Category.assoc]
  let a : presheaves.elements X ⟶ classifiedFibration F :=
    pullback.lift (comma.toProd c F ≫ snd _ _) a₂ ha
  let K := classifiedFibration F
  let k : K ⟶ altSlice c := pullback.snd F pointedSpacesProjection
  obtain ⟨b, hb, hb'⟩ := exists_commaCylinder_eq (p := c) (q := F)
    (lift (stdSimplex.isTerminalObj₀.from K) (pullback.fst F pointedSpacesProjection))
    (altSlice.family k)
    (by rw [altSlice.ι₀_family]; simp only [c, comp_const])
    ((altSlice.ι₁_family k).trans (pullback.condition.symm.trans (lift_snd_assoc _ _ _).symm))
  refine ⟨a, b, pullback.hom_ext ?_ (altSlice.family_injective ?_), comma_hom_ext ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hb').trans
      (lift_snd _ _))).trans (Category.id_comp _).symm
  · have h : (b ≫ a) ≫ pullback.snd F pointedSpacesProjection = b ≫ a₂ :=
      (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (pullback.lift_snd _ _ _))
    refine (congrArg altSlice.family h).trans ?_
    rw [altSlice.family_comp, ha₂, ← commaCylinder_comp]
    exact ((congrArg commaCylinder (Category.comp_id b)).trans hb).trans
      (congrArg altSlice.family (Category.id_comp k).symm)
  · rw [commaCylinder_comp, hb, ← altSlice.family_comp]
    exact (congrArg altSlice.family (pullback.lift_snd _ _ _)).trans ha₂
  · rw [Category.assoc, hb', Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (lift_snd _ _)).trans (pullback.lift_fst _ _ _))

/-- If `φ` is an equivalence over `Cᵒᵖ × P(C)` from the maps out of the values of `j` to the values
of presheaves, the slice along `j` over a presheaf whose elements have filtered opposite is
filtered. -/
theorem isCardinalFiltered_comma_of_isEquivalenceOver {C : SSet.{w + 1}} [SSet.Quasicategory C]
    (j : C ⟶ presheaves.{w} C)
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (hφ : IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation C)) φ) {X : (presheaves.{w} C) _⦋0⦌}
    (hX : SSet.IsCardinalFiltered.{w} ℵ₀ (presheaves.elements X).op) :
    SSet.IsCardinalFiltered.{w} ℵ₀ (comma j X) := by
  have : SSet.Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : SSet.Quasicategory C.op := JoyalHorn.quasicategory_op
  let P := presheaves.{w} C
  let F := homOfVertex X
  have hev : IsPullback (classifiedFibration.proj (evaluation C)) (pullback.snd _ _) (evaluation C)
      pointedSpacesProjection := IsPullback.of_hasPullback _ _
  have hp : leftFibrations (mapsFromRepresentables.proj j) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) (by
      rintro _ _ _ ⟨k, hk⟩
      exact TwistedArrow.isLeftFibration_twistedDiagonal _ _ k hk)
  have hq : leftFibrations (classifiedFibration.proj (evaluation C)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hev.flip
      (altSlice.leftFibrations_forget _)
  obtain ⟨he, g₀, hg₀, hH, hK⟩ := hφ
  obtain ⟨H, H₀, H₁, hHp, -⟩ := hH.exists_invertibleTransformation
  obtain ⟨K, K₀, K₁, hKq, -⟩ := hK.exists_invertibleTransformation
  rw [Category.id_comp] at hHp
  obtain ⟨f, g, Φ, hf, hg, hΦ₀, hΦ₁, hΦ⟩ := hp.exists_retraction_of_homotopyInverse hq φ he g₀ hg₀
    H H₀ H₁ hHp K K₀ K₁ (by rw [hKq, Category.assoc, he, hg₀])
  let b : C.op ⟶ C.op ⊗ presheaves.{w} C := lift (𝟙 _) (SSet.const X)
  have hbF : b ≫ evaluation C = F := by
    simp only [b, F, homOfVertex, InfinityFoundations.evaluation, MonoidalClosed.uncurry_eq, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, comp_const]
  let M := pullback (mapsFromRepresentables.proj j) b
  have hM : IsPullback (pullback.fst (mapsFromRepresentables.proj j) b ≫
      pullback.fst P.twistedDiagonal (opFunctor.map j ▷ P))
      (pullback.snd (mapsFromRepresentables.proj j) b)
      P.twistedDiagonal (lift (opFunctor.map j) (SSet.const X)) := by
    have := (IsPullback.of_hasPullback (mapsFromRepresentables.proj j) b).paste_horiz
      (IsPullback.of_hasPullback P.twistedDiagonal (opFunctor.map j ▷ P))
    rwa [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp] at this
  let F' := classifiedFibration (b ≫ evaluation C)
  have hF' : IsPullback (classifiedFibration.baseChange b (evaluation C))
      (classifiedFibration.proj (b ≫ evaluation C)) (classifiedFibration.proj (evaluation C)) b := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) hev.flip
    have e : classifiedFibration.baseChange b (evaluation C) ≫
        pullback.snd (evaluation C) pointedSpacesProjection =
        pullback.snd (b ≫ evaluation C) pointedSpacesProjection :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e]
    exact (IsPullback.of_hasPullback _ _).flip
  obtain ⟨f₁, g₁, Φ₁, -, -, h₁₀, h₁₁, -⟩ := exists_retraction_baseChange
    (IsPullback.of_hasPullback (mapsFromRepresentables.proj j) b) hF' hf hg hΦ₀ hΦ₁ hΦ
  obtain ⟨f₂, g₂, Φ₂, -, -, h₂₀, h₂₁, -⟩ := exists_retraction_op_comma j X hM
  have : SSet.Quasicategory M := by
    have := leftFibrations.innerFibration (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback (mapsFromRepresentables.proj j) b) hp)
    exact quasicategory_of_innerFibration (pullback.snd (mapsFromRepresentables.proj j) b)
  have : SSet.Quasicategory F' := by
    have := leftFibrations.innerFibration (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hF' hq)
    exact quasicategory_of_innerFibration (classifiedFibration.proj (b ≫ evaluation C))
  have : SSet.Quasicategory (comma j X).op := by
    have := leftFibrations.innerFibration (IsRightFibration_o.leftFibrations_op
      ((isRightFibration_overVertex_forget X).of_isPullback
        (baseChange.isPullback j (overVertex.forget X)).flip))
    exact quasicategory_of_innerFibration (opFunctor.map (commaProj j X))
  obtain ⟨a, a', haa⟩ : ∃ (a : presheaves.elements X ⟶ F') (a' : F' ⟶ presheaves.elements X),
      a' ≫ a = 𝟙 F' := by
    simp only [F']
    rw [hbF]
    obtain ⟨a, b, hba, -⟩ := exists_classifiedFibration_elements X
    exact ⟨a, b, hba⟩
  have hcl : SSet.IsCardinalFiltered.{w} ℵ₀ F'.op :=
    isCardinalFiltered_op_of_homotopy a' a (fst _ _) ((ι₀_fst _).trans haa.symm) (ι₁_fst _) hX
  have := isCardinalFiltered_op_of_homotopy f₂ g₂ Φ₂ h₂₀ h₂₁
    (isCardinalFiltered_op_of_homotopy f₁ g₁ Φ₁ h₁₀ h₁₁ hcl)
  exact this.of_iso (eqToIso (LeftExactCone.op_op _))

end InfinityCat
