import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedAlgebra
import Canon.Lemmas.DefectTQFT.RTDefect.PairProduct
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist

/-!
# The group algebra among the pairs

Among the pairs of lines graded by `ℤ/3`, the second factor reversed, the group algebra and the
unit form an algebra whose pairing is symmetric for the twist `θ ⊠ θ⁻¹`; another automorphism
makes its image in the folded product symmetric only if it agrees with the twist on the pairing
of the lines of degrees `1` and `2`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Pair

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

attribute [local instance] pairRightRigid

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A ribbon twist may be moved across an evaluation. -/
theorem twist_evaluation (h : IsRibbon θ) (X : C) :
    (θ.hom.app (Xᘁ) ⊗ₘ 𝟙 X) ≫ ε_ X Xᘁ = (𝟙 (Xᘁ : C) ⊗ₘ θ.hom.app X) ≫ ε_ X Xᘁ := by
  rw [← h.2 X, tensorHom_id, id_tensorHom]
  exact rightAdjointMate_comp_evaluation _

/-- On the pairs of two ribbon categories, the second reversed, the product twist is ribbon. -/
theorem isRibbon_pairTwist (h : IsRibbon θ) (h' : IsRibbon θ') :
    IsRibbon (pairTwist (k := k) θ θ') := by
  refine ⟨fun p q => congrArg₂ (LinearProduct.homMk (p := p ⊗ q) (q := p ⊗ q)) (h.1 p.1 q.1)
    (h'.1.symm_reverseBraiding (C := D) p.2 q.2), fun p => ?_⟩
  refine (CategoryTheory.eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm
  refine congrArg₂ (LinearProduct.homMk (p := (pᘁ : LinearProduct k C (RevBraided D)) ⊗ p)
    (q := 𝟙_ (LinearProduct k C (RevBraided D))))
    (twist_evaluation h p.1)
    (twist_evaluation (C := RevBraided D) ((RevBraided.isRibbon_twist_iff (θ := θ')).2 h') p.2)

end Pair

section Image

universe u u'

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

/-- The pairing of the unit is symmetric. -/
theorem unit_pairing_symm {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    (β_ (𝟙_ C) (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
      (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp [h.1.app_unit, unitors_equal, unitors_inv_equal]

/-- A braided functor carries Δ-separable algebras with symmetric pairings to Δ-separable
symmetric algebras of a ribbon category. -/
theorem isDeltaSeparableSymmetric_image {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] (F : C ⥤ D) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C) {θ' : 𝟭 D ≅ 𝟭 D}
    (hθ' : IsRibbon θ') (A : C) [FrobeniusObj A]
    (hF : θ'.hom.app (F.obj A) = F.map (θ.hom.app A)) (h₁ : Δ[A] ≫ μ[A] = 𝟙 A)
    (h₂ : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) :
    letI := twistPivotal θ' hθ'.1
    IsDeltaSeparableSymmetric (F.obj A) :=
  (isDeltaSeparableSymmetric_iff hθ' (F.obj A)).2
    ⟨map_comul_mul F A h₁, map_pairing_symm F A θ θ' hF h₂⟩

/-- A braided functor reflects the twisted symmetry of a pairing up to its action on morphisms. -/
theorem map_pairing_symm_cancel {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (A : C) [FrobeniusObj A] (s : A ⟶ A)
    (h : (β_ (F.obj A) (F.obj A)).hom ≫ F.map s ▷ F.obj A ≫ μ[F.obj A] ≫ ε[F.obj A] =
      μ[F.obj A] ≫ ε[F.obj A]) :
    F.map ((β_ A A).hom ≫ s ▷ A ≫ μ[A] ≫ ε[A]) = F.map (μ[A] ≫ ε[A]) := by
  have hn : F.map s ▷ F.obj A ≫ Functor.LaxMonoidal.μ F A A =
      Functor.LaxMonoidal.μ F A A ≫ F.map (s ▷ A) :=
    Functor.LaxMonoidal.μ_natural_left F s A
  simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc] at h
  rw [reassoc_of% hn, ← Functor.LaxBraided.braided_assoc] at h
  simp only [← Functor.map_comp_assoc, cancel_epi, cancel_mono] at h
  exact h

/-- If the image of an algebra under a braided functor has `ε ∘ η = 0`, the functor kills it. -/
theorem map_one_counit_eq_zero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] (A : C) [FrobeniusObj A]
    (h : η[F.obj A] ≫ ε[F.obj A] = 0) : F.map (η[A] ≫ ε[A]) = 0 := by
  simp only [Functor.obj.η_def, Functor.obj.ε_def, Category.assoc] at h
  rw [← Functor.map_comp_assoc] at h
  have h' := congrArg (fun f => Functor.OplaxMonoidal.η F ≫ f ≫ Functor.LaxMonoidal.ε F) h
  simpa using h'

end Image

namespace GradedAlgebra

open TensorCat.CyclicLift

attribute [local instance] frobenius FrobeniusObj.instTensorUnit Functor.obj.instComonObj
  FrobeniusObj.map pairRightRigid TensorCat.matCompletionLinear

/-- The twist of the category is `a ↦ 2 ^ (a a)`. -/
abbrev gradedTwist : 𝟭 Graded ≅ 𝟭 Graded := VecG.twist cocycle

/-- The direct product braiding of the category and its reverse. -/
@[instance_reducible]
def pairBraided : BraidedCategory (Graded × RevBraided Graded) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

attribute [local instance] pairBraided

/-- The functor of pairs into the folded product is braided. -/
@[instance_reducible]
def pairingBraided :
    (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)).Braided where
  toMonoidal := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
  braided p q := DeligneProduct.isProdBraided_box (ZMod 7) Graded
    (RevBraided Graded) p.1 q.1 p.2 q.2

/-- The pair of the group algebra and the unit. -/
abbrev pairObj : Graded × RevBraided Graded := (all, 𝟙_ (RevBraided Graded))

/-- The Frobenius algebra on the pair. -/
abbrev pairAlgebra : FrobeniusObj pairObj :=
  prodFrobenius all (𝟙_ (RevBraided Graded))

/-- The twist of the pairs. -/
def pairsTwist : 𝟭 (Graded × RevBraided Graded) ≅ 𝟭 (Graded × RevBraided Graded) :=
  NatIso.ofComponents (fun p => (gradedTwist.app p.1).prod
      ((RevBraided.twist gradedTwist).app p.2))
    (fun f => Prod.ext (gradedTwist.hom.naturality f.1)
      ((RevBraided.twist gradedTwist).hom.naturality f.2))

attribute [local instance] pairAlgebra pairingBraided

/-- The pairing of the group algebra and the unit is Δ-separable. -/
theorem pair_comul_mul : Δ[pairObj] ≫ μ[pairObj] = 𝟙 pairObj :=
  Prod.ext comul_mul (λ_ (𝟙_ (RevBraided Graded))).inv_hom_id

/-- Its pairing is symmetric. -/
theorem pair_pairing_symm :
    (β_ pairObj pairObj).hom ≫ pairsTwist.hom.app pairObj ▷ pairObj ≫ μ[pairObj] ≫ ε[pairObj] =
      μ[pairObj] ≫ ε[pairObj] := by
  refine Prod.ext pairing_symm ?_
  change (β_ (𝟙_ (RevBraided Graded)) (𝟙_ _)).hom ≫
    (RevBraided.twist gradedTwist).hom.app (𝟙_ _) ▷ _ ≫ (λ_ _).hom ≫ 𝟙 _ = (λ_ _).hom ≫ 𝟙 _
  exact unit_pairing_symm (C := RevBraided Graded)
    ((RevBraided.isRibbon_twist_iff (θ := gradedTwist)).2 (VecG.isRibbon_twist cocycle))

/-- An automorphism `s` of the pair does not make the image of the pairing symmetric if it
changes the value of the pairing at the lines of degrees `1` and `2`. -/
theorem image_pairing_symm_ne (s : pairObj ⟶ pairObj)
    (hs : VecG.mat ((β_ all all).hom ≫ s.1 ▷ all ≫ μ[all] ≫ ε[all])
        (((1 : ZMod 3), (2 : ZMod 3))) PUnit.unit *
      VecG.mat ((β_ (𝟙_ Graded) (𝟙_ Graded)).inv ≫ (s.2 : 𝟙_ Graded ⟶ 𝟙_ Graded) ▷ 𝟙_ Graded ≫
        (λ_ (𝟙_ Graded)).hom) (PUnit.unit, PUnit.unit) PUnit.unit ≠
      VecG.mat (μ[all] ≫ ε[all]) (((1 : ZMod 3), (2 : ZMod 3))) PUnit.unit) :
    letI F := DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)
    letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
    letI : FrobeniusObj (F.obj pairObj) := FrobeniusObj.map F pairObj
    (β_ (F.obj pairObj) (F.obj pairObj)).hom ≫ F.map s ▷ F.obj pairObj ≫ μ[F.obj pairObj] ≫
        ε[F.obj pairObj] ≠ μ[F.obj pairObj] ≫ ε[F.obj pairObj] := by
  intro h
  have h := map_pairing_symm_cancel (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded))
    pairObj s h
  obtain ⟨e, he⟩ := (DeligneProduct.isDeligneProduct_box (ZMod 7) Graded
    (RevBraided Graded)).exists_homEquiv (all ⊗ all) (𝟙_ Graded) (𝟙_ (RevBraided Graded) ⊗ 𝟙_ _)
      (𝟙_ (RevBraided Graded))
  have h' := e.injective ((he _ _).trans (h.trans (he _ _).symm))
  have h₁ := congrArg (TensorProduct.lift ((LinearMap.mul (ZMod 7) (ZMod 7)).compl₁₂
    ({ toFun := fun g => VecG.mat g (((1 : ZMod 3), (2 : ZMod 3))) PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (all ⊗ all ⟶ 𝟙_ Graded) →ₗ[ZMod 7] ZMod 7)
    ({ toFun := fun g => VecG.mat (g : 𝟙_ Graded ⊗ 𝟙_ Graded ⟶ 𝟙_ Graded)
         (PUnit.unit, PUnit.unit) PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (𝟙_ (RevBraided Graded) ⊗ 𝟙_ _ ⟶ 𝟙_ (RevBraided Graded)) →ₗ[ZMod 7] ZMod 7))) h'
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply] at h₁
  exact hs h₁

/-- The image of the group algebra has `ε ∘ η ≠ 0`: its value is `3`. -/
theorem image_one_counit_ne_zero :
    letI F := DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)
    letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
    letI : FrobeniusObj (F.obj pairObj) := FrobeniusObj.map F pairObj
    η[F.obj pairObj] ≫ ε[F.obj pairObj] ≠ 0 := by
  intro h
  have h := map_one_counit_eq_zero (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded))
    pairObj h
  obtain ⟨e, he⟩ := (DeligneProduct.isDeligneProduct_box (ZMod 7) Graded
    (RevBraided Graded)).exists_homEquiv (𝟙_ Graded) (𝟙_ Graded) (𝟙_ (RevBraided Graded))
      (𝟙_ (RevBraided Graded))
  have h' := e.injective (((he _ _).trans h).trans e.map_zero.symm)
  have h₁ := congrArg (TensorProduct.lift ((LinearMap.mul (ZMod 7) (ZMod 7)).compl₁₂
    ({ toFun := fun g => VecG.mat g PUnit.unit PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (𝟙_ Graded ⟶ 𝟙_ Graded) →ₗ[ZMod 7] ZMod 7)
    ({ toFun := fun g => VecG.mat (g : 𝟙_ Graded ⟶ 𝟙_ Graded) PUnit.unit PUnit.unit
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (𝟙_ (RevBraided Graded) ⟶ 𝟙_ (RevBraided Graded)) →ₗ[ZMod 7] ZMod 7))) h'
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply,
    map_zero] at h₁
  revert h₁
  change VecG.mat (η[all] ≫ ε[all]) PUnit.unit PUnit.unit *
    VecG.mat (𝟙 (𝟙_ Graded) ≫ 𝟙 (𝟙_ Graded)) PUnit.unit PUnit.unit ≠ 0
  decide

end GradedAlgebra

end DefectTQFT.RTDefect

end
