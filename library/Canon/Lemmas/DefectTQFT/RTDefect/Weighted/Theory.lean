/-
Defect theories and symmetric monoidal functors.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Monoidal
import Canon.Lemmas.DefectTQFT.RTDefect.Weighted.Sums
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Defect theories are symmetric monoidal functors

A defect theory assigns spaces and maps to single defect surfaces and defect cobordisms, with one
isomorphism for every disjoint union.  The symmetric monoidal functors on the extended category of
defect bordisms with finite-dimensional values give all of them, each once.

## Main definitions and results

* `DefectTQFT.RTDefect.DefectTheory.functor`, `DefectTQFT.RTDefect.DefectTheory.functorBraided`: the
  symmetric monoidal functor of a defect theory.
* `DefectTQFT.RTDefect.DefectTheory.ofFunctor`: the defect theory of a symmetric monoidal functor.
* `DefectTQFT.RTDefect.DefectTheory.bijective_ofFunctor`: this is a bijection.
-/

open CategoryTheory MonoidalCategory FurtherTheory.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {R S S' T T' U : DefectSurface D} {N : ℕ} {k : Type v} [Field k]

/-- The flat weighted bordism of a renaming of vertices is that of a cylinder. -/
theorem IsFlatHom.exists_isRenaming {f : ℕ → ℕ} {hf : Set.InjOn f S.shape.complex.vertices}
    {hT : T.shape.complex = S.shape.complex.map f} (h : IsFlatHom (DefectObj.renameHom f hf hT)) :
    ∃ A : DefectCobordism S T, A.IsRenaming f ∧ A.toWeighted N = h.weighted N := by
  obtain ⟨M, hM, -⟩ := id h
  exact ⟨FurtherTheory.withEnds M S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian 0,
    ⟨rfl, Quotient.exact hM⟩, WeightedBordism.ext hM (Int.cast_zero (R := ZMod N))⟩

/-- The identity cylinder of a defect surface. -/
theorem exists_identity (S : DefectSurface D) :
    ∃ I : DefectCobordism S S, I.weight = 0 ∧ I.shape.toHom = 𝟙 S.shape ∧ I.IsRenaming id := by
  obtain ⟨I, hI, hs⟩ := FurtherTheory.exists_cylinder S 0
  have hw : I.weight = 0 := congrArg BordismB.ExtendedBordismB.weight hI
  have h : I.shape.toHom = 𝟙 S.shape :=
    (congrArg DefectBordism.toHom hs).trans (DefectBordism.toHom_cylinder _)
  exact ⟨I, hw, h, FurtherTheory.isRenaming_id_of_toHom hw h⟩

namespace DefectTheory

variable (Z : DefectTheory k D N)

/-- The map of a weighted defect bordism. -/
def mapWeighted (f : WeightedBordism S T N) : Z.obj S ⟶ Z.obj T :=
  Z.map f.exists_toWeighted_eq.choose

theorem mapWeighted_toWeighted (M : DefectCobordism S T) :
    Z.mapWeighted (M.toWeighted N) = Z.map M :=
  Z.map_congr _ _
    (DefectCobordism.toWeighted_eq_iff.1 (M.toWeighted N).exists_toWeighted_eq.choose_spec)

theorem mapWeighted_id (S : DefectSurface D) : Z.mapWeighted (WeightedBordism.id S N) = 𝟙 _ := by
  obtain ⟨I, hw, hI, h⟩ := exists_identity S
  have e : I.toWeighted N = WeightedBordism.id S N :=
    WeightedBordism.ext hI ((congrArg Int.cast hw).trans Int.cast_zero)
  rw [← e, mapWeighted_toWeighted, Z.map_id S I h]

theorem mapWeighted_comp (f : WeightedBordism S T N) (g : WeightedBordism T U N) :
    Z.mapWeighted (f.comp g) = Z.mapWeighted f ≫ Z.mapWeighted g := by
  obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
  obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
  obtain ⟨X, hX⟩ := FurtherTheory.RTDefect.exists_isGluing M M'
  rw [WeightedBordism.comp_toWeighted hX, mapWeighted_toWeighted, mapWeighted_toWeighted,
    mapWeighted_toWeighted, Z.map_comp _ _ _ hX]

/-- The functor of a defect theory on the extended category of defect bordisms. -/
def functor : ExtendedBord D N ⥤ FGModuleCat.{v} k where
  obj S := ⟨Z.obj S.surface, Z.finite _⟩
  map f := ObjectProperty.homMk (Z.mapWeighted f)
  map_id S := ObjectProperty.hom_ext _ (Z.mapWeighted_id S.surface)
  map_comp f g := ObjectProperty.hom_ext _ (Z.mapWeighted_comp f g)

theorem mapWeighted_tensor (f : WeightedBordism S S' N) (g : WeightedBordism T T' N) :
    (Z.mapWeighted f ⊗ₘ Z.mapWeighted g) ≫ (Z.μ (isSum_sumSurface S' T')).hom =
      (Z.μ (isSum_sumSurface S T)).hom ≫ Z.mapWeighted (f.tensor g) := by
  obtain ⟨M, rfl⟩ := f.exists_toWeighted_eq
  obtain ⟨M', rfl⟩ := g.exists_toWeighted_eq
  rw [WeightedBordism.tensor_toWeighted, mapWeighted_toWeighted, mapWeighted_toWeighted,
    mapWeighted_toWeighted]
  exact Z.μ_natural _ _ _ _ _ (isUnion_sumCobordism M M')

/-- The structure isomorphisms of the functor of a defect theory. -/
def coreMonoidal : Z.functor.CoreMonoidal where
  εIso := ObjectProperty.isoMk _ (Z.ε (U := emptyDefectSurface D) rfl)
  μIso S T := ObjectProperty.isoMk _ (Z.μ (isSum_sumSurface S.surface T.surface))
  μIso_hom_natural_left f X := ObjectProperty.hom_ext _ (by
    have h := Z.mapWeighted_tensor f (WeightedBordism.id X.surface N)
    rw [mapWeighted_id, tensorHom_id] at h
    exact h)
  μIso_hom_natural_right X f := ObjectProperty.hom_ext _ (by
    have h := Z.mapWeighted_tensor (WeightedBordism.id X.surface N) f
    rw [mapWeighted_id, id_tensorHom] at h
    exact h)
  associativity R S T := ObjectProperty.hom_ext _ (by
    obtain ⟨A, hA, e⟩ := (IsFlatHom.associator R.surface S.surface T.surface).exists_isRenaming
      (N := N)
    have h := (congrArg Z.mapWeighted e).symm.trans (Z.mapWeighted_toWeighted A)
    exact (congrArg (_ ≫ _ ≫ ·) h).trans (Z.associativity _ _ _ _ A hA))
  left_unitality S := ObjectProperty.hom_ext _ (by
    obtain ⟨A, hA, e⟩ := (IsFlatHom.leftUnitor S.surface).exists_isRenaming (N := N)
    have h := (congrArg Z.mapWeighted e).symm.trans (Z.mapWeighted_toWeighted A)
    exact (Z.left_unitality _ _ A hA).trans (congrArg (_ ≫ _ ≫ ·) h.symm))
  right_unitality S := ObjectProperty.hom_ext _ (by
    obtain ⟨A, hA, e⟩ := (IsFlatHom.rightUnitor S.surface).exists_isRenaming (N := N)
    have h := (congrArg Z.mapWeighted e).symm.trans (Z.mapWeighted_toWeighted A)
    exact (Z.right_unitality _ _ A hA).trans (congrArg (_ ≫ _ ≫ ·) h.symm))

/-- The functor of a defect theory is symmetric monoidal. -/
@[instance_reducible]
def functorBraided : Z.functor.Braided where
  toMonoidal := Z.coreMonoidal.toMonoidal
  braided S T := ObjectProperty.hom_ext _ (by
    obtain ⟨A, hA, e⟩ := (IsFlatHom.braiding S.surface T.surface).exists_isRenaming (N := N)
    have h := (congrArg Z.mapWeighted e).symm.trans (Z.mapWeighted_toWeighted A)
    exact (congrArg (_ ≫ ·) h).trans (Z.braided _ _ A hA))

end DefectTheory

/-- A flat bordism followed by one of weight zero is determined by the class. -/
theorem WeightedBordism.IsFlat.comp_eq {a : WeightedBordism S T N} (ha : a.IsFlat)
    {f : WeightedBordism T U N} {b : WeightedBordism S U N} (hb : b.IsFlat) (hf : f.weight = 0)
    (h : a.bordism ≫ f.bordism = b.bordism) : a.comp f = b :=
  WeightedBordism.ext h (by
    rw [comp_weight_of_push f ha.push_eq, ha.weight_eq, hb.weight_eq, hf, add_zero])

namespace ExtendedBord

/-- Any disjoint union of two surfaces is isomorphic to the standard one. -/
def sumIso (h : DefectSurface.IsSum S T U) :
    (⟨S⟩ ⊗ ⟨T⟩ : ExtendedBord D N) ≅ ⟨U⟩ :=
  flatIso (eqToIso h.shape_eq.symm) (IsFlatHom.of_isSum h).1 (IsFlatHom.of_isSum h).2

/-- Any surface without points is isomorphic to the unit object. -/
def emptyIso (h : U.IsEmptySurface) : 𝟙_ (ExtendedBord D N) ≅ ⟨U⟩ :=
  flatIso (eqToIso h.shape_eq.symm) (IsFlatHom.of_isEmptySurface h).1
    (IsFlatHom.of_isEmptySurface h).2

/-- The morphism of a defect cobordism. -/
def homMk (M : DefectCobordism S T) : (⟨S⟩ : ExtendedBord D N) ⟶ ⟨T⟩ := M.toWeighted N

theorem tensor_homMk_comp_sumIso (hU : DefectSurface.IsSum S T U) {U' : DefectSurface D}
    (hU' : DefectSurface.IsSum S' T' U') {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism U U'} (hX : DefectCobordism.IsUnion M M' X) :
    (homMk (N := N) M ⊗ₘ homMk M') ≫ (sumIso hU').hom = (sumIso hU).hom ≫ homMk X := by
  refine WeightedBordism.comp_eq_comp (IsFlatHom.of_isSum hU').1.isFlat_weighted
    (IsFlatHom.of_isSum hU).1.isFlat_weighted ?_ ?_
  · obtain ⟨_, _, _, rfl, -⟩ := id hU
    obtain ⟨_, _, _, rfl, -⟩ := id hU'
    have h : X.shape.toHom = M.shape.toHom ⊗ₘ M'.shape.toHom := Quotient.sound hX.2
    exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
  · show (M.weight : ZMod N) + M'.weight = X.weight
    rw [hX.1, Int.cast_add]

theorem sumIso_comp_assoc {RS ST L L' : DefectSurface D} (hRS : DefectSurface.IsSum R S RS)
    (hL : DefectSurface.IsSum RS T L) (hST : DefectSurface.IsSum S T ST)
    (hL' : DefectSurface.IsSum R ST L') {A : DefectCobordism L L'} (hA : A.IsRenaming assocRename) :
    ((sumIso hRS).hom ▷ ⟨T⟩ ≫ (sumIso hL).hom) ≫ homMk A =
      (α_ (⟨R⟩ : ExtendedBord D N) ⟨S⟩ ⟨T⟩).hom ≫ ⟨R⟩ ◁ (sumIso hST).hom ≫ (sumIso hL').hom := by
  refine WeightedBordism.IsFlat.comp_eq
    (((IsFlatHom.of_isSum hRS).1.isFlat_weighted.tensor (WeightedBordism.isFlat_id T)).comp
      (IsFlatHom.of_isSum hL).1.isFlat_weighted)
    ((IsFlatHom.associator R S T).isFlat_weighted.comp
      (((WeightedBordism.isFlat_id R).tensor (IsFlatHom.of_isSum hST).1.isFlat_weighted).comp
        (IsFlatHom.of_isSum hL').1.isFlat_weighted))
    ((congrArg Int.cast hA.1).trans Int.cast_zero) ?_
  obtain ⟨_, _, _, rfl, -⟩ := id hRS
  obtain ⟨_, _, _, rfl, -⟩ := id hST
  obtain ⟨_, _, _, rfl, -⟩ := id hL
  obtain ⟨_, _, _, rfl, -⟩ := id hL'
  have h : A.shape.toHom = (α_ R.shape S.shape T.shape).hom :=
    hA.toHom_eq injective_assocRename.injOn (DefectObj.complex_assoc _ _ _)
  show ((𝟙 (R.shape ⊗ S.shape) ⊗ₘ 𝟙 T.shape) ≫ 𝟙 ((R.shape ⊗ S.shape) ⊗ T.shape)) ≫ A.shape.toHom =
    (α_ R.shape S.shape T.shape).hom ≫ (𝟙 R.shape ⊗ₘ 𝟙 (S.shape ⊗ T.shape)) ≫
      𝟙 (R.shape ⊗ (S.shape ⊗ T.shape))
  rw [h]
  simp

/-- A morphism that drops an empty first summand. -/
theorem eqToHom_tensor_comp_half {X M : DefectObj D} (hX : X = 𝟙_ (DefectObj D))
    {φ : X.tensor M ⟶ M} (hφ : ∀ hf hN, φ = DefectObj.renameHom (· / 2) hf hN) :
    ((eqToHom hX.symm ⊗ₘ 𝟙 M) ≫ 𝟙 (X ⊗ M)) ≫ φ = (λ_ M).hom := by
  subst hX
  obtain rfl : φ = (λ_ M).hom :=
    hφ (DefectObj.injOn_half_emptyTensor M) (DefectObj.complex_half_emptyTensor M)
  simp

/-- A morphism that drops an empty second summand. -/
theorem tensor_eqToHom_comp_half {X M : DefectObj D} (hX : X = 𝟙_ (DefectObj D))
    {φ : M.tensor X ⟶ M} (hφ : ∀ hf hN, φ = DefectObj.renameHom (· / 2) hf hN) :
    ((𝟙 M ⊗ₘ eqToHom hX.symm) ≫ 𝟙 (M ⊗ X)) ≫ φ = (ρ_ M).hom := by
  subst hX
  obtain rfl : φ = (ρ_ M).hom :=
    hφ (DefectObj.injOn_half_tensorEmpty M) (DefectObj.complex_half_tensorEmpty M)
  simp

theorem emptyIso_sumIso_comp_left {E : DefectSurface D} (hE : E.IsEmptySurface)
    (hU : DefectSurface.IsSum E S U) {A : DefectCobordism U S} (hA : A.IsRenaming fun v => v / 2) :
    ((emptyIso hE).hom ▷ ⟨S⟩ ≫ (sumIso hU).hom) ≫ homMk A =
      (λ_ (⟨S⟩ : ExtendedBord D N)).hom := by
  refine WeightedBordism.IsFlat.comp_eq
    (((IsFlatHom.of_isEmptySurface hE).1.isFlat_weighted.tensor (WeightedBordism.isFlat_id S)).comp
      (IsFlatHom.of_isSum hU).1.isFlat_weighted)
    (IsFlatHom.leftUnitor S).isFlat_weighted ((congrArg Int.cast hA.1).trans Int.cast_zero) ?_
  obtain ⟨_, _, _, rfl, -⟩ := id hU
  exact eqToHom_tensor_comp_half hE.shape_eq fun hf hN => hA.toHom_eq hf hN

theorem emptyIso_sumIso_comp_right {E : DefectSurface D} (hE : E.IsEmptySurface)
    (hU : DefectSurface.IsSum S E U) {A : DefectCobordism U S} (hA : A.IsRenaming fun v => v / 2) :
    (⟨S⟩ ◁ (emptyIso hE).hom ≫ (sumIso hU).hom) ≫ homMk A =
      (ρ_ (⟨S⟩ : ExtendedBord D N)).hom := by
  refine WeightedBordism.IsFlat.comp_eq
    (((WeightedBordism.isFlat_id S).tensor (IsFlatHom.of_isEmptySurface hE).1.isFlat_weighted).comp
      (IsFlatHom.of_isSum hU).1.isFlat_weighted)
    (IsFlatHom.rightUnitor S).isFlat_weighted ((congrArg Int.cast hA.1).trans Int.cast_zero) ?_
  obtain ⟨_, _, _, rfl, -⟩ := id hU
  exact tensor_eqToHom_comp_half hE.shape_eq fun hf hN => hA.toHom_eq hf hN

theorem sumIso_comp_swap {U' : DefectSurface D} (hU : DefectSurface.IsSum S T U)
    (hU' : DefectSurface.IsSum T S U') {B : DefectCobordism U U'} (hB : B.IsRenaming swapRename) :
    (sumIso hU).hom ≫ homMk B =
      (β_ (⟨S⟩ : ExtendedBord D N) ⟨T⟩).hom ≫ (sumIso hU').hom := by
  refine WeightedBordism.IsFlat.comp_eq (IsFlatHom.of_isSum hU).1.isFlat_weighted
    ((IsFlatHom.braiding S T).isFlat_weighted.comp (IsFlatHom.of_isSum hU').1.isFlat_weighted)
    ((congrArg Int.cast hB.1).trans Int.cast_zero) ?_
  obtain ⟨_, _, _, rfl, -⟩ := id hU
  obtain ⟨_, _, _, rfl, -⟩ := id hU'
  have h : B.shape.toHom = (β_ S.shape T.shape).hom :=
    hB.toHom_eq injective_swapRename.injOn (DefectObj.complex_swap _ _)
  exact (Category.id_comp _).trans (h.trans (Category.comp_id _).symm)

end ExtendedBord

open ExtendedBord Functor

/-- The defect theory of a symmetric monoidal functor on the extended category of defect
bordisms. -/
def DefectTheory.ofFunctor (F : ExtendedBord D N ⥤ FGModuleCat.{v} k) (hF : F.Braided) :
    DefectTheory k D N where
  obj S := (F.obj ⟨S⟩).obj
  map M := (F.map (homMk M)).hom
  μ h := (ModuleCat.isFG k).ι.mapIso (Monoidal.μIso F ⟨_⟩ ⟨_⟩ ≪≫ F.mapIso (sumIso h))
  ε h := (ModuleCat.isFG k).ι.mapIso (Monoidal.εIso F ≪≫ F.mapIso (emptyIso h))
  map_comp M M' X h := congrArg (·.hom)
    ((congrArg F.map (WeightedBordism.comp_toWeighted h).symm).trans (F.map_comp _ _))
  map_congr M M' h := congrArg (fun f => (F.map f).hom) (DefectCobordism.toWeighted_eq_iff.2 h)
  map_id S I h := by
    have e : homMk I = 𝟙 (⟨S⟩ : ExtendedBord D N) := WeightedBordism.ext
      ((h.toHom_eq (Set.injOn_id _) StratifiedComplex.map_id.symm).trans
        (DefectObj.renameHom_eq_id fun _ _ => rfl)) ((congrArg Int.cast h.1).trans Int.cast_zero)
    rw [e, F.map_id]
    rfl
  μ_natural {_ _ _ _ _ _} hU hU' M M' X hX := congrArg (·.hom) <|
    show (F.map (homMk M) ⊗ₘ F.map (homMk M')) ≫ LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU').hom =
      (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU).hom) ≫ F.map (homMk X) by
    rw [LaxMonoidal.μ_natural_assoc, ← F.map_comp, tensor_homMk_comp_sumIso hU hU' hX, F.map_comp,
      Category.assoc]
  associativity {_ _ _ _ _ _ _} hRS hL hST hL' A hA := congrArg (·.hom) <|
    show (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hRS).hom) ▷ F.obj _ ≫
      (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hL).hom) ≫ F.map (homMk A) =
      (α_ (F.obj _) (F.obj _) (F.obj _)).hom ≫ F.obj _ ◁ (LaxMonoidal.μ F _ _ ≫
        F.map (sumIso hST).hom) ≫ LaxMonoidal.μ F _ _ ≫ F.map (sumIso hL').hom by
    have h := congrArg F.map (sumIso_comp_assoc (N := N) hRS hL hST hL' hA)
    simp only [F.map_comp, Category.assoc] at h
    rw [comp_whiskerRight, Category.assoc, Category.assoc, LaxMonoidal.μ_natural_left_assoc, h,
      LaxMonoidal.associativity_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      LaxMonoidal.μ_natural_right_assoc]
  left_unitality {_ _ _} hE hU A hA := congrArg (·.hom) <|
    show (λ_ (F.obj _)).hom = (LaxMonoidal.ε F ≫ F.map (emptyIso hE).hom) ▷ F.obj _ ≫
      (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU).hom) ≫ F.map (homMk A) by
    have h := congrArg F.map (emptyIso_sumIso_comp_left (N := N) hE hU hA)
    simp only [F.map_comp, Category.assoc] at h
    rw [comp_whiskerRight, Category.assoc, Category.assoc, LaxMonoidal.μ_natural_left_assoc, h,
      LaxMonoidal.left_unitality]
  right_unitality {_ _ _} hE hU A hA := congrArg (·.hom) <|
    show (ρ_ (F.obj _)).hom = F.obj _ ◁ (LaxMonoidal.ε F ≫ F.map (emptyIso hE).hom) ≫
      (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU).hom) ≫ F.map (homMk A) by
    have h := congrArg F.map (emptyIso_sumIso_comp_right (N := N) hE hU hA)
    simp only [F.map_comp, Category.assoc] at h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      LaxMonoidal.μ_natural_right_assoc, h, LaxMonoidal.right_unitality]
  braided {_ _ _ _} hU hU' B hB := congrArg (·.hom) <|
    show (LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU).hom) ≫ F.map (homMk B) =
      (β_ (F.obj _) (F.obj _)).hom ≫ LaxMonoidal.μ F _ _ ≫ F.map (sumIso hU').hom by
    rw [Category.assoc, ← F.map_comp, sumIso_comp_swap hU hU' hB, F.map_comp,
      LaxBraided.braided_assoc]
  finite S := (F.obj _).property

namespace DefectTheory

/-- The theory of a functor gives the functor back. -/
theorem functor_ofFunctor (F : ExtendedBord D N ⥤ FGModuleCat.{v} k) (hF : F.Braided) :
    (ofFunctor F hF).functor = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun S T f => ?_
  have h : F.map (homMk f.exists_toWeighted_eq.choose) = F.map f :=
    congrArg F.map (WeightedBordism.exists_toWeighted_eq f).choose_spec
  exact h.trans ((Category.comp_id _).trans (Category.id_comp _)).symm

variable (Z : DefectTheory k D N)

/-- The isomorphism of any disjoint union is that of the standard one followed by a cylinder. -/
theorem μ_comp_mapWeighted (h : DefectSurface.IsSum S T U) :
    (Z.μ (isSum_sumSurface S T)).hom ≫ Z.mapWeighted ((IsFlatHom.of_isSum h).1.weighted N) =
      (Z.μ h).hom := by
  obtain ⟨M, hM, -⟩ := (IsFlatHom.of_isSum h).1
  obtain ⟨I, hI, hI', hI''⟩ := exists_identity S
  obtain ⟨J, hJ, hJ', hJ''⟩ := exists_identity T
  set X := FurtherTheory.withEnds M (sumSurface S T).lagrangian (sumSurface S T).isLagrangian
    U.lagrangian U.isLagrangian 0
  have hX : DefectCobordism.IsUnion I J X := by
    refine ⟨by rw [hI, hJ]; rfl, ?_⟩
    obtain ⟨_, _, _, rfl, -⟩ := id h
    have hM : X.shape.toHom = I.shape.toHom ⊗ₘ J.shape.toHom := by
      rw [hI', hJ', id_tensorHom_id]
      exact hM
    exact Quotient.exact hM
  have e : X.toWeighted N = (IsFlatHom.of_isSum h).1.weighted N :=
    WeightedBordism.ext hM (Int.cast_zero (R := ZMod N))
  have := Z.μ_natural (isSum_sumSurface S T) h I J X hX
  rw [Z.map_id S I hI'', Z.map_id T J hJ'', id_tensorHom_id, Category.id_comp] at this
  rw [← e, mapWeighted_toWeighted, this]

/-- An empty first summand is removed by a cylinder. -/
theorem exists_half_left {E : DefectSurface D} (hE : E.IsEmptySurface) (S : DefectSurface D) :
    ∃ A : DefectCobordism (sumSurface E S) S, A.IsRenaming fun v => v / 2 := by
  have key : ∀ {X M : DefectObj D} (hX : X = 𝟙_ (DefectObj D)), ∃ hf hN,
      (eqToHom hX ⊗ₘ 𝟙 M) ≫ (λ_ M).hom = DefectObj.renameHom (M := X ⊗ M) (· / 2) hf hN := by
    rintro _ M rfl
    exact ⟨DefectObj.injOn_half_emptyTensor M, DefectObj.complex_half_emptyTensor M, by simp; rfl⟩
  have h := IsFlatHom.of_isFlat (((IsFlatHom.of_isEmptySurface hE).2.isFlat_weighted.tensor
    (WeightedBordism.isFlat_id S)).comp ((IsFlatHom.leftUnitor S).isFlat_weighted (N := 0)))
  obtain ⟨hf, hN, e⟩ := key (M := S.shape) hE.shape_eq
  obtain ⟨A, hA, -⟩ := (e ▸ h : IsFlatHom (S := sumSurface E S) (T := S)
    (DefectObj.renameHom (· / 2) hf hN)).exists_isRenaming (N := 0)
  exact ⟨A, hA⟩

/-- Two isomorphisms of the unit object onto one object agree when both satisfy the left unit
condition for some object isomorphic to the unit object. -/
theorem eq_of_leftUnitor_eq {C : Type*} [Category* C] [MonoidalCategory C] {X P : C}
    (e : 𝟙_ C ≅ P) {a b : 𝟙_ C ≅ X} {m : X ⊗ P ⟶ P} (ha : (λ_ P).hom = a.hom ▷ P ≫ m)
    (hb : (λ_ P).hom = b.hom ▷ P ≫ m) : a = b := by
  have : IsIso (a.hom ▷ P ≫ m) := ha ▸ inferInstance
  have := IsIso.of_isIso_comp_left (a.hom ▷ P) m
  ext
  rw [← MonoidalCategory.whiskerRight_iff, ← cancel_mono (X ◁ e.hom), ← whisker_exchange,
    ← whisker_exchange, (cancel_mono m).1 (ha.symm.trans hb)]

/-- The functor of a defect theory gives the theory back. -/
theorem ofFunctor_functor : ofFunctor Z.functor Z.functorBraided = Z := by
  have hmap : ∀ {S T : DefectSurface D} (M : DefectCobordism S T),
      (ofFunctor Z.functor Z.functorBraided).map M = Z.map M := Z.mapWeighted_toWeighted
  have hμ : ∀ {S T U : DefectSurface D} (h : DefectSurface.IsSum S T U),
      (ofFunctor Z.functor Z.functorBraided).μ h = Z.μ h :=
    fun h => Iso.ext (Z.μ_comp_mapWeighted h)
  have hε : ∀ {U : DefectSurface D} (h : U.IsEmptySurface),
      (ofFunctor Z.functor Z.functorBraided).ε h = Z.ε h := fun {U} h => by
    obtain ⟨A, hA⟩ := exists_half_left h (emptyDefectSurface D)
    have h₁ := (ofFunctor Z.functor Z.functorBraided).left_unitality h (isSum_sumSurface _ _) A hA
    rw [hmap, hμ] at h₁
    exact eq_of_leftUnitor_eq (Z.ε (U := emptyDefectSurface D) rfl) h₁
      (Z.left_unitality h (isSum_sumSurface _ _) A hA)
  cases Z
  exact (mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun _ => funext fun _ => funext hmap),
    heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext hμ),
    heq_of_eq (funext fun _ => funext hε)⟩

/-- **A defect theory is a symmetric monoidal functor** to finite-dimensional vector spaces on the
extended category of defect bordisms, which has the pairs `(Σ, λ)` as objects and the pairs `(M, n)`
as morphisms: these functors correspond to the defect theories one to one. -/
theorem bijective_ofFunctor : Function.Bijective (fun F => ofFunctor F.1 F.2 :
    (Σ F : ExtendedBord D N ⥤ FGModuleCat.{v} k, F.Braided) → DefectTheory k D N) := by
  refine ⟨fun ⟨F, hF⟩ ⟨G, hG⟩ h => ?_, fun Z => ⟨⟨_, Z.functorBraided⟩, Z.ofFunctor_functor⟩⟩
  obtain rfl : F = G :=
    (functor_ofFunctor F hF).symm.trans ((congrArg functor h).trans (functor_ofFunctor G hG))
  obtain ⟨-, -, hμ, hε⟩ := mk.inj h
  refine congrArg (Sigma.mk F) (Braided.toMonoidal_injective F (Monoidal.toLaxMonoidal_injective F
    (LaxMonoidal.ext ?_ ?_)))
  · have h := congrFun (congrFun (eq_of_heq hε) (emptyDefectSurface D)) rfl
    exact (cancel_mono (F.map (emptyIso (U := emptyDefectSurface D) rfl).hom)).1
      (ObjectProperty.hom_ext _ (congrArg Iso.hom h))
  · ext S T : 2
    have h := congrFun (congrFun (congrFun (congrFun (eq_of_heq hμ) S.surface) T.surface) _)
      (isSum_sumSurface S.surface T.surface)
    exact (cancel_mono (F.map (sumIso (isSum_sumSurface S.surface T.surface)).hom)).1
      (ObjectProperty.hom_ext _ (congrArg Iso.hom h))

end DefectTheory

end DefectTQFT.RTDefect

end
