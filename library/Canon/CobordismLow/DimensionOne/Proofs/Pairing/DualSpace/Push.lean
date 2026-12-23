import Canon.CobordismLow.DimensionOne
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeAlgebra

/-!
# Universal arrows under maps of symmetric monoidal Segal spaces

A map of symmetric monoidal Segal spaces carries the comparison of tensor products with folds to
that of the target, compatibly with the associators.  So it carries a universal arrow from the
fold to the unit with dualizable first object to a universal arrow.

## Main results

* `CobordismLow.DimensionOne.exists_tensorator_map`: the tensorator of a map.
* `CobordismLow.DimensionOne.IsUniversalArrow.map`: images of universal arrows.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

section Algebra

universe v v' u u'

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D']

/-- A functor with a natural tensorator compatible with the associators carries an exact pairing
to an exact pairing, whatever isomorphism identifies the units. -/
theorem exists_exactPairing_map (Φ : D ⥤ D')
    (μ : ∀ X Y : D, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y))
    (hμ : ∀ {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    (ha : ∀ X Y Z : D, (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
      (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)
    (η : 𝟙_ D' ≅ Φ.obj (𝟙_ D)) {x y : D} (p : ExactPairing y x) :
    ∃ q : ExactPairing (Φ.obj y) (Φ.obj x),
      q.evaluation' = (μ x y).hom ≫ Φ.map p.evaluation' ≫ η.inv := by
  let c : 𝟙_ D' ⟶ Φ.obj y ⊗ Φ.obj x := η.hom ≫ Φ.map p.coevaluation' ≫ (μ y x).inv
  have hl := @Functor.tensorator_natural_left _ _ _ _ _ _ Φ μ hμ
  have hr := @Functor.tensorator_natural_right _ _ _ _ _ _ Φ μ hμ
  have hl' : ∀ {X Y : D} (f : X ⟶ Y) (W : D),
      Φ.map f ▷ Φ.obj W = (μ X W).hom ≫ Φ.map (f ▷ W) ≫ (μ Y W).inv := fun f W => by
    rw [← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr' : ∀ (W : D) {X Y : D} (f : X ⟶ Y),
      Φ.obj W ◁ Φ.map f = (μ W X).hom ≫ Φ.map (W ◁ f) ≫ (μ W Y).inv := fun W X Y f => by
    rw [← Category.assoc, ← hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine exists_exactPairing_of_isIso_snakes _ c c ?_ ?_
  · have hm : Φ.obj x ◁ (μ y x).inv ≫ (α_ (Φ.obj x) (Φ.obj y) (Φ.obj x)).inv ≫
        (μ x y).hom ▷ Φ.obj x = (μ x (y ⊗ x)).hom ≫ Φ.map (α_ x y x).inv ≫
          (μ (x ⊗ y) x).inv := by
      rw [← cancel_mono ((μ (x ⊗ y) x).hom ≫ Φ.map (α_ x y x).hom)]
      simp [ha, ← Φ.map_comp]
    have e : Φ.obj x ◁ c ≫ (α_ (Φ.obj x) (Φ.obj y) (Φ.obj x)).inv ≫
          ((μ x y).hom ≫ Φ.map p.evaluation' ≫ η.inv) ▷ Φ.obj x =
        Φ.obj x ◁ η.hom ≫ (μ x (𝟙_ D)).hom ≫
          Φ.map (x ◁ p.coevaluation' ≫ (α_ x y x).inv ≫ p.evaluation' ▷ x) ≫
            (μ (𝟙_ D) x).inv ≫ η.inv ▷ Φ.obj x := by
      simp only [c, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Φ.map_comp]
      rw [reassoc_of% hm, hr', hl']
      simp
    rw [e, p.coevaluation_evaluation']
    infer_instance
  · have hm : (μ y x).inv ▷ Φ.obj y ≫ (α_ (Φ.obj y) (Φ.obj x) (Φ.obj y)).hom ≫
        Φ.obj y ◁ (μ x y).hom = (μ (y ⊗ x) y).hom ≫ Φ.map (α_ y x y).hom ≫
          (μ y (x ⊗ y)).inv := by
      rw [← cancel_mono (μ y (x ⊗ y)).hom]
      simp [← ha]
    have e : c ▷ Φ.obj y ≫ (α_ (Φ.obj y) (Φ.obj x) (Φ.obj y)).hom ≫
          Φ.obj y ◁ ((μ x y).hom ≫ Φ.map p.evaluation' ≫ η.inv) =
        η.hom ▷ Φ.obj y ≫ (μ (𝟙_ D) y).hom ≫
          Φ.map (p.coevaluation' ▷ y ≫ (α_ y x y).hom ≫ y ◁ p.evaluation') ≫
            (μ y (𝟙_ D)).inv ≫ Φ.obj y ◁ η.inv := by
      simp only [c, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Φ.map_comp]
      rw [reassoc_of% hm, hl', hr']
      simp
    rw [e, p.evaluation_coevaluation']
    infer_instance

end Algebra

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- The functor of homotopy categories of a map out of a symmetric monoidal Segal space has a
natural tensorator, compatible with the associators, which carries the comparison of tensor
products with folds to that of the target. -/
theorem exists_tensorator_map [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))] (h : InducedComparisons A)
    (hA : IsSymmetricMonoidal A) (h' : InducedComparisons A') (Z : A ⟶ A') :
    let Φ := hoCat.map (Z.app (1 : ℕ))
    ∃ μ : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y),
      (∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
        (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g)) ∧
      (∀ X Y Z, (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
        (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom) ∧
      ∀ T : hoCat (A.obj (2 : ℕ)),
        (μ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
            ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom ≫
            Φ.map (h.tensorIso.hom.app T) =
          (eqToHom (hoCat_map_app_obj Z _ T) ⊗ₘ eqToHom (hoCat_map_app_obj Z _ T)) ≫
            h'.tensorIso.hom.app ((hoCat.map (Z.app (2 : ℕ))).obj T) ≫
              eqToHom (hoCat_map_app_obj Z _ T).symm := by
  intro Φ
  have := isEquivalence_segalPair hA
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let W := (Functor.whiskeringLeft _ _ (hoCat (A'.obj (1 : ℕ)))).obj P
  let η₂ := tensorNatIsoOfEq (hoCat_map_comp_app Z (SegalGamma.segalMorphism 2 0))
    (hoCat_map_comp_app Z (SegalGamma.segalMorphism 2 1))
    (hoCat_map_comp_app Z (SegalGamma.ofFun (m' := 1) ![1, 1]))
    (Functor.isoWhiskerLeft (hoCat.map (Z.app (2 : ℕ))) h'.tensorIso)
  let θ : P ⋙ (Φ.prod Φ ⋙ tensor _) ≅ P ⋙ (tensor _ ⋙ Φ) :=
    η₂ ≪≫ Functor.isoWhiskerRight h.tensorIso.symm Φ
  let ν : Φ.prod Φ ⋙ tensor _ ≅ tensor _ ⋙ Φ := W.preimageIso θ
  have hν : ∀ T, ν.hom.app (P.obj T) ≫ Φ.map (h.tensorIso.hom.app T) = η₂.hom.app T := fun T => by
    rw [show ν.hom.app (P.obj T) = θ.hom.app T from
      congrArg (fun t => NatTrans.app t T) (W.map_preimage θ.hom)]
    simp [θ, ← Φ.map_comp]
    exact Category.comp_id _
  let μ : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y) := fun X Y => ν.app (X, Y)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g) := fun f g =>
    ν.hom.naturality (Prod.mkHom f g)
  have hT : ∀ T : hoCat (A.obj (2 : ℕ)), (μ _ _).hom ≫ Φ.map (h.tensorIso.hom.app T) =
      (eqToHom (hoCat_map_app_obj Z _ T) ⊗ₘ eqToHom (hoCat_map_app_obj Z _ T)) ≫
        h'.tensorIso.hom.app ((hoCat.map (Z.app (2 : ℕ))).obj T) ≫
          eqToHom (hoCat_map_app_obj Z _ T).symm := fun T =>
    (hν T).trans (by simp [η₂, tensorNatIsoOfEq])
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (μ _ _).hom ≫ Φ.map (tensorIsoAt A h.tensorIso f ha hb hc T).hom =
        (eqToHom (hoCat_map_app_obj Z a T) ⊗ₘ eqToHom (hoCat_map_app_obj Z b T)) ≫
          (tensorIsoAt A' h'.tensorIso f ha hb hc ((hoCat.map (Z.app k)).obj T)).hom ≫
            eqToHom (hoCat_map_app_obj Z c T).symm := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      Iso.app_hom, Iso.symm_hom, eqToIso.inv, Φ.map_comp, Category.assoc, eqToHom_map,
      eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    rw [← Category.assoc (μ _ _).hom, ← hμ, Category.assoc, eqToHom_map, eqToHom_map]
    erw [← Category.assoc (μ _ _).hom, hT]
    simp only [Category.assoc, eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    exact tensor_app_of_eq h'.tensorIso (hoCat_map_app_obj Z f T) _ _ _ _ _ _
  refine ⟨μ, hμ, fun X Y Z' => ?_, hT⟩
  obtain ⟨T, ⟨e⟩⟩ := (hA.isEquivalence_hoSegalFunctor 3).essSurj.mem_essImage ![X, Y, Z']
  refine Functor.tensorator_assoc_of_iso Φ μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
    (Pi.isoApp e 2).symm ?_
  refine Functor.tensorator_assoc_of_comparison Φ μ hμ _ _ _ _ _ _ _ _ (K _ _ _ _ T)
    (K _ _ _ _ T) (K _ _ _ _ T) (K _ _ _ _ T) (h.associator_eq T) ?_
  exact assoc_of_eq (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
    (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
    (hoCat_map_app_obj Z _ T) _ _ _ _ (h'.associator_eq ((hoCat.map (Z.app (3 : ℕ))).obj T))

/-- The image of a universal arrow from a fold to the unit, with dualizable first object, is
universal. -/
theorem IsUniversalArrow.map (hA : IsSymmetricMonoidal A) (hA' : IsSymmetricMonoidal A')
    (Z : A ⟶ A') {T : hoCat (A.obj (2 : ℕ))} {O : hoCat (A.obj (0 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj O}
    (hf : IsUniversalArrow A f)
    (hd : IsDualizable hA ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T).as)
    {f' : (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
        ((hoCat.map (Z.app (2 : ℕ))).obj T) ⟶
      (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![]))).obj
        ((hoCat.map (Z.app (0 : ℕ))).obj O)}
    (hf' : f' = eqToHom (hoCat_map_app_obj Z _ T).symm ≫ (hoCat.map (Z.app (1 : ℕ))).map f ≫
      eqToHom (hoCat_map_app_obj Z _ O)) :
    IsUniversalArrow A' f' := by
  let m := (hoSymmMonoidal hA).1
  let s := (hoSymmMonoidal hA).2
  let m' := (hoSymmMonoidal hA').1
  let s' := (hoSymmMonoidal hA').2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  obtain ⟨h'⟩ := hoSymmMonoidal_nonempty_comparisons hA'
  obtain ⟨μ, hμ, hassoc, hμT⟩ := exists_tensorator_map h hA h' Z
  let Φ := hoCat.map (Z.app (1 : ℕ))
  have hu : (SegalGamma.ofFun (m' := 1) ![] : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) =
      SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  let υ : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj O ≅ 𝟙_ _ :=
    eqToIso (by rw [hu]) ≪≫ (h.unitIso.app O).symm
  let η : 𝟙_ (hoCat (A'.obj (1 : ℕ))) ≅ Φ.obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) :=
    h'.unitIso.app ((hoCat.map (Z.app (0 : ℕ))).obj O) ≪≫
      eqToIso (hoCat_map_app_obj Z (SegalGamma.unitHom (1 : ℕ)) O).symm ≪≫
      Φ.mapIso (h.unitIso.app O).symm
  obtain ⟨p, hp⟩ := hf.exists_exactPairing h υ hA hd
  obtain ⟨q, hq⟩ := exists_exactPairing_map Φ μ hμ hassoc η p
  obtain ⟨q', hq'⟩ := exists_exactPairing_congr q
    (eqToIso (hoCat_map_app_obj Z (SegalGamma.segalMorphism 2 0) T).symm)
    (eqToIso (hoCat_map_app_obj Z (SegalGamma.segalMorphism 2 1) T).symm)
  refine isUniversalArrow_of_exactPairing h'
    (eqToIso (hoCat_map_app_obj Z _ O).symm ≪≫ Φ.mapIso υ ≪≫ η.symm) hA' q' ?_
  rw [hq', hq, hp, Φ.map_comp, ← Category.assoc (μ _ _).hom, ← Category.assoc (μ _ _).hom]
  erw [hμT]
  subst hf'
  simp
  rfl

end CobordismLow.DimensionOne
