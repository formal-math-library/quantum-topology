import Canon.CobordismLow.DimensionOne
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Dualizable objects in the fold calculus of the homotopy categories

The homotopy categories of the values of a symmetric monoidal Segal space form a diagram over
Segal's category with invertible Segal functors. The monoidal structure of that diagram is read
off the Segal space, so being dualizable can be tested in it; a map of symmetric monoidal Segal
spaces keeps dualizable objects, and reflects them when it is fully faithful on homotopy
categories with all dualizable objects in its image.

## Main results

* `CobordismLow.DualLink.nonempty_inducedComparisons_hoDiagram`
* `CobordismLow.DualLink.isDualizable_iff_hasRightDual`
* `CobordismLow.DualLink.isDualizable_objMap`, `CobordismLow.DualLink.isDualizable_of_objMap`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismLow.DualLink

/-- The homotopy categories of a symmetric monoidal Segal space have invertible Segal
functors. -/
theorem segalDiagram_hoDiagram {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) : SegalDiagram (hoDiagram A) :=
  fun m => hA.isEquivalence_hoSegalFunctor m

/-- Folding the unit in on the left is the left unitor. -/
theorem fold_baseIso {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hP : SegalDiagram (hoDiagram A)) {X : hoCat (A.obj (1 : ℕ))}
    {z : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)} (hz : z = gammaToZero 1 ≫ gammaFromZero)
    (s : GammaSplit z (@CategoryStruct.id SegalGamma _ (1 : ℕ))
      (@CategoryStruct.id SegalGamma _ (1 : ℕ)))
    (jx : X ⟶ (hoCat.map (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).obj X) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
    hP.fold (W := X) s ((hP.baseIso (m := 1) X).hom ≫ eqToHom
        (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm)) jx =
      (hP.leftIso X).hom ≫ jx := by
  subst hz
  exact (congrArg (fun t => hP.fold (W := X) s t jx) (Category.comp_id _)).trans
    (hP.leftIso_fold (m := 1) s (W := X) jx).symm

/-- The structure of the fold calculus is read off the Segal space. -/
theorem nonempty_inducedComparisons_hoDiagram {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) :
    Nonempty (@InducedComparisons 0 A (segalDiagram_hoDiagram hA).monoidalCategory
      (segalDiagram_hoDiagram hA).symmetricCategory) := by
  have hP := segalDiagram_hoDiagram hA
  let M : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let S : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ M := hP.symmetricCategory
  let τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
    tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) :=
    NatIso.ofComponents (fun T => hP.pairIso.app T) fun φ => hP.pairIso.hom.naturality φ
  have hu : SegalGamma.unitHom (1 : ℕ) = gammaFromZero := SegalGamma.hom_ext (by decide)
  let ε : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) :=
    NatIso.ofComponents
      (fun T => (gammaPr (hoDiagram A) gammaFromZero).mapIso (hP.zeroIso _ T) ≪≫
        eqToIso (congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm))
      (fun {T T'} φ => by
        have e := Functor.congr_hom (congrArg (fun f => hoCat.map (A.map f)) hu) φ
        let G := hoCat.map (A.map gammaFromZero)
        let ζ := fun W : hoCat (A.obj (0 : ℕ)) => hP.zeroIso (hP.lift Fin.elim0) W
        have h₁ := congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm
        have h₂ := congrArg (fun f => (hoCat.map (A.map f)).obj T') hu.symm
        change 𝟙 _ ≫ G.map (ζ T').hom ≫ eqToHom h₂ =
          (G.map (ζ T).hom ≫ eqToHom h₁) ≫ (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).map φ
        rw [e, Category.id_comp, show (ζ T').hom = (ζ T).hom ≫ φ from hP.zero_hom_ext _ _]
        simp [G]
        exact (congrArg (· ≫ eqToHom h₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  have key : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)) {X Y : hoCat (A.obj (1 : ℕ))}
      (jx : X ⟶ (hoCat.map (A.map a)).obj T) (jy : Y ⟶ (hoCat.map (A.map b)).obj T),
      (jx ⊗ₘ jy) ≫ (tensorIsoAt A τ f ha hb hc T).hom =
        hP.fold (W := T) ⟨f, ha, hb, hc⟩ jx jy := by
    intro k f a b c ha hb hc T X Y jx jy
    exact (hP.fold_eq (W := T) ⟨f, ha, hb, hc⟩ jx jy).symm
  have key₀ : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)),
      (tensorIsoAt A τ f ha hb hc T).hom =
        hP.fold (W := T) ⟨f, ha, hb, hc⟩ (𝟙 ((hoCat.map (A.map a)).obj T))
          (𝟙 ((hoCat.map (A.map b)).obj T)) := fun f _ _ _ ha hb hc T => by
    rw [← key, id_tensorHom_id, Category.id_comp]
  refine ⟨⟨hA, τ, ε, fun T => ?_, fun T => ?_, fun X => ?_⟩⟩
  · rw [← id_tensorHom, ← tensorHom_id, key, key, key₀, key₀]
    exact hP.assocIso_fold (W := T) _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
  · have e : τ.hom.app T = (tensorIsoAt A τ (𝟙 _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) T).hom := by
      have hT : (hoCat.map (A.map (𝟙 _))).obj T = T :=
        (congrArg (fun F : hoCat (A.obj (2 : ℕ)) ⥤ hoCat (A.obj (2 : ℕ)) => F.obj T)
          ((congrArg hoCat.map (A.map_id _)).trans (hoCat.map_id _)))
      rw [NatTrans.congr τ.hom hT.symm]
      simp [tensorIsoAt, hoGammaCompIso, eqToHom_map]
    rw [e, key₀, key₀]
    exact hP.braidIso_fold (W := T) _ _ _ _
  · let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    let jx : X ⟶ (hoCat.map (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).obj X :=
      (hoGammaIdIso A X).inv
    let z := f₀ ≫ SegalGamma.unitHom (1 : ℕ)
    have hz : z = gammaToZero 1 ≫ gammaFromZero := SegalGamma.hom_ext (by decide)
    rw [← Category.assoc, key]
    have hε : ε.hom.app ((hoCat.map (A.map f₀)).obj X) ≫
        (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        (hP.baseIso (m := 1) X).hom ≫ eqToHom
            (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm) := by
      have h₀ : (hoCat.map (A.map (gammaToZero 1))).obj X = (hoCat.map (A.map f₀)).obj X :=
        congrArg (fun g => (hoCat.map (A.map g)).obj X) (SegalGamma.hom_ext (by decide))
      rw [hP.baseIso_hom_of_eq (m := 1) X h₀.symm]
      simp only [ε, NatIso.ofComponents_hom_app, hoGammaCompIso, eqToIso.inv]
      have two : ∀ {a b c c' d : hoCat (A.obj (1 : ℕ))} (g : a ⟶ b) (p : b = c) (q : c = d)
          (p' : b = c') (q' : c' = d),
          (g ≫ eqToHom p) ≫ eqToHom q = (g ≫ eqToHom p') ≫ eqToHom q' := by
        intro a b c c' d g p q p' q'
        simp
      apply two
      exact congrArg (fun f => (hoCat.map (A.map f)).obj _) hu.symm
    rw [hε]
    exact (((((hP.leftIso X).hom ≫= (hoGammaIdIso A X).inv_hom_id).trans
      (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((fold_baseIso hP hz _ jx).symm =≫ (hoGammaIdIso A X).hom))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- An object is dualizable exactly when it has a dual in the structure of the fold calculus. -/
theorem isDualizable_iff_hasRightDual (hC : IsSymmetricMonoidal C) (x : (C.obj (1 : ℕ)).Obj) :
    IsDualizable hC x ↔
      (letI : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
        (segalDiagram_hoDiagram hC).monoidalCategory
       Nonempty (HasRightDual (hoCat.mk x))) := by
  let m₀ := (hoSymmMonoidal hC).1
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := (segalDiagram_hoDiagram hC).monoidalCategory
  constructor
  · rintro ⟨e⟩
    obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map C C m₀ (hoSymmMonoidal hC).2
      (hoSymmMonoidal_nonempty_comparisons hC) hC m (segalDiagram_hoDiagram hC).symmetricCategory
      (nonempty_inducedComparisons_hoDiagram hC) (𝟙 C)
    exact ⟨@HasRightDual.mk _ _ m _ _ (@Functor.Monoidal.mapExactPairing _ _ m₀ _ _ m
      (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))) b.toMonoidal (hoCat.mk x) e.rightDual e.exact)⟩
  · rintro ⟨e⟩
    obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map C C m
      (segalDiagram_hoDiagram hC).symmetricCategory (nonempty_inducedComparisons_hoDiagram hC) hC
      m₀ (hoSymmMonoidal hC).2 (hoSymmMonoidal_nonempty_comparisons hC) (𝟙 C)
    exact ⟨@HasRightDual.mk _ _ m₀ _ _ (@Functor.Monoidal.mapExactPairing _ _ m _ _ m₀
      (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))) b.toMonoidal (hoCat.mk x) e.rightDual e.exact)⟩

/-- A map of symmetric monoidal Segal spaces keeps duals. -/
theorem isDualizable_objMap {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hD : IsSymmetricMonoidal D) (hC : IsSymmetricMonoidal C) (F : D ⟶ C)
    {d : (D.obj (1 : ℕ)).Obj} (h : IsDualizable hD d) :
    IsDualizable hC (objMap (F.app (1 : ℕ)) d) := by
  let _ := (hoSymmMonoidal hD).1
  let _ := (hoSymmMonoidal hD).2
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map (hoSymmMonoidal_nonempty_comparisons hD)
    hD (hoSymmMonoidal_nonempty_comparisons hC) F
  obtain ⟨e⟩ := h
  have q := @Functor.Monoidal.mapExactPairing _ _ (hoSymmMonoidal hD).1 _ _ (hoSymmMonoidal hC).1
    (hoCat.map (F.app (1 : ℕ))) b.toMonoidal (hoCat.mk d) e.rightDual e.exact
  rw [hoCat.map_obj_mk] at q
  exact ⟨{ rightDual := _, exact := q }⟩

/-- A map that is fully faithful on homotopy categories reflects duals whose duals are in its
image. -/
theorem isDualizable_of_objMap {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hD : IsSymmetricMonoidal D) (hC : IsSymmetricMonoidal C) (F : D ⟶ C)
    (hfull : (hoCat.map (F.app (1 : ℕ))).Full) (hfaith : (hoCat.map (F.app (1 : ℕ))).Faithful)
    (himage : ∀ y, IsDualizable hC y → ∃ d, objMap (F.app (1 : ℕ)) d = y)
    {d : (D.obj (1 : ℕ)).Obj} (h : IsDualizable hC (objMap (F.app (1 : ℕ)) d)) :
    IsDualizable hD d := by
  let _ := (hoSymmMonoidal hD).1
  let _ := (hoSymmMonoidal hD).2
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map (hoSymmMonoidal_nonempty_comparisons hD)
    hD (hoSymmMonoidal_nonempty_comparisons hC) F
  obtain ⟨e⟩ := h
  obtain ⟨y, hy⟩ := hoCat.mk_bijective.2 e.rightDual
  have p : ExactPairing (hoCat.mk (objMap (F.app (1 : ℕ)) d)) (hoCat.mk y) := hy ▸ e.exact
  obtain ⟨d', rfl⟩ := himage y ((nonempty_hasRightDual_iff_hasLeftDual _).2
    ⟨{ leftDual := _, exact := p }⟩)
  let G := hoCat.map (F.app (1 : ℕ))
  have : ExactPairing (G.obj (hoCat.mk d)) (G.obj (hoCat.mk d')) := by
    rw [hoCat.map_obj_mk, hoCat.map_obj_mk]
    exact p
  exact ⟨{ rightDual := hoCat.mk d', exact := ExactPairing.ofFullyFaithful G _ _ }⟩

/-- Equivalent objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isEquivalentObj {x y : (C.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (C.obj (1 : ℕ)) x y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  refine ⟨⟨hoCat.homMk (objMap ((C.obj (1 : ℕ)).compFirst x y x) t),
    hoCat.homMk (objMap ((C.obj (1 : ℕ)).compSecond x y x) t), ?_, ?_⟩⟩
  · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
  · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
      hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]

end CobordismLow.DualLink
