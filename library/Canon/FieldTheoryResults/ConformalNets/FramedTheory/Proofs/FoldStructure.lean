/-
The monoidal structures of a homotopy category with comparisons, and the fold calculus.
-/
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedPairing
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Homotopy
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.FirstDirection
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.TruncationClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorLabels
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ExactPairing

/-!
# Exact pairings in the homotopy category and in that of the truncation to one direction

The fold calculus of any symmetric monoidal n-fold Segal space with invertible Segal functors has
the comparisons of an induced structure. So an exact pairing for any induced structure on the
homotopy category of a symmetric monoidal complete 3-fold Segal space gives one for the fold
calculus of its truncation to one direction, with the same classes of evaluation and coevaluation.

## Main results

* `FieldTheoryResults.nonempty_inducedComparisons_fold`
* `FieldTheoryResults.exists_exactPairing_truncOne`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (truncOne isSymmetricMonoidalComplete_truncOne edgeClassOf
  edgeIndex levelObj levelObjIso toLevel toSpace toSpace_naturality full_toSpace faithful_toSpace
  truncArrowClass)

noncomputable section

namespace FieldTheoryResults

/-- The fold calculus is an induced structure. -/
theorem nonempty_inducedComparisons_fold {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    (hP : SegalDiagram (hoDiagram A)) :
    Nonempty (@InducedComparisons n A hP.monoidalCategory hP.symmetricCategory) := by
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
        change 𝟙 _ ≫ G.map (ζ T').hom ≫ eqToHom h₂ = (G.map (ζ T).hom ≫ eqToHom h₁) ≫
          (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).map φ
        rw [e, Category.id_comp, show (ζ T').hom = (ζ T).hom ≫ φ from hP.zero_hom_ext _ _]
        simp [G]
        exact (congrArg (· ≫ eqToHom h₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  have fold : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)) {X Y : hoCat (A.obj (1 : ℕ))}
      (jx : X ⟶ (hoCat.map (A.map a)).obj T) (jy : Y ⟶ (hoCat.map (A.map b)).obj T),
      (jx ⊗ₘ jy) ≫ (tensorIsoAt A τ f ha hb hc T).hom = hP.fold (W := T) ⟨f, ha, hb, hc⟩ jx jy :=
    fun f _ _ _ ha hb hc T _ _ jx jy => (hP.fold_eq (W := T) ⟨f, ha, hb, hc⟩ jx jy).symm
  have fold₀ : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)), (tensorIsoAt A τ f ha hb hc T).hom = hP.fold (W := T) ⟨f, ha, hb, hc⟩
        (𝟙 ((hoCat.map (A.map a)).obj T)) (𝟙 ((hoCat.map (A.map b)).obj T)) :=
    fun f _ _ _ ha hb hc T => by rw [← fold, id_tensorHom_id, Category.id_comp]
  refine ⟨⟨hA, τ, ε, fun T => ?_, fun T => ?_, fun X => ?_⟩⟩
  · rw [← id_tensorHom, ← tensorHom_id, fold, fold, fold₀, fold₀]
    exact hP.assocIso_fold (W := T) _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
  · have hT : (hoCat.map (A.map (𝟙 _))).obj T = T := by
      rw [A.map_id, hoCat.map_id]
      rfl
    have e : τ.hom.app T = (tensorIsoAt A τ (𝟙 _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) T).hom := by
      rw [NatTrans.congr τ.hom hT.symm]
      simp [tensorIsoAt, hoGammaCompIso, eqToHom_map]
    rw [e, fold₀, fold₀]
    exact hP.braidIso_fold (W := T) _ _ _ _
  · let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    have hz : f₀ ≫ SegalGamma.unitHom (1 : ℕ) = gammaToZero 1 ≫ gammaFromZero :=
      SegalGamma.hom_ext (by decide)
    have left : ∀ {z : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
        (hz : z = gammaToZero 1 ≫ gammaFromZero)
        (s : GammaSplit z (@CategoryStruct.id SegalGamma _ (1 : ℕ))
          (@CategoryStruct.id SegalGamma _ (1 : ℕ))),
        hP.fold (W := X) s ((hP.baseIso (m := 1) X).hom ≫ eqToHom
            (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm)) (hoGammaIdIso A X).inv =
          (hP.leftIso X).hom ≫ (hoGammaIdIso A X).inv := by
      intro z hz s
      subst hz
      exact (congrArg (fun t => hP.fold (W := X) s t _) (Category.comp_id _)).trans
        (hP.leftIso_fold (m := 1) s (W := X) _).symm
    have base : ε.hom.app ((hoCat.map (A.map f₀)).obj X) ≫
        (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        (hP.baseIso (m := 1) X).hom ≫
          eqToHom (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm) := by
      rw [hP.baseIso_hom_of_eq (m := 1) X
        (congrArg (fun g => (hoCat.map (A.map g)).obj X)
          (SegalGamma.hom_ext (by decide) : f₀ = gammaToZero 1))]
      simp only [ε, NatIso.ofComponents_hom_app, hoGammaCompIso, eqToIso.inv]
      have two : ∀ {a b c c' d : hoCat (A.obj (1 : ℕ))} (g : a ⟶ b) (p : b = c) (q : c = d)
          (p' : b = c') (q' : c' = d),
          (g ≫ eqToHom p) ≫ eqToHom q = (g ≫ eqToHom p') ≫ eqToHom q' := by
        intros
        simp
      apply two
      exact congrArg (fun f => (hoCat.map (A.map f)).obj _) hu.symm
    rw [← Category.assoc, fold, base]
    exact (((((hP.leftIso X).hom ≫= (hoGammaIdIso A X).inv_hom_id).trans
      (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((left hz _).symm =≫ (hoGammaIdIso A X).hom))

section Pairing

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {T : Type*} (cls : ∀ {p q : D}, (p ⟶ q) → T)
  (hl : ∀ {p q r : D} (i : p ⟶ q) [IsIso i] (φ : q ⟶ r), cls (i ≫ φ) = cls φ)
  (hr : ∀ {p q r : D} (φ : p ⟶ q) (j : q ⟶ r) [IsIso j], cls (φ ≫ j) = cls φ)

include hl hr in
/-- An image pairing has the classes of the images of the coevaluation and the evaluation. -/
theorem exists_exactPairing_map {X Y : C} (p : ExactPairing X Y) :
    ∃ q : ExactPairing (F.obj X) (F.obj Y), cls q.coevaluation' = cls (F.map p.coevaluation') ∧
      cls q.evaluation' = cls (F.map p.evaluation') := by
  let := p
  refine ⟨Functor.Monoidal.mapExactPairing F X Y, ?_, ?_⟩
  · exact (hl (ε F) _).trans (hr _ (δ F X Y))
  · exact (hl (μ F Y X) _).trans (hr _ (η F))

end Pairing

/-- The class of a morphism of the homotopy category. -/
def homClass {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) {p q : hoCat X}
    (φ : p ⟶ q) : SSet.π₀ (X.obj (op edgeIndex)) :=
  edgeClassOf hX (x := p.as) (y := q.as) φ

/-- An isomorphism before keeps the class. -/
theorem homClass_comp_left {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {p q r : hoCat X} (i : p ⟶ q) [IsIso i] (φ : q ⟶ r) :
    homClass hX (i ≫ φ) = homClass hX φ :=
  @FusionFieldTheory.Dualizable.edgeClassOf_comp_left _ hX p.as q.as r.as i ‹_› φ

/-- An isomorphism after keeps the class. -/
theorem homClass_comp_right {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {p q r : hoCat X} (φ : p ⟶ q) (j : q ⟶ r) [IsIso j] :
    homClass hX (φ ≫ j) = homClass hX φ :=
  @FusionFieldTheory.Dualizable.edgeClassOf_comp_right _ hX p.as q.as r.as φ j ‹_›

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)

/-- The homotopy categories of the truncation to one direction, over those of the space. -/
def truncDiagramMap (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    hoDiagram (truncOne A) ⟶ hoDiagram A where
  app m := (toLevel A m).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (toSpace_naturality (A.map f))

include hA in
/-- **An exact pairing of an induced structure, in the truncation to one direction.** -/
theorem exists_exactPairing_truncOne [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hI : Nonempty (InducedComparisons A))
    {x y : (A.obj (1 : ℕ)).Obj} (p : ExactPairing (hoCat.mk x) (hoCat.mk y)) :
    let hT := CobordismLow.DualLink.segalDiagram_hoDiagram
      (isSymmetricMonoidalComplete_truncOne hA).1
    letI := hT.monoidalCategory
    ∃ (x' y' : gammaLevel (hoDiagram (truncOne A)) 1) (q : ExactPairing x' y'),
      x' = levelObj (hoCat.mk x) ∧ y' = levelObj (hoCat.mk y) ∧
        truncArrowClass hA q.coevaluation' = homClass (hA.2 (1 : ℕ)) p.coevaluation' ∧
          truncArrowClass hA q.evaluation' = homClass (hA.2 (1 : ℕ)) p.evaluation' := by
  intro hT
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hA
  let Φ := SegalDiagram.levelFunctor (truncDiagramMap A) 1
  let mP : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let sP : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ mP := hP.symmetricCategory
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map_of_segalDiagram (A := A) (A' := A)
    (m := m) (s := s) (m' := mP) (s' := sP) hI hP (nonempty_inducedComparisons_fold hA.1 hP) (𝟙 A)
  let Ψ := hoCat.map ((𝟙 A : A ⟶ A).app (1 : ℕ))
  have hΨ : Ψ = 𝟭 _ := hoCat.map_id _
  obtain ⟨q₀, hq₀, hq₀'⟩ := @exists_exactPairing_map _ _ _ m _ mP Ψ b.toMonoidal _
    (fun φ => homClass (hA.2 (1 : ℕ)) φ)
    (fun i hi φ => @homClass_comp_left _ (hA.2 (1 : ℕ)) _ _ _ i hi φ)
    (fun φ j hj => @homClass_comp_right _ (hA.2 (1 : ℕ)) _ _ _ φ j hj) _ _ p
  let _ : MonoidalCategory (gammaLevel (hoDiagram (truncOne A)) 1) := hT.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram (truncOne A)) 1) := hT.symmetricCategory
  let _ : MonoidalCategory (gammaLevel (hoDiagram A) 1) := hP.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram A) 1) := hP.symmetricCategory
  obtain ⟨bΦ⟩ := SegalDiagram.nonempty_braided_map (truncDiagramMap A) hT hP
  let _ := bΦ.toMonoidal
  have : Φ.Full := full_toSpace (hA.2 (1 : ℕ))
  have : Φ.Faithful := faithful_toSpace (hA.2 (1 : ℕ))
  let ix : Φ.obj (levelObj (hoCat.mk x)) ≅ Ψ.obj (hoCat.mk x) :=
    levelObjIso (hoCat.mk x) ≪≫ eqToIso (by rw [hΨ]; rfl)
  let iy : Φ.obj (levelObj (hoCat.mk y)) ≅ Ψ.obj (hoCat.mk y) :=
    levelObjIso (hoCat.mk y) ≪≫ eqToIso (by rw [hΨ]; rfl)
  obtain ⟨q, hq, hq'⟩ := @exists_exactPairing_preimage _ (gammaLevel (hoDiagram A) 1) _ _ _ _ Φ
    _ _
    (fun φ => homClass (hA.2 (1 : ℕ)) φ)
    (fun i hi φ => @homClass_comp_left _ (hA.2 (1 : ℕ)) _ _ _ i hi φ)
    (fun φ j hj => @homClass_comp_right _ (hA.2 (1 : ℕ)) _ _ _ φ j hj) _ _ _ _ _ _ ix iy q₀
  have hcls : ∀ {s t : hoCat (A.obj (1 : ℕ))} (φ : s ⟶ t),
      homClass (hA.2 (1 : ℕ)) (Ψ.map φ) = homClass (hA.2 (1 : ℕ)) φ := fun φ => by
    rw [Functor.congr_hom hΨ φ, homClass_comp_left, homClass_comp_right]
    rfl
  exact ⟨_, _, q, rfl, rfl,
    (FusionFieldTheory.Dualizable.truncArrowClass_eq_edgeClassOf hA _).trans
      (hq.trans (hq₀.trans (hcls _))),
    (FusionFieldTheory.Dualizable.truncArrowClass_eq_edgeClassOf hA _).trans
      (hq'.trans (hq₀'.trans (hcls _)))⟩

end FieldTheoryResults
