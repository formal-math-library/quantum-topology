/-
Two different arrows from a constant endomorphism over the circle.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoRegular
import Canon.FusionFieldTheory.Proofs.Extension.ArrowClasses
import Canon.FusionFieldTheory.Proofs.Extension.CyclicLabels
import Canon.FusionFieldTheory.Proofs.Powers.CellsCircle
import Canon.FusionFieldTheory.Proofs.Powers.CircleHom
import Canon.FusionFieldTheory.Proofs.Powers.CircleSwap
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyLift

/-!
# Two different arrows from a constant endomorphism over the circle

Let a 1-morphism of a label be read as a constant family over the circle. A constant endomorphism
`κ` of it and any family `m` of endomorphisms have two different arrows from the first to the
second exactly when two different morphisms from `κ` to the value of `m` at the base point are
fixed by the monodromy of `m`.

## Main results

* `FusionFieldTheory.Powers.monodromy_constObj`: constant families have the identity.
* `FusionFieldTheory.Powers.hasTwoClasses_map_iff`: two classes over the circle.
* `FusionFieldTheory.Powers.hasTwoCells_const_iff`: **the criterion.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (zeroFunctor)
open TensorCat
open scoped Bicategory
open FusionFieldTheory.Extension (labelEdge labelArrow HasTwoCells HasTwoClasses
  exists_labelArrow_eq exists_forall_conj_eq hasTwoClasses_iff_nontrivial
  hasTwoCells_iff_hasTwoClasses)
open HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory.Powers

section Constant

variable {n : ℕ} {W : NUpleSimplicialSpace.{0} (n + 1)} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  {hW : IsCompleteNFoldSegal W}

open MonoidalClosed in
/-- **Constant families.** The monodromy of a constant family is the identity. -/
theorem monodromy_constObj {z : W.Obj}
    {μ : hoCat.mk (objMap (evalPower W circleBase) (constObj circle z)) ⟶
      hoCat.mk (objMap (evalPower W circleBase) (constObj circle z))}
    (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero (constObj circle z)))).map (constMap W.zeroSlice)) :
    μ = 𝟙 _ := by
  have hloop : circleLoop (W := W.zeroSlice) ((powerSpace circle W).objZero (constObj circle z)) =
      (pathSpace.const (W.zeroSlice _⦋0⦌)).app (op ⦋0⦌) (W.objZero z) := by
    refine (congrArg (circleLoop (W := W.zeroSlice))
      (objZero_objMap (constPower W circle) z)).trans ?_
    exact congrArg (fun k ↦ k.app (op ⦋0⦌) (W.objZero z))
      ((MonoidalClosed.curry_pre_app _ _).trans
        (congrArg MonoidalClosed.curry (CartesianMonoidalCategory.whiskerRight_snd _ _)) :
        Canon.constantFamilyMaps circle _ ≫ (pre circleProj).app (W.zeroSlice _⦋0⦌) =
          Canon.constantFamilyMaps _ _)
  refine (zeroFunctor hW).map_injective (HoPoint.arrow_injective ?_)
  rw [hμ, hloop, pathSpaceArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply,
    (zeroFunctor hW).map_id, HoPoint.arrow_id]
  exact congrArg (fun x ↦ HoArrow.id (W.objZero x)) (objMap_evalPower_constObj circleBase z).symm

end Constant

section Fixed

universe v₁ v₂ u₁ u₂

/-- Along a fully faithful functor, two different morphisms fixed by an endomorphism of the target
are one non-zero morphism fixed by its preimage. -/
theorem exists_two_fixed_iff {B : Type u₁} [Category.{v₁} B] [Limits.HasZeroMorphisms B]
    {C : Type u₂} [Category.{v₂} C] (T : B ⥤ C) [T.Full] [T.Faithful] {f g : B} {P Q : C}
    (p : T.obj f ≅ P)
    (q : T.obj g ≅ Q) {a : g ⟶ g} {ν : Q ⟶ Q} (h : T.map a ≫ q.hom = q.hom ≫ ν) :
    (∃ θ θ' : P ⟶ Q, θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ') ↔ ∃ σ : f ⟶ g, σ ≠ 0 ∧ σ ≫ a = σ := by
  let E := ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := f) (Y := g)).trans
    (p.homCongr q)
  have key : ∀ σ, E σ ≫ ν = E σ ↔ σ ≫ a = σ := fun σ ↦ by
    change (p.inv ≫ T.map σ ≫ q.hom) ≫ ν = p.inv ≫ T.map σ ≫ q.hom ↔ _
    rw [Category.assoc, Category.assoc, ← h, cancel_epi, ← Category.assoc, cancel_mono,
      ← T.map_comp, T.map_injective.eq_iff]
  constructor
  · rintro ⟨θ, θ', hne, e, e'⟩
    obtain ⟨σ, rfl⟩ := E.surjective θ
    obtain ⟨σ', rfl⟩ := E.surjective θ'
    by_cases h₀ : σ = 0
    · exact ⟨σ', fun c ↦ hne (congrArg E (h₀.trans c.symm)), (key σ').1 e'⟩
    · exact ⟨σ, h₀, (key σ).1 e⟩
  · rintro ⟨σ, hσ, e⟩
    exact ⟨E σ, E 0, fun c ↦ hσ (E.injective c), (key σ).2 e, (key 0).2 Limits.zero_comp⟩

end Fixed

section Classes

variable {W T : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  {hW : IsCompleteNFoldSegal W}

/-- Two classes between families over the circle, when morphisms are detected at the base point
and one morphism between the values is fixed by their automorphisms. -/
theorem hasTwoClasses_map_iff (hWc : IsCompleteNFoldSegal (powerSpace circle W))
    (φ : powerSpace circle W ⟶ T) [IsIso φ] (B : T ⟶ W)
    (hB : φ ≫ B = evalPower W circleBase) (hfaith : (hoCat.map B).Faithful)
    {a b : (powerSpace circle W).Obj}
    {μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) a)}
    {ν : hoCat.mk (objMap (evalPower W circleBase) b) ⟶
      hoCat.mk (objMap (evalPower W circleBase) b)}
    (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice))
    (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero b))).map (constMap W.zeroSlice))
    (z : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) b))
    (hz : ∀ (i : hoCat.mk (objMap (evalPower W circleBase) a) ≅
          hoCat.mk (objMap (evalPower W circleBase) a))
        (j : hoCat.mk (objMap (evalPower W circleBase) b) ≅
          hoCat.mk (objMap (evalPower W circleBase) b)), i.hom ≫ z ≫ j.hom = z) :
    HasTwoClasses (hoCat.mk (objMap φ a)) (hoCat.mk (objMap φ b)) ↔
      ∃ θ θ', θ ≠ θ' ∧ μ ≫ θ = θ ≫ ν ∧ μ ≫ θ' = θ' ≫ ν := by
  let F := hoCat.map (evalPower W circleBase)
  let G := hoCat.map φ
  obtain ⟨hfull, hG⟩ := full_faithful_hoCat_map φ
  have : G.Full := hfull
  have : G.Faithful := hG
  have hF : F.Faithful := by
    change (hoCat.map _).Faithful
    rw [← hB, hoCat.map_comp]
    exact Functor.Faithful.comp _ _
  have := isIso_of_arrow_circleLoop hW hμ
  have := isIso_of_arrow_circleLoop hW hν
  obtain ⟨f, hf⟩ := (exists_map_eq_iff hWc hμ hν z).2
    ((by simpa using hz (asIso μ) (Iso.refl _) : μ ≫ z = z).trans
      (by simpa using hz (Iso.refl _) (asIso ν) : z ≫ ν = z).symm)
  refine (hasTwoClasses_iff_nontrivial (G.map f) fun i j ↦ ?_).trans
    (nontrivial_map_iff hWc φ B hB hfaith hμ hν)
  obtain ⟨i', hi⟩ := G.map_surjective (X := hoCat.mk a) (Y := hoCat.mk a) i.hom
  obtain ⟨j', hj⟩ := G.map_surjective (X := hoCat.mk b) (Y := hoCat.mk b) j.hom
  have hi' : IsIso (G.map i') := hi ▸ inferInstance
  have hj' : IsIso (G.map j') := hj ▸ inferInstance
  have hI : IsIso i' := isIso_of_reflects_iso i' G
  have hJ : IsIso j' := isIso_of_reflects_iso j' G
  have e : i' ≫ f ≫ j' = f := F.map_injective (by
    rw [F.map_comp, F.map_comp, hf]
    exact hz (F.mapIso (@asIso _ _ _ _ i' hI)) (F.mapIso (@asIso _ _ _ _ j' hJ)))
  exact (congrArg₂ (fun p q ↦ p ≫ G.map f ≫ q) hi.symm hj.symm).trans
    ((congrArg (G.map i' ≫ ·) (G.map_comp f j').symm).trans
      ((G.map_comp i' (f ≫ j')).symm.trans (congrArg G.map e)))

end Classes

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (D.obj oneLabel).Obj}
  {u : ((D.obj oneLabel).homSpace x y).Obj}

/-- The constant family on a 1-morphism. -/
abbrev constOneHom (u : ((D.obj oneLabel).homSpace x y).Obj) :
    (homSpace (((powerTarget circle).obj D).obj oneLabel) (constObj circle (m := 3) x)
      (constObj circle (m := 3) y)).Obj :=
  objMap (homSpaceMap (constPower (D.obj oneLabel) circle) x y) u

/-- The 2-morphism over the circle of a family of endomorphisms of a 1-morphism. -/
abbrev familyTwoHom (m : (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace u u)).Obj) :
    ((homSpace (((powerTarget circle).obj D).obj oneLabel) _ _).homSpace
      (constOneHom u) (constOneHom u)).Obj :=
  objMap (X := powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace u u))
    (powerTwoHomSpace circle (D.obj oneLabel) x y u u) m

variable
  {hP : IsSymmetricMonoidalComplete
    ((powerTarget circle).obj D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hPA : IsSymmetricMonoidalComplete (arrows ((powerTarget circle).obj D))}
  {a b : LabelBicat hP oneLabel} {f : a ⟶ b}
  (hf : f.edge = labelEdge ((powerTarget circle).obj D) (constOneHom u))

include hf in
/-- **The criterion.** Two different arrows over the circle from a constant endomorphism to a
family are two different morphisms at the base point fixed by the monodromy of the family. -/
theorem hasTwoCells_const_iff (hD : IsSymmetricMonoidalComplete D)
    [SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace u u).zeroSlice _⦋0⦌)]
    {hW : IsCompleteNFoldSegal (((D.obj oneLabel).homSpace x y).homSpace u u)}
    (hdisc : ∀ c d,
      IsHomotopyDiscrete ((((D.obj oneLabel).homSpace x y).homSpace u u).homSpace c d).core)
    (hfix : ∀ P Q : hoCat (((D.obj oneLabel).homSpace x y).homSpace u u),
      ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (p q : f ⟶ f) (κ : (((D.obj oneLabel).homSpace x y).homSpace u u).Obj)
    (m : (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace u u)).Obj)
    (hp : cellArrowOf hP p = labelArrow ((powerTarget circle).obj D)
      (appendObj ⦋0⦌ _ (familyTwoHom (constObj circle κ))))
    (hq : cellArrowOf hP q = labelArrow ((powerTarget circle).obj D)
      (appendObj ⦋0⦌ _ (familyTwoHom m)))
    {ν : hoCat.mk (objMap (evalPower _ circleBase) m) ⟶
      hoCat.mk (objMap (evalPower _ circleBase) m)}
    (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow
      (circleLoop (W := (((D.obj oneLabel).homSpace x y).homSpace u u).zeroSlice)
        ((powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace u u)).objZero m))).map
          (constMap (((D.obj oneLabel).homSpace x y).homSpace u u).zeroSlice)) :
    HasTwoCells hPA (identityArrow_arrowSource ((powerTarget circle).obj D))
        (identityArrow_arrowTarget ((powerTarget circle).obj D)) p q ↔
      ∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk (objMap (evalPower _ circleBase) m),
        θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ' := by
  have hYc : IsCompleteNFoldSegal (powerSpace circle (D.obj oneLabel)) :=
    (isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel
  have hWc : IsCompleteNFoldSegal
      (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace u u)) :=
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hYc _ _) _ _).of_iso
      (asIso (powerTwoHomSpace circle (D.obj oneLabel) x y u u)).symm
  have hfaith := faithful_baseValue (objMap_evalPower_constObj circleBase x)
    (objMap_evalPower_constObj circleBase y)
    (objMap_evalPower_homSpaceMap_constPower circleBase (D.obj oneLabel) _ _ u)
    (objMap_evalPower_homSpaceMap_constPower circleBase (D.obj oneLabel) _ _ u) (hD.2 oneLabel)
    hYc hdisc
  obtain ⟨μ, hμ⟩ := exists_monodromy hW (constObj circle κ)
  obtain ⟨z, hz⟩ := hfix (hoCat.mk (objMap (evalPower _ circleBase) (constObj circle κ)))
    (hoCat.mk (objMap (evalPower _ circleBase) m))
  have hcl := hasTwoCells_iff_hasTwoClasses ((powerTarget circle).obj D)
    (isSymmetricMonoidalComplete_powerTarget circle hD) (hA := hPA) p q hf hf hp hq
  refine hcl.trans
    ((hasTwoClasses_map_iff hWc _ _
      (powerTwoHomSpace_evalPower circleBase (D.obj oneLabel) x y u u) hfaith hμ hν z hz).trans ?_)
  rw [monodromy_constObj hμ]
  have key : ∀ {C : Type} [Category.{0} C] {p p' q : C} (h : p = p') (ν : q ⟶ q),
      (∃ θ θ' : p ⟶ q, θ ≠ θ' ∧ 𝟙 p ≫ θ = θ ≫ ν ∧ 𝟙 p ≫ θ' = θ' ≫ ν) ↔
        ∃ θ θ' : p' ⟶ q, θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ' := by
    intro C _ p p' q h ν
    subst h
    simp only [Category.id_comp]
    exact exists₂_congr fun θ θ' ↦ and_congr_right fun _ ↦ and_congr eq_comm eq_comm
  exact key (congrArg hoCat.mk (objMap_evalPower_constObj circleBase κ)) ν

end FusionFieldTheory.Powers
