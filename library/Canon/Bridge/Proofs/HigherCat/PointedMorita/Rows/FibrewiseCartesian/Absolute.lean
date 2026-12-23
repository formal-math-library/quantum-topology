/-
Cores of maps into relative nerves take levelwise homotopy pullback squares to such squares.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Equivalences
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Paths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.RelativeNerve
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Squares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Products

/-!
# Relative nerves of homotopy pullback squares

Let a square of diagrams of quasicategories be, at every object, a homotopy pullback square of the
cores of the maps out of every simplex. One side is replaced by the ends of its invertible paths,
and the square is then joined to a strict pullback by a levelwise categorical equivalence. So the
relative nerves form a homotopy pullback square of the cores of the maps out of every simplicial
set.

## Main results

* `InfinityCat.isHomotopyPullback_coreMap_mapNat`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen
open Canon (relativeNerve)
open Canon.RelativeNerve (mapNat)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- A map of quasicategories which is a weak equivalence of one form of the cores is one of the
other. -/
theorem isWeakEquivalence_coreMap_of_coreMap {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {φ : X ⟶ Y} (h : HigherCat.IsWeakEquivalence (coreMap φ)) :
    HigherCat.IsWeakEquivalence (SSet.coreMap φ) := by
  let e : ∀ (Q : SSet.{u}) [Quasicategory Q], (core Q : SSet.{u}) ≅ (SSet.core Q : SSet.{u}) :=
    fun Q _ => ⟨Subcomplex.homOfLE (core_eq_core Q).le, Subcomplex.homOfLE (core_eq_core Q).ge,
      rfl, rfl⟩
  rw [show SSet.coreMap φ = (e X).inv ≫ coreMap φ ≫ (e Y).hom from
    (cancel_mono (SSet.core Y).ι).1 rfl]
  have : IsIso (e X).inv := (e X).isIso_inv
  have : IsIso (e Y).hom := (e Y).isIso_hom
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (h.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- Maps of diagrams which form a levelwise homotopy pullback square of the cores of maps out of
simplices give a homotopy pullback square of the cores of maps into the relative nerves. -/
theorem isHomotopyPullback_coreMap_mapNat {I : Type} [SmallCategory I] {W X Y Z : I ⥤ SSet.{u}}
    [∀ i, Quasicategory (W.obj i)] [∀ i, Quasicategory (X.obj i)]
    [∀ i, Quasicategory (Y.obj i)] [∀ i, Quasicategory (Z.obj i)]
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : ∀ (i : I) (j : ℕ), HigherCat.IsHomotopyPullback (coreMap ((ihom Δ[j]).map (a.app i)))
      (coreMap ((ihom Δ[j]).map (b.app i))) (coreMap ((ihom Δ[j]).map (f.app i)))
      (coreMap ((ihom Δ[j]).map (g.app i))))
    (K : SSet.{u}) :
    HigherCat.IsHomotopyPullback (coreMap ((ihom K).map (mapNat a)))
      (coreMap ((ihom K).map (mapNat b))) (coreMap ((ihom K).map (mapNat f)))
      (coreMap ((ihom K).map (mapNat g))) := by
  let e := pathDiagramEnd f
  let c := pathDiagramConst f
  have hce : c ≫ e = f := NatTrans.ext (funext fun i => constPath_pathEnd (f.app i))
  have hH : ∀ i, Quasicategory ((pathDiagram f).obj i) := fun i =>
    quasicategory_of_rlp (rlp_pathStart (f.app i))
  have : ∀ i, InnerFibration (e.app i) := fun i => innerFibration_pathEnd (f.app i)
  have hc : ∀ i, IsCategoricalEquivalence_o (c.app i) := fun i => by
    refine .of_comp (isCategoricalEquivalence_of_rlp (rlp_pathStart (f.app i))) ?_
    rw [show c.app i ≫ pathStart (f.app i) = 𝟙 (X.obj i) from
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl]
    exact isCategoricalEquivalence_of_isIso _
  -- the strict pullback
  have sq : ∀ i, IsPullback ((pullback.fst e g).app i) ((pullback.snd e g).app i) (e.app i)
      (g.app i) := fun i => (IsPullback.of_hasPullback e g).map ((evaluation _ _).obj i)
  have hP : ∀ i, Quasicategory ((pullback e g).obj i) := fun i =>
    have : InnerFibration ((pullback.snd e g).app i) :=
      ⟨MorphismProperty.of_isPullback (sq i) (‹∀ i, InnerFibration (e.app i)› i).mem⟩
    quasicategory_of_innerFibration ((pullback.snd e g).app i)
  let k : W ⟶ pullback e g := pullback.lift (a ≫ c) b (by rw [Category.assoc, hce, w])
  have hk₁ : k ≫ pullback.fst e g = a ≫ c := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd e g = b := pullback.lift_snd _ _ _
  have hke : ∀ i, IsCategoricalEquivalence_o (k.app i) := fun i => by
    refine isCategoricalEquivalence_of_isWeakEquivalence_coreMap _ fun q =>
      isWeakEquivalence_coreMap_of_coreMap ?_
    let F : SSet.{u} ⥤ SSet.{u} := ihom Δ[q]
    have := fun Q : SSet.{u} => fun [Quasicategory Q] => kanComplex_core (F.obj Q)
    have := fibration_coreMap_ihom_map (e.app i) (exists_lift_pathEnd (f.app i)) Δ[q]
    have hQ := HigherCat.isHomotopyPullback_of_isPullback_of_fibration_left
      (isPullback_coreMap ((sq i).map F).flip).flip
    have hW : HigherCat.IsHomotopyPullback (coreMap (F.map (a.app i ≫ c.app i)))
        (coreMap (F.map (b.app i))) (coreMap (F.map (e.app i))) (coreMap (F.map (g.app i))) := by
      refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id _)
        (isWeakEquivalence_coreMap_of_isCategoricalEquivalence ((hc i).ihom Δ[q]))
        (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) ?_ ?_ ?_ ?_
        (h i q).w ?_).1 (h i q)
      · rw [Category.id_comp, Functor.map_comp, coreMap_comp]
      · rw [Category.id_comp, Category.comp_id]
      · rw [Category.comp_id, ← coreMap_comp, ← Functor.map_comp, ← NatTrans.comp_app, hce]
      · rw [Category.id_comp, Category.comp_id]
      · rw [← coreMap_comp, ← coreMap_comp, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, ← NatTrans.comp_app c, hce, ← NatTrans.comp_app, w, NatTrans.comp_app]
    refine HigherCat.IsWeakEquivalence.of_comp_right hQ.isWeakEquivalence_lift ?_
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mp hW.isWeakEquivalence_lift
    rw [HigherCat.hoPullback.comp_lift]
    refine HigherCat.hoPullback.lift_congr _ ?_ ?_
    · rw [← coreMap_comp, ← Functor.map_comp]
      exact (congrArg (fun φ => coreMap (F.map (NatTrans.app φ i))) hk₁).symm
    · rw [← coreMap_comp, ← Functor.map_comp]
      exact (congrArg (fun φ => coreMap (F.map (NatTrans.app φ i))) hk₂).symm
  -- its relative nerves
  have := Canon.RelativeNerve.quasicategory_relativeNerve W fun i => inferInstance
  have := Canon.RelativeNerve.quasicategory_relativeNerve X fun i => inferInstance
  have := Canon.RelativeNerve.quasicategory_relativeNerve Y fun i => inferInstance
  have := Canon.RelativeNerve.quasicategory_relativeNerve Z fun i => inferInstance
  have := Canon.RelativeNerve.quasicategory_relativeNerve _ hH
  have := Canon.RelativeNerve.quasicategory_relativeNerve _ hP
  have : InnerFibration (mapNat e) := ⟨Canon.RelativeNerve.innerFibrations_mapNat e fun i =>
    (‹∀ i, InnerFibration (e.app i)› i).mem⟩
  have hN : ∀ {P Q R : I ⥤ SSet.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R),
      mapNat φ ≫ mapNat ψ = mapNat (φ ≫ ψ) := fun _ _ => rfl
  have := fibration_coreMap_ihom_map (mapNat e) (@Canon.RelativeNerve.exists_lift_mapNat_equivalence
    _ _ _ _ hH _ e fun i => exists_lift_pathEnd (f.app i)) K
  have := fun Q : SSet.{u} => fun [Quasicategory Q] => kanComplex_core ((ihom K).obj Q)
  have hQ := HigherCat.isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_coreMap ((Canon.RelativeNerve.isPullback_mapNat sq).map (ihom K)).flip).flip
  have hcN : IsCategoricalEquivalence_o (mapNat c) :=
    isCategoricalEquivalence_mapNat (fun i => inferInstance) hH c hc
  have hkN : IsCategoricalEquivalence_o (mapNat k) :=
    isCategoricalEquivalence_mapNat (fun i => inferInstance) hP k hke
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hkN.ihom K))
    (isWeakEquivalence_coreMap_of_isCategoricalEquivalence (hcN.ihom K))
    (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ hQ.w).2 hQ
  · rw [← coreMap_comp, ← coreMap_comp, ← Functor.map_comp, ← Functor.map_comp, hN, hN, hk₁]
  · rw [Category.comp_id, ← coreMap_comp, ← Functor.map_comp, hN, hk₂]
  · rw [Category.comp_id, ← coreMap_comp, ← Functor.map_comp, hN, hce]
  · rw [Category.id_comp, Category.comp_id]
  · rw [← coreMap_comp, ← coreMap_comp, ← Functor.map_comp, ← Functor.map_comp, hN, hN, w]

end InfinityCat
