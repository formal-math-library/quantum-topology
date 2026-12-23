/-
Arrows with given ends among arrows with free ends, in a complete 2-fold Segal space.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.HomReflect
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Proofs.Extension.ArrowClasses
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellArrows
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.DoublingComparison

import Canon.FusionFieldTheory.Proofs.Powers.IntervalHoms
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FamilyPoint

/-!
# Arrows with given ends among arrows with free ends

In a complete 2-fold Segal space, forgetting that the ends of arrows are given neither is full
nor faithful on homotopy categories. Morphisms of arrows with free ends conjugate to morphisms
with given ends by isomorphisms that match one pair of them come from morphisms with given ends,
and a morphism that becomes that of a zero morphism is zero: the path between them moves the
ends along loops, and loops act on the arrows by equivalences, which preserve zero morphisms.

* `HigherFusion.liftsConjugates_homSpaceArrow`, `HigherFusion.detectsZero_homSpaceArrow`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen
open FusionFieldTheory.Converse CobordismLow.DualLink
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

universe v v' v'' u u' u''

/-- Lifting conjugates passes along a fully faithful functor after. -/
theorem LiftsConjugates.comp_fullyFaithful {K : Type u} [Category.{v} K] {F : Type u'}
    [Category.{v'} F] {F' : Type u''} [Category.{v''} F'] {Λ : K ⥤ F} (h : LiftsConjugates Λ)
    (Q : F ⥤ F') [Q.Full] [Q.Faithful] : LiftsConjugates (Λ ⋙ Q) := by
  intro p p' q q' a a' x₀ y₀ h₀ y
  obtain ⟨x, hx⟩ := h (Q.preimageIso a) (Q.preimageIso a') x₀ y₀
    (Q.map_injective (by simpa using h₀)) y
  exact ⟨x, by simpa using congrArg Q.map hx⟩

/-- Lifting conjugates passes along a fully faithful functor before. -/
theorem LiftsConjugates.fullyFaithful_comp {K : Type u} [Category.{v} K] {F : Type u'}
    [Category.{v'} F] {K' : Type u''} [Category.{v''} K'] {Λ : K ⥤ F} (h : LiftsConjugates Λ)
    (T : K' ⥤ K) [T.Full] [T.Faithful] : LiftsConjugates (T ⋙ Λ) := by
  intro p p' q q' a a' x₀ y₀ h₀ y
  obtain ⟨x, hx⟩ := h a a' (T.map x₀) (T.map y₀) h₀ (T.map y)
  exact ⟨T.preimage x, by simpa using hx⟩

variable {Y : NUpleSimplicialSpace.{0} 2}

/-- The space of arrows between two objects is the fibre of the paired arrows, in every level. -/
theorem isPullback_homSpaceToPaired_app (hY : IsCompleteNFoldSegal Y) (f g : Y.Obj)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsPullback ((homSpaceToPaired Y f g).app k) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((pairedArrowsSnd Y).app k) (SSet.const ((f, g) : (Y.core ⊗ Y.core) _⦋0⦌)) := by
  have hk : ∀ M, SSet.KanComplex (Y.obj M) := fun M => hY.2.1 M.unop
  have h' := isPullback_hoPullback_map_snd_of_eq
    (SSet.const ((f, g) : (Y.core ⊗ Y.core) _⦋0⦌) : Δ[0] ⟶ _)
    ((endsMap Y).app k) ((pairsDegen Y).app k)
    (g' := (lift (Y.objPoint f) (Y.objPoint g)).app k)
    (by
      rw [Category.comp_id]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        exact (SSet.const_comp _ _).symm)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (hoPullback.snd _ _)
    (SSet.stdSimplex.isTerminalObj₀.from _)] at h'
  convert h' using 1 <;> rfl

/-- The space of arrows between two objects is the fibre of the paired arrows. -/
theorem isPullback_homSpaceToPaired (hY : IsCompleteNFoldSegal Y) (f g : Y.Obj)
    (m : SimplexCategoryᵒᵖ) :
    IsPullback ((zeroSliceFunctor.map (homSpaceToPaired Y f g)).app m)
      (SSet.stdSimplex.isTerminalObj₀.from _) ((zeroSliceFunctor.map (pairedArrowsSnd Y)).app m)
      (SSet.const ((f, g) : (Y.core ⊗ Y.core) _⦋0⦌)) :=
  isPullback_homSpaceToPaired_app hY f g (op ((consFunctor 0).obj (m.unop, zeroIndex 0)))

/-- The projection of the paired arrows to the pairs of objects is a fibration. -/
theorem fibration_pairedArrowsSnd (hY : IsCompleteNFoldSegal Y) (m : SimplexCategoryᵒᵖ) :
    Fibration ((zeroSliceFunctor.map (pairedArrowsSnd Y)).app m) := by
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (m.unop, zeroIndex 0))
  have : SSet.KanComplex ((Y.curry _⦋1⦌).obj k) := hY.2.1 _
  have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj k) := by
    have : SSet.KanComplex ((Y.curry _⦋0⦌).obj k) := hY.2.1 _
    exact kanComplex_tensor ((Y.curry _⦋0⦌).obj _) ((Y.curry _⦋0⦌).obj _)
  exact fibration_hoPullback_snd ((endsMap Y).app k) ((pairsDegen Y).app k)

/-- The paired arrows of a complete 2-fold Segal space form a complete Segal space. -/
theorem isCompleteNFoldSegal_pairedArrows (hY : IsCompleteNFoldSegal Y) :
    IsCompleteNFoldSegal (pairedArrows Y) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (pairedArrowsFst Y)
    (isWeakEquivalence_pairedArrowsFst hY.1) (kanComplex_pairedArrows hY.1)
    fun _ => hY.2.1 _).2 (FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hY ⦋1⦌)

/-- Forgetting the pair of objects is an equivalence of homotopy categories. -/
theorem isEquivalence_pairedArrowsFst (hY : IsCompleteNFoldSegal Y) :
    (hoCat.map (pairedArrowsFst Y)).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (isCompleteNFoldSegal_pairedArrows hY).1
    (FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hY ⦋1⦌).1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kanComplex_pairedArrows hY.1)
      (fun _ => hY.2.1 _) (isWeakEquivalence_pairedArrowsFst hY.1))

/-- The arrows between two objects, as arrows with free ends. -/
theorem map_homSpaceArrow_eq (f g : Y.Obj) :
    hoCat.map (homSpaceArrow Y f g) =
      hoCat.map (homSpaceToPaired Y f g) ⋙ hoCat.map (pairedArrowsFst Y) := by
  rw [← hoCat.map_comp, homSpaceToPaired_fst]

/-- Among paired arrows, the arrows with given ends lift conjugates. -/
theorem liftsConjugates_homSpaceToPaired (hY : IsCompleteNFoldSegal Y) (f g : Y.Obj) :
    LiftsConjugates (hoCat.map (homSpaceToPaired Y f g)) := by
  let Z := Y.homSpace f g
  let K := Y.core ⊗ Y.core
  have : SSet.KanComplex Y.core := hY.2.1 _
  have : SSet.KanComplex K := kanComplex_tensor _ _
  have hC := isCompleteNFoldSegal_const_of_kanComplex 1 K
  let ι := homSpaceToPaired Y f g
  let D := hoCat.map (pairedArrowsSnd Y)
  let c : Z ⟶ NUpleSimplicialSpace.const 1 K := ι ≫ pairedArrowsSnd Y
  let pt : (Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{0}) ⟶
      NUpleSimplicialSpace.const 1 K := (Functor.const _).map (SSet.const ((f, g) : K _⦋0⦌))
  have hc : c = toPoint Z ≫ pt := by
    refine NatTrans.ext (funext fun k => ?_)
    refine (isPullback_homSpaceToPaired_app hY f g k).w.trans ?_
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- the ends of arrows with given ends do not move
  have hD : ∀ {p p' : hoCat Z} (m : p ⟶ p'), ∃ e, D.map ((hoCat.map ι).map m) = eqToHom e := by
    intro p p' m
    have e : hoCat.map ι ⋙ D = hoCat.map (toPoint Z) ⋙ hoCat.map pt :=
      (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map hc).trans (hoCat.map_comp _ _))
    have h := Functor.congr_hom e m
    have ht : ∀ k, Nonempty (Limits.IsTerminal
        (((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{0})).obj k)) :=
      fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
    have := hoCat.subsingleton_of_isTerminal _ ht
    have hs := (hoCat.subsingleton_hom_of_isTerminal _ ht
      ((hoCat.map (toPoint Z)).obj p) ((hoCat.map (toPoint Z)).obj p')).elim
        ((hoCat.map (toPoint Z)).map m) (eqToHom (Subsingleton.elim _ _))
    refine ⟨(Functor.congr_obj e p).trans ((congrArg (hoCat.map pt).obj
      (Subsingleton.elim _ _)).trans (Functor.congr_obj e p').symm), h.trans ?_⟩
    rw [Functor.comp_map, hs, eqToHom_map]
    simp
  intro p p' q q' a a' x₀ y₀ h₀ y
  let u := a.hom ≫ (hoCat.map ι).map y ≫ a'.inv
  obtain ⟨e₁, hy⟩ := hD y
  obtain ⟨e₂, hx₀⟩ := hD x₀
  obtain ⟨e₃, hy₀⟩ := hD y₀
  obtain ⟨e, hu⟩ : ∃ e, D.map u = eqToHom e := by
    have alg : ∀ {P P' Q Q' : hoCat (NUpleSimplicialSpace.const 1 K)} (s : P ⟶ Q) (s' : P' ≅ Q')
        (d₁ d₃ : Q = Q') (d₂ : P = P'), eqToHom d₂ ≫ s'.hom = s ≫ eqToHom d₃ →
          s ≫ eqToHom d₁ ≫ s'.inv = eqToHom d₂ := fun s s' _ _ _ h => by
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h₁ := congrArg D.map h₀
    rw [D.map_comp, D.map_comp, hx₀, hy₀] at h₁
    refine ⟨e₂, ?_⟩
    rw [D.map_comp, D.map_comp, hy]
    exact alg (D.map a.hom) (D.mapIso a') e₁ e₃ e₂ h₁
  have hS := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hY f g)).1
  have hP := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_pairedArrows hY)).1
  have hK := (isCompleteSegalSpace_zeroSlice hC).1
  have hπ := fibration_pairedArrowsSnd hY
  have hid : (hoArrow hP u).map (zeroSliceFunctor.map (pairedArrowsSnd Y)) =
      HoArrow.id (X := (Functor.const SimplexCategoryᵒᵖ).obj K) ((f, g) : K _⦋0⦌) := by
    rw [← hoArrow_map hP hK, show (hoCat.map (pairedArrowsSnd Y)).map u = _ from hu,
      show eqToHom e = eqToHom rfl ≫ 𝟙 _ ≫ eqToHom e by simp, hoArrow_eqToHom_comp, hoArrow_id]
    refine congrArg HoArrow.id ((zeroSliceFunctor_map_objZero (pairedArrowsSnd Y)
      (objMap ι p.as)).symm.trans ?_)
    exact (congrArg _ (zeroSliceFunctor_map_objZero ι p.as).symm).trans
      (app_fibre_eq (isPullback_homSpaceToPaired hY f g) (Z.objZero p.as))
  have : ∀ m, Fibration (Y := ((Functor.const SimplexCategoryᵒᵖ).obj K).obj m)
      ((zeroSliceFunctor.map (pairedArrowsSnd Y)).app m) := hπ
  obtain ⟨v, hvs, hvt, hv⟩ := exists_hoArrow_fibre (K := K)
    (π := zeroSliceFunctor.map (pairedArrowsSnd Y))
    (isPullback_homSpaceToPaired hY f g) (hoArrow hP u) (x := Z.objZero p.as) (y := Z.objZero p'.as)
    (zeroSliceFunctor_map_objZero ι p.as).symm (zeroSliceFunctor_map_objZero ι p'.as).symm hid
  obtain ⟨x, rfl⟩ := exists_hoArrow_eq hS (p := p) (q := p') v hvs hvt
  exact ⟨x, hoArrow_injective hP ((hoArrow_map hS hP ι x).trans hv)⟩

/-- The arrows between two objects of a complete 2-fold Segal space lift conjugates among the
arrows with free ends. -/
theorem liftsConjugates_homSpaceArrow (hY : IsCompleteNFoldSegal Y) (f g : Y.Obj) :
    LiftsConjugates (hoCat.map (homSpaceArrow Y f g)) := by
  have := isEquivalence_pairedArrowsFst hY
  exact map_homSpaceArrow_eq f g ▸
    LiftsConjugates.comp_fullyFaithful (liftsConjugates_homSpaceToPaired hY f g) _

/-- Only zero morphisms of arrows with given ends become, with free ends, what a zero morphism
becomes. -/
theorem detectsZero_homSpaceArrow (hY : IsCompleteNFoldSegal Y) (f g : Y.Obj) {C : Type u}
    [Category.{v} C] [Limits.HasZeroMorphisms C] (T : C ⥤ hoCat (Y.homSpace f g))
    [T.IsEquivalence] : DetectsZero (T ⋙ hoCat.map (homSpaceArrow Y f g)) := by
  intro p q h e
  let Z := Y.homSpace f g
  have hZ : IsCompleteNFoldSegal Z := isCompleteNFoldSegal_homSpace hY f g
  have hP := FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hY ⦋1⦌
  have hB := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hY
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  let ι := (homSpaceToPaired Y f g).app k
  let pf := (pairedArrowsFst Y).app k
  let hs : Fin 2 → (p ⟶ q) := ![h, 0]
  -- the classes of the two morphisms agree among paired arrows
  choose z hz using fun i : Fin 2 => SSet.π₀.mk_surjective
    (FusionFieldTheory.Dualizable.arrowClass hZ (x := (T.obj p).as) (y := (T.obj q).as)
      (T.map (hs i)))
  have hι : SSet.π₀.mk (ι.app (op ⦋0⦌) (z 0)) = SSet.π₀.mk (ι.app (op ⦋0⦌) (z 1)) := by
    have hm : ∀ i, FusionFieldTheory.Dualizable.arrowClass hP
        ((hoCat.map (homSpaceArrow Y f g)).map (T.map (hs i))) =
        SSet.mapπ₀ pf (SSet.π₀.mk (ι.app (op ⦋0⦌) (z i))) := fun i => by
      refine (FusionFieldTheory.Dualizable.arrowClass_map hZ hP _ _).trans ?_
      rw [← hz, SSet.mapπ₀_mk]
      refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
      exact congrArg (fun t => (t.app k).app (op ⦋0⦌) (z i)) (homSpaceToPaired_fst Y f g).symm
    exact ((isWeakEquivalence_pairedArrowsFst hY.1 k).bijective_mapπ₀).1
      ((hm 0).symm.trans ((congrArg (FusionFieldTheory.Dualizable.arrowClass hP) e).trans (hm 1)))
  have := kanComplex_pairedArrows hY.1 k
  obtain ⟨r⟩ := nonempty_edge_of_π₀_mk_eq _ hι
  let ρ : Δ[1] ⟶ (pairedArrows Y).obj k := SSet.yonedaEquiv.symm r.edge
  have hρ : ∀ i, intervalVertex i ≫ ρ = SSet.const (z i) ≫ ι := Fin.forall_fin_two.2
    ⟨(intervalVertex_zero_comp_edge r).trans (SSet.const_comp _ _).symm,
      (intervalVertex_one_comp_edge r).trans (SSet.const_comp _ _).symm⟩
  let π := hoPullback.snd ((endsMap Y).app k) ((pairsDegen Y).app k)
  let γ : (pathUple Y).Obj := SSet.yonedaEquiv (pathSpace.ofHom (ρ ≫ π ≫ fst _ _))
  let δ : (pathUple Y).Obj := SSet.yonedaEquiv (pathSpace.ofHom (ρ ≫ π ≫ snd _ _))
  let d := (objectsDegen Y).app k
  let pfg : Δ[0] ⟶ Y.core ⊗ Y.core := SSet.const ((f, g) : (Y.core ⊗ Y.core) _⦋0⦌)
  have hends : ∀ i, intervalVertex i ≫ ρ ≫ π = pfg := fun i => by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) (hρ i))).trans
      ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (SSet.const (z i) ≫ ·) (isPullback_homSpaceToPaired_app hY f g k).w).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pfg)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))
  have hγi : ∀ i, objMap (pathUple.ev Y i) γ = f := fun i => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((pathSpace.ofHom_ev _ i).trans
      (?_ : _ = pfg ≫ fst _ _))).trans
      ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _))
    exact ((congrArg (intervalVertex i ≫ ·) (Category.assoc ρ π _).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ fst _ _) (hends i))
  have hδi : ∀ i, objMap (pathUple.ev Y i) δ = g := fun i => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((pathSpace.ofHom_ev _ i).trans
      (?_ : _ = pfg ≫ snd _ _))).trans
      ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _))
    exact ((congrArg (intervalVertex i ≫ ·) (Category.assoc ρ π _).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ snd _ _) (hends i))
  obtain ⟨w, hw⟩ := exists_point_of_path ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
    ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k) d ρ
    (((pathUple Y).objPoint γ).app k) (((pathUple Y).objPoint δ).app k)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (SSet.yonedaEquiv_const _).symm))
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (SSet.yonedaEquiv_const _).symm))
  let W := (pathUple Y).homSpace γ δ
  have hW : IsCompleteNFoldSegal W := isCompleteNFoldSegal_homSpace hB γ δ
  let E : Fin 2 → (W ⟶ Z) := fun i => homSpaceMapOfEq (pathUple.ev Y i) (hγi i) (hδi i)
  have hE : ∀ i : Fin 2, ((E i).app k).app (op ⦋0⦌) (SSet.yonedaEquiv w) = z i := fun i => by
    have hwi : w ≫ (E i).app k = SSet.const (z i) :=
      hw i ((Y.objPoint f).app k) ((Y.objPoint g).app k) (SSet.const (z i)) pfg
        ((Category.comp_id _).trans (CartesianMonoidalCategory.hom_ext _ _
          (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm))
        (hρ i).symm
        ((lift_map _ _ _ _).trans ((congrArg₂ CartesianMonoidalCategory.lift
          (pathSpace.map_ev _ i) (pathSpace.map_ev _ i)).trans (comp_lift _ _ _).symm))
        ((lift_map _ _ _ _).trans ((congrArg₂ CartesianMonoidalCategory.lift
          (congr_app ((objPoint_comp_curryMap (pathUple.ev Y i) γ).trans
            (congrArg Y.objPoint (hγi i))) k)
          (congr_app ((objPoint_comp_curryMap (pathUple.ev Y i) δ).trans
            (congrArg Y.objPoint (hδi i))) k)).trans (Category.id_comp _).symm))
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hwi).trans (SSet.yonedaEquiv_const _))
  let c : SSet.π₀ (W.zeroSlice _⦋1⦌) := SSet.π₀.mk (SSet.yonedaEquiv w)
  obtain ⟨x, hx⟩ := objZero_surjective W
    ((W.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (SSet.yonedaEquiv w))
  obtain ⟨y, hy⟩ := objZero_surjective W
    ((W.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (SSet.yonedaEquiv w))
  obtain ⟨m, hm⟩ := FusionFieldTheory.Dualizable.exists_arrowClass_eq hW (x := x) (y := y) c
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hx.symm))
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy.symm))
  have : ∀ i, (hoCat.map (E i)).IsEquivalence := fun i =>
    FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev hY i (hγi i) (hδi i)
  let A : Fin 2 → (hoCat W ⥤ C) := fun i => hoCat.map (E i) ⋙ T.inv
  -- each morphism is conjugate to the image of the path at its vertex
  have hconj : ∀ i, ∃ (P : p ≅ (A i).obj (hoCat.mk x)) (Q : (A i).obj (hoCat.mk y) ≅ q),
      hs i = P.hom ≫ (A i).map m ≫ Q.hom := fun i => by
    obtain ⟨u, v, hu⟩ := FusionFieldTheory.Dualizable.exists_iso_of_arrowClass_eq hZ
      ((hoCat.map (E i)).map m)
      (T.map (hs i)) (by
        refine (FusionFieldTheory.Dualizable.arrowClass_map hW hZ _ _).trans ?_
        rw [hm, ← hz]
        exact (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (hE i)))
    refine ⟨T.asEquivalence.unitIso.app p ≪≫ T.inv.mapIso u,
      T.inv.mapIso v ≪≫ (T.asEquivalence.unitIso.app q).symm, ?_⟩
    have hnat := T.asEquivalence.unitIso.hom.naturality (hs i)
    dsimp at hnat ⊢
    have hmap := (congrArg T.inv.map hu).trans
      ((T.inv.map_comp _ _).trans (congrArg _ (T.inv.map_comp _ _)))
    have key : ∀ {a b c d a' d' : C} (U : a ≅ a') (W : d ≅ d') (F : a ⟶ d) (F' : a' ⟶ d')
        (x : a' ⟶ b) (y : b ⟶ c) (z : c ⟶ d'), F ≫ W.hom = U.hom ≫ F' → F' = x ≫ y ≫ z →
          F = (U.hom ≫ x) ≫ y ≫ z ≫ W.inv := fun U W F F' x y z h h' => by
      subst h'; rw [← cancel_mono W.hom]; simpa using h
    exact key (T.asEquivalence.unitIso.app p) (T.asEquivalence.unitIso.app q) _ _ _ _ _ hnat hmap
  obtain ⟨P, Q, h₁⟩ := hconj 1
  obtain ⟨P', Q', h₀⟩ := hconj 0
  have hA1 : (A 1).map m = 0 := by
    rw [← cancel_mono Q.hom, ← cancel_epi P.hom, Limits.zero_comp, Limits.comp_zero, ← h₁]
    rfl
  let G := (A 1).inv ⋙ A 0
  let η := Functor.isoWhiskerRight (A 1).asEquivalence.unitIso (A 0)
  have hA0 : (A 0).map m = 0 := by
    rw [← cancel_mono (η.hom.app _), Limits.zero_comp]
    refine (η.hom.naturality m).trans ?_
    change η.hom.app _ ≫ G.map ((A 1).map m) = 0
    exact (congrArg (η.hom.app _ ≫ ·) ((congrArg G.map hA1).trans (G.map_zero _ _))).trans
      Limits.comp_zero
  exact h₀.trans (by rw [hA0, Limits.zero_comp, Limits.comp_zero])

end HigherFusion
