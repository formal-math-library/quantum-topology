import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.MarkedArrowFibres
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Pairs
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Restriction of modules along symmetric monoidal functors

A module over a symmetric monoidal infinity-category pulls back along a symmetric monoidal functor
to a module over its source: the families of the source act through their images.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.5.1.

## Main results

* `InfinityCat.IsCommutativeModule.restrictAlong`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f : W ⟶ V}

/-- The fibre of a symmetric monoidal infinity-category over the set without points is
contractible. -/
theorem IsSymmetricMonoidal.isEquivalence_fibre_zero (hq : IsSymmetricMonoidal q) :
    IsEquivalence (toUnit (fibre q (NFin.pt 0) : SSet.{u})) := by
  obtain ⟨F, -, hF⟩ := hq.segal 0
  let e : (∏ᶜ fun _ : Fin 0 => (fibre q (NFin.pt 1) : SSet.{u})) ≅ 𝟙_ SSet.{u} :=
    (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim0)
      fun _ _ => Pi.hom_ext _ _ fun i => i.elim0).uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit
  exact (congrArg IsEquivalence (toUnit_unique _ _)).mp (hF.iso_comp_iso (Iso.refl _) e)

/-- A product of an infinity-category with an equivalence is an equivalence. -/
theorem IsEquivalence.id_tensorHom {X Y N : SSet.{u}} {F : X ⟶ Y} (h : IsEquivalence F)
    [Quasicategory N] : IsEquivalence (𝟙 N ⊗ₘ F) := by
  have := (h.whiskerRight N).iso_comp_iso (β_ N X) (β_ Y N)
  refine (congrArg IsEquivalence ?_).mp this
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

namespace IsCommutativeModule

/-- The pullback to the marked sets of a functor over pointed finite sets. -/
noncomputable abbrev mapOverMarked (hf : f ≫ q = qW) :
    algebraOverMarked qW Unit ⟶ algebraOverMarked q Unit :=
  pullback.map qW NMarked.collapse q NMarked.collapse f (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hf.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (h : IsCommutativeModule q s r) (hf : f ≫ q = qW)

include h hf in
theorem restrictAlong_comp_eq :
    pullback.snd r f ≫ qW = (pullback.fst r f ≫ s) ≫ NMarked.collapse := by
  rw [← hf, ← Category.assoc, ← pullback.condition, Category.assoc, h.comp_eq, Category.assoc]

include h hf in
/-- The restricted module is the base change of the module over the pulled back algebras. -/
theorem isPullback_restrictAlong :
    IsPullback (pullback.fst r f)
      (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) (h.restrictAlong_comp_eq hf) :
        pullback r f ⟶ algebraOverMarked qW Unit)
      h.toAlgebraOver (mapOverMarked hf) := by
  refine IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact pullback.condition
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · refine pullback.hom_ext h₁ ?_
    simpa only [Category.assoc, pullback.lift_fst] using h₂ =≫ pullback.fst _ _
  · have w₁ := w =≫ pullback.fst _ _
    have w₂ := w =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at w₁ w₂
    refine ⟨pullback.lift a (b ≫ pullback.fst _ _) (by rw [Category.assoc]; exact w₁),
      pullback.lift_fst _ _ _, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, w₂]

variable {hf} in
include h in
/-- An edge of the marked sets lifts to an edge of the restricted module with coCartesian
components. -/
theorem exists_edge_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hfc : ∀ e, IsCoCartesianEdge qW e → IsCoCartesianEdge q (f.app _ e))
    (x : (pullback r f) _⦋0⦌) (e : (NMarked.{u} Unit) _⦋1⦌)
    (hx : (NMarked.{u} Unit).δ 1 e = (pullback.fst r f ≫ s).app _ x) (hf' : f ≫ q = qW) :
    ∃ e', (pullback r f).δ 1 e' = x ∧ (pullback.fst r f ≫ s).app _ e' = e ∧
      IsCoCartesianEdge (pullback.fst r f ≫ s) e' ∧
      IsCoCartesianEdge qW ((pullback.snd r f).app _ e') ∧
      IsCoCartesianEdge s ((pullback.fst r f).app _ e') := by
  have hsrc : qW.app _ ((pullback.snd r f).app _ x) =
      (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}).app _ ((pullback.fst r f ≫ s).app _ x) :=
    congrArg (fun φ => φ.app _ x) (h.restrictAlong_comp_eq hf')
  obtain ⟨eW, hW₁, hW₂, hWc⟩ := hW.isCoCartesianFibration.2 ((pullback.snd r f).app _ x)
    (NMarked.collapse.app _ e) (by rw [← δ_naturality_apply, hx, hsrc])
  obtain ⟨wW, hwW₁, hwW₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) eW e hW₂
  have sq := h.isPullback_restrictAlong hf'
  have hg : ∀ {Δ} (z : (algebraOverMarked qW Unit).obj Δ),
      (pullback.fst q NMarked.collapse).app Δ ((mapOverMarked hf').app Δ z) =
        f.app Δ ((pullback.fst qW NMarked.collapse).app Δ z) := fun {Δ} z =>
    congrArg (fun φ => φ.app Δ z) (pullback.lift_fst _ _ _ :
      mapOverMarked hf' ≫ pullback.fst q NMarked.collapse = pullback.fst _ _ ≫ f)
  have hy : (algebraOverMarked qW Unit).δ 1 wW =
      (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) (h.restrictAlong_comp_eq hf') :
        pullback r f ⟶ algebraOverMarked qW Unit).app _ x := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · rw [δ_naturality_apply, hwW₁, hW₁, ← NatTrans.comp_app_apply, pullback.lift_fst]
    · rw [δ_naturality_apply, hwW₂, hx, ← NatTrans.comp_app_apply, pullback.lift_snd]
  obtain ⟨eM, hM₁, hM₂, hM₃, hM₄⟩ := h.exists_edge_lift ((pullback.fst r f).app _ x)
    ((mapOverMarked hf').app _ wW)
    (by rw [← δ_naturality_apply, hy]; exact (congrArg (fun φ => φ.app _ x) sq.w).symm)
    (by rw [hg, hwW₁]; exact hfc _ hWc)
  obtain ⟨e', he'₁, he'₂⟩ := exists_app_of_isPullback sq eM wW hM₂
  refine ⟨e', app_ext_of_isPullback sq (by rw [δ_naturality_apply, he'₁, hM₁])
    (by rw [δ_naturality_apply, he'₂, hy]), ?_, ?_, ?_, he'₁.symm ▸ hM₄⟩
  · have := congrArg (fun z => (pullback.snd qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})).app _ z) he'₂
    rw [hwW₂, ← NatTrans.comp_app_apply, pullback.lift_snd] at this
    exact this
  · have hc := (IsCoCartesianEdge.of_isPullback sq (e := e') (he'₁.symm ▸ hM₃)).comp_of_app
      (q := pullback.snd qW NMarked.collapse) (he'₂.symm ▸ IsCoCartesianEdge.of_isPullback
        (IsPullback.of_hasPullback _ _) (hwW₁.symm ▸ hWc))
    rwa [pullback.lift_snd] at hc
  · have := congrArg (fun z => (pullback.fst qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})).app _ z) he'₂
    rw [hwW₁, ← NatTrans.comp_app_apply, pullback.lift_fst] at this
    exact this.symm ▸ hWc

include h in
/-- Over `m` points the restricted module is, by its projection to the algebra and the functor
that forgets all points of the module, the product of the families and the underlying
infinity-category. -/
theorem isEquivalence_lift_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) (m : ℕ)
    (F : (fibre s (NMarked.pt m) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
    (hFm : IsAssociatedFunctor s (NMarked.forgetEdge Unit m) F) :
    IsEquivalence (lift
      (fibreMapOver NMarked.collapse (pullback.snd r f) (h.restrictAlong_comp_eq hF.1)
        (NMarked.pt m))
      (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt m) ≫ F)) := by
  obtain ⟨hf, hfc⟩ := hF
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have hWm := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have sq := h.isPullback_restrictAlong hf
  have hs' : (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s)
      (h.restrictAlong_comp_eq hf) : pullback r f ⟶ algebraOverMarked qW Unit) ≫
        pullback.snd _ _ = pullback.fst r f ≫ s := pullback.lift_snd _ _ _
  have : Quasicategory (fibre (pullback.snd qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
      (NMarked.pt m) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F₁, hF₁, hE⟩ := h.segal m
  have := hE.2.1
  have hE' : IsEquivalence
      (lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt m)) F) :=
    hE.of_areNaturallyEquivalent ((AreNaturallyEquivalent.lift
      (IsAssociatedFunctor.areNaturallyEquivalent h.isCoCartesianFibration rfl hF₁ hFm) _))
  obtain ⟨iB, hiB⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (s := NMarked.pt m) rfl
  obtain ⟨iW, hiW⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (s := NMarked.pt m) rfl
  have hE'' : IsEquivalence
      (lift (fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt m)) F) := by
    have := hE'.iso_comp_iso (Iso.refl _)
      ((tensorRight (fibre s (NMarked.pt 0) : SSet.{u})).mapIso iB.symm)
    refine (congrArg IsEquivalence ?_).mp this
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono iB.hom).1 ?_
      refine (cancel_mono (fibre q _).ι).1 ?_
      simp [fibreMapOver, fibreMap, hiB]
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    · simp
  have hiso' : IsIsofibration (fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt m)) := by
    have := (h.isCoCartesianFibration_algebraOver Unit).1
    have := quasicategory_fibre
      (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) (NMarked.pt m)
    exact h.isIsofibration.of_isPullback (isPullback_fibreMap_ι _ h.toAlgebraOver_snd _)
  have sq' := isPullback_fibreMap sq (qP := pullback.fst r f ≫ s) rfl hs' h.toAlgebraOver_snd
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) (NMarked.pt m)
  have hP := hE''.of_isPullback_lift hiso' sq'
  have := hP.iso_comp_iso (Iso.refl _)
    ((tensorRight (fibre s (NMarked.pt 0) : SSet.{u})).mapIso iW)
  refine (congrArg IsEquivalence ?_).mp this
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (cancel_mono (fibre qW _).ι).1 ?_
    simp [fibreMapOver, fibreMap, hiW]
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  · simp

include h in
/-- The underlying infinity-category of a restricted module is that of the module. -/
theorem isEquivalence_fibreMap_restrictAlong (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f) :
    IsEquivalence
      (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt.{u} (ι := Unit) 0)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have hid : IsAssociatedFunctor s (NMarked.forgetEdge.{u} Unit 0)
      (𝟙 (fibre s (NMarked.pt 0) : SSet.{u})) := by
    have e : (Edge.id (NMarked.pt.{u} (ι := Unit) 0)).edge =
        (NMarked.forgetEdge.{u} Unit 0).edge :=
      ComposableArrows.ext₁ rfl rfl (funext fun i => i.elim0)
    obtain ⟨g₁, hg₁', hg₁₀, hg₁₁⟩ := isAssociatedFunctor_id h.isCoCartesianFibration _
    exact ⟨g₁, e ▸ hg₁', hg₁₀, hg₁₁⟩
  have hz : IsEquivalence (snd (fibre qW ((NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}).app _
      (NMarked.pt 0)) : SSet.{u}) (fibre s (NMarked.pt 0) : SSet.{u})) := by
    have := hW.isEquivalence_fibre_zero.2.1
    have := quasicategory_tensorObj (𝟙_ SSet.{u}) (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
    have := hW.isEquivalence_fibre_zero.whiskerRight (fibre s (NMarked.pt 0) : SSet.{u})
    exact (congrArg IsEquivalence (whiskerRight_snd _ _)).mp
      (this.comp (isEquivalence_of_isIso (λ_ _).hom))
  have := (h.isEquivalence_lift_restrictAlong hW hF 0 _ hid).comp hz
  simpa using this

include h in
/-- **Restriction along a symmetric monoidal functor.**  A module pulls back to a module over the
source of the functor. -/
theorem restrictAlong (hW : IsSymmetricMonoidal qW) (hF : IsSymMonFunctor qW q f) :
    IsCommutativeModule qW (pullback.fst r f ≫ s) (pullback.snd r f) := by
  obtain ⟨hf, hfc⟩ := hF
  have hWm : IsCoCartesianFibration
      (pullback.snd qW (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) :=
    IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hW.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hWm.1
  have : Quasicategory (algebraOverMarked qW Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have sq := h.isPullback_restrictAlong hf
  have hiso := h.isIsofibration.of_isPullback sq
  have := hiso.2.2.1
  have hs' : (pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s)
      (h.restrictAlong_comp_eq hf) : pullback r f ⟶ algebraOverMarked qW Unit) ≫
        pullback.snd _ _ = pullback.fst r f ≫ s := pullback.lift_snd _ _ _
  have hinner : InnerFibration (pullback.fst r f ≫ s) :=
    hs' ▸ ⟨MorphismProperty.comp_mem _ _ _ InnerFibration.mem InnerFibration.mem⟩
  have hc : IsCoCartesianFibration (pullback.fst r f ≫ s) := ⟨hinner, fun x e hx => by
    obtain ⟨e', h₁, h₂, h₃, -, -⟩ := h.exists_edge_restrictAlong hW hfc x e hx hf
    exact ⟨e', h₁, h₂, h₃⟩⟩
  have hmapW : ∀ e, IsCoCartesianEdge (pullback.fst r f ≫ s) e →
      IsCoCartesianEdge qW ((pullback.snd r f).app _ e) := fun e he =>
    isCoCartesianEdge_app_of_exists_lift hW.isCoCartesianFibration.1 hinner _
      (fun x e hx => by
        obtain ⟨e', h₁, h₂, h₃, h₄, -⟩ := h.exists_edge_restrictAlong hW hfc x e hx hf
        exact ⟨e', h₁, h₂, h₃, h₄⟩) he
  have hmapM : ∀ e, IsCoCartesianEdge (pullback.fst r f ≫ s) e →
      IsCoCartesianEdge s ((pullback.fst r f).app _ e) := fun e he =>
    isCoCartesianEdge_app_of_exists_lift h.isCoCartesianFibration.1 hinner _
      (fun x e hx => by
        obtain ⟨e', h₁, h₂, h₃, -, h₅⟩ := h.exists_edge_restrictAlong hW hfc x e hx hf
        exact ⟨e', h₁, h₂, h₃, h₅⟩) he
  refine ⟨hW, h.restrictAlong_comp_eq hf, hiso, hc, hmapW, fun n => ?_⟩
  have := h.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre qW (NFin.pt.{u} m)
  have := fun m => quasicategory_fibre (pullback.fst r f ≫ s) (NMarked.pt.{u} (ι := Unit) m)
  have split := h.isEquivalence_lift_restrictAlong hW ⟨hf, hfc⟩
  have h₀ := h.isEquivalence_fibreMap_restrictAlong hW ⟨hf, hfc⟩
  obtain ⟨F', hF'⟩ := hc.exists_isAssociatedFunctor (NMarked.forgetEdge Unit n)
  refine ⟨F', hF', ?_⟩
  obtain ⟨F, hF, -⟩ := h.segal n
  obtain ⟨g, hg, hg₀, hg₁⟩ := id hF'
  have hcomp : AreEquivalentMaps (F' ≫ fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt 0))
      (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt n) ≫ F) := by
    refine hF.areEquivalentMaps_of_transformation h.isCoCartesianFibration
      (G := g ≫ pullback.fst r f) ⟨?_, fun k => ?_⟩ ?_ ?_
    · exact (Category.assoc _ _ _).trans hg.1
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hmapM _ (hg.2 k)
    · rw [reassoc_of% hg₀]
      exact (Subcomplex.lift_ι _ _).symm
    · rw [reassoc_of% hg₁]
      exact (congrArg (F' ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm
  let P := fibreMapOver NMarked.collapse (pullback.snd r f) (h.restrictAlong_comp_eq hf)
    (NMarked.pt n)
  have hne : AreNaturallyEquivalent
      (lift P (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt n) ≫ F))
      (lift P (F' ≫ fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt 0))) := by
    have := hW.isCoCartesianFibration.1
    exact (areNaturallyEquivalent_of_areEquivalentMaps hcomp).symm.lift P
  have hlast := (split n F hF).of_areNaturallyEquivalent hne
  refine IsEquivalence.of_comp_right (F' := 𝟙 _ ⊗ₘ fibreMap (pullback.fst r f) (q := s) rfl
    (NMarked.pt.{u} (ι := Unit) 0)) (h₀.id_tensorHom) ?_
  rw [lift_map, Category.comp_id]
  exact hlast

end IsCommutativeModule

end InfinityCat
