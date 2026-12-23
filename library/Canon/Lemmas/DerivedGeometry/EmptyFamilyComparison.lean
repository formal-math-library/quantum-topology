import Canon.DerivedGeometry.FamilyComparison
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RetractionLocalization

/-!
# Comparisons over prestacks without points

A category over `Cᵒᵖ × Fin_*` that is equivalent to it, with a chosen section, localises at its
isomorphisms to pointed finite sets in each fibre, and these are the tuples of sheaves on a
prestack without points.

## Main results

* `DerivedGeometry.exists_isFamilyComparison_of_isEmpty`
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1})

/-- The chains of a fixed object with all chains of pointed finite sets. -/
def constantPairs (c : C) : NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) where
  app _ := ↾fun y => (((Functor.const _).obj (op c)).prod' y :
    ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _)
  naturality _ _ _ := rfl

omit [CommRing k] in
/-- A constant map to a nerve takes constant chains. -/
theorem const_app_nerve {D : Type (u + 1)} [Category.{v} D] [UnivLE.{v, u + 1}] {Z : SSet.{max (u+1) v}} (a : D)
    (d : SimplexCategoryᵒᵖ) (z : Z.obj d) :
    (SSet.const (nerveEquiv.symm a) : Z ⟶ nerve D).app d z =
      ((Functor.const _).obj a : ComposableArrows D d.unop.len) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- On a fibre the projection is that pairing. -/
theorem fibre_ι_nerveMap (c : C) :
    (operatorFibre pr c).ι ≫ operatorToNFin pr ≫ constantPairs c =
      (operatorFibre pr c).ι ≫ nerveMap pr := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h : (x.1 : ComposableArrows T _) ⋙ pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1} =
      (Functor.const _).obj (op c) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (InfinityCat.fibre_ι_comp (operatorToBase pr) (nerveEquiv.symm (op c))) d) x).trans
        (const_app_nerve (op c) d x)
  change ((Functor.const _).obj (op c)).prod'
    ((x.1 : ComposableArrows T _) ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}) = _
  rw [← h]
  rfl

variable (sec : Cᵒᵖ × FinPtd.{u + 1} ⥤ T) (hsec : sec ⋙ pr = 𝟭 _)

/-- The chosen objects over one object, as chains in its fibre. -/
def fibreSection (c : C) : NFin.{u + 1} ⟶ (operatorFibre pr c : SSet.{u + 1}) :=
  Subcomplex.lift (constantPairs c ≫ nerveMap sec) (InfinityCat.range_le_fibre _ _ _ (by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    change ((Functor.const _).obj (op c)).prod' (y : ComposableArrows FinPtd.{u + 1} _) ⋙
      (sec ⋙ pr) ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1} = _
    rw [hsec]
    exact (const_app_nerve (op c) d y).symm))

include hsec in
/-- It is a section of the pointed finite set. -/
theorem fibreSection_toNFin (c : C) :
    fibreSection pr sec hsec c ≫ (operatorFibre pr c).ι ≫ operatorToNFin pr = 𝟙 _ := by
  rw [fibreSection, Subcomplex.lift_ι_assoc]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  change ((Functor.const _).obj (op c)).prod' (y : ComposableArrows FinPtd.{u + 1} _) ⋙
      (sec ⋙ pr) ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1} = y
  rw [hsec]
  rfl

variable [Algebra ℚ k] (G : C ⥤ Prestack k)

include hsec in
/-- Over values without points a category equivalent to `Cᵒᵖ × Fin_*` compares, at a class
consisting of its isomorphisms, with the quasi-coherent sheaves. -/
theorem exists_isFamilyComparison_of_isEmpty [pr.Full] [pr.Faithful]
    (hG : ∀ c d, IsEmpty ((G.obj c).points.obj d)) {W : MorphismProperty T}
    (hW : ∀ {A B : T} (f : A ⟶ B), W f ↔ IsIso f) :
    ∃ Φ Λ, IsFamilyComparison pr G W Φ Λ := by
  have hK : ∀ d, IsEmpty ((familyPairs pr G : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hG _ d).false x.1.2.2.1.1⟩
  let Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k :=
    { app := fun d => ↾fun x => (hK d).elim x
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (hK d).elim x }
  refine ⟨Φ, fun c => (operatorFibre pr c).ι ≫ operatorToNFin pr ≫ Prestack.tensorOfEmpty (hG c),
    { comp_proj := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
        (hK d).elim x)
      restrict := fun c => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
        ((Prestack.isEmpty_dgPoints (hG c) d).false x.1).elim)
      proj := fun c => ?_
      isCoCartesianEdge := fun e => (hK _).elim e
      isLocalization := fun c => ?_ }⟩
  · rw [Category.assoc, Category.assoc]
    refine congrArg ((operatorFibre pr c).ι ≫ ·) ?_
    exact (congrArg (operatorToNFin pr ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) (Prestack.tensorOfEmpty_ι (hG c))).trans (lift_snd _ _)))).trans
        (Category.comp_id _)
  let A : SSet.{u + 1} := (operatorFibre pr c : SSet.{u + 1})
  let B : SSet.{u + 1} := (Prestack.QCohTensor (G.obj c) : SSet.{u + 1})
  let p : A ⟶ B := (operatorFibre pr c).ι ≫ operatorToNFin pr ≫ Prestack.tensorOfEmpty (hG c)
  have := Prestack.isIso_qcohProj_of_isEmpty (k := k) (hG c)
  have hTo : Prestack.tensorOfEmpty (hG c) ≫ Prestack.qcohProj (G.obj c) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) (Prestack.tensorOfEmpty_ι (hG c))).trans (lift_snd _ _))
  have hQ : Prestack.qcohProj (G.obj c) ≫ Prestack.tensorOfEmpty (hG c) = 𝟙 _ := by
    rw [← cancel_mono (Prestack.qcohProj (G.obj c)), Category.assoc, hTo, Category.id_comp]
    exact Category.comp_id _
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory B := quasicategory_of_iso
    (asIso (Prestack.qcohProj (G.obj c))).symm
  have : InnerFibration (operatorToBase pr) := innerFibration_nerveMap _
  have : Quasicategory A := quasicategory_fibre (operatorToBase pr) _
  let s : B ⟶ A := Prestack.qcohProj (G.obj c) ≫ fibreSection pr sec hsec c
  have hs : s ≫ p = 𝟙 B := by
    have h := fibreSection_toNFin pr sec hsec c
    calc s ≫ p = Prestack.qcohProj (G.obj c) ≫ (fibreSection pr sec hsec c ≫
          (operatorFibre pr c).ι ≫ operatorToNFin pr) ≫ Prestack.tensorOfEmpty (hG c) := by
          simp only [s, p, Category.assoc]
      _ = 𝟙 B := by rw [h, Category.id_comp]; exact hQ
  have hobj : ∀ a, pr.obj (sec.obj a) = a := fun a => CategoryTheory.Functor.congr_obj hsec a
  let θ : pr ⋙ sec ⟶ 𝟭 T :=
    { app := fun x => pr.preimage (eqToHom (hobj (pr.obj x)))
      naturality := fun x y f => pr.map_injective (by
        have h := CategoryTheory.Functor.congr_hom hsec (pr.map f)
        simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Functor.id_map] at h ⊢
        rw [h]
        simp) }
  have hθ : ∀ x, IsIso (θ.app x) := fun x => by
    have : IsIso (pr.map (θ.app x)) := by
      simp only [θ, Functor.map_preimage]
      infer_instance
    exact isIso_of_reflects_iso _ pr
  let P := pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}
  have hP : (pr ⋙ sec) ⋙ P = 𝟭 T ⋙ P := by
    rw [Functor.assoc, ← Functor.assoc sec, hsec]
    rfl
  have hw : Functor.whiskerRight θ P = eqToHom hP := by
    ext x
    rw [eqToHom_app]
    simp only [Functor.whiskerRight_app, P, Functor.comp_map, θ, Functor.map_preimage, eqToHom_map]
  let H : A ⊗ Δ[1] ⟶ nerve T := (operatorFibre pr c).ι ▷ Δ[1] ≫ nerveHomotopy θ
  have hH : H ≫ operatorToBase pr = SSet.const (nerveEquiv.symm (op c)) := by
    have he : ∀ {F F' : T ⥤ Cᵒᵖ} (e : F = F'), nerveHomotopy (eqToHom e) = fst _ _ ≫ nerveMap F := by
      intro F F' e
      subst e
      exact nerveHomotopy_id F
    rw [Category.assoc, operatorToBase, nerveHomotopy_comp_nerveMap_eq_whiskerRight, hw,
      he, whiskerRight_fst_assoc]
    have : nerveMap ((pr ⋙ sec) ⋙ P) = nerveMap P := by rw [hP]; rfl
    rw [this]
    exact (congrArg (fst A Δ[1] ≫ ·) (InfinityCat.fibre_ι_comp _ _)).trans (SSet.comp_const _ _)
  let h : A ⊗ Δ[1] ⟶ A := Subcomplex.lift H (InfinityCat.range_le_fibre _ _ _ hH)
  have hι₀ : ι₀ ≫ (operatorFibre pr c).ι ▷ Δ[1] = (operatorFibre pr c).ι ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hι₁ : ι₁ ≫ (operatorFibre pr c).ι ▷ Δ[1] = (operatorFibre pr c).ι ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine isLocalization_of_isLocalizationAt_mem (SSet.isLocalizationAt_of_retraction p s hs
    (fun e he => ?_) h ?_ ?_ fun a => ?_)
  · have he' : IsIso (show ComposableArrows T 1 from e.1).hom := (hW _).1 he
    have : IsIso ((show ComposableArrows T 1 from e.1).map' 0 1) := he'
    have hn : NFin.{u + 1}.IsInvertibleEdge ((operatorToNFin pr).app _ e.1) := by
      have : IsIso ((pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}).map
          (show ComposableArrows T 1 from e.1).hom) := inferInstance
      show (nerve FinPtd.{u + 1}).IsInvertibleEdge
        ((show ComposableArrows T 1 from e.1) ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1} :
          ComposableArrows FinPtd.{u + 1} 1)
      rw [← ComposableArrows.mk₁_hom
        ((show ComposableArrows T 1 from e.1) ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1} :
          ComposableArrows FinPtd.{u + 1} 1)]
      exact @isInvertibleEdge_nerve_mk₁ FinPtd.{u + 1} _ _ _ _ this
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app (Prestack.tensorOfEmpty (hG c)) hn
  · refine (cancel_mono (operatorFibre pr c).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hι₀, Category.assoc,
      ι₀_nerveHomotopy]
    simp only [p, s, Category.assoc, fibreSection, Subcomplex.lift_ι]
    rw [reassoc_of% hTo]
    exact ((congrArg (· ≫ nerveMap sec) (fibre_ι_nerveMap pr c)).trans (Category.assoc _ _ _)).symm
      |>.trans (by simp only [Category.assoc])
  · refine (cancel_mono (operatorFibre pr c).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hι₁, Category.assoc,
      ι₁_nerveHomotopy, Category.id_comp]
    rfl
  · obtain ⟨⟨x, hx⟩, rfl⟩ : ∃ y, y = a := ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    refine (hW _).2 ?_
    have hc : (yonedaEquiv (lift (const (⟨nerveEquiv.symm x, hx⟩ : A _⦋0⦌)) (𝟙 Δ[1]) ≫ h)).1 =
        ComposableArrows.mk₁ (θ.app x) := by
      refine Eq.trans ?_ (component_nerveHomotopy θ x)
      change yonedaEquiv ((lift (const (⟨nerveEquiv.symm x, hx⟩ : A _⦋0⦌)) (𝟙 Δ[1]) ≫ h) ≫
        (operatorFibre pr c).ι) = _
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, lift_whiskerRight]
      exact congrArg (fun t => yonedaEquiv (lift t (𝟙 Δ[1]) ≫ nerveHomotopy θ)) (SSet.const_comp _ _)
    rw [hc]
    exact hθ x

/-- The map out of a prestack without points. -/
def fromPrestackWithoutPoints {Y Z : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d)) : Y ⟶ Z :=
  ObjectProperty.homMk (Over.homMk
    ({ app := fun d => ↾fun x => (hY d).elim x
       naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun x => (hY d).elim x } :
      Y.points ⟶ Z.points)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (hY d).elim x)))

/-- Over no points a map of tuples of sheaves is determined by its map to pointed finite sets. -/
theorem hom_QCohTensor_ext_of_isEmpty {Y : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d))
    {Z : SSet.{u + 1}} {a b : Z ⟶ Prestack.QCohTensor Y}
    (h : a ≫ Prestack.qcohProj Y = b ≫ Prestack.qcohProj Y) : a = b :=
  haveI := Prestack.isIso_qcohProj_of_isEmpty (k := k) hY
  (cancel_mono (Prestack.qcohProj Y)).1 h

/-- The structure map after the tuples of sheaves over no points. -/
theorem tensorOfEmpty_proj {Y : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    Prestack.tensorOfEmpty hY ≫ Prestack.qcohProj Y = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (Prestack.tensorOfEmpty_ι hY)).trans (lift_snd _ _))

end DerivedGeometry

end
