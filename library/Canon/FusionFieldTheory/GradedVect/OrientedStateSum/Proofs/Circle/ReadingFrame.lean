/-
The frame of coloured circles on the readings of maps to the two-level lax coslice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReadingFibres

/-!
# The frame on readings

A map of the two-level lax coslice to a target, through the forgetting to the base, has on the
first row the image of the projection to the base.  So the homotopy of readings can be chosen
constant at the exact lifts of a family of shifted cells.  Hence maps on coloured curves in two
directions, with a path of their images to the forgetful one, which on curves with parameters are
in the component of the exact lifts with the constant path, give cells with exactly the forgetful
rows, joined on the parameters to those of the family over rows which stand still.

## Main results

* `FusionFieldTheory.CircleValue.exists_baseImage`: the image of the first row is that of the base.
* `FusionFieldTheory.CircleValue.exists_readingFrame`: **the frame on readings.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast colouredFrameType recolour)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels decalage rowCells rowCellsFunctor
  joinIndex joinRight joinRestrict pointIndex lineIndex join constantColumns baseUnit proj)
open Canon.mapSpace (homEquiv)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- **The image of the first row** under a map through the forgetting to the base is that of the
projection to the base, which on rows is the image of the cells over them. -/
theorem exists_baseImage (Z : Canon.GammaSpace.{0} 3)
    {C B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶ B')
    (v : Functor.uncurry.obj B' ⟶ model C)
    {Γ : model (CosliceTwo.familyObj (CosliceTwo.levels Z)) ⟶ model C}
    (hΓ : Canon.InjectiveReplacement.unit _ ≫ Γ =
      Functor.uncurry.map (CosliceTwo.forget Z ≫ r) ≫ v)
    {σ : model (CosliceTwo.firstTwo.obj Z) ⟶ model C}
    (hσ : Canon.InjectiveReplacement.unit _ ≫ σ =
      Functor.uncurry.map (CosliceTwo.doubleUnit _ ≫ r) ≫ v) :
    ∃ c : forgetLast ⋙ Functor.uncurry.obj (Codiagonal.obj
        (constantColumns (rowCells (CosliceTwo.firstTwo.obj Z)))) ⟶ model C,
      Functor.whiskerLeft forgetLast (Functor.uncurry.map (CosliceTwo.firstRow Z)) ≫
          Colour.rowDegeneracy _ ≫ Canon.InjectiveReplacement.unit _ ≫ Γ =
        Functor.whiskerLeft forgetLast
          (Functor.uncurry.map (proj (CosliceTwo.firstTwo.obj Z))) ≫ c ∧
      Functor.whiskerLeft forgetLast
          (Functor.uncurry.map (baseUnit (rowCells (CosliceTwo.firstTwo.obj Z)))) ≫ c =
        Colour.rowDegeneracy _ ≫ Canon.InjectiveReplacement.unit _ ≫ σ := by
  let g := CosliceTwo.zeroRowUnit (CosliceTwo.firstTwo.obj Z) ≫ rowCellsFunctor.map r
  have e : ∀ {X Y W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (a : X ⟶ Y) (b : Y ⟶ W),
      Functor.whiskerLeft forgetLast (Functor.uncurry.map (a ≫ b)) =
        Functor.whiskerLeft forgetLast (Functor.uncurry.map a) ≫
          Functor.whiskerLeft forgetLast (Functor.uncurry.map b) := fun a b ↦ by
    rw [Functor.map_comp, Functor.whiskerLeft_comp]
  refine ⟨Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫ Colour.rowDegeneracy B' ≫ v,
    ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg
      (fun t ↦ Functor.whiskerLeft forgetLast (Functor.uncurry.map t))
        (Colour.firstRow_forget_comp Z r)).trans (e _ g))).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ ((congrArg (· ≫ _) (e _ _)).trans (Category.assoc _ _ _)).symm
    refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hΓ).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (Colour.rowDegeneracy_naturality _).symm).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((e _ g).symm.trans (congrArg
      (fun t ↦ Functor.whiskerLeft forgetLast (Functor.uncurry.map t))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rowCellsFunctor.map r)
          (CosliceTwo.baseUnit_zeroRowUnit _)).trans
            (rowCellsFunctor.map_comp _ _).symm))))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (Colour.rowDegeneracy_naturality _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) hσ.symm)))

/-- Points with equal curves are equal. -/
theorem underPathPoint_congr {U : Local.Diagram 1}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {ψ : forgetLast ⋙ U ⟶ model C}
    {X : Local.Diagram 1} {u u' : X ⟶ U} (e : u = u') {φ : forgetLast ⋙ X ⟶ model C}
    (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (h₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = (Functor.whiskerLeft forgetLast u ≫ ψ).app d)
    (h₀' : ∀ d, SSet.ι₀ ≫ Φ.app d = (Functor.whiskerLeft forgetLast u' ≫ ψ).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d) :
    underPathPoint u Φ h₀ h₁ = underPathPoint u' Φ h₀' h₁ := by
  subst e; rfl

/-- The projection off parameters of a homotopy which stands still. -/
theorem eq_comp_of_whiskerRight_eq {J : Type} [SmallCategory J] {X X' M : J ⥤ SSet.{0}}
    {s : X ⟶ X'} {G : X' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M} {x : X ⟶ M}
    (h : Functor.whiskerRight s (tensorRight (Δ[1] : SSet.{0})) ≫ G =
      Canon.mapSpace.proj X Δ[1] ≫ x) {a b : X' ⟶ M}
    (h₀ : ∀ j, SSet.ι₀ ≫ G.app j = a.app j) (h₁ : ∀ j, SSet.ι₁ ≫ G.app j = b.app j) :
    x = s ≫ a ∧ x = s ≫ b := by
  refine ⟨NatTrans.ext (funext fun j ↦ ?_), NatTrans.ext (funext fun j ↦ ?_)⟩
  · refine Eq.trans ?_ ((ι_whiskerRight_comp s G j).1.trans (congrArg (s.app j ≫ ·) (h₀ j)))
    exact Eq.symm ((congrArg (fun t ↦ SSet.ι₀ ≫ NatTrans.app t j) h).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.app j) (SSet.ι₀_fst _)).trans
        (Category.id_comp _))))
  · refine Eq.trans ?_ ((ι_whiskerRight_comp s G j).2.trans (congrArg (s.app j ≫ ·) (h₁ j)))
    exact Eq.symm ((congrArg (fun t ↦ SSet.ι₁ ≫ NatTrans.app t j) h).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.app j) (SSet.ι₁_fst _)).trans
        (Category.id_comp _))))

variable {C B L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K₀ : SSet.{0}}
  (W : joinCurves ⋙ tensorRight K₀ ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K₀ ≫ rowTrack φ)

/-- The homotopies of rows pull back along curves with parameters. -/
theorem whiskerRight_colourPath {K : SSet.{0}} {F : Local.Diagram 1}
    {f : curves ⋙ tensorRight K ⟶ F}
    {q : F ⟶ curves} (hq : f ≫ q = Canon.mapSpace.proj curves K)
    (Φ₀ : forgetLast ⋙ curves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C) :
    Functor.whiskerRight (Functor.whiskerLeft forgetLast f) (tensorRight (Δ[1] : SSet.{0})) ≫
        Functor.whiskerRight (Functor.whiskerLeft forgetLast q)
          (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀ =
      Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K)
        (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀ := by
  rw [← Category.assoc, ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp, hq]
  rfl

include hh ht in
/-- **The frame on readings.** Maps on coloured curves in two directions with a path of their
images to the forgetful one, which on curves with parameters are in the component of the exact
lifts with the constant path, give cells with exactly the forgetful rows, in the component of the
boundaries of their readings, joined on the parameters to those of the family over rows which
stand still. -/
theorem exists_readingFrame (hC : IsTarget C) (hB : IsTarget B) (hL : IsTarget L)
    (hrows : IsSymmetricMonoidal (rowCells B)) (f : Codiagonal.obj (decalage B) ⟶ rowCells L)
    (hfm : Mono (Functor.uncurry.map f))
    (hf : Canon.IsLevelwiseWeakEquivalence (Functor.uncurry.map f))
    {R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (rowCells L)) ⟶ underDiagram B}
    (hR : Functor.uncurry.map f ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    (ρ : model C ⟶ Functor.uncurry.obj B) {σ : model B ⟶ model C}
    (hσ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) ≫ ρ ≫
      Canon.InjectiveReplacement.unit _ ≫ σ = Canon.InjectiveReplacement.unit _)
    {Γ : model L ⟶ model C}
    (c₀ : forgetLast ⋙ Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells B))) ⟶
      model C)
    (hc₀ : Functor.whiskerLeft forgetLast (Functor.uncurry.map f) ≫
        Colour.rowDegeneracy L ≫ Canon.InjectiveReplacement.unit _ ≫ Γ =
      Functor.whiskerLeft forgetLast (Functor.uncurry.map (proj B)) ≫ c₀)
    (hc₁ : Functor.whiskerLeft forgetLast (Functor.uncurry.map (baseUnit (rowCells B))) ≫ c₀ =
      Colour.rowDegeneracy B ≫ Canon.InjectiveReplacement.unit _ ≫ σ) :
    ∃ (e : joinIndex ⋙ underDiagram B ⟶
        model (decalage B))
      (g : model (decalage B) ⟶
        onLevels shiftLevels ⋙ model B)
      (φb : forgetLast ⋙ baseDiagram B ⟶
        model B)
      (WB : joinIndex ⋙ underDiagram B ⟶
        onLevels shiftLevels ⋙ model B)
      (hS : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ headRestrict (model C) =
        pointFrom _ ≫ unitVertices C p)
      (hSt : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ tailRestrict (model C) =
        Functor.whiskerRight joinRight (underDiagram B) ≫
          (Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ)
      (hu : twoDirections f (F := curves ⋙ tensorRight K₀)
          (strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))) ≫ Γ =
        Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫
          φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage _)) ≫ joinRestrict (decalage _) ∧
        g ≫ headRestrict (model _) = pointFrom _ ≫ unitVertices _ (pushedUnit ρ p) ∧
        IsShiftedUpToPath g ∧
        (∀ m a b z, SSet.π₀.mk ((shiftedValue WB m a b).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) ∧
        ∀ {Y : Type} [TopologicalSpace Y]
          (c : SSet.π₀ (imageFibre Γ (Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫
            φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ)))
          {K : SSet.{0}} (k : K ⟶ extComplex Y) (l : K ⟶ K₀),
          SSet.mapπ₀ (imageFibreMap Γ (colourCurves k) (colourCurves_forgetRows k)) c =
            SSet.mapπ₀ (imageFibreMap Γ
                (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l))
                (tensoringRight_projRows l))
              (componentOf (imagePoint Γ (F := curves ⋙ tensorRight K₀) _ hu)) →
          ∃ (W' : joinIndex ⋙ Opens.fieldBord (colouredFrameType Y) ⟶
              onLevels shiftLevels ⋙ model C)
            (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
            (ht' : W' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫
              Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ),
            SSet.mapπ₀ (hoPullback.fst _ _) (componentOf (stillRowsPoint hh' ht')) =
              SSet.mapπ₀ (readCurves R _ ≫ underFrame hS hSt _)
                (SSet.mapπ₀ (hoPullback.fst _ _) c) ∧
              IsJoinedStill (X := curves ⋙ tensorRight K) p
                (Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ)
                (Functor.whiskerLeft joinIndex (colourCurves k) ≫ W')
                (Functor.whiskerLeft joinCurves ((tensoringRight SSet.{0}).map l) ≫ W) := by
  obtain ⟨e, g, φb, WB, Φ₀, hS, hSt, g₀, g₁, he, hgh, hg, -, hφb, ⟨hΦ₀, hΦ₁⟩, hW, hframe⟩ :=
    exists_colouredFrame W hh ht hC hB hrows ρ σ hσ
  have hM := CobordismLow.Local.isInjectivelyFibrant_model hC
  let i := Functor.whiskerLeft forgetLast (Functor.uncurry.map (baseUnit (rowCells B)))
  let I := tensorRight (Δ[1] : SSet.{0})
  have hm : Mono (Functor.uncurry.map (baseUnit (rowCells B))) :=
    @mono_of_mono _ _ _ _ _ _ _ (mono_baseRows B)
  have : Mono i := Canon.mono_whiskerLeft _ hm
  obtain ⟨Hb, hb₀, hb₁, hb⟩ := exists_homotopy_rel i
    (fun x ↦ (Bridge.isWeakEquivalence_iff _).2
      (Codiagonal.isWeakEquivalence_baseUnit hrows (forgetLast.obj x).1 (forgetLast.obj x).2))
    hM (a := Functor.whiskerLeft forgetLast (Canon.InjectiveReplacement.unit _) ≫ φb ≫ σ)
    (b := c₀) (by
      rw [hc₁, ← Category.assoc, ← Category.assoc, ← Functor.whiskerLeft_comp]
      refine (congrArg (· ≫ σ) hφb).trans ((Category.assoc _ _ _).trans ?_)
      rw [rowDegeneracy_eq_rowReading]
      rfl)
  let H₀ := Functor.whiskerRight (Functor.whiskerLeft forgetLast (Functor.uncurry.map (proj B))) I ≫
    Hb
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_readingHomotopy hM f hfm hf hR
    ((Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ) Γ H₀
    (fun d ↦ (ι_whiskerRight_comp _ Hb d).1.trans ((congrArg (_ ≫ ·) (hb₀ d)).trans (by
      refine Eq.trans ?_ ((congrArg (· ≫ φb.app d ≫ σ.app d) (NatTrans.congr_app
        (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map (proj B)))
          (forgetLast.obj d))).symm.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
      exact (Category.assoc _ _ _).symm)))
    (fun d ↦ (ι_whiskerRight_comp _ Hb d).2.trans ((congrArg (_ ≫ ·) (hb₁ d)).trans
      (NatTrans.congr_app hc₀ d).symm))
  let ψ₀ := exactRawLifts ρ W hh ht
  let R₀ := Canon.mapSpace.proj curves K₀ ≫ rowsOf (φ ≫ ρ)
  let u := strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))
  let t := twoDirections f (F := curves ⋙ tensorRight K₀) u
  have hr : transposeRows t = ψ₀ ≫ firstRowsUnit f :=
    (congrArg (fun z ↦ transposeRows (twoDirections _ z))
      (strictHom_exactLifts ρ W hh ht)).trans (transposeRows_twoDirections _ ψ₀)
  have hu' : modelRows t ≫ R = u := by
    refine ((congrArg (· ≫ R) ((transposeRows_reindex t).symm.trans
      ((congrArg (· ≫ _) hr).trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _)).trans ?_
    refine Eq.trans ?_ (strictHom_exactLifts ρ W hh ht).symm
    refine congrArg (ψ₀ ≫ ·) (Eq.trans ?_ hR)
    refine (congrArg (· ≫ R) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (fun z ↦ Functor.uncurry.map f ≫ z ≫ R)
      (Canon.InjectiveReplacement.whiskerLeft_unit_reindex rowLevel _)
  have hbase : Functor.whiskerLeft forgetLast R₀ ≫ i ≫
      Functor.whiskerLeft forgetLast (Canon.InjectiveReplacement.unit _) ≫ φb ≫ σ =
        Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫
          φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ := by
    have e₁ : i ≫ Functor.whiskerLeft forgetLast (Canon.InjectiveReplacement.unit _) ≫ φb =
        rowReading (Functor.uncurry.obj B) ≫ Canon.InjectiveReplacement.unit _ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φb) (Functor.whiskerLeft_comp _ _ _).symm).trans hφb)
    have e₂ : Functor.whiskerLeft forgetLast R₀ ≫ rowReading (Functor.uncurry.obj B) =
        Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ ≫ ρ := by
      rw [← rowDegeneracy_eq_rowReading, Functor.whiskerLeft_comp, Category.assoc,
        whiskerLeft_rowsOf_rowDegeneracy]
      rfl
    refine (congrArg (Functor.whiskerLeft forgetLast R₀ ≫ ·) ((congrArg (i ≫ ·)
      (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ σ) e₁).trans (Category.assoc _ _ _))))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact Category.assoc _ _ _
  have hstill : Functor.whiskerRight (Functor.whiskerLeft forgetLast (transposeRows t)) I ≫ G =
      Canon.mapSpace.proj _ Δ[1] ≫ Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫
        φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ := by
    rw [hr, Functor.whiskerLeft_comp, Functor.whiskerRight_comp, Category.assoc, hG]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hb) ?_).trans
      ((Category.assoc _ _ _).trans ((congrArg
        (Functor.whiskerRight (Functor.whiskerLeft forgetLast R₀) I ≫ ·) hb).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_proj _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))))))
    · rw [← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp, exactRawLifts_proj,
        Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
    · exact hbase
  obtain ⟨hx₀, hx₁⟩ := eq_comp_of_whiskerRight_eq hstill hG₀ hG₁
  have hu : t ≫ Γ = Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫
      φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ := by
    rw [hx₁, ← Category.assoc, whiskerLeft_transposeRows_rowReading]
  refine ⟨e, g, φb, WB, hS, hSt, hu, he, hgh, hg, hW, fun {Y} _ c {K} k l hc ↦ ?_⟩
  let q := Extension.forgetColour Y
  let PY := Functor.whiskerRight (Functor.whiskerLeft forgetLast q) I ≫ Φ₀
  let P₀ := Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀) I ≫ Φ₀
  let PK := Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K) I ≫ Φ₀
  have ends : ∀ {X : Index 2 ⥤ SSet.{0}} (s : X ⟶ forgetLast ⋙ curves),
      (∀ d, SSet.ι₀ ≫ (Functor.whiskerRight s I ≫ Φ₀).app d =
          (s ≫ φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ).app d) ∧
        ∀ d, SSet.ι₁ ≫ (Functor.whiskerRight s I ≫ Φ₀).app d = (s ≫ φ).app d := fun s ↦
    ⟨fun d ↦ (ι_whiskerRight_comp s Φ₀ d).1.trans (congrArg (s.app d ≫ ·) (hΦ₀ d)),
      fun d ↦ (ι_whiskerRight_comp s Φ₀ d).2.trans (congrArg (s.app d ≫ ·) (hΦ₁ d))⟩
  have hwl : Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l) ≫
      Canon.mapSpace.proj curves K₀ = Canon.mapSpace.proj curves K :=
    NatTrans.ext (funext fun d ↦ whiskerLeft_fst (curves.obj d) l)
  let φ₀ := φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ
  have h₁ := readFibre_map R G hG₀ hG₁ hL hC (F := Opens.fieldBord (colouredFrameType Y))
    (F' := curves ⋙ tensorRight K) (φ := Functor.whiskerLeft forgetLast q ≫ φ₀)
    (φ' := Functor.whiskerLeft forgetLast q ≫ φ)
    (χ := Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ₀)
    (χ' := Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ)
    (colourCurves k) (colourCurves_forgetRows (φ := φ₀) k) (colourCurves_forgetRows (φ := φ) k)
    PY PK (whiskerRight_colourPath (colourCurves_forgetColour k) Φ₀)
    (ends (Functor.whiskerLeft forgetLast q)).1 (ends (Functor.whiskerLeft forgetLast q)).2
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K)).1
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K)).2 c
  have h₂ := readFibre_map R G hG₀ hG₁ hL hC (F := curves ⋙ tensorRight K₀)
    (F' := curves ⋙ tensorRight K) (φ := Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ₀)
    (φ' := Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ)
    (χ := Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ₀)
    (χ' := Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ)
    (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l))
    (tensoringRight_projRows (φ := φ₀) l) (tensoringRight_projRows (φ := φ) l) P₀ PK
    (whiskerRight_colourPath (F := curves ⋙ tensorRight K₀) hwl Φ₀)
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)).1
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)).2
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K)).1
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K)).2 (componentOf (imagePoint Γ t hu))
  have h₃ := readFibre_still R G hG₀ hG₁ hL hC (F := curves ⋙ tensorRight K₀)
    (φ := Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ₀)
    (φ' := Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ) t hu
    (hstill.trans (congrArg (_ ≫ ·) hx₀)) P₀
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)).1
    (ends (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)).2
    (fun d ↦ (g₀ d).trans (by rw [hu']))
  rw [hc, h₂, h₃, underPathPoint_congr hu' P₀ _ g₀] at h₁
  obtain ⟨W', hh', ht', hW', hj⟩ := hframe _ k l h₁.symm
  refine ⟨W', hh', ht', ?_, hj⟩
  refine (congrArg (SSet.mapπ₀ _) hW').trans ((SSet.mapπ₀_comp_apply _ _ _).symm.trans
    ((congrArg (fun u ↦ SSet.mapπ₀ u _) (hoPullback.map_fst _ _ _ _ _)).trans
      ((SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg (SSet.mapπ₀ _)
        (readFibre_fst R G hG₀ hG₁ hL hC (F := Opens.fieldBord (colouredFrameType Y))
          (φ := Functor.whiskerLeft forgetLast q ≫ φ₀) (φ' := Functor.whiskerLeft forgetLast q ≫ φ)
          PY (ends (Functor.whiskerLeft forgetLast q)).1
          (ends (Functor.whiskerLeft forgetLast q)).2 c)).trans
            (SSet.mapπ₀_comp_apply _ _ _).symm))))

end FusionFieldTheory.CircleValue

end
