/-
Theories as pairs of a theory of coloured curves and a value on the standard disc.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CapConnection
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscRim
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Rim
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.RimOrbit
import Canon.FusionFieldTheory.Proofs.Rotation.MovedEnds
import Canon.FusionFieldTheory.Proofs.Rotation.SquarePairs

/-!
# Theories read on coloured curves and on the standard disc

Theories of bordisms with a frame of the plane are pairs of a theory of the bordisms without
critical points and a universal cap, and the standard disc is joined to the cap by squares whose
boundaries have no critical point. So restriction to these bordisms and evaluation on the disc
has homotopy fibres which are empty or contractible. Bordisms without critical points are seen as
coloured curves times the interval, and the boundary of the disc may be moved to the values on
coloured curves by paths of theories: then evaluation on the disc of the points over a theory of
coloured curves has homotopy fibres which are empty or contractible, so it detects homotopies.

* `FusionFieldTheory.RotationSphere.discCell`: the standard disc.
* `FusionFieldTheory.RotationSphere.regularFields`: coloured curves times the interval.
* `FusionFieldTheory.RotationSphere.liftsFrom_pairsMap_standardDisc`:
  theories as pairs.
* `FusionFieldTheory.RotationSphere.liftsFrom_discFibre`: the evaluation of the fibres.
* `FusionFieldTheory.RotationSphere.liftsFrom_baseEvaluation`: for squares with a rim.
* `FusionFieldTheory.RotationSphere.liftsFrom_discFibreEvaluation`: for the discs with circles.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat
  HomotopicalAlgebra Canon.Bordism CobordismLow
open CobordismLow.Local (Index Sub unitIndex part corep boundary insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices colouredFields regularSub toRegular)
open CobordismGeneral.Values (pairsMap planeFrames)
open Canon (mapSpace)

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The standard disc as a square of bordisms with a frame of the plane. -/
def discCell : corep discIndex ⟶ fieldBord (frameType 2 2) :=
  insertParam (corep discIndex) standardDiscVertex ≫ Local.cellMap discMap

/-- Products of coloured curves with the interval, among the bordisms without critical points of
the last time. -/
def regularFields : colouredFields Directions ⟶
    (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  toRegular ≫ planeFrames

/-- They are the products with the interval. -/
theorem regularFields_ι :
    regularFields ≫ (regularSub (fieldStructure (frameType 2 2))).ι = fieldProduct :=
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of bordisms without critical points are theories of coloured curves.** -/
theorem isWeakEquivalence_precomp_regularFields (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp regularFields (Local.model C)) := by
  have := CobordismGeneral.Values.isIso_planeFrames
  exact (Slices.isLocal_toRegular.comp (Local.isLocal_of_isIso planeFrames)).isWeakEquivalence
    (Local.isTarget_of_isSymmetricMonoidalComplete hC)

/-- **Theories are pairs of a theory of bordisms without critical points and a value on the
standard disc**, up to homotopy fibres which are empty or contractible. -/
theorem liftsFrom_pairsMap_standardDisc (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    LiftsFrom (hoPullback.snd (pairsMap discBoundary_ι (Local.model C)) (𝟙 _)) 1 := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := Local.isInjectivelyFibrant_model hT
  let a := (regularSub (fieldStructure (frameType 2 2))).ι
  let i := (part (boundary 1 unitIndex)).ι
  -- the boundary of a cell is determined by the cell
  have congr' : ∀ {v v' : (part (boundary 1 unitIndex)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram}
      {c c' : corep discIndex ⟶ fieldBord (frameType 2 2)} (w : v ≫ a = i ≫ c)
      (w' : v' ≫ a = i ≫ c'), c = c' →
      LiftsFrom (hoPullback.snd (pairsMap w (Local.model C)) (𝟙 _)) 1 →
      LiftsFrom (hoPullback.snd (pairsMap w' (Local.model C)) (𝟙 _)) 1 := by
    rintro v v' c c' w w' rfl h
    obtain rfl : v = v' := (cancel_mono a).1 (w.trans w'.symm)
    exact h
  let s : directionSimplices _⦋0⦌ := ContinuousMap.const _ Slices.straight
  have h := liftsFrom_pairsMap_of_pairsForm hZ
    (CobordismGeneral.Values.isPairsForm_planeCap hC hD s)
  obtain ⟨k, hk, hstart⟩ := exists_capPath s
  obtain ⟨u, c, hu, hc, sq⟩ := Local.exists_isPushout_pairCorner
  obtain rfl : k = c := (cancel_mono (part Local.pairCorner).ι).1 (hk.trans hc.symm)
  have w₀ : (u ≫ CobordismGeneral.Values.planeCapBoundary s) ≫ a =
      i ≫ k ≫ CobordismGeneral.Values.planeCap s := by
    rw [Category.assoc, CobordismGeneral.Values.planeCapBoundary_ι, ← Category.assoc, sq.w,
      Category.assoc]
  have h₀ := liftsFrom_pairsMap_cell hZ sq w₀ h
  -- along the path and the squares with one minimum to the standard disc
  exact liftsFrom_pairsMap_disc hC _
    (congr' w₀ (cornerSquareBoundary_ι (Sites.directionPoint s)) hstart.symm h₀)

/-- Restriction to bordisms without critical points, followed by that to the boundary of the
disc, is evaluation on the disc, followed by restriction to the boundary. -/
theorem precomp_regular_discBoundary :
    coherentNat.precomp (regularSub (fieldStructure (frameType 2 2))).ι (Functor.uncurry.obj C) ≫
        coherentNat.precomp discBoundary (Functor.uncurry.obj C) =
      coherentNat.precomp discCell (Functor.uncurry.obj C) ≫
        coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C) := by
  rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, discBoundary_ι, discCell]

/-- **Theories as pairs**, for coherent transformations. -/
theorem liftsFrom_discPairs (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    LiftsFrom (hoPullback.snd (pullback.lift _ _ (precomp_regular_discBoundary (C := C)))
      (𝟙 _)) 1 := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have (X : Local.Diagram 2) : SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat X hK
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex hZ
  have := Bridge.fibration_precomp (G := Functor.uncurry.obj C) (part (boundary 1 unitIndex)).ι hK
  let ρ := coherentNat.precomp discBoundary (Functor.uncurry.obj C)
  let τ := coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)
  have : Fibration (pullback.fst ρ τ) :=
    fibration_of_isPullback (IsPullback.of_hasPullback ρ τ).flip
  have : SSet.KanComplex (pullback ρ τ) := isFibrant_of_fibration (pullback.fst ρ τ)
  have := kanComplex_pairs hZ (i := (part (boundary 1 unitIndex)).ι) discBoundary
  refine (liftsFrom_hoPullback_snd_iff (α := (Bridge.coherentNatIso _ _).hom)
    (k := pullback.map ρ τ _ _ (Bridge.coherentNatIso _ _).hom (Bridge.coherentNatIso _ _).hom
      (Bridge.coherentNatIso _ _).hom (Bridge.precomp_coherentNatIso _ _)
      (Bridge.precomp_coherentNatIso _ _)) ?_ (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _)).2 (liftsFrom_pairsMap_standardDisc hC hD)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      pullback.lift_fst]
    exact Bridge.precomp_coherentNatIso _ _
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
      pullback.lift_snd]
    exact Bridge.precomp_coherentNatIso _ _

variable (C) in
/-- Restriction to coloured curves goes through the bordisms without critical points. -/
theorem precomp_regular_regularFields :
    coherentNat.precomp (regularSub (fieldStructure (frameType 2 2))).ι (Functor.uncurry.obj C) ≫
        coherentNat.precomp regularFields (Functor.uncurry.obj C) = restrictFields C := by
  rw [← coherentNat.precomp_comp, regularFields_ι, restrictFields]

section Fibre

variable
  (b : coherentNat (colouredFields Directions) (Functor.uncurry.obj C) ⟶
    coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C))
  (h : coherentNat (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (Functor.uncurry.obj C) ⟶
    pathSpace (coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C)))
  (h₀ : h ≫ pathSpace.ev _ 0 = coherentNat.precomp discBoundary (Functor.uncurry.obj C))
  (h₁ : h ≫ pathSpace.ev _ 1 = coherentNat.precomp regularFields (Functor.uncurry.obj C) ≫ b)

include h₀ in
/-- The boundary of the value of a theory on the disc starts the path of its restriction. -/
theorem precomp_regular_ev_zero :
    coherentNat.precomp (regularSub (fieldStructure (frameType 2 2))).ι (Functor.uncurry.obj C) ≫
        h ≫ pathSpace.ev _ 0 =
      coherentNat.precomp discCell (Functor.uncurry.obj C) ≫
        coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C) := by
  rw [h₀, precomp_regular_discBoundary]

/-- The value on the standard disc with the path from its boundary to the value of the theory of
coloured curves there. -/
def discValue : coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⟶
    hoPullback
      (coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _) :=
  movedEnd _ h _ b h₁ (precomp_regular_ev_zero h h₀)

/-- Its end is the value of the theory of coloured curves. -/
theorem restrictFields_comp :
    restrictFields C ≫ b = discValue b h h₀ h₁ ≫ hoPullback.snd _ (𝟙 _) := by
  rw [discValue, movedEnd_snd, precomp_regular_regularFields]

/-- **Evaluation on the standard disc of the points over a theory of coloured curves**, with
the paths from its boundary, has homotopy fibres which are empty or contractible. -/
theorem liftsFrom_discFibre (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {T : SSet.{0}} [SSet.KanComplex T]
    (r : T ⟶ coherentNat (colouredFields Directions) (Functor.uncurry.obj C)) :
    LiftsFrom (hoPullback.snd
      (hoPullback.map (f := restrictFields C) (g := r)
        (f' := hoPullback.snd
          (coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
        (g' := r ≫ b) (discValue b h h₀ h₁) (𝟙 _) b (restrictFields_comp b h h₀ h₁)
        (Category.id_comp _).symm) (𝟙 _)) 1 := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have (X : Local.Diagram 2) : SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat X hK
  have := Bridge.fibration_precomp (G := Functor.uncurry.obj C) (part (boundary 1 unitIndex)).ι hK
  have hψ : Canon.IsWeakEquivalence
      (coherentNat.precomp regularFields (Functor.uncurry.obj C)) := by
    rw [Bridge.precomp_eq]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp
      ((isWeakEquivalence_precomp_regularFields hC).comp (.of_isIso _))
  have hm : LiftsFrom (hoPullback.snd
      (pullback.lift _ _ (precomp_regular_ev_zero h h₀)) (𝟙 _)) 1 := by
    suffices H : ∀ (v : _ ⟶ coherentNat (part (boundary 1 unitIndex)).toDiagram _)
        (_ : coherentNat.precomp discBoundary (Functor.uncurry.obj C) = v)
        (w : coherentNat.precomp (regularSub (fieldStructure (frameType 2 2))).ι _ ≫ v =
          coherentNat.precomp discCell _ ≫ coherentNat.precomp (part (boundary 1 unitIndex)).ι _),
        LiftsFrom (hoPullback.snd (pullback.lift _ _ w) (𝟙 _)) 1 from H _ h₀.symm _
    rintro _ rfl w
    exact liftsFrom_discPairs hC hD
  suffices H : ∀ (q : _ ⟶ coherentNat (colouredFields Directions) (Functor.uncurry.obj C))
      (_ : coherentNat.precomp (regularSub (fieldStructure (frameType 2 2))).ι _ ≫
        coherentNat.precomp regularFields (Functor.uncurry.obj C) = q)
      (w : q ≫ b = discValue b h h₀ h₁ ≫ hoPullback.snd _ (𝟙 _)),
      LiftsFrom (hoPullback.snd (hoPullback.map (f := q) (g := r) (f' := hoPullback.snd
          (coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
        (g' := r ≫ b) (discValue b h h₀ h₁) (𝟙 _) b w (Category.id_comp _).symm) (𝟙 _)) 1 from
    H _ (precomp_regular_regularFields C) _
  rintro _ rfl w
  exact liftsFrom_hoPullback_snd_movedFibreMap _ h _ b h₁ hψ (precomp_regular_ev_zero h h₀) hm r

end Fibre

section Param

variable {D : Type} [SmallCategory D] {F F' C : D ⥤ SSet.{0}} {S : SSet.{0}}

/-- A pairing as a map out of the products with its parameters. -/
def pairingMap (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) :
    F ⋙ tensorRight S ⟶ F' :=
  { app := ι, naturality := hι }

/-- Evaluation along a pairing at one parameter is restriction along the map at it. -/
theorem lift_const_pair (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (s : S _⦋0⦌)
    (k : F ⟶ F') (hk : ∀ d, lift (𝟙 (F.obj d)) (SSet.const s) ≫ ι d = k.app d) :
    lift (𝟙 _) (SSet.const s) ≫ coherentNat.pair ι hι C = coherentNat.precomp k C := by
  refine NatTrans.ext (funext fun c ↦ ?_)
  ext φ
  refine Subtype.ext (funext fun n ↦ funext fun σ ↦ ?_)
  refine congrArg (· ≫ φ.1 n σ) (NatTrans.ext (funext fun l ↦ ?_))
  ext x
  refine Prod.ext ?_ rfl
  have e : SSet.yonedaEquiv.symm (S.map (c.unop.const ⦋0⦌ 0).op s) =
      (SSet.const s : SSet.stdSimplex.obj c.unop ⟶ S) :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app l x.1) (hk σ.left))
  exact congrArg (fun ψ : _ ⟶ S ↦ (ι σ.left).app l (x.1, ψ.app l x.2.2)) e

end Param

section Paths

variable {W W' X Y S : SSet.{0}}

/-- Paths of values are natural in the source. -/
theorem rimPath_precomp (f : W' ⟶ W) (h : W ⊗ (S ⊗ Δ[1]) ⟶ Y) :
    rimPath (f ▷ _ ≫ h) = f ▷ S ≫ rimPath h := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, rimPath, rimPath, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Paths paired with one parameter are mapped along the map at it. -/
theorem lift_const_pathPair (p : X ⊗ S ⟶ Y) (s : S _⦋0⦌) :
    lift (𝟙 _) (SSet.const s) ≫ pathPair p =
      (ihom (Δ[1] : SSet.{0})).map (lift (𝟙 X) (SSet.const s) ≫ p) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathPair, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq, ihom.ev_naturality]
  rfl

variable {R E B : SSet.{0}} (q : W ⟶ R) (r : R _⦋0⦌) (e : W ⊗ S ⟶ E) (p : R ⊗ S ⟶ B)
  (bd : E ⟶ B) (h : e ≫ bd = q ▷ S ≫ p) (s₀ : S _⦋0⦌)

/-- The end of the values of a point at one parameter. -/
theorem const_lift_const :
    (SSet.const r : Δ[0] ⟶ R) ≫ lift (𝟙 R) (SSet.const s₀) ≫ p =
      SSet.const ((boundaryFamily r p).app (op ⦋0⦌) s₀) := by
  have e : ∀ {X : SSet.{0}} (x : X _⦋0⦌), X.map (⦋0⦌.const ⦋0⦌ 0).op x = x := fun x ↦ by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rw [SSet.const_comp]
  refine congrArg SSet.const (congrArg (fun z : (R ⊗ S : SSet.{0}) _⦋0⦌ ↦ p.app _ z) ?_)
  exact Prod.ext (e r).symm (e s₀)

/-- **The evaluation at one parameter is the map of homotopy fibres** of the evaluations of the
two restrictions there. -/
theorem fixedEndEvaluation_eq_map :
    fixedEndEvaluation q r e p bd h s₀ =
      hoPullback.map (lift (𝟙 W) (SSet.const s₀) ≫ e) (𝟙 _) (lift (𝟙 R) (SSet.const s₀) ≫ p)
        (show q ≫ lift (𝟙 R) (SSet.const s₀) ≫ p = (lift (𝟙 W) (SSet.const s₀) ≫ e) ≫ bd by
          rw [Category.assoc, h, comp_lift_assoc, lift_whiskerRight_assoc, Category.comp_id,
            Category.id_comp, SSet.comp_const])
        ((const_lift_const r p s₀).trans (Category.id_comp _).symm) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [fixedEndEvaluation, hoPullback.mk_fst, hoPullback.map_fst, fibreFamily_fst,
      lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id,
      SSet.comp_const]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [fixedEndEvaluation, hoPullback.mk_path, hoPullback.map_path, fibreFamily,
      hoPullback.mk_path, lift_whiskerRight_assoc, Category.id_comp, ← lift_const_pathPair,
      comp_lift_assoc, Category.comp_id, SSet.comp_const]

end Paths

variable {S : SSet.{0}} (R : RimData S)

/-- **The rim has no critical point of the last time.** -/
theorem rim_mem_regularSub {d : Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((part (boundary 1 unitIndex)).toDiagram.obj d ⊗ (S ⊗ Δ[1])).obj L) :
    (regularSub (fieldStructure (frameType 2 2))).Mem ((R.rim d).app L z) := by
  change Slices.IsRegular (R.rimValue z.1.1 z.2.1 z.2.2).family
  by_cases hf : IsTopFace z.1.1
  · rw [R.rimValue_top hf, R.squareValue_top hf]
    exact ((regularFields.app d).app L (R.curveValue z.1.1 z.2.1)).2
  · rw [R.rimValue_not_top hf]
    intro p hp
    exact ((Rotation.total_emptyFamily _).subset hp).elim

/-- The rim among the bordisms without critical points of the last time. -/
def regularRim : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight (S ⊗ Δ[1]) ⟶
    (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  Sub.lift (pairingMap R.rim R.rim_natural) _ fun z ↦ rim_mem_regularSub R z

/-- It is the rim. -/
theorem regularRim_ι :
    regularRim R ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      pairingMap R.rim R.rim_natural :=
  Sub.lift_ι _ _ _

variable (s₀ : S _⦋0⦌)

/-- The paths of boundaries of the base square along the rim. -/
def regularRimPath : coherentNat (regularSub (fieldStructure (frameType 2 2))).toDiagram
      (Functor.uncurry.obj C) ⟶
    pathSpace (coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C)) :=
  lift (𝟙 _) (SSet.const s₀) ≫ rimPath (coherentNat.pair (regularRim R).app
    (fun _ _ f ↦ (regularRim R).naturality f) _)

/-- The ends of these paths are the restrictions to the ends of the rim. -/
theorem regularRimPath_ev (i : Fin 2) :
    regularRimPath R s₀ ≫ pathSpace.ev _ i = coherentNat.precomp
      (insertParam _ ((s₀, SSet.stdSimplex.obj₀Equiv.symm i) : (S ⊗ Δ[1] : SSet.{0}) _⦋0⦌) ≫
        regularRim R) (Functor.uncurry.obj C) := by
  rw [regularRimPath, Category.assoc, rimPath_ev]
  refine Eq.trans ?_ (lift_const_pair (regularRim R).app
    (fun _ _ f ↦ (regularRim R).naturality f) _ _ fun _ ↦ rfl)
  rw [← Category.assoc]
  congr 1

/-- The values of coloured curves on the boundary of the base square. -/
def baseBoundary : coherentNat (colouredFields Directions) (Functor.uncurry.obj C) ⟶
    coherentNat (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C) :=
  lift (𝟙 _) (SSet.const s₀) ≫ coherentNat.pair R.boundaryCurves R.boundaryCurves_natural _

variable (hs : insertParam (corep discIndex) s₀ ≫ Local.cellMap R.square = discCell)

include hs in
/-- The paths start at the boundary of the standard disc. -/
theorem regularRimPath_ev_zero :
    regularRimPath R s₀ ≫ pathSpace.ev _ 0 =
      coherentNat.precomp discBoundary (Functor.uncurry.obj C) := by
  rw [regularRimPath_ev]
  congr 1
  rw [← cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι, Category.assoc, regularRim_ι,
    discBoundary_ι, ← discCell, ← hs]
  ext d L z
  exact congrArg (fun ψ ↦ ψ.app L (z, S.map (L.unop.const ⦋0⦌ 0).op s₀)) (R.ι₀_rim d)

/-- The paths end at the values of coloured curves. -/
theorem regularRimPath_ev_one :
    regularRimPath R s₀ ≫ pathSpace.ev _ 1 =
      coherentNat.precomp regularFields (Functor.uncurry.obj C) ≫ baseBoundary R s₀ := by
  rw [regularRimPath_ev, baseBoundary,
    lift_const_pair R.boundaryCurves R.boundaryCurves_natural s₀
      (insertParam _ s₀ ≫ pairingMap R.boundaryCurves R.boundaryCurves_natural) fun _ ↦ rfl,
    ← coherentNat.precomp_comp]
  congr 1
  rw [← cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι, Category.assoc, regularRim_ι,
    Category.assoc, Category.assoc, regularFields_ι]
  ext d L z
  exact congrArg (fun ψ ↦ ψ.app L (z, S.map (L.unop.const ⦋0⦌ 0).op s₀)) (R.ι₁_rim d)

include hs in
/-- The rim evaluation at the base square is the moved value on the standard disc. -/
theorem lift_const_rimEvaluation :
    lift (𝟙 _) (SSet.const s₀) ≫ rimEvaluation C R.square (part (boundary 1 unitIndex)).ι
        R.boundaryCurves R.boundaryCurves_natural R.rim R.rim_natural R.ι₀_rim R.ι₁_rim =
      discValue (baseBoundary R s₀) (regularRimPath R s₀) (regularRimPath_ev_zero R s₀ hs)
        (regularRimPath_ev_one R s₀) := by
  rw [rimEvaluation, rimCell, discValue, movedEnd]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.mk_fst, hoPullback.mk_fst, cellEvaluation]
    refine lift_const_pair _ _ _ _ fun d ↦ ?_
    rw [← hs]
    rfl
  · rw [Category.assoc, hoPullback.mk_snd, hoPullback.mk_snd, lift_whiskerRight_assoc,
      Category.id_comp, reassoc_of% precomp_regular_regularFields C, baseBoundary,
      comp_lift_assoc, Category.comp_id, SSet.comp_const]
  · rw [Category.assoc, hoPullback.mk_path, hoPullback.mk_path, regularRimPath,
      comp_lift_assoc, Category.comp_id, SSet.comp_const,
      ← precomp_pair (regularRim R).app (fun _ _ f ↦ (regularRim R).naturality f)
        (regularSub (fieldStructure (frameType 2 2))).ι R.rim R.rim_natural
        (fun d ↦ congrArg (fun ψ ↦ ψ.app d) (regularRim_ι R)),
      rimPath_precomp, lift_whiskerRight_assoc, Category.id_comp]

include hs in
/-- **The fibre over a theory without colours, evaluated at the standard disc with moving
boundary, has homotopy fibres which are empty or contractible.** -/
theorem liftsFrom_baseEvaluation (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (u : (coherentNat (Slices.forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) :
    LiftsFrom (hoPullback.snd (baseEvaluation C R.square (part (boundary 1 unitIndex)).ι
      R.boundaryCurves R.boundaryCurves_natural R.rim R.rim_natural R.ι₀_rim R.ι₁_rim u s₀)
      (𝟙 _)) 1 := by
  rw [baseEvaluation, fixedEndEvaluation_eq_map]
  suffices H : ∀ (e' : _ ⟶ _) (_ : discValue (baseBoundary R s₀) (regularRimPath R s₀)
      (regularRimPath_ev_zero R s₀ hs) (regularRimPath_ev_one R s₀) = e') (r' : Δ[0] ⟶ _)
      (_ : SSet.const ((forgetColourTheory C).app (op ⦋0⦌) u) ≫ baseBoundary R s₀ = r')
      (w : restrictFields C ≫ baseBoundary R s₀ = e' ≫ hoPullback.snd _ (𝟙 _)) (w' : _ = 𝟙 _ ≫ r'),
      LiftsFrom (hoPullback.snd (hoPullback.map (f := restrictFields C) (g' := r') e'
        (𝟙 _) (baseBoundary R s₀) w w') (𝟙 _)) 1 from
    H _ (lift_const_rimEvaluation R s₀ hs).symm _ (const_lift_const _ _ _) _ _
  rintro _ rfl _ rfl w w'
  have := kanComplex_stdSimplex_zero.{0}
  exact liftsFrom_discFibre _ _ _ _ hC hD _

/-- **The fibre evaluated on the standard disc with its circle** has homotopy fibres which are
empty or contractible, so it detects homotopies. -/
theorem liftsFrom_discFibreEvaluation (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (u : (coherentNat (Slices.forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) :
    LiftsFrom (hoPullback.snd (discFibreEvaluation C u) (𝟙 _)) 1 :=
  liftsFrom_baseEvaluation discRim standardDiscVertex rfl hC hD u

end FusionFieldTheory.RotationSphere
