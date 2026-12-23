import Canon.HigherFusion.Ribbon.Proofs.EnlargementSections
import Canon.HigherFusion.Ribbon.Proofs.MonochromeExists
import Canon.HigherFusion.Ribbon.Proofs.TurnApp
import Canon.HigherFusion.Ribbon.Proofs.TurnCandidateTwisted
import Canon.HigherFusion.Ribbon.Proofs.TurnSplitStep

/-!
# Turns at cells with one height over a point

A framed section whose value at a picture shows one object in all gaps agrees with a twisted one
there, so it has a turn.  In the enlargement by finite families every grid is the lower height of a
split step into such a grid, so turns descend to it, and faithfulness brings them back.

## Main results

* `HigherFusion.exists_isTurn_monochrome`: turns at monochrome values.
* `HigherFusion.exists_isTurn`: turns at all values in a ribbon category.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {e : BoxCell}

/-- Turns are carried back along morphisms of sections. -/
theorem IsTurn.exists_of_hom {φ ψ : PseudoSection (framedSet X) (cellGroupoids E)} (β : φ ⟶ ψ)
    {x : (framedSet X).obj (op e)} {T : ψ.obj x ⟶ ψ.obj ((turnShift X).app (op e) x)}
    (h : IsTurn θ ψ x T) : ∃ T', IsTurn θ φ x T' := by
  have hiso : ∀ (d : BoxCell) (z : (framedSet X).obj (op d)),
      IsIso (PseudoSection.Hom.app β z) := fun d z =>
    @IsGroupoid.all_isIso _ _ (cellGroupoids.isGroupoid E (op d)) _ _ _
  have := hiso e ((turnShift X).app (op e) x)
  refine ⟨PseudoSection.Hom.app β x ≫ T ≫
    inv (PseudoSection.Hom.app β ((turnShift X).app (op e) x)),
      isTurn_of_turnsAlong fun c hc u => ?_⟩
  have := hiso c ((turnShift X).app (op c) ((framedSet X).map u.op x))
  refine (cancel_mono (PseudoSection.Hom.app β
    ((turnShift X).app (op c) ((framedSet X).map u.op x)))).1 ?_
  rw [turnCandidate_naturality, PseudoSection.pullShift_naturality (α := turnShift X) β u.op x
    (T' := T) (by simp)]
  exact congrArg (_ ≫ ·) (h.turnsAlong hc u)

/-- Conjugates of equal morphisms are equal. -/
theorem Conjugate.eq_iff {C : Type*} [Category C] {x y x' y' : C} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : Conjugate f f') (hg : Conjugate g g') : f = g ↔ f' = g' :=
  ⟨fun h => (hf.symm.trans ((Conjugate.of_eq h).trans hg)).eq,
    fun h => (hf.trans ((Conjugate.of_eq h).trans hg.symm)).eq⟩

/-- The images of a shifted element. -/
theorem framedMap_turnShift {Y : FramedPictureCell} (g : Y ⟶ X) (y : (framedSet Y).obj (op e)) :
    (framedMap g).app (op e) ((turnShift Y).app (op e) y) =
      (turnShift X).app (op e) ((framedMap g).app (op e) y) :=
  ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))

/-- The images of a restricted element. -/
theorem framedMap_naturality {Y : FramedPictureCell} (g : Y ⟶ X) {c : BoxCell} (u : c ⟶ e)
    (y : (framedSet Y).obj (op e)) :
    (framedMap g).app (op c) ((framedSet Y).map u.op y) =
      (framedSet X).map u.op ((framedMap g).app (op e) y) :=
  ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))

/-- In a restriction along a framed picture the candidates are reached as at the images. -/
theorem turnsAlong_precomp_iff {Y : FramedPictureCell} (g : Y ⟶ X)
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) {c : BoxCell} (hc : HasOneGap c)
    (u : c ⟶ e) (y : (framedSet Y).obj (op e))
    {T' : ((PseudoSection.precomp (framedMap g)).obj σ).obj y ⟶
      ((PseudoSection.precomp (framedMap g)).obj σ).obj ((turnShift Y).app (op e) y)}
    {T : σ.obj ((framedMap g).app (op e) y) ⟶
      σ.obj ((turnShift X).app (op e) ((framedMap g).app (op e) y))} (hT : Conjugate T' T) :
    TurnsAlong θ ((PseudoSection.precomp (framedMap g)).obj σ) hc u y T' ↔
      TurnsAlong θ σ hc u ((framedMap g).app (op e) y) T :=
  Conjugate.eq_iff
    (σ.pullShift_precomp (turnShift X) (framedMap g) (turnShift Y) u.op y
      (framedMap_turnShift g y) hT)
    ((turnCandidate_precomp g hc _).trans (turnCandidate_congr hc (framedMap_naturality g u y)))

/-- Turns of a restriction along a framed picture are those at the images. -/
theorem IsTurn.exists_map {Y : FramedPictureCell} (g : Y ⟶ X)
    {σ : PseudoSection (framedSet X) (cellGroupoids E)} {y : (framedSet Y).obj (op e)}
    {x : (framedSet X).obj (op e)} (hx : (framedMap g).app (op e) y = x)
    {T : ((PseudoSection.precomp (framedMap g)).obj σ).obj y ⟶
      ((PseudoSection.precomp (framedMap g)).obj σ).obj ((turnShift Y).app (op e) y)}
    (h : IsTurn θ ((PseudoSection.precomp (framedMap g)).obj σ) y T) :
    ∃ T', IsTurn θ σ x T' := by
  subst hx
  exact ⟨T ≫ eqToHom (congrArg σ.obj (framedMap_turnShift g y)), isTurn_of_turnsAlong fun c hc u =>
    (turnsAlong_precomp_iff g σ _ u y (Conjugate.comp_eqToHom _ _).symm).1 (h.turnsAlong hc u)⟩

/-- Conversely turns at images are turns of the restriction. -/
theorem IsTurn.exists_precomp {Y : FramedPictureCell} (g : Y ⟶ X)
    {σ : PseudoSection (framedSet X) (cellGroupoids E)} {y : (framedSet Y).obj (op e)}
    {x : (framedSet X).obj (op e)} (hx : (framedMap g).app (op e) y = x)
    {T : σ.obj x ⟶ σ.obj ((turnShift X).app (op e) x)} (h : IsTurn θ σ x T) :
    ∃ T', IsTurn θ ((PseudoSection.precomp (framedMap g)).obj σ) y T' := by
  subst hx
  exact ⟨T ≫ eqToHom (congrArg σ.obj (framedMap_turnShift g y).symm),
    isTurn_of_turnsAlong fun c hc u =>
      (turnsAlong_precomp_iff g σ _ u y (Conjugate.comp_eqToHom _ _)).2 (h.turnsAlong hc u)⟩

/-- **Values with one object in all gaps have turns.** -/
theorem exists_isTurn_monochrome [RigidCategory E] (hθ : TensorCat.IsRibbon θ)
    (hl : e.cell.len 2 = 0) (hc : HasCalculusAt (gridDelooping E) e)
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) (x : (framedSet X).obj (op e)) (z : E)
    (hz : ∀ r s t, Nonempty ((gridDiagram.gap (k := op (BoxCell.toIndex.obj e)) r s t).obj
      (σ.obj x) ≅ z)) :
    ∃ T, IsTurn θ σ x T := by
  obtain ⟨ψ, hψ⟩ := exists_monochrome hθ hl z
  obtain ⟨f, -⟩ := gridDiagram.existsUnique_hom_gap (k := op (BoxCell.toIndex.obj e))
    (x := (TwistedSection.value θ (J := e) (𝟙 _)).obj ψ) (y := σ.obj x)
    (fun r s t => (hψ r s t).some ≪≫ (hz r s t).some.symm) fun r s t => (Fin.cast hl t).elim0
  have := isEquivalence_eval_of_hasCalculusAt hc
  have hx : (framedMap x.down.unop).app (op e) (identityElement e) = x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp x.down.unop))
  let β : (framedShift (BoxCell.toFramed.obj e)).obj ψ.obj ⟶
      (PseudoSection.precomp (framedMap x.down.unop)).obj σ :=
    (PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj e)) (K := cellGroupoids E)
      (d := op e) (identityElement e)).preimage (f ≫ eqToHom (congrArg σ.obj hx.symm))
  obtain ⟨T, hT⟩ := IsTurn.exists_of_hom (inv β)
    (ψ.property.isTurn_transportHom (identityElement e))
  exact hT.exists_map x.down.unop hx

variable [RigidCategory E]

/-- In the enlargement every grid of the category has a turn. -/
theorem exists_isTurn_enlargement (hθ : TensorCat.IsRibbon θ) (hd : e.cell.dim = 0)
    (hl : e.cell.len 2 = 0)
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) (x : (framedSet X).obj (op e)) :
    ∃ T, IsTurn (E := Enlargement E) (Enlargement.twist θ)
      ((PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op
        (gridDiagramMap (Enlargement.incl E)))).obj σ) x T := by
  obtain ⟨B, hB⟩ := BoxCell.exists_forall_lt (e := e) hd
  obtain ⟨z, A, ⟨h₀⟩, hz, hmono⟩ := gridDiagram.exists_monochrome (C := E)
    (op (BoxCell.toIndex.obj (e.withUpper B hB))) ((σ.obj x).of.obj 0)
  have := Enlargement.isEquivalence_eval E (e.withUpper B hB)
  have := Enlargement.isEquivalence_eval E e
  let ev := PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj (e.withUpper B hB)))
    (K := cellGroupoids (Enlargement E)) (d := op (e.withUpper B hB))
    (identityElement (e.withUpper B hB))
  let τ := ev.objPreimage A
  let x₂ := identityElement (e.withUpper B hB)
  let i : τ.obj x₂ ≅ A := ev.objObjPreimageIso A
  -- the turn at the upper height
  let x₁ := (framedSet (BoxCell.toFramed.obj (e.withUpper B hB))).map (e.upperOperator B hB).op x₂
  let L₁ : _ ≅ τ.obj x₁ := τ.iso (e.upperOperator B hB).op x₂
  obtain ⟨T₁, hT₁⟩ := exists_isTurn_monochrome (E := Enlargement E)
    (Enlargement.isRibbon_twist hθ) (e := e.upper B) rfl (Enlargement.hasCalculusAt E _) τ x₁ z
    fun r s t => by
      obtain rfl : t = 0 := BoxCell.eq_zero_of_len (e := e.upper B) rfl t
      exact ⟨(gridDiagram.gap (k := op (BoxCell.toIndex.obj (e.upper B))) r s 0).mapIso L₁.symm ≪≫
        (gridDiagram.gap (k := op (BoxCell.toIndex.obj (e.withUpper B hB))) r s 1).mapIso i ≪≫
          (hz r s (0 : Fin 1)).some⟩
  -- it descends to the lower height
  have hup := hT₁
  rw [hT₁.eq_turnApp,
    ← pullShift_turnApp (Enlargement.twist θ) τ
      (keepsSquares_of_index (BoxCell.index_upperOperator hB)) x₂] at hup
  have hlow := isTurn_lower_of_upper hB hl x₂ _ (gridDiagram.isSplitMono_of_hom i.inv hmono) hup
  let u := BoxCell.toFramed.map (e.lowerOperator B hB hl)
  have hu : (framedMap u).app (op e) (identityElement e) =
      (framedSet (BoxCell.toFramed.obj (e.withUpper B hB))).map (e.lowerOperator B hB hl).op x₂ :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.id_comp u).trans (Category.comp_id u).symm))
  obtain ⟨T₀, hT₀⟩ := hlow.exists_precomp u hu
  -- and the value there is the grid
  let σ' := (PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op
    (gridDiagramMap (Enlargement.incl E)))).obj σ
  have hx : (framedMap x.down.unop).app (op e) (identityElement e) = x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp x.down.unop))
  obtain ⟨g⟩ := gridDiagram.nonempty_hom_of_iso (k := op (BoxCell.toIndex.obj e))
    (x := σ'.obj x)
    (y := ((cellGroupoids (Enlargement E)).map (e.lowerOperator B hB hl).op).toFunctor.obj A) hl
    (h₀.symm ≪≫ eqToIso rfl)
  let β : (PseudoSection.precomp (framedMap x.down.unop)).obj σ' ⟶
      (PseudoSection.precomp (framedMap u)).obj τ :=
    (PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj e))
      (K := cellGroupoids (Enlargement E)) (d := op e) (identityElement e)).preimage
        (eqToHom (congrArg σ'.obj hx) ≫ g ≫
          ((cellGroupoids (Enlargement E)).map (e.lowerOperator B hB hl).op).toFunctor.map i.inv ≫
            (τ.iso (e.lowerOperator B hB hl).op x₂).hom ≫ eqToHom (congrArg τ.obj hu.symm))
  obtain ⟨T, hT⟩ := hT₀.exists_of_hom β
  exact hT.exists_map x.down.unop hx

/-- **Every element of a cell with one height over a point has a turn.** -/
theorem exists_isTurn (hθ : TensorCat.IsRibbon θ) (hd : e.cell.dim = 0) (hl : e.cell.len 2 = 0)
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) (x : (framedSet X).obj (op e)) :
    ∃ T, IsTurn θ σ x T := by
  obtain ⟨T, hT⟩ := exists_isTurn_enlargement hθ hd hl σ x
  let η := Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap (Enlargement.incl E))
  have key : ∀ {c : BoxCell} (hc : HasOneGap c) (u : c ⟶ e),
      TurnsAlong θ σ hc u x (turnApp θ σ x) ↔
        TurnsAlong (E := Enlargement E) (Enlargement.twist θ) ((PseudoSection.postcomp η).obj σ)
          hc u x ((η.app (op e)).toFunctor.map (turnApp θ σ x)) := fun {c} hc u => by
    have hp := σ.pullShift_postcomp (turnShift X) η u.op x (turnApp θ σ x)
    have hk := (turnCandidate_postcomp (σ := σ) (Enlargement.incl E)
      (Enlargement.incl_map_twist hθ) hc ((framedSet X).map u.op x)).eq
    refine ⟨fun h => hp.trans ((congrArg (η.app (op c)).toFunctor.map h).trans hk.symm),
      fun h => ?_⟩
    exact ((gridDiagramMap (Enlargement.incl E)).app
      (op (BoxCell.toIndex.obj c))).toFunctor.map_injective (hp.symm.trans (h.trans hk))
  have he : (η.app (op e)).toFunctor.map (turnApp θ σ x) = T :=
    (eq_turnApp fun r s t =>
      (key _ _).1 (turnsAlong_turnApp θ σ _ (keepsSquares_squarePartOperator e r s t) x)).trans
        hT.eq_turnApp.symm
  exact ⟨turnApp θ σ x, isTurn_of_turnsAlong fun c hc u =>
    (key _ u).2 (he ▸ hT.turnsAlong hc u)⟩

end HigherFusion

end
