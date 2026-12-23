import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismLow.Powers.Proofs.Cell
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismProgram.Retract.Proofs.Formal.Rows
import Canon.CobordismProgram.UnitSourceArrows
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Arrows with source at the unit as maps out of the arrow with collapsed source

The arrow with collapsed source is the pushout of the source and of the unit, so the maps out of
it into a replacement are the homotopy fibre product of the two maps of levels.  Evaluation of
coherent transformations at a fork is natural in both diagrams, and on strict maps its paths are
constant; so evaluation at a 1-morphism with source at the unit is restriction along the map it
gives out of the arrow with collapsed source.

## Main definitions

* `CobordismProgram.Retract.forkEval`: evaluation at two arrows with a common end.
* `CobordismProgram.Retract.unitSourceDesc f p h`: the map out of the arrow with collapsed source.

## Main results

* `CobordismProgram.Retract.isWeakEquivalence_unitSourceEval`: if restriction along that map is a
  weak equivalence, so is the evaluation.
* `CobordismProgram.Retract.isWeakEquivalence_ofFiber`: the comparison with the fibre over any
  unit object is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local HomotopicalAlgebra
open CartesianMonoidalCategory (lift snd)
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Retract

section Fork

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{0}} {d d' d₀ d₁ d₂ : D}

/-- Restriction of coherent transformations moves the vertex of an edge. -/
theorem precomp_evalEdge (α : F' ⟶ F) (a : d ⟶ d') (x : (F'.obj d) _⦋0⦌) :
    coherentNat.precomp α G ≫ evalEdge a x = evalEdge a ((α.app d).app _ x) := by
  rw [evalEdge, evalEdge, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext l ⟨t, φ⟩
  exact congrArg (fun z => ((φ.1 1 (ComposableArrows.mk₁ a)).app l)
      (z, t, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
    (NatTrans.naturality_apply (α.app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- Composition of coherent transformations maps the paths of an edge. -/
theorem postcomp_evalEdge (β : G ⟶ G') (a : d ⟶ d') (x : (F.obj d) _⦋0⦌) :
    coherentNat.postcomp F β ≫ evalEdge a x =
      evalEdge a x ≫ (ihom Δ[1]).map (β.app d') := by
  rw [evalEdge, evalEdge, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry ?_
  ext l ⟨t, φ⟩
  rfl

variable {a : G.obj d₁ ⟶ G.obj d₀} {b : G.obj d₂ ⟶ G.obj d₀}

/-- Evaluation of coherent transformations at two arrows with a common end and a vertex over
each with one image: the values at the three indices and the two paths. -/
def forkEval (s : d₁ ⟶ d₀) (u : d₂ ⟶ d₀) (x : (F.obj d₁) _⦋0⦌) (y : (F.obj d₂) _⦋0⦌)
    (h : (F.map s).app _ x = (F.map u).app _ y) (ha : G.map s = a) (hb : G.map u = b) :
    coherentNat F G ⟶ hoPullback a (hoPullback.snd b (𝟙 _)) :=
  hoPullback.mk (coherentNat.evalAt d₁ x)
    (hoPullback.mk (coherentNat.evalAt d₂ y) (coherentNat.evalAt d₀ ((F.map s).app _ x))
      (evalEdge u y) ((congrArg (_ ≫ ·) hb.symm).trans (evalEdge_ev_zero u y).symm)
      ((Category.comp_id _).trans
        ((congrArg (coherentNat.evalAt d₀) h).trans (evalEdge_ev_one u y).symm)))
    (evalEdge s x) ((congrArg (_ ≫ ·) ha.symm).trans (evalEdge_ev_zero s x).symm)
    ((hoPullback.mk_snd _ _ _ _ _).trans (evalEdge_ev_one s x).symm)

/-- Restriction moves the vertices of a fork. -/
theorem precomp_forkEval (α : F' ⟶ F) (s : d₁ ⟶ d₀) (u : d₂ ⟶ d₀) (x : (F'.obj d₁) _⦋0⦌)
    (y : (F'.obj d₂) _⦋0⦌) (h : (F'.map s).app _ x = (F'.map u).app _ y) (ha : G.map s = a)
    (hb : G.map u = b)
    (h' : (F.map s).app _ ((α.app d₁).app _ x) = (F.map u).app _ ((α.app d₂).app _ y)) :
    coherentNat.precomp α G ≫ forkEval s u x y h ha hb = forkEval s u _ _ h' ha hb := by
  have hx : (α.app d₀).app _ ((F'.map s).app _ x) = (F.map s).app _ ((α.app d₁).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality s) _) x
  simp only [forkEval, hoPullback.comp_mk, precomp_evalEdge, coherentNat.precomp_evalAt, hx]

/-- Composition with a map of the targets of a fork maps the fibre product. -/
theorem postcomp_forkEval (β : G ⟶ G') (s : d₁ ⟶ d₀) (u : d₂ ⟶ d₀) (x : (F.obj d₁) _⦋0⦌)
    (y : (F.obj d₂) _⦋0⦌) (h : (F.map s).app _ x = (F.map u).app _ y) (ha : G.map s = a)
    (hb : G.map u = b) :
    coherentNat.postcomp F β ≫ forkEval (G := G') s u x y h rfl rfl =
      forkEval s u x y h ha hb ≫ hoPullback.map (β.app d₁)
        (hoPullback.map (β.app d₂) (β.app d₀) (β.app d₀) (hb ▸ β.naturality u)
          (by rw [Category.id_comp, Category.comp_id]))
        (β.app d₀) (ha ▸ β.naturality s) (hoPullback.map_snd _ _ _ _ _).symm := by
  apply hoPullback.hom_ext
  · simp [forkEval, coherentNat.postcomp_evalAt]
  · simp only [forkEval, Category.assoc, hoPullback.mk_snd, hoPullback.map_snd,
      hoPullback.mk_snd_assoc]
    apply hoPullback.hom_ext <;>
      simp [coherentNat.postcomp_evalAt, postcomp_evalEdge]
  · simp [forkEval, postcomp_evalEdge]

/-- Evaluation at a fork is a weak equivalence if it is one into an equivalent target. -/
theorem isWeakEquivalence_forkEval_of_postcomp {β : G ⟶ G'}
    (hβ : ∀ d, HigherCat.IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) (s : d₁ ⟶ d₀) (u : d₂ ⟶ d₀) (x : (F.obj d₁) _⦋0⦌)
    (y : (F.obj d₂) _⦋0⦌) (h : (F.map s).app _ x = (F.map u).app _ y) (ha : G.map s = a)
    (hb : G.map u = b)
    (hw : HigherCat.IsWeakEquivalence (forkEval (G := G') s u x y h rfl rfl)) :
    HigherCat.IsWeakEquivalence (forkEval s u x y h ha hb) := by
  have := hG d₀; have := hG d₁; have := hG d₂
  have := hG' d₀; have := hG' d₁; have := hG' d₂
  have := kanComplex_hoPullback b (𝟙 (G.obj d₀))
  have := kanComplex_hoPullback (G'.map u) (𝟙 (G'.obj d₀))
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hβ d₁)
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hβ d₂) (hβ d₀) (hβ d₀)
        (hb ▸ β.naturality u) (by rw [Category.id_comp, Category.comp_id]))
      (hβ d₀) (ha ▸ β.naturality s) (hoPullback.map_snd _ _ _ _ _).symm) ?_
  rw [← postcomp_forkEval β]
  exact (Bridge.isWeakEquivalence_postcomp F hβ hG hG').comp hw

end Fork

section Strict

/-- The generic vertex of a corepresented diagram. -/
abbrev idPoint {N : ℕ} (d : Local.Index N) : ((corep d).obj d) _⦋0⦌ := 𝟙 d

variable {N : ℕ} {F F' Z : Diagram N} {d d' d₀ d₁ d₂ : Local.Index N}

/-- Restriction moves the vertex of an evaluation of maps. -/
theorem precomp_mapEval (r : F' ⟶ F) (x : (F'.obj d) _⦋0⦌) :
    Canon.mapSpace.precomp r Z ≫ Powers.mapEval F' Z d x =
      Powers.mapEval F Z d ((r.app d).app _ x) := by
  ext l φ
  exact congrArg (fun z => (φ.app d).app l (z, Canon.mapSpace.idSimplex l))
    (NatTrans.naturality_apply (r.app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- Evaluation of maps is natural in the index. -/
theorem mapEval_comp_map (a : d ⟶ d') (x : (F.obj d) _⦋0⦌) :
    Powers.mapEval F Z d x ≫ Z.map a = Powers.mapEval F Z d' ((F.map a).app _ x) := by
  ext l φ
  let φ' : F ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z := φ
  let z : ((F ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).obj d).obj l :=
    (((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x, Canon.mapSpace.idSimplex l) :
      (F.obj d).obj l × (SSet.stdSimplex.obj l.unop).obj l)
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (φ'.naturality a) l) z).symm ?_
  exact congrArg (fun z => (φ.app d').app l (z, Canon.mapSpace.idSimplex l))
    (NatTrans.naturality_apply (F.map a) (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- On strict maps the paths of an edge are constant. -/
theorem toCoherentNat_evalEdge (a : d ⟶ d') (x : (F.obj d) _⦋0⦌) :
    Powers.toCoherentNat F Z ≫ evalEdge a x =
      Powers.mapEval F Z d x ≫ Z.map a ≫ pathSpace.const (Z.obj d') := by
  rw [evalEdge, pathSpace.const, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext l ⟨t, φ⟩
  have key : ∀ (y : (Z.obj d).obj l) (a' : d ⟶ d'), a' = a →
      (Z.map a').app l ((SSet.yonedaEquiv.symm y).app l (Canon.mapSpace.idSimplex l)) =
        (Z.map a).app l y := by
    intro y a' ha
    rw [ha]
    exact congrArg ((Z.map a).app l) (SSet.yonedaEquiv.apply_symm_apply y)
  refine Eq.trans ?_ (key _
    (show d ⟶ d' from
      𝟙 d ≫ (ComposableArrows.mk₁ a).map (homOfLE (Fin.zero_le (1 : Fin 2))))
    (Category.id_comp _))
  rfl

/-- On strict maps a fork is the square of the values. -/
theorem toCoherentNat_forkEval (s : d₁ ⟶ d₀) (u : d₂ ⟶ d₀) (x : (F.obj d₁) _⦋0⦌)
    (y : (F.obj d₂) _⦋0⦌) (h : (F.map s).app _ x = (F.map u).app _ y)
    (w : Powers.mapEval F Z d₁ x ≫ Z.map s = Powers.mapEval F Z d₂ y ≫ Z.map u) :
    Powers.toCoherentNat F Z ≫ forkEval s u x y h rfl rfl =
      hoPullback.lift w ≫ hoPullback.map (𝟙 _)
        (hoPullback.lift (a := 𝟙 _) (b := Z.map u) (f := Z.map u) (g := 𝟙 _)
          (by rw [Category.id_comp, Category.comp_id])) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        ((Category.comp_id _).trans (hoPullback.lift_snd _).symm) := by
  apply hoPullback.hom_ext
  · simp [forkEval, Powers.toCoherentNat_comp_evalAt]
  · simp only [forkEval, Category.assoc, hoPullback.mk_snd, hoPullback.map_snd,
      hoPullback.lift_snd_assoc]
    apply hoPullback.hom_ext
    · simp [Powers.toCoherentNat_comp_evalAt]
    · simp [Powers.toCoherentNat_comp_evalAt, ← w, mapEval_comp_map]
    · simp [toCoherentNat_evalEdge]
  · simp [forkEval, toCoherentNat_evalEdge]

/-- The image of the identity under a map out of a corepresented diagram, restricted. -/
theorem map_app_id {P : Diagram N} (a : d ⟶ d') (c : corep d ⟶ P) :
    (P.map a).app (op ⦋0⦌) ((c.app d).app _ (idPoint d)) =
      ((corepMap a ≫ c).app d').app _ (idPoint d') :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality a) _) (idPoint d)).symm.trans
    (congrArg (fun z => (c.app d').app (op ⦋0⦌) z) ((Category.id_comp a).trans
      (Category.comp_id a).symm))

end Strict

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- The arrow with collapsed source is the pushout of the source and of the unit. -/
theorem isPushout_pointedArrow (n : ℕ) :
    IsPushout (corepMap (sourceArrow n)) (corepMap (unitArrow n))
      (pushout.inl (rowMap n 1 sourceEnd) (toPoint (row n 1 ⦋0⦌)))
      (pushout.inr (rowMap n 1 sourceEnd) (toPoint (row n 1 ⦋0⦌))) := by
  have hk : (consFunctor n).obj (⦋0⦌, zeroIndex n) = zeroIndex (n + 1) :=
    funext fun i => i.cases rfl fun _ => rfl
  let e := eqToIso (congrArg (fun k => corep (Index.mk 1 k)) hk)
  have key : ∀ (k : Fin (n + 1) → SimplexCategory) (hk : k = zeroIndex (n + 1))
      (g : k ⟶ arrowIndex n), (∀ i x, (g i).toOrderHom x = 0) →
      corepMap (vertexIndex 1 g) =
        eqToHom (congrArg (fun k => corep (Index.mk 1 k)) hk) ≫ corepMap (sourceArrow n) := by
    rintro _ rfl g hg
    rw [eqToHom_refl, Category.id_comp]
    refine congrArg (fun f => corepMap (vertexIndex 1 f)) (funext fun i => ?_)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => hg i x))
  refine (IsPushout.of_hasPushout (rowMap n 1 sourceEnd) (toPoint _)).of_iso e (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine (Category.comp_id _).trans (key _ hk
      ((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map sourceEnd))
      fun i x => ?_)
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact Subsingleton.elim (α := Fin 1) _ _
  · exact point_hom_ext _ _
  · simp
  · simp

/-- The map out of the arrow with collapsed source given by a 1-morphism `f` whose source is the
image of `p`. -/
def unitSourceDesc (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    pointedArrow n ⟶ Functor.uncurry.obj A :=
  (isPushout_pointedArrow n).desc
    (Slices.elementMap (F := Functor.uncurry.obj A) (d := Index.mk 1 (arrowIndex n)) f)
    (Slices.elementMap (F := Functor.uncurry.obj A) (d := pointIndex (n + 1)) p) (by
      rw [Slices.corepMap_elementMap, Slices.corepMap_elementMap, uncurry_map_sourceArrow,
        uncurry_map_unitArrow]
      exact congrArg _ h)

/-- The arrow of the arrow with collapsed source. -/
abbrev arrowCell (n : ℕ) : ((pointedArrow n).obj (Index.mk 1 (arrowIndex n))) _⦋0⦌ :=
  ((pushout.inl (rowMap n 1 sourceEnd) (toPoint _)).app (Index.mk 1 (arrowIndex n))).app _
    (idPoint (Index.mk 1 (arrowIndex n)))

/-- The point of the arrow with collapsed source. -/
abbrev baseCell (n : ℕ) : ((pointedArrow n).obj (pointIndex (n + 1))) _⦋0⦌ :=
  ((pushout.inr (rowMap n 1 sourceEnd) (toPoint _)).app (pointIndex (n + 1))).app _
    (idPoint (pointIndex (n + 1)))

/-- The source of the arrow with collapsed source is the image of its point. -/
theorem map_arrowCell (n : ℕ) :
    ((pointedArrow n).map (sourceArrow n)).app (op ⦋0⦌) (arrowCell n) =
      ((pointedArrow n).map (unitArrow n)).app _ (baseCell n) :=
  (map_app_id (sourceArrow n) _).trans
    ((congrArg (fun c => (c.app _).app (op ⦋0⦌) (idPoint _)) (isPushout_pointedArrow n).w).trans
      (map_app_id (unitArrow n) _).symm)

/-- Evaluation of maps out of the arrow with collapsed source at its two cells is a weak
equivalence onto the fork of levels of a replacement. -/
theorem isWeakEquivalence_forkEval_pointedArrow (hC : IsTarget C) :
    Canon.IsWeakEquivalence (Powers.toCoherentNat (pointedArrow n) (model C) ≫
      forkEval (sourceArrow n) (unitArrow n) _ _ (map_arrowCell n) rfl rfl) := by
  let Z := model C
  let s := sourceArrow n
  let u := unitArrow n
  have hK := (isInjectivelyFibrant_model hC).kanComplex_obj
  have := hK (Index.mk 1 (arrowIndex n))
  have := hK (Index.mk 1 (zeroIndex (n + 1)))
  have := hK (pointIndex (n + 1))
  have : Mono (corepMap s) :=
    mono_of_mono_fac (show corepMap s ≫ corepMap (vertexIndex 1 (toZero (arrowIndex n))) = 𝟙 _ by
      rw [corepMap_comp]
      exact (congrArg corepMap (show vertexIndex 1 (toZero (arrowIndex n)) ≫ s = 𝟙 _ from
        Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))).trans
          (NatTrans.ext (funext fun d => by ext l f; exact Category.id_comp f)))
  have : Fibration (Z.map s) := ⟨((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk
    (evalModel C _) (evalModel C _) (precomp_evalModel s).symm)).1
      (fibration_precomp_model (corepMap s) hC).mem⟩
  have pb : IsPullback (Powers.mapEval _ Z _ (arrowCell n)) (Powers.mapEval _ Z _ (baseCell n))
      (Z.map s) (Z.map u) := by
    refine (Canon.mapSpace.isPullback_precomp (isPushout_pointedArrow n) Z).of_iso (Iso.refl _)
      (evalModel C _) (evalModel C _) (evalModel C _) ?_ ?_
      (precomp_evalModel s) (precomp_evalModel u)
    · rw [Iso.refl_hom, Category.id_comp, arrowCell, ← precomp_mapEval]
      rfl
    · rw [Iso.refl_hom, Category.id_comp, baseCell, ← precomp_mapEval]
      rfl
  have hl : Canon.IsWeakEquivalence (hoPullback.lift pb.w) := by
    have := Bridge.isIso_fibreProductComparison (Z.map s) (Z.map u)
    rw [← Bridge.lift_fibreProductComparison _ _ pb.w]
    exact (Canon.isWeakEquivalence_pullback_lift _ _ pb).comp
      (Canon.IsWeakEquivalence.of_isIso _)
  have := kanComplex_hoPullback (Z.map u) (𝟙 (Z.obj (Index.mk 1 (zeroIndex (n + 1)))))
  rw [toCoherentNat_forkEval s u _ _ _ pb.w]
  exact hl.comp ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_hoPullback_lift_id _) (isWeakEquivalence_id _) _ _))

/-- **Evaluation at a 1-morphism with source at the unit is restriction along its map out of the
arrow with collapsed source.** If the latter is a weak equivalence, so is the former. -/
theorem isWeakEquivalence_unitSourceEval (hC : IsTarget C)
    (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p)
    (hr : IsEquivFor C (unitSourceDesc f p h)) :
    HigherCat.IsWeakEquivalence (unitSourceEval C f p h) := by
  let X := Functor.uncurry.obj A
  let G := Functor.uncurry.obj C
  let Z := model C
  let s := sourceArrow n
  let u := unitArrow n
  let r := unitSourceDesc f p h
  let x := arrowCell n
  let y := baseCell n
  have hxy := map_arrowCell n
  have hr₁ : (r.app _).app _ x = f := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((isPushout_pointedArrow n).inl_desc _ _ _) _) (op ⦋0⦌)) _).trans ?_
    exact Slices.elementMap_app_id _
  have hr₂ : (r.app _).app _ y = p := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((isPushout_pointedArrow n).inr_desc _ _ _) _) (op ⦋0⦌)) _).trans ?_
    exact Slices.elementMap_app_id _
  have hX : (X.map s).app (op ⦋0⦌) f = (X.map u).app _ p := by
    rw [uncurry_map_sourceArrow, uncurry_map_unitArrow]
    exact h
  have hX' : (X.map s).app (op ⦋0⦌) ((r.app _).app _ x) =
      (X.map u).app _ ((r.app _).app _ y) := by
    rw [hr₁, hr₂]
    exact hX
  have hK := hC.kan
  have hKZ := (isInjectivelyFibrant_model hC).kanComplex_obj
  -- strict maps
  have h₁ : Powers.toCoherentNat X Z ≫ forkEval s u f p hX rfl rfl =
      Canon.mapSpace.precomp r Z ≫ Powers.toCoherentNat (pointedArrow n) Z ≫
        forkEval s u x y hxy rfl rfl := by
    rw [← Category.assoc (Canon.mapSpace.precomp r Z), ← Powers.toCoherentNat_comp_precomp,
      Category.assoc, precomp_forkEval r s u x y hxy rfl rfl hX']
    simp only [hr₁, hr₂]
    rfl
  have h₂ : HigherCat.IsWeakEquivalence (forkEval (F := X) (G := Z) s u f p hX rfl rfl) := by
    refine (Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.comp_iff_right
      (Powers.isWeakEquivalence_toCoherentNat X (isInjectivelyFibrant_model hC))).1 ?_)
    rw [h₁]
    exact Canon.IsWeakEquivalence.comp hr (isWeakEquivalence_forkEval_pointedArrow hC)
  -- back to `C`
  let η : G ⟶ Z := Canon.InjectiveReplacement.unit G
  have hη : ∀ d, HigherCat.IsWeakEquivalence (η.app d) := fun d =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d)
  have h₃ : HigherCat.IsWeakEquivalence (forkEval (F := X) (G := G) s u f p hX
      (uncurry_map_sourceArrow C) (uncurry_map_unitArrow C)) :=
    isWeakEquivalence_forkEval_of_postcomp (F := X) (G := G) (G' := Z) (β := η) hη hK hKZ
      s u f p hX (uncurry_map_sourceArrow C) (uncurry_map_unitArrow C) h₂
  have hX'' : ((objectsDiagram A).map s).app _ (withCell f) =
      ((objectsDiagram A).map u).app _ (withCell p) := sourceArrow_withCell f p h
  have h₄ : coherentNat.precomp (symmMonoidalFun.pointCell A) G ≫
      forkEval (F := X) (G := G) s u f p hX (uncurry_map_sourceArrow C) (uncurry_map_unitArrow C) =
        unitSourceEval C f p h := by
    exact (precomp_forkEval (G := G) (symmMonoidalFun.pointCell A) s u f p hX _ _ hX'').trans rfl
  rw [← h₄]
  exact (Bridge.isWeakEquivalence_precomp (α := symmMonoidalFun.pointCell A) (fun d =>
    have := CobordismLow.isIso_pointCell_app (n + 1) A d
    isWeakEquivalence_of_isIso _) hK).comp h₃

/-- The same for a map into any diagram which receives `A` by an equivalence. -/
theorem isWeakEquivalence_unitSourceEval_of_comp (hC : IsTarget C)
    (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) {X : Diagram (n + 1)}
    {l : Functor.uncurry.obj A ⟶ X} (hl : IsEquivFor C l) {e : pointedArrow n ⟶ X}
    (hf : pushout.inl _ _ ≫ e = Slices.elementMap
      ((l.app (Index.mk 1 (arrowIndex n))).app (op ⦋0⦌) f))
    (hp : pushout.inr _ _ ≫ e = Slices.elementMap ((l.app (pointIndex (n + 1))).app (op ⦋0⦌) p))
    (he : IsEquivFor C e) : HigherCat.IsWeakEquivalence (unitSourceEval C f p h) := by
  refine isWeakEquivalence_unitSourceEval hC f p h (hl.of_comp_right ?_)
  have : unitSourceDesc f p h ≫ l = e := (isPushout_pointedArrow n).hom_ext
    (by rw [hf, unitSourceDesc, IsPushout.inl_desc_assoc, CobordismGeneral.Slices.elementMap_comp])
    (by rw [hp, unitSourceDesc, IsPushout.inr_desc_assoc, CobordismGeneral.Slices.elementMap_comp])
  exact this ▸ he

/-- For a symmetric monoidal complete target the comparison with the fibre of the source over any
unit object is a weak equivalence: the objects of the value at `⟨0⟩` form a contractible space. -/
theorem isWeakEquivalence_ofFiber (hC : IsSymmetricMonoidalComplete C) (e : (C.obj (0 : ℕ)).Obj) :
    HigherCat.IsWeakEquivalence (unitSourceArrows.ofFiber C e) := by
  have hK := (isTarget_of_isSymmetricMonoidalComplete hC).kan
  have : SSet.KanComplex (C.obj (0 : ℕ)).core := hK (pointIndex (n + 1))
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hK (Index.mk 1 (zeroIndex (n + 1)))
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (arrowIndex n))) :=
    hK (Index.mk 1 (arrowIndex n))
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)) :=
    kanComplex_hoPullback _ _
  have he : HigherCat.IsWeakEquivalence (SSet.const e : Δ[0] ⟶ (C.obj (0 : ℕ)).core) := by
    refine IsWeakEquivalence.of_comp_right (hC.1.isWeakEquivalence_toUnit_obj_zero _) ?_
    exact (congrArg HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.toUnit_unique _
      (CartesianMonoidalCategory.toUnit _))).mpr isWeakEquivalence_toUnit_stdSimplex_zero
  refine isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) ?_ _ _
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (unitMap C) (isWeakEquivalence_id _)) ?_
  exact (congrArg HigherCat.IsWeakEquivalence (hoPullback.lift_fst _)).mpr he

end CobordismProgram.Retract
