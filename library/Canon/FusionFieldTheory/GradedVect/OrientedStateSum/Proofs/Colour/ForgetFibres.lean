/-
The homotopy fibres over the objects of the projection of an undercategory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PinnedFibre
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRowForget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ObjectFillers

/-!
# Fibres of forgetting at the objects

Over an object `z` the undercategory at the unit has as objects the arrows from the unit to `z`.
So when the spaces of arrows of a target fill the boundaries from some dimension on, the homotopy
fibres on objects of the projection to the base fill them from the same dimension.

## Main results

* `FusionFieldTheory.Colour.liftsFrom_decalageLeg`: the ends of the edges.
* `FusionFieldTheory.Colour.liftsFrom_proj`: **the projection on objects.**
* `FusionFieldTheory.Colour.liftsFrom_proj_firstTwo`: the case of a presented target.
* `FusionFieldTheory.Colour.liftsFrom_forget`: **forgetting**, followed by an equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget)
open CobordismLow.DualLink (IsComponentInclusion)
open FusionFieldTheory.Codiagonal hiding map

noncomputable section

namespace FusionFieldTheory.Colour

/-- Over unions of components the homotopy fibres of a map fill the boundaries that the whole
ones fill. -/
theorem liftsFrom_hoPullback_snd_of_isComponentInclusion {X Y X' Y' : SSet.{0}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {iX : X' ⟶ X} {iY : Y' ⟶ Y} (hX : IsComponentInclusion iX)
    (hY : IsComponentInclusion iY) (w : f' ≫ iY = iX ≫ f) {N : ℕ} (hN : 2 ≤ N)
    (h : LiftsFrom (hoPullback.snd f (𝟙 Y)) N) : LiftsFrom (hoPullback.snd f' (𝟙 Y')) N := by
  let I := hoPullback.map (f := f') (g := 𝟙 Y') (f' := f) (g' := 𝟙 Y) iX iY iY w
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hI : IsComponentInclusion I := hX.hoPullback_map hY hY _ _
  have hsnd : I ≫ hoPullback.snd f (𝟙 Y) = hoPullback.snd f' (𝟙 Y') ≫ iY :=
    hoPullback.map_snd _ _ _ _ _
  have := hI.mono
  have := hY.mono
  refine fun m hm => ⟨fun {a σ} sq => ?_⟩
  have := h m hm
  have sq' : CommSq (a ≫ I) (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι (hoPullback.snd f (𝟙 Y))
      (σ ≫ iY) := ⟨by rw [Category.assoc, hoPullback.map_snd, reassoc_of% sq.w]⟩
  obtain ⟨d, hd⟩ := hI.exists_lift sq'.lift fun v => by
    have hv : v ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 m (by omega)]
    exact ⟨_, (congrArg (fun t => t.app (op ⦋0⦌) ⟨v, hv⟩) sq'.fac_left).symm⟩
  exact CommSq.HasLift.mk'
    { l := d
      fac_left := (cancel_mono I).1 (by rw [Category.assoc, hd, sq'.fac_left])
      fac_right := (cancel_mono iY).1 (by
        rw [Category.assoc, ← hsnd, ← Category.assoc, hd, sq'.fac_right]) }

/-- A map of simplicial spaces commutes with the ends of the arrows. -/
theorem endsMap_naturality {V W : SimplicialObject SSet.{0}} (ψ : V ⟶ W) :
    Core.endsMap V ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      ψ.app (op ⦋1⦌) ≫ Core.endsMap W :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [NatTrans.naturality])
    (by simp [NatTrans.naturality])

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The index of the edges from the index of an arrow. -/
def arrowPlace :
    (appendZeroFunctor 2 1).obj (shiftLevels.obj (plane ⦋0⦌)) ≅
      (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim)))

/-- The index of the point from the index of an object. -/
def objPlace :
    (appendZeroFunctor 2 1).obj (plane ⦋0⦌) ≅ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim)))

/-- The index of the first column at the point from the index of an object. -/
def colObjPlace : (appendZeroFunctor 2 1).obj (colLevels.obj (plane ⦋0⦌)) ≅
      (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim)))

/-- **The ends of the edges** of the first two directions are those of the arrows. -/
theorem liftsFrom_decalageLeg (hC : IsTarget (B ⋙ NUpleSimplicialSpace.truncation 2 1))
    [SSet.KanComplex ((B.obj (1 : ℕ)).zeroSlice _⦋0⦌)]
    [SSet.KanComplex ((B.obj (1 : ℕ)).zeroSlice _⦋1⦌)] {N : ℕ}
    (h : LiftsFrom (hoPullback.snd (Core.endsMap (B.obj (1 : ℕ)).zeroSlice) (𝟙 _)) N) :
    LiftsFrom (hoPullback.snd
      ((decalageLeg (B ⋙ NUpleSimplicialSpace.truncation 2 1)).app pointLevel) (𝟙 _)) N := by
  let C := B ⋙ NUpleSimplicialSpace.truncation 2 1
  let X := B.obj (1 : ℕ)
  let V := X.zeroSlice
  have := kanComplex_cellsAt hC shiftLevels pointLevel
  have := kanComplex_cellsAt hC (𝟭 _) pointLevel
  have := kanComplex_cellsAt hC colLevels pointLevel
  have : SSet.KanComplex ((cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel) :=
    kanComplex_tensor ((cellsAt C (𝟭 _)).obj pointLevel) ((cellsAt C colLevels).obj pointLevel)
  have := kanComplex_tensor (V _⦋0⦌) (V _⦋0⦌)
  let a : (cellsAt C shiftLevels).obj pointLevel ⟶ V _⦋1⦌ := X.map arrowPlace.inv.op
  let u : (cellsAt C colLevels).obj pointLevel ⟶ V _⦋0⦌ := X.map colObjPlace.inv.op
  let v : (cellsAt C (𝟭 _)).obj pointLevel ⟶ V _⦋0⦌ := X.map objPlace.inv.op
  have ha : IsIso a := (X.mapIso arrowPlace.op.symm).isIso_hom
  have hu : IsIso u := (X.mapIso colObjPlace.op.symm).isIso_hom
  have hv : IsIso v := (X.mapIso objPlace.op.symm).isIso_hom
  let c : (cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel ⟶ V _⦋0⦌ ⊗ V _⦋0⦌ :=
    lift (snd ((cellsAt C (𝟭 _)).obj pointLevel) _ ≫ u)
      (fst _ ((cellsAt C colLevels).obj pointLevel) ≫ v)
  have hc : IsIso c :=
    ⟨lift (snd (V _⦋0⦌) (V _⦋0⦌) ≫ inv v) (fst (V _⦋0⦌) (V _⦋0⦌) ≫ inv u),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [c]) (by simp [c]),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [c]) (by simp [c])⟩
  have key : ∀ {p q₁ q₂ r : Fin 3 → SimplexCategory} (f₁ : q₁ ⟶ p) (g₁ : r ⟶ q₁) (f₂ : q₂ ⟶ p)
      (g₂ : r ⟶ q₂), g₁ ≫ f₁ = g₂ ≫ f₂ →
      X.map f₁.op ≫ X.map g₁.op = X.map f₂.op ≫ X.map g₂.op :=
    fun f₁ g₁ f₂ g₂ e => by rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, e]
  refine (liftsFrom_hoPullback_snd_iff (f := (decalageLeg C).app pointLevel)
    (α := a) (k := c) ?_ (isWeakEquivalence_of_isIso a) (isWeakEquivalence_of_isIso c)).2 h
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (lift_fst _ _))).symm)
    refine ((congrArg (· ≫ u) ((lift_snd _ _).trans (cellsMap_app_point C shiftHead))).trans ?_ :
      ((decalageLeg C).app pointLevel ≫ snd _ _) ≫ _ = _)
    refine key ((appendZeroFunctor 2 1).map (shiftHead.app (plane ⦋0⦌))) _ arrowPlace.inv
      ((consFunctor 2).map (X := (⦋0⦌, zeroIndex 2)) (Y := (⦋1⦌, zeroIndex 2))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 2))) ?_
    funext i
    fin_cases i
    · ext t : 3
      rfl
    all_goals exact SimplexCategory.isTerminalZero.hom_ext _ _
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (lift_snd _ _))).symm)
    refine ((congrArg (· ≫ v) ((lift_fst _ _).trans (cellsMap_app_point C shiftTail))).trans ?_ :
      ((decalageLeg C).app pointLevel ≫ fst _ _) ≫ _ = _)
    refine key ((appendZeroFunctor 2 1).map (shiftTail.app (plane ⦋0⦌))) _ arrowPlace.inv
      ((consFunctor 2).map (X := (⦋0⦌, zeroIndex 2)) (Y := (⦋1⦌, zeroIndex 2))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 (zeroIndex 2))) ?_
    funext i
    fin_cases i
    · ext t : 3
      fin_cases t
      rfl
    all_goals exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The projection of the décalage at the point.** -/
theorem liftsFrom_decalageProjDiagram (hC : IsTarget C) {N : ℕ}
    (h : LiftsFrom (hoPullback.snd ((decalageLeg C).app pointLevel) (𝟙 _)) N) :
    LiftsFrom (hoPullback.snd ((decalageProjDiagram C).app pointLevel) (𝟙 _)) N := by
  let E := (C.obj (0 : ℕ)).obj (op pointIndex)
  let R := (cellsAt C rowLevels).obj pointLevel
  let f := (decalageLeg C).app pointLevel
  let g : R ⊗ E ⟶ (cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel :=
    (unitLeg C).app pointLevel
  have := kanComplex_cellsAt hC shiftLevels pointLevel
  have := kanComplex_cellsAt hC (𝟭 _) pointLevel
  have := kanComplex_cellsAt hC colLevels pointLevel
  have : SSet.KanComplex R := kanComplex_cellsAt hC rowLevels pointLevel
  have : SSet.KanComplex E := hC.kan ((0 : ℕ), op pointIndex)
  have : SSet.KanComplex ((cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel) :=
    kanComplex_tensor ((cellsAt C (𝟭 _)).obj pointLevel) ((cellsAt C colLevels).obj pointLevel)
  have := kanComplex_tensor R E
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback f g
  have : Fibration (hoPullback.snd f g) := fibration_hoPullback_snd f g
  have : Fibration (fst R E) := fibration_fst R E
  have hfst : HigherCat.IsWeakEquivalence (fst R E) := by
    have : IsIso (fst R (Δ[0] : SSet.{0})) :=
      ⟨lift (𝟙 R) (SSet.stdSimplex.isTerminalObj₀.from _),
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
        by simp⟩
    rw [show fst R E = (𝟙 R ⊗ₘ SSet.stdSimplex.isTerminalObj₀.from E) ≫ fst R Δ[0] by simp]
    exact (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_id R)
      (isWeakEquivalence_unitCells hC)).comp (isWeakEquivalence_of_isIso _)
  have h₀ : LiftsFrom (fst R E) N := fun n _ =>
    hasLiftingProperty_of_fibration_of_isWeakEquivalence hfst _
  have h₁ : LiftsFrom (hoPullback.snd f g) N := h.of_isPullback
    (isPullback_hoPullback_map_snd_of_eq g f (𝟙 _) (g' := g) rfl)
  exact (liftsFrom_hoPullback_snd_iff_liftsFrom (hoPullback.snd f g ≫ fst R E)).2 (h₁.comp h₀)

/-- **The projection on objects** of the undercategory at the unit has homotopy fibres filling
the boundaries which those of the ends of the edges fill. -/
theorem liftsFrom_proj (hC : IsTarget C) {N : ℕ}
    (h : LiftsFrom (hoPullback.snd ((decalageLeg C).app pointLevel) (𝟙 _)) N) :
    LiftsFrom (hoPullback.snd (((proj C).app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1)))
      (𝟙 _)) N := by
  have hD := isTarget_decalage hC
  have hB := isTarget_constantColumns (CosliceTwo.isSymmetricMonoidal_rowCells hC)
  have : SSet.KanComplex ((Functor.uncurry.obj (decalage C)).obj pointLevel) := hD.kan _
  have : SSet.KanComplex
      ((Functor.uncurry.obj (constantColumns (rowCells C))).obj pointLevel) := hB.kan _
  have : SSet.KanComplex (((Codiagonal.obj (decalage C)).obj (1 : ℕ)).obj (op (zeroIndex 1))) :=
    kanComplex_obj hD _
  have : SSet.KanComplex
      (((Codiagonal.obj (constantColumns (rowCells C))).obj (1 : ℕ)).obj (op (zeroIndex 1))) :=
    kanComplex_obj hB _
  have : SSet.KanComplex ((hoPullbackFunctor (decalageLeg C) (unitLeg C)).obj pointLevel) :=
    kanComplex_decalageDiagram hC _
  exact (liftsFrom_hoPullback_snd_iff (f := (decalageProjDiagram C).app pointLevel)
    ((congrArg (· ≫ ofPoint _) (Category.comp_id _).symm).trans (ofPoint_map (decalageProj C)))
    (isWeakEquivalence_ofPoint _) (isWeakEquivalence_ofPoint _)).1
      (liftsFrom_decalageProjDiagram hC h)

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TensorCat.TCPresentation k A) {Z : Canon.GammaSpace.{0} 3}

include P in
/-- **The projection on objects of a presented target.** In a target weakly equivalent to a union
of components of a presented one the homotopy fibres on objects of the projection of the
undercategory fill the boundaries of dimension at least four. -/
theorem liftsFrom_proj_firstTwo (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hD : IsSymmetricMonoidalComplete D) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (Φ : D ⟶ Bridge.ofGammaSpace Z)
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K)) :
    LiftsFrom (hoPullback.snd (((proj (CosliceTwo.firstTwo.obj Z)).app
      ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1))) (𝟙 _)) 4 := by
  let B := Bridge.ofGammaSpace Z
  have hB := Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ
  have hC : IsTarget (B ⋙ NUpleSimplicialSpace.truncation 2 1) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hB)
  let slice : ∀ {X Y : NUpleSimplicialSpace.{0} 3}, (X ⟶ Y) → (X.zeroSlice ⟶ Y.zeroSlice) :=
    fun φ => Functor.whiskerRight (NUpleSimplicialSpace.curryMap φ)
      ((evaluation _ _).obj (op (zeroIndex 2)))
  let ψ := slice (ι.app ((1 : ℕ) : SegalGamma))
  let χ := slice (Φ.app ((1 : ℕ) : SegalGamma))
  have : ∀ a : ℕ, SSet.KanComplex ((D.obj (1 : ℕ)).zeroSlice _⦋a⦌) := fun a =>
    (hD.2 _).2.1 _
  have : ∀ a : ℕ, SSet.KanComplex ((B.obj (1 : ℕ)).zeroSlice _⦋a⦌) := fun a =>
    (hB.2 _).2.1 _
  have hψ : ∀ a, IsComponentInclusion (ψ.app a) := fun a =>
    hι ((1 : ℕ) : SegalGamma) (op ((consFunctor 2).obj (a.unop, zeroIndex 2)))
  have hχ : ∀ a, HigherCat.IsWeakEquivalence (χ.app a) :=
    fun a => hΦ ((1 : ℕ) : SegalGamma) (op ((consFunctor 2).obj (a.unop, zeroIndex 2)))
  have := kanComplex_tensor ((D.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((D.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((B.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((B.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have hendsD := liftsFrom_hoPullback_snd_of_isComponentInclusion (hψ (op ⦋1⦌))
    ((hψ (op ⦋0⦌)).tensorHom (hψ (op ⦋0⦌))) (endsMap_naturality ψ) (by omega)
    (CosliceTwo.liftsFrom_endsMap P)
  have hendsB := (liftsFrom_hoPullback_snd_iff (endsMap_naturality χ) (hχ _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hχ _) (hχ _))).1 hendsD
  exact liftsFrom_proj (C := B ⋙ NUpleSimplicialSpace.truncation 2 1) hC
    (liftsFrom_decalageLeg hC hendsB)

/-- The objects are the cells of label one at a point. -/
theorem liftsFrom_objectIndex {G G' G'' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : G ⟶ G')
    (Ψ' : G' ⟶ G'') {K : (Fin 2 → SimplexCategory)ᵒᵖ} (e : K = op (zeroIndex 2)) {N : ℕ}
    (h : LiftsFrom (hoPullback.snd ((Ψ.app ((1 : ℕ) : SegalGamma)).app K ≫
      (Ψ'.app ((1 : ℕ) : SegalGamma)).app K) (𝟙 _)) N) :
    LiftsFrom (hoPullback.snd ((Functor.uncurry.map (Ψ ≫ Ψ')).app (CobordismLow.objectIndex 2))
      (𝟙 _)) N := by
  subst e
  exact h

/-- The homotopy fibres at the end of a square followed by a map. -/
theorem liftsFrom_of_square {X Y X' Y' Y'' : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex X'] [SSet.KanComplex Y''] {f : X ⟶ Y} {α : X ⟶ X'} {f' : X' ⟶ Y'}
    {u : Y ⟶ Y'} {g : Y' ⟶ Y''} (sq : α ≫ f' = f ≫ u) (hα : HigherCat.IsWeakEquivalence α)
    (hu : HigherCat.IsWeakEquivalence (u ≫ g)) {N : ℕ}
    (h : LiftsFrom (hoPullback.snd f (𝟙 Y)) N) :
    LiftsFrom (hoPullback.snd (f' ≫ g) (𝟙 Y'')) N :=
  (liftsFrom_hoPullback_snd_iff (f := f) (f' := f' ≫ g)
    (by rw [← Category.assoc, ← sq, Category.assoc]) hα hu).1 h

include P in
/-- **Forgetting.** Followed by a map of the base which is a weak equivalence on the cells,
forgetting has homotopy fibres on objects filling the boundaries of dimension at least four. -/
theorem liftsFrom_forget (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (hD : IsSymmetricMonoidalComplete D) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (Φ : D ⟶ Bridge.ofGammaSpace Z)
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (g : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj Z) ⟶ T)
    (hg : ∀ m K, HigherCat.IsWeakEquivalence
      (((CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj Z) ≫ g).app m).app K)) :
    LiftsFrom (hoPullback.snd ((Functor.uncurry.map (CosliceTwo.forget Z ≫ g)).app
      (CobordismLow.objectIndex 2)) (𝟙 _)) 4 := by
  let C := CosliceTwo.firstTwo.obj Z
  let R : NUpleSimplicialSpace.{0} 2 ⥤ NUpleSimplicialSpace.{0} 1 :=
    (Functor.whiskeringLeft _ _ _).obj rowPlace.op
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := rowPlace.op.obj (op (zeroIndex 1))
  have hC : IsTarget C :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  refine liftsFrom_objectIndex (CosliceTwo.forget Z) g
    (K := rowPlace.op.obj (op (zeroIndex 1)))
    (congrArg op (funext fun i ↦ by fin_cases i <;> rfl)) ?_
  have : SSet.KanComplex (((Codiagonal.obj (Codiagonal.decalage C)).obj
      ((1 : ℕ) : SegalGamma)).obj (op (zeroIndex 1))) := kanComplex_obj (isTarget_decalage hC) _
  have : SSet.KanComplex (((Codiagonal.obj (constantColumns (rowCells C))).obj
      ((1 : ℕ) : SegalGamma)).obj (op (zeroIndex 1))) :=
    kanComplex_obj (isTarget_constantColumns (CosliceTwo.isSymmetricMonoidal_rowCells hC)) _
  have : SSet.KanComplex (((CosliceTwo.familyObj (CosliceTwo.levels Z) ⋙ R).obj
      ((1 : ℕ) : SegalGamma)).obj (op (zeroIndex 1))) :=
    kanComplex_obj (CosliceTwo.isTarget_levels hZ hZ' _) _
  have := hT ((1 : ℕ) : SegalGamma) K
  have hgK : HigherCat.IsWeakEquivalence ((g.app ((1 : ℕ) : SegalGamma)).app K) :=
    HigherCat.IsWeakEquivalence.of_comp_left
      (CosliceTwo.isWeakEquivalence_doubleUnit hC 1 K) (hg _ K)
  have sq : ((CosliceTwo.firstRow Z).app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1)) ≫
      ((Functor.whiskerRight (CosliceTwo.forget Z) R).app ((1 : ℕ) : SegalGamma)).app
        (op (zeroIndex 1)) =
      ((proj C).app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1)) ≫
        ((CosliceTwo.zeroRowUnit C).app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1)) :=
    congrArg (fun t => (t.app ((1 : ℕ) : SegalGamma)).app (op (zeroIndex 1)))
      (CosliceTwo.firstRow_forget Z)
  exact liftsFrom_of_square (g := (g.app ((1 : ℕ) : SegalGamma)).app K) sq
    (CosliceTwo.isWeakEquivalence_firstRow Z 1 _)
    ((CosliceTwo.isWeakEquivalence_zeroRowUnit C 1 _).comp hgK)
    (liftsFrom_proj_firstTwo P hZ hD hι Φ hΦ)

end FusionFieldTheory.Colour
