import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CartesianReduction
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ModelEdges

/-!
# The levels of the two-level lax coslice are cartesian

An edge of the levels is a horizontal edge with pinned start and pinned base followed by a
vertical edge with pinned end. A square of grids whose side at the pinned end is degenerate is a
pair of composable edges, so along the end of the second grid direction the levels move with their
pinned horizontal edges, and these do not depend on the first grid direction. Hence the unit
squares at length one are cartesian, and so are all levels.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_levels_endStep`
* `FusionFieldTheory.CosliceTwo.isCartesian_levels`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsCartesian)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-! ### Pins on homotopy fibre products -/

/-- The power by the vertices of an edge is a product. -/
theorem isHomotopyPullback_vertexPower_one (A : SSet.{0}) :
    IsHomotopyPullback (vertexPower.π (op ⦋1⦌) A 0) (vertexPower.π (op ⦋1⦌) A 1)
      (terminal.from A) (terminal.from A) := by
  let e : MonoidalCategory.tensorObj A A ≅ (vertexPower.obj (op ⦋1⦌)).obj A :=
    { hom := vertexPower.lift (op ⦋1⦌)
        ![CartesianMonoidalCategory.fst A A, CartesianMonoidalCategory.snd A A]
      inv := CartesianMonoidalCategory.lift (vertexPower.π (op ⦋1⦌) A 0)
        (vertexPower.π (op ⦋1⦌) A 1)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst, vertexPower.lift_π]; simp)
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, vertexPower.lift_π]; simp)
      inv_hom_id := vertexPower.hom_ext fun v ↦ by
        rw [Category.assoc, vertexPower.lift_π, Category.id_comp]
        revert v
        exact Fin.forall_fin_two.2 ⟨CartesianMonoidalCategory.lift_fst _ _,
          CartesianMonoidalCategory.lift_snd _ _⟩ }
  have : IsIso e.hom := e.isIso_hom
  exact (isHomotopyPullback_fst_snd A A).of_isIso e.hom (𝟙 A) (𝟙 A) (𝟙 _)
    (by simp [e, vertexPower.lift_π]) (by simp [e, vertexPower.lift_π]) (by simp) (by simp)

/-- The projections of a power, naturally. -/
def powerProj (v : Fin 2) : vertexPower.{0}.obj (op ⦋1⦌) ⟶ 𝟭 SSet.{0} where
  app A := vertexPower.π (op ⦋1⦌) A v

variable {U H V M O : SSet.{0}} [SSet.KanComplex U] [SSet.KanComplex H] [SSet.KanComplex V]
  [SSet.KanComplex M] [SSet.KanComplex O]

/-- An edge made of two halves meeting in their middle, with both ends pinned, is made of the
halves pinned at their outer ends. -/
theorem isHomotopyPullback_pairPins {p : U ⟶ H} {p' : U ⟶ V} {h₀ h₁ : H ⟶ M} {w₀ w₁ : V ⟶ M}
    (hU : IsHomotopyPullback p p' h₁ w₀) {ends : U ⟶ (vertexPower.obj (op ⦋1⦌)).obj M}
    (e₀ : ends ≫ vertexPower.π (op ⦋1⦌) M 0 = p ≫ h₀)
    (e₁ : ends ≫ vertexPower.π (op ⦋1⦌) M 1 = p' ≫ w₁) (o : O ⟶ M) :
    IsHomotopyPullback
      (hoPullback.map (f := ends) (g := (vertexPower.obj (op ⦋1⦌)).map o) (f' := h₀) (g' := o) p
        (vertexPower.π (op ⦋1⦌) O 0) (vertexPower.π (op ⦋1⦌) M 0) e₀ (vertexPower.map_π o 0))
      (hoPullback.map (f := ends) (g := (vertexPower.obj (op ⦋1⦌)).map o) (f' := w₁) (g' := o) p'
        (vertexPower.π (op ⦋1⦌) O 1) (vertexPower.π (op ⦋1⦌) M 1) e₁ (vertexPower.map_π o 1))
      (hoPullback.fst h₀ o ≫ h₁) (hoPullback.fst w₁ o ≫ w₀) := by
  have := kanComplex_terminal.{0}
  have := kanComplex_vertexPower (op ⦋1⦌) M
  have := kanComplex_vertexPower (op ⦋1⦌) O
  have := kanComplex_hoPullback h₀ o
  have := kanComplex_hoPullback w₁ o
  let t := terminal.from M
  let P := hoPullback t (𝟙 (⊤_ SSet.{0}))
  have hh : h₀ ≫ t = h₁ ≫ t := terminal.hom_ext _ _
  have hw : w₁ ≫ t = w₀ ≫ t := terminal.hom_ext _ _
  have ho : o ≫ t = terminal.from O ≫ 𝟙 _ := terminal.hom_ext _ _
  have hO := isHomotopyPullback_vertexPower_one O
  have hM := isHomotopyPullback_vertexPower_one M
  have w := Codiagonal.hoPullback_map_square e₀ (vertexPower.map_π o 0) hh ho e₁
    (vertexPower.map_π o 1) hw ho hU.w hO.w hM.w
  have h : IsHomotopyPullback
      (hoPullback.map p (vertexPower.π (op ⦋1⦌) O 0) (vertexPower.π (op ⦋1⦌) M 0) e₀
        (vertexPower.map_π o 0))
      (hoPullback.map p' (vertexPower.π (op ⦋1⦌) O 1) (vertexPower.π (op ⦋1⦌) M 1) e₁
        (vertexPower.map_π o 1))
      (hoPullback.map h₁ (terminal.from O) t hh ho : _ ⟶ P)
      (hoPullback.map w₀ (terminal.from O) t hw ho) :=
    have := kanComplex_hoPullback t (𝟙 (⊤_ SSet.{0}))
    .of_isWeakEquivalence_lift w (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map
      e₀ (vertexPower.map_π o 0) e₁ (vertexPower.map_π o 1) hh ho hw ho hU.isWeakEquivalence_lift
      hO.isWeakEquivalence_lift hM.isWeakEquivalence_lift w)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso t (𝟙 _)) ?_ ?_ ?_ ?_ h.w ?_).1 h
  · simp
  · simp
  · simp
  · simp
  · simp only [hoPullback.map_fst_assoc, hU.w]

/-- Base change of a homotopy fibre product along a homotopy pullback square. -/
theorem isWeakEquivalence_hoPullback_map_of_isHomotopyPullback {H' M' : SSet.{0}}
    [SSet.KanComplex H'] [SSet.KanComplex M'] {α : H ⟶ H'} {f : H ⟶ M} {f' : H' ⟶ M'}
    {γ : M ⟶ M'} (h : IsHomotopyPullback α f f' γ) {g : O ⟶ M} {g' : O ⟶ M'}
    (hg : g ≫ γ = 𝟙 O ≫ g') :
    IsWeakEquivalence (hoPullback.map α (𝟙 O) γ h.w.symm hg) := by
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f' g'
  have := kanComplex_hoPullback (𝟙 M) g
  have := kanComplex_hoPullback (𝟙 M') g'
  have e₁ : f' ≫ 𝟙 M' = f' ≫ 𝟙 M' := rfl
  have e₂ : g' ≫ 𝟙 M' = 𝟙 O ≫ g' := (Category.comp_id _).trans (Category.id_comp _).symm
  have e₃ : f ≫ 𝟙 M = f ≫ 𝟙 M := rfl
  have e₄ : g ≫ 𝟙 M = 𝟙 O ≫ g := (Category.comp_id _).trans (Category.id_comp _).symm
  have e₅ : 𝟙 M ≫ γ = γ ≫ 𝟙 M' := (Category.id_comp _).trans (Category.comp_id _).symm
  have hO := isHomotopyPullback_id_left (𝟙 O)
  have hM := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left γ)
  have w := Codiagonal.hoPullback_map_square h.w.symm hg e₁ e₂ e₃ e₄ e₅ hg h.w hO.w hM.w
  have sq : IsHomotopyPullback (hoPullback.map α (𝟙 O) γ h.w.symm hg)
      (hoPullback.map f (𝟙 O) (𝟙 M) e₃ e₄) (hoPullback.map f' (𝟙 O) (𝟙 M') e₁ e₂)
      (hoPullback.map γ (𝟙 O) γ e₅ hg) :=
    .of_isWeakEquivalence_lift w (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map
      h.w.symm hg e₃ e₄ e₁ e₂ e₅ hg h.isWeakEquivalence_lift hO.isWeakEquivalence_lift
      hM.isWeakEquivalence_lift w)
  have hγ : IsWeakEquivalence (hoPullback.map γ (𝟙 O) γ e₅ hg) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso _ _) ?_
    rw [hoPullback.map_snd]
    exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp (isWeakEquivalence_id _)
  exact (hoPullback.lift_fst sq.w) ▸ sq.isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ hγ)

/-- Pairs with a degenerate end, pinned further, are the pairs pinned at the start of the
degeneracy. -/
theorem isHomotopyPullback_restPins {V' M' : SSet.{0}} [SSet.KanComplex V'] [SSet.KanComplex M']
    {w : V ⟶ M} {w' : V' ⟶ M'} {σ : M' ⟶ M} {rV : V ⟶ V'} {rM : M ⟶ M'} {o : O ⟶ M}
    {o' : O ⟶ M'} (hr : w ≫ rM = rV ≫ w') (hσ : σ ≫ rM = 𝟙 M')
    (ho : o ≫ 𝟙 M = o' ≫ σ) (ho' : o ≫ rM = 𝟙 O ≫ o') :
    IsHomotopyPullback
      (hoPullback.map (f := w) (g := o) (f' := w) (g' := σ) (𝟙 V) o' (𝟙 M)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ho)
      (hoPullback.map (f := w) (g := o) (f' := w') (g' := o') rV (𝟙 O) rM hr ho')
      (hoPullback.fst w σ ≫ rV) (hoPullback.fst w' o') := by
  have := kanComplex_hoPullback w σ
  have := kanComplex_hoPullback w' o'
  have := kanComplex_hoPullback w' (𝟙 M')
  have e₁ : σ ≫ rM = 𝟙 M' ≫ 𝟙 M' := hσ.trans (Category.id_comp _).symm
  have e₂ : w' ≫ 𝟙 M' = 𝟙 V' ≫ w' := (Category.comp_id _).trans (Category.id_comp _).symm
  have e₃ : o' ≫ 𝟙 M' = o' ≫ 𝟙 M' := rfl
  have hV := isHomotopyPullback_id_left rV
  have hO := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left o')
  have hM := isHomotopyPullback_id_left rM
  have c : w ≫ 𝟙 M = 𝟙 V ≫ w := (Category.comp_id _).trans (Category.id_comp _).symm
  have sqw := Codiagonal.hoPullback_map_square c ho hr e₁ hr ho' e₂ e₃ hV.w hO.w hM.w
  have h := IsHomotopyPullback.of_isWeakEquivalence_lift sqw
    (HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map c ho hr ho' hr e₁ e₂ e₃
      hV.isWeakEquivalence_lift hO.isWeakEquivalence_lift hM.isWeakEquivalence_lift sqw)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso w' (𝟙 M')) ?_ ?_ ?_ ?_ h.w ?_).1 h
  · simp
  · simp
  · simp
  · simp
  · simp

/-- A square moves with a map of diagrams which is cartesian along two sides and invertible up
to homotopy across them. -/
theorem isHomotopyPullback_of_moves {J : Type*} [Category J] (T P : J ⥤ SSet.{0}) (τ : T ⟶ P)
    (hT : ∀ q, SSet.KanComplex (T.obj q)) (hP : ∀ q, SSet.KanComplex (P.obj q))
    {w x y z : J} (b : w ⟶ y) (f : x ⟶ z) (a : w ⟶ x) (g : y ⟶ z) (hc : b ≫ g = a ≫ f)
    (h₁ : IsHomotopyPullback (T.map b) (τ.app w) (τ.app y) (P.map b))
    (h₀ : IsHomotopyPullback (T.map f) (τ.app x) (τ.app z) (P.map f))
    (ha : IsWeakEquivalence (P.map a)) (hg : IsWeakEquivalence (P.map g)) :
    IsHomotopyPullback (T.map a) (T.map b) (T.map f) (T.map g) := by
  have := hT x; have := hT y; have := hT z
  have := hP x; have := hP z
  have hT' : T.map b ≫ T.map g = T.map a ≫ T.map f := by rw [← T.map_comp, hc, T.map_comp]
  have hP' : P.map b ≫ P.map g = P.map a ≫ P.map f := by rw [← P.map_comp, hc, P.map_comp]
  have h := (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) ha hg ((Category.comp_id _).trans (Category.id_comp _).symm)
    (b' := T.map a ≫ τ.app x) ((τ.naturality a).symm.trans (Category.id_comp _).symm)
    (f' := T.map g ≫ τ.app z) ((τ.naturality g).symm.trans (Category.id_comp _).symm) hP' h₁.w
    (by rw [reassoc_of% hT', h₀.w, Category.assoc])).1 h₁
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 ((h₀.paste_iff hT').1 h)

/-! ### The levels at length one -/

/-- A level of the step in the first direction, as a functor of the multi-index. -/
def restrictObjectsLevelIso (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    (a : SimplexCategoryᵒᵖ) :
    ((restrictObjects 2).obj S).obj a ≅ hoPullbackFunctor (((vertexMaps 2).app S).app a)
      (Functor.whiskerRight ((zeroDegeneracies 2).app (S.obj (op ⦋0⦌))) (vertexPower.obj a)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {q q'} u ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let v := (Prod.sectR ((S, a) : SimplicialObject (NUpleSimplicialSpace.{0} 2) ×
      SimplexCategoryᵒᵖ) _).map u
    refine hoPullback.map_congr
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps 2))).naturality v).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{0} 2)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies 2) (vertexPowers 2))))).naturality v).symm
      ?_ ?_ ?_
    all_goals
      simp [v, Prod.sectR]
      try rfl

/-- Read pins at the ends of edges along a map of objects. -/
def pinsMap {X S M : NUpleSimplicialSpace.{0} 2} (ends : X ⟶ S ⋙ vertexPower.obj (op ⦋1⦌))
    (φ : S ⟶ M) :
    hoPullbackFunctor ends
        (Functor.whiskerRight ((zeroDegeneracies 2).app S) (vertexPower.obj (op ⦋1⦌))) ⟶
      hoPullbackFunctor (ends ≫ Functor.whiskerRight φ (vertexPower.obj (op ⦋1⦌)))
        (Functor.whiskerRight ((zeroDegeneracies 2).app M) (vertexPower.obj (op ⦋1⦌))) :=
  hoPullbackFunctor.map (𝟙 _)
    (Functor.whiskerRight ((Functor.const _).map (φ.app (op (zeroIndex 2))))
      (vertexPower.obj (op ⦋1⦌)))
    (Functor.whiskerRight φ (vertexPower.obj (op ⦋1⦌))) (Category.id_comp _).symm
    ((Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight ·
      (vertexPower.obj (op ⦋1⦌))) ((zeroDegeneracies 2).naturality φ).symm).trans
        (Functor.whiskerRight_comp _ _ _)))

/-- Pins read along a weak equivalence of objects are the same pins. -/
theorem isWeakEquivalence_pinsMap {X S M : NUpleSimplicialSpace.{0} 2}
    (ends : X ⟶ S ⋙ vertexPower.obj (op ⦋1⦌)) (φ : S ⟶ M)
    (hX : ∀ q, SSet.KanComplex (X.obj q)) (hS : ∀ q, SSet.KanComplex (S.obj q))
    (hM : ∀ q, SSet.KanComplex (M.obj q)) (hφ : ∀ q, IsWeakEquivalence (φ.app q))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((pinsMap ends φ).app q) := by
  have := hX q; have := hS q; have := hM q
  have := hS (op (zeroIndex 2)); have := hM (op (zeroIndex 2))
  have kv : ∀ (Y : NUpleSimplicialSpace.{0} 2), (∀ k, SSet.KanComplex (Y.obj k)) →
      SSet.KanComplex ((Y ⋙ vertexPower.obj (op ⦋1⦌)).obj q) :=
    fun Y h ↦ have := h q; kanComplex_vertexPower _ (Y.obj q)
  have := kv _ hS
  have := kv _ hM
  have := kv ((Functor.const _).obj (S.obj (op (zeroIndex 2)))) fun _ ↦ hS _
  have := kv ((Functor.const _).obj (M.obj (op (zeroIndex 2)))) fun _ ↦ hM _
  have := kanComplex_vertexPower (op ⦋1⦌) (S.obj (op (zeroIndex 2)))
  have := kanComplex_vertexPower (op ⦋1⦌) (M.obj (op (zeroIndex 2)))
  have := kanComplex_vertexPower (op ⦋1⦌) (S.obj q)
  have := kanComplex_vertexPower (op ⦋1⦌) (M.obj q)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    ((hφ _).vertexPower_map (op ⦋1⦌)) ((hφ q).vertexPower_map (op ⦋1⦌))
    (Category.id_comp _).symm (NatTrans.congr_app
      (((Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight ·
        (vertexPower.obj (op ⦋1⦌))) ((zeroDegeneracies 2).naturality φ).symm).trans
          (Functor.whiskerRight_comp _ _ _)))) q)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- A map of lengths, naturally in the target. -/
abbrev totalEvalMap {n n' : SimplexCategory} (f : n ⟶ n') :
    totalEval m n' ⟶ totalEval m n :=
  Functor.whiskerLeft diagramFunctor ((evaluation _ _).map (Codiagonal.lineMap m f))

/-- A diagram of simplicial spaces over grids at one label and grid, along the lengths. -/
theorem asCells_byLength_map_length
    (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    {n n' : SimplexCategory} (f : n ⟶ n') (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((byLength ⋙ asCells).obj G).map ((Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) q).map
        ((Prod.sectR (C := SegalGamma) m SimplexCategoryᵒᵖ).map f.op)) =
      ((G.obj q).obj (m : SegalGamma)).map (Codiagonal.lineFunctor.op.map f.op) := by
  simp [byLength, asCells, Prod.sectR, Prod.sectL]

/-- The projection of the base pinned levels to the décalages moves with the length. -/
theorem basePinned_map_fst {n n' : SimplexCategory} (f : n ⟶ n')
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((basePinned Z).obj (m : SegalGamma)).map f.op).app q ≫ (basePinnedIso Z m n).hom.app q ≫
        (hoPullbackFunctor.fst (projValue Z (totalEval m n)) (strictValue Z (totalEval m n))).app
          q =
      (basePinnedIso Z m n').hom.app q ≫
        (hoPullbackFunctor.fst (projValue Z (totalEval m n')) (strictValue Z (totalEval m n'))).app
          q ≫ (gridValueMap Z Codiagonal.decalageFunctor (totalEvalMap m f)).app q := by
  let v := (Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) q).map
    ((Prod.sectR (C := SegalGamma) m SimplexCategoryᵒᵖ).map f.op)
  have h := (hoPullbackFunctor.fst ((byLength ⋙ asCells).map (gridProj Z))
    ((byLength ⋙ asCells).map (strictBase Z))).naturality v
  rw [asCells_byLength_map_length] at h
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans ?_ h
  refine congrArg (· ≫ _) ?_
  simp [basePinned, Prod.sectL, Prod.sectR, v]

/-- The objects of the base pinned levels in the décalages. -/
abbrev objectValue : ((basePinned Z).obj (m : SegalGamma)).obj (op ⦋0⦌) ⟶
    gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  (basePinnedIso Z m ⦋0⦌).hom ≫ pinnedMap Z (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _)) ≫ hoPullbackFunctor.fst _ _

/-- The pinned starts of the horizontal edges. -/
abbrev zeroPin : (Functor.const _).obj
    ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj (op (zeroIndex 2))) ⟶
      gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  (zeroDegeneracies 2).app (gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌))

/-- Horizontal edges with the start and the base pinned. -/
abbrev horPinned : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (pinnedVertex Z m 0) (zeroPin Z m)

/-- Vertical edges with the end pinned. -/
abbrev verPinned : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (verticalVertex Z m 1) (zeroPin Z m)

/-- The ends of an edge in the objects of the décalages. -/
abbrev endValues : ((basePinned Z).obj (m : SegalGamma)).obj (op ⦋1⦌) ⟶
    gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) ⋙ vertexPower.obj (op ⦋1⦌) :=
  ((vertexMaps 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌) ≫
    Functor.whiskerRight (objectValue Z m) (vertexPower.obj (op ⦋1⦌))

/-- The edges with both ends pinned in the objects of the décalages. -/
abbrev edgePinned : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (endValues Z m) (Functor.whiskerRight (zeroPin Z m) (vertexPower.obj (op ⦋1⦌)))

/-- The levels of length one, with the pins read in the objects of the décalages. -/
def levelsEdgePinned : ((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ edgePinned Z m :=
  (restrictObjectsLevelIso ((basePinned Z).obj (m : SegalGamma)) (op ⦋1⦌)).hom ≫
    pinsMap (((vertexMaps 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌))
      (objectValue Z m)

/-- A vertex of an edge in the objects of the décalages. -/
theorem map_objectValue (v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (hv : Codiagonal.IsBelow v v)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((basePinned Z).obj (m : SegalGamma)).map v.op).app q ≫ (objectValue Z m).app q =
      (basePinnedIso Z m ⦋1⦌).hom.app q ≫
        (hoPullbackFunctor.fst (projValue Z (totalEval m ⦋1⦌))
          (strictValue Z (totalEval m ⦋1⦌))).app q ≫
          (gridValueMap Z Codiagonal.decalageFunctor (restrictNat m v v hv)).app q := by
  have e : (objectValue Z m).app q = ((basePinnedIso Z m ⦋0⦌).hom.app q ≫
      (hoPullbackFunctor.fst (projValue Z (totalEval m ⦋0⦌))
        (strictValue Z (totalEval m ⦋0⦌))).app q) ≫
      (gridValueMap Z Codiagonal.decalageFunctor
        (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _))).app q :=
    (congrArg (_ ≫ ·) (pinnedMap_fst Z _ q)).trans (Category.assoc _ _ _).symm
  rw [e]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (basePinned_map_fst Z m v q)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))))
  exact (Codiagonal.map_restrict _ _ _ (Codiagonal.isBelow_point _ _)).trans
    (Codiagonal.restrict_congr (Category.id_comp _) (Category.id_comp _) _)

/-- A vertex map followed by a projection is the map at the vertex. -/
theorem vertexMaps_powerProj_app (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
    {X : NUpleSimplicialSpace.{0} 2} (f : S.obj (op ⦋0⦌) ⟶ X) (i : Fin 2)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((((vertexMaps 2).app S).app (op ⦋1⦌) ≫ Functor.whiskerRight f (vertexPower.obj (op ⦋1⦌))) ≫
        Functor.whiskerLeft X (powerProj i)).app q =
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app q ≫ f.app q :=
  rfl

/-- The vertex of an edge at the start is the start of its horizontal edge. -/
theorem endValues_zero :
    endValues Z m ≫ Functor.whiskerLeft _ (powerProj 0) =
      ((basePinnedIso Z m ⦋1⦌).hom ≫ pinnedHor Z m) ≫ pinnedVertex Z m 0 := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (vertexMaps_powerProj_app _ (objectValue Z m) 0 q).trans ?_
  refine (map_objectValue Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _) q).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinnedMap_fst Z (restrictNat m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Codiagonal.isBelow_const_zero _ _)) q)).trans (Category.assoc _ _ _))).symm)
  exact congrArg (_ ≫ ·) ((Codiagonal.restrict_congr (Category.comp_id _).symm
    (Category.id_comp _).symm _).trans
      (Codiagonal.restrict_levMap _ _ (Codiagonal.isBelow_const_zero _ _) _ _).symm)

/-- The vertex of an edge at the end is the end of its vertical edge. -/
theorem endValues_one :
    endValues Z m ≫ Functor.whiskerLeft _ (powerProj 1) =
      ((basePinnedIso Z m ⦋1⦌).hom ≫ pinnedVer Z m) ≫ verticalVertex Z m 1 := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (vertexMaps_powerProj_app _ (objectValue Z m) 1 q).trans ?_
  refine (map_objectValue Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (Codiagonal.isBelow_const_last (n := 1) _ _) q).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((Codiagonal.restrict_congr (Category.id_comp _).symm
    (Category.comp_id _).symm _).trans
      (Codiagonal.restrict_levMap _ _ (Codiagonal.isBelow_const_last _ _) _ _).symm)

/-- The pinned horizontal edge of a pinned edge. -/
abbrev edgeHor : edgePinned Z m ⟶ horPinned Z m :=
  hoPullbackFunctor.map ((basePinnedIso Z m ⦋1⦌).hom ≫ pinnedHor Z m)
    (Functor.whiskerLeft _ (powerProj 0)) (Functor.whiskerLeft _ (powerProj 0))
    (endValues_zero Z m) (NatTrans.ext (funext fun _ ↦ vertexPower.map_π _ 0))

/-- The pinned vertical edge of a pinned edge. -/
abbrev edgeVer : edgePinned Z m ⟶ verPinned Z m :=
  hoPullbackFunctor.map ((basePinnedIso Z m ⦋1⦌).hom ≫ pinnedVer Z m)
    (Functor.whiskerLeft _ (powerProj 1)) (Functor.whiskerLeft _ (powerProj 1))
    (endValues_one Z m) (NatTrans.ext (funext fun _ ↦ vertexPower.map_π _ 1))

/-- The end of a pinned horizontal edge. -/
abbrev horEnd : horPinned Z m ⟶ gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  hoPullbackFunctor.fst _ _ ≫ pinnedVertex Z m 1

/-- The start of a pinned vertical edge. -/
abbrev verStart : verPinned Z m ⟶ gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌) :=
  hoPullbackFunctor.fst _ _ ≫ verticalVertex Z m 0

/-- The pinned horizontal edge of an edge of the levels. -/
abbrev toPinnedHor : ((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ horPinned Z m :=
  levelsEdgePinned Z m ≫ edgeHor Z m

/-- The end of the second grid direction. -/
abbrev endStep (r : SimplexCategory) :
    op (pairIndex r ⦋1⦌) ⟶ op (pairIndex r ⦋0⦌) :=
  (pairHom (𝟙 r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op

/-- The unit square of a diagram over grids moving with one which is constant in the first grid
direction. -/
theorem isCornerPullback_of_moves (T P : NUpleSimplicialSpace.{0} 2) (τ : T ⟶ P)
    (hT : ∀ q, SSet.KanComplex (T.obj q)) (hP : ∀ q, SSet.KanComplex (P.obj q))
    (h₁ : IsHomotopyPullback (T.map (endStep ⦋1⦌)) (τ.app (op (pairIndex ⦋1⦌ ⦋1⦌)))
      (τ.app (op (pairIndex ⦋1⦌ ⦋0⦌))) (P.map (endStep ⦋1⦌)))
    (h₀ : IsHomotopyPullback (T.map (endStep ⦋0⦌)) (τ.app (op (pairIndex ⦋0⦌ ⦋1⦌)))
      (τ.app (op (pairIndex ⦋0⦌ ⦋0⦌))) (P.map (endStep ⦋0⦌)))
    (hu : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q'),
      IsIso (Codiagonal.colLevels.map u.unop) → IsWeakEquivalence (P.map u)) :
    IsCornerPullback T ⦋1⦌ ⦋1⦌ := by
  let u (s : SimplexCategory) : op (pairIndex ⦋1⦌ s) ⟶ op (pairIndex ⦋0⦌ s) :=
    (pairHom (first ⦋1⦌) (𝟙 s)).op
  have hi : ∀ s, IsIso (Codiagonal.colLevels.map (u s).unop) := fun s ↦ by
    refine (isIso_pi_iff _).2 fun j ↦ ?_
    fin_cases j
    · exact inferInstanceAs (IsIso (𝟙 _))
    · exact inferInstanceAs (IsIso (𝟙 _))
  exact isHomotopyPullback_of_moves T P τ hT hP (endStep ⦋1⦌) (endStep ⦋0⦌) (u ⦋1⦌) (u ⦋0⦌)
    (by simp only [endStep, u, ← op_comp, Codiagonal.pairHom_comp, Category.id_comp,
      Category.comp_id]) h₁ h₀ (hu _ (hi _)) (hu _ (hi _))

variable {Z} {m} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The levels of the décalages over the grids are Kan complexes. -/
theorem kanComplex_gridDecalage (a b : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m a b)).obj q) :=
  kanComplex_levelEval a b _ (isTarget_gridDecalage hZ hZ' q)

/-- The objects of the base pinned levels are those of the décalages. -/
theorem isWeakEquivalence_objectValue (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((objectValue Z m).app q) := by
  have hr : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsIso
      ((restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).app C) :=
    fun C ↦ Codiagonal.isIso_restrict_zero C m
  refine (isWeakEquivalence_of_isIso ((basePinnedIso Z m ⦋0⦌).hom.app q)).comp
    (IsWeakEquivalence.comp ?_ (isWeakEquivalence_pinnedFst hZ hZ' ⦋0⦌ q))
  have : IsIso ((gridValueMap Z Codiagonal.decalageFunctor (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (Codiagonal.isBelow_point _ _))).app q) := hr _
  have : IsIso ((gridValueMap Z rowsConstant (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (Codiagonal.isBelow_point _ _))).app q) := hr _
  have : IsIso ((Functor.whiskerLeft Codiagonal.colLevels.op (gridValueMap Z rowsConstant
      (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)))).app q) := hr _
  exact @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _
    (NatTrans.congr_app (projValue_naturality Z (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (Codiagonal.isBelow_point _ _))) q)
    (NatTrans.congr_app (strictValue_naturality Z (restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (Codiagonal.isBelow_point _ _))) q))

/-- The levels of length one are those with the pins read in the objects of the décalages. -/
theorem isWeakEquivalence_levelsEdgePinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((levelsEdgePinned Z m).app q) := by
  exact (@isWeakEquivalence_of_isIso _ _ _ ((restrictObjectsLevelIso
      ((basePinned Z).obj (m : SegalGamma)) (op ⦋1⦌)).app q).isIso_hom).comp
    (isWeakEquivalence_pinsMap _ _ (kanComplex_basePinned hZ hZ' _ _)
      (kanComplex_basePinned hZ hZ' _ _) (kanComplex_gridDecalage hZ hZ' _ _)
      (isWeakEquivalence_objectValue hZ hZ') q)

/-- The pinned horizontal edges are Kan complexes. -/
theorem kanComplex_horPinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((horPinned Z m).obj q) :=
  have := kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval (m := m) ⦋1⦌ ⦋0⦌) q
  have : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj q) :=
    kanComplex_gridDecalage hZ hZ' _ _ q
  have : SSet.KanComplex (((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
        (op (zeroIndex 2)))).obj q) :=
    kanComplex_gridDecalage hZ hZ' _ _ _
  kanComplex_hoPullback _ _

/-- The pinned vertical edges are Kan complexes. -/
theorem kanComplex_verPinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((verPinned Z m).obj q) :=
  have : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋1⦌)).obj q) :=
    kanComplex_gridDecalage hZ hZ' _ _ q
  have : SSet.KanComplex ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj q) :=
    kanComplex_gridDecalage hZ hZ' _ _ q
  have : SSet.KanComplex (((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
        (op (zeroIndex 2)))).obj q) :=
    kanComplex_gridDecalage hZ hZ' _ _ _
  kanComplex_hoPullback _ _

/-- The edges with pinned ends are Kan complexes. -/
theorem kanComplex_edgePinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((edgePinned Z m).obj q) :=
  have := kanComplex_basePinned hZ hZ' (m : SegalGamma) (op ⦋1⦌) q
  have := kanComplex_gridDecalage (m := m) hZ hZ' ⦋0⦌ ⦋0⦌ q
  have := kanComplex_gridDecalage (m := m) hZ hZ' ⦋0⦌ ⦋0⦌ (op (zeroIndex 2))
  @kanComplex_hoPullback _ _ _ _ _ ‹_›
    (kanComplex_vertexPower (op ⦋1⦌)
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj (op (zeroIndex 2))))
    (kanComplex_vertexPower (op ⦋1⦌)
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj q))

/-- **An edge of the levels is a pinned horizontal edge followed by a pinned vertical edge.** -/
theorem isHomotopyPullback_edgePinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((edgeHor Z m).app q) ((edgeVer Z m).app q) ((horEnd Z m).app q)
      ((verStart Z m).app q) := by
  have := kanComplex_basePinned hZ hZ' (m : SegalGamma) (op ⦋1⦌) q
  have := kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval (m := m) ⦋1⦌ ⦋0⦌) q
  have hD := kanComplex_gridDecalage (m := m) hZ hZ'
  have := hD ⦋0⦌ ⦋0⦌ q; have := hD ⦋0⦌ ⦋1⦌ q; have := hD ⦋0⦌ ⦋0⦌ (op (zeroIndex 2))
  have hc : ∀ k, SSet.KanComplex (((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
        (op (zeroIndex 2)))).obj k) := fun _ ↦ kanComplex_gridDecalage hZ hZ' _ _ _
  have := hc q
  have h := isHomotopyPullback_pinnedEdge (m := m) hZ hZ' q
  have hU : IsHomotopyPullback ((basePinnedIso Z m ⦋1⦌).hom.app q ≫ (pinnedHor Z m).app q)
      ((basePinnedIso Z m ⦋1⦌).hom.app q ≫ (pinnedVer Z m).app q)
      ((pinnedVertex Z m 1).app q) ((verticalVertex Z m 0).app q) := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence
      (isWeakEquivalence_of_isIso ((basePinnedIso Z m ⦋1⦌).hom.app q)) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) (Category.comp_id _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ h.w).2 h
    rw [Category.assoc, Category.assoc, h.w]
  exact isHomotopyPullback_pairPins hU (ends := (endValues Z m).app q)
    (NatTrans.congr_app (endValues_zero Z m) q) (NatTrans.congr_app (endValues_one Z m) q)
    ((zeroPin Z m).app q)

/-- Maps of grids fixing the strict grid fix the pinned horizontal edges up to equivalence. -/
theorem isWeakEquivalence_horPinned_map {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (Codiagonal.colLevels.map u.unop)] : IsWeakEquivalence ((horPinned Z m).map u) := by
  have := kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval (m := m) ⦋1⦌ ⦋0⦌) q
  have := kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval (m := m) ⦋1⦌ ⦋0⦌) q'
  have hD := kanComplex_gridDecalage (m := m) hZ hZ' ⦋0⦌ ⦋0⦌
  have := hD q; have := hD q'; have := hD (op (zeroIndex 2))
  have hc : ∀ k, SSet.KanComplex (((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
        (op (zeroIndex 2)))).obj k) := fun _ ↦ kanComplex_gridDecalage hZ hZ' _ _ _
  have := hc q; have := hc q'
  exact isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
    (isHomotopyPullback_pinnedSource (m := m) hZ hZ' u) ((zeroPin Z m).naturality u).symm

/-- Pinned vertical edges move along the end of the second grid direction with their starts, when
squares with a degenerate end are composable pairs. -/
theorem isHomotopyPullback_verStart (r : SimplexCategory)
    (hkey : IsHomotopyPullback
      (hoPullback.fst ((verticalVertex Z m 1).app (op (pairIndex r ⦋1⦌)))
          ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map
            (pairHom (𝟙 r) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) ≫
        (verticalVertex Z m 0).app (op (pairIndex r ⦋1⦌)))
      (hoPullback.fst ((verticalVertex Z m 1).app (op (pairIndex r ⦋1⦌)))
          ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map
            (pairHom (𝟙 r) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) ≫
        (gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋1⦌)).map (endStep r))
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map (endStep r))
      ((verticalVertex Z m 0).app (op (pairIndex r ⦋0⦌)))) :
    IsHomotopyPullback ((verStart Z m).app (op (pairIndex r ⦋1⦌)))
      ((verPinned Z m).map (endStep r))
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map (endStep r))
      ((verStart Z m).app (op (pairIndex r ⦋0⦌))) := by
  let M := gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)
  let deg : op (pairIndex r ⦋0⦌) ⟶ op (pairIndex r ⦋1⦌) :=
    (pairHom (𝟙 r) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op
  have hD := kanComplex_gridDecalage (m := m) hZ hZ'
  have := hD ⦋0⦌ ⦋0⦌ (op (pairIndex r ⦋1⦌)); have := hD ⦋0⦌ ⦋0⦌ (op (pairIndex r ⦋0⦌))
  have := hD ⦋0⦌ ⦋1⦌ (op (pairIndex r ⦋1⦌)); have := hD ⦋0⦌ ⦋1⦌ (op (pairIndex r ⦋0⦌))
  have := hD ⦋0⦌ ⦋0⦌ (op (zeroIndex 2))
  have hc : ∀ k, SSet.KanComplex (((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj
      ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj
        (op (zeroIndex 2)))).obj k) := fun _ ↦ kanComplex_gridDecalage hZ hZ' _ _ _
  have := hc (op (pairIndex r ⦋1⦌)); have := hc (op (pairIndex r ⦋0⦌))
  have := kanComplex_hoPullback ((verticalVertex Z m 1).app (op (pairIndex r ⦋0⦌)))
    ((zeroPin Z m).app (op (pairIndex r ⦋0⦌)))
  have := kanComplex_hoPullback ((verticalVertex Z m 1).app (op (pairIndex r ⦋1⦌)))
    ((gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map deg)
  have hσ : M.map deg ≫ M.map (endStep r) = 𝟙 _ := by
    rw [← M.map_comp, ← op_comp, Codiagonal.pairHom_comp, Category.id_comp,
      SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ _) (𝟙 _),
      Codiagonal.pairHom_id, op_id, CategoryTheory.Functor.map_id]
  have hC := isHomotopyPullback_restPins (w := (verticalVertex Z m 1).app (op (pairIndex r ⦋1⦌)))
    (w' := (verticalVertex Z m 1).app (op (pairIndex r ⦋0⦌))) (σ := M.map deg)
    (rV := (gridValue Z Codiagonal.decalageFunctor (levelEval m ⦋0⦌ ⦋1⦌)).map (endStep r))
    (rM := M.map (endStep r)) (o := (zeroPin Z m).app (op (pairIndex r ⦋1⦌)))
    (o' := (zeroPin Z m).app (op (pairIndex r ⦋0⦌))) ((verticalVertex Z m 1).naturality _).symm
    hσ ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      ((zeroPin Z m).naturality deg))) ((zeroPin Z m).naturality (endStep r)).symm
  have h := (IsHomotopyPullback.paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hkey)
    ((isHomotopyPullback_flip_iff _ _ _ _).1 hC).w).2 ((isHomotopyPullback_flip_iff _ _ _ _).1 hC)
  rw [← Category.assoc, hoPullback.map_fst, Category.comp_id] at h
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 h

/-- **Along the end of the second grid direction the levels move with their pinned horizontal
edges.** -/
theorem isHomotopyPullback_levels_endStep (r : SimplexCategory) :
    IsHomotopyPullback ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).map (endStep r))
      ((toPinnedHor Z m).app (op (pairIndex r ⦋1⦌))) ((toPinnedHor Z m).app (op (pairIndex r ⦋0⦌)))
      ((horPinned Z m).map (endStep r)) := by
  have hM := kanComplex_gridDecalage (m := m) hZ hZ' ⦋0⦌ ⦋0⦌
  have := hM (op (pairIndex r ⦋1⦌)); have := hM (op (pairIndex r ⦋0⦌))
  have := kanComplex_horPinned (m := m) hZ hZ' (op (pairIndex r ⦋1⦌))
  have := kanComplex_horPinned (m := m) hZ hZ' (op (pairIndex r ⦋0⦌))
  have := kanComplex_verPinned (m := m) hZ hZ' (op (pairIndex r ⦋1⦌))
  have := kanComplex_verPinned (m := m) hZ hZ' (op (pairIndex r ⦋0⦌))
  have := kanComplex_edgePinned (m := m) hZ hZ' (op (pairIndex r ⦋0⦌))
  have hkey := isHomotopyPullback_modelEdges (m := m) (r := r)
    (G := gridPower Z ⋙ Codiagonal.decalageFunctor) (isTarget_gridDecalage hZ hZ')
    (hasEdgesPullback_decalage hZ hZ')
  have hV := isHomotopyPullback_verStart hZ hZ' r hkey
  have h₁ := (hV.paste_iff (isHomotopyPullback_edgePinned hZ hZ' _).w).2
    (isHomotopyPullback_edgePinned (m := m) hZ hZ' (op (pairIndex r ⦋1⦌)))
  rw [← (edgeVer Z m).naturality, ← (horEnd Z m).naturality] at h₁
  have h₂ := (isHomotopyPullback_flip_iff _ _ _ _).1
    (((isHomotopyPullback_edgePinned (m := m) hZ hZ' (op (pairIndex r ⦋0⦌))).paste_iff
      ((edgeHor Z m).naturality (endStep r)).symm).1 h₁)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_levelsEdgePinned hZ hZ' _) (isWeakEquivalence_levelsEdgePinned hZ hZ' _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    ((levelsEdgePinned Z m).naturality (endStep r)) (Category.comp_id _)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((toPinnedHor Z m).naturality (endStep r)) h₂.w).2 h₂

/-- The levels of length one are Kan complexes. -/
theorem kanComplex_levels_one (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)).obj q) :=
  kanComplex_restrictObjects_obj_obj ((basePinned Z).obj (m : SegalGamma))
    (kanComplex_basePinned hZ hZ' (m : SegalGamma)) (op ⦋1⦌) q

/-- The unit squares of the levels of length one are cartesian. -/
theorem isCornerPullback_levels_one :
    IsCornerPullback (((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma)) ⦋1⦌ ⦋1⦌ :=
  isCornerPullback_of_moves _ _ (toPinnedHor Z m) (kanComplex_levels_one hZ hZ')
    (kanComplex_horPinned hZ hZ') (isHomotopyPullback_levels_endStep hZ hZ' ⦋1⦌)
    (isHomotopyPullback_levels_endStep hZ hZ' ⦋0⦌) fun u hu ↦
      @isWeakEquivalence_horPinned_map Z m hZ hZ' _ _ u hu

/-- **The levels of the two-level lax coslice are cartesian.** -/
theorem isCartesian_levels (n : SimplexCategoryᵒᵖ) : IsCartesian ((levels Z).obj n) :=
  isCartesian_of_isSegalSpace_cells (isTarget_levels hZ hZ')
    (isSegalSpace_cells_levels hZ hZ') isEssentiallyConstant_levels_zero
    (fun _ ↦ isCornerPullback_levels_one hZ hZ') n

end FusionFieldTheory.CosliceTwo
