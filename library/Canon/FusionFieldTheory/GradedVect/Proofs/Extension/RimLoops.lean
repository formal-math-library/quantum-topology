/-
Paths of squares whose boundary does not move.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DoubleLoops
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.Contractible

/-!
# Paths of squares relative to the whole boundary

In an injectively fibrant complete diagram of dimension two a square and a second one with the
same boundary are joined by a path which is constant on the boundary as soon as some path joins
them which is constant on one side of the first direction, and the loops of the edges with given
ends at the other side are connected: the sides of the second direction carry no information, as
restriction to a start of them is a weak equivalence.

* `FusionFieldTheory.Extension.exists_edge_const_image`: the descent along a fibration.
* `FusionFieldTheory.Extension.loopsConnected_fibrePoint_of_π₀_eq`: moving the point of a
  homotopy fibre.
* `FusionFieldTheory.Extension.exists_edge_squareBoundary`: the statement on squares.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen CobordismLow
open HigherCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Converse (LoopsConnected loopsConnected_iff_of_isWeakEquivalence
  π₀_mk_eq_of_fibre π₀_mk_interval)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

section Fibre

variable {X M T : SSet.{0}} [SSet.KanComplex T]

/-- **Descent along a fibration.** A path of the total space over a loop of `T` at `τ` can be
replaced by an edge with constant image when the loops of `T` at `τ` are connected. -/
theorem exists_edge_const_image (q : X ⟶ M) [Fibration q] (i : T ⟶ M) {τ : T _⦋0⦌}
    (hτ : LoopsConnected T τ) {x x' : X _⦋0⦌} (R : Δ[1] ⟶ X) (S : Δ[1] ⟶ T)
    (w : R ≫ q = S ≫ i) (hx : intervalVertex 0 ≫ R = SSet.const x)
    (hx' : intervalVertex 1 ≫ R = SSet.const x') (hs : intervalVertex 0 ≫ S = SSet.const τ)
    (hs' : intervalVertex 1 ≫ S = SSet.const τ) :
    ∃ e : SSet.Edge x x', q.app (op ⦋1⦌) e.edge = M.σ 0 (q.app (op ⦋0⦌) x) := by
  have hp := IsPullback.of_hasPullback q i
  have : Fibration (pullback.snd q i) := fibration_of_isPullback hp
  have : SSet.KanComplex (pullback q i) := isFibrant_of_fibration (pullback.snd q i)
  have hp' : IsPullback (pullback.fst (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T))
      (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
      (pullback.snd (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T))]
    exact IsPullback.of_hasPullback _ _
  have wend : ∀ (j : Fin 2), (intervalVertex j ≫ pullback.lift R S w) ≫ pullback.snd q i =
      𝟙 _ ≫ SSet.const τ := fun j ↦ by
    rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    fin_cases j
    exacts [hs, hs']
  let a : Fin 2 → (pullback (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T)) _⦋0⦌ := fun j ↦
    SSet.yonedaEquiv (pullback.lift (intervalVertex j ≫ pullback.lift R S w) (𝟙 _) (wend j))
  have ha : ∀ j, (pullback.fst (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T)).app (op ⦋0⦌) (a j) =
      SSet.yonedaEquiv (intervalVertex j ≫ pullback.lift R S w) := fun j ↦ by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  have h : SSet.π₀.mk (a 0) = SSet.π₀.mk (a 1) :=
    π₀_mk_eq_of_fibre hp' hτ (by rw [ha, ha]; exact π₀_mk_interval _)
  have : Fibration (pullback.snd (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T)) :=
    isFibrant_of_fibration (pullback.snd (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let f := pullback.fst (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T) ≫ pullback.fst q i
  have hend : ∀ j, f.app (op ⦋0⦌) (a j) = SSet.yonedaEquiv (intervalVertex j ≫ R) := fun j ↦ by
    rw [← SSet.yonedaEquiv_comp]
    simp only [f, ← Category.assoc, pullback.lift_fst]
    rw [Category.assoc, pullback.lift_fst]
  let γ' := γ.map f
  refine ⟨SSet.Edge.mk γ'.edge
    (γ'.src_eq.trans ((hend 0).trans (by rw [hx, SSet.yonedaEquiv_const])))
    (γ'.tgt_eq.trans ((hend 1).trans (by rw [hx', SSet.yonedaEquiv_const]))), ?_⟩
  have hq : f ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const τ ≫ i := by
    rw [show f ≫ q = _ from Category.assoc _ _ _, pullback.condition, pullback.condition_assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (pullback.snd _ _)
        (SSet.stdSimplex.isTerminalObj₀.from _)]
  have hv : ∀ {l : SimplexCategoryᵒᵖ}
      (z : (pullback (pullback.snd q i) (SSet.const τ : Δ[0] ⟶ T)).obj l),
      q.app l (f.app l z) = M.map (l.unop.const ⦋0⦌ 0).op (i.app (op ⦋0⦌) τ) := fun {l} z ↦ by
    rw [← NatTrans.comp_app_apply, hq, SSet.const_comp, SSet.comp_const]
    rfl
  have hxτ : q.app (op ⦋0⦌) x = i.app (op ⦋0⦌) τ := by
    have := congrArg (intervalVertex 0 ≫ ·) w
    simp only [← Category.assoc, hx, hs, SSet.const_comp] at this
    exact eq_of_const_eq this
  rw [hxτ]
  exact (hv γ.edge).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ M.map θ.op (i.app (op ⦋0⦌) τ))
    (Subsingleton.elim _ _))

end Fibre

/-- The loops of a space weakly equivalent to a point are connected. -/
theorem loopsConnected_of_isWeakEquivalence_from {K : SSet.{0}} [SSet.KanComplex K] (e : K _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from K)) :
    LoopsConnected K e := by
  have := kanComplex_stdSimplex_zero.{0}
  refine (loopsConnected_iff_of_isWeakEquivalence _ h rfl).2 ⟨fun c d ↦ ?_⟩
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
  exact MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The point with constant path of the homotopy fibre over the image of a vertex. -/
abbrev fibrePoint {A B : SSet.{0}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (hoPullback f (SSet.const (f.app (op ⦋0⦌) a) : Δ[0] ⟶ B)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const a) (b := 𝟙 _)
    (by rw [SSet.const_comp, Category.id_comp]))

/-- **Moving the point of a homotopy fibre.** Connectedness of the loops of the homotopy fibres
at the points with constant paths depends only on the component of the vertex. -/
theorem loopsConnected_fibrePoint_of_π₀_eq {A B : SSet.{0}} [SSet.KanComplex A]
    [SSet.KanComplex B] (f : A ⟶ B) {a a' : A _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk a')
    (hL : LoopsConnected _ (fibrePoint f a)) : LoopsConnected _ (fibrePoint f a') := by
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge a a').2 (nonempty_edge_of_π₀_mk_eq _ h)
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_pathSpace A
  have := kanComplex_pathSpace B
  let F := (ihom (Δ[1] : SSet.{0})).map f
  let φ (j : Fin 2) (v : A _⦋0⦌) (hv : c ≫ pathSpace.ev A j = SSet.const v) :
      hoPullback F (c ≫ F) ⟶ hoPullback f (SSet.const (f.app (op ⦋0⦌) v) : Δ[0] ⟶ B) :=
    hoPullback.map (pathSpace.ev A j) (𝟙 _) (pathSpace.ev B j) (pathSpace.map_ev f j) (by
      rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hv, SSet.const_comp,
        Category.id_comp])
  let P : (hoPullback F (c ≫ F)) _⦋0⦌ :=
    SSet.yonedaEquiv (hoPullback.lift (a := c) (b := 𝟙 _) (Category.id_comp _).symm)
  have := kanComplex_hoPullback F (c ≫ F)
  have hφ : ∀ j v hv, LoopsConnected _ P ↔ LoopsConnected _ (fibrePoint f v) := fun j v hv ↦ by
    have := kanComplex_hoPullback f (SSet.const (f.app (op ⦋0⦌) v) : Δ[0] ⟶ B)
    refine loopsConnected_iff_of_isWeakEquivalence (φ j v hv)
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_pathSpace_ev A j)
        (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev B j) _ _) ?_
    rw [← SSet.yonedaEquiv_comp, hoPullback.lift_map]
    exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ hv (Category.comp_id _))
  exact (hφ 1 a' h₁).1 ((hφ 0 a h₀).2 hL)

section Square

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The start of an edge of the second direction. -/
abbrev columnStart (Z : Local.Diagram 2) :
    (diagramCells Z _⦋0⦌) _⦋1⦌ ⟶ (diagramCells Z _⦋0⦌) _⦋0⦌ :=
  (diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op

include hZ in
/-- The start of an edge of the second direction over a vertex is a weak equivalence. -/
theorem isWeakEquivalence_columnStart : HigherCat.IsWeakEquivalence (columnStart Z) := by
  let X := (Functor.curry.obj Z).obj (1 : ℕ)
  have hc := (hZ.2 (1 : ℕ)).1.2 (0 : Fin 2) (cellIndex 0 1)
  let a : cellIndex 0 0 ⟶ cellIndex 0 1 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌))
  let G := freezeFunctor (0 : Fin 2) (cellIndex 0 1)
  have ey : G.obj (zeroIndex 2) = zeroIndex 2 := funext fun i => by fin_cases i <;> rfl
  have ez : G.obj (cellIndex 0 1) = cellIndex 0 1 :=
    funext fun i => by fin_cases i <;> rfl
  have h : HigherCat.IsWeakEquivalence (X.map (toZero (cellIndex 0 1)).op) := by
    have h₀ := hc (cellIndex 0 1)
    rw [show toZero (cellIndex 0 1) = eqToHom ez.symm ≫
        G.map (toZero (cellIndex 0 1)) ≫ eqToHom ey from
      hom_zeroIndex_ext _ _, op_comp, op_comp, X.map_comp, X.map_comp]
    exact ((isWeakEquivalence_of_isIso _).comp h₀).comp (isWeakEquivalence_of_isIso _)
  refine h.of_comp_left ?_
  have h₀₀ : cellIndex 0 0 = zeroIndex 2 :=
    funext fun i => by fin_cases i <;> rfl
  have e : (toZero (cellIndex 0 1)).op ≫ a.op = (eqToHom h₀₀).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)
  refine (congrArg HigherCat.IsWeakEquivalence ((X.map_comp _ _).symm.trans (congrArg X.map e))).mpr
    (isWeakEquivalence_of_isIso _)

include hF in
/-- The start of an edge of the second direction is a fibration. -/
theorem fibration_columnStart : Fibration (columnStart Z) := by
  let f : Local.Index.mk 1 (cellIndex 0 1) ⟶ Local.Index.mk 1 (cellIndex 0 0) :=
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌)))
  have : Mono (Local.corepMap f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 (by
      intro g g' e
      have e' : f ≫ g = f ≫ g' := e
      refine Prod.ext ((Category.id_comp _).symm.trans
        ((congrArg Prod.fst e').trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext fun i =>
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
      fin_cases i <;> exact Subsingleton.elim (α := Fin 1) _ _)
  have := Canon.mapSpace.fibration_precomp (Local.corepMap f) hF
  have h : Fibration ((valueAt Z (Local.Index.mk 1 (cellIndex 0 1))).inv ≫
      mapSpace.precomp (Local.corepMap f) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom) := inferInstance
  rw [precomp_valueAt, Iso.inv_hom_id_assoc] at h
  exact h

include hF hZ in
/-- **Squares with one boundary.** Two squares with one boundary, joined by a path which is
constant on the first side in the first direction, are joined by an edge constant on the
boundary when the loops of the edges with the ends of the other side are connected at it. -/
theorem exists_edge_squareBoundary {U U' : ((diagramCells Z _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {y : ((diagramCells Z _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (R : (Δ[1] : SSet.{0}) ⟶ (diagramCells Z _⦋1⦌) _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const U) (h₁ : intervalVertex 1 ≫ R = SSet.const U')
    (hy : R ≫ (diagramCells Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const y)
    (hb : (squareBoundary Z).app (op ⦋0⦌) U = (squareBoundary Z).app (op ⦋0⦌) U')
    (hloops : LoopsConnected _ (fibrePoint (squareColumns (diagramCells Z) (op ⦋0⦌))
      (((diagramCells Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U))) :
    ∃ e : SSet.Edge U U', (squareBoundary Z).app (op ⦋1⦌) e.edge =
      (mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z).σ 0
        ((squareBoundary Z).app (op ⦋0⦌) U) := by
  let H := diagramCells Z
  have hK := fun a b => hF.kanComplex_obj (Local.Index.mk 1 (cellIndex a b))
  have k11 : SSet.KanComplex ((H _⦋1⦌) _⦋1⦌) := hK 1 1
  have k10 : SSet.KanComplex ((H _⦋1⦌) _⦋0⦌) := hK 1 0
  have k01 : SSet.KanComplex ((H _⦋0⦌) _⦋1⦌) := hK 0 1
  have k00 : SSet.KanComplex ((H _⦋0⦌) _⦋0⦌) := hK 0 0
  have hKm : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W Z) := fun W ↦
    Canon.mapSpace.kanComplex hF (X := W)
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor ((H _⦋0⦌) _⦋0⦌) ((H _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((H _⦋0⦌) _⦋1⦌) ((H _⦋0⦌) _⦋1⦌)
  have := fibration_squareColumns_objects hF
  have i₁₀ := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 1 0))
  have i₀₁ := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 0 1))
  have := mono_cornerValue Z
  have pb := (mapSpace.isPullback_precomp isPushout_rim Z).flip
  let θ := mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono rim_le)) Z
  have : Fibration θ := Canon.mapSpace.fibration_precomp _ hF
  have := fibration_squareBoundary hF
  have hθ : HigherCat.IsWeakEquivalence θ := (Bridge.isWeakEquivalence_iff _).1
    (isLocal_rim.isWeakEquivalence_precomp_of_fibrant hF
      (Local.isTarget_of_isSymmetricMonoidalComplete hZ))
  -- the starts of the columns are the ends of `y`
  let sv := (squareColumns H (op ⦋0⦌)).app (op ⦋0⦌) y
  let g := columnVertices H ≫ fst _ _
  have : Fibration (columnStart Z) := fibration_columnStart hF
  have : Fibration g := by
    rw [show g = columnStart Z ⊗ₘ columnStart Z from lift_fst _ _]
    exact fibration_tensorHom _ _
  have hg : HigherCat.IsWeakEquivalence g := by
    rw [show g = columnStart Z ⊗ₘ columnStart Z from lift_fst _ _]
    exact isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_columnStart hZ)
      (isWeakEquivalence_columnStart hZ)
  let C : SSet.{0} := pullback g (SSet.const sv : Δ[0] ⟶ _)
  have : Fibration (pullback.snd g (SSet.const sv : Δ[0] ⟶ _)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex C := isFibrant_of_fibration (pullback.snd g (SSet.const sv : Δ[0] ⟶ _))
  have hC : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from C) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from C)
      (pullback.snd g (SSet.const sv : Δ[0] ⟶ _))]
    exact isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback _ _) hg
  -- the rims with first side `y`
  let endC : C ⟶ (H _⦋0⦌) _⦋0⦌ ⊗ (H _⦋0⦌) _⦋0⦌ :=
    pullback.fst g (SSet.const sv) ≫ columnVertices H ≫ snd _ _
  let X₀ : SSet.{0} := pullback (squareColumns H (op ⦋0⦌)) endC
  have : Fibration (pullback.snd (squareColumns H (op ⦋0⦌)) endC) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex X₀ :=
    isFibrant_of_fibration (pullback.snd (squareColumns H (op ⦋0⦌)) endC)
  let rows : X₀ ⟶ (H _⦋1⦌) _⦋0⦌ ⊗ (H _⦋1⦌) _⦋0⦌ :=
    lift (SSet.const y) (pullback.fst _ _)
  let cols : X₀ ⟶ (H _⦋0⦌) _⦋1⦌ ⊗ (H _⦋0⦌) _⦋1⦌ := pullback.snd _ _ ≫ pullback.fst _ _
  have hcorner : rows ≫ edgeVertices H = cols ≫ columnVertices H := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [Category.assoc, pullback.condition (f := g), SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc]
      exact pullback.condition.trans ((Category.assoc _ _ _).symm.trans
        (Category.assoc _ _ _).symm)
  let m : X₀ ⟶ mapSpace (Local.part rim).toDiagram Z := pb.lift
    (rows ≫ @inv _ _ _ _ (pairValue Z (Local.Index.mk 1 (cellIndex 1 0))) i₁₀)
    (cols ≫ @inv _ _ _ _ (pairValue Z (Local.Index.mk 1 (cellIndex 0 1))) i₀₁)
    ((cancel_mono (cornerValue Z)).1 (by
      rw [Category.assoc, Category.assoc, precomp_cornerRows, Category.assoc,
        Category.assoc, precomp_cornerColumns]
      exact (congrArg (rows ≫ ·) (@IsIso.inv_hom_id_assoc _ _ _ _ _ i₁₀ _ _)).trans
        (hcorner.trans (congrArg (cols ≫ ·) (@IsIso.inv_hom_id_assoc _ _ _ _ _ i₀₁ _ _)).symm)))
  have hR : ∀ {W : SSet.{0}} (S : W ⟶ mapSpace (Local.part
      (Local.boundary 1 Local.unitIndex)).toDiagram Z),
      (S ≫ θ) ≫ mapSpace.precomp rimRows Z ≫ pairValue Z _ = S ≫ boundaryRows Z ∧
        (S ≫ θ) ≫ mapSpace.precomp rimColumns Z ≫ pairValue Z _ = S ≫ boundaryColumns Z := by
    intro W S
    have er : θ ≫ mapSpace.precomp rimRows Z ≫ pairValue Z _ = boundaryRows Z := by
      simp only [θ, pairValue, boundaryRows, comp_lift, sideValue, ← Category.assoc,
        ← Canon.mapSpace.precomp_comp]
      rfl
    have ec : θ ≫ mapSpace.precomp rimColumns Z ≫ pairValue Z _ = boundaryColumns Z := by
      simp only [θ, pairValue, boundaryColumns, comp_lift, sideValue, ← Category.assoc,
        ← Canon.mapSpace.precomp_comp]
      rfl
    exact ⟨(Category.assoc _ _ _).trans (congrArg (S ≫ ·) er),
      (Category.assoc _ _ _).trans (congrArg (S ≫ ·) ec)⟩
  -- the path on the rim
  let q := squareBoundary Z
  have hfst : (R ≫ q) ≫ boundaryRows Z =
      lift (SSet.const y) (R ≫ (H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [Category.assoc, squareBoundary_rows, comp_lift, hy]
  have hcols : R ≫ squareColumns H (op ⦋1⦌) ≫ g =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const sv := by
    rw [← reassoc_of% squareRows_edgeVertices H, tensorHom_fst, lift_fst_assoc, reassoc_of% hy,
      SSet.const_comp, SSet.comp_const]
  let sc : (Δ[1] : SSet.{0}) ⟶ C := pullback.lift (R ≫ squareColumns H (op ⦋1⦌))
    (SSet.stdSimplex.isTerminalObj₀.from _) ((Category.assoc _ _ _).trans hcols)
  let S : (Δ[1] : SSet.{0}) ⟶ X₀ := pullback.lift
    (R ≫ (H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) sc (by
      rw [show sc ≫ endC = _ from (Category.assoc _ _ _).symm, pullback.lift_fst, Category.assoc,
        Category.assoc, ← reassoc_of% squareRows_edgeVertices H, tensorHom_snd, lift_snd_assoc])
  have hS : S ≫ rows = (R ≫ q) ≫ boundaryRows Z ∧ S ≫ cols = (R ≫ q) ≫ boundaryColumns Z := by
    refine ⟨?_, ?_⟩
    · rw [hfst, comp_lift, pullback.lift_fst, SSet.comp_const]
    · rw [Category.assoc, squareBoundary_columns,
        show S ≫ cols = _ from (Category.assoc _ _ _).symm, pullback.lift_snd, pullback.lift_fst]
  have w : R ≫ q ≫ θ = S ≫ m := by
    refine pb.hom_ext ((cancel_mono (pairValue Z _)).1 ?_) ((cancel_mono (pairValue Z _)).1 ?_)
    · simp only [Category.assoc, m, pb.lift_fst_assoc]
      have h := (hR (R ≫ q)).1.trans hS.1.symm
      simp only [Category.assoc] at h
      exact h.trans (congrArg (S ≫ ·) ((congrArg (rows ≫ ·)
        (@IsIso.inv_hom_id _ _ _ _ _ i₁₀)).trans (Category.comp_id _))).symm
    · simp only [Category.assoc, m, pb.lift_snd_assoc]
      have h := (hR (R ≫ q)).2.trans hS.2.symm
      simp only [Category.assoc] at h
      exact h.trans (congrArg (S ≫ ·) ((congrArg (cols ≫ ·)
        (@IsIso.inv_hom_id _ _ _ _ _ i₀₁)).trans (Category.comp_id _))).symm
  -- both ends lie over one point
  have hend : ∀ (v : ((H _⦋1⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2), intervalVertex j ≫ R = SSet.const v →
      ((intervalVertex j ≫ S) ≫ pullback.fst _ _ = SSet.const
          (((H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) v)) ∧
        (intervalVertex j ≫ S) ≫ cols = SSet.const (q.app (op ⦋0⦌) v) ≫ boundaryColumns Z := by
    intro v j hv
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% hv, SSet.const_comp]
    · rw [Category.assoc, hS.2, Category.assoc, reassoc_of% hv, ← Category.assoc (SSet.const v),
        SSet.const_comp]
  obtain ⟨τ, hτ⟩ : ∃ τ, intervalVertex 0 ≫ S = SSet.const τ := ⟨_, eq_const_yonedaEquiv _⟩
  have hrow : ((H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U' =
      ((H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U := by
    have h := congrArg (fun x ↦ (boundaryRows Z).app (op ⦋0⦌) x) hb
    simp only [← NatTrans.comp_app_apply, squareBoundary_rows] at h
    exact (congrArg Prod.snd h).symm
  have hτ' : intervalVertex 1 ≫ S = SSet.const τ := by
    rw [← hτ]
    refine pullback.hom_ext ?_ (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    · rw [(hend U' 1 h₁).1, (hend U 0 h₀).1, hrow]
    · simpa only [Category.assoc, cols] using ((hend U' 1 h₁).2.trans
        ((congrArg (fun x ↦ SSet.const x ≫ boundaryColumns Z) hb.symm).trans (hend U 0 h₀).2.symm))
  -- the loops of the rims are connected
  have hL : LoopsConnected X₀ τ := by
    let t := ((H _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U
    let β : Δ[0] ⟶ C := SSet.const τ ≫ pullback.snd _ _
    have hβ : β ≫ endC = SSet.const ((squareColumns H (op ⦋0⦌)).app (op ⦋0⦌) t) := by
      rw [Category.assoc, ← pullback.condition (f := squareColumns H (op ⦋0⦌)), ← hτ,
        ← Category.assoc, (hend U 0 h₀).1, SSet.const_comp]
    have := kanComplex_hoPullback (squareColumns H (op ⦋0⦌))
      (SSet.const ((squareColumns H (op ⦋0⦌)).app (op ⦋0⦌) t) : Δ[0] ⟶ _)
    have := kanComplex_hoPullback (squareColumns H (op ⦋0⦌)) endC
    have hβw : HigherCat.IsWeakEquivalence β := by
      refine hC.of_comp_right ?_
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (β ≫ _) (𝟙 _)]
      exact isWeakEquivalence_id _
    let e := (IsPullback.of_hasPullback (squareColumns H (op ⦋0⦌)) endC)
    refine (loopsConnected_iff_of_isWeakEquivalence _
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst e) rfl).2 ?_
    refine (loopsConnected_iff_of_isWeakEquivalence
      (hoPullback.map (f := squareColumns H (op ⦋0⦌)) (g := SSet.const _)
        (f' := squareColumns H (op ⦋0⦌)) (g' := endC) (𝟙 _) β (𝟙 _) (by simp) (by
          rw [Category.comp_id, hβ]))
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hβw
        (isWeakEquivalence_id _) _ _) ?_).1 hloops
    rw [← SSet.yonedaEquiv_comp, hoPullback.lift_map]
    refine (congrArg SSet.yonedaEquiv ?_).trans ((SSet.yonedaEquiv_comp (SSet.const τ) _).trans
      (congrArg _ (SSet.yonedaEquiv_const τ)))
    rw [hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ?_
    · rw [Category.comp_id, ← hτ, (hend U 0 h₀).1]
    · rw [Category.id_comp]
  have := hKm (Local.part rim).toDiagram
  have := hKm (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram
  obtain ⟨e, he⟩ := exists_edge_const_image (q ≫ θ) m hL R S w h₀ h₁ hτ hτ'
  -- the faces without labels add nothing
  let x := θ.app (op ⦋0⦌) (q.app (op ⦋0⦌) U)
  let T : SSet.{0} := pullback θ (SSet.const x : Δ[0] ⟶ _)
  have : Fibration (pullback.snd θ (SSet.const x : Δ[0] ⟶ _)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex T := isFibrant_of_fibration (pullback.snd θ (SSet.const x : Δ[0] ⟶ _))
  have hT : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from T) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from T)
      (pullback.snd θ (SSet.const x : Δ[0] ⟶ _))]
    exact isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback _ _) hθ
  let S' : (Δ[1] : SSet.{0}) ⟶ T := pullback.lift (SSet.yonedaEquiv.symm e.edge ≫ q)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, SSet.comp_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
      exact congrArg (fun θ' : ⦋1⦌ ⟶ ⦋0⦌ ↦ (mapSpace _ Z).map θ'.op x) (Subsingleton.elim _ _))
  obtain ⟨τ', hS'⟩ : ∃ τ', intervalVertex 0 ≫ S' = SSet.const τ' := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨e', he'⟩ := exists_edge_const_image q (pullback.fst θ (SSet.const x : Δ[0] ⟶ _))
    (loopsConnected_of_isWeakEquivalence_from τ' hT) (SSet.yonedaEquiv.symm e.edge) S'
    (pullback.lift_fst _ _ _).symm (intervalVertex_zero_comp_edge e)
    (intervalVertex_one_comp_edge e) hS' (by
      rw [← hS']
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        reassoc_of% intervalVertex_zero_comp_edge e, reassoc_of% intervalVertex_one_comp_edge e,
        SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hb.symm)
  exact ⟨e', he'⟩

end Square

end FusionFieldTheory.Extension
