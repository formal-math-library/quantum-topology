/-
Circles of slides along homotopic joins.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LabelLoops

/-!
# Homotopic joins

A reading at a circle depends on the join of values up to homotopy alone: a homotopy of joins,
still at the two ends and at the base point, has a filler over the parameters and the time, whose
reading is a square between the readings at its two ends, still at the base point.  So circles of
slides are carried to those of the image slides as soon as the joins follow the change of label up
to such a homotopy.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller.pathCell_reading_eq`: **readings do not
  depend on the filler.**
* `FusionFieldTheory.CosliceTwo.SquareValues.pathCell_reading_eq_of_homotopy`: **nor on the join
  in its class.**
* `FusionFieldTheory.CosliceTwo.SquareValues.map_circleLoop_of_homotopy`: **images of circles.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y}
  {W : SSet.{0}} {γ : W ⟶ (surfaces Z m z).obj (op ⦋0⦌)} {w₀ : W _⦋0⦌}
  {B B' : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
  {G G' : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
  {hW : IsMarked (pinnedMark (stepSpace Y))} {δ : Δ[1] ⟶ W}

/-- A loop at the base point is constant at both ends. -/
theorem intervalVertex_comp_loop (hδ : ∀ j, pathEnd δ j = w₀) (v : Fin 2) :
    intervalVertex v ≫ δ = SSet.const w₀ :=
  (eq_const_yonedaEquiv _).trans (congrArg SSet.const (hδ v))

/-- A loop at the base point is constant at each end, over any parameters. -/
theorem const_comp_loop (hδ : ∀ j, pathEnd δ j = w₀) {X : SSet.{0}} (j : Fin 2) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : X ⟶ (Δ[1] : SSet.{0})) ≫ δ =
      SSet.const w₀ := by
  rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : X ⟶ (Δ[1] : SSet.{0})) =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex j from (SSet.comp_const _ _).symm,
    Category.assoc, intervalVertex_comp_loop hδ j, SSet.comp_const]

/-- A square of pinned rows still at both sides gives one cell at its other two sides. -/
theorem pathCell_eq_of_square
    (S : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    {b t : Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    (hb : secondEdge 0 ≫ S = b) (ht : secondEdge 1 ≫ S = t) {p : HoPoint (hW.isPinned.segal 1)}
    (hs : ∀ j, firstEdge j ≫ S = SSet.const p.point)
    (b₀ : pathEnd b 0 = p.point) (b₁ : pathEnd b 1 = p.point)
    (t₀ : pathEnd t 0 = p.point) (t₁ : pathEnd t 1 = p.point) :
    HoPoint.pathCell (p := p) (q := p) b b₀ b₁ = HoPoint.pathCell (p := p) (q := p) t t₀ t₁ := by
  have hp : ∀ k, pathEnd (SSet.const p.point : Δ[1] ⟶
      ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) k = p.point := fun k ↦
    pathEnd_eq_of_comp_eq (SSet.comp_const _ _)
  have h := HoPoint.pathCell_comp_pathCell_of_square (hZ := hW.isPinned.segal 1) S hb (hs 1)
    (hs 0) ht b₀ b₁ (hp 0) (hp 1) (hp 0) (hp 1) t₀ t₁
  rw [HoPoint.pathCell_eq_eqToHom rfl rfl] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

namespace IsCircleFiller

/-- The value of the reading at the base point. -/
theorem const_comp_reading (C : V.IsCircleFiller γ w₀ B G) {K : SSet.{0}} {k : K ⟶ W}
    (hk : k = SSet.const w₀) : k ≫ C.reading = SSet.const (C.reading.app (op ⦋0⦌) w₀) := by
  subst hk
  exact SSet.const_comp _ _

/-- The ends of a read loop. -/
theorem pathEnd_comp_reading (C : V.IsCircleFiller γ w₀ B G) (hδ : ∀ j, pathEnd δ j = w₀)
    (j : Fin 2) : pathEnd (δ ≫ C.reading) j = C.reading.app (op ⦋0⦌) w₀ := by
  refine pathEnd_eq_of_comp_eq ?_
  rw [← Category.assoc, const_comp_reading C (intervalVertex_comp_loop hδ j)]

/-- **Readings do not depend on the filler.** -/
theorem pathCell_reading_eq [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (C : V.IsCircleFiller γ w₀ B G) (C' : V.IsCircleFiller γ w₀ B G')
    (hδ : ∀ j, pathEnd δ j = w₀) :
    C'.reading.app (op ⦋0⦌) w₀ = C.reading.app (op ⦋0⦌) w₀ ∧
      ∀ {p : HoPoint (hW.isPinned.segal 1)} (h₀ : pathEnd (δ ≫ C.reading) 0 = p.point)
      (h₁ : pathEnd (δ ≫ C.reading) 1 = p.point) (h₀' : pathEnd (δ ≫ C'.reading) 0 = p.point)
      (h₁' : pathEnd (δ ≫ C'.reading) 1 = p.point),
      HoPoint.pathCell (p := p) (q := p) (δ ≫ C.reading) h₀ h₁ =
        HoPoint.pathCell (p := p) (q := p) (δ ≫ C'.reading) h₀' h₁' := by
  have hsame : ∀ {K : SSet.{0}} (k : K ⟶ W), k = SSet.const w₀ →
      k ≫ C'.reading = k ≫ C.reading := fun k hk ↦ by
    refine comp_pinFamily_eq C'.vertices C.vertices k k rfl rfl (Fin.forall_fin_two.2 ⟨?_, rfl⟩)
    have e : ∀ {G₀ : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)},
        V.IsCircleFiller γ w₀ B G₀ →
        (Δ[1] : SSet.{0}) ◁ k ≫ SSet.ι₀ ≫ G₀ =
          fst _ _ ≫ SSet.ι₀ ≫ fst _ _ ≫ V.baseLoop γ w₀ := fun D ↦ by
      rw [hk, show (Δ[1] : SSet.{0}) ◁ (SSet.const w₀ : _ ⟶ W) =
        fst _ _ ≫ lift (𝟙 Δ[1]) (SSet.const w₀) by ext n t <;> rfl, Category.assoc,
        ← SSet.ι₀_comp_assoc, D.fill_base]
    exact (e C').trans (e C).symm
  have hbase : C'.reading.app (op ⦋0⦌) w₀ = C.reading.app (op ⦋0⦌) w₀ :=
    eq_of_const_eq ((SSet.const_comp w₀ C'.reading).symm.trans
      ((hsame (SSet.const w₀ : Δ[0] ⟶ W) rfl).trans (SSet.const_comp w₀ C.reading)))
  refine ⟨hbase, fun {p} h₀ h₁ h₀' h₁' ↦ ?_⟩
  let K := ((Δ[1] : SSet.{0}) ◁ δ) ▷ Δ[1] ≫ G
  obtain ⟨H, H₀, H₁, Hs, Ht⟩ := C'.exists_slideHomotopy hδ K
    (by
      rw [← C.fill_start]
      simp only [K, ← Category.assoc]
      exact congrArg (· ≫ G) (by ext n t <;> rfl))
    (by
      refine Eq.trans ?_ (SSet.comp_const (δ ▷ Δ[1]) _)
      rw [← C.fill_mark]
      simp only [K, ← Category.assoc]
      exact congrArg (· ≫ G) (by ext n t <;> rfl))
    (fun j ↦ by
      rw [← C.fill_base]
      simp only [K, ← Category.assoc, ← comp_whiskerRight]
      refine congrArg (fun t ↦ t ▷ Δ[1] ≫ G) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc]
      rw [const_comp_loop hδ j])
    (by
      change SSet.ι₁ ≫ ((Δ[1] : SSet.{0}) ◁ δ) ▷ Δ[1] ≫ G = _
      rw [SSet.ι₁_comp_assoc, C.fill_end]
      simp)
  have hK : SSet.ι₀ ≫ K = (Δ[1] : SSet.{0}) ◁ δ ≫ SSet.ι₀ ≫ G := SSet.ι₀_comp_assoc _ _
  rw [hK] at H₀
  simp only [hK] at Hs Ht
  let F : VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌)
      ((fst Δ[1] Δ[1] ≫ δ) ≫ γ ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (Codiagonal.isBelow_point _ _) ≫
          V.valueMap (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌)) :=
    { mark := C.vertices.mark
      path := ![(α_ _ _ _).inv ≫ H, (Δ[1] : SSet.{0}) ◁ (fst Δ[1] Δ[1] ≫ δ) ≫ C.vertices.path 1]
      path_start := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · change pathSpace.incl _ 0 ≫ (α_ _ _ _).inv ≫ H = _
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show pathSpace.incl
            ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 0 ≫ (α_ _ _ _).inv = pathSpace.incl Δ[1] 0 ▷ Δ[1] by
              ext n t <;> rfl)).trans ((Hs 0).trans (Eq.trans ?_
                ((congrArg ((fst Δ[1] Δ[1] ≫ δ) ≫ ·) (C.vertices.path_start 0)).trans
                  (Category.assoc _ _ _).symm))))
          simp only [← Category.assoc]
          exact congrArg (· ≫ G) (by ext n t <;> rfl)
        · change pathSpace.incl _ 0 ≫ (Δ[1] : SSet.{0}) ◁ (fst Δ[1] Δ[1] ≫ δ) ≫ _ = _
          refine Eq.trans ?_ ((congrArg ((fst Δ[1] Δ[1] ≫ δ) ≫ ·) (C.vertices.path_start 1)).trans
            (Category.assoc _ _ _).symm)
          simp only [← Category.assoc]
          exact congrArg (· ≫ C.vertices.path 1) (by ext n t <;> rfl)
      path_end := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · change pathSpace.incl _ 1 ≫ (α_ _ _ _).inv ≫ H = _
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show pathSpace.incl
            ((Δ[1] : SSet.{0}) ⊗ Δ[1]) 1 ≫ (α_ _ _ _).inv = pathSpace.incl Δ[1] 1 ▷ Δ[1] by
              ext n t <;> rfl)).trans ((Hs 1).trans (Eq.trans ?_
                ((congrArg ((fst Δ[1] Δ[1] ≫ δ) ≫ ·) (C.vertices.path_end 0)).trans
                  (SSet.comp_const _ _)))))
          simp only [← Category.assoc]
          exact congrArg (· ≫ G) (by ext n t <;> rfl)
        · change pathSpace.incl _ 1 ≫ (Δ[1] : SSet.{0}) ◁ (fst Δ[1] Δ[1] ≫ δ) ≫ _ = _
          refine Eq.trans ?_ ((congrArg ((fst Δ[1] Δ[1] ≫ δ) ≫ ·) (C.vertices.path_end 1)).trans
            (SSet.comp_const _ _))
          simp only [← Category.assoc]
          exact congrArg (· ≫ C.vertices.path 1) (by ext n t <;> rfl) }
  have hsec : ∀ j : Fin 2, secondEdge j ≫ fst Δ[1] Δ[1] = 𝟙 _ := fun j ↦ by simp [secondEdge]
  have hedge : ∀ (j : Fin 2) {G₀ : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
      (D : V.IsCircleFiller γ w₀ B G₀),
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ H =
        (Δ[1] : SSet.{0}) ◁ δ ≫ SSet.ι₀ ≫ G₀ → secondEdge j ≫ pinFamily F = δ ≫ D.reading :=
      fun j {G₀} D hj ↦ by
    refine comp_pinFamily_eq F D.vertices _ _ ?_ rfl (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [← Category.assoc, hsec, Category.id_comp]
    · change (Δ[1] : SSet.{0}) ◁ secondEdge j ≫ (α_ _ _ _).inv ≫ H = _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show
        (Δ[1] : SSet.{0}) ◁ secondEdge j ≫ (α_ _ _ _).inv =
          lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) by
            ext n t <;> rfl)).trans hj)
    · change (Δ[1] : SSet.{0}) ◁ secondEdge j ≫ (Δ[1] : SSet.{0}) ◁ (fst Δ[1] Δ[1] ≫ δ) ≫ _ = _
      rw [← whiskerLeft_comp_assoc, ← Category.assoc, hsec, Category.id_comp]
      rfl
  refine pathCell_eq_of_square (hW := hW) (pinFamily F) (hedge 0 C H₀) (hedge 1 C' H₁) (fun j ↦ ?_)
    h₀ h₁ h₀' h₁'
  let c : (Δ[1] : SSet.{0}) ⟶ W := SSet.const w₀
  have hp : C.reading.app (op ⦋0⦌) w₀ = p.point :=
    (pathEnd_comp_reading C hδ 0).symm.trans h₀
  refine Eq.trans (comp_pinFamily_eq F C.vertices (firstEdge j) c ?_ rfl
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ((const_comp_reading C rfl).trans (congrArg SSet.const hp))
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst,
      const_comp_loop hδ j]
  · change (Δ[1] : SSet.{0}) ◁ firstEdge j ≫ (α_ _ _ _).inv ≫ H = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (show
      (Δ[1] : SSet.{0}) ◁ firstEdge j ≫ (α_ _ _ _).inv =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] by
          ext n t <;> rfl)).trans ((Ht j).trans ?_))
    simp only [← Category.assoc]
    refine congrArg (fun t ↦ (t ≫ SSet.ι₀) ≫ G) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [c]) ?_
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, c, SSet.comp_const]
    rw [const_comp_loop hδ j, SSet.comp_const]
  · change (Δ[1] : SSet.{0}) ◁ firstEdge j ≫ (Δ[1] : SSet.{0}) ◁ (fst Δ[1] Δ[1] ≫ δ) ≫ _ = _
    rw [← whiskerLeft_comp_assoc]
    refine congrArg (fun t ↦ (Δ[1] : SSet.{0}) ◁ t ≫ _) ?_
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst,
      const_comp_loop hδ j]

end IsCircleFiller

/-- **Readings depend on the join up to homotopy alone**: a homotopy of joins, still at the two
ends and at the base point, gives equal cells at read loops. -/
theorem pathCell_reading_eq_of_homotopy [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (H : (W ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (hH₀ : SSet.ι₀ ▷ Δ[1] ≫ H = B) (hH₁ : SSet.ι₁ ▷ Δ[1] ≫ H = B')
    (hs : SSet.ι₀ ≫ H = fst W Δ[1] ≫ V.startValues γ)
    (he : SSet.ι₁ ≫ H = SSet.const (V.baseMark γ w₀))
    (hw : lift (SSet.const w₀) (𝟙 Δ[1]) ▷ Δ[1] ≫ H = SSet.const (V.baseMark γ w₀))
    (C : V.IsCircleFiller γ w₀ B G) (C' : V.IsCircleFiller γ w₀ B' G')
    (hδ : ∀ j, pathEnd δ j = w₀) :
    C'.reading.app (op ⦋0⦌) w₀ = C.reading.app (op ⦋0⦌) w₀ ∧
      ∀ {p : HoPoint (hW.isPinned.segal 1)} (h₀ : pathEnd (δ ≫ C.reading) 0 = p.point)
      (h₁ : pathEnd (δ ≫ C.reading) 1 = p.point) (h₀' : pathEnd (δ ≫ C'.reading) 0 = p.point)
      (h₁' : pathEnd (δ ≫ C'.reading) 1 = p.point),
      HoPoint.pathCell (p := p) (q := p) (δ ≫ C.reading) h₀ h₁ =
        HoPoint.pathCell (p := p) (q := p) (δ ≫ C'.reading) h₀' h₁' := by
  -- the filler over the parameters and the time, still on the line over the base point
  let γ' : W ⊗ Δ[1] ⟶ (surfaces Z m z).obj (op ⦋0⦌) := fst W Δ[1] ≫ γ
  let w : (W ⊗ Δ[1] : SSet.{0}) _⦋0⦌ := (w₀, SSet.stdSimplex.obj₀Equiv.symm 0)
  let T := SSet.Subcomplex.range (lift (SSet.const w₀) (𝟙 (Δ[1] : SSet.{0})))
  have hT : T.ι ▷ (Δ[1] : SSet.{0}) ≫ H = SSet.const (V.baseMark γ w₀) := by
    ext n ⟨⟨x, t, rfl⟩, r⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hw n)
      (show ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj n from (t, r))
  obtain ⟨K, k₀, k₁, kT, k₂⟩ := exists_filler_of_subcomplex H T (V.baseMark γ w₀)
    (V.baseLoop γ w₀) ((V.headPath_start _ _ _ _ _).trans
      (congrArg SSet.const (V.baseMark_eq γ w₀).symm)) (V.headPath_end _ _ _ _ _) he hT
  have hline : ∀ {X : SSet.{0}} (b : X ⟶ (Δ[1] : SSet.{0})),
      ((Δ[1] : SSet.{0}) ◁ (b ≫ lift (SSet.const w₀) (𝟙 Δ[1]))) ▷ Δ[1] ≫ K =
        fst _ _ ≫ fst _ _ ≫ V.baseLoop γ w₀ := fun {X} b ↦ by
    ext n ⟨⟨r, x⟩, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app kT n)
      (show (((Δ[1] : SSet.{0}) ⊗ (T : SSet)) ⊗ Δ[1]).obj n from
        ((r, ⟨(lift (SSet.const w₀) (𝟙 (Δ[1] : SSet.{0}))).app n (b.app n x), _, rfl⟩), t))
  have D : V.IsCircleFiller γ' w H K :=
    { fill_start := k₀
      fill_mark := k₁
      fill_base := by
        have e : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const w) = lift (𝟙 _)
            (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
              (Δ[1] : SSet.{0}) ◁ lift (SSet.const w₀) (𝟙 Δ[1]) := by ext n t <;> rfl
        rw [e, comp_whiskerRight, Category.assoc,
          show (Δ[1] : SSet.{0}) ◁ lift (SSet.const w₀) (𝟙 Δ[1]) =
            (Δ[1] : SSet.{0}) ◁ (𝟙 Δ[1] ≫ lift (SSet.const w₀) (𝟙 Δ[1])) by rw [Category.id_comp],
          hline]
        ext n t
        rfl
      fill_end := k₂
      values_start := hs.trans (Category.assoc _ _ _).symm }
  -- its restrictions to the ends of the time
  let e : Fin 2 → (W ⟶ W ⊗ Δ[1]) := fun i ↦
    lift (𝟙 W) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
  have Di : ∀ (i : Fin 2) {B₀ : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)},
      e i ▷ Δ[1] ≫ H = B₀ → SSet.ι₀ ≫ B₀ = V.startValues γ →
      V.IsCircleFiller γ w₀ B₀ (((Δ[1] : SSet.{0}) ◁ e i) ▷ Δ[1] ≫ K) := fun i {B₀} hi hv ↦
    { fill_start := by
        rw [← hi, ← k₀]
        simp only [← Category.assoc]
        exact congrArg (· ≫ K) (by ext n t <;> rfl)
      fill_mark := by
        refine Eq.trans ?_ (SSet.comp_const (e i ▷ Δ[1]) _)
        rw [← k₁]
        simp only [← Category.assoc]
        exact congrArg (· ≫ K) (by ext n t <;> rfl)
      fill_base := by
        rw [← Category.assoc, ← comp_whiskerRight, show lift (𝟙 (Δ[1] : SSet.{0}))
          (SSet.const w₀) ≫ (Δ[1] : SSet.{0}) ◁ e i = lift (𝟙 _)
            (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
              (Δ[1] : SSet.{0}) ◁ (𝟙 Δ[1] ≫ lift (SSet.const w₀) (𝟙 Δ[1])) by ext n t <;> rfl,
          comp_whiskerRight, Category.assoc, hline]
        ext n t
        rfl
      fill_end := by
        rw [SSet.ι₁_comp_assoc, k₂]
        ext n t
        rfl
      values_start := hv }
  have C₀ := Di 0 hH₀ C.values_start
  have C₁ := Di 1 hH₁ C'.values_start
  obtain ⟨e₀, h₀'⟩ := C.pathCell_reading_eq (hW := hW) C₀ hδ
  obtain ⟨e₁, h₁'⟩ := C'.pathCell_reading_eq (hW := hW) C₁ hδ
  have hedge : ∀ (i : Fin 2) {B₀ : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
      (Q : V.IsCircleFiller γ w₀ B₀ (((Δ[1] : SSet.{0}) ◁ e i) ▷ Δ[1] ≫ K)),
      e i ≫ D.reading = Q.reading := fun i {B₀} Q ↦ by
    refine Eq.trans (comp_pinFamily_eq D.vertices Q.vertices (e i) (𝟙 W) ?_ rfl
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) (Category.id_comp _)
    · ext n t
      rfl
    · change (Δ[1] : SSet.{0}) ◁ e i ≫ SSet.ι₀ ≫ K =
        (Δ[1] : SSet.{0}) ◁ 𝟙 W ≫ SSet.ι₀ ≫ ((Δ[1] : SSet.{0}) ◁ e i) ▷ Δ[1] ≫ K
      rw [SSet.ι₀_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · ext n t
      rfl
  have hside : ∀ {X : SSet.{0}} (b : X ⟶ (Δ[1] : SSet.{0})),
      (b ≫ lift (SSet.const w₀) (𝟙 Δ[1])) ≫ D.reading = (SSet.const w : X ⟶ _) ≫ D.reading := by
    intro X b
    refine comp_pinFamily_eq D.vertices D.vertices _ _ ?_ rfl (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · ext n t
      rfl
    · have key : ∀ b : X ⟶ (Δ[1] : SSet.{0}),
          (Δ[1] : SSet.{0}) ◁ (b ≫ lift (SSet.const w₀) (𝟙 Δ[1])) ≫ SSet.ι₀ ≫ K =
            SSet.ι₀ ≫ fst _ _ ≫ fst _ _ ≫ V.baseLoop γ w₀ := fun b ↦ by
        rw [← SSet.ι₀_comp_assoc, hline]
      rw [show (SSet.const w : X ⟶ _) = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : X ⟶
        (Δ[1] : SSet.{0})) ≫ lift (SSet.const w₀) (𝟙 Δ[1]) by ext n t <;> rfl]
      exact (key b).trans (key _).symm
    · ext n t
      rfl
  have hbase : ∀ i : Fin 2, D.reading.app (op ⦋0⦌) (w₀, SSet.stdSimplex.obj₀Equiv.symm i) =
      D.reading.app (op ⦋0⦌) w := fun i ↦ by
    refine eq_of_const_eq ((SSet.const_comp _ D.reading).symm.trans (Eq.trans ?_
      ((hside (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ _)).trans
        (SSet.const_comp _ D.reading))))
    exact congrArg (· ≫ D.reading) (by ext n t <;> rfl)
  have hat : ∀ (i : Fin 2) {B₀ : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
      (Q : V.IsCircleFiller γ w₀ B₀ (((Δ[1] : SSet.{0}) ◁ e i) ▷ Δ[1] ≫ K)),
      Q.reading.app (op ⦋0⦌) w₀ = D.reading.app (op ⦋0⦌) w := fun i {B₀} Q ↦ by
    rw [← hedge i Q]
    exact hbase i
  refine ⟨e₁.symm.trans ((hat 1 C₁).trans ((hat 0 C₀).symm.trans e₀)),
    fun {p} h₀ h₁ h₂ h₃ ↦ ?_⟩
  have hp : C.reading.app (op ⦋0⦌) w₀ = p.point :=
    (C.pathEnd_comp_reading hδ 0).symm.trans h₀
  have ends : ∀ (i : Fin 2) {B₀ : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
      (Q : V.IsCircleFiller γ w₀ B₀ (((Δ[1] : SSet.{0}) ◁ e i) ▷ Δ[1] ≫ K)) (j : Fin 2),
      pathEnd (δ ≫ Q.reading) j = p.point := fun i {B₀} Q j ↦
    (Q.pathEnd_comp_reading hδ j).trans
      ((hat i Q).trans ((hat 0 C₀).symm.trans (e₀.trans hp)))
  refine (h₀' h₀ h₁ (ends 0 C₀ 0) (ends 0 C₀ 1)).trans (Eq.trans ?_
    (h₁' h₂ h₃ (ends 1 C₁ 0) (ends 1 C₁ 1)).symm)
  refine pathCell_eq_of_square (hW := hW) (δ ▷ Δ[1] ≫ D.reading)
    (b := δ ≫ C₀.reading) (t := δ ≫ C₁.reading) ?_ ?_ (fun j ↦ ?_) _ _ _ _
  · rw [← hedge 0 C₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ D.reading) (by ext n t <;> rfl)
  · rw [← hedge 1 C₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ D.reading) (by ext n t <;> rfl)
  · have hf : firstEdge j ≫ δ ▷ Δ[1] = (𝟙 Δ[1] : (Δ[1] : SSet.{0}) ⟶ Δ[1]) ≫
        lift (SSet.const w₀) (𝟙 Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
      simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        Category.id_comp]
      rw [const_comp_loop hδ j]
    rw [← Category.assoc, hf, hside, SSet.const_comp]
    exact congrArg SSet.const ((hat 0 C₀).symm.trans (e₀.trans hp))

/-- The join of a filler ends at the mark, and is the mark at the base point. -/
theorem IsCircleFiller.join_still (C : V.IsCircleFiller γ w₀ B G) :
    SSet.ι₁ ≫ B = SSet.const (V.baseMark γ w₀) ∧
      lift (SSet.const w₀) (𝟙 Δ[1]) ≫ B = SSet.const (V.baseMark γ w₀) := by
  have h₀ : ∀ {K : SSet.{0}},
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ (Δ[1] : SSet.{0})) ≫
        V.baseLoop γ w₀ = SSet.const (V.baseMark γ w₀) := by
    intro K
    rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ (Δ[1] : SSet.{0})) =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ intervalVertex 0 from (SSet.comp_const _ _).symm,
      Category.assoc]
    exact (congrArg (_ ≫ ·) ((V.headPath_start _ _ _ _ _).trans
      (congrArg SSet.const (V.baseMark_eq γ w₀).symm))).trans (SSet.comp_const _ _)
  constructor
  · rw [← C.fill_start, SSet.ι₁_comp_assoc, C.fill_end]
    exact (CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans h₀
  · rw [← C.fill_start, ← Category.assoc,
      show lift (SSet.const w₀) (𝟙 (Δ[1] : SSet.{0})) ≫ pathSpace.incl W 0 ▷ Δ[1] =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          lift (𝟙 Δ[1]) (SSet.const w₀) ▷ Δ[1] by ext n t <;> rfl,
      Category.assoc, C.fill_base, CartesianMonoidalCategory.lift_fst_assoc, h₀]

section Slide

variable {m' : ℕ} {z' : ((levelsTotal Z m' ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {V' : SquareValues (endsDomain Z m' (totalPoint Z m' z')) Y'}
  {φ : endsDomain Z m (totalPoint Z m z) ⟶ endsDomain Z m' (totalPoint Z m' z')} {ψ : Y ⟶ Y'}
  (hV : IsCarried V V' φ ψ)
  {σ : (surfaces Z m z).obj (op ⦋0⦌) ⟶ (surfaces Z m' z').obj (op ⦋0⦌)}
  (hσ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋0⦌) (g : b ⟶ ⦋0⦌) (h : IsBelow f g),
    σ ≫ surfaceRestrict Z m' z' f g h = surfaceRestrict Z m z f g h ≫ φ.app (op (pairIndex a b)))
  {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((stepSpace Y').obj a)}
  {hc' : ∀ b, IsSegalSpace (stepSpace Y' ⋙ (evaluation _ _).obj b)}
  {P : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
  {P' : RectanglePath (endsDomain Z m' (totalPoint Z m' z')) ⦋1⦌}
  {hfix : P.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _))}
  {hfix' : P'.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P'.at_ 0).point secondVertex secondVertex (isBelow_self _))}
  {S : V.SlidePins P} {S' : V'.SlidePins P'}
  {L L' K : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {g : L ⟶ surfaces Z m z} {χ : L ⟶ L}
  {g₀ : L' ⟶ L} {q : L ⟶ Canon.pathDiagram (values Y)} {g' : K ⟶ surfaces Z m' z'}
  {q' : K ⟶ Canon.pathDiagram (values Y')} {l : L.obj (op ⦋0⦌) ⟶ K.obj (op ⦋0⦌)}

include hV hσ in
/-- **The image of the circle of a slide, along homotopic joins.**  Where a map of lines of length
zero commutes with the surfaces and, up to a homotopy still at both ends and on the section, with
the joins of their values, the circle of a slide read at its loop is carried to that of a slide read
at the image loop. -/
theorem map_circleLoop_of_homotopy [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    [SSet.KanComplex (((stepSpace Y') _⦋0⦌).obj (op ⦋0⦌))]
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = (χ ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hqι : g₀ ≫ q = (g₀ ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    (hl : g.app (op ⦋0⦌) ≫ σ = l ≫ g'.app (op ⦋0⦌))
    (H : (L.obj (op ⦋0⦌) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y') _⦋0⦌).obj (op ⦋0⦌))
    (hH₀ : SSet.ι₀ ▷ Δ[1] ≫ H = vertexJoin q ≫ vertexValueMap ψ)
    (hH₁ : SSet.ι₁ ▷ Δ[1] ≫ H = l ▷ Δ[1] ≫ vertexJoin q')
    (hHs : SSet.ι₀ ≫ H = fst _ _ ≫ SSet.ι₀ ≫ vertexJoin q ≫ vertexValueMap ψ)
    (hHe : SSet.ι₁ ≫ H = fst _ _ ≫ SSet.ι₁ ≫ vertexJoin q ≫ vertexValueMap ψ)
    (hHι : (g₀.app (op ⦋0⦌) ▷ Δ[1]) ▷ Δ[1] ≫ H =
      fst (L'.obj (op ⦋0⦌)) Δ[1] ▷ Δ[1] ≫ g₀.app (op ⦋0⦌) ▷ Δ[1] ≫ vertexJoin q ≫
        vertexValueMap ψ)
    {x₀ : Δ[1] ⟶ L.obj (op ⦋0⦌)} (hends : pathEnd x₀ 1 = pathEnd x₀ 0)
    {η₀ : (L'.obj (op ⦋0⦌)) _⦋0⦌} (hη : pathEnd x₀ 0 = (g₀.app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    {v : (L.obj (op ⦋0⦌)) _⦋0⦌} (hv : x₀ ≫ χ.app (op ⦋0⦌) = SSet.const v)
    (hS : V.IsReadAt g q x₀ hfix S) (hS' : V'.IsReadAt g' q' (x₀ ≫ l) hfix' S')
    {a o : MarkedBicat (isMarked_pinned hr hc)} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 1) 0 0 le_rfl).edge) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map₂
        (S.circleLoop hfix hi hi') = S'.circleLoop hfix' hj hj' := by
  let pt : Δ[0] ⟶ L.obj (op ⦋0⦌) := SSet.const v
  let u : pullback (χ.app (op ⦋0⦌)) pt ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _
  let d : Δ[1] ⟶ pullback (χ.app (op ⦋0⦌)) pt :=
    pullback.lift x₀ (SSet.stdSimplex.isTerminalObj₀.from _) (hv.trans (SSet.comp_const _ _).symm)
  have hd : d ≫ u = x₀ := pullback.lift_fst _ _ _
  have hloop : intervalVertex 1 ≫ d = intervalVertex 0 ≫ d := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, d, pullback.lift_fst]
    exact SSet.yonedaEquiv.injective hends
  have hld : ∀ j, pathEnd d j = pathEnd d 0 :=
    Fin.forall_fin_two.2 ⟨rfl, congrArg SSet.yonedaEquiv hloop⟩
  have hw : u.app (op ⦋0⦌) (pathEnd d 0) = pathEnd x₀ 0 := by rw [← hd]; rfl
  have hu : u ≫ χ.app (op ⦋0⦌) =
      SSet.const ((χ.app (op ⦋0⦌)).app (op ⦋0⦌) (u.app (op ⦋0⦌) (pathEnd d 0))) := by
    refine pullback.condition.trans ((SSet.comp_const _ _).trans (congrArg SSet.const ?_))
    rw [hw]
    exact ((congrArg (fun t => pathEnd t 0) hv).trans
      (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))).symm
  obtain ⟨G₀, C⟩ := V.exists_sliceFiller hq₀ hq₁ hqι u (hw.trans hη) hu
  refine map_circleLoop hV hσ C (hS u hd hld C) ?_ hi hi' hj hj'
  -- the homotopy over the slice
  let Hu := (u ▷ Δ[1]) ▷ Δ[1] ≫ H
  let B₁ := (u ▷ Δ[1] ≫ vertexJoin q) ≫ vertexValueMap ψ
  have h₀ : SSet.ι₀ ▷ Δ[1] ≫ Hu = B₁ := by
    rw [← Category.assoc, ← comp_whiskerRight, SSet.ι₀_comp, comp_whiskerRight, Category.assoc,
      hH₀, ← Category.assoc]
  have h₁ : SSet.ι₁ ▷ Δ[1] ≫ Hu = (u ≫ l) ▷ Δ[1] ≫ vertexJoin q' := by
    rw [← Category.assoc, ← comp_whiskerRight, SSet.ι₁_comp, comp_whiskerRight, Category.assoc,
      hH₁, comp_whiskerRight_assoc]
  have hC := C.map hV hσ
  obtain ⟨hend, hbase⟩ := hC.join_still
  have hs : SSet.ι₀ ≫ Hu = fst _ _ ≫ V'.startValues ((u ≫ g.app (op ⦋0⦌)) ≫ σ) := by
    rw [SSet.ι₀_comp_assoc, hHs, ← hC.values_start,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    simp only [Category.assoc, SSet.ι₀_comp_assoc]
  have he : SSet.ι₁ ≫ Hu =
      SSet.const (V'.baseMark ((u ≫ g.app (op ⦋0⦌)) ≫ σ) (pathEnd d 0)) := by
    rw [SSet.ι₁_comp_assoc, hHe, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← SSet.ι₁_comp_assoc, ← Category.assoc (u ▷ (Δ[1] : SSet.{0})), hend, SSet.comp_const]
  have hb : lift (SSet.const (pathEnd d 0)) (𝟙 Δ[1]) ▷ Δ[1] ≫ Hu =
      SSet.const (V'.baseMark ((u ≫ g.app (op ⦋0⦌)) ≫ σ) (pathEnd d 0)) := by
    have e : lift (SSet.const (pathEnd d 0)) (𝟙 (Δ[1] : SSet.{0})) ≫ u ▷ Δ[1] =
        lift (SSet.const η₀) (𝟙 Δ[1]) ≫ g₀.app (op ⦋0⦌) ▷ Δ[1] := by
      simp only [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      rw [hw.trans hη]
    have e' : lift (SSet.const η₀) (𝟙 (Δ[1] : SSet.{0})) ≫ fst (L'.obj (op ⦋0⦌)) Δ[1] =
        SSet.const η₀ := CartesianMonoidalCategory.lift_fst _ _
    rw [← Category.assoc, ← comp_whiskerRight, e, comp_whiskerRight, Category.assoc, hHι,
      ← comp_whiskerRight_assoc, e', ← comp_whiskerRight_assoc, SSet.const_comp,
      show (SSet.const ((g₀.app (op ⦋0⦌)).app (op ⦋0⦌) η₀) : (Δ[1] : SSet.{0}) ⟶ _) ▷ Δ[1] =
        snd Δ[1] Δ[1] ≫ lift (SSet.const (pathEnd d 0)) (𝟙 Δ[1]) ≫ u ▷ Δ[1] by
          rw [← (hw.trans hη)]
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
          simp [SSet.comp_const],
      Category.assoc, Category.assoc]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans hbase)).trans
      (SSet.comp_const _ _)
  obtain ⟨G', C'⟩ := V'.exists_circleFiller ((u ≫ g.app (op ⦋0⦌)) ≫ σ) (pathEnd d 0)
    (B := (u ≫ l) ▷ Δ[1] ≫ vertexJoin q')
    (by rw [← h₁, SSet.ι₀_comp_assoc, hs]; ext n t; rfl)
    (by rw [← h₁, SSet.ι₁_comp_assoc, he, SSet.comp_const])
    (by
      rw [← h₁]
      refine Eq.trans ?_ ((congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (Δ[1] : SSet.{0})) ≫ ·) hb).trans (SSet.comp_const _ _))
      simp only [← Category.assoc]
      exact congrArg (· ≫ Hu) (by ext n t <;> rfl))
  have key : ∀ {γ' : pullback (χ.app (op ⦋0⦌)) pt ⟶ (surfaces Z m' z').obj (op ⦋0⦌)},
      (u ≫ g.app (op ⦋0⦌)) ≫ σ = γ' →
      (∀ C₂ : V'.IsCircleFiller γ' (pathEnd d 0) ((u ≫ l) ▷ Δ[1] ≫ vertexJoin q') G',
        S'.IsReadBy hfix' (d ≫ C₂.reading)) → S'.IsReadBy hfix' (d ≫ C'.reading) := by
    rintro _ rfl h
    exact h C'
  have hread : S'.IsReadBy hfix' (d ≫ C'.reading) := key (γ' := (u ≫ l) ≫ g'.app (op ⦋0⦌))
    (by rw [Category.assoc, hl, ← Category.assoc])
    (fun C₂ ↦ hS' (u ≫ l) (by rw [← Category.assoc, hd]) hld C₂)
  intro hW a o fi hi hi'
  obtain ⟨a₀, a₁, ea⟩ := hread hi hi'
  obtain ⟨eb, ec⟩ := pathCell_reading_eq_of_homotopy (hW := hW) Hu h₀ h₁ hs he hb hC C' hld
  have hd' : ∀ j, pathEnd (d ≫ hC.reading) j = fi.point.point := fun j ↦
    (hC.pathEnd_comp_reading hld j).trans (eb.symm.trans
      ((C'.pathEnd_comp_reading hld 0).symm.trans a₀))
  exact ⟨hd' 0, hd' 1, ea.trans (ec (hd' 0) (hd' 1) a₀ a₁).symm⟩

end Slide

end FusionFieldTheory.CosliceTwo.SquareValues

end
