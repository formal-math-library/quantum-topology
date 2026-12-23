/-
The values of families of shifted cells at one point as families of pinned edges.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains
import Canon.FusionFieldTheory.Proofs.Boundary.PinnedFamilies

/-!
# Values of families at a point

At a point over some labels a family of shifted cells with natural first column and outer faces
which do not depend on the parameter gives edges with constant ends. So it lifts to pinned edges
with constant pins, maps of labels carry lifts at a point to lifts at the image, and lifts at
points of one component are homotopic.

## Main definitions and results

* `FusionFieldTheory.CircleValue.familyAt`: the values at a point.
* `FusionFieldTheory.CircleValue.exists_ends_familyAt`: constant ends.
* `FusionFieldTheory.CircleValue.familyAt_label`: naturality in the labels.
* `FusionFieldTheory.CircleValue.pinned_familyAt_label`: the images of lifts.
* `FusionFieldTheory.CircleValue.exists_isHomotopic_pinned_familyAt`: **lifts along components.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat.Bridge
  CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {X : Local.Index 2 ⥤ SSet.{0}} {S : SSet.{0}} {M : Local.Diagram 2}
  (W : X ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ M)

/-- The values of a family at a point over some labels. -/
def familyAt (r : ℕ) (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    S ⟶ (labelCells M r _⦋1⦌) _⦋0⦌ :=
  lift (SSet.const q) (𝟙 S) ≫ shiftedValue W r 0 0

/-- **The values are natural in the labels.** -/
theorem familyAt_label {r r' : ℕ} (g : @Quiver.Hom SegalGamma _ r r')
    (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    familyAt W r q ≫
        ((cellsMap 1 ((Functor.curry.obj M).map g)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W r' ((X.map ((g, 𝟙 _) : Local.Index.mk r (cellIndex 0 0) ⟶
        Local.Index.mk r' (cellIndex 0 0))).app (op ⦋0⦌) q) := by
  refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const q) (𝟙 S) ≫ ·)
    (shiftedValue_label W g 0 0)).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine congrArg (· ≫ shiftedValue W r' 0 0) ?_
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 S)) (SSet.const_comp _ _))

section Ends

variable {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : X ⟶ M}
  (ht : W ≫ tailRestrict M = Canon.mapSpace.proj X S ≫ φ) (r : ℕ)

include hh in
/-- The starts of values are constant at the head. -/
theorem shiftedValue_start {T : SSet.{0}}
    (k : T ⟶ (X ⋙ tensorRight S).obj (Local.Index.mk r (cellIndex 0 0))) :
    (k ≫ shiftedValue W r 0 0) ≫ vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) 0 =
      SSet.const ((z.app (Local.Index.mk r (cellIndex 0 0)) ≫ M.map (headCell r 0 0)).app (op ⦋0⦌)
        PUnit.unit) := by
  refine (Category.assoc _ _ _).trans ((congrArg (k ≫ ·)
    (shiftedValue_head W z (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hh) 0 0)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (toUnit_unique _ (toUnit T))).trans ?_)
  exact SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (ConcreteCategory.congr_hom ((z.app _ ≫ M.map (headCell r 0 0)).naturality
      (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit)

include ht in
/-- The ends of values are the rows of the outer faces. -/
theorem shiftedValue_end {T : SSet.{0}} (a : T ⟶ X.obj (Local.Index.mk r (cellIndex 0 0)))
    (b : T ⟶ S) :
    (lift a b ≫ shiftedValue W r 0 0) ≫ vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) 1 =
      a ≫ φ.app (Local.Index.mk r (cellIndex 0 0)) := by
  have e : cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌) =
      cellMap r (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) :=
    congrArg (cellMap r · _) (by decide)
  refine (Category.assoc _ _ _).trans ((congrArg (lift a b ≫ ·)
    ((congrArg (shiftedValue W r 0 0 ≫ M.map ·) e).trans (shiftedValue_tail W 0 0))).trans ?_)
  have ht' := congrArg (fun t ↦ NatTrans.app t (Local.Index.mk r (cellIndex 0 0))) ht
  exact (congrArg (lift a b ≫ ·) ht').trans (lift_fst_assoc _ _ _)

include hh ht in
/-- **The ends are constant** when the first column and the outer faces are. -/
theorem exists_ends_familyAt (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    ∃ x : Fin 2 → levelPoint (labelCells M r) 0, ∀ v : Fin 2,
      familyAt W r q ≫ vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (x v) :=
  ⟨![_, _], Fin.forall_fin_two.2 ⟨shiftedValue_start W hh r _,
    (shiftedValue_end W ht r (SSet.const q) (𝟙 S)).trans (SSet.const_comp _ _)⟩⟩

include hh ht in
/-- **Lifts go along components.** When two points lie in one component, every lift of the values
at the first with constant pins is homotopic to one of the values at the second with constant pins
in the components of its own. -/
theorem exists_isHomotopic_pinned_familyAt [SSet.KanComplex ((labelCells M r _⦋0⦌) _⦋0⦌)]
    (s : S _⦋0⦌) {q q' : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌}
    (hq : SSet.π₀.mk q = SSet.π₀.mk q') {Φ : S ⟶ (pinned (labelCells M r) _⦋1⦌) _⦋0⦌}
    {y : Fin 2 → levelPoint (pinned (labelCells M r)) 0}
    (hΦ : Φ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W r q)
    (hy : ∀ v : Fin 2,
      Φ ≫ vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) :
    ∃ (Ψ : S ⟶ (pinned (labelCells M r) _⦋1⦌) _⦋0⦌)
      (y' : Fin 2 → levelPoint (pinned (labelCells M r)) 0),
      Ψ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W r q' ∧
      (∀ v : Fin 2,
        Ψ ≫ vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v)) ∧
      (∀ v, SSet.π₀.mk (y' v) = SSet.π₀.mk (y v)) ∧ Canon.IsHomotopic Φ Ψ := by
  let R := fun q q' : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌ ↦
    ∀ (Φ : S ⟶ (pinned (labelCells M r) _⦋1⦌) _⦋0⦌)
      (y : Fin 2 → levelPoint (pinned (labelCells M r)) 0),
      Φ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W r q →
      (∀ v : Fin 2,
        Φ ≫ vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) →
      ∃ (Ψ : S ⟶ (pinned (labelCells M r) _⦋1⦌) _⦋0⦌)
        (y' : Fin 2 → levelPoint (pinned (labelCells M r)) 0),
        Ψ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W r q' ∧
        (∀ v : Fin 2,
          Ψ ≫ vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v)) ∧
        (∀ v, SSet.π₀.mk (y' v) = SSet.π₀.mk (y v)) ∧ Canon.IsHomotopic Φ Ψ
  suffices R q q' ∧ R q' q from this.1 Φ y hΦ hy
  clear hΦ hy
  rw [SSet.π₀.mk_eq_mk_iff] at hq
  induction hq with
  | rel q q' e =>
    obtain ⟨e⟩ := e
    let ε : Δ[1] ⟶ X.obj (Local.Index.mk r (cellIndex 0 0)) := SSet.yonedaEquiv.symm e.edge
    let G : S ⊗ Δ[1] ⟶ (labelCells M r _⦋1⦌) _⦋0⦌ :=
      lift (snd _ _ ≫ ε) (fst _ _) ≫ shiftedValue W r 0 0
    let γ : Fin 2 → (Δ[1] ⟶ (labelCells M r _⦋0⦌) _⦋0⦌) :=
      ![SSet.const ((z.app _ ≫ M.map (headCell r 0 0)).app (op ⦋0⦌) PUnit.unit),
        ε ≫ φ.app (Local.Index.mk r (cellIndex 0 0))]
    have hG : ∀ v : Fin 2, G ≫ vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) v = snd _ _ ≫ γ v :=
      Fin.forall_fin_two.2 ⟨(shiftedValue_start W hh r _).trans (SSet.comp_const _ _).symm,
        (shiftedValue_end W ht r _ _).trans (Category.assoc _ _ _)⟩
    have hend : ∀ l : Fin 2,
        lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) ≫ G =
          familyAt W r (![q, q'] l) := by
      intro l
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
      refine congrArg (fun t ↦ lift (SSet.const t) (𝟙 S) ≫ shiftedValue W r 0 0) ?_
      have hv : ∀ l : Fin 2, ε.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm l) =
          (X.obj (Local.Index.mk r (cellIndex 0 0))).δ l.rev e.edge := fun l ↦ by
        refine (SSet.yonedaEquiv_symm_app_objEquiv_symm e.edge
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)).trans ?_
        exact congrArg (fun f ↦ (X.obj _).map f e.edge) (congrArg Quiver.Hom.op
          (show SimplexCategory.const ⦋0⦌ ⦋1⦌ l = SimplexCategory.δ l.rev by revert l; decide))
      revert l
      exact Fin.forall_fin_two.2 ⟨(hv 0).trans e.src_eq, (hv 1).trans e.tgt_eq⟩
    have step : ∀ i j : Fin 2, R (![q, q'] i) (![q, q'] j) := fun i j Φ y hΦ hy ↦ by
      have hγ : ∀ v : Fin 2, intervalVertex i ≫ γ v =
          SSet.const (mapPoint (pinnedι (labelCells M r)) (y v)) := fun v ↦ by
        have h₁ : Φ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
            vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) v =
              SSet.const (mapPoint (pinnedι (labelCells M r)) (y v)) := by
          rw [show ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
              vertexApp (labelCells M r) (op ⦋1⦌) (op ⦋0⦌) v =
                vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v ≫
                  ((pinnedι (labelCells M r)).app (op ⦋0⦌)).app (op ⦋0⦌) from
            (congrArg (fun t ↦ t.app (op ⦋0⦌))
              ((pinnedι (labelCells M r)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm,
            reassoc_of% (hy v), SSet.const_comp]
        rw [reassoc_of% hΦ, ← hend i, Category.assoc, hG v, lift_snd_assoc, SSet.const_comp] at h₁
        have h₂ := congrArg (fun t ↦ t.app (op ⦋0⦌) s) h₁
        simp only [const_app_vertex] at h₂
        rw [intervalVertex, SSet.const_comp, h₂]
      obtain ⟨Ψ, y', hΨ, hy', hc, hh'⟩ := Boundary.exists_isHomotopic_pinned_family i j G γ hG
        (hΦ.trans (hend i).symm) hy hγ
      exact ⟨Ψ, y', hΨ.trans (hend j), hy', hc, hh'⟩
    exact ⟨step 0 1, step 1 0⟩
  | refl q => exact ⟨fun Φ y h h' ↦ ⟨Φ, y, h, h', fun _ ↦ rfl, .of_eq rfl⟩,
      fun Φ y h h' ↦ ⟨Φ, y, h, h', fun _ ↦ rfl, .of_eq rfl⟩⟩
  | symm q q' _ ih => exact ih.symm
  | trans q q' q'' _ _ ih ih' =>
    have key : ∀ {a b c}, R a b → R b c → R a c := fun h h' Φ y hΦ hy ↦ by
      obtain ⟨Ψ, y', hΨ, hy', hc, hh₁⟩ := h Φ y hΦ hy
      obtain ⟨Θ, y'', hΘ, hy'', hc', hh₂⟩ := h' Ψ y' hΨ hy'
      exact ⟨Θ, y'', hΘ, hy'', fun v ↦ (hc' v).trans (hc v), hh₁.trans hh₂⟩
    exact ⟨key ih.1 ih'.1, key ih'.2 ih.2⟩

end Ends

/-- **Maps of labels carry lifts to lifts**: the image of a lift of the values at a point with
constant pins is one of the values at the image, with the images of the pins. -/
theorem pinned_familyAt_label {r r' : ℕ} (g : @Quiver.Hom SegalGamma _ r r')
    (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌)
    {Φ : S ⟶ (pinned (labelCells M r) _⦋1⦌) _⦋0⦌}
    {y : Fin 2 → levelPoint (pinned (labelCells M r)) 0}
    (hΦ : Φ ≫ ((pinnedι (labelCells M r)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W r q)
    (hy : ∀ v : Fin 2,
      Φ ≫ vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) :
    (Φ ≫ ((pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
          ((pinnedι (labelCells M r')).app (op ⦋1⦌)).app (op ⦋0⦌) =
        familyAt W r' ((X.map ((g, 𝟙 _) : Local.Index.mk r (cellIndex 0 0) ⟶
          Local.Index.mk r' (cellIndex 0 0))).app (op ⦋0⦌) q) ∧
      ∀ v : Fin 2,
        (Φ ≫ ((pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
            vertexApp (pinned (labelCells M r')) (op ⦋1⦌) (op ⦋0⦌) v =
          SSet.const (mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))) (y v)) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [← familyAt_label W g q, ← hΦ, Category.assoc, Category.assoc]
    exact congrArg (fun t ↦ Φ ≫ (t.app (op ⦋1⦌)).app (op ⦋0⦌))
      (pinnedMap_comp_pinnedι (cellsMap 1 ((Functor.curry.obj M).map g)))
  · have e : ((pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
        vertexApp (pinned (labelCells M r')) (op ⦋1⦌) (op ⦋0⦌) v =
          vertexApp (pinned (labelCells M r)) (op ⦋1⦌) (op ⦋0⦌) v ≫
            ((pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))).app (op ⦋0⦌)).app (op ⦋0⦌) :=
      (congrArg (fun t ↦ t.app (op ⦋0⦌)) ((pinnedMap (cellsMap 1 ((Functor.curry.obj M).map
        g))).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm
    rw [Category.assoc, e, reassoc_of% (hy v)]
    exact SSet.const_comp _ _

end FusionFieldTheory.CircleValue
