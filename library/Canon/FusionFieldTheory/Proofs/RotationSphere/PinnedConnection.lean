/-
Pins as paths, and the connection on the path of a pin.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Pins as paths

A pinned vertex is a path from a point to its mark. For the cells of the levelwise paths of a
space, the connection on such a path is a pin over the constant path, which lies over the constant
pin at the start and over the given pin at the end.

## Main results

* `FusionFieldTheory.pinPath_injective`: a pinned vertex is determined by its path.
* `FusionFieldTheory.exists_pinPath_eq`: every path is that of a pinned vertex.
* `FusionFieldTheory.exists_connectionPin`: the connection.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The path of a pinned vertex, from its point to its mark. -/
def pinPath (P : levelPoint (pinned Y) 0) : Δ[0] ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌) :=
  SSet.const P ≫ pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫
    (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1))

theorem vertexLeg_π (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) ≫
      vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1) = 𝟙 _ := by
  change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) = _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The path of a pin starts at its point. -/
theorem pinPath_ev_zero (P : levelPoint (pinned Y) 0) :
    pinPath P ≫ pathSpace.ev _ 0 = SSet.const (mapPoint (pinnedι Y) P) := by
  rw [pinPath, Category.assoc, Category.assoc, pathSpace.map_ev, pinsApp_ev_zero_assoc]
  erw [vertexLeg_π]
  exact (congrArg (SSet.const P ≫ ·) (Category.comp_id _)).trans (SSet.const_comp _ _)

/-- The path of a pin ends at its mark. -/
theorem pinPath_ev_one (P : levelPoint (pinned Y) 0) :
    pinPath P ≫ pathSpace.ev _ 1 = SSet.const (markOf (pinnedMark Y) P) := by
  let m := markOf (pinnedMark Y) P
  have hm : SSet.const P ≫ marksApp (op ⦋0⦌) (op ⦋0⦌) =
      vertexPower.lift (op ⦋0⦌) (fun _ => (SSet.const m :
        Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌))) := by
    refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [vertexPower.lift_π, Category.assoc]
    exact SSet.const_comp _ _
  rw [pinPath, Category.assoc, Category.assoc, pathSpace.map_ev, pinsApp_ev_one_assoc,
    ← Category.assoc, hm, ← Category.assoc, ← const_comp_vertexLeg, Category.assoc]
  erw [vertexLeg_π]
  exact Category.comp_id _

/-- **A pinned vertex is determined by its path.** -/
theorem pinPath_injective : Function.Injective (pinPath (Y := Y)) := fun P Q h => by
  have hι : mapPoint (pinnedι Y) P = mapPoint (pinnedι Y) Q :=
    eq_of_const_eq ((pinPath_ev_zero P).symm.trans ((congrArg (· ≫ _) h).trans (pinPath_ev_zero Q)))
  have hm : markOf (pinnedMark Y) P = markOf (pinnedMark Y) Q :=
    eq_of_const_eq ((pinPath_ev_one P).symm.trans ((congrArg (· ≫ _) h).trans (pinPath_ev_one Q)))
  refine eq_of_const_eq (pinned_hom_ext_components ?_ (vertexPower.hom_ext fun v => ?_)
    (pathSpace_power_hom_ext fun v => ?_))
  · exact (SSet.const_comp _ _).trans ((congrArg SSet.const hι).trans (SSet.const_comp _ _).symm)
  · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc]
    refine (SSet.const_comp P _).trans (Eq.trans ?_ (SSet.const_comp Q _).symm)
    exact congrArg SSet.const hm
  · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc]
    exact h

/-- **Every path is that of a pinned vertex.** -/
theorem exists_pinPath_eq (γ : Δ[0] ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)) :
    ∃ P : levelPoint (pinned Y) 0, pinPath P = γ := by
  obtain ⟨z, hz⟩ : ∃ z, γ ≫ pathSpace.ev _ 0 = SSet.const z := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨m, hm⟩ : ∃ m, γ ≫ pathSpace.ev _ 1 = SSet.const m := ⟨_, eq_const_yonedaEquiv _⟩
  let q := vertexPower.lift (op ⦋0⦌) (fun _ => γ) ≫ vertexPower.toPathSpace (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
  have hq : q ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)) = γ := by
    rw [Category.assoc, vertexPower.toPathSpace_map_π, vertexPower.lift_π]
  have side : ∀ (x : levelPoint Y 0) (i : Fin 2), γ ≫ pathSpace.ev _ i = SSet.const x →
      SSet.const x ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) = q ≫ pathSpace.ev _ i := by
    intro x i hx
    refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (q ≫ ·) (pathSpace.map_ev _ i))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ ((congrArg (· ≫ pathSpace.ev _ i) hq).trans hx).symm
    exact (congrArg (SSet.const x ≫ ·) (vertexLeg_π Y)).trans (Category.comp_id _)
  let F : Δ[0] ⟶ ((pinned Y).obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    hoPullback.mk (SSet.const z) _ q (side z 0 hz)
      ((const_comp_vertexLeg m).symm.trans (side m 1 hm))
  refine ⟨SSet.yonedaEquiv F, ?_⟩
  rw [pinPath, ← eq_const_yonedaEquiv F, ← Category.assoc]
  exact (congrArg (· ≫ _) (hoPullback.mk_path ..)).trans hq

/-- The constant pin has the constant path. -/
theorem pinPath_pinPoint (x : levelPoint Y 0) :
    pinPath (pinPoint x) = SSet.const x ≫ pathSpace.const _ := by
  rw [pinPath, const_pinPoint]
  refine (hoPullback.lift_path_assoc _ _).trans (congrArg (SSet.const x ≫ ·) ?_)
  refine (congrArg (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) ≫ ·)
    (pathSpace.const_map _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pathSpace.const _) (vertexLeg_π Y)).trans
    (Category.id_comp _))

/-- Paths of pins are natural in the space. -/
theorem pinPath_mapPoint (φ : Y ⟶ Y') (P : levelPoint (pinned Y) 0) :
    pinPath (mapPoint (pinnedMap φ) P) =
      pinPath P ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  rw [pinPath, pinPath, ← SSet.const_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp]
  refine congrArg (SSet.const P ≫ ·) ((hoPullback.map_path_assoc _ _ _
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (markLeg_naturality φ)) _).trans ?_)
  rw [← Functor.map_comp]
  rfl

section Connection

/-- At a time, the connection ends at the point of the path at that time. -/
theorem pathSpace_contraction_ev_one (Z : SSet.{u}) :
    pathSpace.contraction Z ≫ pathSpace.ev Z 1 =
      (β_ _ _).hom ≫ (ihom.ev Δ[1]).app Z := by
  have h1 : pathSpace.contraction Z ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
        (Δ[1] ◁ pathSpace.contraction Z) := by
    ext : 1 <;> simp [SSet.comp_const]
  have h0 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      intervalMin = 𝟙 _ := by
    ext m x
    induction m using Opposite.rec with | _ m => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    ext i
    change ((min (1 : Fin 2) (x i) : Fin 2) : ℕ) = ((x i : Fin 2) : ℕ)
    exact congrArg Fin.val (min_eq_right (x i).le_last)
  have h3 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) =
      (β_ _ _).hom := by
    ext : 1
    · have h' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
          (𝟙 (pathSpace Z ⊗ Δ[1])) ≫ lift (fst Δ[1] (pathSpace Z ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
          snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
        ext : 1 <;> simp [SSet.comp_const]
      rw [Category.assoc, lift_fst, reassoc_of% h', h0, Category.comp_id]
      simp
    · simp
  have h2 : Δ[1] ◁ pathSpace.contraction Z ≫ (ihom.ev Δ[1]).app Z =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) ≫
        (ihom.ev Δ[1]).app Z := by
    rw [pathSpace.contraction, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [pathSpace.ev, reassoc_of% h1, h2, reassoc_of% h3]

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- **The connection on the path of a pin**, a pin over the constant path, over the constant pin
at the start and over the pin at the end. -/
theorem exists_connectionPin (P : levelPoint (pinned (X.cells 1)) 0) :
    ∃ Q : levelPoint (pinned ((NUpleSimplicialSpace.pathUple X).cells 1)) 0,
      mapPoint (pinnedι _) Q =
        mapPoint (cellsMap 1 (NUpleSimplicialSpace.pathUple.const X)) (mapPoint (pinnedι _) P) ∧
      mapPoint (pinnedMap (cellsMap 1 (NUpleSimplicialSpace.pathUple.ev X 0))) Q =
        pinPoint (mapPoint (pinnedι _) P) ∧
      mapPoint (pinnedMap (cellsMap 1 (NUpleSimplicialSpace.pathUple.ev X 1))) Q = P := by
  let B := ((X.cells 1) _⦋0⦌) _⦋0⦌
  let c : pathSpace B ⟶ pathSpace (pathSpace B) :=
    MonoidalClosed.curry ((β_ Δ[1] (pathSpace B)).hom ≫ pathSpace.contraction B)
  have hc₀ : c ≫ pathSpace.ev _ 0 = pathSpace.ev B 0 ≫ pathSpace.const B := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← pathSpace.ι₀_contraction,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext : 1 <;> simp [pathSpace.incl]
  have hm₀ : c ≫ (ihom Δ[1]).map (pathSpace.ev B 0) = pathSpace.ev B 0 ≫ pathSpace.const B := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      pathSpace.contraction_ev_zero, MonoidalClosed.uncurry_natural_left, pathSpace.const,
      MonoidalClosed.uncurry_curry]
    simp
  have hm₁ : c ≫ (ihom Δ[1]).map (pathSpace.ev B 1) = 𝟙 _ := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      pathSpace_contraction_ev_one, MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]
  obtain ⟨Q, hQ⟩ := exists_pinPath_eq (Y := (NUpleSimplicialSpace.pathUple X).cells 1)
    (pinPath P ≫ c)
  refine ⟨Q, eq_of_const_eq ?_, pinPath_injective ?_, pinPath_injective ?_⟩
  · refine (pinPath_ev_zero Q).symm.trans ?_
    rw [hQ]
    refine (Category.assoc _ _ _).trans ((congrArg (pinPath P ≫ ·) hc₀).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pathSpace.const B) (pinPath_ev_zero P)).trans (SSet.const_comp _ _))
  · rw [pinPath_mapPoint, hQ, pinPath_pinPoint]
    refine (Category.assoc _ _ _).trans ((congrArg (pinPath P ≫ ·) hm₀).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pathSpace.const B) (pinPath_ev_zero P))
  · rw [pinPath_mapPoint, hQ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (pinPath P ≫ ·) hm₁).trans (Category.comp_id _))

end Connection

end FusionFieldTheory
