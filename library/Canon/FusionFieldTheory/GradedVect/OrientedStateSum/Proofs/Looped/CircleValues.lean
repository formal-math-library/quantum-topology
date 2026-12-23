/-
Loops of fixed points as maps out of the circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FixedPointLoops
import Canon.FusionFieldTheory.Proofs.Powers.CircleHomotopy

/-!
# Free loops of fixed points

The loop of a fixed point at an element acting trivially is a map out of the circle, and fixed
points in one component have homotopic ones.

## Main results

* `FusionFieldTheory.exists_circle_loopValue`: the loop on the circle.
* `FusionFieldTheory.homotopyClass_mk_eq_of_loopValue`: **homotopic loops.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.homotopyFixedPoints (universalSpace familyValue familyValue_app familyValue_comp
  loopValue)

noncomputable section

namespace FusionFieldTheory

variable {G Y : SSet.{0}} [GrpObj G] [ModObj G Y] {g : G _⦋0⦌} {v : (universalSpace G) _⦋0⦌}
  {p : Δ[1] ⟶ universalSpace G}

/-- The loop of a fixed point at an element acting trivially is a map out of the circle. -/
theorem exists_circle_loopValue
    (hg : ∀ (c : SimplexCategoryᵒᵖ) (y : Y.obj c),
      smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) y = y)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (smulApp G (universalSpace G) g v))
    (x : (homotopyFixedPoints G Y) _⦋0⦌) :
    ∃ l : circle ⟶ Y, circleProj ≫ l = loopValue x p := by
  refine (exists_circle_desc (loopValue x p) (x := x.1.app (op ⦋0⦌) (𝟙 _) v) fun i ↦ ?_).imp
    fun l hl ↦ hl.1
  rw [loopValue, ← Category.assoc, comp_lift,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (intervalVertex i ≫ _) (𝟙 _),
    ← lift_const_comp_familyValue_const]
  fin_cases i
  · exact congrArg (fun q => lift q (𝟙 _) ≫ _) hp₀
  · exact (congrArg (fun q => lift q (𝟙 _) ≫ _) hp₁).trans (familyValue_smul _ hg v)

/-- **Homotopic loops.** Fixed points in one component have homotopic maps out of the circle. -/
theorem homotopyClass_mk_eq_of_loopValue
    (hg : ∀ (c : SimplexCategoryᵒᵖ) (y : Y.obj c),
      smulApp G Y (G.map (c.unop.const ⦋0⦌ 0).op g) y = y)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const v)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (smulApp G (universalSpace G) g v))
    {x y : (homotopyFixedPoints G Y) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    {lx ly : circle ⟶ Y} (hlx : circleProj ≫ lx = loopValue x p)
    (hly : circleProj ≫ ly = loopValue y p) :
    HomotopyClass.mk lx = HomotopyClass.mk ly := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).1 h
  induction h generalizing lx ly with
  | refl x => exact congrArg _ (circleProj_hom_ext (hlx.trans hly.symm))
  | symm x y _ ih => exact (ih hly hlx).symm
  | trans x y z _ _ ih ih' =>
    obtain ⟨l, hl⟩ := exists_circle_loopValue hg hp₀ hp₁ y
    exact (ih hlx hl).trans (ih' hl hly)
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    let a : Δ[1] ⟶ homotopyFixedPoints G Y := SSet.yonedaEquiv.symm e.edge
    have hend : ∀ (i : Fin 2) (w : (universalSpace G) _⦋0⦌),
        intervalVertex i ≫ p = SSet.const w →
          lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
              lift (fst _ _ ≫ p) (snd _ _) = lift (SSet.const w) (𝟙 Δ[1]) := fun i w hw ↦ by
      have h : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]) ≫ p =
          SSet.const w := by
        rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.obj₀Equiv.symm i), Category.assoc, hw, SSet.comp_const]
      rw [comp_lift, lift_fst_assoc, lift_snd, h]
    have hside : ∀ {z : (homotopyFixedPoints G Y) _⦋0⦌} (i : Fin 2),
        intervalVertex i ≫ a = SSet.const z →
          lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
              lift (fst _ _ ≫ p) (snd _ _) ≫ familyValue a = loopValue z p :=
      fun {z} i hz ↦ by
        rw [loopValue, ← hz, familyValue_comp, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        ext : 1 <;> simp [SSet.comp_const, intervalVertex]
    refine homotopyClass_mk_eq_of_square (lift (fst _ _ ≫ p) (snd _ _) ≫ familyValue a) ?_ ?_ ?_
    · rw [← Category.assoc, hend 0 v hp₀, ← Category.assoc, hend 1 _ hp₁, familyValue_smul a hg v]
    · exact (hside 0 (intervalVertex_zero_comp_edge e)).trans hlx.symm
    · exact (hside 1 (intervalVertex_one_comp_edge e)).trans hly.symm

end FusionFieldTheory
