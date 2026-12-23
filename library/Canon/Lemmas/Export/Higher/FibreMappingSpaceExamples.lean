import Canon.Export.Higher.FibreMappingSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Points of mapping spaces taken as strict fibres

The points of `map_X(x, y)` are the points of `X₁` whose face `d₁` is `x` and whose face `d₀` is
`y`; the induced map applies the map of simplicial spaces to them.  For the discrete nerve of a
category these are the arrows from `x` to `y`.

## Main results

* `Export.exists_equiv_fibreMappingSpace_vertices`
* `Export.fst_fibreMappingSpace_map`
* `Export.isEmpty_fibreMappingSpace_one_zero`, `Export.nonempty_fibreMappingSpace_zero_one`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Export

/-- The points of the mapping space from `x` to `y` are the points of level `1` with face `d₁`
equal to `x` and face `d₀` equal to `y`. -/
theorem exists_equiv_fibreMappingSpace_vertices (X : SimplicialObject SSet.{u})
    (x y : (X _⦋0⦌) _⦋0⦌) :
    ∃ e : (fibreMappingSpace X x y) _⦋0⦌ ≃
        {f : (X _⦋1⦌) _⦋0⦌ // (X.δ (1 : Fin 2)).app _ f = x ∧ (X.δ (0 : Fin 2)).app _ f = y},
      ∀ p, (e p).1 = (pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p := by
  have h := (IsPullback.of_hasPullback (lift (X.δ (1 : Fin 2)) (X.δ 0))
    (lift (const x) (const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)).map ((evaluation _ _).obj (op ⦋0⦌))
  have hc : ∀ (z : (X _⦋0⦌) _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
      (const z : Δ[0] ⟶ X _⦋0⦌).app _ t = z := fun z t ↦
    (congrArg (fun g ↦ (X _⦋0⦌).map g z)
      (Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom ((X _⦋0⦌).map_id _) z)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hw : ∀ p, (X.δ (1 : Fin 2)).app _
        ((pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p) = x ∧
      (X.δ (0 : Fin 2)).app _ ((pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p) = y :=
    fun p ↦ by
      have hp := (ConcreteCategory.congr_hom h.w p :
        ((X.δ (1 : Fin 2)).app _ ((pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p),
          (X.δ (0 : Fin 2)).app _ ((pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p)) =
        ((const x : Δ[0] ⟶ X _⦋0⦌).app _ ((pullback.snd _ _ : fibreMappingSpace X x y ⟶ _).app _ p),
          (const y : Δ[0] ⟶ X _⦋0⦌).app _
            ((pullback.snd _ _ : fibreMappingSpace X x y ⟶ _).app _ p)))
      exact ⟨(congrArg Prod.fst hp).trans (hc x _), (congrArg Prod.snd hp).trans (hc y _)⟩
  refine ⟨Equiv.ofBijective (fun p ↦ ⟨(pullback.fst _ _ : fibreMappingSpace X x y ⟶ _).app _ p,
    hw p⟩) ⟨fun p q hpq ↦ ?_, fun f ↦ ?_⟩, fun p ↦ rfl⟩
  · exact Types.ext_of_isPullback h (congrArg Subtype.val hpq)
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  · obtain ⟨p, hp, -⟩ := Types.exists_of_isPullback h f.1 pt
      (Prod.ext (f.2.1.trans (hc x pt).symm) (f.2.2.trans (hc y pt).symm))
    exact ⟨p, Subtype.ext hp⟩

/-- The map of mapping spaces induced by `F` is `F` at level `1`. -/
theorem fst_fibreMappingSpace_map {X Y : SimplicialObject SSet.{u}} (F : X ⟶ Y)
    (x y : (X _⦋0⦌) _⦋0⦌) :
    fibreMappingSpace.map F x y ≫ pullback.fst _ _ = pullback.fst _ _ ≫ F.app (op ⦋1⦌) :=
  pullback.lift_fst _ _ _

/-- In the discrete nerve of a category the mapping space from `x` to `y` has a point exactly
when there is an arrow from `x` to `y`. -/
theorem nonempty_fibreMappingSpace_nerve_iff (C : Type u) [Category.{u} C] (x y : C) :
    Nonempty ((fibreMappingSpace (nerve C ⋙ SimplicialObject.const (Type u))
      (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) _⦋0⦌) ↔ Nonempty (x ⟶ y) := by
  obtain ⟨e, -⟩ := exists_equiv_fibreMappingSpace_vertices
    (nerve C ⋙ SimplicialObject.const (Type u)) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨φ⟩ ↦ ⟨e.symm ⟨ComposableArrows.mk₁ φ, ?_, ?_⟩⟩⟩
  · obtain ⟨f, h₁, h₀⟩ := e p
    obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
    obtain rfl : a = x := congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) h₁
    obtain rfl : b = y := congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) h₀
    exact ⟨φ⟩
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

/-- In the discrete nerve of `0 ⟶ 1` there is a point in the mapping space from `0` to `1`. -/
theorem nonempty_fibreMappingSpace_zero_one :
    Nonempty ((fibreMappingSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (ComposableArrows.mk₀ 0) (ComposableArrows.mk₀ 1)) _⦋0⦌) :=
  (nonempty_fibreMappingSpace_nerve_iff (Fin 2) 0 1).2 ⟨homOfLE (by decide)⟩

/-- In the discrete nerve of `0 ⟶ 1` there is no point in the mapping space from `1` to `0`. -/
theorem isEmpty_fibreMappingSpace_one_zero :
    IsEmpty ((fibreMappingSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (ComposableArrows.mk₀ 1) (ComposableArrows.mk₀ 0)) _⦋0⦌) := by
  rw [← not_nonempty_iff, nonempty_fibreMappingSpace_nerve_iff (Fin 2) 1 0]
  rintro ⟨φ⟩
  exact absurd (leOfHom φ) (by decide)

end Export
