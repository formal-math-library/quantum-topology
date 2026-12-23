/-
A family of truth values over the objects over `[2]` that is no algebra.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.BoxCones

/-!
# A family of truth values that is no algebra

The objects over `[2]` whose image does not contain `2` give a map from the nerve of the opposite of
`Δ_{/[2]}` to the truth values over the base: all members of the family at an object `x` say that
`x` is such an object.  At every morphism from the corolla its value is the disjunction of the
values at the cellular objects with an active morphism to it.  But it is no algebra, because the
value at the identity of `[2]` is not given by the values at its cells.

## Main results

* `ComparisonTheorems.CompositeAlgebra.not_isDeltaAlg_shortMap`
* `ComparisonTheorems.CompositeAlgebra.exists_activeEdge_shortMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} 1}
  (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} 1))

/-- An object over `[2]` is short if its image does not contain `2`. -/
def IsShort (x : Over (DeltaN.of.{u} DeltaN.two)) : Prop :=
  ((x.hom 0).toOrderHom (Fin.last _) : ℕ) ≤ 1

/-- An object over `[2]` with a morphism to a short object is short. -/
theorem IsShort.of_hom {x y : Over (DeltaN.of.{u} DeltaN.two)} (f : y ⟶ x) (hx : IsShort x) :
    IsShort y := by
  have h : (y.hom 0).toOrderHom (Fin.last _) =
      (x.hom 0).toOrderHom ((f.left 0).toOrderHom (Fin.last _)) :=
    congrArg (fun g : y.left ⟶ DeltaN.of.{u} DeltaN.two => (g 0).toOrderHom (Fin.last _))
      (Over.w f).symm
  exact (congrArg Fin.val h).trans_le
    (le_trans ((x.hom 0).toOrderHom.monotone (Fin.le_last _)) hx)

/-- The map to the truth values whose members at `x` all say that `x` is short. -/
noncomputable def shortMap : NDelta.over.{u} DeltaN.two ⟶ C :=
  PropFam.pullMap (Φ := DeltaN.cut 1) sq (Over.forget (DeltaN.of.{u} DeltaN.two)).op
    (fun x _ => IsShort x.unop) fun f _ _ _ h => h.of_hom f.unop

/-- The map of the short objects is compatible with the maps to the base. -/
theorem shortMap_comp : shortMap sq ≫ p = NDelta.overProj DeltaN.two :=
  PropFam.pullMap_comp_snd (Φ := DeltaN.cut 1) sq _ _ fun f _ _ _ h => h.of_hom f.unop

/-- The map of the short objects is no algebra. -/
theorem not_isDeltaAlg_shortMap : ¬ IsDeltaAlg (NDelta.overProj DeltaN.two) p (shortMap sq) := by
  intro h
  let f : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two := fun _ => SimplexCategory.δ (2 : Fin 3)
  have hf : DeltaN.IsInert f := fun _ i => by fin_cases i <;> rfl
  obtain ⟨-, -, h₂⟩ := ((PropFam.isDeltaAlg_pullMap_iff (Φ := DeltaN.cut 1) sq
    (Over.forget (DeltaN.of.{u} DeltaN.two)).op (fun x _ => IsShort x.unop)
      fun f _ _ _ h => h.of_hom f.unop).1 h
    (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 _)).op
    (isCoCartesianEdge_nerveMap_over_forget_op _ _) hf
    (DeltaN.cellEquiv _ fun _ => (0 : Fin 1))).1 le_rfl
  exact absurd (show (2 : ℕ) ≤ 1 from h₂) (by decide)

/-- The value of the map of the short objects. -/
theorem disjunction_shortMap_iff (x : Over (DeltaN.of.{u} DeltaN.two))
    (hx : Nonempty (DeltaN.Cell x.left.shape)) :
    disjunction t ((shortMap sq).app _ (ComposableArrows.mk₀ (op x))) ↔ IsShort x :=
  (disjunction_iff_of_eq (.of_cut sq) (PropFam.pullMap_app_mk₀ (Φ := DeltaN.cut 1) sq
    (Over.forget (DeltaN.of.{u} DeltaN.two)).op (fun x _ => IsShort x.unop)
      (fun f _ _ _ h => h.of_hom f.unop) (op x))).trans
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨DeltaN.cellEquiv _ hx.some, h⟩⟩

/-- If the value of the map of the short objects at a morphism `ξ` from the corolla is true, then so
is its value at some cellular object with an active morphism to `ξ`. -/
theorem exists_activeEdge_shortMap
    {b : (activeMorphisms (NDelta.overProj.{u} DeltaN.two) : SSet.{u}) _⦋0⦌}
    (hb : (NDelta.overProj DeltaN.two).app _ b.1 = NDelta.corolla 1)
    (h : disjunction t ((shortMap sq).app _ b.1)) :
    ∃ e : (activeMorphisms (NDelta.overProj.{u} DeltaN.two) : SSet.{u}) _⦋1⦌,
      (activeMorphisms (NDelta.overProj.{u} DeltaN.two) : SSet.{u}).δ 0 e = b ∧
        ((activeMorphisms (NDelta.overProj.{u} DeltaN.two) : SSet.{u}).δ 1 e).1 ∈
          (Subcomplex.range (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op)).obj _ ∧
            disjunction t ((shortMap sq).app _
              ((activeMorphisms (NDelta.overProj.{u} DeltaN.two) : SSet.{u}).δ 1 e).1) := by
  obtain ⟨ξ, hξ⟩ := exists_eq_over_mk hb
  rw [hξ] at h
  refine (exists_activeEdge_iff ξ hξ fun y => disjunction t ((shortMap sq).app _ y)).2
    ⟨DeltaN.ActCell.padded ξ, (disjunction_shortMap_iff sq _ ⟨fun _ => (⟨0, Nat.succ_pos _⟩ :
      Fin (_ + 1))⟩).2 ?_⟩
  let a := DeltaN.ActCell.padded ξ
  have hs : (ξ 0).toOrderHom (Fin.last _) = (a.cell 0).toOrderHom (Fin.last _) :=
    (congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two =>
      (g 0).toOrderHom (Fin.last _)) a.fac.symm).trans
        (congrArg (a.cell 0).toOrderHom (a.2.1 0).2)
  exact (congrArg Fin.val hs.symm).trans_le
    ((disjunction_shortMap_iff sq (Over.mk ξ) ⟨fun _ => (0 : Fin 1)⟩).1 h)

end ComparisonTheorems.CompositeAlgebra
