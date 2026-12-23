/-
Active morphisms from cellular objects over an object of the n-fold simplex category.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.TruthValuesCone
import Canon.Lemmas.InfinityCat.ActCellBox
import Canon.Lemmas.InfinityCat.TruthValuesRestriction

/-!
# Active morphisms from cellular objects

In the opposite of the objects of `Δⁿ` over `I`, the active edges from a cellular object to a
morphism `ξ` from the corolla are the factorisations of `ξ` into an active and a cellular morphism.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_eq_over_mk`: the objects over the corolla.
* `ComparisonTheorems.CompositeAlgebra.exists_activeEdge_iff`: the active edges from cellular objects.
* `ComparisonTheorems.CompositeAlgebra.disjunction_boxAlg_iff`: the values of a predicate on boxes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- An object over `I` whose place is the corolla is a morphism from the corolla to `I`. -/
theorem exists_eq_over_mk {b : (NDelta.over.{u} I) _⦋0⦌}
    (hb : (NDelta.overProj I).app _ b = NDelta.corolla n) :
    ∃ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, b = ComposableArrows.mk₀ (op (Over.mk ξ)) := by
  obtain ⟨⟨X⟩, rfl⟩ := ComposableArrows.mk₀_surjective b
  obtain ⟨X, ⟨⟨⟩⟩, ξ⟩ := X
  obtain rfl : X = DeltaN.corolla n := congrArg (fun y => (nerveEquiv y).unop) hb
  exact ⟨ξ, rfl⟩

/-- The active edges from a cellular object to a morphism `ξ` from the corolla are the
factorisations of `ξ` into an active and a cellular morphism. -/
theorem exists_activeEdge_iff (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)
    {b : (activeMorphisms (NDelta.overProj.{u} I) : SSet.{u}) _⦋0⦌}
    (hb : b.1 = ComposableArrows.mk₀ (op (Over.mk ξ))) (P : (NDelta.over.{u} I) _⦋0⦌ → Prop) :
    (∃ e : (activeMorphisms (NDelta.overProj.{u} I) : SSet.{u}) _⦋1⦌,
      (activeMorphisms (NDelta.overProj.{u} I) : SSet.{u}).δ 0 e = b ∧
        ((activeMorphisms (NDelta.overProj.{u} I) : SSet.{u}).δ 1 e).1 ∈
          (Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op)).obj _ ∧
            P ((activeMorphisms (NDelta.overProj.{u} I) : SSet.{u}).δ 1 e).1) ↔
      ∃ a : DeltaN.ActCell ξ, P (ComposableArrows.mk₀ (op (Over.mk a.cell))) := by
  constructor
  · rintro ⟨e, h₀, hA, hP⟩
    have ha := isActiveEdge_of_mem e
    obtain ⟨Y, Z, g, hg⟩ := ComposableArrows.mk₁_surjective e.1
    have h₀' := (congrArg Subtype.val h₀).trans hb
    change (NDelta.over.{u} I).δ 0 e.1 = _ at h₀'
    change (NDelta.over.{u} I).δ 1 e.1 ∈ _ at hA
    change P ((NDelta.over.{u} I).δ 1 e.1) at hP
    rw [hg] at h₀' hA hP ha
    obtain rfl : Z = op (Over.mk ξ) := congrArg (fun y => nerveEquiv y) h₀'
    obtain ⟨w, hw⟩ := hA
    have hY : DeltaN.IsCellular Y.unop.hom :=
      (congrArg (fun y : (NDelta.over.{u} I) _⦋0⦌ => DeltaN.cellular I (nerveEquiv y).unop) hw).mp
        (nerveEquiv w).unop.property
    have h₁ : (NDelta.over.{u} I).δ 1 (ComposableArrows.mk₁ g) = ComposableArrows.mk₀ Y :=
      ComposableArrows.ext₀ rfl
    rw [h₁] at hP
    exact ⟨⟨⟨Y.unop.left, g.unop.left, Y.unop.hom⟩, ha, hY, Over.w g.unop⟩, hP⟩
  · rintro ⟨a, ha⟩
    let g : op (Over.mk a.cell) ⟶ op (Over.mk ξ) :=
      (Over.homMk a.act a.fac : Over.mk ξ ⟶ Over.mk a.cell).op
    have h₁ : (NDelta.over.{u} I).δ 1 (ComposableArrows.mk₁ g) =
        ComposableArrows.mk₀ (op (Over.mk a.cell)) := ComposableArrows.ext₀ rfl
    have h₀ : (NDelta.over.{u} I).δ 0 (ComposableArrows.mk₁ g) =
        ComposableArrows.mk₀ (op (Over.mk ξ)) := ComposableArrows.ext₀ rfl
    refine ⟨⟨ComposableArrows.mk₁ g, edge_mem_activeMorphisms a.2.1⟩,
      Subtype.ext (h₀.trans hb.symm), ?_, (congrArg P h₁).mpr ha⟩
    exact ⟨ComposableArrows.mk₀ (op ⟨Over.mk a.cell, a.2.2.1⟩), h₁.symm⟩

/-- In the truth values with `n` compatible tensor products, the value at an object over `I` of the
algebra of a monotone predicate on boxes is the disjunction of the values at its cells. -/
theorem disjunction_boxAlg_iff {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n))
    {Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') (x : Over (DeltaN.of.{u} I)) :
    disjunction t ((PropFam.boxAlg sq I Pval hmono).app _ (ComposableArrows.mk₀ (op x))) ↔
      ∃ c : DeltaN.Cell x.left.shape, Pval (DeltaN.cellHom.{u} x.left.shape c ≫ x.hom) := by
  exact (disjunction_iff_of_eq (.of_cut sq)
    (PropFam.pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _)).trans
      ((DeltaN.cellEquiv x.left.shape).symm.exists_congr_right
        (q := fun c => Pval (DeltaN.cellHom.{u} x.left.shape c ≫ x.hom)))

/-- In the truth values with `n` compatible tensor products, the value at a morphism `ξ` from the
corolla of the algebra of a monotone predicate on boxes is the value of the predicate at `ξ`. -/
theorem disjunction_boxAlg_corolla_iff {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}}
    {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n))
    {Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    disjunction t ((PropFam.boxAlg sq I Pval hmono).app _
      (ComposableArrows.mk₀ (op (Over.mk ξ)))) ↔ Pval ξ := by
  have h : ∀ c : DeltaN.Cell (DeltaN.corolla.{u} n).shape,
      DeltaN.cellHom.{u} (DeltaN.corolla.{u} n).shape c ≫ ξ = ξ := fun c =>
    (congrArg (· ≫ ξ) (DeltaN.cellHom_corolla c)).trans (Category.id_comp ξ)
  exact (disjunction_boxAlg_iff sq hmono (Over.mk ξ)).trans
    ⟨fun ⟨c, hc⟩ => (congrArg Pval (h c)).mp hc,
      fun hP => ⟨fun _ => (0 : Fin 1), (congrArg Pval (h _)).mpr hP⟩⟩

/-- The box of a cell of a cellular object is cellular. -/
theorem isCellular_cellHom_comp {X Y : DeltaN.{u} n} {x : X ⟶ Y} (hx : DeltaN.IsCellular x)
    (c : DeltaN.Cell X.shape) : DeltaN.IsCellular (DeltaN.cellHom.{u} X.shape c ≫ x) := by
  intro k i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg Fin.val (DeltaN.cellHom_comp_toOrderHom_one x c k)).trans_le
    ((hx k (c k)).trans_eq (congrArg (fun y : Fin _ => (y : ℕ) + 1)
      (DeltaN.cellHom_comp_toOrderHom_zero x c k).symm))

/-- A cellular box inside the box `ξ` lies in a cell of a cellular subdivision of `ξ`. -/
theorem exists_cell_boxLE {ζ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I} (h : DeltaN.BoxLE ζ ξ)
    (hζ : DeltaN.IsCellular ζ) : ∃ c : DeltaN.Cell (DeltaN.ActCell.padded ξ).mid.shape,
      DeltaN.BoxLE ζ (DeltaN.cellHom.{u} _ c ≫ (DeltaN.ActCell.padded ξ).cell) := by
  have hstep : ∀ k, ∃ j : Fin ((DeltaN.ActCell.padded ξ).mid.shape k).len,
      ((DeltaN.ActCell.padded ξ).cell k).toOrderHom j.castSucc ≤ (ζ k).toOrderHom 0 ∧
        (ζ k).toOrderHom 1 ≤ ((DeltaN.ActCell.padded ξ).cell k).toOrderHom j.succ := fun k =>
    DeltaN.exists_step_of_le _ _ _ (Nat.succ_pos _)
      (((DeltaN.ActCell.padded ξ).cell_zero k).le.trans (h k).1)
      ((h k).2.trans ((DeltaN.ActCell.padded ξ).cell_last k).ge) (hζ k (0 : Fin 1))
  choose c hc using hstep
  exact ⟨c, (DeltaN.boxLE_iff_cellHom_comp _ c ζ).2 hc⟩

end ComparisonTheorems.CompositeAlgebra
