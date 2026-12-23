/-
Diagrams of active morphisms and the active morphisms under them.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.EdgeSubcomplex
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence

/-!
# Diagrams of active morphisms

For a map `p : C ⟶ N((Δⁿ)ᵒᵖ)`, the subcategory of the active morphisms of `C`, and the active
morphisms from a diagram in it to objects over the corolla.

## Main definitions

* `ComparisonTheorems.CompositeAlgebra.activeMorphisms`
* `ComparisonTheorems.CompositeAlgebra.activeCocones`
* `ComparisonTheorems.CompositeAlgebra.toActivePart`: maps with active edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C L Y : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A map to the underlying infinity-category lies over the corolla. -/
theorem deltaUnderlying_comp (g : Y ⟶ (deltaUnderlying n p : SSet.{u})) :
    (g ≫ (deltaUnderlying n p).ι) ≫ p = const (NDelta.corolla n) :=
  (Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) (fibre_ι_comp p (NDelta.corolla n))).trans (comp_const _ _))

/-- The simplices of `C` all of whose edges lie over active edges. -/
def activeMorphisms (p : C ⟶ NDelta.{u} n) : C.Subcomplex :=
  edgeSubcomplex C {e | NDelta.IsActiveEdge (p.app _ e)}

/-- The simplices of the slice of the active morphisms under a diagram `F` that end over the
corolla. -/
noncomputable def activeCocones (p : C ⟶ NDelta.{u} n) (F : L ⟶ (activeMorphisms p : SSet.{u})) :
    (altSlice F).Subcomplex :=
  (deltaUnderlying n p).preimage (altSlice.forget F ≫ (activeMorphisms p).ι)

/-- The edges of the subcategory of the active morphisms are active. -/
theorem isActiveEdge_of_mem (e : (activeMorphisms p : SSet.{u}) _⦋1⦌) :
    NDelta.IsActiveEdge (p.app _ e.1) := by
  have := e.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at this
  exact this

/-- Every object lies in the subcategory of the active morphisms. -/
theorem vertex_mem_activeMorphisms (v : C _⦋0⦌) : v ∈ (activeMorphisms p).obj (op ⦋0⦌) := by
  intro θ
  change NDelta.IsActiveEdge (p.app _ (C.map θ.op v))
  rw [NatTrans.naturality_apply]
  obtain ⟨X, hX⟩ := ComposableArrows.mk₀_surjective (p.app _ v)
  exact (congrArg (fun w => NDelta.IsActiveEdge ((NDelta.{u} n).map θ.op w)) hX).mpr
    fun _ => ⟨rfl, rfl⟩

/-- Every active edge lies in the subcategory of the active morphisms. -/
theorem edge_mem_activeMorphisms {e : C _⦋1⦌} (he : NDelta.IsActiveEdge (p.app _ e)) :
    e ∈ (activeMorphisms p).obj (op ⦋1⦌) :=
  edge_mem_edgeSubcomplex (x := ⟨_, vertex_mem_activeMorphisms _⟩)
    (y := ⟨_, vertex_mem_activeMorphisms _⟩) (Edge.mk' e) he

/-- A map to `C` with active edges as a map to the subcategory of the active morphisms. -/
def toActivePart (G : L ⟶ C) (hG : ∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e))) :
    L ⟶ (activeMorphisms p : SSet.{u}) :=
  Subcomplex.lift G (by
    rintro m _ ⟨x, rfl⟩ e
    rw [← NatTrans.naturality_apply]
    exact hG _)

/-- The map to the subcategory of the active morphisms is the given one. -/
theorem toActivePart_ι (G : L ⟶ C) (hG : ∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e))) :
    toActivePart G hG ≫ Subcomplex.ι _ = G :=
  Subcomplex.lift_ι _ _

end ComparisonTheorems.CompositeAlgebra
