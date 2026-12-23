import Canon.AlgebraicTopology.Quasicategory.Shape
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace ShapeWideningProbe.ConnectiveObject

open CategoryTheory Limits Simplicial

/-- The nerve of `ℕᵒᵈ` is a quasi-category. -/
theorem quasicategory_nerve_natDual : SSet.Quasicategory (nerve ℕᵒᵈ) := inferInstance

/-- In the nerve of `ℕᵒᵈ` there is a vertex `t` final in the homotopy category, and `t` is
`a`-connective for every `a`. -/
theorem exists_final_vertex_isConnectiveObject_natDual :
    ∃ (t : (nerve ℕᵒᵈ) _⦋0⦌) (ht : IsTerminal (SSet.toHo t)),
      ∀ a : ℕ, SSet.IsConnectiveObject a ht t := by
  let E := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of ℕᵒᵈ))
  let o : SSet.hoFunctor.obj (nerve ℕᵒᵈ) := E.inverse.obj (⊤ : ℕᵒᵈ)
  have ho : IsTerminal o := (isTerminalTop (α := ℕᵒᵈ)).isTerminalObj E.inverse
  let t : (nerve ℕᵒᵈ) _⦋0⦌ := SSet.hoFunctor.obj.equiv (nerve ℕᵒᵈ) o
  have hto : SSet.toHo t = o := (SSet.hoFunctor.obj.equiv (nerve ℕᵒᵈ)).symm_apply_apply o
  have ht : IsTerminal (SSet.toHo t) := hto ▸ ho
  refine ⟨t, ht, fun a z _ => ?_⟩
  have hid : ht.from (SSet.toHo t) = 𝟙 _ := ht.hom_ext _ _
  simp only [hid, Category.id_comp]
  exact Function.bijective_id

/-- The homotopy category of the nerve of `ℕᵒᵈ` has no initial object; so that quasi-category
has no initial object and is not an ∞-topos. -/
theorem not_exists_initial_ho_nerve_natDual :
    ¬ ∃ i : SSet.hoFunctor.obj (nerve ℕᵒᵈ), Nonempty (IsInitial i) := by
  rintro ⟨i, ⟨hi⟩⟩
  let E := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of ℕᵒᵈ))
  have hj : IsInitial (E.functor.obj i) := hi.isInitialObj E.functor
  let j : ℕᵒᵈ := E.functor.obj i
  have hle : j ≤ OrderDual.toDual (OrderDual.ofDual j + 1) :=
    leOfHom (hj.to (OrderDual.toDual (OrderDual.ofDual j + 1)))
  have h2 : OrderDual.ofDual j + 1 ≤ OrderDual.ofDual j := OrderDual.le_toDual.mp hle
  omega

end ShapeWideningProbe.ConnectiveObject
