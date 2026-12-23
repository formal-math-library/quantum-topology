import Canon.BarNatan.ArcDiagram
import Canon.BarNatan.KhovanovEntry
import Mathlib.Data.Sym.Sym2

/-!
# Arcs of a wiring diagram and factors of a cobordism

Every marked point of a wiring diagram is an end of exactly one arc.  The factor of a component of a
cobordism in Khovanov's field theory is `1` for a sphere with one mark, `2` for a torus without
marks, and `0` otherwise.
-/

open BarNatan

namespace Checks.Khovanov

/-- **Every marked point is an end of exactly one arc** of a wiring diagram. -/
theorem existsUnique_arc {ι : Type*} {ks : ι → ℕ} {k : ℕ} (D : ArcDiagram ι ks k)
    (x : ArcEnd ι ks k) : ∃! a : Sym2 (ArcEnd ι ks k), (∃ y, a = s(y, D.pair y)) ∧ x ∈ a := by
  refine ⟨s(x, D.pair x), ⟨⟨x, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hx⟩
  obtain rfl | rfl := Sym2.mem_iff.1 hx
  · rfl
  · rw [D.pair_pair, Sym2.eq_swap]

/-- **The factors of the components**: a component of genus `g` with `m` marked loops. -/
theorem markFactor_eq (g m : ℕ) : Cobordism.markFactor g m =
    if g = 0 ∧ m = 1 then 1 else if g = 1 ∧ m = 0 then 2 else 0 := by
  unfold Cobordism.markFactor
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> first | omega | skip
  · rw [h₂.1, pow_zero]
  · rw [h₃.1, pow_one]

end Checks.Khovanov
