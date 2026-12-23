import Canon.AlgebraicTopology.LoopSpace.Recognition

universe u v

namespace RecognitionSanity

/-- A map of `C`-spaces (`Operad.UnbasedAlgebra.IsHom`) is based: `f θ.base = θ'.base`. The
commutation `f θ(c; y) = θ'(c; f ∘ y)` at arity `0` reads `f θ₀(∗) = θ'₀(∗)`, and
`Operad.UnbasedAlgebra.act_zero` identifies `θ₀(∗)` with `θ.base` and `θ'₀(∗)` with `θ'.base`.
See more: May, The Geometry of Iterated Loop Spaces, §14, unnumbered prose preceding Theorem 14.4.
Catalogue: ht-def-algebra-over-an-operad-4. -/
theorem unbasedAlgebra_isHom_base {C : Operad.{u}} {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {θ : C.UnbasedAlgebra X} {θ' : C.UnbasedAlgebra Y} {f : C(X, Y)}
    (h : θ.IsHom θ' f) : f θ.base = θ'.base :=
  calc f θ.base = f (θ.act (default : C.ops 0) Fin.elim0) := by rw [θ.act_zero]
    _ = θ'.act (default : C.ops 0) (f ∘ Fin.elim0) := h _ _
    _ = θ'.base := by rw [Subsingleton.elim (f ∘ Fin.elim0) Fin.elim0]; exact θ'.act_zero

end RecognitionSanity
