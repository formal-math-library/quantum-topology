import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence

/-!
# The connecting map into a fibre

The connecting map of the homotopy fibre, moved to a spectrum with the same homotopy groups as
the homotopy fibre, such as the strict fibre of a strong level fibration.
-/

universe w u v

open CategoryTheory

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X Y : GPrespectrum.{w, u, v} 𝒰}
  (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ)

/-- The modified connecting map: the inverse of the bijection induced by `j` after the connecting
map of `f` into its homotopy fibre. For a strong level fibration `F` is the strict fibre and `j`
its embedding. -/
def fiber.connecting (f : X ⟶ Y) {F : GPrespectrum.{w, u, v} 𝒰} (j : F ⟶ homotopyFiber f)
    (hj : Function.Bijective (StableClasses.map j :
      F.homotopyGroup H T n → (homotopyFiber f).homotopyGroup H T n)) :
    Y.homotopyGroup H T (n + 1) → F.homotopyGroup H T n :=
  fun y => (Equiv.ofBijective _ hj).symm (homotopyFiber.connecting H T n f y)

end CoordinateFree.GPrespectrum
