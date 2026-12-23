import Canon.Geometry.Manifold.Bordism.Local.Locality

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace StructuredManifoldSite.Locality.InfiniteDirections

open CategoryTheory.SmoothMultisimplicialPresheaf

/-- Auxiliary definition for the construction cited below: the constant presheaf `U ↦ Δ[1]` on
`Cart`, the first factor `Y` of the probe.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
abbrev intervalPresheaf : CartesianSpaceᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj (SSet.stdSimplex.obj ⦋1⦌)

/-- Auxiliary definition for the construction cited below: the index `(U, ⟨1⟩, (⦋0⦌)_{k ∈ ι})`
of the site `Cart × Γ × Δ^ι`, every simplicial direction at `⦋0⦌`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
abbrev probeIndex (ι : Type) (U : CartesianSpace) : SmoothMultisimplicialIndex ι :=
  ((op U, FinPointed.of 1), op fun _ => ⦋0⦌)

/-- Auxiliary lemma for the construction cited below: for any index type `ι`, `Δ[1] ⊠̃ 𝟙_Day`
has two distinct vertices at `probeIndex ι U`, the pairs `(0, 𝟙)` and `(1, 𝟙)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
theorem cartTensor_two_vertices (ι : Type) (U : CartesianSpace) :
    ∃ x y : (((cartTensor ι).obj intervalPresheaf).obj (dayUnit ι)).obj (probeIndex ι U) _⦋0⦌,
      x ≠ y := by
  let x : Δ[1] _⦋0⦌ × (FinPointed.of 1 ⟶ FinPointed.of 1) :=
    (SSet.stdSimplex.obj₀Equiv.symm 0, 𝟙 _)
  let y : Δ[1] _⦋0⦌ × (FinPointed.of 1 ⟶ FinPointed.of 1) :=
    (SSet.stdSimplex.obj₀Equiv.symm 1, 𝟙 _)
  refine ⟨x, y, fun h => ?_⟩
  have h' : SSet.stdSimplex.obj₀Equiv x.1 = SSet.stdSimplex.obj₀Equiv y.1 :=
    congrArg (fun z => SSet.stdSimplex.obj₀Equiv z.1) h
  simp only [x, y, Equiv.apply_symm_apply] at h'
  exact absurd h' (by decide)

/-- Fact (1): the declaration evaluated at the index type `ι = ℕ` (infinitely many
simplicial directions), `Y = Δ[1]` constant on `Cart`, `X` the Day unit: at the index
`(U, ⟨1⟩, (⦋0⦌)_{k ∈ ℕ})` the tensoring `Y ⊠̃ X` has two distinct vertices.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
theorem cartTensor_nat_two_vertices (U : CartesianSpace) :
    ∃ x y : (((cartTensor ℕ).obj intervalPresheaf).obj (dayUnit ℕ)).obj (probeIndex ℕ U) _⦋0⦌,
      x ≠ y :=
  cartTensor_two_vertices ℕ U

/-- Fact (2): the index type `ℕ` of fact (1) is not the source's `Fin d` for any
`d`: there is no bijection `ℕ ≃ Fin d` (the print's `Δ^{×d}` has finitely many directions).
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
theorem nat_not_fin : ¬ ∃ d : ℕ, Nonempty (ℕ ≃ Fin d) := by
  rintro ⟨d, ⟨e⟩⟩
  have : Finite ℕ := Finite.of_equiv (Fin d) e.symm
  exact not_finite ℕ

/-- The printed case given back: at `ι = Fin d` (the print's `Δ^{×d}`) the same two vertices.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
theorem cartTensor_fin_two_vertices (d : ℕ) (U : CartesianSpace) :
    ∃ x y : (((cartTensor (Fin d)).obj intervalPresheaf).obj (dayUnit (Fin d))).obj
      (probeIndex (Fin d) U) _⦋0⦌, x ≠ y :=
  cartTensor_two_vertices (Fin d) U

end StructuredManifoldSite.Locality.InfiniteDirections

end
