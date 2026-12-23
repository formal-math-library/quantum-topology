import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# Tests of the mapping space of two objects of an ∞-category

* The mapping space `X(x, y)`, with its projections to `Hom(Δ¹, X)` and to `Δ⁰`, is the fibre
  product of the source and target map of the arrows of `X` with the point `(x, y)`.
* A map `A ⟶ X(x, y)` is a map `Δ¹ × A ⟶ X` that is constant at `x` on `{0} × A` and constant at
  `y` on `{1} × A`; in particular the vertices of `X(x, y)` are the edges of `X` from `x` to `y`.
* Examples: in the standard simplex `Δⁿ`, the nerve of the order `0 < ⋯ < n`, the mapping space
  from `a` to `b` is a point when `a ≤ b`. In the nerve of a category the vertices of the mapping
  space from `x` to `y` are the morphisms from `x` to `y`, and every simplex is constant: the
  mapping space is the set of morphisms, as a constant simplicial set.
* Non-examples: in `Δⁿ` the mapping space from `a` to `b` is empty unless `a ≤ b`; so in `Δ¹`
  there is an arrow from `0` to `1`, none from `1` to `0`, and one arrow only from `0` to `0`.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-! ### The form of the definition -/

/-- The mapping space, with its projections to the arrows of `X` and to `Δ⁰`, is the fibre
product of the source and target map `(s, t) : Hom(Δ¹, X) ⟶ X × X` with the point `(x, y)`. -/
theorem mapSpace_isPullback (X : SSet.{u}) (x y : X _⦋0⦌) :
    IsPullback (pullback.fst _ _ : X.mapSpace x y ⟶ (ihom Δ[1]).obj X) (pullback.snd _ _)
      (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
        (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X))
      (lift (const x) (const y)) :=
  IsPullback.of_hasPullback _ _

/-! ### Maps into the mapping space -/

section Maps

variable {X : SSet.{u}} {x y : X _⦋0⦌} {A : SSet.{u}}

/-- The family of arrows `Δ¹ × A ⟶ X` of a map `A ⟶ X(x, y)` is constant at `x` on `{0} × A`
and constant at `y` on `{1} × A`. -/
theorem mapSpace_lift_const_comp_uncurry (g : A ⟶ X.mapSpace x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫
        MonoidalClosed.uncurry (g ≫ pullback.fst _ _) = const x ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫
        MonoidalClosed.uncurry (g ≫ pullback.fst _ _) = const y :=
  ⟨mapSpace.lift_const_zero_comp_arrows g, mapSpace.lift_const_one_comp_arrows g⟩

/-- Every map `Δ¹ × A ⟶ X` that is constant at `x` on `{0} × A` and constant at `y` on
`{1} × A` is the family of arrows of exactly one map `A ⟶ X(x, y)`. -/
theorem mapSpace_existsUnique_hom (h : Δ[1] ⊗ A ⟶ X)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ h = const x)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ h = const y) :
    ∃! g : A ⟶ X.mapSpace x y, MonoidalClosed.uncurry (g ≫ pullback.fst _ _) = h :=
  mapSpace.existsUnique_arrows_eq h h₀ h₁

/-- The vertices of the mapping space `X(x, y)` are the edges of `X` from `x` to `y`. -/
theorem mapSpace_nonempty_vertices_equiv_edge (X : SSet.{u}) (x y : X _⦋0⦌) :
    Nonempty (((Δ[0] : SSet.{u}) ⟶ X.mapSpace x y) ≃ X.Edge x y) :=
  ⟨Equiv.ofBijective _ mapSpace.edge_bijective⟩

end Maps

/-! ### Standard simplices -/

section StdSimplex

variable {n : ℕ} {a b : Fin (n + 1)}

/-- In the standard simplex `Δⁿ`, the mapping space from a vertex `a` to a vertex `b ≥ a` is a
point. -/
theorem mapSpace_stdSimplex_nonempty_iso (hab : a ≤ b) :
    Nonempty ((Δ[n] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm a)
      (stdSimplex.obj₀Equiv.symm b) ≅ Δ[0]) :=
  ⟨(mapSpace.isTerminalStdSimplex hab).uniqueUpToIso stdSimplex.isTerminalObj₀⟩

/-- In the standard simplex `Δⁿ`, the mapping space from a vertex `a` to a vertex `b` is empty
unless `a ≤ b`: it has no simplex of any dimension. -/
theorem mapSpace_stdSimplex_isEmpty_hom (hab : ¬ a ≤ b) (m : ℕ) :
    IsEmpty ((Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm a)
      (stdSimplex.obj₀Equiv.symm b)) :=
  mapSpace.isEmpty_hom_stdSimplex hab m

end StdSimplex

/-- In `Δ¹` there is an arrow from the vertex `0` to the vertex `1`. -/
theorem mapSpace_stdSimplex_one_nonempty_zero_one :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1)) :=
  ⟨(mapSpace.isTerminalStdSimplex (Fin.zero_le 1)).from _⟩

/-- In `Δ¹` there is no arrow from the vertex `1` to the vertex `0`. -/
theorem mapSpace_stdSimplex_one_isEmpty_one_zero :
    IsEmpty ((Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm 1)
      (stdSimplex.obj₀Equiv.symm 0)) :=
  mapSpace.isEmpty_hom_stdSimplex (by decide) 0

/-- In `Δ¹` there is only one arrow from the vertex `0` to itself. -/
theorem mapSpace_stdSimplex_one_subsingleton_zero_zero :
    Subsingleton ((Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).mapSpace (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 0)) :=
  ⟨fun g g' => (mapSpace.isTerminalStdSimplex le_rfl).hom_ext g g'⟩

/-! ### Nerves of categories -/

section Nerve

variable {C : Type u} [Category.{u} C]

/-- In the nerve of a category, the vertices of the mapping space from `x` to `y` are the
morphisms from `x` to `y`: each morphism is the edge of exactly one vertex. -/
theorem mapSpace_nerve_existsUnique_vertex {x y : C} (f : x ⟶ y) :
    ∃! g : Δ[0] ⟶ (nerve C).mapSpace (nerveEquiv.symm x) (nerveEquiv.symm y),
      mapSpace.edge g = nerve.edgeMk f :=
  mapSpace.nerve_existsUnique_edge_eq f

/-- In the nerve of a category, the mapping spaces are constant simplicial sets: every simplex
factors through each of its vertices. -/
theorem mapSpace_nerve_eq_from_comp {n : ℕ} {x y : (nerve C) _⦋0⦌}
    (g : (Δ[n] : SSet.{u}) ⟶ (nerve C).mapSpace x y) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    g = stdSimplex.isTerminalObj₀.from Δ[n] ≫ (const v : Δ[0] ⟶ Δ[n]) ≫ g :=
  mapSpace.nerve_eq_from_comp g v

end Nerve

end SSet
