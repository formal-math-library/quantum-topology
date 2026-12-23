import Canon.Lemmas.DerivedGeometry.SliceTriangle

/-!
# Edges and triangles out of a vertex, in the slice under it

The objects of the slice under a vertex are the edges out of it, and its edges are triangles.

## Main results

* `DerivedGeometry.existsUnique_slicePoint`: the object of an edge.
* `DerivedGeometry.exists_edge_slicePoint`: the edge of a triangle.
* `DerivedGeometry.exists_swapLegs`: over a loop that squares to the identity two objects are
  exchanged.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {X : SSet.{u + 1}}

/-- The objects of the slice under a vertex are the edges out of it. -/
theorem existsUnique_slicePoint {a z : X _⦋0⦌} (e : SSet.Edge a z) :
    ∃! x : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌, (slicePointEdge x).edge = e.edge := by
  have h : ∀ (E : X _⦋1⦌) (b : X _⦋0⦌), X.δ 1 E = b →
      ∃ x : (altSlice (SSet.const b : Δ[0] ⟶ X)) _⦋0⦌, (slicePointEdge x).edge = E := by
    rintro E _ rfl
    exact ⟨edgePoint E, slicePointEdge_edgePoint E⟩
  refine existsUnique_of_exists_of_unique (h e.edge a e.src_eq) fun x y hx hy => ?_
  have hσ : snd ((Δ[0] : SSet.{u + 1}) ⊗ Δ[0]) Δ[1] ≫
      lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ stdSimplex.ext₀
      stdSimplex.ext₀) (by simp)
  have h₁ : x.1.1 = y.1.1 := by
    have h := yonedaEquiv.injective (hx.trans hy.symm)
    rw [← Category.id_comp x.1.1, ← hσ, Category.assoc, h, ← Category.assoc, hσ, Category.id_comp]
  have h₂ : snd (Δ[0] : SSet.{u + 1}) Δ[0] ≫ x.1.2 = snd _ _ ≫ y.1.2 :=
    x.2.2.symm.trans ((congrArg (ι₁ ≫ ·) h₁).trans y.2.2)
  refine Subtype.ext (Prod.ext h₁ ?_)
  have h := congrArg (lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ ·) h₂
  simpa using h

/-- The object of an edge lies over its end. -/
theorem forget_eq_of_slicePointEdge {a z : X _⦋0⦌} (e : SSet.Edge a z)
    {x : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (h : (slicePointEdge x).edge = e.edge) :
    (altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x = z :=
  (slicePointEdge x).tgt_eq.symm.trans ((congrArg _ h).trans e.tgt_eq)

/-- The coordinate of the square on the triangle that collapses the side over `0`. -/
def triangleCoordinate : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun p => stdSimplex.objMk
    ⟨fun a => ⟨(stdSimplex.asOrderHom p.2 a).1 +
        min (stdSimplex.asOrderHom p.1.2 a).1 (stdSimplex.asOrderHom p.2 a).1,
        by have := (stdSimplex.asOrderHom p.2 a).isLt; change _ < 3; omega⟩,
      fun a b h => by
        have h₁ := Fin.le_def.1 ((stdSimplex.asOrderHom p.1.2).monotone h)
        have h₂ := Fin.le_def.1 ((stdSimplex.asOrderHom p.2).monotone h)
        exact Fin.le_def.2 (Nat.add_le_add h₂ (min_le_min h₁ h₂))⟩
  naturality _ _ _ := rfl

theorem ι₀_triangleCoordinate :
    (ι₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ _) ≫ triangleCoordinate =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact SSet.stdSimplex.ext _ _ fun a => Fin.ext (show 0 + min _ 0 = 0 by simp)

theorem ι₁_triangleCoordinate :
    (ι₁ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ _) ≫ triangleCoordinate = snd _ _ ≫ stdSimplex.δ 0 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine SSet.stdSimplex.ext _ _ fun a => Fin.ext ?_
  show 1 + min (stdSimplex.asOrderHom p.2 a).1 1 = (stdSimplex.asOrderHom p.2 a).1 + 1
  have h : (stdSimplex.asOrderHom p.2 a).1 < 2 := (stdSimplex.asOrderHom p.2 a).isLt
  omega

/-- The first vertex of a triangle is the start of its first edge. -/
theorem const_zero_of_triangle (σ : X _⦋2⦌) :
    (yonedaEquiv.symm σ).app _ (stdSimplex.obj₀Equiv.symm 0) = X.δ 1 (X.δ 2 σ) := by
  refine Eq.trans ?_ (congrArg (fun τ => X.δ 1 (X.δ 2 τ)) (yonedaEquiv.apply_symm_apply σ))
  refine Eq.trans ?_ (congrArg (X.δ 1)
    (yonedaEquiv_naturality (SimplexCategory.δ 2) (yonedaEquiv.symm σ)).symm)
  refine Eq.trans ?_ (yonedaEquiv_naturality (SimplexCategory.δ 1) _).symm
  exact congrArg ((yonedaEquiv.symm σ).app _) (SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl)

/-- A triangle gives two objects of the slice under its first vertex, its two edges from there,
and an edge between them over the third. -/
theorem exists_triangleLegs (σ : X _⦋2⦌) :
    ∃ (s t : (altSlice (SSet.const (X.δ 1 (X.δ 2 σ)) : Δ[0] ⟶ X)) _⦋0⦌) (ω : SSet.Edge s t),
      (ω.map (altSlice.forget (SSet.const (X.δ 1 (X.δ 2 σ)) : Δ[0] ⟶ X))).edge = X.δ 0 σ ∧
      (slicePointEdge s).edge = X.δ 2 σ ∧ (slicePointEdge t).edge = X.δ 1 σ := by
  let S := altSlice (SSet.const (X.δ 1 (X.δ 2 σ)) : Δ[0] ⟶ X)
  let ψ : S _⦋1⦌ := ⟨⟨triangleCoordinate ≫ yonedaEquiv.symm σ,
      stdSimplex.δ 0 ≫ yonedaEquiv.symm σ⟩, by
    constructor
    · rw [← Category.assoc, ι₀_triangleCoordinate, SSet.const_comp, SSet.comp_const]
      exact congrArg SSet.const (const_zero_of_triangle σ)
    · exact (Category.assoc _ _ _).symm.trans
        ((ι₁_triangleCoordinate =≫ _).trans (Category.assoc _ _ _))⟩
  refine ⟨_, _, SSet.Edge.mk ψ rfl rfl, ?_, ?_, ?_⟩
  · exact (yonedaEquiv_naturality (SimplexCategory.δ 0) (yonedaEquiv.symm σ)).symm.trans
      (congrArg (X.δ 0) (yonedaEquiv.apply_symm_apply σ))
  all_goals
    refine Eq.trans ?_ (congrArg (X.δ _) (yonedaEquiv.apply_symm_apply σ))
    refine Eq.trans ?_ (yonedaEquiv_naturality (SimplexCategory.δ _) (yonedaEquiv.symm σ)).symm
    exact congrArg ((yonedaEquiv.symm σ).app _)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)

/-- A triangle gives an edge between the objects of its two edges from the first vertex. -/
theorem exists_edge_slicePoint {a b c : X _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} (σ : SSet.Edge.CompStruct f g h)
    {x y : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (hx : (slicePointEdge x).edge = f.edge)
    (hy : (slicePointEdge y).edge = h.edge) :
    ∃ ω : SSet.Edge x y, (forgetEdge ω).edge = g.edge := by
  obtain ⟨s, t, ω, hω, hs, ht⟩ := exists_triangleLegs σ.simplex
  have ha : X.δ 1 (X.δ 2 σ.simplex) = a := by rw [σ.d₂]; exact f.src_eq
  replace hs := hs.trans σ.d₂
  replace ht := ht.trans σ.d₁
  replace hω := hω.trans σ.d₀
  revert s t ω
  rw [ha]
  intro s t ω hs ht hω
  obtain rfl : s = x := (existsUnique_slicePoint f).unique hs hx
  obtain rfl : t = y := (existsUnique_slicePoint h).unique ht hy
  exact ⟨ω, hω⟩

/-- An edge gives two objects of the slice under its source, the identity and itself, and an edge
between them over it. -/
theorem exists_loopLegs {z z' : X _⦋0⦌} (E : SSet.Edge z z') :
    ∃ (s t : (altSlice (SSet.const z : Δ[0] ⟶ X)) _⦋0⦌) (ω : SSet.Edge s t),
      (altSlice.forget (SSet.const z : Δ[0] ⟶ X)).app _ s = z ∧
      (altSlice.forget (SSet.const z : Δ[0] ⟶ X)).app _ t = z' ∧
      (ω.map (altSlice.forget (SSet.const z : Δ[0] ⟶ X))).edge = E.edge ∧
      (slicePointEdge s).edge = X.σ 0 z ∧ (slicePointEdge t).edge = E.edge := by
  obtain ⟨s, hs, -⟩ := existsUnique_slicePoint (SSet.Edge.id z)
  obtain ⟨t, ht, -⟩ := existsUnique_slicePoint E
  obtain ⟨ω, hω⟩ := exists_edge_slicePoint (SSet.Edge.CompStruct.idComp E) hs ht
  exact ⟨s, t, ω, forget_eq_of_slicePointEdge _ hs, forget_eq_of_slicePointEdge _ ht, hω, hs, ht⟩

/-- Over a loop that squares to the identity, the objects of the identity and of the loop are
exchanged. -/
theorem exists_swapLegs {a : X _⦋0⦌} {L : SSet.Edge a a}
    (c : SSet.Edge.CompStruct L L (SSet.Edge.id a)) :
    ∃ (x y : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌) (e₁ : SSet.Edge x y) (e₂ : SSet.Edge y x),
      (forgetEdge e₁).edge = L.edge ∧ (forgetEdge e₂).edge = L.edge ∧
        (slicePointEdge x).edge = (SSet.Edge.id a).edge ∧ (slicePointEdge y).edge = L.edge := by
  obtain ⟨x, hx, -⟩ := existsUnique_slicePoint (SSet.Edge.id a)
  obtain ⟨y, hy, -⟩ := existsUnique_slicePoint L
  obtain ⟨e₁, h₁⟩ := exists_edge_slicePoint (SSet.Edge.CompStruct.idComp L) hx hy
  obtain ⟨e₂, h₂⟩ := exists_edge_slicePoint c hy hx
  exact ⟨x, y, e₁, e₂, h₁, h₂, hx, hy⟩

end DerivedGeometry
