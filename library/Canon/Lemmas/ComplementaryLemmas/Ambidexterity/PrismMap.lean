import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Prism
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Diagonal
import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles
import Canon.Lemmas.SSet.NerveSquare

/-!
# Squares of edges and prisms as maps

A square of edges of a simplicial set `X` is a map `Δ[1] ⊗ Δ[1] ⟶ X`, and a prism is a map
`Δ[1] ⊗ Δ[2] ⟶ X`.  So a cylinder `K ⊗ Δ[1] ⟶ X` has a square on every edge and a prism on every
2-simplex of `K`.

## Main results

* `ComplementaryLemmas.exists_edgeSquare`, `ComplementaryLemmas.EdgeSquare.exists_isMap`: squares and maps.
* `ComplementaryLemmas.exists_stripSquare`: the square of a cylinder on an edge.
* `ComplementaryLemmas.IsEdgePrism.of_cylinder`: the prism of a cylinder on a 2-simplex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- A triangle of the interval. -/
abbrev chain₂ (a b c : Fin 2) (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    (Δ[1] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.triangle a b c hab hbc

section

variable {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y} {u : Edge x' x} {v : Edge y' y}

/-- The square `S` is the map `g`, whose first coordinate runs from `f'` to `f`. -/
def EdgeSquare.IsMap (S : EdgeSquare f' f u v) (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
  g.app _ (unitSquareTriangle 0 1).simplex = S.lower.simplex ∧
    g.app _ (unitSquareTriangle 1 0).simplex = S.upper.simplex

/-- A map of the square with given sides is a square of edges. -/
theorem exists_edgeSquare (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hf' : g.app _ (unitSquareEdge 0 0 0 1).edge = f'.edge)
    (hf : g.app _ (unitSquareEdge 1 0 1 1).edge = f.edge)
    (hu : g.app _ (unitSquareEdge 0 0 1 0).edge = u.edge)
    (hv : g.app _ (unitSquareEdge 0 1 1 1).edge = v.edge) :
    ∃ S : EdgeSquare f' f u v, S.IsMap g := by
  have h₀ : g.app _ (unitSquareVertex 0 0) = x' :=
    ((unitSquareEdge 0 0 0 1).map g).src_eq.symm.trans ((congrArg (X.δ 1) hf').trans f'.src_eq)
  have h₁ : g.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 1 0 1 1).map g).tgt_eq.symm.trans ((congrArg (X.δ 0) hf).trans f.tgt_eq)
  let σ := (unitSquareTriangle 0 1).map g
  let τ := (unitSquareTriangle 1 0).map g
  exact ⟨⟨((unitSquareEdge 0 0 1 1).map g).ofEq h₀ h₁,
    Edge.CompStruct.mk σ.simplex (σ.d₂.trans hf') (σ.d₀.trans hv) σ.d₁,
    Edge.CompStruct.mk τ.simplex (τ.d₂.trans hu) (τ.d₀.trans hf) τ.d₁⟩, rfl, rfl⟩

/-- Every square of edges is a map. -/
theorem EdgeSquare.exists_isMap (S : EdgeSquare f' f u v) : ∃ g, S.IsMap g :=
  exists_square_map S.lower S.upper

/-- Pullback squares of edges, read on maps. -/
theorem EdgeSquare.IsMap.isPullbackSquare_iff {S : EdgeSquare f' f u v}
    {g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (h : S.IsMap g) :
    IsPullbackSquare S.lower S.upper ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map g) ((unitSquareTriangle 1 0).map g) :=
  (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map g)
    (τ₂ := (unitSquareTriangle 1 0).map g) h.1 h.2).symm

end

section

variable {x₀ x₁ x₂ x₀' x₁' x₂' : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
  {a' : Edge x₀' x₁'} {b' : Edge x₁' x₂'} {c' : Edge x₀' x₂'} {w₀ : Edge x₀' x₀} {w₁ : Edge x₁' x₁}
  {w₂ : Edge x₂' x₂}

/-- A map `Δ[1] ⊗ Δ[2] ⟶ X` with given faces is a prism. -/
theorem IsEdgePrism.of_map (R : (Δ[1] : SSet.{u}) ⊗ Δ[2] ⟶ X) {κ' : Edge.CompStruct a' b' c'}
    {κ : Edge.CompStruct a b c} {A : EdgeSquare a' a w₀ w₁} {B : EdgeSquare b' b w₁ w₂}
    {C : EdgeSquare c' c w₀ w₂}
    (h' : R.app _ (chain₂ 0 0 0, stdSimplex.triangle 0 1 2 (by decide) (by decide)) = κ'.simplex)
    (h : R.app _ (chain₂ 1 1 1, stdSimplex.triangle 0 1 2 (by decide) (by decide)) = κ.simplex)
    (hA : A.IsMap (Δ[1] ◁ stdSimplex.δ 2 ≫ R)) (hB : B.IsMap (Δ[1] ◁ stdSimplex.δ 0 ≫ R))
    (hC : C.IsMap (Δ[1] ◁ stdSimplex.δ 1 ≫ R)) : IsEdgePrism κ' κ A B C := by
  let S (t : Fin 4 →o Fin 2) (k : Fin 4 →o Fin 3) : X _⦋3⦌ :=
    R.app _ (stdSimplex.objMk t, stdSimplex.objMk k)
  let T₀ := S ⟨![0, 1, 1, 1], by decide⟩ ⟨![0, 0, 1, 2], by decide⟩
  let T₁ := S ⟨![0, 0, 1, 1], by decide⟩ ⟨![0, 1, 1, 2], by decide⟩
  let T₂ := S ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩
  have key : ∀ (t : Fin 4 →o Fin 2) (k : Fin 4 →o Fin 3) (i : Fin 4)
      (p : (Δ[1] : SSet.{u}) _⦋2⦌) (r : (Δ[2] : SSet.{u}) _⦋2⦌)
      (hp : ∀ l, stdSimplex.asOrderHom p l = t (i.succAbove l))
      (hr : ∀ l, stdSimplex.asOrderHom r l = k (i.succAbove l)),
      X.δ i (S t k) = R.app _ (p, r) := by
    intro t k i p r hp hr
    refine (δ_naturality_apply R i _).symm.trans (congrArg (R.app _) (Prod.ext ?_ ?_)) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    exacts [(hp l).symm, (hr l).symm]
  have hA₁ : R.app _ (chain₂ 0 0 1, (stdSimplex.δ 2).app _ (chain₂ 0 1 1)) = A.lower.simplex := hA.1
  have hA₂ : R.app _ (chain₂ 0 1 1, (stdSimplex.δ 2).app _ (chain₂ 0 0 1)) = A.upper.simplex := hA.2
  have hB₁ : R.app _ (chain₂ 0 0 1, (stdSimplex.δ 0).app _ (chain₂ 0 1 1)) = B.lower.simplex := hB.1
  have hB₂ : R.app _ (chain₂ 0 1 1, (stdSimplex.δ 0).app _ (chain₂ 0 0 1)) = B.upper.simplex := hB.2
  have hC₁ : R.app _ (chain₂ 0 0 1, (stdSimplex.δ 1).app _ (chain₂ 0 1 1)) = C.lower.simplex := hC.1
  have hC₂ : R.app _ (chain₂ 0 1 1, (stdSimplex.δ 1).app _ (chain₂ 0 0 1)) = C.upper.simplex := hC.2
  have key₂ : ∀ (i j : Fin 3) (p p' : (Δ[1] : SSet.{u}) _⦋2⦌) (r r' : (Δ[2] : SSet.{u}) _⦋2⦌)
      (_ : ∀ l, stdSimplex.asOrderHom p (i.succAbove l) =
        stdSimplex.asOrderHom p' (j.succAbove l))
      (_ : ∀ l, stdSimplex.asOrderHom r (i.succAbove l) =
        stdSimplex.asOrderHom r' (j.succAbove l)),
      X.δ i (R.app _ (p, r)) = X.δ j (R.app _ (p', r')) := by
    intro i j p p' r r' hp hr
    refine (δ_naturality_apply R i _).symm.trans (Eq.trans (congrArg (R.app _) (Prod.ext ?_ ?_))
      (δ_naturality_apply R j _)) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    exacts [hp l, hr l]
  let r := stdSimplex.triangle (0 : Fin 3) 1 2 (by decide) (by decide)
  refine ⟨Edge.CompStruct.mk (R.app _ (chain₂ 0 1 1, r)) ?_ ?_ ?_,
    Edge.CompStruct.mk (R.app _ (chain₂ 0 0 1, r)) ?_ ?_ ?_,
    T₀, T₁, T₂, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ((key₂ 2 1 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 1) hA₂)).trans A.upper.d₁
  · exact ((key₂ 0 0 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 0) h)).trans κ.d₀
  · exact ((key₂ 1 1 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 1) hC₂)).trans C.upper.d₁
  · exact ((key₂ 2 2 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 2) h')).trans κ'.d₂
  · exact ((key₂ 0 1 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 1) hB₂)).trans B.upper.d₁
  · exact ((key₂ 1 1 _ _ _ _ (by decide) (by decide)).trans (congrArg (X.δ 1) hC₂)).trans C.upper.d₁
  · exact (key _ _ 0 _ _ (by decide) (by decide)).trans h
  · exact key _ _ 1 _ _ (by decide) (by decide)
  · exact (key _ _ 2 _ _ (by decide) (by decide)).trans hC₂
  · exact (key _ _ 3 _ _ (by decide) (by decide)).trans hA₂
  · exact (key _ _ 0 _ _ (by decide) (by decide)).trans hB₂
  · exact key _ _ 1 _ _ (by decide) (by decide)
  · exact key _ _ 2 _ _ (by decide) (by decide)
  · exact (key _ _ 3 _ _ (by decide) (by decide)).trans hA₁
  · exact (key _ _ 0 _ _ (by decide) (by decide)).trans hB₁
  · exact (key _ _ 1 _ _ (by decide) (by decide)).trans hC₁
  · exact key _ _ 2 _ _ (by decide) (by decide)
  · exact (key _ _ 3 _ _ (by decide) (by decide)).trans h'

end

section

variable {K : SSet.{u}}

/-- The cylinder on a simplex, with the time as first coordinate. -/
noncomputable def cylinderStrip {n : ℕ} (k : K _⦋n⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ K ⊗ Δ[1] :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm k) (fst _ _)

/-- The faces of the cylinder on a simplex. -/
theorem whiskerLeft_δ_cylinderStrip {n : ℕ} (i : Fin (n + 2)) (k : K _⦋n + 1⦌) :
    Δ[1] ◁ stdSimplex.δ i ≫ cylinderStrip k = cylinderStrip (K.δ i k) := by
  rw [cylinderStrip, cylinderStrip, ← stdSimplex.δ_comp_yonedaEquiv_symm]
  rfl

variable {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y} {u : Edge x' x} {v : Edge y' y}

/-- The square of a cylinder on an edge. -/
theorem exists_stripSquare (Ψ : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌)
    (hf' : Ψ.app _ (e, stdSimplex.edge 1 0 0 le_rfl) = f'.edge)
    (hf : Ψ.app _ (e, stdSimplex.edge 1 1 1 le_rfl) = f.edge)
    (hu : Ψ.app _ (K.σ 0 (K.δ 1 e), stdSimplex.edge 1 0 1 zero_le_one) = u.edge)
    (hv : Ψ.app _ (K.σ 0 (K.δ 0 e), stdSimplex.edge 1 0 1 zero_le_one) = v.edge) :
    ∃ S : EdgeSquare f' f u v, S.IsMap (cylinderStrip e ≫ Ψ) := by
  have hid : (SSet.yonedaEquiv.symm e).app _ (stdSimplex.edge 1 0 1 zero_le_one) = e := by
    refine Eq.trans (congrArg _ ?_) (SSet.yonedaEquiv.apply_symm_apply e)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have hconst : ∀ (i : Fin 2) (r : (Δ[1] : SSet.{u}) _⦋1⦌)
      (_ : r = (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ i (stdSimplex.edge 1 0 1 zero_le_one))),
      (SSet.yonedaEquiv.symm e).app _ r = K.σ 0 (K.δ i e) := by
    rintro i _ rfl
    refine (σ_naturality_apply _ 0 _).trans (congrArg (K.σ 0) ?_)
    exact (δ_naturality_apply _ i _).trans (congrArg (K.δ i) hid)
  refine exists_edgeSquare _ ?_ ?_ ?_ ?_
  · exact (congrArg (fun k => Ψ.app _ (k, stdSimplex.edge 1 0 0 le_rfl)) hid).trans hf'
  · exact (congrArg (fun k => Ψ.app _ (k, stdSimplex.edge 1 1 1 le_rfl)) hid).trans hf
  · refine (congrArg (fun k => Ψ.app _ (k, stdSimplex.edge 1 0 1 zero_le_one)) ?_).trans hu
    exact hconst 1 _ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  · refine (congrArg (fun k => Ψ.app _ (k, stdSimplex.edge 1 0 1 zero_le_one)) ?_).trans hv
    exact hconst 0 _ (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

variable {x₀ x₁ x₂ x₀' x₁' x₂' : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
  {a' : Edge x₀' x₁'} {b' : Edge x₁' x₂'} {c' : Edge x₀' x₂'} {w₀ : Edge x₀' x₀} {w₁ : Edge x₁' x₁}
  {w₂ : Edge x₂' x₂}

/-- The cylinder on a 2-simplex is a prism. -/
theorem IsEdgePrism.of_cylinder (Ψ : K ⊗ Δ[1] ⟶ X) {κ' : Edge.CompStruct a' b' c'}
    {κ : Edge.CompStruct a b c} {A : EdgeSquare a' a w₀ w₁} {B : EdgeSquare b' b w₁ w₂}
    {C : EdgeSquare c' c w₀ w₂} {k : K _⦋2⦌} (h' : Ψ.app _ (k, chain₂ 0 0 0) = κ'.simplex)
    (h : Ψ.app _ (k, chain₂ 1 1 1) = κ.simplex) {e₀ e₁ e₂ : K _⦋1⦌} (h₀ : K.δ 0 k = e₀)
    (h₁ : K.δ 1 k = e₁) (h₂ : K.δ 2 k = e₂) (hA : A.IsMap (cylinderStrip e₂ ≫ Ψ))
    (hB : B.IsMap (cylinderStrip e₀ ≫ Ψ)) (hC : C.IsMap (cylinderStrip e₁ ≫ Ψ)) :
    IsEdgePrism κ' κ A B C := by
  subst h₀ h₁ h₂
  have hid : (SSet.yonedaEquiv.symm k).app _
      (stdSimplex.triangle 0 1 2 (by decide) (by decide)) = k := by
    refine Eq.trans (congrArg _ ?_) (SSet.yonedaEquiv.apply_symm_apply k)
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  refine IsEdgePrism.of_map (cylinderStrip k ≫ Ψ) ?_ ?_ ?_ ?_ ?_
  · exact (congrArg (fun k => Ψ.app _ (k, chain₂ 0 0 0)) hid).trans h'
  · exact (congrArg (fun k => Ψ.app _ (k, chain₂ 1 1 1)) hid).trans h
  · rwa [← Category.assoc, whiskerLeft_δ_cylinderStrip]
  · rwa [← Category.assoc, whiskerLeft_δ_cylinderStrip]
  · rwa [← Category.assoc, whiskerLeft_δ_cylinderStrip]

end

end ComplementaryLemmas
