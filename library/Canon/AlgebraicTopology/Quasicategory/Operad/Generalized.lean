import Canon.AlgebraicTopology.Quasicategory.Operad.Unital
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

variable {O C : SSet.{u}}

local notation "Λ₂" => (Λ[2, 2] : SSet)
local notation "ι₂" => (leftConeIncl.app Λ₂ : Λ₂ ⟶ leftCone Λ₂)

/-- `d : (Λ²₂)^◁ → N(Fin∗)` is an *inert pullback square*: its edges are inert and, for its legs
`e k` to the vertices `k` of `Λ²₂`, each `i ∈ ⟨m⟩°` survives `e 0` or `e 1`, and `e 2` if both.
See more: Lurie, Higher Algebra, Definition 2.3.2.1.
See more: Lurie, Higher Algebra, Remark 2.3.2.4.
Catalogue: ht-def-generalized-operad.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
def IsInertPullbackSquare (d : leftCone Λ₂ ⟶ finPointedNerve.{u}) : Prop :=
  (∀ e : (leftCone Λ₂) _⦋1⦌, FinPointed.inert (d.app _ e).down.hom) ∧
  ∀ (w : Fin 3 → Λ₂ _⦋0⦌) (e : Fin 3 → (leftCone Λ₂) _⦋1⦌),
    (∀ k, (w k).1 = stdSimplex.obj₀Equiv.symm k ∧
      (leftCone Λ₂).δ 1 (e k) = yonedaEquiv (leftConePoint.app Λ₂ : Δ[0] ⟶ leftCone Λ₂) ∧
      (leftCone Λ₂).δ 0 (e k) = (ι₂).app _ (w k)) →
    let s (k : Fin 3) (i : ℕ) : Prop := ∃ h : i < (show ℕ from (d.app _ (e k)).down.left),
      ((d.app _ (e k)).down.hom.hom.toFun (some ⟨i, h⟩)).isSome
    ∀ i < (show ℕ from (d.app _ (e 0)).down.left), (s 0 i ∨ s 1 i) ∧ (s 0 i → s 1 i → s 2 i)

/-- `p : O^⊗ ⟶ N(Fin∗)` is a *generalized ∞-operad*: an inner fibration with (1) coCartesian lifts
of inert edges, (2) inert cospans over an inert pullback square complete to inert squares over it
(the square of fibres is a pullback), (3) inert squares over one are `p`-limit diagrams.
See more: Lurie, Higher Algebra, Definition 2.3.2.1.
Catalogue: ht-def-generalized-operad. -/
def IsGeneralizedInfinityOperad (p : O ⟶ finPointedNerve.{u}) : Prop :=
  innerFibrations p ∧
  (∀ (x : O _⦋0⦌) (g : finPointedNerve.{u} _⦋1⦌), FinPointed.inert g.down.hom →
    finPointedNerve.δ 1 g = p.app _ x →
      ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ p.app _ e = g ∧ IsCocartesianEdge p e) ∧
  (∀ (c₀ : Λ₂ ⟶ O) (d : leftCone Λ₂ ⟶ finPointedNerve.{u}), IsInertPullbackSquare d →
    (∀ e : Λ₂ _⦋1⦌, IsInertOver p (c₀.app _ e)) → ι₂ ≫ d = c₀ ≫ p →
    ∃ c : leftCone Λ₂ ⟶ O, ι₂ ≫ c = c₀ ∧ c ≫ p = d ∧
      ∀ e : (leftCone Λ₂) _⦋1⦌, IsInertOver p (c.app _ e)) ∧
  ∀ c : leftCone Λ₂ ⟶ O, IsInertPullbackSquare (c ≫ p) →
    (∀ e : (leftCone Λ₂) _⦋1⦌, IsInertOver p (c.app _ e)) →
    ∀ (m : ℕ) (σ : join.obj ((∂Δ[m + 1] : SSet.{u}), Λ₂) ⟶ O)
      (τ : join.obj (Δ[m + 1], Λ₂) ⟶ finPointedNerve.{u}) (v : Δ[0] ⟶ (∂Δ[m + 1] : SSet.{u})),
      v ≫ ∂Δ[m + 1].ι = const (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1))) →
      join.map (X := (Δ[0], Λ₂)) (Y := (_, Λ₂)) (v, 𝟙 _) ≫ σ = c →
      join.map (X := (_, Λ₂)) (Y := (Δ[m + 1], Λ₂)) (∂Δ[m + 1].ι, 𝟙 _) ≫ τ = σ ≫ p →
      ∃ ω : join.obj (Δ[m + 1], Λ₂) ⟶ O,
        join.map (X := (_, Λ₂)) (Y := (Δ[m + 1], Λ₂)) (∂Δ[m + 1].ι, 𝟙 _) ≫ ω = σ ∧ ω ≫ p = τ

/-- A small generalized ∞-operad, bundled: the objects of `Opgn∞`.
See more: Lurie, Higher Algebra, Definition 2.3.2.1.
Catalogue: ht-def-generalized-operad. -/
structure GeneralizedInfinityOperad where
  /-- The total simplicial set `O^⊗`. -/
  toSSet : SSet.{u}
  /-- The structure map `O^⊗ → N(Fin∗)`. -/
  proj : toSSet ⟶ finPointedNerve.{u}
  isGeneralized : IsGeneralizedInfinityOperad proj

namespace GeneralizedInfinityOperad

/-- `O^{⊗,♮}`: `O^⊗` marked by its inert edges (`IsInertOver`) and its degenerate ones.
See more: Lurie, Higher Algebra, Definition 2.3.2.2.
Catalogue: ht-def-inert-morphisms-maps-of-generalized-operads-and-alg-o-o0. -/
def toPreoperad (O : GeneralizedInfinityOperad.{u}) : Preoperad.{u} where
  toSSet := O.toSSet
  marked := {e | IsInertOver O.proj e} ∪ O.toSSet.degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := O.proj
  marked_inert e := by
    rintro (⟨h, -⟩ | h)
    · exact h
    obtain ⟨m, hm, f, y, hy⟩ := degenerate_app_apply h O.proj
    obtain rfl : m = 0 := by omega
    rw [← hy]
    have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
        FinPointed.inert (a.map φ) := by
      obtain rfl : i = j := Subsingleton.elim _ _
      rw [show φ = 𝟙 i from rfl, a.map_id]
      exact fun k => ⟨some k, rfl, fun _ h => h⟩
    exact key y.down _ _ _

/-- The simplicial enrichment of `Opgn∞`: `Map(O, O') = Map_{POp∞}(O^{⊗,♮}, O'^{⊗,♮})`.
See more: Lurie, Higher Algebra, Notation 2.3.2.7.
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
instance : EnrichedCategory SSet.{u} GeneralizedInfinityOperad.{u} where
  Hom O O' := Preoperad.mapSpace O.toPreoperad O'.toPreoperad
  id O := eId SSet.{u} O.toPreoperad
  comp O O' O'' := eComp SSet.{u} O.toPreoperad O'.toPreoperad O''.toPreoperad
  id_comp O O' := e_id_comp SSet.{u} O.toPreoperad O'.toPreoperad
  comp_id O O' := e_comp_id SSet.{u} O.toPreoperad O'.toPreoperad
  assoc O₁ O₂ O₃ O₄ := e_assoc SSet.{u} O₁.toPreoperad O₂.toPreoperad O₃.toPreoperad O₄.toPreoperad

/-- `Opgn∞ = N(POp∞°)`: the simplicial nerve of the simplicially enriched category of
generalized ∞-operads, whose objects are the `O^{⊗,♮}`.
See more: Lurie, Higher Algebra, Notation 2.3.2.7.
Catalogue: ht-not-the-category-opgn-of-generalized-operads. -/
def infinityCategory : SSet.{u + 1} :=
  SimplicialNerve (ForgetEnrichment SSet.{u} GeneralizedInfinityOperad.{u})

/-- `γ : O^⊗ → O'^⊗` *assembles* `O^⊗` to the ∞-operad `O'^⊗`: a map of generalized ∞-operads
such that composition with `γ` is an equivalence `Alg_{O'}(O'') → Alg_O(O'')` for every `O''^⊗`.
See more: Lurie, Higher Algebra, Definition 2.3.3.1.
Catalogue: ht-def-assembly-of-a-generalized-operad. -/
def IsAssembly {O : GeneralizedInfinityOperad.{u}} {O' : InfinityOperad.{u}}
    (γ : O.toSSet ⟶ O'.toSSet) : Prop :=
  ∃ hγ : IsOperadMap O.proj O'.proj γ, ∀ O'' : InfinityOperad.{u},
    ∃ θ : (operadAlgebras O'.proj O''.proj : SSet.{u}) ⟶ operadAlgebras O.proj O''.proj,
      θ ≫ (operadAlgebras O.proj O''.proj).ι =
        (operadAlgebras O'.proj O''.proj).ι ≫ relativeFunctorSpace.precomp γ hγ.1 O''.proj ∧
      IsCategoricalEquivalence θ

/-- An *assembly* of `O^⊗`: an ∞-operad `O'^⊗` and a map `γ` exhibiting it (`IsAssembly`).
See more: Lurie, Higher Algebra, Definition 2.3.3.1.
Catalogue: ht-def-assembly-of-a-generalized-operad. -/
structure Assembly (O : GeneralizedInfinityOperad.{u}) where
  /-- The ∞-operad `O'^⊗ = Assem(O^⊗)`. -/
  target : InfinityOperad.{u}
  /-- The assembly map `γ : O^⊗ → O'^⊗`. -/
  map : O.toSSet ⟶ target.toSSet
  isAssembly : IsAssembly map

/-- `Assem : Opgn∞ → Op∞`, left adjoint to `Op∞ ⊆ Opgn∞`, pointwise: a unit `O^⊗ → Assem(O^⊗)`.
See more: Lurie, Higher Algebra, Remark 2.3.3.3.
Catalogue: ht-con-the-assembly-functor-assem-opgn-op. -/
abbrev AssemblyFunctor : Type (u + 1) := ∀ O : GeneralizedInfinityOperad.{u}, O.Assembly

end GeneralizedInfinityOperad

/-- The pattern of the generalized ∞-operadic model structure on `POp∞`: inert (and degenerate)
edges, all 2-simplices, and the inert pullback squares.
See more: Lurie, Higher Algebra, Remark 2.3.2.4.
Catalogue: ht-con-generalized-operadic-model-structure-on-pop. -/
def generalizedOperadPattern : CategoricalPattern finPointedNerve.{u} where
  markedEdges := {e | FinPointed.inert e.down.hom} ∪ finPointedNerve.degenerate 1
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_union_right
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := {d : leftCone Λ₂ ⟶ finPointedNerve.{u} // IsInertPullbackSquare d}
  diagramBase _ := Λ₂
  diagram d := d.1
  diagram_edge_mem d e := Or.inl (d.2.1 e)
  diagram_triangle_mem _ _ := trivial

/-- `p : O^⊗ → C × N(Fin∗)` is a *`C`-family of ∞-operads* (`C` a quasi-category): a categorical
fibration, (a) coCartesian lifts in `O^⊗_C` of inert maps, (b) those of the `ρⁱ` form `p`-limit
cones, (c) every fibre `O^⊗_C → N(Fin∗)` is an ∞-operad.
See more: Lurie, Higher Algebra, Definition 2.3.2.10.
Catalogue: ht-def-c-family-of-operads. -/
def IsCFamilyOfOperads (p : O ⟶ C ⊗ finPointedNerve.{u}) : Prop :=
  Quasicategory C ∧ categoricalFibrations p ∧
  (∀ (x : O _⦋0⦌) (g : finPointedNerve.{u} _⦋1⦌), FinPointed.inert g.down.hom →
    finPointedNerve.δ 1 g = (p ≫ snd _ _).app _ x → ∃ e : O _⦋1⦌, O.δ 1 e = x ∧
      (p ≫ snd _ _).app _ e = g ∧ (p ≫ fst _ _).app _ e = C.σ 0 ((p ≫ fst _ _).app _ x) ∧
      IsCocartesianEdge p e) ∧
  (∀ (n : ℕ) (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), (p ≫ snd _ _).app _ x = finStarVertex n →
    (∀ i, O.δ 1 (e i) = x ∧ (p ≫ snd _ _).app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
      (p ≫ fst _ _).app _ (e i) = C.σ 0 ((p ≫ fst _ _).app _ x) ∧ IsCocartesianEdge p (e i)) →
    IsDiscreteRelativeLimit p x e) ∧
  ∀ c : C _⦋0⦌,
    IsInfinityOperad (pullback.fst (p ≫ fst _ _) (const (X := Δ[0]) c) ≫ p ≫ snd _ _)

/-- A `C`-family `p` is *unital*: every object `x` of `O^⊗_⟨0⟩` is `p`-initial.
See more: Lurie, Higher Algebra, Definition 2.4.3.13.
Catalogue: ht-def-unital-c-family-of-operads. -/
def IsUnitalOperadFamily (p : O ⟶ C ⊗ finPointedNerve.{u}) : Prop :=
  IsCFamilyOfOperads p ∧ ∀ x : O _⦋0⦌, (p ≫ snd _ _).app _ x = finStarVertex 0 →
    ∀ (m : ℕ) (σ : (∂Δ[m + 1] : SSet.{u}) ⟶ O) (τ : Δ[m + 1] ⟶ C ⊗ finPointedNerve.{u}),
      (∀ v : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌, v.1 = stdSimplex.obj₀Equiv.symm 0 → σ.app _ v = x) →
      ∂Δ[m + 1].ι ≫ τ = σ ≫ p → ∃ ω : Δ[m + 1] ⟶ O, ∂Δ[m + 1].ι ≫ ω = σ ∧ ω ≫ p = τ

/-- A generalized ∞-operad is *unital*: its equivalent `C`-family (HA 2.3.2.13) is unital.
See more: Lurie, Higher Algebra, Remark 2.4.3.15.
Catalogue: ht-def-unital-generalized-operad. -/
def IsUnitalGeneralizedInfinityOperad (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsGeneralizedInfinityOperad p ∧ ∃ (C O' : SSet.{u}) (q : O' ⟶ C ⊗ finPointedNerve.{u})
    (f : O ⟶ O'), f ≫ q ≫ snd _ _ = p ∧ IsCategoricalEquivalence f ∧ IsUnitalOperadFamily q

/-- An ∞-operad is *reduced*: unital (HA 2.3.1.1), with `O^⊗_⟨1⟩ → Δ⁰` a trivial fibration.
See more: Lurie, Higher Algebra, Definition 2.3.4.1.
Catalogue: ht-def-reduced-operad-2. -/
def IsReducedInfinityOperad (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsInfinityOperad p ∧ IsUnitalInfinityOperad p ∧ trivialFibrations (toUnit (underlyingCategory p))

/-- An ∞-operad family is *reduced*: `O^⊗_⟨0⟩` is Kan and the fibres of its `C`-family are reduced.
See more: Lurie, Higher Algebra, Definition 2.3.4.2.
Catalogue: ht-def-reduced-operad-family-generalized-operad. -/
def IsReducedOperadFamily (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsGeneralizedInfinityOperad p ∧ KanComplex (fiber p (finStarVertex 0)) ∧
  ∃ (C O' : SSet.{u}) (q : O' ⟶ C ⊗ finPointedNerve.{u}) (f : O ⟶ O'), f ≫ q ≫ snd _ _ = p ∧
    IsCategoricalEquivalence f ∧ IsCFamilyOfOperads q ∧
    ∀ c : C _⦋0⦌,
      IsReducedInfinityOperad (pullback.fst (q ≫ fst _ _) (const (X := Δ[0]) c) ≫ q ≫ snd _ _)

end SSet
