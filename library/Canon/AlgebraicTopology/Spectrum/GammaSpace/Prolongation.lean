import Canon.AlgebraicTopology.Spectrum.GammaSpace

universe u v

open CategoryTheory Limits Opposite MonoidalCategory Simplicial FinBasedSet

noncomputable section

namespace GammaSpace

/-- An element `x ∈ F(m₊)` of a Γ-set `F` is degenerate if it lies in the image of
`F(α) : F((m-1)₊) → F(m₊)` for some based map `α : (m-1)₊ → m₊`; for `m = 0` there is no such
`α` and no element of `F(0₊)` is degenerate. Non-degenerate means not degenerate.
See more: Schwede, Global homotopy theory, p. 756, unnumbered.
Catalogue: ht-def-degenerate-element. -/
def IsDegenerate (F : FinBasedSet ⥤ Type u) {m : ℕ} (x : F.obj (plus m)) : Prop :=
  ∃ n, n + 1 = m ∧ ∃ α : plus n ⟶ plus m, x ∈ Set.range (F.map α)

/-- `C_m(K) ⊆ K^m`: the tuples `(k_1, …, k_m)` with pairwise distinct coordinates, all different
from the basepoint `k₀`; `C_0(K)` is the one-point set of the empty tuple. For a based space `K`
it carries the subspace topology of `K^m`.
See more: Schwede, Global homotopy theory, p. 756, unnumbered.
Catalogue: ht-def-the-set-c-m-k-of-pairwise-distinct-non-basepoint-tuples-in-k. -/
def distinctTuples {K : Type v} (k₀ : K) (m : ℕ) : Set (Fin m → K) :=
  {s | Function.Injective s ∧ ∀ i, s i ≠ k₀}

/-- A reduction datum `(σ, δ, u, x)` for `(y, s) ∈ F(m₊) × K^m`: a surjective `σ : m₊ → k₊`, an
injective `δ : l₊ → k₊`, `u ∈ C_k(K)` and a non-degenerate `x ∈ F(l₊)` with `F(σ)(y) = F(δ)(x)`
and `s = σ_*(u)`, i.e. `s_i = u_{σ(i)}`, read as `k₀` when `σ(i)` is the basepoint.
See more: Schwede, Global homotopy theory, proof of Proposition B.24 (ii), unnumbered.
Catalogue: ht-def-reduction-datum-for-an-element-of-f-m-k-m. -/
structure ReductionDatum (F : FinBasedSet ⥤ Type u) {K : Type v} (k₀ : K) {m : ℕ}
    (y : F.obj (plus m)) (s : Fin m → K) where
  /-- the target `k₊` of `σ` and the source `l₊` of `δ` -/
  (k l : ℕ)
  /-- the surjection `σ : m₊ → k₊` -/
  σ : plus m ⟶ plus k
  surjective_σ : Function.Surjective σ.hom.toFun
  /-- the injection `δ : l₊ → k₊` -/
  δ : plus l ⟶ plus k
  injective_δ : Function.Injective δ.hom.toFun
  /-- the tuple `u ∈ C_k(K)` -/
  u : Fin k → K
  u_mem : u ∈ distinctTuples k₀ k
  /-- the non-degenerate element `x ∈ F(l₊)` -/
  x : F.obj (plus l)
  not_isDegenerate : ¬ IsDegenerate F x
  map_σ : F.map σ y = F.map δ x
  s_eq : s = fun i => (σ.hom.toFun (some i)).elim k₀ u

/-- A Γ-subspace `E ⊆ X`: subsets `E(A) ⊆ X(A)` with `X(α)(E(A)) ⊆ E(B)` (a subfunctor of the
underlying Γ-set), nonempty at `0₊`, so that `E` with the subspace topologies is a Γ-space.
See more: Schwede, Global homotopy theory, Proposition B.26, unnumbered.
Catalogue: ht-def-subspace-of-a-space. -/
structure Subspace (X : GammaSpace.{u}) where
  /-- the levelwise subsets `E(A) ⊆ X(A)` -/
  toSubfunctor : Subfunctor (X.obj ⋙ forget TopCat)
  nonempty_zero : (toSubfunctor.obj (plus 0)).Nonempty

/-- The Γ-space `A ↦ E(A)`, each `E(A)` with the subspace topology of `X(A)`; reduced since
`E(0₊)` is a nonempty subset of the point `X(0₊)`.
See more: Schwede, Global homotopy theory, Proposition B.26, unnumbered.
Catalogue: ht-def-subspace-of-a-space. -/
def Subspace.toGammaSpace {X : GammaSpace.{u}} (E : X.Subspace) : GammaSpace.{u} :=
  ⟨{ obj A := TopCat.of {x : X.obj.obj A // x ∈ E.toSubfunctor.obj A}
     map f := TopCat.ofHom ⟨fun x => ⟨X.obj.map f x.1, E.toSubfunctor.map f x.2⟩,
       ((X.obj.map f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
     map_id A := by ext x; exact ConcreteCategory.congr_hom (X.obj.map_id A) x.1
     map_comp f g := by ext x; exact ConcreteCategory.congr_hom (X.obj.map_comp f g) x.1 },
    let ⟨h⟩ := X.property
    ⟨⟨⟨⟨E.nonempty_zero.some, E.nonempty_zero.some_mem⟩⟩,
      fun y => Subtype.ext ((h.uniq _).trans (h.uniq _).symm)⟩⟩⟩

/-- The inclusion `E ⟶ X` of Γ-spaces, levelwise the subspace inclusion `E(A) ⊆ X(A)`.
See more: Schwede, Global homotopy theory, Proposition B.26, unnumbered.
Catalogue: ht-def-subspace-of-a-space. -/
def Subspace.ι {X : GammaSpace.{u}} (E : X.Subspace) : E.toGammaSpace ⟶ X :=
  ObjectProperty.homMk
    { app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, naturality _ _ _ := rfl }

end GammaSpace
