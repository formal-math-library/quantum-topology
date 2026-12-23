import Canon.Geometry.Manifold.Bordism.Framed
import Canon.Topology.VectorBundle.Framing
import Canon.AlgebraicTopology.Bordism.Basic

open Bundle Manifold Set
open scoped ContDiff

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

universe u

/-- A *stably framed closed `k`-manifold over `X`* `(V, γ, g)`: a closed (compact, boundaryless)
Hausdorff smooth `k`-manifold `V` with a continuous map `g : V → X` and a stable framing
`γ : TV ⊕ εᵃ ≅ εᵏ⁺ᵃ` of its tangent bundle. `V = ∅` is allowed.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.16.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Example 1.8
(stable framing); Lück, A Basic Introduction to Surgery Theory, Definition 6.7; Rognes, Spectral
Sequences.
Catalogue: ht-def-framed-bordism-over-a-space. -/
structure StablyFramedSingularManifold (X : Type*) [TopologicalSpace X] (k : ℕ) extends
    SingularManifold.{u} X ∞ (𝓡 k) where
  [t2Space : T2Space M]
  /-- The stable tangential framing `γ`. -/
  framing : StableTangentialFraming (𝓡 k) M

attribute [instance] StablyFramedSingularManifold.t2Space

namespace StablyFramedSingularManifold

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- A *stably framed bordism over `X`* from `(V₀, γ₀, g₀)` to `(V₁, γ₁, g₁)`: a bordism `W`
(compact, Hausdorff, modelled on `ℝᵏ × [0, ∞)`, `∂W ≅ V₀ ⊔ V₁`) with a map `G : W → X` extending
`g₀` and `g₁`, and a stable framing `τ` of `TW` that restricts to `γ₀` and `γ₁`: some
representative `T : TW ⊕ εᵃ ≅ εᵏ⁺¹⁺ᵃ` of `τ` sends `dj v + c ν` to `(Γ v, c)` for a representative
`Γ` of `γᵢ` at the same level, `ν` the inward normal on `V₀` and the outward one on `V₁`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.16.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Example 1.8
(stable framing); Lück, A Basic Introduction to Surgery Theory, Definition 6.7; Rognes, Spectral
Sequences.
Catalogue: ht-def-framed-bordism-over-a-space. -/
structure Bordism (s t : StablyFramedSingularManifold.{u} X k) extends
    SingularManifold.Bordism s.toSingularManifold t.toSingularManifold where
  /-- The stable framing `τ` of `W`. -/
  framing : StableTangentialFraming ((𝓡 k).prod (𝓡∂ 1)) W
  /-- `τ` restricts to `γ₀` on the incoming end, with the inward normal. -/
  restrict_inl : ∃ (a : ℕ) (T : Bundle.Framing ℝ ((𝔼 k × 𝔼 1) × (Fin a → ℝ))
      ((TangentSpace ((𝓡 k).prod (𝓡∂ 1)) : W → Type _) ×ᵇ Trivial W (Fin a → ℝ)))
      (Γ : Bundle.Framing ℝ (𝔼 k × (Fin a → ℝ))
        ((TangentSpace (𝓡 k) : s.M → Type _) ×ᵇ Trivial s.M (Fin a → ℝ))),
      framing = Quot.mk _ ⟨a, Quotient.mk _ T⟩ ∧ s.framing = Quot.mk _ ⟨a, Quotient.mk _ Γ⟩ ∧
      ∀ p (v : TangentSpace (𝓡 k) p) (c : ℝ) (w : Fin a → ℝ),
        (T.toTrivialization ⟨incl (.inl p),
            (mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (incl ∘ Sum.inl) p v +
            (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((incl ∘ Sum.inl) p) from
              ((0 : 𝔼 k), c • EuclideanSpace.single 0 1)), w)⟩).2 =
          (((Γ.toTrivialization ⟨p, (v, w)⟩).2.1, c • EuclideanSpace.single 0 1),
            (Γ.toTrivialization ⟨p, (v, w)⟩).2.2)
  /-- `τ` restricts to `γ₁` on the outgoing end, with the outward normal. -/
  restrict_inr : ∃ (a : ℕ) (T : Bundle.Framing ℝ ((𝔼 k × 𝔼 1) × (Fin a → ℝ))
      ((TangentSpace ((𝓡 k).prod (𝓡∂ 1)) : W → Type _) ×ᵇ Trivial W (Fin a → ℝ)))
      (Γ : Bundle.Framing ℝ (𝔼 k × (Fin a → ℝ))
        ((TangentSpace (𝓡 k) : t.M → Type _) ×ᵇ Trivial t.M (Fin a → ℝ))),
      framing = Quot.mk _ ⟨a, Quotient.mk _ T⟩ ∧ t.framing = Quot.mk _ ⟨a, Quotient.mk _ Γ⟩ ∧
      ∀ p (v : TangentSpace (𝓡 k) p) (c : ℝ) (w : Fin a → ℝ),
        (T.toTrivialization ⟨incl (.inr p),
            (mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (incl ∘ Sum.inr) p v +
            (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((incl ∘ Sum.inr) p) from
              ((0 : 𝔼 k), (-c) • EuclideanSpace.single 0 1)), w)⟩).2 =
          (((Γ.toTrivialization ⟨p, (v, w)⟩).2.1, c • EuclideanSpace.single 0 1),
            (Γ.toTrivialization ⟨p, (v, w)⟩).2.2)

/-- `(V₀, γ₀, g₀)` is *stably framed bordant over `X`* to `(V₁, γ₁, g₁)`: there is a stably framed
bordism `(W, τ)` from `(V₀, γ₀)` to `(V₁, γ₁)` with a map `G : W → X` extending `g₀` and `g₁`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.16.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Example 1.8
(stable framing); Lück, A Basic Introduction to Surgery Theory, Definition 6.7; Rognes, Spectral
Sequences.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def FramedBordantOver (s t : StablyFramedSingularManifold.{u} X k) : Prop :=
  Nonempty (Bordism s t)

variable {Y : Type*} [TopologicalSpace Y]

/-- The pushforward of a stably framed closed `k`-manifold `(V, γ, g)` over `X` along
`φ : C(X, Y)`: the same stably framed manifold `(V, γ)` over `Y` by `φ ∘ g`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 211.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Proposition
2.2; Lück, A Basic Introduction to Surgery Theory, Definition 6.8.
Catalogue: ht-def-framed-bordism-group. -/
def map (s : StablyFramedSingularManifold.{u} X k) (φ : C(X, Y)) :
    StablyFramedSingularManifold.{u} Y k :=
  { s with f := φ ∘ s.f, hf := φ.continuous.comp s.hf }

variable (X k) in
/-- The relations of `Ω^fr_k(X)`: `[s] = [t]` for `s` stably framed bordant to `t` over `X`, and
`[r] = [s] + [t]` for `r` diffeomorphic to `s ⊔ t` over `X` by `φ`, the framing of `r` pulling back
along `φ` to those of `s` and `t` (representatives `R`, `S`, `S'` at a common level with
`R (dφ v, w) = S (v, w)` on `s` and `R (dφ v, w) = S' (v, w)` on `t`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 211.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Proposition
2.2; Lück, A Basic Introduction to Surgery Theory, Definition 6.8.
Catalogue: ht-def-framed-bordism-group. -/
inductive Rel : FreeAbelianGroup (StablyFramedSingularManifold.{u} X k) →
    FreeAbelianGroup (StablyFramedSingularManifold.{u} X k) → Prop
  | bordant (s t : StablyFramedSingularManifold.{u} X k) : FramedBordantOver s t →
      Rel (.of s) (.of t)
  | sum (r s t : StablyFramedSingularManifold.{u} X k)
      (φ : Diffeomorph (𝓡 k) (𝓡 k) (s.M ⊕ t.M) r.M ∞) : r.f ∘ φ = Sum.elim s.f t.f →
      (∃ (a : ℕ) (R : Bundle.Framing ℝ (𝔼 k × (Fin a → ℝ))
          ((TangentSpace (𝓡 k) : r.M → Type _) ×ᵇ Trivial r.M (Fin a → ℝ)))
        (S : Bundle.Framing ℝ (𝔼 k × (Fin a → ℝ))
          ((TangentSpace (𝓡 k) : s.M → Type _) ×ᵇ Trivial s.M (Fin a → ℝ)))
        (S' : Bundle.Framing ℝ (𝔼 k × (Fin a → ℝ))
          ((TangentSpace (𝓡 k) : t.M → Type _) ×ᵇ Trivial t.M (Fin a → ℝ))),
        r.framing = Quot.mk _ ⟨a, Quotient.mk _ R⟩ ∧ s.framing = Quot.mk _ ⟨a, Quotient.mk _ S⟩ ∧
        t.framing = Quot.mk _ ⟨a, Quotient.mk _ S'⟩ ∧
        (∀ p (v : TangentSpace (𝓡 k) p) (w : Fin a → ℝ),
          (R.toTrivialization ⟨φ (.inl p), (mfderiv (𝓡 k) (𝓡 k) (φ ∘ Sum.inl) p v, w)⟩).2 =
            (S.toTrivialization ⟨p, (v, w)⟩).2) ∧
        ∀ p (v : TangentSpace (𝓡 k) p) (w : Fin a → ℝ),
          (R.toTrivialization ⟨φ (.inr p), (mfderiv (𝓡 k) (𝓡 k) (φ ∘ Sum.inr) p v, w)⟩).2 =
            (S'.toTrivialization ⟨p, (v, w)⟩).2) →
      Rel (.of r) (.of s + .of t)

end StablyFramedSingularManifold

/-- The *framed bordism group* `Ω^fr_k(X)`: stably framed bordism classes over `X` of stably
framed closed `k`-manifolds over `X`, with disjoint union. It is presented as the free abelian
group on stably framed manifolds over `X` modulo `[s] = [t]` for `s` framed bordant to `t` over `X`
and `[r] = [s] + [t]` for `r ≅ s ⊔ t`; that every element is a single class `[s]` and that
`Ω^fr_k(X) ≅ πᵏˢ(X₊)` (Theorem 8.17) are statements. For `X = ∅` it is trivial.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 211.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Proposition
2.2; Lück, A Basic Introduction to Surgery Theory, Definition 6.8.
Catalogue: ht-def-framed-bordism-group. -/
abbrev FramedBordismGroup (X : Type*) [TopologicalSpace X] (k : ℕ) : Type _ :=
  FreeAbelianGroup (StablyFramedSingularManifold.{u} X k) ⧸
    AddSubgroup.closure {x | ∃ a b, StablyFramedSingularManifold.Rel.{u} X k a b ∧ x = a - b}

/-- The framed bordism class `[V, γ, g] ∈ Ω^fr_k(X)` of a stably framed closed `k`-manifold over
`X`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 211.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Proposition
2.2; Lück, A Basic Introduction to Surgery Theory, Definition 6.8.
Catalogue: ht-def-framed-bordism-group. -/
def FramedBordismGroup.mk {X : Type*} [TopologicalSpace X] {k : ℕ}
    (s : StablyFramedSingularManifold.{u} X k) : FramedBordismGroup.{u} X k :=
  QuotientAddGroup.mk (FreeAbelianGroup.of s)

/-- The pushforward `f_* : Ω^fr_k(X) →+ Ω^fr_k(Y)`, `[V, γ, g] ↦ [V, γ, f ∘ g]`, for
`f : C(X, Y)`: it sends framed bordisms `(W, τ, G)` over `X` to `(W, τ, f ∘ G)` over `Y`, and
disjoint unions over `X` to those over `Y`. That `X ↦ Ω^fr_k(X)` with these maps is naturally
isomorphic to `X ↦ πᵏˢ(X₊)` (Theorem 8.17) is a statement.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 211.
See more: Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1 and Proposition
2.2; Lück, A Basic Introduction to Surgery Theory, Definition 6.8.
Catalogue: ht-def-framed-bordism-group. -/
def FramedBordismGroup.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (f : C(X, Y)) : FramedBordismGroup.{u} X k →+ FramedBordismGroup.{u} Y k :=
  QuotientAddGroup.map _ _ (FreeAbelianGroup.map fun s => s.map f) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨a, b, h, rfl⟩
      refine AddSubgroup.subset_closure ⟨_, _, ?_, map_sub _ _ _⟩
      cases h <;> simp only [FreeAbelianGroup.map_of_apply, map_add]
      all_goals first
        | (rename_i hb
           obtain ⟨b⟩ := hb
           refine .bordant _ _ ⟨{ b with
             F := f ∘ b.F
             continuous_F := f.continuous.comp b.continuous_F
             F_comp_incl := ?_ }⟩
           funext z
           change f ((b.F ∘ b.incl) z) = _
           rw [b.F_comp_incl]
           cases z <;> rfl)
        | (rename_i ψ h₁ h₂
           refine .sum _ _ _ ψ ?_ h₂
           funext z
           change f ((_ ∘ ψ) z) = _
           rw [h₁]
           cases z <;> rfl)

/-- An *invariant of unoriented bordism* with values in the abelian group `G`: a homomorphism
`w : Ω^O_n → G` from the `n`-th unoriented bordism group `Ω^O_n = 𝔑ₙ(pt)`
(`UnorientedCobordismGroup`). Its value on a closed `n`-manifold `M` is `w [M]`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.10.
See more: Freed, Bordism: Old and New, Lecture 1, Overview; Ranicki, Algebraic and Geometric Surgery,
Definition 6.22; Rognes, Chromatic Homotopy Theory, Chapter 6: Smooth Bordism, Definition 2.1.
Catalogue: ht-def-unoriented-bordism-invariant. -/
abbrev UnorientedBordismInvariant (G : Type*) [AddCommGroup G] (n : ℕ) : Type _ :=
  UnorientedCobordismGroup.{u} PUnit.{1} n →+ G
