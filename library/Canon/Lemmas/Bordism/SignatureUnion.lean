/-
The disjoint unions of cells of the signature bordism bicategory are the explicit ones, up to
diffeomorphism.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.SignatureTwoHomSum

/-!
# Disjoint unions of cells with bounding manifolds, up to diffeomorphism

The disjoint union of two 1-morphisms, or of two representatives of 2-morphisms, is given by a
recognition principle, with inclusions into a third one.  Such inclusions are the same thing as a
diffeomorphism from the explicit disjoint union, whose manifolds lie side by side.

## Main definitions

* `BordismB.CSig.Hom.IsDiffeomorphism`, `BordismB.CSig.TwoHom.IsDiffeomorphism`: diffeomorphisms
  of all the manifolds of a cell, compatible with the orientations and the collars.

## Main results

* `BordismB.CSig.Hom.isDisjointUnion_iff`, `BordismB.CSig.TwoHom.isDisjointUnion_iff`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- The map `j` is an **orientation-preserving diffeomorphism**: a bijective local diffeomorphism
which preserves the orientations. -/
def IsOrientedDiffeomorphism (oA : Manifold.Orientation I A) (oX : Manifold.Orientation I X)
    (j : A → X) : Prop :=
  Bijective j ∧ IsLocalDiffeomorph I I ∞ j ∧ oA.Preserves oX j

/-- Two inclusions present a disjoint union when together they are a diffeomorphism from the two
manifolds side by side. -/
theorem isDisjointUnion_iff_elim {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X} :
    IsDisjointUnion I oA oB oX j₁ j₂ ↔
      IsOrientedDiffeomorphism (oA.sum oB) oX (Sum.elim j₁ j₂) := by
  rw [IsOrientedDiffeomorphism, isLocalDiffeomorph_sum_iff, Manifold.Orientation.preserves_sum_iff,
    Bijective, Sum.elim_injective, ← range_eq_univ, Sum.elim_range]
  simp only [IsDisjointUnion, Sum.elim_comp_inl, Sum.elim_comp_inr, isCompl_iff, codisjoint_iff,
    disjoint_range_iff]
  tauto

end Manifolds

/-- A map on a disjoint union is given by its values on the two summands. -/
theorem exists_eq_elim {P Q Y : Type} (j : P ⊕ Q → Y) :
    ∃ (j₁ : P → Y) (j₂ : Q → Y), j = Sum.elim j₁ j₂ :=
  ⟨j ∘ Sum.inl, j ∘ Sum.inr, (Sum.elim_comp_inl_inr j).symm⟩

namespace CSig

variable {A B A' B' A'' B'' : Obj}

/-- The maps `σ` and `τ` of the bounding surfaces of the ends, `φ` of the surfaces and `κ` of the
bounding 3-manifolds are a **diffeomorphism** from the 1-morphism `f` onto `h`: each is an
orientation-preserving diffeomorphism, and they carry the collars of `f` to those of `h`, that of
the bounding 3-manifold over each of the three pieces of the closed-up surface and those of the two
ends of the surface. -/
def Hom.IsDiffeomorphism (f : Hom A B) (h : Hom A'' B'')
    (σ : A.bounding.carrier → A''.bounding.carrier)
    (τ : B.bounding.carrier → B''.bounding.carrier) (φ : f.bordism.carrier → h.bordism.carrier)
    (κ : f.bounding.carrier → h.bounding.carrier) : Prop :=
  IsOrientedDiffeomorphism A.bounding.orientation A''.bounding.orientation σ ∧
    IsOrientedDiffeomorphism B.bounding.orientation B''.bounding.orientation τ ∧
    IsOrientedDiffeomorphism f.bordism.orientation h.bordism.orientation φ ∧
    IsOrientedDiffeomorphism f.bounding.orientation h.bounding.orientation κ ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclBordism (φ p)) =
      κ (f.bounding.targetCollar (t, f.inclBordism p))) ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclIn (σ p)) =
      κ (f.bounding.targetCollar (t, f.inclIn p))) ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclOut (τ p)) =
      κ (f.bounding.targetCollar (t, f.inclOut p))) ∧
    (∀ t a c, A''.bounding.outEnd c = σ (A.bounding.outEnd a) →
      h.bordism.inCollar (t, c) = φ (f.bordism.inCollar (t, a))) ∧
    ∀ t b c, B''.bounding.outEnd c = τ (B.bounding.outEnd b) →
      h.bordism.outCollar (t, c) = φ (f.bordism.outCollar (t, b))

/-- **Disjoint unions of 1-morphisms**: the inclusions of `f` and `g` in `h` present `h` as their
disjoint union exactly when together they are a diffeomorphism from the 1-morphism `f.sum g`, whose
manifolds are those of `f` and `g` side by side, onto `h`. -/
theorem Hom.isDisjointUnion_iff {f : Hom A B} {g : Hom A' B'} {h : Hom A'' B''}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier}
    {k₂ : g.bounding.carrier → h.bounding.carrier} :
    f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂ ↔
      (f.sum g).IsDiffeomorphism h (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) (Sum.elim j₁ j₂)
        (Sum.elim k₁ k₂) := by
  simp only [Hom.IsDisjointUnion, isDisjointUnion_iff_elim]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h5', h6, h6', h7, h7', ⟨h8, h8'⟩, h9, h9'⟩
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
    · rintro t (p | p)
      exacts [h5 t p, h5' t p]
    · rintro t (p | p)
      exacts [h6 t p, h6' t p]
    · rintro t (p | p)
      exacts [h7 t p, h7' t p]
    · rintro t (a | a) c hc
      exacts [h8 t a c hc, h8' t a c hc]
    · rintro t (b | b) c hc
      exacts [h9 t b c hc, h9' t b c hc]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2⟩, h3, h4, fun t p => h5 t (.inl p), fun t p => h5 t (.inr p),
      fun t p => h6 t (.inl p), fun t p => h6 t (.inr p), fun t p => h7 t (.inl p),
      fun t p => h7 t (.inr p), ⟨fun t a => h8 t (.inl a), fun t a => h8 t (.inr a)⟩,
      fun t b => h9 t (.inl b), fun t b => h9 t (.inr b)⟩

variable {f f' : Hom A B} {g g' : Hom A' B'} {h h' : Hom A'' B''}

/-- The maps `σ` and `τ` of the bounding surfaces of the objects, `κ` and `μ` of the bounding
3-manifolds of the source and of the target, `φ` of the bordisms and `ψ` of the bounding 4-manifolds
are a **diffeomorphism** from `x` onto `z`: they are orientation-preserving diffeomorphisms, part of
diffeomorphisms from the 1-morphisms `f` and `f'` onto `h` and `h'`, and they carry the collars of
`x` to those of `z`, the four of the bordism and that of the bounding 4-manifold over each of the
five pieces of the closed-up 3-manifold. -/
def TwoHom.IsDiffeomorphism (x : TwoHom f f') (z : TwoHom h h')
    (σ : A.bounding.carrier → A''.bounding.carrier)
    (τ : B.bounding.carrier → B''.bounding.carrier) (κ : f.bounding.carrier → h.bounding.carrier)
    (μ : f'.bounding.carrier → h'.bounding.carrier) (φ : x.bordism.carrier → z.bordism.carrier)
    (ψ : x.bounding.carrier → z.bounding.carrier) : Prop :=
  (∃ m, f.IsDiffeomorphism h σ τ m κ ∧
      ∀ u p, z.bordism.sourceCollar (u, m p) = φ (x.bordism.sourceCollar (u, p))) ∧
    (∃ n, f'.IsDiffeomorphism h' σ τ n μ ∧
      ∀ u p, z.bordism.targetCollar (u, n p) = φ (x.bordism.targetCollar (u, p))) ∧
    IsOrientedDiffeomorphism x.bordism.orientation z.bordism.orientation φ ∧
    IsOrientedDiffeomorphism x.bounding.orientation z.bounding.orientation ψ ∧
    (∀ v (u : Icc (0 : ℝ) 1) (a : A.manifold.carrier) (c : A''.manifold.carrier),
      A''.bounding.outEnd c = σ (A.bounding.outEnd a) →
        z.bordism.inCollar (v, (u, c)) = φ (x.bordism.inCollar (v, (u, a)))) ∧
    (∀ v (u : Icc (0 : ℝ) 1) (b : B.manifold.carrier) (c : B''.manifold.carrier),
      B''.bounding.outEnd c = τ (B.bounding.outEnd b) →
        z.bordism.outCollar (v, (u, c)) = φ (x.bordism.outCollar (v, (u, b)))) ∧
    (∀ v p, z.bounding.collar (v, z.inclBordism (φ p)) =
      ψ (x.bounding.collar (v, x.inclBordism p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclSource (κ p)) =
      ψ (x.bounding.collar (v, x.inclSource p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclTarget (μ p)) =
      ψ (x.bounding.collar (v, x.inclTarget p))) ∧
    (∀ v (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      z.bounding.collar (v, z.inclIn (u, σ p)) = ψ (x.bounding.collar (v, x.inclIn (u, p)))) ∧
    ∀ v (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      z.bounding.collar (v, z.inclOut (u, τ p)) = ψ (x.bounding.collar (v, x.inclOut (u, p)))

/-- **Disjoint unions of representatives of 2-morphisms**: the inclusions of `x` and `y` in `z`
present `z` as their disjoint union exactly when together they are a diffeomorphism from `x.sum y`,
whose manifolds are those of `x` and `y` side by side, onto `z`. -/
theorem TwoHom.isDisjointUnion_iff {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'}
    {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier} :
    x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂ ↔
      (x.sum y).IsDiffeomorphism z (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) (Sum.elim k₁ k₂)
        (Sum.elim l₁ l₂) (Sum.elim j₁ j₂) (Sum.elim i₁ i₂) := by
  simp only [TwoHom.IsDisjointUnion, isDisjointUnion_iff_elim, Hom.isDisjointUnion_iff]
  constructor
  · rintro ⟨⟨m₁, m₂, hm, h1, h1'⟩, ⟨n₁, n₂, hn, h2, h2'⟩, h3, h4, h4', h5, h5', h6, h7, h7', h8,
      h8', h9, h9', h10, h10', h11, h11'⟩
    refine ⟨⟨Sum.elim m₁ m₂, hm, ?_⟩, ⟨Sum.elim n₁ n₂, hn, ?_⟩, h3, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro u (p | p)
      exacts [h1 u p, h1' u p]
    · rintro u (p | p)
      exacts [h2 u p, h2' u p]
    · rintro v u (a | a) c hc
      exacts [h4 v u a c hc, h4' v u a c hc]
    · rintro v u (b | b) c hc
      exacts [h5 v u b c hc, h5' v u b c hc]
    · rintro v (p | p)
      exacts [h7 v p, h7' v p]
    · rintro v (p | p)
      exacts [h8 v p, h8' v p]
    · rintro v (p | p)
      exacts [h9 v p, h9' v p]
    · rintro v u (p | p)
      exacts [h10 v u p, h10' v u p]
    · rintro v u (p | p)
      exacts [h11 v u p, h11' v u p]
  · rintro ⟨⟨m, hm, h1⟩, ⟨n, hn, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    obtain ⟨m₁, m₂, rfl⟩ := exists_eq_elim m
    obtain ⟨n₁, n₂, rfl⟩ := exists_eq_elim n
    exact ⟨⟨m₁, m₂, hm, fun u p => h1 u (.inl p), fun u p => h1 u (.inr p)⟩,
      ⟨n₁, n₂, hn, fun u p => h2 u (.inl p), fun u p => h2 u (.inr p)⟩, h3,
      fun v u a => h5 v u (.inl a), fun v u a => h5 v u (.inr a), fun v u b => h6 v u (.inl b),
      fun v u b => h6 v u (.inr b), h4, fun v p => h7 v (.inl p), fun v p => h7 v (.inr p),
      fun v p => h8 v (.inl p), fun v p => h8 v (.inr p), fun v p => h9 v (.inl p),
      fun v p => h9 v (.inr p), fun v u p => h10 v u (.inl p), fun v u p => h10 v u (.inr p),
      fun v u p => h11 v u (.inl p), fun v u p => h11 v u (.inr p)⟩

end CSig

end BordismB
