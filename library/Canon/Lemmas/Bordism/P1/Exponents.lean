/-
Additive exponents on bordisms with p₁-structure from an invariant of closed manifolds.
-/
import Canon.Lemmas.Bordism.P1.WeightedGluing

/-!
# Exponents on bordisms with `p₁`-structure

An invariant of closed three-manifolds with `p₁`-structure that satisfies an exchange rule for cuts
along surfaces is the closed part of a system of exponents on all bordisms.

## Main definitions

* `BordismB.P1Cobordism.IsExchangeInvariant F`: the invariant `F` satisfies the exchange rule.
* `BordismB.P1Cobordism.exponent`, `BordismB.P1Cobordism.unionExponent`: the exponents of a bordism
  and of a disjoint union of two surfaces.

## Main results

* `BordismB.P1Cobordism.exponent_gluing`, `BordismB.P1Cobordism.exponent_sum`: gluings and disjoint
  unions.
-/

open scoped Manifold ContDiff
open Manifold AlgebraicTopology

noncomputable section

namespace BordismB

instance (M N : P1Surface) [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier] :
    IsEmpty (M.sum N).manifold.carrier :=
  inferInstanceAs (IsEmpty (M.manifold.carrier ⊕ N.manifold.carrier))

/-- The only Lagrangian subspace of the surface without points. -/
def emptyLagr : P1Surface.empty.manifold.Lagr :=
  ⟨⊥, ClosedOrientedManifold.isLagrangian_of_isEmpty _ _⟩

namespace P1Cobordism

/-- An invariant of closed three-manifolds with `p₁`-structure that satisfies the exchange rule. -/
structure IsExchangeInvariant (F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ) : Prop where
  congr : ∀ {M N : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
    {W W' : P1Cobordism M N}, W.Equiv W' → F W = F W'
  relabelIn : ∀ {M N P : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
    [IsEmpty P.manifold.carrier] (W : P1Cobordism M N)
    (f : P.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : P.Preserves M f),
    F (W.relabelIn f hf) = F W
  relabelOut : ∀ {M N P : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
    [IsEmpty P.manifold.carrier] (W : P1Cobordism M N)
    (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.manifold.carrier) (hg : N.Preserves P g),
    F (W.relabelOut g hg) = F W
  sum : ∀ {M N M' N' : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
    [IsEmpty M'.manifold.carrier] [IsEmpty N'.manifold.carrier] (W : P1Cobordism M N)
    (W' : P1Cobordism M' N'), F (W.sum W') = F W + F W'
  exchange : ∀ {S M M' N N' : P1Surface} [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]
    [IsEmpty M'.manifold.carrier] [IsEmpty N'.manifold.carrier] {A : P1Cobordism M S}
    {A' : P1Cobordism M' S} {Y : P1Cobordism S N} {Y' : P1Cobordism S N'} {X₁₁ X₁₂ X₂₁ X₂₂}
    {L₀ L₀' L L₁ L₁'} {n₁₁ n₁₂ n₂₁ n₂₂ : ℤ}, A.Glues Y X₁₁ L₀ L L₁ n₁₁ →
    A.Glues Y' X₁₂ L₀ L L₁' n₁₂ → A'.Glues Y X₂₁ L₀' L L₁ n₂₁ → A'.Glues Y' X₂₂ L₀' L L₁' n₂₂ →
    F X₁₁ - n₁₁ + (F X₂₂ - n₂₂) = F X₁₂ - n₁₂ + (F X₂₁ - n₂₁)

variable {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ} (hF : IsExchangeInvariant @F)
  {M N P S T E E' : P1Surface} [IsEmpty E.manifold.carrier] [IsEmpty E'.manifold.carrier]

/-- The number of a gluing of two caps, with its weight. -/
def pair (F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ) (A : P1Cobordism M S)
    (Y : P1Cobordism S N) (L₀ : M.manifold.Lagr) (L : S.manifold.Lagr) (L₁ : N.manifold.Lagr) : ℝ :=
  F (exists_glues A Y L₀ L L₁).choose - (exists_glues A Y L₀ L L₁).choose_spec.choose

include hF in
/-- The number of a pair of caps, from any gluing. -/
theorem pair_eq {A : P1Cobordism E S} {Y : P1Cobordism S E'} {X} {L₀ L L₁} {n : ℤ}
    (h : A.Glues Y X L₀ L L₁ n) : pair @F A Y L₀ L L₁ = F X - n := by
  obtain ⟨e, he⟩ := (exists_glues A Y L₀ L L₁).choose_spec.choose_spec.congr h (.refl _) (.refl _)
  rw [pair, hF.congr e, he]

include hF

/-- Equivalent caps have the same numbers. -/
theorem pair_congr {A A' : P1Cobordism E S} {Y Y' : P1Cobordism S E'} (e : A.Equiv A')
    (e' : Y.Equiv Y') (L₀ L L₁) : pair @F A Y L₀ L L₁ = pair @F A' Y' L₀ L L₁ := by
  obtain ⟨X, n, h⟩ := exists_glues A Y L₀ L L₁
  obtain ⟨X', n', h'⟩ := exists_glues A' Y' L₀ L L₁
  obtain ⟨e₀, rfl⟩ := h.congr h' e e'
  rw [pair_eq hF h, pair_eq hF h', hF.congr e₀]

/-- The surface without points at the outgoing end does not matter. -/
theorem pair_relabelOut (A : P1Cobordism E S) (Y : P1Cobordism S E') [IsEmpty P.manifold.carrier]
    (g : E'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.manifold.carrier) (hg : E'.Preserves P g)
    (L₀ L L₁ K) : pair @F A (Y.relabelOut g hg) L₀ L K = pair @F A Y L₀ L L₁ := by
  obtain ⟨X, n, h⟩ := exists_glues A Y L₀ L L₁
  rw [pair_eq hF h, pair_eq hF (h.relabelOut g hg K), hF.relabelOut]

/-- The exchange rule for pairs of caps. -/
theorem pair_exchange {E₁ E₁' : P1Surface} [IsEmpty E₁.manifold.carrier]
    [IsEmpty E₁'.manifold.carrier] (A : P1Cobordism E S) (A' : P1Cobordism E₁ S)
    (Y : P1Cobordism S E') (Y' : P1Cobordism S E₁')
    (L₀ L₀' L L₁ L₁') : pair @F A Y L₀ L L₁ + pair @F A' Y' L₀' L L₁' =
      pair @F A Y' L₀ L L₁' + pair @F A' Y L₀' L L₁ := by
  obtain ⟨X₁, n₁, h₁⟩ := exists_glues A Y L₀ L L₁
  obtain ⟨X₂, n₂, h₂⟩ := exists_glues A Y' L₀ L L₁'
  obtain ⟨X₃, n₃, h₃⟩ := exists_glues A' Y L₀' L L₁
  obtain ⟨X₄, n₄, h₄⟩ := exists_glues A' Y' L₀' L L₁'
  rw [pair_eq hF h₁, pair_eq hF h₂, pair_eq hF h₃, pair_eq hF h₄]
  exact hF.exchange h₁ h₂ h₃ h₄

/-- A bordism between two caps can be glued to either. -/
theorem pair_assoc {A : P1Cobordism E S} {W : P1Cobordism S T} {Y : P1Cobordism T E'}
    {B : P1Cobordism E T} {V : P1Cobordism S E'} {L₀ L L' L₁} {m n : ℤ}
    (h : A.Glues W B L₀ L L' m) (h' : W.Glues Y V L L' L₁ n) :
    pair @F A V L₀ L L₁ - n = pair @F B Y L₀ L' L₁ - m := by
  obtain ⟨X, k, hX⟩ := exists_glues B Y L₀ L' L₁
  rw [pair_eq hF hX, pair_eq hF (h.assoc h' hX)]
  push_cast
  ring

/-- The numbers of pairs of caps add up under disjoint unions. -/
theorem pair_sum {E₁ E₁' S' : P1Surface} [IsEmpty E₁.manifold.carrier]
    [IsEmpty E₁'.manifold.carrier] (A : P1Cobordism E S) (Y : P1Cobordism S E')
    (A' : P1Cobordism E₁ S') (Y' : P1Cobordism S' E₁')
    (L₀ L L₁ L₀' L' L₁') : pair @F (A.sum A') (Y.sum Y') (L₀.sum L₀') (L.sum L') (L₁.sum L₁') =
      pair @F A Y L₀ L L₁ + pair @F A' Y' L₀' L' L₁' := by
  obtain ⟨X, n, h⟩ := exists_glues A Y L₀ L L₁
  obtain ⟨X', n', h'⟩ := exists_glues A' Y' L₀' L' L₁'
  rw [pair_eq hF h, pair_eq hF h', pair_eq hF (h.sum h'), hF.sum]
  push_cast
  ring

variable (A : ∀ S, P1Cobordism P1Surface.empty S) (Y : ∀ S, P1Cobordism S P1Surface.empty)

omit hF in
variable (F) in
/-- The exponent of a bordism. -/
def exponent (W : P1Cobordism S T) (L : S.manifold.Lagr) (L' : T.manifold.Lagr) : ℝ :=
  pair @F (A S) (exists_glues W (Y T) L L' emptyLagr).choose emptyLagr L emptyLagr -
    (exists_glues W (Y T) L L' emptyLagr).choose_spec.choose -
    pair @F (A T) (Y T) emptyLagr L' emptyLagr

/-- The exponent of a bordism, from any cap. -/
theorem exponent_eq {W : P1Cobordism S T} {Z : P1Cobordism T E} {V : P1Cobordism S E} {L L' L₁}
    {n : ℤ} (h : W.Glues Z V L L' L₁ n) :
    exponent @F A Y W L L' = pair @F (A S) V emptyLagr L L₁ - n -
      pair @F (A T) Z emptyLagr L' L₁ := by
  obtain ⟨B, m, hB⟩ := exists_glues (A S) W emptyLagr L L'
  have h₁ := pair_assoc hF hB (exists_glues W (Y T) L L' emptyLagr).choose_spec.choose_spec
  have h₂ := pair_assoc hF hB h
  have h₃ := pair_exchange hF B (A T) Z (Y T) emptyLagr emptyLagr L' L₁ emptyLagr
  rw [exponent]
  linarith

/-- Equivalent bordisms have the same exponents. -/
theorem exponent_congr {W W' : P1Cobordism S T} (e : W.Equiv W') (L L') :
    exponent @F A Y W L L' = exponent @F A Y W' L L' := by
  obtain ⟨V, n, h⟩ := exists_glues W (Y T) L L' emptyLagr
  obtain ⟨V', n', h'⟩ := exists_glues W' (Y T) L L' emptyLagr
  obtain ⟨e', rfl⟩ := h.congr h' e (.refl _)
  rw [exponent_eq hF A Y h, exponent_eq hF A Y h', pair_congr hF (.refl _) e']

/-- **The exponent of a gluing.** -/
theorem exponent_gluing {U : P1Surface} {W₁ : P1Cobordism S T} {W₂ : P1Cobordism T U}
    {X : P1Cobordism S U} {L L' L''} {n : ℤ} (h : W₁.Glues W₂ X L L' L'' n) :
    exponent @F A Y X L L'' = exponent @F A Y W₁ L L' + exponent @F A Y W₂ L' L'' + n := by
  obtain ⟨V₂, n₂, h₂⟩ := exists_glues W₂ (Y U) L' L'' emptyLagr
  obtain ⟨V, m, h₃⟩ := exists_glues X (Y U) L L'' emptyLagr
  rw [exponent_eq hF A Y h₂, exponent_eq hF A Y h₃, exponent_eq hF A Y (h.assoc h₂ h₃)]
  push_cast
  ring

/-- The exponent of a mapping cylinder that carries one Lagrangian subspace to the other. -/
theorem exponent_relabelIn (Z : P1Cobordism T E)
    (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier) (hf : S.Preserves T f)
    {L : S.manifold.Lagr} {L' : T.manifold.Lagr}
    (hL : L.1.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = L'.1) (L₁) :
    exponent @F A Y ((cylinder T).relabelIn f hf) L L' =
      pair @F (A S) (Z.relabelIn f hf) emptyLagr L L₁ - pair @F (A T) Z emptyLagr L' L₁ := by
  rw [exponent_eq hF A Y (glues_relabelIn Z f hf hL L₁), Int.cast_zero, sub_zero]

omit hF in
variable (F) in
/-- The exponent of a disjoint union of two surfaces. -/
def unionExponent (S S' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) : ℝ :=
  pair @F (A S) (Y S) emptyLagr L emptyLagr + pair @F (A S') (Y S') emptyLagr L' emptyLagr -
    pair @F (A (S.sum S')) ((Y S).sum (Y S')) emptyLagr (L.sum L')
      (emptyLagr.sum emptyLagr)

/-- The exponent of a disjoint union of two surfaces, from any caps. -/
theorem unionExponent_eq {S' : P1Surface} (Z : P1Cobordism S E) (Z' : P1Cobordism S' E')
    (L L' L₁ L₁') :
    unionExponent @F A Y S S' L L' =
      pair @F (A S) Z emptyLagr L L₁ + pair @F (A S') Z' emptyLagr L' L₁' -
        pair @F (A (S.sum S')) (Z.sum Z') emptyLagr (L.sum L') (L₁.sum L₁') := by
  have h := pair_exchange hF (A (S.sum S')) ((A S).sum (A S')) (Z.sum Z') ((Y S).sum (Y S'))
    emptyLagr (emptyLagr.sum emptyLagr) (L.sum L') (L₁.sum L₁')
    (emptyLagr.sum emptyLagr)
  rw [pair_sum hF, pair_sum hF] at h
  rw [unionExponent]
  linarith

/-- **The exponent of a disjoint union of two bordisms.** -/
theorem exponent_sum {S' T' : P1Surface} (W : P1Cobordism S T) (W' : P1Cobordism S' T')
    (L L' M M') :
    exponent @F A Y (W.sum W') (L.sum L') (M.sum M') + unionExponent @F A Y S S' L L' =
      exponent @F A Y W L M + exponent @F A Y W' L' M' + unionExponent @F A Y T T' M M' := by
  obtain ⟨V, n, h⟩ := exists_glues W (Y T) L M emptyLagr
  obtain ⟨V', n', h'⟩ := exists_glues W' (Y T') L' M' emptyLagr
  rw [exponent_eq hF A Y h, exponent_eq hF A Y h', exponent_eq hF A Y (h.sum h'),
    unionExponent_eq hF A Y V V' L L' emptyLagr emptyLagr, unionExponent]
  push_cast
  ring

end P1Cobordism

end BordismB
