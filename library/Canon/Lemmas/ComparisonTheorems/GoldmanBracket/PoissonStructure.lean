/-
Goldman's bracket at the irreducible representations of a surface group and the crossing formula.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.BracketValue
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Criterion

/-!
# Goldman's bracket and the crossing formula

On a closed oriented surface Goldman's bracket at a representation with enough tangent vectors obeys
the rule of Leibniz and the crossing formula.  If such representations are dense, a Poisson
structure satisfies the crossing formula exactly when it is Goldman's bracket at all of them.

## Main results

* `ComparisonTheorems.GoldmanBracket.isBracketAt_mul`: the rule of Leibniz.
* `ComparisonTheorems.GoldmanBracket.isBracketAt_trace`: the crossing formula.
* `ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_of_isBracketAt`: the Poisson structures.
-/

open CharacterVariety FundamentalGroup Goldman Matrix
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- A set of points is Zariski dense if a regular function that vanishes on it is zero. -/
theorem dense_of_forall_eq_zero {k V : Type*} [Field k] {A : Subalgebra k (V → k)} {Z : Set V}
    (h : ∀ f ∈ A, (∀ x ∈ Z, f x = 0) → f = 0) :
    @Dense _ (AlgebraicSet.zariskiTopology A) Z := by
  let t := AlgebraicSet.zariskiTopology A
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  obtain ⟨T, hT⟩ := (AlgebraicSet.isClosed_iff A _).1 (isClosed_closure (s := Z))
  intro y
  rw [hT]
  intro f hf
  have h0 := h f.1 f.2 fun x hx => by
    have hx' : x ∈ closure Z := subset_closure hx
    rw [hT] at hx'
    exact hx' f hf
  exact congrFun h0 y

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)

section Point

variable {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
  (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ))
  (hV : Function.Bijective (firstVariation ρ))

include hS hg hc hρ hV

/-- Goldman's bracket obeys the rule of Leibniz. -/
theorem isBracketAt_mul {f h k : invariantRing (FundamentalGroup S x)} {p q : ℂ}
    (hp : IsBracketAt o x c ρ f k p) (hq : IsBracketAt o x c ρ h k q) :
    IsBracketAt o x c ρ (f * h) k (f.1 ρ * q + h.1 ρ * p) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨D, hD, hl, -, -⟩ := exists_bracketMap o hS hg hc hρ hV
  rw [hD] at hp hq ⊢
  rw [hp, hq, hl]

/-- **The crossing formula.**  Goldman's bracket of the trace functions of two curves in general
position is a sum over their crossings. -/
theorem isBracketAt_trace {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hαβ : MeetsInGeneralPosition α β)
    {γα γβ : FundamentalGroup S x} (hα : RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩)
    (hβ : RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩)
    {e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x}
    (he : ∀ st, RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2))
    {a b : invariantRing (FundamentalGroup S x)} (ha : ∀ σ, a.1 σ = (σ γα).1.trace)
    (hb : ∀ σ, b.1 σ = (σ γβ).1.trace) :
    IsBracketAt o x c ρ a b (c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
      ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace))) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨D, hD, -, -, hcross⟩ := exists_bracketMap o hS hg hc hρ hV
  rw [hD, hcross α β hαβ γα γβ hα hβ e he a b ha hb]

end Point

include hS hg hc

/-- **Poisson structures with the crossing formula.**  Let `I` be a dense set of representations at
which every cocycle is the first variation of exactly one tangent vector.  A Poisson structure
satisfies the crossing formula exactly when it is Goldman's bracket at every point of `I`. -/
theorem isGoldmanBracket_iff_of_isBracketAt
    {I : Set (FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)}
    (hI : ∀ f ∈ coordinateRing (FundamentalGroup S x), (∀ ρ ∈ I, f ρ = 0) → f = 0)
    (hρ : ∀ ρ ∈ I, IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ))
    (hV : ∀ ρ ∈ I, Function.Bijective (firstVariation ρ))
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x))) :
    IsGoldmanBracket o x c P ↔
      ∀ a b, ∀ ρ ∈ I, IsBracketAt o x c ρ a b ((P.bracket a b).1 ρ) := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  choose! D hD hl hr hcross using fun ρ h => exists_bracketMap o hS hg hc (hρ ρ h) (hV ρ h)
  refine (isGoldmanBracket_iff_of_dense o (fun f hf => hI f hf.1) hl hr
    (fun ρ hρ α β hαβ γα γβ hα hβ e he =>
      hcross ρ hρ α β hαβ γα γβ hα hβ e he _ _ (fun _ => rfl) fun _ => rfl) P).trans ?_
  exact ⟨fun h a b ρ hρ => (hD ρ hρ a b _).2 (h ρ hρ a b),
    fun h ρ hρ a b => (hD ρ hρ a b _).1 (h a b ρ hρ)⟩

end ComparisonTheorems.GoldmanBracket
