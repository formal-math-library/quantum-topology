/-
The index along continuous families of symbols.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.Stability
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Invariance of the index along continuous families of symbols

Operators form a vector space, a linear map takes each to its symbol in a normed space, and those
with symbol in an open set `U` are Fredholm. A continuous path of symbols in `U` need not consist
of symbols of operators, only of limits of such; its balls inside `U` meet the range of the symbol
map, and two operators with symbols in one ball are joined by a segment of Fredholm operators.
So the index is constant along the path.

## Main results

* `EllipticFredholm.eq_of_isPreconnected_symbol`: a quantity constant on the segments in `U` is
  constant on a preconnected set of symbols.
* `EllipticFredholm.eq_of_continuous_path_of_dense`: values at the ends of a path of limits of
  a dense subspace.
-/

open Set Metric Topology

namespace EllipticFredholm

variable {𝕜 V S : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S]

/-- A quantity that agrees at the ends of every segment of operators with symbols in `U` is
constant on every preconnected set of limits of symbols in `U`. -/
theorem eq_of_isPreconnected_symbol {α : Type*} (σ : V →ₗ[𝕜] S) {U C : Set S} (hU : IsOpen U)
    (ind : V → α)
    (hseg : ∀ a b, (∀ t : unitInterval, σ (a + ((t : ℝ) : 𝕜) • (b - a)) ∈ U) → ind a = ind b)
    (hC : IsPreconnected C) (hCU : C ⊆ U) (hCd : C ⊆ closure (range σ)) {a b : V} (ha : σ a ∈ C)
    (hb : σ b ∈ C) : ind a = ind b := by
  let _ : NormedSpace ℝ S := .restrictScalars ℝ 𝕜 S
  have hball : ∀ {p : S} {ε : ℝ}, ball p ε ⊆ U → ∀ x y, σ x ∈ ball p ε → σ y ∈ ball p ε →
      ind x = ind y := fun {p ε} hsub x y hx hy => hseg x y fun t => hsub (by
    rw [map_add, map_smul, map_sub, ← RCLike.real_smul_eq_coe_smul]
    exact (convex_ball p ε).add_smul_sub_mem hx hy t.2)
  set G : Set S := {p | ∃ ε > 0, ball p ε ⊆ U ∧ ∀ x, σ x ∈ ball p ε → ind x = ind a}
  set G' : Set S := {p | ∃ ε > 0, ball p ε ⊆ U ∧ ∀ x, σ x ∈ ball p ε → ind x ≠ ind a}
  have hopen : ∀ P : α → Prop,
      IsOpen {p | ∃ ε > 0, ball p ε ⊆ U ∧ ∀ x, σ x ∈ ball p ε → P (ind x)} := fun P => by
    refine Metric.isOpen_iff.2 fun p ⟨ε, hε, h₁, h₂⟩ => ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
    have hle : ball q (ε / 2) ⊆ ball p ε :=
      ball_subset_ball' (by linarith [mem_ball.1 hq])
    exact ⟨ε / 2, half_pos hε, hle.trans h₁, fun x hx => h₂ x (hle hx)⟩
  have hne : ∀ p ∈ C, ∀ ε > 0, ∃ x, σ x ∈ ball p ε := fun p hp ε hε => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 (hCd hp) ε hε
    exact ⟨x, by rwa [mem_ball, dist_comm]⟩
  have hcov : C ⊆ G ∪ G' := fun p hp => by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU p (hCU hp)
    obtain ⟨x, hx⟩ := hne p hp ε hε
    rcases em (ind x = ind a) with h | h
    · exact .inl ⟨ε, hε, hsub, fun y hy => (hball hsub y x hy hx).trans h⟩
    · exact .inr ⟨ε, hε, hsub, fun y hy e => h ((hball hsub x y hx hy).trans e)⟩
  have hself : ∀ x, σ x ∈ C → σ x ∈ G' → ind x ≠ ind a := fun x _ ⟨ε, hε, _, h⟩ =>
    h x (mem_ball_self hε)
  by_contra hne'
  have hbG : σ b ∈ G' := (hcov hb).resolve_left fun ⟨ε, hε, _, h⟩ =>
    hne' (h b (mem_ball_self hε)).symm
  have haG : σ a ∈ G := (hcov ha).resolve_right fun h => hself a ha h rfl
  obtain ⟨p, hp, ⟨ε, hε, _, h⟩, ⟨ε', hε', _, h'⟩⟩ :=
    hC G G' (hopen (· = ind a)) (hopen (· ≠ ind a)) hcov ⟨σ a, ha, haG⟩ ⟨σ b, hb, hbG⟩
  obtain ⟨x, hx⟩ := hne p hp (min ε ε') (lt_min hε hε')
  exact h' x (ball_subset_ball (min_le_right _ _) hx) (h x (ball_subset_ball (min_le_left _ _) hx))

/-- Two values attached to the ends of a path in `U` agree, if each is the value of every member
of a dense subspace joined to that end inside `U` and the values of members joined inside `U`
agree. -/
theorem eq_of_continuous_path_of_dense {α : Type*} {P : Submodule 𝕜 S} (hP : Dense (P : Set S))
    {U : Set S} (hU : IsOpen U) (ind : P → α)
    (hseg : ∀ a b : P,
      (∀ t : unitInterval, (a : S) + ((t : ℝ) : 𝕜) • ((b : S) - a) ∈ U) → ind a = ind b)
    {γ : unitInterval → S} (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) {i₀ i₁ : α}
    (h₀ : ∀ b : P, (∀ t : unitInterval, γ 0 + ((t : ℝ) : 𝕜) • ((b : S) - γ 0) ∈ U) → i₀ = ind b)
    (h₁ : ∀ b : P, (∀ t : unitInterval, γ 1 + ((t : ℝ) : 𝕜) • ((b : S) - γ 1) ∈ U) → i₁ = ind b) :
    i₀ = i₁ := by
  let _ : NormedSpace ℝ S := .restrictScalars ℝ 𝕜 S
  have hmem : ∀ {p b : S} {ε : ℝ}, 0 < ε → b ∈ ball p ε → ball p ε ⊆ U →
      ∀ t : unitInterval, p + ((t : ℝ) : 𝕜) • (b - p) ∈ U := fun hε hb hsub t => by
    rw [← RCLike.real_smul_eq_coe_smul]
    exact hsub ((convex_ball _ _).add_smul_sub_mem (mem_ball_self hε) hb t.2)
  obtain ⟨ε₀, hε₀, hsub₀⟩ := Metric.isOpen_iff.1 hU (γ 0) (hγU 0)
  obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.1 hU (γ 1) (hγU 1)
  obtain ⟨b₀, hb₀, hs₀⟩ := Metric.dense_iff.1 hP (γ 0) ε₀ hε₀
  obtain ⟨b₁, hb₁, hs₁⟩ := Metric.dense_iff.1 hP (γ 1) ε₁ hε₁
  rw [h₀ ⟨b₀, hs₀⟩ (hmem hε₀ hb₀ hsub₀), h₁ ⟨b₁, hs₁⟩ (hmem hε₁ hb₁ hsub₁)]
  refine eq_of_isPreconnected_symbol P.subtype hU ind (fun a b h => hseg a b h)
    (C := range γ ∪ ball (γ 0) ε₀ ∪ ball (γ 1) ε₁) (a := (⟨b₀, hs₀⟩ : P)) (b := (⟨b₁, hs₁⟩ : P))
    ?_ ?_ (fun p _ => ?_) (.inl (.inr hb₀)) (.inr hb₁)
  · exact ((isPreconnected_range hγ).union (γ 0) (mem_range_self 0) (mem_ball_self hε₀)
      (convex_ball _ _).isPreconnected).union (γ 1) (.inl (mem_range_self 1)) (mem_ball_self hε₁)
      (convex_ball _ _).isPreconnected
  · exact union_subset (union_subset (range_subset_iff.2 hγU) hsub₀) hsub₁
  · rw [Submodule.coe_subtype, Subtype.range_coe]
    exact hP p

end EllipticFredholm
