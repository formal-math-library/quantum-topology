/-
Smooth fundamental cycles of disjoint unions and of opposite orientations.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Smooth fundamental cycles of disjoint unions

A smooth fundamental cycle of the disjoint union of two oriented manifolds is the sum of smooth
fundamental cycles of the two, and the negative of a smooth fundamental cycle is one for the
opposite orientation.

## Main results

* `Manifold.SmoothFundamentalCycle.exists_neg`
* `Manifold.SmoothFundamentalCycle.exists_sum`, `Manifold.SmoothFundamentalCycle.exists_eq_sum`
* `Manifold.exists_split_pushChain`, `Manifold.split_pushChain_inj`,
  `Manifold.SmoothFundamentalCycle.exists_split`, `Manifold.SmoothFundamentalCycle.exists_join`:
  the same for a manifold split into two parts by a diffeomorphism.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

/-- A smooth simplex of a disjoint union is the image of one of a summand. -/
theorem SmoothSimplex.exists_map_inl_or_inr {k : ℕ} (σ : SmoothSimplex I (M ⊕ M') k) :
    (∃ τ : SmoothSimplex I M k, σ = τ.map ContMDiff.inl) ∨
      ∃ τ : SmoothSimplex I M' k, σ = τ.map ContMDiff.inr := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  have hc : Continuous σ.1 := by
    rw [show σ.1 = fun x => g x.1 from funext fun x => (hσ x).symm]
    exact hg.continuousOn.comp_continuous continuous_subtype_val fun x => hsub x.2
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  obtain ⟨x₀⟩ : Nonempty (stdSimplex ℝ (Fin (k + 1))) := ⟨stdSimplex.vertex 0⟩
  rcases (isPreconnected_range hc).subset_or_subset isOpen_range_inl isOpen_range_inr
      (isCompl_range_inl_range_inr (α := M) (β := M')).disjoint
      (by rw [range_inl_union_range_inr]; exact subset_univ _) with h | h
  · obtain ⟨m₀, -⟩ := h ⟨x₀, rfl⟩
    refine .inl ⟨⟨fun x => Sum.elim id (fun _ => m₀) (σ.1 x), U,
      Sum.elim id (fun _ => m₀) ∘ g, hU, hsub,
      (contMDiff_id.sumElim contMDiff_const).comp_contMDiffOn hg,
      fun x => congrArg (Sum.elim id fun _ => m₀) (hσ x)⟩, Subtype.ext (funext fun x => ?_)⟩
    obtain ⟨m, hm⟩ := h ⟨x, rfl⟩
    show σ.1 x = Sum.inl (Sum.elim id (fun _ => m₀) (σ.1 x))
    rw [← hm]
    rfl
  · obtain ⟨m₀, -⟩ := h ⟨x₀, rfl⟩
    refine .inr ⟨⟨fun x => Sum.elim (fun _ => m₀) id (σ.1 x), U,
      Sum.elim (fun _ => m₀) id ∘ g, hU, hsub,
      (contMDiff_const.sumElim contMDiff_id).comp_contMDiffOn hg,
      fun x => congrArg (Sum.elim (fun _ => m₀) id) (hσ x)⟩, Subtype.ext (funext fun x => ?_)⟩
    obtain ⟨m, hm⟩ := h ⟨x, rfl⟩
    show σ.1 x = Sum.inr (Sum.elim (fun _ => m₀) id (σ.1 x))
    rw [← hm]
    rfl

/-- Every smooth chain of a disjoint union is the sum of the images of chains of the summands. -/
theorem exists_pushChain_inl_add_inr (k : ℕ) (c : SmoothSimplex I (M ⊕ M') k →₀ ℤ) :
    ∃ (a : SmoothSimplex I M k →₀ ℤ) (b : SmoothSimplex I M' k →₀ ℤ),
      c = pushChain (f := (Sum.inl : M → M ⊕ M')) ContMDiff.inl k a +
        pushChain (f := (Sum.inr : M' → M ⊕ M')) ContMDiff.inr k b := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero, add_zero]⟩
  | add c d hc hd =>
    obtain ⟨a, b, rfl⟩ := hc
    obtain ⟨a', b', rfl⟩ := hd
    exact ⟨a + a', b + b', by rw [map_add, map_add]; abel⟩
  | single σ n =>
    rcases σ.exists_map_inl_or_inr with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · exact ⟨Finsupp.single τ n, 0, by rw [pushChain_single, map_zero, add_zero]⟩
    · exact ⟨0, Finsupp.single τ n, by rw [pushChain_single, map_zero, zero_add]⟩

variable [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- The negative of a smooth fundamental cycle is one for the opposite orientation. -/
theorem SmoothFundamentalCycle.exists_neg {o : Orientation I M} {n : ℕ}
    (y : SmoothFundamentalCycle o n) :
    ∃ y' : SmoothFundamentalCycle (-o) n, y'.chain = -y.chain :=
  ⟨⟨_, by rw [map_neg]; exact y.isFundamentalCycle.neg_orientation⟩, rfl⟩

/-- Smooth fundamental cycles of the summands give one of the disjoint union. -/
theorem SmoothFundamentalCycle.exists_sum {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    (y : SmoothFundamentalCycle o n) (y' : SmoothFundamentalCycle o' n) :
    ∃ z : SmoothFundamentalCycle (o.sum o') n,
      z.chain = pushChain (f := (Sum.inl : M → M ⊕ M')) ContMDiff.inl n y.chain +
        pushChain (f := (Sum.inr : M' → M ⊕ M')) ContMDiff.inr n y'.chain :=
  ⟨⟨_, by
    rw [map_add, toSingularChain_pushChain, toSingularChain_pushChain]
    exact y.isFundamentalCycle.sum y'.isFundamentalCycle⟩, rfl⟩

/-- Every smooth fundamental cycle of a disjoint union is a sum of ones of the summands. -/
theorem SmoothFundamentalCycle.exists_eq_sum {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    (z : SmoothFundamentalCycle (o.sum o') n) :
    ∃ (y : SmoothFundamentalCycle o n) (y' : SmoothFundamentalCycle o' n),
      z.chain = pushChain (f := (Sum.inl : M → M ⊕ M')) ContMDiff.inl n y.chain +
        pushChain (f := (Sum.inr : M' → M ⊕ M')) ContMDiff.inr n y'.chain := by
  obtain ⟨a, b, hab⟩ := exists_pushChain_inl_add_inr n z.chain
  have h := z.isFundamentalCycle
  rw [hab, map_add, toSingularChain_pushChain, toSingularChain_pushChain] at h
  exact ⟨⟨a, h.of_sum_left⟩, ⟨b, h.of_sum_right⟩, hab⟩

section Split

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] {i₁ : M → N} {i₂ : M' → N}
  {Φ : (M ⊕ M') ≃ₘ⟮I, I⟯ N} (hΦ : ⇑Φ = Sum.elim i₁ i₂) (h₁ : ContMDiff I I ∞ i₁)
  (h₂ : ContMDiff I I ∞ i₂)

include hΦ

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- The image of a sum of chains of the parts is the sum of their images. -/
theorem pushChain_split (k : ℕ) (a : SmoothSimplex I M k →₀ ℤ) (b : SmoothSimplex I M' k →₀ ℤ) :
    pushChain Φ.contMDiff k (pushChain (f := (Sum.inl : M → M ⊕ M')) ContMDiff.inl k a +
        pushChain (f := (Sum.inr : M' → M ⊕ M')) ContMDiff.inr k b) =
      pushChain h₁ k a + pushChain h₂ k b := by
  rw [map_add, pushChain_pushChain, pushChain_pushChain]
  exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => congrFun hΦ (.inl x)) k a)
    (pushChain_congr _ _ (fun x => congrFun hΦ (.inr x)) k b)

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- Every smooth chain of a split manifold is a sum of images of chains of the parts. -/
theorem exists_split_pushChain (k : ℕ) (c : SmoothSimplex I N k →₀ ℤ) :
    ∃ (a : SmoothSimplex I M k →₀ ℤ) (b : SmoothSimplex I M' k →₀ ℤ),
      c = pushChain h₁ k a + pushChain h₂ k b := by
  obtain ⟨a, b, hab⟩ := exists_pushChain_inl_add_inr k (pushChain Φ.symm.contMDiff k c)
  refine ⟨a, b, ?_⟩
  rw [← pushChain_split hΦ h₁ h₂, ← hab, pushChain_pushChain,
    pushChain_eq_self _ Φ.apply_symm_apply]

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- The splitting of a smooth chain along the parts is unique. -/
theorem split_pushChain_inj (k : ℕ) {a a' : SmoothSimplex I M k →₀ ℤ}
    {b b' : SmoothSimplex I M' k →₀ ℤ} :
    pushChain h₁ k a + pushChain h₂ k b = pushChain h₁ k a' + pushChain h₂ k b' ↔
      a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rw [← pushChain_split hΦ h₁ h₂, ← pushChain_split hΦ h₁ h₂] at h
  have h' := congrArg (pushChain Φ.symm.contMDiff k) h
  rw [pushChain_pushChain, pushChain_pushChain, pushChain_eq_self _ Φ.symm_apply_apply,
    pushChain_eq_self _ Φ.symm_apply_apply] at h'
  replace h' := congrArg (toSingularChain k) h'
  simp only [map_add, toSingularChain_pushChain] at h'
  exact ((singularChainPush_inl_add_inr_inj k).1 h').imp (fun e => toSingularChain_injective k e)
    fun e => toSingularChain_injective k e

variable [IsManifold I ∞ N] {o : Orientation I M} {o' : Orientation I M'} {oN : Orientation I N}
  (hΦo : (o.sum o').Preserves oN Φ) {n : ℕ}

include hΦo

/-- Every smooth fundamental cycle of a split manifold is a sum of ones of the parts. -/
theorem SmoothFundamentalCycle.exists_split (z : SmoothFundamentalCycle oN n) :
    ∃ (y : SmoothFundamentalCycle o n) (y' : SmoothFundamentalCycle o' n),
      z.chain = pushChain h₁ n y.chain + pushChain h₂ n y'.chain := by
  obtain ⟨w, -, hw⟩ := z.exists_eq_push Φ hΦo
  obtain ⟨y, y', hyy'⟩ := w.exists_eq_sum
  exact ⟨y, y', by rw [hw, hyy', pushChain_split hΦ h₁ h₂]⟩

/-- Smooth fundamental cycles of the parts add up to one of a split manifold. -/
theorem SmoothFundamentalCycle.exists_join (y : SmoothFundamentalCycle o n)
    (y' : SmoothFundamentalCycle o' n) :
    ∃ z : SmoothFundamentalCycle oN n,
      z.chain = pushChain h₁ n y.chain + pushChain h₂ n y'.chain := by
  obtain ⟨w, hw⟩ := y.exists_sum y'
  obtain ⟨z, hz⟩ := w.exists_push Φ hΦo
  exact ⟨z, by rw [hz, hw, pushChain_split hΦ h₁ h₂]⟩

end Split

section SplitThree

variable {M'' N : Type} [TopologicalSpace M''] [ChartedSpace H M''] [TopologicalSpace N]
  [ChartedSpace H N] {i₀ : M → N} {i₁ : M' → N} {i₂ : M'' → N}
  {Φ : (M ⊕ (M' ⊕ M'')) ≃ₘ⟮I, I⟯ N} (hΦ : ⇑Φ = Sum.elim i₀ (Sum.elim i₁ i₂))
  (h₀ : ContMDiff I I ∞ i₀) (h₁ : ContMDiff I I ∞ i₁) (h₂ : ContMDiff I I ∞ i₂)
  [IsManifold I ∞ M'']

omit [IsManifold I ∞ M'] [IsManifold I ∞ M''] in
/-- The image of a sum of chains of the last two of three parts is the sum of their images. -/
theorem pushChain_sumElim (k : ℕ) (a : SmoothSimplex I M' k →₀ ℤ)
    (b : SmoothSimplex I M'' k →₀ ℤ) :
    pushChain (h₁.sumElim h₂) k (pushChain (f := (Sum.inl : M' → M' ⊕ M'')) ContMDiff.inl k a +
        pushChain (f := (Sum.inr : M'' → M' ⊕ M'')) ContMDiff.inr k b) =
      pushChain h₁ k a + pushChain h₂ k b := by
  rw [map_add, pushChain_pushChain, pushChain_pushChain]
  exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun _ => rfl) k a)
    (pushChain_congr _ _ (fun _ => rfl) k b)

include hΦ

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] [IsManifold I ∞ M''] in
/-- Every smooth chain of a manifold split into three parts is a sum of images of chains of the
parts. -/
theorem exists_split₃_pushChain (k : ℕ) (c : SmoothSimplex I N k →₀ ℤ) :
    ∃ (a₀ : SmoothSimplex I M k →₀ ℤ) (a₁ : SmoothSimplex I M' k →₀ ℤ)
      (a₂ : SmoothSimplex I M'' k →₀ ℤ),
      c = pushChain h₀ k a₀ + pushChain h₁ k a₁ + pushChain h₂ k a₂ := by
  obtain ⟨a, b, rfl⟩ := exists_split_pushChain hΦ h₀ (h₁.sumElim h₂) k c
  obtain ⟨a₁, a₂, rfl⟩ := exists_pushChain_inl_add_inr k b
  exact ⟨a, a₁, a₂, by rw [pushChain_sumElim h₁ h₂, add_assoc]⟩

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] [IsManifold I ∞ M''] in
/-- The splitting of a smooth chain along three parts is unique. -/
theorem split₃_pushChain_inj (k : ℕ) {a₀ b₀ : SmoothSimplex I M k →₀ ℤ}
    {a₁ b₁ : SmoothSimplex I M' k →₀ ℤ} {a₂ b₂ : SmoothSimplex I M'' k →₀ ℤ}
    (h : pushChain h₀ k a₀ + pushChain h₁ k a₁ + pushChain h₂ k a₂ =
      pushChain h₀ k b₀ + pushChain h₁ k b₁ + pushChain h₂ k b₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  rw [add_assoc, add_assoc, ← pushChain_sumElim h₁ h₂, ← pushChain_sumElim h₁ h₂] at h
  obtain ⟨e₀, e⟩ := (split_pushChain_inj hΦ h₀ (h₁.sumElim h₂) k).1 h
  replace e := congrArg (toSingularChain k) e
  simp only [map_add, toSingularChain_pushChain] at e
  exact ⟨e₀, ((singularChainPush_inl_add_inr_inj k).1 e).imp
    (fun e' => toSingularChain_injective k e') fun e' => toSingularChain_injective k e'⟩

variable [IsManifold I ∞ N] {o : Orientation I M} {o' : Orientation I M'}
  {o'' : Orientation I M''} {oN : Orientation I N}
  (hΦo : (o.sum (o'.sum o'')).Preserves oN Φ) {n : ℕ}

include hΦo

/-- Every smooth fundamental cycle of a manifold split into three parts is a sum of ones of the
parts. -/
theorem SmoothFundamentalCycle.exists_split₃ (z : SmoothFundamentalCycle oN n) :
    ∃ (y : SmoothFundamentalCycle o n) (y' : SmoothFundamentalCycle o' n)
      (y'' : SmoothFundamentalCycle o'' n),
      z.chain = pushChain h₀ n y.chain + pushChain h₁ n y'.chain + pushChain h₂ n y''.chain := by
  obtain ⟨y, w, hw⟩ := z.exists_split hΦ h₀ (h₁.sumElim h₂) hΦo
  obtain ⟨y', y'', hyy'⟩ := w.exists_eq_sum
  exact ⟨y, y', y'', by rw [hw, hyy', pushChain_sumElim h₁ h₂, add_assoc]⟩

/-- Smooth fundamental cycles of three parts add up to one of the manifold. -/
theorem SmoothFundamentalCycle.exists_join₃ (y : SmoothFundamentalCycle o n)
    (y' : SmoothFundamentalCycle o' n) (y'' : SmoothFundamentalCycle o'' n) :
    ∃ z : SmoothFundamentalCycle oN n,
      z.chain = pushChain h₀ n y.chain + pushChain h₁ n y'.chain + pushChain h₂ n y''.chain := by
  obtain ⟨w, hw⟩ := y'.exists_sum y''
  obtain ⟨z, hz⟩ := y.exists_join hΦ h₀ (h₁.sumElim h₂) hΦo w
  exact ⟨z, by rw [hz, hw, pushChain_sumElim h₁ h₂, add_assoc]⟩

end SplitThree

end Manifold
