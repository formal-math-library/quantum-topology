/-
Surgeries realised inside a manifold, one after the other.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Surgeries realised inside a manifold, one after the other

A surgery along a family of solid tori is realised inside the manifold by a map `f` and new
solid tori, as in `Clasper.IsTubeExchange`.  If a second family of solid tori lies outside a set
`S` which contains the first family and outside which `f` is the identity, and the surgery
along the second family is realised by a map `g`, then `g ∘ f` realises the surgery along both
families (`Clasper.IsTubeExchange.comp`).  The second map may move the solid tori of the first
family; this is what happens for a clasper with several nodes, where the clasp of an edge
between two nodes becomes free only after the clasps of the leaves have been removed.

## Main definitions and results

* `Clasper.IsTubeExchange.nu_mem`: the new solid tori lie in every set which contains the old
  ones and outside which the map is the identity.
* `Clasper.IsTubeExchange.comp`: two surgeries, one after the other.
* `Clasper.IsSupportedExchange`: a surgery realised inside the manifold together with a compact
  set which contains its solid tori and outside which its map is the identity;
  `Clasper.IsSupportedExchange.comp`, `Clasper.IsSupportedExchange.map`,
  `Clasper.IsSupportedExchange.reindex`.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Clasper

section Cores

variable {M : Type*}

/-- The cores of two families of solid tori taken together. -/
theorem tubeCores_sumElim {ι₁ ι₂ : Type*} (κ₁ : ι₁ → ℝ × ℂ → M) (κ₂ : ι₂ → ℝ × ℂ → M) :
    GraphClasper.tubeCores (Sum.elim κ₁ κ₂) =
      GraphClasper.tubeCores κ₁ ∪ GraphClasper.tubeCores κ₂ := by
  ext p
  simp only [GraphClasper.tubeCores, mem_iUnion, mem_range, mem_union, Sum.exists, Sum.elim_inl,
    Sum.elim_inr]

/-- The cores of a family of solid tori do not depend on the indexing. -/
theorem tubeCores_comp_equiv {ι ι' : Type*} (e : ι' ≃ ι) (κ : ι → ℝ × ℂ → M) :
    GraphClasper.tubeCores (fun x => κ (e x)) = GraphClasper.tubeCores κ := by
  ext p
  simp only [GraphClasper.tubeCores, mem_iUnion, mem_range]
  exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨y, hy⟩ => ⟨e.symm y, by simpa using hy⟩⟩

end Cores

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The new solid tori of a surgery realised inside the manifold lie in every set `S` which
contains the old open solid tori and outside which the map is the identity, when the old solid
tori, punctured along their cores, do not meet the cores. -/
theorem IsTubeExchange.nu_mem {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) {S : Set M} (hfS : ∀ p, p ∉ S → f p = p)
    (hκS : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ x (t, w) ∈ S)
    (hκ' : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (x : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) : ν x q ∈ S := by
  obtain ⟨-, hinj, -, -, -, -, hcore, -, hglue⟩ := h
  by_contra hn
  have hfix : f (ν x q) = ν x q := hfS _ hn
  have hnc : ν x q ∈ (GraphClasper.tubeCores κ)ᶜ := by
    rintro hc
    obtain ⟨y, t, ht⟩ := mem_iUnion.1 hc
    have ht' : κ y (t, 0) = ν x q := ht
    exact hn (ht' ▸ hκS y t 0 (by simp))
  by_cases h0 : q.2 = 0
  · refine hcore x q.1 ⟨ν x q, hnc, ?_⟩
    rw [hfix]
    congr 1
    exact Prod.ext rfl h0
  · have hr : 0 < ‖q.2‖ := norm_pos_iff.2 h0
    have hq2 : q.2 = (‖q.2‖ : ℂ) * Complex.exp ((Complex.arg q.2 : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I q.2).symm
    have hg := hglue x (Complex.arg q.2) (-q.1) ‖q.2‖ ⟨hr, hq⟩
    rw [neg_neg, ← hq2] at hg
    have hn1 : ‖(‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)‖ = ‖q.2‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    have hw1 : ‖(‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)‖ < 1 := by
      rw [hn1]
      exact hq
    have hw0 : (‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      rw [← norm_pos_iff, hn1]
      exact hr
    have hmem := hκS x (Complex.arg q.2) _ hw1
    have hpc := hκ' x (Complex.arg q.2) _ hw1 hw0
    have heq := hinj hpc hnc (hg.trans hfix.symm)
    exact hn (heq ▸ hmem)

/-- **Two surgeries, one after the other.**  Let `f₁` and the solid tori `ν₁ x` realise inside
`M` the surgery along the solid tori `κ₁ x`, and let `S` be a set which contains the cores of
the `κ₁ x` and the new solid tori, and outside which `f₁` is the identity.  Let `f₂` and the
solid tori `ν₂ y` realise the surgery along solid tori `κ₂ y` which do not meet `S` and which,
punctured along their cores, do not meet their cores.  Then `f₂ ∘ f₁`, with the new solid tori
`f₂ ∘ ν₁ x` and `ν₂ y`, realises the surgery along all the solid tori `κ₁ x` and `κ₂ y`
together.  The cores of the two families are assumed to form closed sets. -/
theorem IsTubeExchange.comp {ι₁ ι₂ : Type*} {κ₁ ν₁ : ι₁ → ℝ × ℂ → M} {f₁ : M → M}
    {κ₂ ν₂ : ι₂ → ℝ × ℂ → M} {f₂ : M → M} (h₁ : IsTubeExchange o κ₁ ν₁ f₁)
    (h₂ : IsTubeExchange o κ₂ ν₂ f₂) (hc₁ : IsClosed (GraphClasper.tubeCores κ₁))
    (hc₂ : IsClosed (GraphClasper.tubeCores κ₂)) {S : Set M} (hfS : ∀ p, p ∉ S → f₁ p = p)
    (hκS : ∀ x (t : ℝ), κ₁ x (t, 0) ∈ S) (hνS : ∀ x (q : ℝ × ℂ), ‖q.2‖ < 1 → ν₁ x q ∈ S)
    (hκ₂S : ∀ y (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ₂ y (t, w) ∉ S)
    (hκ₂' : ∀ y (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 →
      κ₂ y (t, w) ∉ GraphClasper.tubeCores κ₂) :
    IsTubeExchange o (Sum.elim κ₁ κ₂) (Sum.elim (fun x => f₂ ∘ ν₁ x) ν₂) (f₂ ∘ f₁) := by
  obtain ⟨hsm₁, hinj₁, hor₁, hνs₁, hνo₁, hνinj₁, hcore₁, hcov₁, hglue₁⟩ := h₁
  obtain ⟨hsm₂, hinj₂, hor₂, hνs₂, hνo₂, hνinj₂, hcore₂, hcov₂, hglue₂⟩ := h₂
  set C₁ := GraphClasper.tubeCores κ₁ with hC₁
  set C₂ := GraphClasper.tubeCores κ₂ with hC₂
  have hcores : GraphClasper.tubeCores (Sum.elim κ₁ κ₂) = C₁ ∪ C₂ := tubeCores_sumElim κ₁ κ₂
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  -- the cores of the first family lie in `S`, those of the second family outside
  have hC₁S : C₁ ⊆ S := by
    intro p hp
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hp
    exact hκS x t
  have hC₂S : ∀ p ∈ C₂, p ∉ S := by
    intro p hp
    obtain ⟨y, t, rfl⟩ := mem_iUnion.1 hp
    exact hκ₂S y t 0 (by simp)
  have hSC₂ : ∀ p ∈ S, p ∈ C₂ᶜ := fun p hp hc => hC₂S p hc hp
  -- `f₁` carries the complement of all cores into the complement of the second cores
  have hmaps : ∀ p ∈ (C₁ ∪ C₂)ᶜ, f₁ p ∈ C₂ᶜ := by
    intro p hp hc
    have hcS := hC₂S _ hc
    have hfix : f₁ (f₁ p) = f₁ p := hfS _ hcS
    have h1 : f₁ p ∈ C₁ᶜ := fun h => hcS (hC₁S h)
    have h2 : p ∈ C₁ᶜ := fun h => hp (Or.inl h)
    have := hinj₁ h1 h2 hfix
    exact hp (Or.inr (this ▸ hc))
  have hopen : IsOpen (C₁ ∪ C₂)ᶜ := (hc₁.union hc₂).isOpen_compl
  have hsub₁ : (C₁ ∪ C₂)ᶜ ⊆ C₁ᶜ := fun p hp h => hp (Or.inl h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcores]
    exact hsm₂.comp (hsm₁.mono hsub₁) hmaps
  · rw [hcores]
    intro p hp p' hp' h
    exact hinj₁ (hsub₁ hp) (hsub₁ hp') (hinj₂ (hmaps p hp) (hmaps p' hp') h)
  · rw [hcores]
    intro p hp
    have hd₁ : MDifferentiableAt I I f₁ p :=
      ((hsm₁.mono hsub₁).contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hd₂ : MDifferentiableAt I I f₂ (f₁ p) :=
      (hsm₂.contMDiffAt (hc₂.isOpen_compl.mem_nhds (hmaps p hp))).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (hor₂ _ (hmaps p hp)) (hor₁ p (hsub₁ hp)) hd₂ hd₁
  · rintro (x | y)
    · exact hsm₂.comp (hνs₁ x) fun q hq => hSC₂ _ (hνS x q (mem_ball_zero_iff.1 hq.2))
    · exact hνs₂ y
  · rintro (x | y) q hq
    · have hqS := hSC₂ _ (hνS x q (mem_ball_zero_iff.1 hq.2))
      have hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (ν₁ x) q :=
        ((hνs₁ x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp)
      have hd₂ : MDifferentiableAt I I f₂ (ν₁ x q) :=
        (hsm₂.contMDiffAt (hc₂.isOpen_compl.mem_nhds hqS)).mdifferentiableAt (by simp)
      show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (f₂ ∘ ν₁ x) q
      exact Manifold.Orientation.PreservesAt.comp (hor₂ _ hqS) (hνo₁ x q hq) hd₂ hd₁
    · exact hνo₂ y q hq
  · intro a a' q hq q' hq'
    refine ⟨fun h => ?_, fun h => ?_⟩
    swap
    · rcases a with x | y <;> rcases a' with x' | y'
      · exact congrArg f₂ ((hνinj₁ x x' q hq q' hq').2 ⟨Sum.inl.inj h.1, h.2⟩)
      · exact absurd h.1 (by simp)
      · exact absurd h.1 (by simp)
      · exact (hνinj₂ y y' q hq q' hq').2 ⟨Sum.inr.inj h.1, h.2⟩
    rcases a with x | y <;> rcases a' with x' | y'
    · have h1 := hinj₂ (hSC₂ _ (hνS x q (mem_ball_zero_iff.1 hq.2)))
        (hSC₂ _ (hνS x' q' (mem_ball_zero_iff.1 hq'.2))) h
      obtain ⟨rfl, e2, e3⟩ := (hνinj₁ x x' q hq q' hq').1 h1
      exact ⟨rfl, e2, e3⟩
    · exfalso
      change f₂ (ν₁ x q) = ν₂ y' q' at h
      have hqS := hνS x q (mem_ball_zero_iff.1 hq.2)
      by_cases h0 : q'.2 = 0
      · refine hcore₂ y' q'.1 ⟨ν₁ x q, hSC₂ _ hqS, ?_⟩
        rw [h]
        congr 1
        exact Prod.ext rfl h0
      · have hr : 0 < ‖q'.2‖ := norm_pos_iff.2 h0
        have hq2 : q'.2 = (‖q'.2‖ : ℂ) * Complex.exp ((Complex.arg q'.2 : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I q'.2).symm
        have hg := hglue₂ y' (Complex.arg q'.2) (-q'.1) ‖q'.2‖ ⟨hr, mem_ball_zero_iff.1 hq'.2⟩
        rw [neg_neg, ← hq2] at hg
        have hn1 : ‖(‖q'.2‖ : ℂ) * Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I)‖ = ‖q'.2‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le]
        have hw1 : ‖(‖q'.2‖ : ℂ) * Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I)‖ < 1 := by
          rw [hn1]
          exact mem_ball_zero_iff.1 hq'.2
        have hw0 : (‖q'.2‖ : ℂ) * Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
          rw [← norm_pos_iff, hn1]
          exact hr
        have heq := hinj₂ (hκ₂' y' _ _ hw1 hw0) (hSC₂ _ hqS) (hg.trans h.symm)
        exact hκ₂S y' _ _ hw1 (heq ▸ hqS)
    · exfalso
      change ν₂ y q = f₂ (ν₁ x' q') at h
      have hqS := hνS x' q' (mem_ball_zero_iff.1 hq'.2)
      by_cases h0 : q.2 = 0
      · refine hcore₂ y q.1 ⟨ν₁ x' q', hSC₂ _ hqS, ?_⟩
        rw [← h]
        congr 1
        exact Prod.ext rfl h0
      · have hr : 0 < ‖q.2‖ := norm_pos_iff.2 h0
        have hq2 : q.2 = (‖q.2‖ : ℂ) * Complex.exp ((Complex.arg q.2 : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I q.2).symm
        have hg := hglue₂ y (Complex.arg q.2) (-q.1) ‖q.2‖ ⟨hr, mem_ball_zero_iff.1 hq.2⟩
        rw [neg_neg, ← hq2] at hg
        have hn1 : ‖(‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)‖ = ‖q.2‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.le]
        have hw1 : ‖(‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)‖ < 1 := by
          rw [hn1]
          exact mem_ball_zero_iff.1 hq.2
        have hw0 : (‖q.2‖ : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
          rw [← norm_pos_iff, hn1]
          exact hr
        have heq := hinj₂ (hκ₂' y _ _ hw1 hw0) (hSC₂ _ hqS) (hg.trans h)
        exact hκ₂S y _ _ hw1 (heq ▸ hqS)
    · obtain ⟨rfl, e2, e3⟩ := (hνinj₂ y y' q hq q' hq').1 h
      exact ⟨rfl, e2, e3⟩
  · rw [hcores]
    rintro (x | y) s ⟨p, hp, hps⟩
    · change f₂ (f₁ p) = f₂ (ν₁ x (s, 0)) at hps
      have h1 := hinj₂ (hmaps p hp) (hSC₂ _ (hνS x (s, 0) (by simp))) hps
      exact hcore₁ x s ⟨p, hsub₁ hp, h1⟩
    · exact hcore₂ y s ⟨f₁ p, hmaps p hp, hps⟩
  · rw [hcores]
    refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ f₂ '' C₂ᶜ ∪ ⋃ y, ν₂ y '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [hcov₂]
      exact mem_univ z
    rcases hz with ⟨u, hu, rfl⟩ | hz
    · have hu' : u ∈ f₁ '' C₁ᶜ ∪ ⋃ x, ν₁ x '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [hcov₁]
        exact mem_univ u
      rcases hu' with ⟨p, hp, rfl⟩ | hu'
      · refine Or.inl ⟨p, ?_, rfl⟩
        rintro (hp1 | hp2)
        · exact hp hp1
        · have hfix : f₁ p = p := hfS p (hC₂S p hp2)
          rw [hfix] at hu
          exact hu hp2
      · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hu'
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl x, q, hq, rfl⟩)
    · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨Sum.inr y, q, hq, rfl⟩)
  · rintro (x | y) t φ r hr
    · change f₂ (f₁ (κ₁ x _)) = f₂ (ν₁ x _)
      rw [hglue₁ x t φ r hr]
    · change f₂ (f₁ (κ₂ y _)) = ν₂ y _
      have hw1 : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2
      rw [hfS _ (hκ₂S y t _ hw1), hglue₂ y t φ r hr]

/-- A surgery realised inside the manifold does not depend on the indexing of the solid tori. -/
theorem IsTubeExchange.reindex {ι ι' : Type*} (e : ι' ≃ ι) {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) : IsTubeExchange o (fun x => κ (e x)) (fun x => ν (e x)) f := by
  obtain ⟨hsm, hinj, hor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hc : GraphClasper.tubeCores (fun x => κ (e x)) = GraphClasper.tubeCores κ :=
    tubeCores_comp_equiv e κ
  refine ⟨hc ▸ hsm, hc ▸ hinj, hc ▸ hor, fun x => hνs (e x), fun x => hνo (e x), ?_, ?_, ?_,
    fun x => hglue (e x)⟩
  · intro x x' q hq q' hq'
    refine ⟨fun hqq => ?_, fun hqq => (hνinj (e x) (e x') q hq q' hq').2
      ⟨congrArg e hqq.1, hqq.2⟩⟩
    obtain ⟨e1, e2, e3⟩ := (hνinj (e x) (e x') q hq q' hq').1 hqq
    exact ⟨e.injective e1, e2, e3⟩
  · rw [hc]
    exact fun x => hcore (e x)
  · rw [hc, ← hcov]
    congr 1
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩

/-- `IsSupportedExchange o κ ν f S` says that the map `f` and the solid tori `ν x` realise
inside the oriented manifold `(M, o)` the surgery along the solid tori `κ x`, as in
`Clasper.IsTubeExchange`, within the compact set `S`: the open solid tori `κ x` lie in `S`, and
`f` is the identity outside `S`.  Moreover the cores of the `κ x` form a closed set, which the
solid tori, punctured along their cores, do not meet. -/
structure IsSupportedExchange {ι : Type*} (o : Manifold.Orientation I M)
    (κ ν : ι → ℝ × ℂ → M) (f : M → M) (S : Set M) : Prop where
  /-- The map and the new solid tori realise the surgery. -/
  exchange : IsTubeExchange o κ ν f
  /-- The set is compact. -/
  isCompact : IsCompact S
  /-- The cores form a closed set. -/
  isClosed_cores : IsClosed (GraphClasper.tubeCores κ)
  /-- The map is the identity outside the set. -/
  apply_of_notMem : ∀ p, p ∉ S → f p = p
  /-- The open solid tori lie in the set. -/
  tube_mem : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ x (t, w) ∈ S
  /-- The punctured solid tori do not meet the cores. -/
  tube_notMem_cores : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 →
    κ x (t, w) ∉ GraphClasper.tubeCores κ

namespace IsSupportedExchange

variable {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M} {S : Set M}

/-- The new solid tori of a surgery realised within `S` lie in `S`. -/
theorem nu_mem (h : IsSupportedExchange o κ ν f S) (x : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    ν x q ∈ S :=
  h.exchange.nu_mem h.apply_of_notMem h.tube_mem h.tube_notMem_cores x hq

/-- The cores of a surgery realised within `S` lie in `S`. -/
theorem cores_subset (h : IsSupportedExchange o κ ν f S) : GraphClasper.tubeCores κ ⊆ S := by
  intro p hp
  obtain ⟨x, t, ht⟩ := mem_iUnion.1 hp
  have ht' : κ x (t, 0) = p := ht
  exact ht' ▸ h.tube_mem x t 0 (by simp)

/-- **Two surgeries, one after the other.**  If a surgery is realised within `S₁` and a second
one within `S₂`, and the open solid tori of the second do not meet `S₁`, then the composite of
the two maps realises, within `S₁ ∪ S₂`, the surgery along the solid tori of both. -/
theorem comp {ι₂ : Type*} {κ₂ ν₂ : ι₂ → ℝ × ℂ → M} {f₂ : M → M} {S₂ : Set M}
    (h₁ : IsSupportedExchange o κ ν f S) (h₂ : IsSupportedExchange o κ₂ ν₂ f₂ S₂)
    (hd : ∀ y (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ₂ y (t, w) ∉ S) :
    IsSupportedExchange o (Sum.elim κ κ₂) (Sum.elim (fun x => f₂ ∘ ν x) ν₂) (f₂ ∘ f)
      (S ∪ S₂) where
  exchange := h₁.exchange.comp h₂.exchange h₁.isClosed_cores h₂.isClosed_cores
    h₁.apply_of_notMem (fun x t => h₁.tube_mem x t 0 (by simp)) (fun x q hq => h₁.nu_mem x hq)
    hd h₂.tube_notMem_cores
  isCompact := h₁.isCompact.union h₂.isCompact
  isClosed_cores := by
    rw [tubeCores_sumElim]
    exact h₁.isClosed_cores.union h₂.isClosed_cores
  apply_of_notMem p hp := by
    have hp1 : p ∉ S := fun h => hp (Or.inl h)
    have hp2 : p ∉ S₂ := fun h => hp (Or.inr h)
    show f₂ (f p) = p
    rw [h₁.apply_of_notMem p hp1, h₂.apply_of_notMem p hp2]
  tube_mem := by
    rintro (x | y) t w hw
    · exact Or.inl (h₁.tube_mem x t w hw)
    · exact Or.inr (h₂.tube_mem y t w hw)
  tube_notMem_cores := by
    rw [tubeCores_sumElim]
    rintro (x | y) t w hw h0 (hc | hc)
    · exact h₁.tube_notMem_cores x t w hw h0 hc
    · obtain ⟨y, s, hs⟩ := mem_iUnion.1 hc
      have hs' : κ₂ y (s, 0) = κ x (t, w) := hs
      exact hd y s 0 (by simp) (hs' ▸ h₁.tube_mem x t w hw)
    · exact hd y t w hw (h₁.cores_subset hc)
    · exact h₂.tube_notMem_cores y t w hw h0 hc

/-- A surgery realised within `S` does not depend on the indexing of the solid tori. -/
theorem reindex {ι' : Type*} (e : ι' ≃ ι) (h : IsSupportedExchange o κ ν f S) :
    IsSupportedExchange o (fun x => κ (e x)) (fun x => ν (e x)) f S where
  exchange := h.exchange.reindex e
  isCompact := h.isCompact
  isClosed_cores := (tubeCores_comp_equiv e κ).symm ▸ h.isClosed_cores
  apply_of_notMem := h.apply_of_notMem
  tube_mem x := h.tube_mem (e x)
  tube_notMem_cores x t w hw h0 := by
    rw [tubeCores_comp_equiv e κ]
    exact h.tube_notMem_cores (e x) t w hw h0

end IsSupportedExchange

end Exchange

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ, F) 1 M']
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation 𝓘(ℝ, F) M'}

omit [T2Space M] in
/-- Transport of a surgery realised within a compact set: its image under a smooth injective
map `j` which preserves orientation is a surgery realised within the image of the set, by the
map which is `j ∘ f ∘ j⁻¹` on the image of `j` and the identity elsewhere. -/
theorem IsSupportedExchange.map {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M} {S : Set M}
    (h : IsSupportedExchange o κ ν f S) {j : M → M'}
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j) (hinj : Injective j) (hor : o.Preserves o' j) :
    IsSupportedExchange o' (fun x => j ∘ κ x) (fun x => j ∘ ν x) (extend j (j ∘ f) id)
      (j '' S) where
  exchange := h.exchange.map h.isClosed_cores h.isCompact h.apply_of_notMem hj hinj hor
  isCompact := h.isCompact.image hj.continuous
  isClosed_cores := by
    rw [GraphClasper.tubeCores_comp]
    exact ((h.isCompact.of_isClosed_subset h.isClosed_cores h.cores_subset).image
      hj.continuous).isClosed
  apply_of_notMem y hy := by
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq : q ∉ S := fun hq => hy ⟨q, hq, rfl⟩
      rw [hinj.extend_apply, Function.comp_apply, h.apply_of_notMem q hq]
    · exact extend_apply' _ _ _ hyr
  tube_mem x t w hw := ⟨_, h.tube_mem x t w hw, rfl⟩
  tube_notMem_cores x t w hw h0 := by
    rw [GraphClasper.tubeCores_comp]
    rintro ⟨p, hp, hpq⟩
    exact h.tube_notMem_cores x t w hw h0 (hinj hpq ▸ hp)

end Map

end Clasper
