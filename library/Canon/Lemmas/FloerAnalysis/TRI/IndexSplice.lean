/-
Turns of the edges of a map spliced along a pinched disc.
-/
import Canon.Lemmas.FloerAnalysis.TRI.IndexAdditivity
import Canon.Lemmas.FloerAnalysis.TRI.Pinch

/-!
# Turns along a pinch

For a map spliced along a pinch, an arc of the circle in one part that the map of the part
carries into an edge, ends to ends, has the turn of that edge.  So only the images of the arcs
and of their ends have to be known, not a parametrisation.

## Main results

* `FloerAnalysis.Polygon.exists_argument_in`: the angle along an arc of less than a whole turn.
* `FloerAnalysis.Polygon.exists_pinch_turns`: the turns of the edges of a spliced map.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open scoped Manifold Topology Real

/-- A path in an arc of less than a whole turn, from its first end to its last, has an angle in
the interval of the arc. -/
theorem exists_argument_in {g : ℝ → ℂ} {s₀ s₁ a b : ℝ} (hab : a ≤ b) (hlen : b < a + 2 * π)
    (h01 : s₀ ≤ s₁) (hg : ContinuousOn g (Icc s₀ s₁))
    (hmem : ∀ s ∈ Icc s₀ s₁, g s ∈ (fun r : ℝ => Complex.exp (r * I)) '' Icc a b)
    (h₀ : g s₀ = Complex.exp (a * I)) (h₁ : g s₁ = Complex.exp (b * I)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc s₀ s₁) ∧ MapsTo φ (Icc s₀ s₁) (Icc a b) ∧ φ s₀ = a ∧
      φ s₁ = b ∧ ∀ s ∈ Icc s₀ s₁, g s = Complex.exp (φ s * I) := by
  set e : ℝ → ℂ := fun r => Complex.exp (r * I) with he
  have hinj : InjOn e (Icc a b) := by
    intro r hr r' hr' h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hre : r = r' + n * (2 * π) := by
      have h' := congrArg Complex.im hn
      simpa using h'
    have hlo : (-1 : ℝ) < n := by nlinarith [hr.1, hr'.2, Real.pi_pos]
    have hhi : (n : ℝ) < 1 := by nlinarith [hr.2, hr'.1, Real.pi_pos]
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast hlo
      have h2 : n < 1 := by exact_mod_cast hhi
      omega
    simpa [hn0] using hre
  have hemb : Topology.IsEmbedding ((Icc a b).domRestrict e) :=
    ((show Continuous e by fun_prop).continuousOn.domRestrict.isClosedEmbedding
      hinj.injective).isEmbedding
  set φ : ℝ → ℝ := fun s => Function.invFunOn e (Icc a b) (g s) with hφ
  have hval : ∀ s ∈ Icc s₀ s₁, φ s ∈ Icc a b ∧ e (φ s) = g s := fun s hs =>
    ⟨Function.invFunOn_mem (hmem s hs), Function.invFunOn_eq (hmem s hs)⟩
  refine ⟨φ, ?_, fun s hs => (hval s hs).1, ?_, ?_, fun s hs => ((hval s hs).2).symm⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun s : Icc s₀ s₁ => (⟨φ s, (hval s s.2).1⟩ : Icc a b) := by
      rw [hemb.isInducing.continuous_iff]
      exact (continuousOn_iff_continuous_domRestrict.1 hg).congr fun s => ((hval s s.2).2).symm
    exact continuous_subtype_val.comp hc
  · exact hinj (hval s₀ (left_mem_Icc.2 h01)).1 (left_mem_Icc.2 hab)
      ((hval s₀ (left_mem_Icc.2 h01)).2.trans h₀)
  · exact hinj (hval s₁ (right_mem_Icc.2 h01)).1 (right_mem_Icc.2 hab)
      ((hval s₁ (right_mem_Icc.2 h01)).2.trans h₁)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}

/-- In one trivialisation along a map spliced along a pinch, an arc of the circle in one part,
carried by the map of the part into an edge of that polygon and ends to ends, has the turn of
that edge. -/
theorem exists_pinch_turns (P : Pinch) {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (h : u₁ P.node₁ = u₂ P.node₂) {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → ℝ}
    (hlen₁ : ∀ i < n₁, a₁ i ≤ a₁ (i + 1) ∧ a₁ (i + 1) < a₁ i + 2 * π)
    (hlen₂ : ∀ i < n₂, a₂ i ≤ a₂ (i + 1) ∧ a₂ (i + 1) < a₂ i + 2 * π)
    {c₁ c₂ : ℕ → Fin d → Circle → S} {θ₁ θ₂ : ℕ → ℝ} {μ₁ μ₂ : ℤ}
    (hu₁ : HasPolygonIndex q n₁ a₁ c₁ θ₁ u₁ μ₁) (hu₂ : HasPolygonIndex q n₂ a₂ c₂ θ₂ u₂ μ₂) :
    ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (δ₁ δ₂ : ℕ → ℝ),
      IsTrivialization (P.splice u₁ u₂ h) Ψ ∧
      2 * π * μ₁ = ∑ i ∈ Finset.range n₁, δ₁ i + ∑ i ∈ Finset.range n₁, θ₁ i ∧
      2 * π * μ₂ = ∑ i ∈ Finset.range n₂, δ₂ i + ∑ i ∈ Finset.range n₂, θ₂ i ∧
      (∀ i < n₁, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s * I) →
          z ∈ P.lower ∧ ∃ r ∈ Icc (a₁ i) (a₁ (i + 1)), (P.fst z : ℂ) = Complex.exp (r * I)) →
        (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₀ * I) →
          (P.fst z : ℂ) = Complex.exp (a₁ i * I)) →
        (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₁ * I) →
          (P.fst z : ℂ) = Complex.exp (a₁ (i + 1) * I)) →
        HasEdgeTurn q (c₁ i) (fun s => diskExtension (P.splice u₁ u₂ h) (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₁ i)) ∧
      ∀ i < n₂, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s * I) →
          z ∈ P.upper ∧ ∃ r ∈ Icc (a₂ i) (a₂ (i + 1)), (P.snd z : ℂ) = Complex.exp (r * I)) →
        (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₀ * I) →
          (P.snd z : ℂ) = Complex.exp (a₂ i * I)) →
        (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₁ * I) →
          (P.snd z : ℂ) = Complex.exp (a₂ (i + 1) * I)) →
        HasEdgeTurn q (c₂ i) (fun s => diskExtension (P.splice u₁ u₂ h) (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₂ i) := by
  have hclosed : ∀ L : Set (closedBall (0 : ℂ) 1), IsClosed L →
      IsClosed ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' L) := fun L hL =>
    isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _ hL
  have hpc : ∀ p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      ContinuousOn (discSelfExtension p) (closedBall 0 1) := fun p => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp p.continuous).congr fun z => by
      simp [discSelfExtension, z.2]
  have hmem : ∀ s : ℝ, Complex.exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hext : ∀ (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (z : closedBall (0 : ℂ) 1),
      discSelfExtension p z = (p z : ℂ) := fun p z => by simp [discSelfExtension, z.2]
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ :=
    exists_spliced_turns (w := P.splice u₁ u₂ h) (u₁ := u₁) (u₂ := u₂)
      (p₁ := discSelfExtension P.fst) (p₂ := discSelfExtension P.snd)
      (hclosed _ P.isClosed_lower) (hclosed _ P.isClosed_upper)
      (fun z hz => by
        rcases (P.cover.symm ▸ mem_univ (⟨z, hz⟩ : closedBall (0 : ℂ) 1) :
          (⟨z, hz⟩ : closedBall (0 : ℂ) 1) ∈ P.lower ∪ P.upper) with h' | h'
        · exact Or.inl ⟨_, h', rfl⟩
        · exact Or.inr ⟨_, h', rfl⟩)
      ((hpc _).mono inter_subset_right)
      (fun z hz => by rw [show z = ((⟨z, hz.2⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, hext]
                      exact (P.fst _).2)
      ((hpc _).mono inter_subset_right)
      (fun z hz => by rw [show z = ((⟨z, hz.2⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, hext]
                      exact (P.snd _).2)
      (fun z hz => by
        obtain ⟨⟨z', hz', rfl⟩, -⟩ := hz
        rw [Pinch.diskExtension_coe, Pinch.splice_of_mem_lower hz', hext,
          Pinch.diskExtension_coe])
      (fun z hz => by
        obtain ⟨⟨z', hz', rfl⟩, -⟩ := hz
        rw [Pinch.diskExtension_coe, Pinch.splice_of_mem_upper hz', hext,
          Pinch.diskExtension_coe])
      P.node₁.2 P.node₂.2
      (fun z hz => by
        obtain ⟨⟨⟨z', hz', rfl⟩, ⟨z'', hz'', he⟩⟩, -⟩ := hz
        obtain rfl : z'' = z' := Subtype.ext he
        rw [hext, hext, P.fst_eq _ hz'', P.snd_eq _ hz']
        exact ⟨rfl, rfl⟩)
      hu₁ hu₂
  have harg : ∀ {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
      {L : Set (closedBall (0 : ℂ) 1)} {a b s₀ s₁ : ℝ}, a ≤ b → b < a + 2 * π → s₀ ≤ s₁ →
      (∀ s ∈ Icc s₀ s₁, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s * I) →
        z ∈ L ∧ ∃ r ∈ Icc a b, (p z : ℂ) = Complex.exp (r * I)) →
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₀ * I) →
        (p z : ℂ) = Complex.exp (a * I)) →
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.exp (s₁ * I) →
        (p z : ℂ) = Complex.exp (b * I)) →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc s₀ s₁) ∧ MapsTo φ (Icc s₀ s₁) (Icc a b) ∧ φ s₀ = a ∧
        φ s₁ = b ∧ ∀ s ∈ Icc s₀ s₁, Complex.exp (s * I) ∈ Subtype.val '' L ∧
          discSelfExtension p (Complex.exp (s * I)) = Complex.exp (φ s * I) := by
    intro p L a b s₀ s₁ hab hlen h01 hs h₀ h₁
    obtain ⟨φ, hc, hm, e₀, e₁, heq⟩ := exists_argument_in
      (g := fun s => discSelfExtension p (Complex.exp (s * I))) hab hlen h01
      ((hpc p).comp (by fun_prop) fun s _ => hmem s)
      (fun s hs' => by
        obtain ⟨-, r, hr, e⟩ := hs s hs' ⟨_, hmem s⟩ rfl
        exact ⟨r, hr, e.symm.trans (hext p ⟨_, hmem s⟩).symm⟩)
      ((hext p ⟨_, hmem s₀⟩).trans (h₀ _ rfl)) ((hext p ⟨_, hmem s₁⟩).trans (h₁ _ rfl))
    exact ⟨φ, hc, hm, e₀, e₁, fun s hs' =>
      ⟨⟨⟨_, hmem s⟩, (hs s hs' _ rfl).1, rfl⟩, heq s hs'⟩⟩
  refine ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, fun i hi s₀ s₁ h01 hs h₀ h₁ => ?_,
    fun i hi s₀ s₁ h01 hs h₀ h₁ => ?_⟩
  · obtain ⟨φ, hc, hm, e₀, e₁, heq⟩ := harg (hlen₁ i hi).1 (hlen₁ i hi).2 h01 hs h₀ h₁
    exact hA i hi s₀ s₁ φ hc hm e₀ e₁ heq
  · obtain ⟨φ, hc, hm, e₀, e₁, heq⟩ := harg (hlen₂ i hi).1 (hlen₂ i hi).2 h01 hs h₀ h₁
    exact hB i hi s₀ s₁ φ hc hm e₀ e₁ heq

end FloerAnalysis.Polygon
