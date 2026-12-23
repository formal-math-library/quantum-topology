/-
The count on chains with crossings bounded in every region.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ChainCount

/-!
# The count on chains at a good path of a numbered diagram

At a good path of a valid numbered diagram let solutions without small squares converge to a chain
between the ends of a class, and let them cross the divisor of every point of an open set in each
region at most as often as the multiplicity of the class there, raised by a constant, outside the
squares, the index raised accordingly being at most one.  Crossings persist, so the raised class
less the classes of the links is nowhere negative; as `μ - 2 Σ n_w` is additive and every link has
positive index, it vanishes at the basepoints, and admissibility kills it.  So the
chain is empty and the raised class is trivial, or it is one link with the raised domain, which
takes up all crossings.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsGood.chain_count`: the count.
-/

open Set Filter Metric HeegaardFloer
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

/-- A periodic domain for no basepoints, raised by a constant to vanish at some, is periodic for
them. -/
theorem isPeriodicDomain_add_const {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {S A B b : Set M} {f : M → ℤ}
    (h : Manifold3.IsPeriodicDomain S A B ∅ f) {s : ℤ} (hb : ∀ y ∈ b, f y + s = 0) :
    Manifold3.IsPeriodicDomain S A B b fun y => f y + s := by
  refine ⟨fun x hx y hy => congrArg (· + s) (h.1 x hx y hy), hb, fun p hp c hc q hq => ?_⟩
  have hs : ∑ j : ZMod 4, (-1 : ℤ) ^ j.val = 0 := by decide
  simp only [mul_add, Finset.sum_add_distrib, h.2.2 p hp c hc q hq, zero_add, ← Finset.sum_mul, hs,
    zero_mul]

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace P.D.Surface P.D.d → W}

/-- **The count.**  At a good path of a valid diagram let every region contain one of the points
`p i`, let the solutions outside the squares cross at each point of an open set in the region of
`p i` at most `n i` times, where `n` are the multiplicities, raised by a constant `s`, of a class
`φ` between the ends of their chain, with `μ + 2 s k ≤ 1` for its index `μ`.  Then the chain is
empty and the raised multiplicities vanish, or it is one disc of index one with the raised
multiplicities everywhere, and in each open set there is a point at which the solutions eventually
have exactly `n i` crossings outside the squares, all near the translated crossings of the disc. -/
theorem IsGood.chain_count (hJ : IsGood P A J) (hP : P.IsValid comp) (he : Topology.IsInducing e)
    {σ : Type*} {W₀ : σ → Set P.D.Surface} (hW₀ : ∀ i, IsOpen (W₀ i))
    (hW₀ne : ∀ i, (W₀ i).Nonempty) {p₀ : σ → P.D.Surface}
    (hW₀p : ∀ i, W₀ i ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (p₀ i))
    (hregions : ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
      ∃ i, p₀ i ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) q)
    (hW₀V : ∀ i, ∀ q ∈ W₀ i, ∀ t : Fin P.D.d → P.D.Surface, (∃ l, t l = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal)
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {O : ℕ → Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace P.D.Surface P.D.d}
    (hO : ∀ l, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z l i) (δ l)) ⊆ O l)
    (hv : ∀ l, IsStripSolution (torus (range ∘ P.D.upper)) (torus (range ∘ P.D.lower))
      (fun z => J z.1) (O l) (v l))
    {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1} {μ : ℤ}
    (hφ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ) {s : ℤ}
    (hμ1 : μ + 2 * s * k ≤ 1) {n : σ → ℕ}
    (hn : ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (p₀ i) φ (n i - s))
    (hpre : ∀ i, ∀ q ∈ W₀ i, ∀ᶠ l in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z l i) (δ l) ∧ q ∈ points (v l z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z l i) (δ l) ∧ q ∈ points (v l z)}.ncard ≤ n i)
    {m : ℕ} {c : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun l => |c l i - c l j|) atTop atTop)
    {B : Fin m → Set (ℝ × ℝ)} {w : Fin m → ℝ × ℝ → SymmetricProductSpace P.D.Surface P.D.d}
    (hwin : ∀ j, IsStripSolution (torus (range ∘ P.D.upper)) (torus (range ∘ P.D.lower))
        (fun z => J z.1) univ (w j) ∧
      IsPuncturedLimit (fun l z => e (v l (z.1, z.2 + c l j))) 0 (B j) (e ∘ w j) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ l in atTop, ∀ i,
        Disjoint (closedBall z r) (closedBall ((Z l i).1, (Z l i).2 - c l j) (δ l)))
    {p : Fin (m + 1) → SymmetricProductSpace P.D.Surface P.D.d}
    (hp : ∀ i, p i ∈ torus (range ∘ P.D.upper) ∩ torus (range ∘ P.D.lower))
    (hp0 : p 0 = x.1) (hp1 : p (Fin.last m) = y.1)
    (hchain : ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
        dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
        dist (e (w i z)) (e (p i.succ)) < ε) ∧
      ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) :
    (m = 0 ∧ x = y ∧ μ + 2 * s * k = 0 ∧
      ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
        IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q φ (-s)) ∨
    (m = 1 ∧ μ + 2 * s * k = 1 ∧ ∀ j,
      (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d))
        (ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
        u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) x.1 y.1 ψ ∧
        (∃ z z', u z ≠ u z') ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w j z) ∧
        IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ 1 ∧
        ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), ∀ a : ℤ,
          IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q ψ a ↔
            IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q φ (a - s)) ∧
      ∀ i, ∃ q ∈ W₀ i, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (w j z)}.ncard = n i ∧
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (w j z) → z ∉ B j) ∧
        ∀ ρ > 0, ∀ᶠ l in atTop,
          {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
            z ∉ ⋃ i, closedBall (Z l i) (δ l) ∧ q ∈ points (v l z)}.ncard = n i ∧
          ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            z ∉ ⋃ i, closedBall (Z l i) (δ l) → q ∈ points (v l z) →
            ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
              q ∈ points (w j z₀) ∧ dist (z.1, z.2 - c l j) z₀ ≤ ρ) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, L, hML⟩ := hP.gradings
  set g : Fin (m + 1) → P.D.Generator := fun i => ⟨p i, (hp i).2, (hp i).1⟩
  choose u ψ ν N huM hnc hug hν hν1 hN using fun j => PointedDiagram.exists_disc_of_strip hJ.1
    hJ.2 he (hwin j).1 (a := g j.castSucc) (b := g j.succ) (hchain j).1 (hchain j).2.1
    (hchain j).2.2
  -- the domains
  obtain ⟨f, hf⟩ := exists_isDomain φ
  choose G hG using fun j => exists_isDomain (ψ j)
  have hclo : (∀ l, IsClosed ((range ∘ P.D.lower) l)) ∧ ∀ l, IsClosed ((range ∘ P.D.upper) l) :=
    ⟨fun l => (P.D.isClosed_circles l).1, fun l => (P.D.isClosed_circles l).2⟩
  have hpoff : ∀ i, p₀ i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) := fun i =>
    connectedComponentIn_nonempty_iff.1 ((hW₀ne i).mono (hW₀p i))
  choose hle q₀ hqW hq hfull using fun i => PointedDiagram.exists_point_crossings hJ.1 he (hW₀ i)
    (hW₀ne i) (hW₀p i) (hW₀V i) hO hv (hpre i) hgap hwin huM hug (N := fun j => G j (p₀ i))
    fun j => (hG j _ (hpoff i) _).2 rfl
  have hnf : ∀ i, (n i : ℤ) = f (p₀ i) + s := fun i => by
    linarith [(hf _ (hpoff i) _).1 (hn i)]
  have hnonneg : ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper),
      ∑ j, G j q ≤ f q + s := fun q hqo => by
    obtain ⟨i, hi⟩ := hregions q hqo
    rw [← hf.eq_of_mem_connectedComponentIn hclo.1 hclo.2 hqo hi, ← hnf,
      Finset.sum_congr rfl fun j _ =>
        ((hG j).eq_of_mem_connectedComponentIn hclo.1 hclo.2 hqo hi).symm]
    exact hle i
  -- the index
  have hlen : (m : ℤ) ≤ ∑ j, ν j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hν1 j
  have hrule : ∀ (a b : P.D.Generator)
      (ψ' : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) a.1 b.1) (ν' : ℤ)
      (g' : P.D.Surface → ℤ), IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ' ν' →
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ' g' →
      M a - M b = ν' - 2 * ∑ l, g' (P.D.w l) := fun a b ψ' ν' g' h1 h2 =>
    hML.maslovDifference_eq a b ψ' ν' _ h1 fun l => (h2 _ (P.D.w_notMem l) _).2 rfl
  have htel : ∑ j : Fin m, (M (g j.castSucc) - M (g j.succ)) = M x - M y := by
    rw [← show g 0 = x from Subtype.ext hp0, ← show g (Fin.last m) = y from Subtype.ext hp1]
    have h := (Fin.sum_univ_castSucc fun j => M (g j)).symm.trans
      (Fin.sum_univ_succ fun j => M (g j))
    rw [Finset.sum_sub_distrib]
    linarith
  have hdeg : ∑ j, ν j + 2 * ∑ l, (f (P.D.w l) + s - ∑ j, G j (P.D.w l)) = μ + 2 * s * k := by
    have h1 := hrule x y φ μ f hφ hf
    rw [← htel, Finset.sum_congr rfl fun j _ => hrule _ _ (ψ j) (ν j) (G j) (hν j) (hG j),
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm] at h1
    have hk : (P.D.k : ℤ) = k := by rw [P.k_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hk, mul_sub]
    linarith
  have hwsum : 0 ≤ ∑ l, (f (P.D.w l) + s - ∑ j, G j (P.D.w l)) :=
    Finset.sum_nonneg fun l _ => sub_nonneg.2 (hnonneg _ (P.D.w_notMem l))
  have hw0 : ∀ l, f (P.D.w l) + s = ∑ j, G j (P.D.w l) := fun l => by
    have h0 : ∑ l, (f (P.D.w l) + s - ∑ j, G j (P.D.w l)) = 0 := by omega
    exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      sub_nonneg.2 (hnonneg _ (P.D.w_notMem l))).1 h0 l (Finset.mem_univ l))
  have hcirc : ∀ q ∈ univ \ (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper),
      q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) := fun q hq => hq.2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no link
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hw0 hnonneg
    obtain rfl : x = y := Subtype.ext (hp0.symm.trans hp1)
    have hper := P.D.isPeriodicDomain_sub_const hf (c := -s) fun l => by linarith [hw0 l]
    have hzero := hP.isAdmissible _ hper fun q hq => by linarith [hnonneg q (hcirc q hq)]
    refine Or.inl ⟨rfl, rfl, ?_, fun q hq => (hf q hq _).2 ?_⟩
    · simpa [hw0] using hdeg.symm
    · linarith [hzero q ⟨mem_univ q, hq⟩]
  -- one link
  obtain rfl : m = 1 := by omega
  simp only [Fin.sum_univ_one] at hle hnonneg hw0 hdeg hwsum hlen hfull
  have hsum0 : ∑ l, (f (P.D.w l) + s - G 0 (P.D.w l)) = 0 :=
    Finset.sum_eq_zero fun l _ => sub_eq_zero.2 (hw0 l)
  rw [hsum0] at hdeg
  have hν0 : ν 0 = 1 := by
    have := hν1 0
    omega
  refine Or.inr ⟨rfl, by omega, fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h : ∀ {a b : P.D.Generator}
      (ψ' : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) a.1 b.1)
      {g' : P.D.Surface → ℤ}, a = x → b = y →
      u 0 ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) a.1 b.1 ψ' →
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ' 1 →
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ' g' →
      (∀ l, g' (P.D.w l) = f (P.D.w l) + s) →
      (∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g' q ≤ f q + s) →
      (∃ (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d))
        (ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
        u₁ ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) x.1 y.1 ψ ∧
        (∃ z z', u₁ z ≠ u₁ z') ∧
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u₁ z = w 0 z) ∧
        IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ 1 ∧
        ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), ∀ a : ℤ,
          IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q ψ a ↔
            IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) q φ (a - s)) ∧
      ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g' q = f q + s := by
    rintro a b ψ' g' rfl rfl h1 h2 h3 h4 h5
    have hper : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet P.D.lower)
        (Manifold3.circleSet P.D.upper) (range P.D.w) fun q => (f - g') q + s := by
      refine isPeriodicDomain_add_const
        (h3.isPeriodicDomain_sub hclo.1 hclo.2 hf (by simp)) ?_
      rintro _ ⟨l, rfl⟩
      simp [h4 l]
    have hzero := hP.isAdmissible _ hper fun q hq => by
      simp only [Pi.sub_apply]
      linarith [h5 q (hcirc q hq)]
    have heq : ∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g' q = f q + s :=
      fun q hq => by
        have h0 := hzero q ⟨mem_univ q, hq⟩
        simp only [Pi.sub_apply] at h0
        linarith
    exact ⟨⟨u 0, ψ', h1, hnc 0, hug 0, h2, fun q hq a => by
      rw [h3 q hq, hf q hq, heq q hq, sub_eq_iff_eq_add]⟩, heq⟩
  obtain ⟨hdisc, hdom⟩ := h (ψ 0) (Subtype.ext hp0) (Subtype.ext hp1) (huM 0) (hν0 ▸ hν 0)
    (hG 0) (fun l => (hw0 l).symm) hnonneg
  refine ⟨hdisc, fun i => ⟨q₀ i, hqW i, ?_, (hq i 0).2, fun ρ hρ => ?_⟩⟩
  · exact_mod_cast (hq i 0).1.trans ((hdom _ (hpoff i)).trans (hnf i).symm)
  · filter_upwards [hfull i ((hdom _ (hpoff i)).trans (hnf i).symm) ρ hρ] with l ⟨hcard, hnear⟩
    refine ⟨hcard, fun z hz hzK hzq => ?_⟩
    obtain ⟨j, h⟩ := hnear z hz hzK hzq
    rwa [Subsingleton.elim j 0] at h

end FloerAnalysis.Link.LinkPointed

end
