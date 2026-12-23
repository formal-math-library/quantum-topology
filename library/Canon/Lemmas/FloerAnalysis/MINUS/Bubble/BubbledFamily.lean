/-
Solutions of a family of structures with unbounded gradient give chains of smaller multiplicity
at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowDeficit

/-!
# Bubbled chains for families of structures

Let structures over the strip be closed under translation and sequentially compact, be the
complex structure on the open set of the data and be tamed with one constant.  If solutions for
members between two generators have bounded multiplicities at the basepoints, bounded Dirichlet
integral and unbounded gradient, a chain of non-constant solutions for members joins the
generators whose multiplicities keep the bounds and sum to less than their sum.  The families of
one path and of the translates of a family joining two paths are of this kind.

## Main results

* `FloerAnalysis.AnalyticData.exists_bubbled_family_basepoints`: the chain.
* `FloerAnalysis.AnalyticData.exists_discs_of_windows`,
  `FloerAnalysis.AnalyticData.exists_chain_of_window_discs`: from windows to a chain of discs.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {κ : Type*}
  {F : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

omit A in
/-- **The limits in windows are discs.**  Solutions of finite energy for members of a family are
strip forms of discs between generators, and those that form a chain through given points are
discs between these points. -/
theorem exists_discs_of_windows {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F) {k l : ℕ}
    {g : Fin k → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {idx : Fin k → κ}
    (hgsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (F (idx j))
      univ (g j))
    (hfin : ∀ j, dirichletIntegral (e ∘ g j) univ ≠ ⊤) {ι : Fin l → Fin k}
    {p : Fin (l + 1) → SymmetricProductSpace D.Surface D.d}
    (hchain : ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
        dist (e (g (ι i) z)) (e (p i.castSucc)) < ε) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
        dist (e (g (ι i) z)) (e (p i.succ)) < ε) :
    ∃ (a b : Fin k → D.Generator)
      (v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      (∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1
        (v j)) ∧
      (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm (v j) z = g j z) ∧
      ∀ j i, ι i = j → (a j).1 = p i.castSucc ∧ (b j).1 = p i.succ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨q', hq', hbd⟩ := exists_quantum_deriv_bound T hfam
  have hends : ∀ j, ∃ a b : D.Generator,
      (∀ i, ι i = j → a.1 = p i.castSucc ∧ b.1 = p i.succ) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g j z)) (e a.1) < ε) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g j z)) (e b.1) < ε := by
    intro j
    obtain ⟨a, ha, b, hb, h1, h2⟩ := exists_ends_of_finite_energy T hq' hbd
      (hgsol j) (hfin j)
    refine ⟨⟨a, ha.2, ha.1⟩, ⟨b, hb.2, hb.1⟩, ?_, h1, h2⟩
    rintro i rfl
    obtain ⟨h1', h2'⟩ := hchain i
    constructor <;> refine T.isClosedEmbedding.injective
      (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    · obtain ⟨R, hR⟩ := h1 (ε / 2) (half_pos hε)
      obtain ⟨R', hR'⟩ := h1' (ε / 2) (half_pos hε)
      have := hR (0, min (-R) (-R')) ⟨left_mem_Icc.2 zero_le_one, mem_Iic.2 (min_le_left _ _)⟩
      have := hR' (0, min (-R) (-R')) ⟨left_mem_Icc.2 zero_le_one, mem_Iic.2 (min_le_right _ _)⟩
      linarith [dist_triangle_left (e a) (e (p i.castSucc)) (e (g (ι i) (0, min (-R) (-R'))))]
    · obtain ⟨R, hR⟩ := h2 (ε / 2) (half_pos hε)
      obtain ⟨R', hR'⟩ := h2' (ε / 2) (half_pos hε)
      have := hR (0, max R R') ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 (le_max_left _ _)⟩
      have := hR' (0, max R R') ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 (le_max_right _ _)⟩
      linarith [dist_triangle_left (e b) (e (p i.succ)) (e (g (ι i) (0, max R R')))]
  choose a b hab hbot htop using hends
  -- the limits in the windows are strip forms of discs
  have hdisc : ∀ j, ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1 v ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = g j z := by
    intro j
    have hcm := (hgsol j).contMDiffOn
    rw [univ_inter] at hcm
    exact exists_whitneyDisk_of_strip T.isClosedEmbedding.isInducing (a j).2
      (b j).2 hcm.continuousOn (fun t => (hgsol j).edge_zero t (mem_univ _))
      (fun t => (hgsol j).edge_one t (mem_univ _)) (hbot j) (htop j)
  choose v hv hvg using hdisc
  exact ⟨a, b, v, hv, hvg, hab⟩

omit A in
/-- **Only the chain is kept.**  Discs in windows with non-negative multiplicities at the
basepoints give a chain of non-constant discs through the given points, with the multiplicities
of their windows, which sum to no more than those of all windows. -/
theorem exists_chain_of_window_discs {k l : ℕ}
    {g : Fin k → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {a b : Fin k → D.Generator}
    {v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1
      (v j))
    (hvg : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm (v j) z = g j z)
    {ι : Fin l → Fin k} (hι : Function.Injective ι)
    {p : Fin (l + 1) → SymmetricProductSpace D.Surface D.d}
    (hp : ∀ i, p i ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower))
    (hab : ∀ j i, ι i = j → (a j).1 = p i.castSucc ∧ (b j).1 = p i.succ)
    (hne : ∀ i, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g (ι i) z ≠ p i.castSucc)
    {n : Fin D.k → Fin k → ℤ}
    (hn : ∀ i₀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (Quot.mk _ ⟨v j, hv j⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (a j).1 (b j).1) (n i₀ j))
    (hn0 : ∀ i₀ j, 0 ≤ n i₀ j) {x y : D.Generator} (hp0 : p 0 = x.1)
    (hp1 : p (Fin.last l) = y.1) :
    ∃ (p : Fin (l + 1) → D.Generator)
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1),
      p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1 (v (ι i)), Quot.mk _ ⟨v (ι i), h⟩ = ψ i) ∧
        (∃ z z', v (ι i) z ≠ v (ι i) z') ∧
        ∀ i₀, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i)
          (n i₀ (ι i))) ∧
      ∀ i₀, ∑ i, n i₀ (ι i) ≤ ∑ j, n i₀ j := by
  have hkeep : ∀ i, ∃ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc) (p i.succ),
      (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc)
        (p i.succ) (v (ι i)), Quot.mk _ ⟨v (ι i), h⟩ = χ) ∧
      ∀ i₀, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) χ (n i₀ (ι i)) := by
    intro i
    have h : ∀ {a' b' : SymmetricProductSpace D.Surface D.d}
        (h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a' b' (v (ι i))),
        a' = p i.castSucc → b' = p i.succ →
        (∀ i₀, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
          (Quot.mk _ ⟨v (ι i), h⟩ :
            WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a' b') (n i₀ (ι i))) →
        ∃ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc) (p i.succ),
          (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc)
            (p i.succ) (v (ι i)), Quot.mk _ ⟨v (ι i), h⟩ = χ) ∧
          ∀ i₀, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) χ
            (n i₀ (ι i)) := by
      rintro a' b' h rfl rfl h'
      exact ⟨_, ⟨h, rfl⟩, h'⟩
    exact h (hv (ι i)) (hab (ι i) i rfl).1 (hab (ι i) i rfl).2 fun i₀ => hn i₀ (ι i)
  choose χ hχ hχn using hkeep
  refine ⟨fun i => ⟨p i, (hp i).2, (hp i).1⟩, χ, Subtype.ext hp0, Subtype.ext hp1,
    fun i => ⟨hχ i, ?_, hχn i⟩, fun i₀ => ?_⟩
  · obtain ⟨z, hz, hne⟩ := hne i
    refine ⟨StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩
    rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm,
      (hχ i).1.1 StripPath.bottomPoint rfl]
    exact (hvg (ι i) z hz).trans_ne hne
  · rw [← Finset.sum_image (g := ι) (f := n i₀) fun i _ j _ h => hι h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hn0 i₀ j

/-- **Bubbled chains for any number of basepoints.**  Solutions for members of the family between
`x` and `y` of multiplicity at most `m i` at the basepoint `i`, with bounded Dirichlet integral and
gradient tending to infinity, give a chain of non-constant solutions for members from `x` to `y`
of non-negative multiplicities with sums at most `m i`, one of them smaller. -/
theorem exists_bubbled_family_basepoints {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F)
    (hFV : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ A.nearDiagonal,
      ∀ ξ : Fin D.d → ℂ, F i z x ξ = Complex.I • ξ)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (htame : ∀ i, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p : Fin D.d → D.Surface,
      Function.Injective p → ∀ a b : Fin D.d → ℂ,
        mkDeriv p b = F i z (SymmetricProductSpace.mk p) (mkDeriv p a) →
        ∑ k, (A.metric.inner (p k) (a k) (a k) + A.metric.inner (p k) (b k) (b k)) ≤
          C₁ * ∑ k, A.metric.inner (p k) (Complex.I * a k) (b k))
    (hshift : ∀ i (τ : ℝ), ∃ i', (fun z => F i (z + (0, τ))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
        Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
            chartCoeff (chartAt (Fin D.d → ℂ) x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (F i) (z, y))))
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    {r : ℕ → κ} (hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (r n)) univ (stripForm (u n)))
    {m : Fin D.k → ℤ}
    (hm : ∀ n i, ∃ a ≤ m i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (idx : Fin l → κ)
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (n : Fin D.k → Fin l → ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1 (v i), Quot.mk _ ⟨v i, h⟩ = ψ i) ∧
        IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (F (idx i)) univ
          (stripForm (v i)) ∧
        (∃ z z', v i z ≠ v i z') ∧ ∀ i₀, 0 ≤ n i₀ i ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i) (n i₀ i)) ∧
      (∀ i₀, ∑ i, n i₀ i ≤ m i₀) ∧ ∑ i₀, ∑ i, n i₀ i + 1 ≤ ∑ i₀, m i₀ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  choose hW hWφ using hW
  obtain ⟨q, σ, k, l, c, Bc, g, ι, p, hq, hσ, hι, hgap, hwin, ⟨j₀, hj₀⟩, hp, hp0, hp1, hchain⟩ :=
    T.exists_concentration_chain hfam hshift (Λ := univ) (r := r)
      (fun _ _ r' _ _ => let ⟨χ, i, hχ, hlim⟩ := hsub r'; ⟨χ, i, hχ, mem_univ i, hlim⟩)
      (v := fun n => stripForm (u n))
      hsol hB (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩)
      (fun _ => ⟨y.2.2, y.2.1⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW n)
          ((T.isClosedEmbedding.continuous.tendsto x.1) (ball_mem_nhds (e x.1) hε))
        refine ⟨R, fun z hz => ?_⟩
        simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW n)
          ((T.isClosedEmbedding.continuous.tendsto y.1) (ball_mem_nhds (e y.1) hε))
        exact ⟨R, fun z hz => hR (x := z) hz⟩) hP hbig
  choose idx _ hgsol using fun j => (hwin j).1
  -- every window tends at both ends to generators, those of the chain to its points
  obtain ⟨a, b, v, hv, hvg, hab⟩ := exists_discs_of_windows T hfam hgsol
    (fun j => ((hwin j).2.1.trans_lt ENNReal.ofReal_lt_top).ne) (ι := ι)
    (fun i => ⟨(hchain i).1, (hchain i).2.1⟩)
  have hvsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (idx j)) univ (stripForm (v j)) := fun j =>
    (hgsol j).congr_strip fun z hz => hvg j z hz.2
  let ψ : ∀ j, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1 :=
    fun j => Quot.mk _ ⟨v j, hv j⟩
  choose n hn using fun i₀ j => CLS.exists_hasClassMultiplicity
    (fun i => (D.w_notMem_circle i₀ i).1) (fun i => (D.w_notMem_circle i₀ i).2) (ψ j)
  obtain ⟨hn0, B', hsub', hcov, hdef⟩ := A.sum_window_multiplicities_le T hfam hFV hC₁ htame hshift
    (u := fun s => u (σ s)) (fun s => ⟨hW (σ s), hWφ (σ s)⟩) (r := fun s => r (σ s))
    (fun s => hsol (σ s)) (fun s => hm (σ s)) hq (fun i j hij => hgap i j hij) hv hvsol
    (fun j => (hwin j).2.2.congr_off fun z hz => congrArg e (hvg j z hz.1).symm) hn
  -- only the windows of the chain are kept
  obtain ⟨p', χ, hp'0, hp'1, hχ, h1⟩ := exists_chain_of_window_discs hv hvg hι hp hab
    (fun i => (hchain i).2.2) hn hn0 (hp0 0) (hp1 0)
  refine ⟨l, p', fun i => v (ι i), fun i => idx (ι i), χ, fun i₀ i => n i₀ (ι i), hp'0, hp'1,
    fun i => ⟨(hχ i).1, hvsol (ι i), (hχ i).2.1, fun i₀ => ⟨hn0 _ _, (hχ i).2.2 i₀⟩⟩, ?_⟩
  have h2 : ∀ i₀, ∑ i, n i₀ (ι i) + (∑ j, ((B' i₀ j).ncard : ℤ)) ≤ m i₀ := fun i₀ => by
    have := hdef i₀
    rw [Finset.sum_add_distrib] at this
    linarith [h1 i₀]
  obtain ⟨z, hz⟩ := hj₀
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (hcov j₀ hz)
  have hpos : 0 < (B' i₁ j₀).ncard :=
    (ncard_pos ((hwin j₀).2.2.finite.subset (hsub' i₁ j₀))).2 ⟨z, hi₁⟩
  have h3 : (1 : ℤ) ≤ ∑ i₀, ∑ j, ((B' i₀ j).ncard : ℤ) := le_trans
    (le_trans (show (1 : ℤ) ≤ (B' i₁ j₀).ncard by exact_mod_cast hpos)
      (Finset.single_le_sum (f := fun j => ((B' i₁ j).ncard : ℤ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ j₀)))
    (Finset.single_le_sum (f := fun i₀ => ∑ j, ((B' i₀ j).ncard : ℤ))
      (fun i₀ _ => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i₁))
  refine ⟨fun i₀ => le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)) (h2 i₀), ?_⟩
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun i₀ _ => h2 i₀
  rw [Finset.sum_add_distrib] at h4
  linarith

end AnalyticData

end FloerAnalysis
