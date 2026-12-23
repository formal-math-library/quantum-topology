import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossing
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link

/-!
# A disc round a crossing of the middle line

Where a graph in general position with the two halves of a disc crosses the middle line it is one
edge with one straight stretch into each half.  A small parallelogram round the crossing, its
middles of top and bottom on these stretches, sees one strand between these two points.

## Main results

* `BordismPresentation.StringNets.exists_crossingDisc`: the parallelogram.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {g : ℂ → S}

/-- An edge that runs straight into both halves at a point of the middle line does so at earlier
times into one and at later times into the other. -/
theorem exists_sides [T2Space S] (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U g)
    (h₁ : IsTransverse G.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)))
    (h₂ : IsTransverse G.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2))) {z : ℂ}
    (hz : z ∈ unitSquare) (hzi : z.im = 1 / 2) (hzG : g z ∈ G.support) :
    ∃ (e : Fin G.numEdges) (τ ε ς : ℝ) (d₁ d₂ : ℂ), τ ∈ Ioo (0 : ℝ) 1 ∧ G.edge e τ = g z ∧
      0 < ε ∧ (ς = 1 ∨ ς = -1) ∧ d₁.im < 0 ∧ 0 < d₂.im ∧ ∀ u ∈ Ioc (0 : ℝ) ε,
        z + (u : ℂ) * d₁ ∈ unitSquare ∧ G.edge e (τ - ς * u) = g (z + (u : ℂ) * d₁) ∧
        z + (u : ℂ) * d₂ ∈ unitSquare ∧ G.edge e (τ + ς * u) = g (z + (u : ℂ) * d₂) := by
  have him : ∀ w : ℂ, (conj Complex.I * w).re = w.im := fun w => by simp
  have hfl : z ∈ frontier (unitSquare ∩ lowerSide Complex.I (1 / 2)) :=
    mem_frontier_inter_lowerSide Complex.I_ne_zero hz (by rw [him, hzi])
  have hfu : z ∈ frontier (unitSquare ∩ upperSide Complex.I (1 / 2)) :=
    mem_frontier_inter_upperSide Complex.I_ne_zero hz (by rw [him, hzi])
  rcases hzG with ⟨v, hv⟩ | hzG
  · exact absurd hv (h₁.2.1 z hfl v)
  obtain ⟨e, τ, hτI, he⟩ := mem_iUnion.1 hzG
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_eq G hτI he (h₁.2.1 z hfl)
  obtain ⟨d₁, ς₁, ε₁, hε₁, hς₁, H₁⟩ := h₁.2.2 e τ hτ z hfl he
  obtain ⟨d₂, ς₂, ε₂, hε₂, hς₂, H₂⟩ := h₂.2.2 e τ hτ z hfu he
  have hd₁ : ∀ u ∈ Ioc (0 : ℝ) ε₁, u * d₁.im < 0 := fun u hu => by
    have := interior_mono inter_subset_right (H₁ u hu).1
    rw [interior_lowerSide Complex.I_ne_zero, mem_ofPred_eq, him] at this
    simpa [Complex.add_im, hzi] using this
  have hd₂ : ∀ u ∈ Ioc (0 : ℝ) ε₂, 0 < u * d₂.im := fun u hu => by
    have := interior_mono inter_subset_right (H₂ u hu).1
    rw [← lowerSide_neg, interior_lowerSide (neg_ne_zero.2 Complex.I_ne_zero), mem_ofPred_eq,
      conj_neg_mul, Complex.neg_re, him] at this
    simpa [Complex.add_im, hzi] using this
  have hmem : ∀ {Q : Set ℂ} {w : ℂ}, w ∈ interior (unitSquare ∩ Q) → w ∈ unitSquare :=
    fun hw => (interior_subset hw).1
  set ε := min ε₁ ε₂ with hε
  have hεpos : 0 < ε := lt_min hε₁ hε₂
  have hIoc₁ : Ioc 0 ε ⊆ Ioc 0 ε₁ := Ioc_subset_Ioc_right (min_le_left _ _)
  have hIoc₂ : Ioc 0 ε ⊆ Ioc 0 ε₂ := Ioc_subset_Ioc_right (min_le_right _ _)
  have hd₁' : d₁.im < 0 := by nlinarith [hd₁ ε₁ (right_mem_Ioc.2 hε₁)]
  have hd₂' : 0 < d₂.im := by nlinarith [hd₂ ε₂ (right_mem_Ioc.2 hε₂)]
  have hne : ς₁ ≠ ς₂ := by
    rintro rfl
    have hu : ε ∈ Ioc (0 : ℝ) ε := right_mem_Ioc.2 hεpos
    have := hd.injOn (hmem (H₁ ε (hIoc₁ hu)).1) (hmem (H₂ ε (hIoc₂ hu)).1)
      ((H₁ ε (hIoc₁ hu)).2.1.symm.trans (H₂ ε (hIoc₂ hu)).2.1)
    have := congrArg Complex.im this
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
    nlinarith
  have hς : ς₁ = -ς₂ := by
    rcases hς₁ with rfl | rfl <;> rcases hς₂ with rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  refine ⟨e, τ, ε, ς₂, d₁, d₂, hτ, he, hεpos, hς₂, hd₁', hd₂', fun u hu => ?_⟩
  obtain ⟨a₁, b₁, -⟩ := H₁ u (hIoc₁ hu)
  obtain ⟨a₂, b₂, -⟩ := H₂ u (hIoc₂ hu)
  exact ⟨hmem a₁, by rw [sub_eq_add_neg, ← neg_mul, ← hς]; exact b₁, hmem a₂, b₂⟩

/-- Away from a short stretch of an edge round a point of it, the graph keeps off that point. -/
theorem exists_closed_rest [T2Space S] (G : ColouredGraph C σ U') {e : Fin G.numEdges} {τ δ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ F : Set S, IsClosed F ∧ G.edge e τ ∉ F ∧ range G.vertex ⊆ F ∧
      ∀ x ∈ G.support, x ∉ F → ∃ t, |t - τ| < δ ∧ t ∈ Icc (0 : ℝ) 1 ∧ G.edge e t = x := by
  set I : Fin G.numEdges → Set ℝ := fun e' =>
    {t ∈ Icc (0 : ℝ) 1 | e' = e → δ ≤ |t - τ|} with hI
  refine ⟨range G.vertex ∪ ⋃ e', G.edge e' '' I e', ?_, ?_, subset_union_left,
    fun x hx hxF => ?_⟩
  · refine (finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e' =>
      (IsCompact.image_of_continuousOn ?_ ((continuousOn_graph_edge G e').mono fun t ht =>
        ht.1)).isClosed)
    by_cases h : e' = e
    · refine isCompact_Icc.of_isClosed_subset ?_ (fun t ht => ht.1)
      simp only [hI, h, forall_const]
      exact isClosed_Icc.inter
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
    · simpa only [hI, h, IsEmpty.forall_iff, and_true, Set.ofPred_mem_eq] using
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  · rintro (⟨v, hv⟩ | hx)
    · exact (G.edge_mem e τ hτ).2 ⟨v, hv⟩
    · obtain ⟨e', t, ⟨htI, hte⟩, het⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ htI het.symm
      simpa using hδ.trans_le (hte rfl)
  · rcases hx with hx | hx
    · exact absurd (.inl hx) hxF
    obtain ⟨e', t, ht, rfl⟩ := mem_iUnion.1 hx
    by_cases h : e' = e ∧ |t - τ| < δ
    · obtain ⟨rfl, h⟩ := h
      exact ⟨t, h, ht, rfl⟩
    · exact absurd (.inr (mem_iUnion.2
        ⟨e', mem_image_of_mem _ ⟨ht, fun he => not_lt.1 fun hlt => h ⟨he, hlt⟩⟩⟩)) hxF

/-- **A parallelogram on two directions**: horizontal at a point of the middle line and inside a
given ball round it, with the middles of bottom and top on two given short downward and upward
stretches from the point. -/
theorem exists_crossFrame {z d₁ d₂ : ℂ} (hzi : z.im = 1 / 2) (hd₁ : d₁.im < 0) (hd₂ : 0 < d₂.im)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (A : ℂ →ᵃ[ℝ] ℂ) (m : ℂ) (u₁ u₂ : ℝ), 0 < LinearMap.det A.linear ∧
      A '' unitSquare ⊆ Metric.ball z R ∧ (∀ w, (A w).im = 1 / 2 ↔ w.im = 1 / 2) ∧
      (∀ w w' : ℂ, w.im = w'.im → w.re < w'.re → (A w).re < (A w').re) ∧
      m.re ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ m.im = 1 / 2 ∧ A m = z ∧ u₁ ∈ Ioc 0 δ ∧ u₂ ∈ Ioc 0 δ ∧
      A ⟨1 / 2, 0⟩ = z + (u₁ : ℂ) * d₁ ∧ A ⟨1 / 2, 1⟩ = z + (u₂ : ℂ) * d₂ ∧
      (∀ (p q : ℂ) (s : ℝ), A (((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q) =
        ((1 - s : ℝ) : ℂ) * A p + (s : ℂ) * A q) ∧
      ∀ w ∈ unitSquare, ∀ r : ℝ, 0 ≤ r →
        (A w = z + (r : ℂ) * d₁ → w ∈ segment ℝ m ⟨1 / 2, 0⟩) ∧
        (A w = z + (r : ℂ) * d₂ → w ∈ segment ℝ m ⟨1 / 2, 1⟩) := by
  set k₁ : ℝ := d₁.re / -d₁.im with hk₁
  set k₂ : ℝ := d₂.re / d₂.im with hk₂
  set B : ℝ := |k₁| + |k₂| + 1 with hB
  have hB1 : 1 ≤ B := by linarith [abs_nonneg k₁, abs_nonneg k₂]
  obtain ⟨η, hη, hηR, hη₁, hη₂⟩ : ∃ η > (0 : ℝ), η * (5 * B) < R ∧
      η ≤ δ * -d₁.im ∧ η ≤ δ * d₂.im :=
    ⟨min (R / (6 * B)) (min (δ * -d₁.im) (δ * d₂.im)),
      lt_min (by positivity) (lt_min (mul_pos hδ (neg_pos.2 hd₁)) (mul_pos hδ hd₂)),
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set u₁ : ℝ := η / -d₁.im with hu₁
  set u₂ : ℝ := η / d₂.im with hu₂
  have hu₁I : u₁ ∈ Ioc 0 δ :=
    ⟨div_pos hη (neg_pos.2 hd₁), (div_le_iff₀ (neg_pos.2 hd₁)).2 (by linarith)⟩
  have hu₂I : u₂ ∈ Ioc 0 δ := ⟨div_pos hη hd₂, (div_le_iff₀ hd₂).2 (by linarith)⟩
  -- the parallelogram
  set A : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ
      (⟨z.re + η * k₁ - 2 * B * η, 1 / 2 - η⟩ : ℂ) +
    (Complex.reLm.smulRight (⟨4 * B * η, 0⟩ : ℂ) +
      Complex.imLm.smulRight (⟨η * (k₂ - k₁), 2 * η⟩ : ℂ)).toAffineMap with hA
  have hAre : ∀ w : ℂ, (A w).re =
      z.re + η * k₁ + 4 * B * η * (w.re - 1 / 2) + η * (k₂ - k₁) * w.im := fun w => by
    simp [hA]
    ring
  have hAim : ∀ w : ℂ, (A w).im = 1 / 2 + 2 * η * (w.im - 1 / 2) := fun w => by
    simp [hA]
    ring
  have hdet : 0 < LinearMap.det A.linear := by
    have : LinearMap.det A.linear = 4 * B * η * (2 * η) := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hA]
    rw [this]
    positivity
  have hApp : ∀ (p q : ℂ) (s : ℝ), A (((1 - s : ℝ) : ℂ) * p + (s : ℂ) * q) =
      ((1 - s : ℝ) : ℂ) * A p + (s : ℂ) * A q := fun p q s => by
    apply Complex.ext <;> simp [hAre, hAim, Complex.mul_re, Complex.mul_im] <;> ring
  have hAsq : A '' unitSquare ⊆ Metric.ball z R := by
    rintro _ ⟨w, ⟨⟨w1, w2⟩, w3, w4⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ hηR)
    rw [Complex.sub_re, Complex.sub_im, hAre, hAim, hzi, add_sub_cancel_left]
    have e1 : |η * k₁ + 4 * B * η * (w.re - 1 / 2) + η * (k₂ - k₁) * w.im| ≤
        η * (3 * B) := by
      rw [show η * k₁ + 4 * B * η * (w.re - 1 / 2) + η * (k₂ - k₁) * w.im =
        η * (k₁ * (1 - w.im) + k₂ * w.im + 4 * B * (w.re - 1 / 2)) by ring, abs_mul, abs_of_pos hη]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hη.le <;>
        nlinarith [neg_abs_le k₁, le_abs_self k₁, neg_abs_le k₂, le_abs_self k₂,
          mul_nonneg (abs_nonneg k₁) w3, mul_nonneg (abs_nonneg k₂) (sub_nonneg.2 w4)]
    have e2 : |2 * η * (w.im - 1 / 2)| ≤ η * B := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * η)]
      have : |w.im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    rw [show z.re + η * k₁ + 4 * B * η * (w.re - 1 / 2) + η * (k₂ - k₁) * w.im - z.re =
      η * k₁ + 4 * B * η * (w.re - 1 / 2) + η * (k₂ - k₁) * w.im by ring]
    nlinarith
  -- the crossing and the two ends
  obtain ⟨m, hmre, hmim, hAm⟩ :
      ∃ m : ℂ, m.re ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ m.im = 1 / 2 ∧ A m = z := by
    refine ⟨⟨1 / 2 - (k₁ + k₂) / (8 * B), 1 / 2⟩, ⟨?_, ?_⟩, rfl, Complex.ext ?_ ?_⟩
    · have : (k₁ + k₂) / (8 * B) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]; linarith [le_abs_self k₁, le_abs_self k₂]
      show (1 / 8 : ℝ) ≤ 1 / 2 - (k₁ + k₂) / (8 * B)
      linarith
    · have : -(1 / 8 : ℝ) ≤ (k₁ + k₂) / (8 * B) := by
        rw [le_div_iff₀ (by positivity)]; linarith [neg_abs_le k₁, neg_abs_le k₂]
      show 1 / 2 - (k₁ + k₂) / (8 * B) ≤ 7 / 8
      linarith
    · rw [hAre]
      dsimp only
      field_simp
      ring
    · rw [hAim, hzi]; simp
  have hAt : A ⟨1 / 2, 1⟩ = z + (u₂ : ℂ) * d₂ := by
    have := hd₂.ne'
    refine Complex.ext ?_ ?_
    · rw [hAre, Complex.add_re, Complex.re_ofReal_mul, hu₂, hk₂]
      dsimp only
      field_simp
      ring
    · rw [hAim, Complex.add_im, Complex.im_ofReal_mul, hu₂, hzi]
      dsimp only
      field_simp
      ring
  have hAb : A ⟨1 / 2, 0⟩ = z + (u₁ : ℂ) * d₁ := by
    have := hd₁.ne
    refine Complex.ext ?_ ?_
    · rw [hAre, Complex.add_re, Complex.re_ofReal_mul, hu₁, hk₁]
      dsimp only
      field_simp
      ring
    · rw [hAim, Complex.add_im, Complex.im_ofReal_mul, hu₁, hzi]
      dsimp only
      field_simp
      ring
  refine ⟨A, m, u₁, u₂, hdet, hAsq, fun w => ?_, fun w w' hi hr => ?_, hmre, hmim, hAm, hu₁I, hu₂I,
    hAb, hAt, hApp, fun w hw r hr => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [hAim]
    constructor <;> intro h <;> nlinarith
  · rw [hAre, hAre, hi]
    have : 0 < 4 * B * η := by positivity
    nlinarith
  all_goals
    have hAinj : Function.Injective A := (AffineMap.linear_injective_iff A).1
      (LinearMap.equivOfDetNeZero A.linear hdet.ne').injective
    have hpos : ∀ {d p : ℂ} {u : ℝ}, A p = z + (u : ℂ) * d → 0 < u → r ≤ u →
        A w = z + (r : ℂ) * d → w ∈ segment ℝ m p := fun {d p u} hAp hu hru hw' => by
      refine mem_segment_iff_exists.2 ⟨r / u, ⟨div_nonneg hr hu.le, (div_le_one hu).2 hru⟩,
        hAinj ?_⟩
      rw [hApp, hAm, hAp, hw']
      have : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      push_cast
      field_simp
      ring
    have h' := congrArg Complex.im e
    rw [hAim] at h'
    simp [hzi] at h'
  · refine hpos hAb hu₁I.1 ?_ e
    rw [hu₁, le_div_iff₀ (neg_pos.2 hd₁)]
    nlinarith [hw.2.1]
  · refine hpos hAt hu₂I.1 ?_ e
    rw [hu₂, le_div_iff₀ hd₂]
    nlinarith [hw.2.2]

/-- **A disc round a crossing**: a parallelogram round a point where the graph crosses the middle
line, horizontal there, in which the graph is one strand between the middles of its top and its
bottom. -/
theorem exists_crossingDisc [T2Space S] (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U g)
    (h₁ : IsTransverse G.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)))
    (h₂ : IsTransverse G.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2))) {z : ℂ}
    (hz : z ∈ unitSquare) (hzi : z.im = 1 / 2) (hzG : g z ∈ G.support) {O : Set ℂ}
    (hO : IsOpen O) (hOs : O ⊆ unitSquare) (hzO : z ∈ O) :
    ∃ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear ∧ A '' unitSquare ⊆ O ∧
      (∀ w, (A w).im = 1 / 2 ↔ w.im = 1 / 2) ∧
      (∀ w w' : ℂ, w.im = w'.im → w.re < w'.re → (A w).re < (A w').re) ∧
      ∃ (m : ℂ) (a : C × Bool), m.re ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ m.im = 1 / 2 ∧ A m = z ∧
        IsStrand G.toGraphData (g ∘ A) unitSquare (cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) m
          (cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) a.1 := by
  obtain ⟨e, τ, ε, ς, d₁, d₂, hτ, he, hε, hς, hd₁, hd₂, H⟩ :=
    exists_sides G hd h₁ h₂ hz hzi hzG
  obtain ⟨δ, hδ, hδε, hδτ⟩ : ∃ δ > (0 : ℝ), δ ≤ ε ∧ Icc (τ - δ) (τ + δ) ⊆ Icc 0 1 :=
    ⟨min ε (min τ (1 - τ)), lt_min hε (lt_min hτ.1 (sub_pos.2 hτ.2)), min_le_left _ _,
      Icc_subset_Icc
        (by linarith [(min_le_right ε _).trans (min_le_left τ (1 - τ))])
        (by linarith [(min_le_right ε _).trans (min_le_right τ (1 - τ))])⟩
  obtain ⟨F, hF, hFz, hFv, hFG⟩ := exists_closed_rest G hτ hδ (e := e)
  rw [he] at hFz
  -- room round the point
  have hO' : O ∩ (unitSquare ∩ g ⁻¹' F)ᶜ ∈ 𝓝 z :=
    inter_mem (hO.mem_nhds hzO) (((continuousOn_disc hd).preimage_isClosed_of_isClosed
      isCompact_unitSquare.isClosed hF).isOpen_compl.mem_nhds fun h => hFz h.2)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨A, m, u₁, u₂, hdet, hAsq, hAiff, hAmono, hmre, hmim, hAm, hu₁I, hu₂I, hAb, hAt, hApp,
      hseg⟩ :=
    exists_crossFrame hzi hd₁ hd₂ hR hδ
  have hAinj : Function.Injective A := (AffineMap.linear_injective_iff A).1
    (LinearMap.equivOfDetNeZero A.linear hdet.ne').injective
  have hend : ∀ x ∈ Icc (0 : ℝ) 1, (⟨1 / 2, x⟩ : ℂ) ∈ unitSquare := fun x hx =>
    ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hbF : (⟨1 / 2, 0⟩ : ℂ) ∈ frontier unitSquare :=
    ⟨subset_closure (hend 0 (by simp)), fun h => lt_irrefl _ (interior_unitSquare ▸ h).2.1⟩
  have htF : (⟨1 / 2, 1⟩ : ℂ) ∈ frontier unitSquare :=
    ⟨subset_closure (hend 1 (by simp)), fun h => lt_irrefl _ (interior_unitSquare ▸ h).2.2⟩
  have hAinj : Function.Injective A := (AffineMap.linear_injective_iff A).1
    (LinearMap.equivOfDetNeZero A.linear hdet.ne').injective
  -- the graph in the parallelogram
  have hsA : ∀ w ∈ unitSquare, A w ∈ unitSquare := fun w hw =>
    hOs (hball (hAsq (mem_image_of_mem A hw))).1
  have hout : ∀ w ∈ unitSquare, g (A w) ∉ F := fun w hw hF' =>
    (hball (hAsq (mem_image_of_mem A hw))).2 ⟨hsA w hw, hF'⟩
  have hvA : Disjoint (range G.vertex) ((g ∘ A) '' unitSquare) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨w, hw, rfl⟩
    exact hout w hw (hFv hx)
  have hnear : G.support ∩ (g ∘ A) '' unitSquare ⊆
      (g ∘ A) '' (segment ℝ m ⟨1 / 2, 0⟩ ∪ segment ℝ m ⟨1 / 2, 1⟩) := by
    rintro _ ⟨hxG, w, hw, rfl⟩
    obtain ⟨t, htδ, -, hte⟩ := hFG _ hxG (hout w hw)
    rw [abs_lt] at htδ
    refine mem_image_of_mem _ ?_
    rcases lt_trichotomy (ς * (t - τ)) 0 with hlt | heq | hgt
    · set r := -(ς * (t - τ)) with hr
      have hrI : r ∈ Ioc 0 ε := ⟨by linarith, by
        rcases hς with rfl | rfl <;> linarith [htδ.1, htδ.2]⟩
      obtain ⟨hmem, hedge, -, -⟩ := H r hrI
      have ht' : τ - ς * r = t := by rcases hς with rfl | rfl <;> simp [hr]
      rw [ht', hte] at hedge
      exact .inl ((hseg w hw r hrI.1.le).1 (hd.injOn (hsA w hw) hmem hedge))
    · have : t = τ := by rcases hς with rfl | rfl <;> linarith
      rw [this, he] at hte
      have hw' : A w = A m := by rw [hd.injOn (hsA w hw) hz hte.symm, hAm]
      exact .inr (hAinj hw' ▸ left_mem_segment _ _ _)
    · set r := ς * (t - τ) with hr
      have hrI : r ∈ Ioc 0 ε := ⟨hgt, by
        rcases hς with rfl | rfl <;> linarith [htδ.1, htδ.2]⟩
      obtain ⟨-, -, hmem, hedge⟩ := H r hrI
      have ht' : τ + ς * r = t := by rcases hς with rfl | rfl <;> simp [hr]
      rw [ht', hte] at hedge
      exact .inr ((hseg w hw r hrI.1.le).2 (hd.injOn (hsA w hw) hmem hedge))
  -- a strand between two ends whose earlier one is given first
  have strand : ∀ (p q dp dq : ℂ) (up uq : ℝ), p ∈ frontier unitSquare → q ∈ frontier unitSquare →
      up ∈ Ioc 0 δ → uq ∈ Ioc 0 δ → A p = z + (up : ℂ) * dp → A q = z + (uq : ℂ) * dq →
      (∀ u ∈ Ioc (0 : ℝ) ε, G.edge e (τ - u) = g (z + (u : ℂ) * dp)) →
      (∀ u ∈ Ioc (0 : ℝ) ε, G.edge e (τ + u) = g (z + (u : ℂ) * dq)) →
      segment ℝ m ⟨1 / 2, 0⟩ ∪ segment ℝ m ⟨1 / 2, 1⟩ = segment ℝ p m ∪ segment ℝ m q →
      IsStrand G.toGraphData (g ∘ A) unitSquare p m q (G.colour e) := by
    intro p q dp dq up uq hp hq hup huq hAp hAq Hp Hq hseg
    have hmaps : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        MapsTo (fun s : ℝ => (1 - s) * x + s * y) (Icc 0 1) (Icc 0 1) := fun hx hy s hs =>
      convex_Icc 0 1 hx hy (sub_nonneg.2 hs.2) hs.1 (by ring)
    have hmono : ∀ {x y : ℝ}, x < y →
        StrictMonoOn (fun s : ℝ => (1 - s) * x + s * y) (Icc 0 1) :=
      fun hxy s _ r _ hsr => by nlinarith
    have h0 : τ - up ∈ Icc (0 : ℝ) 1 := hδτ ⟨by linarith [hup.2], by linarith [hup.1]⟩
    have h1 : τ + uq ∈ Icc (0 : ℝ) 1 := hδτ ⟨by linarith [huq.1], by linarith [huq.2]⟩
    refine ⟨?_, hp, hq, ⟨e, fun s => (1 - s) * (τ - up) + s * τ,
      fun s => (1 - s) * τ + s * (τ + uq), rfl, by simp, hmono (by linarith [hup.1]), by fun_prop,
      hmaps h0 (Ioo_subset_Icc_self hτ), hmono (by linarith [huq.1]), by fun_prop,
      hmaps (Ioo_subset_Icc_self hτ) h1, fun s hs => ⟨?_, ?_⟩⟩, hseg ▸ hnear, hvA⟩
    · rw [interior_unitSquare]
      exact ⟨⟨by linarith [hmre.1], by linarith [hmre.2]⟩,
        by rw [hmim]; norm_num, by rw [hmim]; norm_num⟩
    · show G.edge e _ = g (A _)
      beta_reduce
      rw [hApp, hAp, hAm]
      rcases hs.2.eq_or_lt with rfl | hlt
      · simpa using he
      · rw [show (1 - s) * (τ - up) + s * τ = τ - (1 - s) * up by ring,
          Hp _ ⟨mul_pos (sub_pos.2 hlt) hup.1,
            (mul_le_of_le_one_left hup.1.le (sub_le_self _ hs.1)).trans (hup.2.trans hδε)⟩]
        congr 1
        push_cast
        ring
    · show G.edge e _ = g (A _)
      beta_reduce
      rw [hApp, hAq, hAm]
      rcases hs.1.eq_or_lt with rfl | hlt
      · simpa using he
      · rw [show (1 - s) * τ + s * (τ + uq) = τ + s * uq by ring,
          Hq _ ⟨mul_pos hlt huq.1,
            (mul_le_of_le_one_left huq.1.le hs.2).trans (huq.2.trans hδε)⟩]
        congr 1
        push_cast
        ring
  refine ⟨A, hdet, hAsq.trans fun w hw => (hball hw).1, hAiff, hAmono, ?_⟩
  rcases hς with rfl | rfl
  · exact ⟨m, (G.colour e, true), hmre, hmim, hAm, strand _ _ d₁ d₂ u₁ u₂ hbF htF hu₁I hu₂I
      hAb hAt
      (fun u hu => by simpa using (H u hu).2.1) (fun u hu => by simpa using (H u hu).2.2.2)
      (by rw [cond_true, cond_true, segment_symm ℝ m ⟨1 / 2, 0⟩])⟩
  · exact ⟨m, (G.colour e, false), hmre, hmim, hAm,
      strand _ _ d₂ d₁ u₂ u₁ htF hbF hu₂I hu₁I hAt hAb
        (fun u hu => by simpa [sub_eq_add_neg] using (H u hu).2.2.2)
        (fun u hu => by simpa using (H u hu).2.1)
        (by rw [cond_false, cond_false, segment_symm ℝ m ⟨1 / 2, 1⟩, union_comm])⟩

end BordismPresentation.StringNets
