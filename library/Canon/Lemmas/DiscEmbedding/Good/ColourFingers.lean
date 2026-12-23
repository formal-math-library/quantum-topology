/-
Finitely many commutations inside colours.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.Centres
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.Circles
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.Step
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.Translates

/-!
# Colour commutations

Let `p : E → M` be a quotient covering of a four-manifold and let a compact set `Q` of `E`,
covered by surfaces, be disjoint from its translates.  Finitely many puncture charts show the
translate of `Q` by their colour as a plane, and their unit circles in the transverse plane lie in
`Q`.  Then for finitely many pairs of classes of these circles, both of one colour, `Q` is carried
to a compact set in which the pairs commute: again disjoint from its translates, over the interior
and over any given open set holding the data downstairs, and fixed on a given compact set away
from the centres.  A second compact set, thin and missed by the charts, is avoided by all
fingers, so the result misses its other translates too; it may leave the open set.  For each pair
this takes a finger of that translate along a path of `Q`, pushed off all translates, and the
torus at its end.  With `DiscEmbedding.exists_finite_commutations_kill`
this kills roots of large weight, and with `DiscEmbedding.exists_section_of_disjoint_translates`
the result is a sectioned set.

## Main results

* `DiscEmbedding.exists_colourFingers`: the commutations.
-/

open scoped Pointwise Manifold ContDiff Real commutatorElement
open Set Function Topology Module SimplyConnectedFour unitInterval

noncomputable section

namespace DiscEmbedding

/-- Maps of loops compose. -/
private theorem map_inclusion_inclusion {E : Type*} [TopologicalSpace E] {R S S' : Set E}
    (h : R ⊆ S) (h' : S ⊆ S') (x : R) (g : FundamentalGroup R x) :
    FundamentalGroup.map (ContinuousMap.inclusion (h.trans h')) x g =
      FundamentalGroup.map (ContinuousMap.inclusion h') _
        (FundamentalGroup.map (ContinuousMap.inclusion h) x g) := by
  induction g using Quotient.inductionOn with
  | _ l => rfl

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {E M G : Type*} [TopologicalSpace E] [ChartedSpace H E] [IsManifold J ∞ E] [T2Space E]
  [LocallyPathConnectedSpace E] [TopologicalSpace M] [T2Space M] [Group G] [MulAction G E]
  {p : E → M}

/-- **Colour commutations.** -/
theorem exists_colourFingers (hp : IsQuotientCoveringMap p G) (hdim : 3 < finrank ℝ EM)
    {Q : Set E} (hQ : IsCompact Q) (hQd : ∀ x : G, x ≠ 1 → Disjoint Q (x • Q))
    (hQi : Q ⊆ J.interior E) {κ : Type*} [Finite κ] (a : κ → G) (ha : ∀ i, a i ≠ 1)
    (e : κ → ℂ × ℂ → E) (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ (e i))
    (hinj : ∀ i, Injective (e i)) (hdisj : ∀ i k, i ≠ k → Disjoint (range (e i)) (range (e k)))
    (hmem : ∀ i q, e i q ∈ a i • Q ↔ q.1 = 0)
    (hother : ∀ i, ∀ x : G, x ≠ 1 → x ≠ a i → Disjoint (range (e i)) (x • Q))
    (hown : ∀ i q, e i q ∈ Q → q.2 = 0)
    (hsep : ∀ x : G, x ≠ 1 → ∀ i k z z', ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → e i (z, 0) ≠ x • e k (z', 0))
    (hsep' : ∀ i k z, ‖z‖ ≤ 1 → e i (z, 0) ≠ (a k)⁻¹ • e k 0)
    {W₀ : Set M} (hW₀ : IsOpen W₀) (hQW : MapsTo p Q W₀)
    (heW : ∀ i z, ‖z‖ ≤ 1 → p (e i (z, 0)) ∈ W₀)
    {Y : Set E} (hY : IsCompact Y) (hYd : ∀ x : G, x ≠ 1 → Disjoint Y (x • Y))
    (hQY : ∀ x : G, x ≠ 1 → Disjoint Q (x • Y))
    (heY : ∀ i, ∀ x : G, Disjoint (range (e i)) (x • Y))
    {ι : Type*} [Countable ι] {u : ι → ℂ → E} {O : ι → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (u i) (O i))
    (hcov : Q ∪ Y ∪ ⋃ i, a i • Q ⊆ ⋃ j, u j '' O j)
    {τ : Type*} [Finite τ] (i₁ i₂ : τ → κ) (hcol : ∀ j, a (i₁ j) = a (i₂ j)) (y : τ → Q)
    (g₁ g₂ : ∀ j, FundamentalGroup Q (y j))
    (hg₁ : ∀ j, g₁ j ∈ meridianClasses Q (y j) (e (i₁ j)))
    (hg₂ : ∀ j, g₂ j ∈ meridianClasses Q (y j) (e (i₂ j)))
    {R : Set E} (hR : IsCompact R) (hR' : ∀ i, (a i)⁻¹ • e i 0 ∉ R) :
    ∃ (K : Set E) (h : C(Q, K)), IsCompact K ∧ (∀ x : G, x ≠ 1 → Disjoint K (x • K)) ∧
      (∀ x : G, x ≠ 1 → Disjoint K (x • Y)) ∧ p '' K ⊆ W₀ ∩ p '' J.interior E ∧
      (∀ q : Q, (q : E) ∈ R → (h q : E) = q) ∧
      ∀ j, FundamentalGroup.map h (y j) ⁅g₁ j, g₂ j⁆ = 1 := by
  classical
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  have hne : ∀ i, IsOpenEmbedding (e i) := fun i =>
    (he i).isLocalHomeomorph.isOpenEmbedding_of_injective (hinj i)
  have hec : ∀ i, Continuous (e i) := fun i => (hne i).continuous
  have hei : ∀ i q, e i q ∈ J.interior E := fun i q =>
    ((he i q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hnorm : ∀ t : ℝ, ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := fun t => by
    rw [show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the whiskers, pushed off the centres
  choose b₁ c₁ γ₁ hc₁ hg₁ using hg₁
  choose b₂ c₂ γ₂ hc₂ hg₂ using hg₂
  have hoff : ∀ i k (t : ℝ), e i (Complex.exp (2 * π * t * Complex.I), 0) ≠ (a k)⁻¹ • e k 0 :=
    fun i k t => hsep' i k _ (hnorm t).le
  have hb₁ : ∀ j, (b₁ j : E) = e (i₁ j) (Complex.exp (2 * π * ((0 : I) : ℝ) * Complex.I), 0) :=
    fun j => by rw [← hc₁, (c₁ j).source]
  have hb₂ : ∀ j, (b₂ j : E) = e (i₂ j) (Complex.exp (2 * π * ((0 : I) : ℝ) * Complex.I), 0) :=
    fun j => by rw [← hc₂, (c₂ j).source]
  choose δ hδ hδh using fun j => exists_homotopic_avoiding_centres a e hne hmem
    (fun k => by rw [hb₂]; exact hoff _ k _) (fun k => by rw [hb₁]; exact hoff _ k _)
    ((γ₂ j).trans (γ₁ j).symm)
  set S : τ → Set E := fun j =>
    range (fun t => (c₁ j t : E)) ∪ (range (fun t => (c₂ j t : E)) ∪ range fun t => (δ j t : E))
  have hScomp : ∀ j, IsCompact (S j) := fun j =>
    (isCompact_range (continuous_subtype_val.comp (c₁ j).continuous)).union
      ((isCompact_range (continuous_subtype_val.comp (c₂ j).continuous)).union
        (isCompact_range (continuous_subtype_val.comp (δ j).continuous)))
  have hSQ : ∀ j, S j ⊆ Q := fun j => by
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact Subtype.coe_prop _
  have hSc : ∀ j, ∀ i, (a i)⁻¹ • e i 0 ∉ S j := fun j i => by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩)
    · exact hoff _ i _ ((hc₁ j t).symm.trans ht)
    · exact hoff _ i _ ((hc₂ j t).symm.trans ht)
    · exact hδ j i t ht
  -- the open discs about the centres
  set R' : Set E := R ∪ ⋃ j, S j
  have hR'c : IsCompact R' := hR.union (isCompact_iUnion hScomp)
  have hR'0 : ∀ i, (a i)⁻¹ • e i 0 ∉ R' := fun i h => h.elim (hR' i) fun h =>
    (mem_iUnion.1 h).elim fun j hj => hSc j i hj
  obtain ⟨r, hr, hrR⟩ : ∃ r > 0, ∀ i, ∀ v : ℂ, ‖v‖ < r → (a i)⁻¹ • e i (0, v) ∉ R' := by
    have h : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ), (a i)⁻¹ • e i (0, v) ∉ R' := fun i =>
      (((continuous_const_smul _).comp ((hec i).comp
        (continuous_const.prodMk continuous_id))).continuousAt.preimage_mem_nhds
        (hR'c.isClosed.isOpen_compl.mem_nhds (hR'0 i)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h)
    exact ⟨r, hr, fun i v hv => hball (by simpa using hv) i⟩
  set U : Set E := ⋃ i, (a i)⁻¹ • (e i '' (univ ×ˢ Metric.ball 0 r))
  have hU : IsOpen U := isOpen_iUnion fun i =>
    ((hne i).isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).smul _
  set Q₀ := Q \ U
  have hQ₀ : IsCompact Q₀ := hQ.inter_right hU.isClosed_compl
  have hRQ : ∀ q ∈ R', q ∈ Q → q ∈ Q₀ := fun q hq hqQ => ⟨hqQ, fun hmem' => by
    obtain ⟨i, _, ⟨v, ⟨-, hv⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hmem'
    have h0 : v.1 = 0 := (hmem i v).1 (mem_smul_set_iff_inv_smul_mem.2 hqQ)
    refine hrR i v.2 (by simpa using hv) ?_
    rwa [show ((0 : ℂ), v.2) = v from Prod.ext h0.symm rfl]⟩
  -- the neighbourhood
  set D : κ → Set E := fun i => (fun z => e i (z, 0)) '' Metric.closedBall 0 1
  set L := Q₀ ∪ ⋃ i, D i
  have hLc : IsCompact L := hQ₀.union (isCompact_iUnion fun i =>
    (isCompact_closedBall 0 1).image ((hec i).comp (by fun_prop)))
  have hD0 : ∀ i, ∀ x : G, x ≠ 1 → ∀ q ∈ Q₀, ∀ z, x • q ≠ e i (z, 0) := fun i x hx q hq z he' => by
    by_cases hxa : x = a i
    · subst hxa
      have hz : z = 0 := (hmem i (z, 0)).1 ⟨q, hq.1, he'⟩
      subst hz
      exact hq.2 (mem_iUnion.2 ⟨i, _, ⟨0, ⟨mem_univ _, Metric.mem_ball_self hr⟩, rfl⟩,
        inv_smul_eq_iff.2 he'.symm⟩)
    · exact disjoint_left.1 (hother i x hx hxa) (mem_range_self _) ⟨q, hq.1, he'⟩
  have hLd : ∀ x : G, x ≠ 1 → Disjoint L (x • L) := fun x hx => by
    refine disjoint_left.2 fun l hl ⟨l', hl', he'⟩ => ?_
    simp only at he'
    rcases hl with hl | hl <;> rcases hl' with hl' | hl'
    · exact disjoint_left.1 (hQd x hx) hl.1 ⟨l', hl'.1, he'⟩
    · obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 hl'
      exact hD0 i x⁻¹ (inv_ne_one.2 hx) l hl z (by rw [← he', inv_smul_smul])
    · obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 hl
      exact hD0 i x hx l' hl' z he'
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hl
      obtain ⟨k, z', hz', rfl⟩ := mem_iUnion.1 hl'
      exact hsep x hx i k z z' (by simpa using hz) (by simpa using hz') he'.symm
  have : Fintype κ := Fintype.ofFinite κ
  set F : Finset G := insert 1 (Finset.univ.image a)
  have hFa : ∀ i, a i ∈ F := fun i => by simp [F]
  have hLQ : ∀ x ∉ F, Disjoint L (x • Q) := fun x hx => by
    have hx1 : x ≠ 1 := fun h => hx (by simp [F, h])
    refine disjoint_union_left.2 ⟨(hQd x hx1).mono_left sdiff_subset,
      disjoint_iUnion_left.2 fun i => (hother i x hx1 fun h => hx (h ▸ hFa i)).mono_left ?_⟩
    rintro _ ⟨z, -, rfl⟩
    exact mem_range_self _
  have hLi : L ⊆ J.interior E ∩ p ⁻¹' W₀ :=
    union_subset (sdiff_subset.trans fun q hq => ⟨hQi hq, hQW hq⟩) (iUnion_subset fun i => by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hei _ _, heW i z (by simpa using hz)⟩)
  have hLY : ∀ x ∉ ({1} : Finset G), Disjoint L (x • Y) := fun x hx => by
    refine disjoint_union_left.2 ⟨(hQY x (by simpa using hx)).mono_left sdiff_subset,
      disjoint_iUnion_left.2 fun i => (heY i x).mono_left ?_⟩
    rintro _ ⟨z, -, rfl⟩
    exact mem_range_self _
  obtain ⟨NY, hNY, hLNY, -, -, hNYd⟩ :=
    exists_nhd_disjoint_translates hp hY hYd hLc hLd {1} hLY isOpen_univ (subset_univ _)
  obtain ⟨N, hN, hLN, hNi', hNd, hNQ⟩ := exists_nhd_disjoint_translates hp hQ hQd hLc hLd F hLQ
    (((J.isOpen_interior (n := ∞) (by simp)).inter
      (hW₀.preimage hp.isCoveringMap.continuous)).inter hNY) (subset_inter hLi hLNY)
  have hNi : N ⊆ J.interior E ∩ p ⁻¹' W₀ := hNi'.trans inter_subset_left
  have hNoY : ∀ x : G, x ≠ 1 → ∀ q ∈ N, q ∉ x • Y := fun x hx q hq =>
    disjoint_left.1 (hNYd x (by simpa using hx)) (hNi' hq).2
  have hN1 : ∀ x : G, ∀ n ∈ N, x • n ∈ N → x = 1 := fun x n hn hx => by
    by_contra h
    exact disjoint_left.1 (hNd x h) hx ⟨n, hn, rfl⟩
  -- the levels
  obtain ⟨η, hη, hηN⟩ : ∃ η > 0, ∀ i, ∀ z v : ℂ, ‖z‖ ≤ 1 → ‖v‖ ≤ η → e i (z, v) ∈ N := by
    have h : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ), ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e i (z, v) ∈ N := fun i =>
      (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz =>
        ((hec i).comp (continuous_snd.prodMk continuous_fst)).continuousAt.preimage_mem_nhds
          (hN.mem_nhds (hLN (Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩))))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h)
    exact ⟨η / 2, by linarith, fun i z v hz hv =>
      hball (show dist v 0 < η by rw [dist_zero_right]; linarith) i z (by simpa using hz)⟩
  have : Fintype τ := Fintype.ofFinite τ
  set n := Fintype.card (τ × Bool)
  set gap := η / (n + 1)
  have hgap : 0 < gap := by positivity
  let num : τ × Bool ≃ Fin n := Fintype.equivFin _
  set lev : τ × Bool → ℂ := fun m => ((gap * ((num m : ℕ) + 1) : ℝ) : ℂ) with hlev
  have hlevn : ∀ m, gap ≤ ‖lev m‖ ∧ ‖lev m‖ ≤ η - gap := fun m => by
    rw [hlev, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ((num m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (num m).2
    have h2 : gap * (n + 1) = η := div_mul_cancel₀ η (by positivity)
    constructor <;> nlinarith [(num m : ℕ).cast_nonneg (α := ℝ)]
  have hlevd : ∀ m m', m ≠ m' → gap ≤ ‖lev m - lev m'‖ := fun m m' hm => by
    rw [hlev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos hgap]
    refine le_mul_of_one_le_right hgap.le ?_
    have hne : (num m : ℕ) ≠ num m' := fun h => hm (num.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : ((num m : ℕ) : ℝ) + 1 ≤ (num m' : ℕ) := by exact_mod_cast h
      linarith
    · refine le_trans ?_ (le_abs_self _)
      have : ((num m' : ℕ) : ℝ) + 1 ≤ (num m : ℕ) := by exact_mod_cast h
      linarith
  let im : τ × Bool → κ := fun m => bif m.2 then i₂ m.1 else i₁ m.1
  set cyl : κ → Set E := fun i =>
    (fun q : I × Icc (0 : ℝ) η =>
      e i (Complex.exp (2 * π * (q.1 : ℝ) * Complex.I), ((q.2 : ℝ) : ℂ)))
      '' univ
  set lid : τ × Bool → Set E := fun m =>
    (fun z => e (im m) (z, lev m)) '' Metric.closedBall 0 1
  have hcylc : ∀ i, IsCompact (cyl i) := fun i =>
    isCompact_univ.image ((hec i).comp (by fun_prop))
  have hlidc : ∀ m, IsCompact (lid m) := fun m =>
    (isCompact_closedBall 0 1).image ((hec _).comp (by fun_prop))
  set W : τ → Set E := fun j => connectedComponentIn N (b₁ j)
  have hSN : ∀ j, S j ⊆ N := fun j q hq =>
    hLN (Or.inl (hRQ q (Or.inr (mem_iUnion.2 ⟨j, hq⟩)) (hSQ j hq)))
  have hb₁S : ∀ j, (b₁ j : E) ∈ S j := fun j => Or.inl ⟨0, by simp⟩
  have hWo : ∀ j, IsOpen (W j) := fun j => hN.connectedComponentIn
  have hWN : ∀ j, W j ⊆ N := fun j => connectedComponentIn_subset _ _
  have hWi : ∀ j, ∀ q ∈ W j, J.IsInteriorPoint q := fun j q hq => (hNi (hWN j hq)).1
  have hWb : ∀ j, (b₁ j : E) ∈ W j := fun j => mem_connectedComponentIn (hSN j (hb₁S j))
  have hWc : ∀ j, IsPathConnected (W j) := fun j =>
    (hWo j).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (hSN j (hb₁S j)))
  have hSW : ∀ j, S j ⊆ W j := fun j => by
    refine IsPreconnected.subset_connectedComponentIn ?_ (hb₁S j) (hSN j)
    have e₁ : (fun t => (c₁ j t : E)) 0 = b₁ j := by simp
    have e₂ : (fun t => (c₂ j t : E)) 0 = b₂ j := by simp
    have e₃ : (fun t => (δ j t : E)) 0 = b₂ j := by simp
    show IsPreconnected (range (fun t => (c₁ j t : E)) ∪
      (range (fun t => (c₂ j t : E)) ∪ range fun t => (δ j t : E)))
    exact IsPreconnected.union (b₁ j : E) (mem_range.2 ⟨0, e₁⟩)
      (Or.inr (mem_range.2 ⟨1, by simp⟩))
      (isPreconnected_range (by fun_prop))
      (IsPreconnected.union (b₂ j : E) (mem_range.2 ⟨0, e₂⟩) (mem_range.2 ⟨0, e₃⟩)
        (isPreconnected_range (by fun_prop)) (isPreconnected_range (by fun_prop)))
  have hsolid : ∀ m, ∀ z v : ℂ, ‖z‖ ≤ 1 → ‖v‖ ≤ η → e (im m) (z, v) ∈ W m.1 := fun m z v hz hv => by
    set P := (e (im m)) '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 η)
    have hPc : IsPreconnected P := ((convex_closedBall 0 1).prod
      (convex_closedBall 0 η)).isPreconnected.image _ (hec _).continuousOn
    have hPN : P ⊆ N := by
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact hηN _ _ _ (by simpa using hq1) (by simpa using hq2)
    obtain ⟨c, hcW, hc⟩ : ∃ c ∈ W m.1, c ∈ P := by
      rcases m with ⟨j, _ | _⟩
      · exact ⟨_, hWb j, _, ⟨by simp, by simp [hη.le]⟩, (hb₁ j).symm⟩
      · exact ⟨_, hSW j (Or.inr (Or.inl ⟨0, rfl⟩)), _, ⟨by simp, by simp [hη.le]⟩,
          (hc₂ j 0).symm⟩
    show _ ∈ connectedComponentIn N (b₁ m.1 : E)
    rw [connectedComponentIn_eq hcW]
    exact hPc.subset_connectedComponentIn hc hPN
      ⟨(z, v), ⟨by simpa using hz, by simpa using hv⟩, rfl⟩
  -- the loops to be killed
  have hCW : ∀ {h : E → E}, IsColourPosition Q N F h → ∀ j, S j ⊆ W j \ colouredPart Q F h := by
    refine fun {h} hh j q hq => ⟨hSW j hq, fun hmem' => ?_⟩
    obtain ⟨x, -, hx, q', hq', he'⟩ := mem_colouredPart.1 hmem'
    exact hx (hh.eq_one x q (hSQ j hq) q' hq' (by rw [he', hh.eqOn ⟨hSQ j hq, hSN j hq⟩]; rfl))
  let x₁ : ∀ j, S j := fun j => ⟨b₁ j, hb₁S j⟩
  let x₂ : ∀ j, S j := fun j => ⟨b₂ j, Or.inr (Or.inl ⟨0, by simp⟩)⟩
  let cS₁ : ∀ j, Path (x₁ j) (x₁ j) := fun j =>
    ⟨⟨fun t => ⟨c₁ j t, Or.inl ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp (c₁ j).continuous).subtype_mk _⟩,
      Subtype.ext (by simp [x₁]), Subtype.ext (by simp [x₁])⟩
  let cS₂ : ∀ j, Path (x₂ j) (x₂ j) := fun j =>
    ⟨⟨fun t => ⟨c₂ j t, Or.inr (Or.inl ⟨t, rfl⟩)⟩,
      (continuous_subtype_val.comp (c₂ j).continuous).subtype_mk _⟩,
      Subtype.ext (by simp [x₂]), Subtype.ext (by simp [x₂])⟩
  let δS : ∀ j, Path (x₂ j) (x₁ j) := fun j =>
    ⟨⟨fun t => ⟨δ j t, Or.inr (Or.inr ⟨t, rfl⟩)⟩,
      (continuous_subtype_val.comp (δ j).continuous).subtype_mk _⟩,
      Subtype.ext (by simp [x₂]), Subtype.ext (by simp [x₁])⟩
  let A₁ : ∀ j, FundamentalGroup (S j) (x₁ j) := fun j =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cS₁ j))
  let A₂ : ∀ j, FundamentalGroup (S j) (x₁ j) := fun j =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath (δS j)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cS₂ j)))
  choose ℓ hℓ using fun j =>
    Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath ⁅A₁ j, A₂ j⁆)
  choose eℓ heℓ hℓe using fun j =>
    exists_forall_eq_apply_circle ((ℓ j).map continuous_subtype_val)
  have heℓS : ∀ j, range (eℓ j) ⊆ S j := fun j => (heℓ j).trans (by
    rintro _ ⟨t, rfl⟩
    exact (ℓ j t).2)
  -- finitely many moves
  let Free : (E → E) → τ → Prop := fun h j =>
    ∀ x₀ : ↥(W j \ colouredPart Q F h), ∀ g ∈ meridianClasses _ x₀ (eℓ j), g = 1
  let Clear : (E → E) → τ × Bool → Prop := fun h m => ∃ ε > 0, ∀ x : G, x ≠ 1 → ∀ z v : ℂ,
    ‖z‖ ≤ 1 → ‖v - lev m‖ < ε → (e (im m) (z, v) ∈ x • (h '' Q) ↔ x = a (im m) ∧ z = 0)
  suffices H : ∀ s : Finset τ, ∃ h, IsColourPosition Q N F h ∧
      (∀ q ∈ Q, p (h q) ∈ W₀ ∩ p '' J.interior E ∧ ∀ x : G, x ≠ 1 → h q ∉ x • Y) ∧
      (∀ i, Disjoint (cyl i) (colouredPart Q F h)) ∧ (∀ m, m.1 ∉ s → Clear h m) ∧
      (∀ j, IsPathConnected (W j \ colouredPart Q F h)) ∧ ∀ j ∈ s, Free h j by
    obtain ⟨h, hh, hint, -, -, -, hfree⟩ := H Finset.univ
    have hhom : ∀ j, ∃ K : Set E, IsCompact K ∧ K ⊆ W j \ colouredPart Q F h ∧
        ∃ hSK : S j ⊆ K, FundamentalGroup.map (ContinuousMap.inclusion hSK) (x₁ j)
          ⁅A₁ j, A₂ j⁆ = 1 := by
      intro j
      set ι' : C(S j, ↥(W j \ colouredPart Q F h)) := ContinuousMap.inclusion (hCW hh j)
      have h1 : FundamentalGroup.map ι' (x₁ j) ⁅A₁ j, A₂ j⁆ = 1 :=
        hfree j (Finset.mem_univ _) _ _ ⟨_, (ℓ j).map ι'.continuous, Path.refl _,
          fun t => hℓe j t, by
            rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl,
              show ⁅A₁ j, A₂ j⁆ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ j)) from
                (congrArg FundamentalGroup.fromPath (hℓ j)).symm]
            rfl⟩
      rw [show ⁅A₁ j, A₂ j⁆ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ j)) from
        (congrArg FundamentalGroup.fromPath (hℓ j)).symm] at h1 ⊢
      obtain ⟨Φ⟩ : ((ℓ j).map ι'.continuous).Homotopic (Path.refl _) :=
        Path.Homotopic.Quotient.eq.1 h1
      refine ⟨S j ∪ range (fun q => (Φ q : E)), (hScomp j).union
        (isCompact_range (continuous_subtype_val.comp Φ.continuous)),
        union_subset (hCW hh j) (by rintro _ ⟨q, rfl⟩; exact (Φ q).2), subset_union_left, ?_⟩
      refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
      exact
        { toFun := fun q => ⟨Φ q, Or.inr ⟨q, rfl⟩⟩
          continuous_toFun := (continuous_subtype_val.comp Φ.continuous).subtype_mk _
          map_zero_left := fun t => Subtype.ext <| by
            have h0 := congrArg Subtype.val (Φ.apply_zero t)
            exact h0
          map_one_left := fun t => Subtype.ext <| by
            have h0 := congrArg Subtype.val (Φ.apply_one t)
            exact h0
          prop' := fun s t ht => Subtype.ext <| by
            have h0 := congrArg Subtype.val (Φ.prop' s t ht)
            exact h0 }
    choose K hKc hKW hSK hK1 using hhom
    set K' := h '' Q ∪ ⋃ j, K j
    have hKN : ⋃ j, K j ⊆ N := iUnion_subset fun j => (hKW j).trans (sdiff_subset.trans (hWN j))
    let hC : C(Q, K') := ⟨fun q => ⟨h q, Or.inl ⟨q, q.2, rfl⟩⟩,
      (continuousOn_iff_continuous_domRestrict.1 hh.continuousOn).subtype_mk _⟩
    have hfix : ∀ q ∈ R', q ∈ Q → h q = q := fun q hq hqQ =>
      hh.eqOn ⟨hqQ, hLN (Or.inl (hRQ q hq hqQ))⟩
    have hHQ : ∀ x : G, x ≠ 1 → ∀ q ∈ Q, x • h q ∉ ⋃ j, K j := fun x hx q hq hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact (hKW j hj).2 (mem_colouredPart.2
        ⟨x, hh.mem_finset x q hq (hKN hm), hx, q, hq, rfl⟩)
    refine ⟨K', hC, (hQ.image_of_continuousOn hh.continuousOn).union (isCompact_iUnion hKc),
      fun x hx => ?_, fun x hx => disjoint_left.2 ?_, ?_, fun q hq => hfix q (Or.inl hq) q.2,
      fun j => ?_⟩
    · refine disjoint_left.2 fun k hk ⟨k', hk', he'⟩ => ?_
      simp only at he'
      rcases hk with ⟨q, hq, rfl⟩ | hk <;> rcases hk' with ⟨q', hq', rfl⟩ | hk'
      · exact hx (hh.eq_one x q hq q' hq' he'.symm)
      · exact hHQ x⁻¹ (inv_ne_one.2 hx) q hq (by rwa [← he', inv_smul_smul])
      · exact hHQ x hx q' hq' (by rwa [he'])
      · exact hx (hN1 x k' (hKN hk') (he' ▸ hKN hk))
    · rintro _ (⟨q, hq, rfl⟩ | hk)
      exacts [(hint q hq).2 x hx, hNoY x hx _ (hKN hk)]
    · rw [image_union]
      refine union_subset (by rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (hint q hq).1) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(hNi (hKN hq)).2, mem_image_of_mem p (hNi (hKN hq)).1⟩
    · have hSK' : S j ⊆ K' := fun q hq => Or.inr (mem_iUnion.2 ⟨j, hSK j hq⟩)
      have h1 : FundamentalGroup.map (ContinuousMap.inclusion hSK') (x₁ j) ⁅A₁ j, A₂ j⁆ = 1 := by
        refine (map_inclusion_inclusion (hSK j)
          (fun q hq => Or.inr (mem_iUnion.2 ⟨j, hq⟩) : K j ⊆ K') (x₁ j) _).trans ?_
        rw [hK1 j]
        exact map_one _
      let κ' : C(S j, Q) := ContinuousMap.inclusion (hSQ j)
      have hcomp : hC.comp κ' = ContinuousMap.inclusion hSK' := ContinuousMap.ext fun q =>
        Subtype.ext (hfix q (Or.inr (mem_iUnion.2 ⟨j, q.2⟩)) (hSQ j q.2))
      have hy : κ' (x₁ j) = b₁ j := rfl
      let γ : Path (κ' (x₁ j)) (y j) := (γ₁ j).cast hy rfl
      have hcomm : ⁅g₁ j, g₂ j⁆ = FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map κ' (x₁ j) ⁅A₁ j, A₂ j⁆) := by
        rw [map_commutatorElement, map_commutatorElement, hg₁ j, hg₂ j]
        refine congrArg₂ (fun u v => ⁅u, v⁆) ?_ ?_
        · have h₀ : ∀ (b' : Q) (hb : κ' (x₁ j) = b') (γ' : Path b' (y j)) (c : Path b' b'),
              ((cS₁ j).map κ'.continuous).cast hb.symm hb.symm = c →
              FundamentalGroup.fundamentalGroupMulEquivOfPath γ'
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
              FundamentalGroup.fundamentalGroupMulEquivOfPath (γ'.cast hb rfl)
                (FundamentalGroup.map κ' (x₁ j) (A₁ j)) := by
            rintro _ rfl γ' c rfl
            rfl
          exact h₀ _ hy _ _ (Path.ext (funext fun t => Subtype.ext rfl))
        · have hx₂' : κ' (x₂ j) = b₂ j := rfl
          rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
            ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
          have h₀ : ∀ (b' : Q) (hb : κ' (x₂ j) = b') (ν : Path b' (y j)) (c : Path b' b')
              (ν' : Path (κ' (x₂ j)) (y j)),
              ((cS₂ j).map κ'.continuous).cast hb.symm hb.symm = c →
              (ν.cast hb rfl).Homotopic ν' →
              FundamentalGroup.fundamentalGroupMulEquivOfPath ν
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
              FundamentalGroup.fundamentalGroupMulEquivOfPath ν'
                (FundamentalGroup.map κ' (x₂ j)
                  (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cS₂ j)))) := by
            rintro _ rfl ν c ν' rfl hν
            rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hν]
            rfl
          refine h₀ _ hx₂' _ _ _ (Path.ext (funext fun t => Subtype.ext rfl)) ?_
          have e₁ : Path.Homotopic.Quotient.mk (γ₂ j) =
              Path.Homotopic.Quotient.mk ((δ j).trans (γ₁ j)) := by
            rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.2 (hδh j),
              Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
              Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
              Path.Homotopic.Quotient.trans_refl]
          have e₂ : ((δ j).trans (γ₁ j)).cast hx₂' rfl =
              ((δS j).map κ'.continuous).trans γ := by
            ext t
            simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, comp_apply]
            split_ifs
            · rfl
            · rfl
          exact e₂ ▸ (Path.Homotopic.Quotient.eq.1 e₁).pathCast hx₂' rfl
      rw [hcomm, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      have h2 : FundamentalGroup.map hC _ (FundamentalGroup.map κ' (x₁ j) ⁅A₁ j, A₂ j⁆) = 1 := by
        rw [← FundamentalGroup.map_comp_apply]
        have aux : ∀ φ φ' : C(S j, K'), φ = φ' →
            FundamentalGroup.map φ' (x₁ j) ⁅A₁ j, A₂ j⁆ = 1 →
            FundamentalGroup.map φ (x₁ j) ⁅A₁ j, A₂ j⁆ = 1 := by
          rintro φ _ rfl
          exact id
        exact aux _ _ hcomp h1
      rw [h2, map_one]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, IsColourPosition.id hQd hNQ, fun q hq => ⟨⟨hQW hq, mem_image_of_mem p (hQi hq)⟩,
      fun x hx => disjoint_left.1 (hQY x hx) hq⟩,
      fun i => disjoint_left.2 ?_, fun m _ => ⟨1, one_pos, fun x hx z v _ _ => ?_⟩,
      fun j => ?_, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    · rintro _ ⟨q, -, rfl⟩ hm
      obtain ⟨x, -, hx, q', hq', he'⟩ := mem_colouredPart.1 hm
      by_cases hxa : x = a i
      · subst hxa
        exact Complex.exp_ne_zero _ ((hmem i _).1 ⟨q', hq', he'⟩)
      · exact disjoint_left.1 (hother i x hx hxa) (mem_range_self _) ⟨q', hq', he'⟩
    · rw [image_id]
      refine ⟨fun hm => ?_, fun ⟨hxa, hz⟩ => hxa ▸ (hmem _ _).2 hz⟩
      obtain rfl : x = a (im m) := by
        by_contra hxa
        exact disjoint_left.1 (hother _ x hx hxa) (mem_range_self _) hm
      exact ⟨rfl, (hmem _ _).1 hm⟩
    · refine isPathConnected_diff_surfaces hdim hO hu
        (isCompact_colouredPart hQ continuousOn_id).isClosed ?_ (hWo j) (hWi j) (hWc j)
      intro q hq
      obtain ⟨x, hxF, hx, q', hq', rfl⟩ := mem_colouredPart.1 hq
      obtain ⟨i, rfl⟩ : ∃ i, a i = x := by simpa [F, hx] using hxF
      exact hcov (Or.inr (mem_iUnion.2 ⟨i, q', hq', rfl⟩))
  | @insert j s hjs ih =>
    obtain ⟨h, hh, hint, hcl, hclear, hconn, hfree⟩ := ih
    -- the two charts
    obtain ⟨ρ, hρ, hρgap, hρ1, hρc⟩ : ∃ ρ > 0, 3 * ρ ≤ gap ∧ ρ ≤ 1 / 2 ∧ ∀ k : Bool, ∀ x : G,
        x ≠ 1 → ∀ z v : ℂ, ‖z‖ ≤ 1 → ‖v - lev (j, k)‖ < ρ →
          (e (im (j, k)) (z, v) ∈ x • (h '' Q) ↔ x = a (im (j, k)) ∧ z = 0) := by
      obtain ⟨ε, hε, hεc⟩ := hclear (j, false) hjs
      obtain ⟨ε', hε', hεc'⟩ := hclear (j, true) hjs
      refine ⟨min (min ε ε') (min (gap / 3) (1 / 2)), by positivity, ?_, ?_, ?_⟩
      · linarith [(min_le_right (min ε ε') (min (gap / 3) (1 / 2))).trans (min_le_left _ _)]
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · rintro (_ | _) x hx z v hz hv
        · exact hεc x hx z v hz (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hεc' x hx z v hz (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    set f : Bool → ℂ × ℂ → E := fun k => e (im (j, k)) ∘ SimplyConnectedFour.squeeze ρ (lev (j, k))
    have hsq : ∀ (k : Bool) (q : ℂ × ℂ), ‖(squeeze ρ (lev (j, k)) q).1‖ < ρ ∧
        ‖(squeeze ρ (lev (j, k)) q).2 - lev (j, k)‖ < ρ := fun k q => by
      have := squeeze_mem hρ (lev (j, k)) q
      exact ⟨by simpa using this.1, by simpa [dist_eq_norm] using this.2⟩
    have hlev' : ∀ (k : Bool) (v : ℂ), ‖v - lev (j, k)‖ < ρ → ‖v‖ ≤ η ∧ v ≠ 0 := fun k v hv => by
      obtain ⟨h1, h2⟩ := hlevn (j, k)
      have h3 := norm_sub_norm_le v (lev (j, k))
      exact ⟨by linarith, fun hv0 => by rw [hv0, zero_sub, norm_neg] at hv; linarith⟩
    set T : Set E := Q ∪ Y ∪ ((⋃ i, cyl i) ∪ ⋃ m ∈ {m : τ × Bool | m.1 ∉ insert j s}, lid m)
    have hT : IsClosed T := ((hQ.union hY).union ((isCompact_iUnion hcylc).union
      ((Set.toFinite _).isCompact_biUnion fun m _ => hlidc m))).isClosed
    have hfW : ∀ k, range (f k) ⊆ W j \ T := fun k => by
      rintro _ ⟨q, rfl⟩
      obtain ⟨hq1, hq2⟩ := hsq k q
      obtain ⟨hvη, hv0⟩ := hlev' k _ hq2
      refine ⟨hsolid (j, k) _ _ (hq1.le.trans (hρ1.trans (by norm_num))) hvη, ?_⟩
      rintro ((hm | hm) | hm | hm)
      · exact hv0 (hown _ _ hm)
      · exact disjoint_left.1 (heY (im (j, k)) 1) (mem_range_self _) (by rwa [one_smul])
      · obtain ⟨i, q', -, he'⟩ := mem_iUnion.1 hm
        obtain rfl : i = im (j, k) := by
          by_contra hne'
          exact disjoint_left.1 (hdisj _ _ hne') ⟨_, he'⟩ (mem_range_self _)
        rw [← congrArg Prod.fst (hinj _ he'), hnorm] at hq1
        linarith
      · obtain ⟨m, hm, z, -, he'⟩ := mem_iUnion₂.1 hm
        have hi : im m = im (j, k) := by
          by_contra hne'
          exact disjoint_left.1 (hdisj _ _ hne') ⟨_, he'⟩ (mem_range_self _)
        simp only [hi] at he'
        have h1 := hlevd m (j, k) fun h => hm (by simp [h])
        rw [← congrArg Prod.snd (hinj _ he')] at hq2
        linarith
    have hfm : ∀ k q, ∀ x : G, x ≠ 1 → (f k q ∈ x • (h '' Q) ↔ x = a (i₁ j) ∧ q.1 = 0) :=
      fun k q x hx => by
        rw [← squeeze_fst_eq_zero_iff ρ (lev (j, k)) q,
          show a (i₁ j) = a (im (j, k)) by cases k <;> simp [im, hcol]]
        exact hρc k x hx _ _ ((hsq k q).1.le.trans (hρ1.trans (by norm_num))) (hsq k q).2
    have hf : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ (f k) := fun k q =>
      IsLocalDiffeomorphAt.comp J E (isLocalDiffeomorph_squeeze hρ _ q) (he _ _)
    have hfo : ∀ k, IsOpenEmbedding (f k) := fun k =>
      (hf k).isLocalHomeomorph.isOpenEmbedding_of_injective
        ((hinj _).comp (squeeze_injective _ _))
    have hfd : Disjoint (range (f false)) (range (f true)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', he'⟩
      have hi : im (j, true) = im (j, false) := by
        by_contra hne'
        exact disjoint_left.1 (hdisj _ _ hne') ⟨_, he'⟩ (mem_range_self _)
      simp only [f, comp_apply, hi] at he'
      have h1 := hlevd (j, true) (j, false) (by simp)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (lev (j, true))
        (squeeze ρ (lev (j, false)) q).2 (lev (j, false))
      rw [norm_sub_rev (lev (j, true)) (squeeze ρ (lev (j, false)) q).2] at h2
      have h3 := (hsq true q').2
      rw [congrArg Prod.snd (hinj _ he')] at h3
      linarith [(hsq false q).2]
    -- the classes
    set C := W j \ colouredPart Q F h
    set ι' : C(S j, C) := ContinuousMap.inclusion (hCW hh j)
    have hclass : ∀ (k : Bool) (x₀ : C),
        meridianClasses C x₀ (e (im (j, k))) ⊆ meridianClasses C x₀ (f k) := by
      intro k x₀
      have hη' : ∀ s : I, ‖(((s : ℝ) : ℂ)) * lev (j, k)‖ ≤ η := fun s => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
        nlinarith [(hlevn (j, k)).2, s.2.2, norm_nonneg (lev (j, k))]
      refine Subset.trans (meridianClasses_subset_of_square x₀
        (e' := fun q => e (im (j, k)) (q.1, lev (j, k))) ⟨fun q => e (im (j, k))
          (Complex.exp (2 * π * (q.2 : ℝ) * Complex.I), ((q.1 : ℝ) : ℂ) * lev (j, k)),
          (hec _).comp (by fun_prop)⟩ (fun q => ⟨hsolid (j, k) _ _ (hnorm _).le (hη' _), ?_⟩)
        (fun t => by simp) (fun t => by simp) fun s => by simp [Complex.exp_two_pi_mul_I]) ?_
      · refine disjoint_left.1 (hcl (im (j, k))) ⟨(q.2, ⟨(q.1 : ℝ) * (gap * ((num (j, k) : ℕ) + 1)),
          mul_nonneg q.1.2.1 (by positivity), ?_⟩), mem_univ _, by simp [hlev]⟩
        have := hη' q.1
        rwa [hlev, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg q.1.2.1 (by positivity))] at this
      · have hr' : ρ / √2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact le_trans (hρ1.trans (by norm_num)) (Real.one_le_sqrt.2 (by norm_num : (1 : ℝ) ≤ 2))
        refine meridianClasses_subset_of_square x₀ ⟨fun q => e (im (j, k))
          (((1 - (q.1 : ℝ) + q.1 * (ρ / √2) : ℝ) : ℂ) *
            Complex.exp (2 * π * (q.2 : ℝ) * Complex.I), lev (j, k)), (hec _).comp (by fun_prop)⟩
          (fun q => ?_) (fun t => by simp) (fun t => ?_) fun s => by
            simp [Complex.exp_two_pi_mul_I]
        · have hpos : 0 < 1 - (q.1 : ℝ) + q.1 * (ρ / √2) := by
            rcases q.1.2.2.lt_or_eq with h' | h'
            · nlinarith [q.1.2.1, show 0 ≤ ρ / √2 by positivity]
            · rw [h']
              linarith [show 0 < ρ / √2 by positivity]
          have hle : ‖((1 - (q.1 : ℝ) + q.1 * (ρ / √2) : ℝ) : ℂ) *
              Complex.exp (2 * π * (q.2 : ℝ) * Complex.I)‖ ≤ 1 := by
            rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
            nlinarith [q.1.2.1]
          have hlk := hlevn (j, k)
          refine ⟨hsolid (j, k) _ _ hle (by linarith [hlk.2]), fun hm => ?_⟩
          obtain ⟨x, -, hx, q', hq', he'⟩ := mem_colouredPart.1 hm
          have h0 := ((hρc k x hx _ _ hle (by simpa using hρ)).1 ⟨_, ⟨q', hq', rfl⟩, he'⟩).2
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _) h0
        · simp [f, squeeze_circle hρ]
    have hA₁ : FundamentalGroup.map ι' (x₁ j) (A₁ j) ∈ meridianClasses C (ι' (x₁ j)) (f false) :=
      hclass false _ ⟨_, (cS₁ j).map ι'.continuous, Path.refl _,
        fun t => Eq.trans rfl (hc₁ j t), by
          rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
          rfl⟩
    have hA₂ : FundamentalGroup.map ι' (x₁ j) (A₂ j) ∈ meridianClasses C (ι' (x₁ j)) (f true) :=
      hclass true _ ⟨_, (cS₂ j).map ι'.continuous, (δS j).map ι'.continuous,
        fun t => Eq.trans rfl (hc₂ j t),
        FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι' (δS j) _⟩
    have hTu : T ⊆ ⋃ i, Sum.elim u (Sum.elim
        (fun i v => e i (Complex.exp (2 * π * (v.re : ℝ) * Complex.I), (v.im : ℂ)))
        (fun m z => e (im m) (z, lev m))) i ''
          Sum.elim O (fun _ : κ ⊕ τ × Bool => univ) i := by
      rintro q (hq | hq | hq)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (Or.inl hq))
        exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
      · obtain ⟨i, q', -, rfl⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨Sum.inr (Sum.inl i), ⟨(q'.1 : ℝ), (q'.2 : ℝ)⟩, mem_univ _, rfl⟩
      · obtain ⟨m, -, z, -, rfl⟩ := mem_iUnion₂.1 hq
        exact mem_iUnion.2 ⟨Sum.inr (Sum.inr m), z, mem_univ _, rfl⟩
    have hu' : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (Sum.elim u (Sum.elim
        (fun i v => e i (Complex.exp (2 * π * (v.re : ℝ) * Complex.I), (v.im : ℂ)))
        (fun m z => e (im m) (z, lev m))) i) (Sum.elim O (fun _ : κ ⊕ τ × Bool => univ) i) := by
      rintro (i | i | m)
      · exact hu i
      · exact ((he i).contMDiff.comp (ContDiff.contMDiff
          (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff)).mul
            contDiff_const).cexp.prodMk
              (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)))).contMDiffOn
      · exact ((he (im m)).contMDiff.comp (ContDiff.contMDiff (by fun_prop))).contMDiffOn
    obtain ⟨h', K, hh', hKc, hKW, hKT, hsame, hmoved, hC', x, φ, hcomm, hnat⟩ :=
      hh.exists_commute hdim hQ hN1 (ha (i₁ j)) (hFa (i₁ j)) (hWo j) (hWN j) (hWi j) (hconn j) hT
        (fun q hq => Or.inl (Or.inl hq.1)) (by rintro (i | _); exacts [hO i, isOpen_univ]) hu' hTu
        (hfo false) (hf false) (hfW false) (hfm false) (hfo true) (hf true) (hfW true) (hfm true)
        hfd (ι' (x₁ j)) hA₁ hA₂
    have hT' : ∀ {q}, q ∈ T → q ∉ K := fun {q} hq hqK => disjoint_left.1 hKT hqK hq
    have hsame' : ∀ {q}, q ∈ N → q ∉ K →
        (q ∈ colouredPart Q F h' ↔ q ∈ colouredPart Q F h) := fun {q} hqN hqK => by
      simp only [colouredPart, mem_iUnion₂, mem_ofPred_eq]
      exact exists_congr fun x => exists_congr fun _ => hsame q ⟨hqN, hqK⟩ x
    have hother' : ∀ k, W k ≠ W j → W k \ colouredPart Q F h' = W k \ colouredPart Q F h := by
      intro k hk
      have hd : Disjoint (W k) (W j) := disjoint_left.2 fun q hqk hqj => hk
        ((connectedComponentIn_eq hqk).trans (connectedComponentIn_eq hqj).symm)
      exact Set.ext fun q => and_congr_right fun hq => not_congr
        (hsame' (hWN k hq) fun hqK => disjoint_left.1 hd hq (hKW hqK))
    have hST : ∀ k, range (eℓ k) ⊆ T := fun k =>
      ((heℓS k).trans (hSQ k)).trans (subset_union_left.trans subset_union_left)
    have hstay : ∀ k, Free h k → Free h' k := by
      intro k hk x₀ g hg
      by_cases hWk : W k = W j
      · let ιk : C(S k, ↥(W k \ colouredPart Q F h)) := ContinuousMap.inclusion (hCW hh k)
        have h1 : (1 : FundamentalGroup ↥(W k \ colouredPart Q F h) (ιk (x₁ k))) ∈
            meridianClasses _ (ιk (x₁ k)) (eℓ k) := by
          have hm : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((ℓ k).map ιk.continuous)) ∈ meridianClasses _ (ιk (x₁ k)) (eℓ k) :=
            ⟨_, _, Path.refl _, fun t => hℓe k t,
              (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm⟩
          rwa [hk _ _ hm] at hm
        have key : ∀ (V : Set E), V = W j → ∀ (x₂ x₃ : ↥(V \ colouredPart Q F h)),
            (1 : FundamentalGroup _ x₂) ∈ meridianClasses _ x₂ (eℓ k) →
            ∀ (x₀ : ↥(V \ colouredPart Q F h')), ∀ g ∈ meridianClasses _ x₀ (eℓ k), g = 1 := by
          rintro V rfl x₂ x₃ h2 x₀ g hg
          obtain ⟨b, c, γ, hc, he'⟩ := h2
          have hcl1 : (1 : FundamentalGroup C (ι' (x₁ j))) ∈
              meridianClasses C (ι' (x₁ j)) (eℓ k) := by
            have := isPathConnected_iff_pathConnectedSpace.1 (hconn j)
            let ν := PathConnectedSpace.somePath x₂ (ι' (x₁ j))
            refine ⟨b, c, γ.trans ν, hc, ?_⟩
            rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← he', map_one]
          have := hnat (eℓ k) (hST k) ⟨1, hcl1, map_one φ⟩
          exact eq_one_of_mem_meridianClasses this hg
        exact key (W k) hWk _ (ιk (x₁ k)) h1 x₀ g hg
      · revert x₀ g
        rw [hother' k hWk]
        exact fun x₀ g hg => hk x₀ g hg
    refine ⟨h', hh', fun q hq => ?_, fun i => disjoint_left.2 fun q hq hm => ?_, fun m hm => ?_,
      fun k => ?_, fun k hk => ?_⟩
    · rcases hmoved q hq with e' | hm
      · rw [e']
        exact hint q hq
      refine ⟨hp.map_smul (a (i₁ j)) (e := h' q) ▸
        ⟨(hNi (hWN j (hKW hm))).2, mem_image_of_mem p (hNi (hWN j (hKW hm))).1⟩, fun x hx hxY => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hxY
      rw [← show x • y = h' q from hxy, ← mul_smul] at hm
      by_cases hbx : a (i₁ j) * x = 1
      · rw [hbx, one_smul] at hm
        exact hT' (Or.inl (Or.inr hy)) hm
      · exact hNoY _ hbx _ (hWN j (hKW hm)) ⟨y, hy, rfl⟩
    · by_cases hqN : q ∈ N
      · exact disjoint_left.1 (hcl i) hq
          ((hsame' hqN (hT' (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hq⟩))))).1 hm)
      · obtain ⟨⟨s, t⟩, -, rfl⟩ := hq
        exact hqN (hηN i _ _ (hnorm _).le (by
          rw [Complex.norm_real, Real.norm_of_nonneg t.2.1]; exact t.2.2))
    · obtain ⟨ε, hε, hεc⟩ := hclear m fun h0 => hm (Finset.mem_insert_of_mem h0)
      have hlidT : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          ∀ᶠ w in 𝓝 (z, lev m), e (im m) w ∉ K := fun z hz =>
        (hec _).continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds
          (hT' (Or.inr (Or.inr (mem_iUnion₂.2 ⟨m, hm, z, hz, rfl⟩)))))
      have hev : ∀ᶠ v in 𝓝 (lev m), ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e (im m) (z, v) ∉ K :=
        (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz =>
          (continuous_swap.tendsto (lev m, z)).eventually (hlidT z hz)
      obtain ⟨ε', hε', hK'⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨min (min ε ε') gap, by positivity, fun x hx z v hz hv => ?_⟩
      have h1 := lt_min_iff.1 hv
      have h2 := lt_min_iff.1 h1.1
      have hvη : ‖v‖ ≤ η := by linarith [norm_sub_norm_le v (lev m), (hlevn m).2, h1.2]
      rw [hsame _ ⟨hηN _ _ _ hz hvη, hK' (by simpa [dist_eq_norm] using h2.2) z
        (by simpa using hz)⟩ x]
      exact hεc x hx z v hz h2.1
    · by_cases hWk : W k = W j
      · rwa [hWk]
      · rw [hother' k hWk]
        exact hconn k
    · rcases Finset.mem_insert.1 hk with rfl | hk
      swap
      · exact hstay k (hfree k hk)
      intro x₀ g hg
      refine eq_one_of_mem_meridianClasses (hnat (eℓ k) (hST k)
        ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((ℓ k).map ι'.continuous)),
          ?_, ?_⟩) hg
      · exact ⟨_, (ℓ k).map ι'.continuous, Path.refl _, fun t => hℓe k t,
          (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm⟩
      · rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((ℓ k).map ι'.continuous)) =
          FundamentalGroup.map ι' (x₁ k) ⁅A₁ k, A₂ k⁆ by
            rw [show ⁅A₁ k, A₂ k⁆ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ k))
              from (congrArg FundamentalGroup.fromPath (hℓ k)).symm]
            rfl]
        rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact hcomm

end DiscEmbedding
