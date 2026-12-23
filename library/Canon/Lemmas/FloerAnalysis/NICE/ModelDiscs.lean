/-
The discs of an empty bigon or square for the complex structure of the symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelChart
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon
import Canon.Lemmas.HeegaardFloer.BigonDisk
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# Existence and uniqueness of the discs at the product structure

Let a disc chart of the surface map the closed disc onto the closed polygon, with two or four
points of the circle going to the corners, and let `R` be the points that the two generators have
outside it.  For the complex structure of the symmetric product there is a holomorphic Whitney
disc with these ends whose points are `R` and one or two points of the polygon, and any two discs
with these ends that avoid a dense part of the complement of the open polygon are translates of
each other.

## Main results

* `FloerAnalysis.NICE.exists_points_eq`: the points of a disc that avoids the complement.
* `FloerAnalysis.NICE.exists_bigonWhitneyDisk`, `FloerAnalysis.NICE.exists_squareWhitneyDisk`.
* `FloerAnalysis.NICE.isTranslate_of_bigon`, `FloerAnalysis.NICE.isTranslate_of_square`.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex Filter Polynomial SymmetricProductSpace
open HeegaardFloer
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Ta Tb : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}

/-- **The points of a disc at the product structure.** Let a holomorphic disc have as ends the
images in the chart of disjoint multisets of numbers of the closed disc, together with the same
points outside, and let every point off the open chart be a limit of points that it avoids.
Then each of its tuples consists of these outside points and points of the chart, and inside
the latter are points of the open chart. -/
theorem exists_points_eq (C : DiscChart S) {R : Multiset S}
    (hR : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1)
    {M₀ M₁ : Multiset ℂ} (h₀ : ∀ z ∈ M₀, z ∈ closedBall (0 : ℂ) 1)
    (h₁ : ∀ z ∈ M₁, z ∈ closedBall (0 : ℂ) 1) (hdisj : Disjoint M₀ M₁)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hm : points (diskExtension u (-I)) = M₀.map C.param + R)
    (hp : points (diskExtension u I) = M₁.map C.param + R)
    (hU : ∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints u)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, ∃ M : Multiset ℂ, Multiset.card M = Multiset.card M₀ ∧
      (∀ r ∈ M, r ∈ closedBall (0 : ℂ) 1) ∧ points (diskExtension u z) = M.map C.param + R) ∧
    (∀ j : ℕ, ContinuousOn (fun z => ((points (diskExtension u z)).map (C.coordPow j)).sum)
      (closedBall 0 1)) ∧
    ∀ j : ℕ, DifferentiableOn ℂ
      (fun z => ((points (diskExtension u z)).map (C.coordPow j)).sum) (ball 0 1) := by
  classical
  set K := C.param '' closedBall 0 1
  have hUK : C.param '' ball 0 1 ⊆ K := image_mono ball_subset_closedBall
  have hends : ∀ q, q ∈ points (diskExtension u (-I)) → q ∈ points (diskExtension u I) →
      q ∈ R := by
    intro q h h'
    rw [hm, Multiset.mem_add] at h
    rw [hp, Multiset.mem_add] at h'
    rcases h with h | h
    · rcases h' with h' | h'
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨b, hb, hab⟩ := Multiset.mem_map.1 h'
        rw [C.injOn (h₁ b hb) (h₀ a ha) hab] at hb
        exact absurd hb (Multiset.disjoint_left.1 hdisj ha)
      · exact h'
    · exact h
  have hloc := filter_points_eq hu hU C.isClosed_image hUK
  have hfilter : (points (diskExtension u (-I))).filter (fun q => q ∉ K) = R := by
    rw [hm, Multiset.filter_add, Multiset.filter_eq_nil.2 fun q hq h => ?_,
      Multiset.filter_eq_self.2 hR, zero_add]
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
    exact h ⟨a, h₀ a ha, rfl⟩
  have hmain : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ M : Multiset ℂ,
      Multiset.card M = Multiset.card M₀ ∧ (∀ r ∈ M, r ∈ closedBall (0 : ℂ) 1) ∧
      points (diskExtension u z) = M.map C.param + R := by
    intro z hz
    obtain ⟨-, hf⟩ := hloc z hz
    rw [hfilter] at hf
    set N := (points (diskExtension u z)).filter fun q => q ∈ K
    have hsplit : N + R = points (diskExtension u z) := by
      rw [← hf, Multiset.filter_add_not]
    have hback : (N.map C.coord).map C.param = N := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id N]
      refine Multiset.map_congr rfl fun q hq => ?_
      obtain ⟨a, ha, rfl⟩ := (Multiset.mem_filter.1 hq).2
      simp [C.coord_param a ha]
    refine ⟨N.map C.coord, ?_, ?_, by rw [hback, hsplit]⟩
    · have e1 := congrArg Multiset.card hsplit
      have e2 := congrArg Multiset.card hm
      rw [Multiset.card_add, card_points] at e1
      rw [Multiset.card_add, Multiset.card_map, card_points] at e2
      rw [Multiset.card_map]
      omega
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      obtain ⟨a, ha, rfl⟩ := (Multiset.mem_filter.1 hq).2
      rwa [C.coord_param a ha]
  refine ⟨hmain, fun j => C.continuousOn_sum R.toFinset.finite_toSet
    (fun q hq => hR q (Multiset.mem_toFinset.1 hq)) (fun z hz q hq => ?_) j,
    fun j z hz => (C.differentiableAt_sum hu hz (fun q hq => ?_) j).differentiableWithinAt⟩
  · exact ((hloc z hz).1 q hq).imp id fun h => Multiset.mem_toFinset.2 (hends q h.1 h.2)
  · exact (mem_or_mem_ends hu hU hz hq).imp id fun h => hR q (hends q h.1 h.2)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A disc whose values are the ends at `-i`, `i` and lie in the tori on the halves of the circle is
a Whitney disc. -/
theorem isWhitneyDisk_of_forall (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hm : ∀ h, u ⟨-I, h⟩ = x) (hp : ∀ h, u ⟨I, h⟩ = y)
    (ha : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → u z ∈ Ta)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → u z ∈ Tb) :
    IsWhitneyDisk Ta Tb x y u :=
  ⟨fun ⟨_, h⟩ e => by subst e; exact hm h, fun ⟨_, h⟩ e => by subst e; exact hp h, ha, hb⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A continuous map of a half of the circle into the union of two disjoint closed sets that sends
one point into the first sends every point there. -/
theorem mem_of_halfCircle {T : Type*} [TopologicalSpace T] {G E : Set T} (hG : IsClosed G)
    (hE : IsClosed E) (hGE : Disjoint G E) {F : ℂ → T} (hF : ContinuousOn F (closedBall 0 1))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : F (-I) ∈ G)
    (hmem : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ σ * z.re → F z ∈ G ∪ E) {z : ℂ} (hz : ‖z‖ = 1)
    (hre : 0 ≤ σ * z.re) : F z ∈ G := by
  set P : ℝ → ℂ := fun t => ((σ * Real.cos t : ℝ) : ℂ) + (Real.sin t : ℂ) * I with hPdef
  have hP : Continuous P := by fun_prop
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hPn : ∀ t, ‖P t‖ = 1 := fun t => by
    have h : normSq (P t) = 1 := by
      simp only [hPdef, normSq_add_mul_I]
      rw [mul_pow, sq σ, hσ2, one_mul, Real.cos_sq_add_sin_sq]
    rw [Complex.norm_def, h, Real.sqrt_one]
  have hPr : ∀ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ σ * (P t).re := fun t ht => by
    simp only [hPdef, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, mul_one,
      sub_self, add_zero, ← mul_assoc, hσ2, one_mul]
    exact Real.cos_nonneg_of_mem_Icc ht
  have hcont : ContinuousOn (F ∘ P) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hF.comp hP.continuousOn fun t _ => mem_closedBall_zero_iff.2 (hPn t).le
  have hpre : IsPreconnected ((F ∘ P) '' Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    isPreconnected_Icc.image _ hcont
  have hsub : (F ∘ P) '' Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ G ∪ E :=
    image_subset_iff.2 fun t ht => hmem _ (hPn t) (hPr t ht)
  have h0' : ((F ∘ P) '' Icc (-(Real.pi / 2)) (Real.pi / 2) ∩ G).Nonempty := by
    refine ⟨F (-I), ⟨-(Real.pi / 2), left_mem_Icc.2 (by linarith [Real.pi_pos]), ?_⟩, h0⟩
    simp [hPdef]
  have hG' : (F ∘ P) '' Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ G := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre G E hG hE hsub
      (by rw [hGE.inter_eq, inter_empty])).resolve_right fun h => ?_
    obtain ⟨w, hw, hwG⟩ := h0'
    exact Set.disjoint_left.1 hGE hwG (h hw)
  refine hG' ⟨Real.arcsin z.im, ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ?_⟩
  have him : |z.im| ≤ 1 := (abs_im_le_norm z).trans hz.le
  have hcos : Real.cos (Real.arcsin z.im) = σ * z.re := by
    rw [Real.cos_arcsin, ← Real.sqrt_sq hre, mul_pow, sq σ, hσ2, one_mul]
    congr 1
    have := normSq_eq_norm_sq z
    rw [hz, normSq_apply] at this
    linarith
  rw [Function.comp_apply, hPdef]
  congr 1
  simp only [hcos, Real.sin_arcsin (abs_le.1 him).1 (abs_le.1 him).2, ← mul_assoc, hσ2, one_mul]
  exact re_add_im z

/-- An arc is compact. -/
theorem isCompact_arc (a b : ℝ) : IsCompact (arc a b) :=
  isCompact_Icc.image continuous_circlePoint

/-- An arc is closed. -/
theorem isClosed_arc (a b : ℝ) : IsClosed (arc a b) := (isCompact_arc a b).isClosed

/-- The sums and products of the pairs of a point of `A` and a point of `B`. -/
def sumProd (A B : Set ℂ) : Set (ℂ × ℂ) := (fun c : ℂ × ℂ => (c.1 + c.2, c.1 * c.2)) '' A ×ˢ B

/-- The sums and products of pairs of points of two arcs form a closed set. -/
theorem isClosed_sumProd_arc (a b a' b' : ℝ) : IsClosed (sumProd (arc a b) (arc a' b')) :=
  (((isCompact_arc a b).prod (isCompact_arc a' b')).image (by fun_prop)).isClosed

/-- The roots of the monic polynomial with the coefficients of one number. -/
theorem roots_monicPolynomial_one (c : ℂ) : (monicPolynomial ![-c]).roots = {c} := by
  simp [monicPolynomial, ← sub_eq_add_neg]

/-- The roots of the monic polynomial with the coefficients of two numbers. -/
theorem roots_monicPolynomial_two (a b : ℂ) :
    (monicPolynomial ![a * b, -(a + b)]).roots = a ::ₘ {b} := by
  have h : monicPolynomial ![a * b, -(a + b)] =
      ((a ::ₘ {b}).map fun r => Polynomial.X - Polynomial.C r).prod := by
    simp [monicPolynomial, Fin.sum_univ_two]
    ring
  rw [h, roots_multiset_prod_X_sub_C]

/-- **Existence of the disc of a bigon.** -/
theorem exists_bigonWhitneyDisk (C : DiscChart S) {φ₀ φ₁ : ℝ} (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * Real.pi) {R : Multiset S} (hn : 1 + Multiset.card R = d)
    (hx : points x = C.param (circlePoint φ₀) ::ₘ R) (hy : points y = C.param (circlePoint φ₁) ::ₘ R)
    (ha : ∀ t : SymmetricProductSpace S d, ∀ ζ ∈ arc φ₀ φ₁,
      points t = C.param ζ ::ₘ R → t ∈ Ta)
    (hb : ∀ t : SymmetricProductSpace S d, ∀ ζ ∈ arc φ₁ (φ₀ + 2 * Real.pi),
      points t = C.param ζ ::ₘ R → t ∈ Tb) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Ta Tb x y u ∧ IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      ∃ f, IsDiscMap φ₀ φ₁ f ∧
        ∀ z : closedBall (0 : ℂ) 1, points (u z) = C.param (f z) ::ₘ R := by
  obtain ⟨f, hf⟩ := exists_isDiscMap h01 h10
  obtain ⟨a, c, ha', hc, he⟩ := hf.exists_eq_blaschke h01 h10
  obtain ⟨u, hu, hpts⟩ := exists_disk_of_coefficients C R hn (e := fun z => ![-f z])
    (continuousOn_pi.2 fun i => by fin_cases i; exact hf.continuousOn.neg)
    (differentiableOn_pi.2 fun i => by fin_cases i; exact hf.differentiableOn.neg)
    (fun z hz r hr => by
      rw [roots_monicPolynomial_one, Multiset.mem_singleton] at hr
      rw [hr, he z (ball_subset_closedBall hz), mem_ball_zero_iff, norm_mul, hc, one_mul]
      exact norm_blaschke_lt_one ha' (mem_ball_zero_iff.1 hz))
  have hp : ∀ z : closedBall (0 : ℂ) 1, points (u z) = C.param (f z) ::ₘ R := fun z => by
    rw [hpts, roots_monicPolynomial_one, Multiset.map_singleton, Multiset.singleton_add]
  refine ⟨u, isWhitneyDisk_of_forall u (fun h => ext ?_) (fun h => ext ?_)
    (fun z hz hre => ha _ _ (hf.right z hz hre) (hp z))
    (fun z hz hre => hb _ _ (hf.left z hz hre) (hp z)), hu, f, hf, hp⟩
  · rw [hp, hx, hf.apply_neg_I]
  · rw [hp, hy, hf.apply_I]

/-- **Existence of the disc of a square.** -/
theorem exists_squareWhitneyDisk (C : DiscChart S) (K : Corners) {R : Multiset S}
    (hn : 2 + Multiset.card R = d)
    (hx : points x = C.param (circlePoint K.θ₀) ::ₘ C.param (circlePoint K.θ₂) ::ₘ R)
    (hy : points y = C.param (circlePoint K.θ₁) ::ₘ C.param (circlePoint K.θ₃) ::ₘ R)
    (ha : ∀ t : SymmetricProductSpace S d, ∀ ζ ∈ arc K.θ₀ K.θ₁, ∀ η ∈ arc K.θ₂ K.θ₃,
      points t = C.param ζ ::ₘ C.param η ::ₘ R → t ∈ Ta)
    (hb : ∀ t : SymmetricProductSpace S d, ∀ ζ ∈ arc K.θ₁ K.θ₂,
      ∀ η ∈ arc K.θ₃ (K.θ₀ + 2 * Real.pi),
      points t = C.param ζ ::ₘ C.param η ::ₘ R → t ∈ Tb) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Ta Tb x y u ∧ IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      ∃ s p, K.IsPairMap s p ∧ ∀ z : closedBall (0 : ℂ) 1, ∀ ζ η : ℂ,
        ζ + η = s z → ζ * η = p z → points (u z) = C.param ζ ::ₘ C.param η ::ₘ R := by
  obtain ⟨s, p, hsp⟩ := K.exists_isPairMap
  obtain ⟨a, c, ha', hc, he⟩ := hsp.isDiscMap.exists_eq_blaschke K.prod_lt.1 K.prod_lt.2
  obtain ⟨u, hu, hpts⟩ := exists_disk_of_coefficients C R hn (e := fun z => ![p z, -s z])
    (continuousOn_pi.2 fun i => by
      fin_cases i
      exacts [hsp.continuousOn_prod, hsp.continuousOn_sum.neg])
    (differentiableOn_pi.2 fun i => by
      fin_cases i
      exacts [hsp.differentiableOn_prod, hsp.differentiableOn_sum.neg])
    (fun z hz r hr => by
      have hp1 : ‖p z‖ < 1 := by
        rw [he z (ball_subset_closedBall hz), norm_mul, hc, one_mul]
        exact norm_blaschke_lt_one ha' (mem_ball_zero_iff.1 hz)
      obtain ⟨ζ, η, -, -, hs, hp, -, hlt⟩ := K.exists_add_mul_eq hp1.le
      rw [hsp.sum_eq z (ball_subset_closedBall hz), ← hs, ← hp, roots_monicPolynomial_two] at hr
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact mem_ball_zero_iff.2 (hlt hp1).1
      · rw [Multiset.mem_singleton.1 hr]
        exact mem_ball_zero_iff.2 (hlt hp1).2)
  have hpt : ∀ z : closedBall (0 : ℂ) 1, ∀ ζ η : ℂ,
      ζ + η = s z → ζ * η = p z → points (u z) = C.param ζ ::ₘ C.param η ::ₘ R := by
    intro z ζ η hs hp
    rw [hpts, ← hs, ← hp, roots_monicPolynomial_two, Multiset.map_cons, Multiset.map_singleton,
      Multiset.cons_add, Multiset.singleton_add]
  refine ⟨u, isWhitneyDisk_of_forall u (fun h => ext ?_) (fun h => ext ?_)
    (fun z hz hre => ?_) (fun z hz hre => ?_), hu, s, p, hsp, hpt⟩
  · rw [hx, hpt ⟨-I, h⟩ _ _ hsp.sum_neg_I.symm (by rw [hsp.prod_neg_I, circlePoint_add])]
  · rw [hy, hpt ⟨I, h⟩ _ _ hsp.sum_I.symm (by rw [hsp.prod_I, circlePoint_add])]
  · obtain ⟨ζ, hζ, η, hη, hs, hp⟩ := hsp.right z hz hre
    exact ha _ ζ hζ η hη (hpt z ζ η hs.symm hp.symm)
  · obtain ⟨ζ, hζ, η, hη, hs, hp⟩ := hsp.left z hz hre
    exact hb _ ζ hζ η hη (hpt z ζ η hs.symm hp.symm)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A disc that agrees with the composite of another with an automorphism fixing `-i` and `i` is a
translate of it. -/
theorem isTranslate_of_points_eq {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {c : ℝ} (hc : |c| < 1)
    (h : ∀ z : closedBall (0 : ℂ) 1, points (v z) = points (u (diskTranslation c hc z))) :
    IsTranslate u v := by
  rw [show v = u.comp (diskTranslation c hc) from ContinuousMap.ext fun z => ext (h z)]
  exact isTranslate_comp_diskTranslation u hc

/-- **Uniqueness of the disc of a bigon.** -/
theorem isTranslate_of_bigon (C : DiscChart S) {φ₀ φ₁ : ℝ} (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * Real.pi) {R : Multiset S}
    (hR : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1)
    (hx : points x = C.param (circlePoint φ₀) ::ₘ R) (hy : points y = C.param (circlePoint φ₁) ::ₘ R)
    {Ea Eb : Set ℂ} (hEa : IsClosed Ea) (hEb : IsClosed Eb) (hda : Disjoint (arc φ₀ φ₁) Ea)
    (hdb : Disjoint (arc φ₁ (φ₀ + 2 * Real.pi)) Eb)
    (ha : ∀ t ∈ Ta, ∀ ζ ∈ closedBall (0 : ℂ) 1, points t = C.param ζ ::ₘ R →
      ζ ∈ arc φ₀ φ₁ ∪ Ea)
    (hb : ∀ t ∈ Tb, ∀ ζ ∈ closedBall (0 : ℂ) 1, points t = C.param ζ ::ₘ R →
      ζ ∈ arc φ₁ (φ₀ + 2 * Real.pi) ∪ Eb)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (huW : IsWhitneyDisk Ta Tb x y u) (hvW : IsWhitneyDisk Ta Tb x y v)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI v)
    (huU : ∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints u))
    (hvU : ∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints v)) :
    IsTranslate u v := by
  have key : ∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Ta Tb x y w → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI w →
      (∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints w)) →
      ∃ f, IsDiscMap φ₀ φ₁ f ∧ ∀ z : closedBall (0 : ℂ) 1,
        points (w z) = C.param (f z) ::ₘ R := by
    intro w hwW hw hwU
    have hI : (-I) ∈ closedBall (0 : ℂ) 1 := by simp
    have hI' : I ∈ closedBall (0 : ℂ) 1 := by simp
    have hcp : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t => by simp [norm_circlePoint]
    have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension w z = w z := fun z => by
      rw [diskExtension, dif_pos z.2]
    have hwm : points (diskExtension w (-I)) =
        ({circlePoint φ₀} : Multiset ℂ).map C.param + R := by
      rw [hext ⟨-I, hI⟩, hwW.1 ⟨-I, hI⟩ rfl, hx, Multiset.map_singleton, Multiset.singleton_add]
    have hwp : points (diskExtension w I) =
        ({circlePoint φ₁} : Multiset ℂ).map C.param + R := by
      rw [hext ⟨I, hI'⟩, hwW.2.1 ⟨I, hI'⟩ rfl, hy, Multiset.map_singleton, Multiset.singleton_add]
    obtain ⟨hM, hc, hd⟩ := exists_points_eq C hR (by simpa using hcp φ₀) (by simpa using hcp φ₁)
      (by simpa using (circlePoint_ne h01 h10).symm) hw hwm hwp hwU
    set f : ℂ → ℂ := fun z => ((points (diskExtension w z)).map (C.coordPow 1)).sum
    have hf : ∀ z : closedBall (0 : ℂ) 1,
        f z ∈ closedBall (0 : ℂ) 1 ∧ points (w z) = C.param (f z) ::ₘ R := fun z => by
      obtain ⟨M, hcard, hMb, hpts⟩ := hM z z.2
      obtain ⟨r, rfl⟩ := Multiset.card_eq_one.1 (hcard.trans (Multiset.card_singleton _))
      have hfz : f z = r := by
        simp only [f]
        rw [hpts, C.sum_coordPow 1 hMb hR, Multiset.map_singleton, Multiset.sum_singleton, pow_one]
      rw [hfz]
      exact ⟨hMb r (Multiset.mem_singleton_self r),
        by rw [← hext z, hpts, Multiset.map_singleton, Multiset.singleton_add]⟩
    have hf0 : f (-I) = circlePoint φ₀ := by
      simp only [f, hwm, C.sum_coordPow 1 (M := {circlePoint φ₀}) (by simpa using hcp φ₀) hR]
      simp
    refine ⟨f, ⟨hc 1, hd 1, fun z hz hre => ?_, fun z hz hre => ?_, hf0, ?_⟩, fun z => (hf z).2⟩
    · refine mem_of_halfCircle (isClosed_arc _ _) hEa hda (hc 1) (σ := 1) (Or.inl rfl)
        ⟨φ₀, left_mem_Icc.2 h01.le, hf0.symm⟩ (fun w hw hwr => ?_) hz (by simpa using hre)
      obtain ⟨h1, h2⟩ := hf ⟨w, by simp [hw]⟩
      exact ha _ (hwW.2.2.1 ⟨w, by simp [hw]⟩ hw (by simpa using hwr)) _ h1 h2
    · refine mem_of_halfCircle (isClosed_arc _ _) hEb hdb (hc 1) (σ := -1) (Or.inr rfl)
        ⟨φ₀ + 2 * Real.pi, right_mem_Icc.2 h10.le, (circlePoint_add_two_pi _).trans hf0.symm⟩
        (fun w hw hwr => ?_) hz (by simpa using hre)
      obtain ⟨h1, h2⟩ := hf ⟨w, by simp [hw]⟩
      exact hb _ (hwW.2.2.2 ⟨w, by simp [hw]⟩ hw (by simpa using hwr)) _ h1 h2
    · simp only [f, hwp, C.sum_coordPow 1 (M := {circlePoint φ₁}) (by simpa using hcp φ₁) hR]
      simp
  obtain ⟨f, hf, hfu⟩ := key u huW hu huU
  obtain ⟨g, hg, hgv⟩ := key v hvW hv hvU
  obtain ⟨c, hc, hgf⟩ := hf.exists_translate hg h01 h10
  refine isTranslate_of_points_eq hc fun z => ?_
  rw [hgv, hfu, coe_diskTranslation, hgf z z.2]

/-- **Uniqueness of the disc of a square.** -/
theorem isTranslate_of_square (C : DiscChart S) (K : Corners) {R : Multiset S}
    (hR : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1)
    (hx : points x = C.param (circlePoint K.θ₀) ::ₘ C.param (circlePoint K.θ₂) ::ₘ R)
    (hy : points y = C.param (circlePoint K.θ₁) ::ₘ C.param (circlePoint K.θ₃) ::ₘ R)
    {Ea Eb : Set (ℂ × ℂ)} (hEa : IsClosed Ea) (hEb : IsClosed Eb)
    (hda : Disjoint (sumProd (arc K.θ₀ K.θ₁) (arc K.θ₂ K.θ₃)) Ea)
    (hdb : Disjoint (sumProd (arc K.θ₁ K.θ₂) (arc K.θ₃ (K.θ₀ + 2 * Real.pi))) Eb)
    (ha : ∀ t ∈ Ta, ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ η ∈ closedBall (0 : ℂ) 1,
      points t = C.param ζ ::ₘ C.param η ::ₘ R →
      (ζ + η, ζ * η) ∈ sumProd (arc K.θ₀ K.θ₁) (arc K.θ₂ K.θ₃) ∪ Ea)
    (hb : ∀ t ∈ Tb, ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ η ∈ closedBall (0 : ℂ) 1,
      points t = C.param ζ ::ₘ C.param η ::ₘ R →
      (ζ + η, ζ * η) ∈ sumProd (arc K.θ₁ K.θ₂) (arc K.θ₃ (K.θ₀ + 2 * Real.pi)) ∪ Eb)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (huW : IsWhitneyDisk Ta Tb x y u) (hvW : IsWhitneyDisk Ta Tb x y v)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI v)
    (huU : ∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints u))
    (hvU : ∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints v)) :
    IsTranslate u v := by
  have key : ∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Ta Tb x y w → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI w →
      (∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints w)) →
      ∃ s p, K.IsPairMap s p ∧ ∀ z : closedBall (0 : ℂ) 1, ∃ ζ η : ℂ,
        points (w z) = C.param ζ ::ₘ C.param η ::ₘ R ∧ s z = ζ + η ∧ p z = ζ * η := by
    intro w hwW hw hwU
    have hI : (-I) ∈ closedBall (0 : ℂ) 1 := by simp
    have hI' : I ∈ closedBall (0 : ℂ) 1 := by simp
    have hcp : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t => by simp [norm_circlePoint]
    have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension w z = w z := fun z => by
      rw [diskExtension, dif_pos z.2]
    set M₀ : Multiset ℂ := circlePoint K.θ₀ ::ₘ {circlePoint K.θ₂}
    set M₁ : Multiset ℂ := circlePoint K.θ₁ ::ₘ {circlePoint K.θ₃}
    have hM₀ : ∀ z ∈ M₀, z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      rcases Multiset.mem_cons.1 hz with rfl | hz
      exacts [hcp _, Multiset.mem_singleton.1 hz ▸ hcp _]
    have hM₁ : ∀ z ∈ M₁, z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      rcases Multiset.mem_cons.1 hz with rfl | hz
      exacts [hcp _, Multiset.mem_singleton.1 hz ▸ hcp _]
    have hdisj : Disjoint M₀ M₁ := by
      have h01 := K.h01; have h12 := K.h12; have h23 := K.h23; have h30 := K.h30
      refine Multiset.disjoint_left.2 fun {z} h h' => ?_
      rcases Multiset.mem_cons.1 h with rfl | h <;> rcases Multiset.mem_cons.1 h' with e | e
      · exact circlePoint_ne h01 (by linarith) e
      · exact circlePoint_ne (by linarith) h30 (Multiset.mem_singleton.1 e)
      · exact circlePoint_ne h12 (by linarith) ((Multiset.mem_singleton.1 h).symm.trans e).symm
      · exact circlePoint_ne h23 (by linarith)
          ((Multiset.mem_singleton.1 h).symm.trans (Multiset.mem_singleton.1 e))
    have hwm : points (diskExtension w (-I)) = M₀.map C.param + R := by
      rw [hext ⟨-I, hI⟩, hwW.1 ⟨-I, hI⟩ rfl, hx, Multiset.map_cons, Multiset.map_singleton,
        Multiset.cons_add, Multiset.singleton_add]
    have hwp : points (diskExtension w I) = M₁.map C.param + R := by
      rw [hext ⟨I, hI'⟩, hwW.2.1 ⟨I, hI'⟩ rfl, hy, Multiset.map_cons, Multiset.map_singleton,
        Multiset.cons_add, Multiset.singleton_add]
    obtain ⟨hM, hc, hd⟩ := exists_points_eq C hR hM₀ hM₁ hdisj hw hwm hwp hwU
    set s : ℂ → ℂ := fun z => ((points (diskExtension w z)).map (C.coordPow 1)).sum
    set p : ℂ → ℂ := fun z =>
      (s z ^ 2 - ((points (diskExtension w z)).map (C.coordPow 2)).sum) / 2
    have hval : ∀ z, ∀ a b : ℂ, a ∈ closedBall (0 : ℂ) 1 → b ∈ closedBall (0 : ℂ) 1 →
        points (diskExtension w z) = (a ::ₘ {b}).map C.param + R →
        s z = a + b ∧ p z = a * b := by
      intro z a b ha hb h
      have hab : ∀ r ∈ a ::ₘ {b}, r ∈ closedBall (0 : ℂ) 1 := fun r hr => by
        rcases Multiset.mem_cons.1 hr with rfl | hr
        exacts [ha, Multiset.mem_singleton.1 hr ▸ hb]
      have hs : s z = a + b := by
        simp only [s, h, C.sum_coordPow 1 hab hR]
        simp
      refine ⟨hs, ?_⟩
      simp only [p, hs, h, C.sum_coordPow 2 hab hR]
      simp
      ring
    have hsp : ∀ z : closedBall (0 : ℂ) 1, ∃ ζ ∈ closedBall (0 : ℂ) 1, ∃ η ∈ closedBall (0 : ℂ) 1,
        points (w z) = C.param ζ ::ₘ C.param η ::ₘ R ∧ s z = ζ + η ∧ p z = ζ * η := fun z => by
      obtain ⟨M, hcard, hMb, hpts⟩ := hM z z.2
      obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (hcard.trans (by simp [M₀]))
      exact ⟨a, hMb a (by simp), b, hMb b (by simp), by rw [← hext z, hpts]; simp,
        hval z a b (hMb a (by simp)) (hMb b (by simp)) hpts⟩
    obtain ⟨hsm, hpm⟩ := hval (-I) _ _ (hcp _) (hcp _) hwm
    obtain ⟨hsi, hpi⟩ := hval I _ _ (hcp _) (hcp _) hwp
    have hpc : ContinuousOn p (closedBall 0 1) := (((hc 1).pow 2).sub (hc 2)).div_const 2
    have hpm' : p (-I) = circlePoint (K.θ₀ + K.θ₂) := by rw [hpm, circlePoint_add]
    refine ⟨s, p, ⟨hc 1, hd 1, hpc, ((((hd 1).pow 2).sub (hd 2)).div_const 2),
      fun z hz hre => ?_, fun z hz hre => ?_,
      hsm, hpm', hsi, by rw [hpi, circlePoint_add]⟩, fun z => ?_⟩
    · obtain ⟨⟨ζ, η⟩, ⟨hζ, hη⟩, he⟩ := mem_of_halfCircle (F := fun z => (s z, p z))
        (isClosed_sumProd_arc _ _ _ _) hEa hda ((hc 1).prodMk hpc) (σ := 1) (Or.inl rfl)
        ⟨(_, _), ⟨⟨K.θ₀, left_mem_Icc.2 K.h01.le, rfl⟩, ⟨K.θ₂, left_mem_Icc.2 K.h23.le, rfl⟩⟩,
          Prod.ext hsm.symm hpm.symm⟩
        (fun w hw hwr => by
          obtain ⟨a, ha', b, hb', hpts, hs, hp⟩ := hsp ⟨w, by simp [hw]⟩
          show (s w, p w) ∈ _
          rw [hs, hp]
          exact ha _ (hwW.2.2.1 ⟨w, by simp [hw]⟩ hw (by simpa using hwr)) a ha' b hb' hpts)
        hz (by simpa using hre)
      exact ⟨ζ, hζ, η, hη, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    · obtain ⟨⟨ζ, η⟩, ⟨hζ, hη⟩, he⟩ := mem_of_halfCircle (F := fun z => (s z, p z))
        (isClosed_sumProd_arc _ _ _ _) hEb hdb ((hc 1).prodMk hpc) (σ := -1) (Or.inr rfl)
        ⟨(circlePoint K.θ₂, circlePoint (K.θ₀ + 2 * Real.pi)),
          ⟨⟨K.θ₂, right_mem_Icc.2 K.h12.le, rfl⟩,
            ⟨K.θ₀ + 2 * Real.pi, right_mem_Icc.2 K.h30.le, rfl⟩⟩,
          by rw [circlePoint_add_two_pi, hsm, hpm, add_comm, mul_comm]⟩
        (fun w hw hwr => by
          obtain ⟨a, ha', b, hb', hpts, hs, hp⟩ := hsp ⟨w, by simp [hw]⟩
          show (s w, p w) ∈ _
          rw [hs, hp]
          exact hb _ (hwW.2.2.2 ⟨w, by simp [hw]⟩ hw (by simpa using hwr)) a ha' b hb' hpts)
        hz (by simpa using hre)
      exact ⟨ζ, hζ, η, hη, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    obtain ⟨ζ, -, η, -, h⟩ := hsp z
    exact ⟨ζ, η, h⟩
  obtain ⟨s, p, hsp, hpu⟩ := key u huW hu huU
  obtain ⟨s', p', hsp', hpv⟩ := key v hvW hv hvU
  obtain ⟨c, hc, he⟩ := hsp.exists_translate hsp'
  refine isTranslate_of_points_eq hc fun z => ?_
  obtain ⟨a, b, hab, hs, hp⟩ := hpu (diskTranslation c hc z)
  obtain ⟨a', b', hab', hs', hp'⟩ := hpv z
  rw [coe_diskTranslation, ← (he z z.2).1, hs'] at hs
  rw [coe_diskTranslation, ← (he z z.2).2, hp'] at hp
  rw [hab, hab']
  have h0 : (a' - a) * (a' - b) = 0 := by linear_combination a' * hs - hp
  rcases mul_eq_zero.1 h0 with h | h <;> rw [sub_eq_zero] at h <;> subst h
  · rw [show b' = b by linear_combination hs]
  · rw [show b' = a by linear_combination hs, Multiset.cons_swap]

end NICE

end FloerAnalysis
