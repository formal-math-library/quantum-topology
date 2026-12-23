/-
Seifert blocks exhibit a Seifert manifold over the sphere.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Pants
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Manifold3.SeifertFillingThree

/-!
# The Seifert invariants of Seifert blocks

A compact manifold with Seifert blocks of positive multiplicities `β i` is the Seifert manifold
`M(0, 0; α 0/β 0, α 1/β 1, α 2/β 2)`: the part of the pants over the holed annulus is filled by
the closed unit solid tori of the three blocks.

## Main results

* `Manifold3.SeifertBlocks.isSeifertManifold`.
-/

open Set Metric Function Topology
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The circles with parameter `0` are the boundary circles of the annulus with one hole. -/
theorem coe_boundaryCircle_exp (i : Fin 3) (χ : ℝ) :
    (boundaryCircle 1 i (Circle.exp χ) : ℂ) = ring i 0 χ := by
  have h : ((Circle.exp χ)⁻¹ : Circle) = Circle.exp (-χ) := (Circle.exp_neg χ).symm
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [ring, outerRadius_zero, innerRadius_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩
  · show ((2 : ℝ) : ℂ) * (Circle.exp χ : ℂ) = _
    rw [Circle.coe_exp]
  · show ((1 / 4 : ℝ) : ℂ) * (((Circle.exp χ)⁻¹ : Circle) : ℂ) = _
    rw [h, Circle.coe_exp]
    push_cast
    ring_nf
  · show holeCentre 1 0 + ((1 / (4 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      (((Circle.exp χ)⁻¹ : Circle) : ℂ) = _
    rw [h, Circle.coe_exp, holeCentre_one]
    push_cast
    ring_nf

/-- The annulus with one hole lies in the pants. -/
theorem holedAnnulus_subset_domain : holedAnnulus 1 ⊆ domain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_holedAnnulus_one.1 hz
  refine ⟨mem_ball_zero_iff.2 (by linarith), fun h => ?_⟩
  rcases h with rfl | rfl
  · rw [norm_zero] at h2
    linarith
  · rw [sub_self, norm_zero] at h3
    linarith

/-- A circle in the annulus with one hole has parameter at least `0`. -/
theorem nonneg_of_ring_mem {i : Fin 3} {u χ : ℝ} (h : ring i u χ ∈ holedAnnulus 1) : 0 ≤ u := by
  obtain ⟨h1, h2, h3⟩ := mem_holedAnnulus_one.1 h
  have hs : 0 < Real.exp u := Real.exp_pos u
  by_contra! hu
  have he : Real.exp u < 1 := Real.exp_lt_one_iff.2 hu
  have hR : 2 < outerRadius u := by
    have : 1 / 2 < √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
      nlinarith
    rw [outerRadius]
    linarith
  have hρ : innerRadius u < 1 / 4 := by
    have : 2 * Real.exp u < √(2 * (1 + Real.exp u ^ 2)) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    rw [innerRadius, div_lt_iff₀ (by positivity)]
    linarith
  have h0 := norm_mul_exp (show (0 : ℝ) ≤ outerRadius u by linarith) χ
  have hχ := norm_mul_exp (innerRadius_mem u).1.le (-χ)
  push_cast at hχ
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [ring, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val]
  refine ⟨fun _ h1 _ _ => ?_, fun _ _ h2 _ => ?_, fun _ _ _ h3 => ?_⟩
  · linarith
  · linarith
  · rw [add_sub_cancel_left] at h3
    linarith

/-- A point of the pants outside the annulus with one hole is on a circle with negative
parameter. -/
theorem exists_ring_eq {z : ℂ} (hz : z ∈ domain) (h : z ∉ holedAnnulus 1) :
    ∃ i u χ, u < 0 ∧ z = ring i u χ := by
  obtain ⟨hz4, hne⟩ := hz
  rw [mem_ball_zero_iff] at hz4
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  -- the parameter of an inner radius
  have hin : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / 4 →
      ∃ u χ : ℝ, u < 0 ∧ w = (innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) := by
    intro w hw hn
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hd : 0 < 1 - 8 * ‖w‖ ^ 2 := by nlinarith
    set s := √(8 * ‖w‖ ^ 2 / (1 - 8 * ‖w‖ ^ 2)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 8 * ‖w‖ ^ 2 / (1 - 8 * ‖w‖ ^ 2) := Real.sq_sqrt (by positivity)
    have hs1 : s < 1 := by
      rw [hs, Real.sqrt_lt' one_pos, div_lt_iff₀ hd]
      nlinarith
    refine ⟨Real.log s, -Complex.arg w, Real.log_neg hs0 hs1, ?_⟩
    have : innerRadius (Real.log s) = ‖w‖ := by
      rw [innerRadius, Real.exp_log hs0, div_eq_iff (by positivity)]
      refine (sq_eq_sq₀ hs0.le (by positivity)).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * (1 + s ^ 2) by positivity), hs2]
      field_simp
      ring
    rw [this]
    push_cast
    rw [neg_neg, Complex.norm_mul_exp_arg_mul_I]
  simp only [mem_holedAnnulus_one, not_and_or, not_le] at h
  rcases h with hn | hn | hn
  · have hp : 0 < 1 - ‖z‖ ^ 2 / 16 := by nlinarith
    have hd : 0 < 7 * (‖z‖ ^ 2 / 16) - 1 := by nlinarith
    set s := √((1 - ‖z‖ ^ 2 / 16) / (7 * (‖z‖ ^ 2 / 16) - 1)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = (1 - ‖z‖ ^ 2 / 16) / (7 * (‖z‖ ^ 2 / 16) - 1) :=
      Real.sq_sqrt (by positivity)
    have hs1 : s < 1 := by
      rw [hs, Real.sqrt_lt' one_pos, div_lt_iff₀ hd]
      nlinarith
    refine ⟨0, Real.log s, Complex.arg z, Real.log_neg hs0 hs1, ?_⟩
    have : outerRadius (Real.log s) = ‖z‖ := by
      rw [outerRadius, Real.exp_log hs0]
      have : (1 + s ^ 2) / (1 + 7 * s ^ 2) = (‖z‖ / 4) ^ 2 := by
        rw [div_eq_iff (by positivity), hs2, show (‖z‖ / 4) ^ 2 = ‖z‖ ^ 2 / 16 by ring]
        generalize ‖z‖ ^ 2 / 16 = c at hd ⊢
        rw [mul_add, mul_one, mul_div_assoc', mul_div_assoc', add_div' _ _ _ hd.ne',
          add_div' _ _ _ hd.ne']
        congr 1
        ring
      rw [this, Real.sqrt_sq (by positivity)]
      ring
    simp [ring, this, Complex.norm_mul_exp_arg_mul_I]
  · obtain ⟨u, χ, hu, hw⟩ := hin z hne.1 hn
    exact ⟨1, u, χ, hu, hw⟩
  · obtain ⟨u, χ, hu, hw⟩ := hin (z - ((3 / 4 : ℝ) : ℂ)) (sub_ne_zero.2 hne.2) hn
    exact ⟨2, u, χ, hu, by rw [sub_eq_iff_eq_add'] at hw; simpa [ring] using hw⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- A continuous periodic map descends to a continuous map of the circle factor. -/
theorem continuous_descend {X : Type*} [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z]
    {g : ℝ × X → Z} (hg : Continuous g) {f : X × Circle → Z}
    (hf : ∀ t x, f (x, Circle.exp t) = g (t, x)) : Continuous f := by
  have hq : IsOpenQuotientMap (Prod.map id Circle.exp : X × ℝ → X × Circle) :=
    IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  refine hq.isQuotientMap.continuous_iff.2 ?_
  exact (hg.comp continuous_swap).congr fun x => (hf x.2 x.1).symm

/-- **Seifert invariants of blocks.**  A compact manifold with Seifert blocks of positive
multiplicities is the Seifert manifold with the slopes of the blocks. -/
theorem isSeifertManifold [T2Space M] [CompactSpace M] (B : SeifertBlocks o α β a b)
    (hβ : ∀ i, 0 < β i) :
    IsSeifertManifold 0 0 [(α 0 : ℚ) / β 0, (α 1 : ℚ) / β 1, (α 2 : ℚ) / β 2] M := by
  have hper : ∀ t : ℝ, ∃ k : ℤ, Complex.arg (Circle.exp t : ℂ) - t = k * (2 * Real.pi) := by
    intro t
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact ⟨k, by linarith⟩
  have hexp : ∀ v w : Circle, (∃ k : ℤ, Complex.arg (v : ℂ) - Complex.arg (w : ℂ) =
      k * (2 * Real.pi)) → v = w := by
    rintro v w ⟨k, hk⟩
    rw [← Circle.exp_arg v, ← Circle.exp_arg w]
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  let j : holedAnnulus 1 × Circle → M := fun x => B.pants (Complex.arg (x.2 : ℂ), x.1)
  let G : Fin 3 → closedBall (0 : ℂ) 1 × Circle → M := fun i x =>
    B.torus i (Complex.arg (x.2 : ℂ), x.1)
  have hjexp : ∀ (t : ℝ) (z : holedAnnulus 1), j (z, Circle.exp t) = B.pants (t, z) := fun t z =>
    (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset_domain z.2) (holedAnnulus_subset_domain z.2)).2
      ⟨rfl, hper t⟩
  have hGexp : ∀ i (t : ℝ) (w : closedBall (0 : ℂ) 1), G i (w, Circle.exp t) = B.torus i (t, w) :=
    fun i t w => (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, hper t⟩
  have : CompactSpace (holedAnnulus 1) := isCompact_iff_compactSpace.1
    (((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff
      (isOpen_iUnion fun _ => isOpen_ball))
  have hj : IsClosedEmbedding j := by
    refine (continuous_descend (g := fun x : ℝ × holedAnnulus 1 => B.pants (x.1, x.2))
      (continuous_iff_continuousAt.2 fun x => ?_) hjexp).isClosedEmbedding ?_
    · exact (B.continuousAt_pants (holedAnnulus_subset_domain x.2.2)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    · rintro ⟨z, v⟩ ⟨z', v'⟩ h
      obtain ⟨h1, h2⟩ := (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset_domain z.2)
        (holedAnnulus_subset_domain z'.2)).1 h
      exact Prod.ext (Subtype.ext h1) (hexp v v' h2)
  have hG : ∀ i, IsClosedEmbedding (G i) := fun i => by
    refine (continuous_descend (g := fun x : ℝ × closedBall (0 : ℂ) 1 => B.torus i (x.1, x.2))
      ((B.contMDiff_torus i).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (hGexp i)).isClosedEmbedding ?_
    rintro ⟨z, v⟩ ⟨z', v'⟩ h
    obtain ⟨-, h1, h2⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
    exact Prod.ext (Subtype.ext h1) (hexp v v' h2)
  -- a point of both lies on both boundary tori
  have hmeet : ∀ i x y, j x = G i y →
      x.1 ∈ range (boundaryCircle 1 i) ∧ ‖(y.1 : ℂ)‖ = 1 := by
    rintro i ⟨⟨z, hz⟩, v⟩ ⟨⟨d, hd⟩, w⟩ h
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact B.torus_zero_ne _ _ _ z (holedAnnulus_subset_domain hz) h.symm
    rw [mem_closedBall_zero_iff] at hd
    obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hd0
    simp only [j, G, B.torus_exp] at h
    obtain ⟨h1, -⟩ :=
      (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset_domain hz) (ring_mem_domain _ _ _)).1 h
    have hu : 0 ≤ u := nonneg_of_ring_mem (h1 ▸ hz)
    have hu' : Real.exp u ≤ 1 := by simpa [Complex.norm_exp] using hd
    have h0 : u = 0 := le_antisymm (Real.exp_le_one_iff.1 hu') hu
    subst h0
    exact ⟨⟨Circle.exp _, Subtype.ext ((coe_boundaryCircle_exp i _).trans h1.symm)⟩,
      by simp [Complex.norm_exp]⟩
  -- the boundary torus of a solid torus
  have hbd : ∀ i, G i '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range (boundaryCircle 1 i)} := by
    intro i
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨d, hd⟩, w⟩, hd1, rfl⟩
      obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = d :=
        (Complex.norm_eq_one_iff d).1 hd1
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      refine ⟨(boundaryCircle 1 i (Circle.exp ((β i : ℝ) * θ + (b i : ℝ) * t)),
        Circle.exp ((α i : ℝ) * θ + (a i : ℝ) * t)), mem_range_self _, ?_⟩
      rw [hjexp, hGexp, coe_boundaryCircle_exp]
      simpa using (B.torus_exp i t 0 θ).symm
    · rintro _ ⟨⟨z, v⟩, ⟨s, rfl⟩, rfl⟩
      obtain ⟨χ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
      have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
      refine ⟨(⟨Complex.exp (((b i * φ - a i * χ : ℝ) : ℂ) * Complex.I), mem_closedBall_zero_iff.2
        (Complex.norm_exp_ofReal_mul_I _).le⟩, Circle.exp (α i * χ - β i * φ)),
        Complex.norm_exp_ofReal_mul_I _, ?_⟩
      rw [hjexp, hGexp, coe_boundaryCircle_exp]
      have h := B.torus_exp i (α i * χ - β i * φ) 0 (b i * φ - a i * χ)
      rw [Complex.ofReal_zero, zero_add] at h
      rw [h]
      congr 2
      · linear_combination φ * hdet
      · congr 1
        linear_combination χ * hdet
  have hint : ∀ i, range j ∩ range (G i) = j '' {x | x.1 ∈ range (boundaryCircle 1 i)} := fun i =>
    Subset.antisymm (by rintro _ ⟨⟨x, rfl⟩, y, hy⟩; exact ⟨x, (hmeet i x y hy.symm).1, rfl⟩)
      (subset_inter (image_subset_range _ _) (hbd i ▸ image_subset_range _ _))
  have hdisj : ∀ i k, i ≠ k → Disjoint (range (G i)) (range (G k)) := fun i k hik => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik ((B.torus_eq_iff _ _ _ _ _ _).1 hy.symm).1
  have hcover : range j ∪ ⋃ i, range (G i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · by_cases h : z ∈ holedAnnulus 1
      · exact Or.inl ⟨(⟨z, h⟩, Circle.exp φ), hjexp φ ⟨z, h⟩⟩
      · obtain ⟨i, u, χ, hu, rfl⟩ := exists_ring_eq hz h
        have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
        refine Or.inr (mem_iUnion.2 ⟨i, (⟨Complex.exp ((u : ℂ) +
          ((b i * φ - a i * χ : ℝ) : ℂ) * Complex.I), mem_closedBall_zero_iff.2 ?_⟩,
          Circle.exp (α i * χ - β i * φ)), ?_⟩)
        · simpa [Complex.norm_exp] using hu.le
        · rw [hGexp, B.torus_exp]
          congr 2
          · linear_combination φ * hdet
          · congr 1
            linear_combination χ * hdet
    · exact Or.inr (mem_iUnion.2 ⟨i, (⟨0, mem_closedBall_self zero_le_one⟩, Circle.exp t),
        hGexp i t _⟩)
  have hmer : ∀ i u, G i (solidTorusMeridian u) =
      j (slopeCurve (boundaryCircle 1 i) ((α i : ℚ) / β i) u) := by
    intro i u
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hc := B.isCoprime i
    have hnum : ((α i : ℚ) / β i).num = α i :=
      Rat.num_div_eq_of_coprime (hβ i) (Int.isCoprime_iff_nat_coprime.1 hc)
    have hden : (((α i : ℚ) / β i).den : ℤ) = β i :=
      Rat.den_div_eq_of_coprime (hβ i) (Int.isCoprime_iff_nat_coprime.1 hc)
    have h1 : Circle.exp θ ^ ((α i : ℚ) / β i).den = Circle.exp ((β i : ℝ) * θ) := by
      rw [← zpow_natCast, hden, ← Circle.exp_zsmul, zsmul_eq_mul]
    rw [slopeCurve, hnum, h1, ← Circle.exp_zsmul, zsmul_eq_mul, hjexp, coe_boundaryCircle_exp,
      solidTorusMeridian, ← Circle.exp_zero, hGexp, Circle.coe_exp]
    simpa using B.torus_exp i 0 0 θ
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact isSeifertManifold_three_of_gluing (r := fun i => (α i : ℚ) / β i)
    ⟨hj, hG, hdisj, hcover, hint, hbd, hmer⟩

end Manifold3.SeifertBlocks
