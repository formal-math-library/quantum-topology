/-
A Seifert fibration over the sphere with at most three exceptional fibres.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Pants
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Orbifold
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.HoleModel
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.BoundaryFilling
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Manifold3.SeifertFillingThree
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Seifert fibrations over the sphere with three exceptional fibres

An oriented closed 3-manifold with a Seifert fibration over the sphere with at most three
exceptional fibres is a Seifert manifold `M(0, 0; r₁, r₂, r₃)`: over pants of regular points it
is a product, and three fibred solid tori fill the boundary tori.

## Main results

* `Manifold3.SeifertFibration.exists_holeFilling`: a fibred solid torus over a hole is a Dehn
  filling with slope a fraction whose denominator is the order of the fibre.
* `Manifold3.SeifertFibration.exists_isSeifertManifold_of_three`: the Seifert invariants at three
  chosen fibres.
* `Manifold3.SeifertFibration.exists_isSeifertManifold_of_sphere`: the Seifert invariants.
-/

open Set Function Metric Topology
open scoped Manifold OnePoint
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne)
open SolidTorusExtension (circleToDisc)

noncomputable section

namespace Manifold3

/-- A tube over a hole of embedded pants of regular points fills the torus over the boundary
circle of the hole along a slope of denominator the order of the tube. -/
theorem SeifertFibration.exists_holeFilling {M : Type*} [TopologicalSpace M] [T2Space M]
    (S : SeifertFibration M) {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p q φ)
    {P : Set ℂ} {f : ℂ → Quotient S.fibres} {j : P × Circle → M} (hj : IsClosedEmbedding j)
    (hjp : ∀ x, S.fibreMk (j x) = f x.1) (hjr : range j = S.fibreMk ⁻¹' (f '' P))
    (hfi : InjOn f P) {β : Circle → P}
    (hcirc : ∀ z w : Circle,
      S.fibreMk (φ (z, w)) = f (β (z ^ q * w ^ (-p))))
    (hmeet : ∀ a, ‖a.1‖ ≤ 1 → S.fibreMk (φ a) ∈ f '' P → ‖a.1‖ = 1)
    (hcore : ∀ u, S.fibreMk ⁻¹' {f (β u)} ⊆ φ '' {a | ‖a.1‖ ≤ 1}) :
    ∃ (r : ℚ) (G : closedBall (0 : ℂ) 1 × Circle → M), r.den = q ∧
      ((q : ℤ) ∣ r.num * p - 1 ∨ (q : ℤ) ∣ r.num * p + 1) ∧ IsClosedEmbedding G ∧
      range G = φ '' {a | ‖a.1‖ ≤ 1} ∧
      range j ∩ range G = j '' {x | x.1 ∈ range β} ∧
      G '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range β} ∧
      ∀ t, G (solidTorusMeridian t) = j (slopeCurve β r t) := by
  let ι : closedBall (0 : ℂ) 1 × Circle → ℂ × Circle := fun x => ((x.1 : ℂ), x.2)
  have hι : Injective ι := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have hιc : Continuous ι :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hιr : range (φ ∘ ι) = φ '' {a | ‖a.1‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, mem_closedBall_zero_iff.1 y.1.2, rfl⟩
    · rintro ⟨⟨z, w⟩, hz, rfl⟩
      exact ⟨(⟨z, mem_closedBall_zero_iff.2 hz⟩, w), rfl⟩
  rw [← hιr]
  refine exists_filling_of_boundary hj ((hφ.isOpenEmbedding.continuous.comp hιc).isClosedEmbedding
    (hφ.isOpenEmbedding.injective.comp hι)) hφ.ne_zero hφ.isCoprime (fun z w => ?_)
    (fun x hx => hmeet (ι x) (mem_closedBall_zero_iff.1 x.1.2) (by rwa [hjr] at hx))
    fun u v => ?_
  · obtain ⟨y, hy⟩ : φ (z, w) ∈ range j := by
      rw [hjr, mem_preimage, hcirc]
      exact mem_image_of_mem f (β _).2
    have h : y.1 = β (z ^ q * w ^ (-p)) :=
      Subtype.ext (hfi y.1.2 (β _).2 (by rw [← hjp, hy, hcirc]))
    exact ⟨y.2, hy.symm.trans (by rw [← h])⟩
  · rw [hιr]
    exact hcore u (hjp _)

/-- The chart of the sphere around the centre of the `i`-th hole, whose small circle runs as the
boundary circle of the pants does. -/
private def holeChart : Fin 3 → ℂ → OnePoint ℂ :=
  ![fun w => sphereInv ((starRingEnd ℂ w : ℂ) : OnePoint ℂ),
    fun w => ((starRingEnd ℂ w : ℂ) : OnePoint ℂ),
    fun w => ((((3 / 4 : ℝ) : ℂ) + starRingEnd ℂ w : ℂ) : OnePoint ℂ)]

/-- The charts of the holes are open embeddings. -/
private theorem isOpenEmbedding_holeChart (i : Fin 3) : IsOpenEmbedding (holeChart i) := by
  have h : IsOpenEmbedding fun w : ℂ => ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding
  fin_cases i
  · exact sphereInvHomeomorph.isOpenEmbedding.comp h
  · exact h
  · exact OnePoint.isOpenEmbedding_coe.comp
      ((Homeomorph.addLeft ((3 / 4 : ℝ) : ℂ)).isOpenEmbedding.comp
        Complex.conjCLE.toHomeomorph.isOpenEmbedding)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- **The Seifert manifold of three chosen fibres.** An oriented closed 3-manifold with a
Seifert fibration over the sphere, regular off three fibres `x 0`, `x 1`, `x 2`, is a Seifert
manifold over the sphere in which the `i`-th slope has as denominator the order of a tube
around `x i`, and as numerator an inverse of its twist up to sign. -/
theorem SeifertFibration.exists_isSeifertManifold_of_three (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (h₀ : Quotient S.fibres ≃ₜ OnePoint ℂ)
    {x : Fin 3 → Quotient S.fibres} (hinj : Injective x) (hTsub : S.regularPartᶜ ⊆ range x) :
    ∃ r : Fin 3 → ℚ, IsSeifertManifold 0 0 [r 0, r 1, r 2] M ∧
      ∀ i, ∃ (p : ℤ) (φ : ℂ × Circle → M), S.IsTube p (r i).den φ ∧
        S.fibreMk (φ (0, 1)) = x i ∧
        (((r i).den : ℤ) ∣ (r i).num * p - 1 ∨ ((r i).den : ℤ) ∣ (r i).num * p + 1) := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨ψ, hψ0, hψ1, hψi⟩ := exists_homeomorph_onePoint_three (a := h₀ (x 1)) (b := h₀ (x 2))
    (c := h₀ (x 0)) ((h₀.injective.comp hinj).ne (by decide))
    ((h₀.injective.comp hinj).ne (by decide)) ((h₀.injective.comp hinj).ne (by decide))
  set c : ℂ := ((3 / 4 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; norm_num
  set h : Quotient S.fibres ≃ₜ OnePoint ℂ :=
    (h₀.trans ψ).trans (Homeomorph.mulRight₀ c hc0).onePointCongr with hh
  have hx : h (x 1) = ((0 : ℂ) : OnePoint ℂ) := by simp [hh, hψ0]
  have hy : h (x 2) = ((c : ℂ) : OnePoint ℂ) := by simp [hh, hψ1]
  have hxi : h (x 0) = ∞ := by simp [hh, hψi]
  have hirr : ∀ b, b ∉ S.regularPart →
      h b = ((0 : ℂ) : OnePoint ℂ) ∨ h b = (c : OnePoint ℂ) ∨ h b = ∞ := by
    intro b hb
    obtain ⟨i, rfl⟩ := hTsub hb
    fin_cases i
    · exact Or.inr (Or.inr hxi)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
  -- adapted tubes
  let e : ℂ → ℂ := discMap 0 (1 / 4)
  have he : IsOpenEmbedding e := isOpenEmbedding_discMap 0 (by norm_num)
  have htube : ∀ i : Fin 3, ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (ρ : ℝ), 0 < ρ ∧
      S.IsTube p q φ ∧
      ∀ a, h (S.fibreMk (φ a)) = holeChart i (e (discMap 0 ρ (tubeProj p q a))) := fun i => by
    obtain ⟨p, q, φ, ρ, hρ, hφ, hφp⟩ := S.exists_adapted_tube hM
      (h.symm.isOpenEmbedding.comp ((isOpenEmbedding_holeChart i).comp he))
    exact ⟨p, q, φ, ρ, hρ, hφ, fun a => by simp [hφp]⟩
  choose p q φ ρ hρ hφ hφp using htube
  let ε : Fin 3 → ℝ := fun i =>
    1 / 4 * (√(1 + (ρ i * (√2)⁻¹) ^ 2))⁻¹ * (ρ i * (√2)⁻¹)
  have hεpos : ∀ i, 0 < ε i := fun i => by
    have := hρ i
    positivity
  have heu : ∀ i (u : Circle), e (discMap 0 (ρ i) u) = ((ε i : ℝ) : ℂ) * u := by
    intro i u
    rw [discMap_zero_smul u rfl]
    simp only [e, discMap, zero_add, ε]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hρ i).le (by positivity))]
    push_cast
    ring
  have hεn : ∀ i, ‖e (discMap 0 (ρ i) ((1 : Circle) : ℂ))‖ = ε i := fun i => by
    rw [heu, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hεpos i).le]
  have hεlt : ∀ i, ε i < 1 / 4 := fun i => by
    rw [← hεn i]
    exact mem_ball_zero_iff.1 (discMap_mem_ball 0 (by norm_num) _)
  have hle1 : ∀ i v, ‖e (discMap 0 (ρ i) v)‖ ≤ ε i ↔ ‖v‖ ≤ 1 := fun i v => by
    rw [← hεn i, norm_discMap_zero_le_iff (by norm_num), norm_discMap_zero_le_iff (hρ i),
      Circle.norm_coe]
  have hge1 : ∀ i v, ε i ≤ ‖e (discMap 0 (ρ i) v)‖ ↔ 1 ≤ ‖v‖ := fun i v => by
    rw [← hεn i, norm_discMap_zero_le_iff (by norm_num), norm_discMap_zero_le_iff (hρ i),
      Circle.norm_coe]
  -- the closed discs of the tubes
  have hdisc : ∀ i m, m ∈ φ i '' {a | ‖a.1‖ ≤ 1} ↔
      ∃ w : ℂ, ‖w‖ ≤ ε i ∧ h (S.fibreMk m) = holeChart i w := by
    intro i m
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨_, (hle1 i _).2 ?_, hφp i a⟩
      rw [norm_tubeProj]
      exact pow_le_one₀ (norm_nonneg _) ha
    · rintro ⟨w, hw, hm⟩
      have h1 : w ∈ ball (0 : ℂ) (1 / 4) := mem_ball_zero_iff.2 (hw.trans_lt (hεlt i))
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] at h1
      set w₁ := (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 4)).symm w with hw₁
      have hw₁e : e w₁ = w := by
        show discMap 0 (1 / 4) w₁ = w
        rw [discMap_eq_univBall 0 (by norm_num)]
        exact OpenPartialHomeomorph.right_inv _ h1
      have h2 : ‖w₁‖ ≤ ‖discMap 0 (ρ i) ((1 : Circle) : ℂ)‖ := by
        rw [← norm_discMap_zero_le_iff (r := 1 / 4) (by norm_num)]
        show ‖e w₁‖ ≤ ‖e _‖
        rw [hw₁e, hεn]
        exact hw
      have h3 : w₁ ∈ ball (0 : ℂ) (ρ i) := mem_ball_zero_iff.2
        (h2.trans_lt (mem_ball_zero_iff.1 (discMap_mem_ball 0 (hρ i) _)))
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) (hρ i)] at h3
      set v := (OpenPartialHomeomorph.univBall (0 : ℂ) (ρ i)).symm w₁ with hv
      have hve : discMap 0 (ρ i) v = w₁ := by
        rw [discMap_eq_univBall 0 (hρ i)]
        exact OpenPartialHomeomorph.right_inv _ h3
      obtain ⟨a, ha⟩ := tubeProj_surjective (p := p i) (hφ i).ne_zero v
      have hfib : S.fibreMk (φ i a) = S.fibreMk m :=
        h.injective (by rw [hφp, ha, hve, hw₁e, hm])
      obtain ⟨a', rfl⟩ := (hφ i).mem_range a (S.fibreMk_eq_iff.mp hfib)
      refine ⟨a', ?_, rfl⟩
      have h4 := hφp i a'
      rw [hm] at h4
      have h5 := (isOpenEmbedding_holeChart i).injective h4
      have h6 := (hle1 i _).1 (h5 ▸ hw)
      rw [norm_tubeProj] at h6
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (hφ i).ne_zero).1 h6
  -- the pants
  obtain ⟨κ, hκ, hκc⟩ := exists_holeEnlargement (hεpos 0) (hεlt 0) (hεpos 1) (hεlt 1)
    (hεpos 2) (hεlt 2)
  let f : ℂ → Quotient S.fibres := fun w => h.symm ((κ.symm w : ℂ) : OnePoint ℂ)
  have hf : Continuous f :=
    h.symm.continuous.comp (OnePoint.continuous_coe.comp κ.symm.continuous)
  have hfi : Injective f := fun w w' hw =>
    κ.symm.injective (OnePoint.coe_injective (h.symm.injective hw))
  have hconj : ∀ {t : ℝ} {w : ℂ}, ‖starRingEnd ℂ w‖ ≤ t ↔ ‖w‖ ≤ t := fun {t w} => by simp
  -- membership of the discs read in the model
  have hd : ∀ z : ℂ, (∀ w, holeChart 0 w = (z : OnePoint ℂ) → ‖w‖ ≤ ε 0 → 2 ≤ ‖κ z‖) ∧
      (∀ w, holeChart 1 w = (z : OnePoint ℂ) → ‖w‖ ≤ ε 1 → ‖κ z‖ ≤ 1 / 4) ∧
      (∀ w, holeChart 2 w = (z : OnePoint ℂ) → ‖w‖ ≤ ε 2 → ‖κ z - c‖ ≤ 1 / 4) := by
    intro z
    refine ⟨fun w hw hn => ?_, fun w hw hn => ?_, fun w hw hn => ?_⟩
    · by_cases hw0 : w = 0
      · simp [holeChart, hw0] at hw
      simp only [holeChart, Matrix.cons_val_zero,
        sphereInv_coe_of_ne ((map_ne_zero _).2 hw0), OnePoint.coe_eq_coe] at hw
      rw [(hκ z).1, ← hw, norm_inv, Complex.norm_conj]
      exact inv_anti₀ (norm_pos_iff.2 hw0) hn
    · simp only [holeChart, Matrix.cons_val_one, Matrix.cons_val_zero, OnePoint.coe_eq_coe] at hw
      rw [(hκ z).2.1, ← hw, Complex.norm_conj]
      exact hn
    · simp only [holeChart, Matrix.cons_val, OnePoint.coe_eq_coe, ← hc] at hw
      rw [(hκ z).2.2, ← hw, add_sub_cancel_left, Complex.norm_conj]
      exact hn
  have hd' : ∀ z : ℂ, (2 ≤ ‖κ z‖ → ∃ w, holeChart 0 w = (z : OnePoint ℂ) ∧ ‖w‖ ≤ ε 0) ∧
      (‖κ z‖ ≤ 1 / 4 → ∃ w, holeChart 1 w = (z : OnePoint ℂ) ∧ ‖w‖ ≤ ε 1) ∧
      (‖κ z - c‖ ≤ 1 / 4 → ∃ w, holeChart 2 w = (z : OnePoint ℂ) ∧ ‖w‖ ≤ ε 2) := by
    intro z
    refine ⟨fun hn => ?_, fun hn => ⟨starRingEnd ℂ z, by simp [holeChart],
      hconj.2 ((hκ z).2.1.1 hn)⟩, fun hn => ⟨starRingEnd ℂ (z - c), by simp [holeChart, ← hc],
      hconj.2 ((hκ z).2.2.1 hn)⟩⟩
    have hzn : (ε 0)⁻¹ ≤ ‖z‖ := (hκ z).1.1 hn
    have hzp : 0 < ‖z‖ := (inv_pos.2 (hεpos 0)).trans_le hzn
    refine ⟨starRingEnd ℂ z⁻¹, ?_, ?_⟩
    · simp [holeChart, sphereInv_coe_of_ne (inv_ne_zero (norm_pos_iff.1 hzp))]
    · rw [Complex.norm_conj, norm_inv]
      exact inv_le_of_inv_le₀ (hεpos 0) hzn
  have hmem : ∀ {b}, b ∈ f '' holedAnnulus 1 ↔
      ∃ z : ℂ, h b = (z : OnePoint ℂ) ∧ κ z ∈ holedAnnulus 1 := by
    intro b
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨κ.symm w, by simp [f], by simpa using hw⟩
    · rintro ⟨z, hz, hw⟩
      exact ⟨κ z, hw, h.injective (by simp [f, hz])⟩
  have hreg : MapsTo f (holedAnnulus 1) S.regularPart := by
    intro w hw
    by_contra hb
    obtain ⟨z, hz, hzP⟩ := hmem.1 (mem_image_of_mem f hw)
    obtain ⟨h2, h4, h4'⟩ := mem_holedAnnulus_one.1 hzP
    rcases hirr _ hb with e' | e' | e' <;> rw [hz] at e'
    · obtain rfl : z = 0 := OnePoint.coe_injective e'
      have := (hκ 0).2.1.2 (by simpa using (hεpos 1).le)
      have h5 : ‖κ 0‖ = 1 / 4 := le_antisymm this h4
      obtain ⟨u, hu⟩ : ∃ u : Circle, κ 0 = ((1 / 4 : ℝ) : ℂ) * u := by
        refine ⟨⟨κ 0 / ((1 / 4 : ℝ) : ℂ), ?_⟩, ?_⟩
        · show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, h5, Complex.norm_real]
          norm_num
        · show κ 0 = _ * (κ 0 / _)
          rw [mul_div_cancel₀ _ (by norm_num)]
      rw [← (hκc u).2.1] at hu
      have h6 := congrArg norm (κ.injective hu)
      rw [norm_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hεpos 1).le] at h6
      exact (hεpos 1).ne h6
    · obtain rfl : z = c := OnePoint.coe_injective e'
      have := (hκ c).2.2.2 (by simpa [← hc] using (hεpos 2).le)
      have h5 : ‖κ c - c‖ = 1 / 4 := le_antisymm this h4'
      obtain ⟨u, hu⟩ : ∃ u : Circle, κ c = c + ((1 / 4 : ℝ) : ℂ) * u := by
        refine ⟨⟨(κ c - c) / ((1 / 4 : ℝ) : ℂ), ?_⟩, ?_⟩
        · show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, h5, Complex.norm_real]
          norm_num
        · show κ c = c + _ * ((κ c - c) / _)
          rw [mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
      rw [← (hκc u).2.2] at hu
      have h6 := κ.injective hu
      rw [left_eq_add, mul_eq_zero] at h6
      rcases h6 with h6 | h6
      · exact (hεpos 2).ne' (Complex.ofReal_eq_zero.1 h6)
      · exact Circle.coe_ne_zero u h6
    · exact OnePoint.coe_ne_infty z e'
  obtain ⟨j, hj, hjp, hjr⟩ := S.exists_product_pants o hf hfi.injOn hreg
  -- the boundary circles
  have hβ : ∀ (i : Fin 3) (u : Circle), holeChart i (((ε i : ℝ) : ℂ) * u) =
      ((κ.symm (boundaryCircle 1 i u : ℂ) : ℂ) : OnePoint ℂ) := by
    intro i u
    fin_cases i
    · have hne : ((ε 0 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (hεpos 0).ne') (Circle.coe_ne_zero _)
      show sphereInv ((starRingEnd ℂ (((ε 0 : ℝ) : ℂ) * u) : ℂ) : OnePoint ℂ) =
        ((κ.symm (boundaryCircle 1 0 u : ℂ) : ℂ) : OnePoint ℂ)
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, sphereInv_coe_of_ne hne,
        show (boundaryCircle 1 0 u : ℂ) = ((2 : ℝ) : ℂ) * u from rfl,
        ← (hκc u).1, Homeomorph.symm_apply_apply]
      simp [mul_comm]
    · show ((starRingEnd ℂ (((ε 1 : ℝ) : ℂ) * u) : ℂ) : OnePoint ℂ) =
        ((κ.symm (boundaryCircle 1 1 u : ℂ) : ℂ) : OnePoint ℂ)
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        show (boundaryCircle 1 1 u : ℂ) = ((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) from rfl,
        ← (hκc u⁻¹).2.1, Homeomorph.symm_apply_apply]
    · show ((((3 / 4 : ℝ) : ℂ) + starRingEnd ℂ (((ε 2 : ℝ) : ℂ) * u) : ℂ) : OnePoint ℂ) =
        ((κ.symm (boundaryCircle 1 2 u : ℂ) : ℂ) : OnePoint ℂ)
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
        show (boundaryCircle 1 2 u : ℂ) =
          holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) from rfl,
        holeCentre_one, show (1 / (4 * ((1 : ℕ) : ℝ))) = 1 / 4 by norm_num,
        ← (hκc u⁻¹).2.2, Homeomorph.symm_apply_apply]
  have hf' : ∀ (i : Fin 3) u, h (f (boundaryCircle 1 i u)) = holeChart i (((ε i : ℝ) : ℂ) * u) :=
    fun i u => by simp [f, hβ]
  -- a disc meets the pants in its circle
  have hmeet : ∀ i a, ‖a.1‖ ≤ 1 → S.fibreMk (φ i a) ∈ f '' holedAnnulus 1 → ‖a.1‖ = 1 := by
    intro i a ha hP
    obtain ⟨z, hz, hzP⟩ := hmem.1 hP
    obtain ⟨g2, g4, g4'⟩ := mem_holedAnnulus_one.1 hzP
    set w := e (discMap 0 (ρ i) (tubeProj (p i) (q i) a)) with hw
    have hwn : ‖w‖ ≤ ε i := (hle1 i _).2 (by
      rw [norm_tubeProj]; exact pow_le_one₀ (norm_nonneg _) ha)
    have hwz : holeChart i w = (z : OnePoint ℂ) := by rw [hw, ← hφp, hz]
    -- the point lies on the circle of the model
    have key : ∃ u : Circle, boundaryCircle 1 i u = ⟨κ z, hzP⟩ := by
      fin_cases i
      · have h5 : ‖κ z‖ = 2 := le_antisymm g2 ((hd z).1 w hwz hwn)
        refine ⟨⟨κ z / ((2 : ℝ) : ℂ), ?_⟩, Subtype.ext ?_⟩
        · show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, h5, Complex.norm_real]
          norm_num
        · show ((2 : ℝ) : ℂ) * (κ z / ((2 : ℝ) : ℂ)) = κ z
          rw [mul_div_cancel₀ _ (by norm_num)]
      · have h5 : ‖κ z‖ = 1 / 4 := le_antisymm ((hd z).2.1 w hwz hwn) g4
        obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = κ z / ((1 / 4 : ℝ) : ℂ) := by
          refine ⟨⟨_, ?_⟩, rfl⟩
          show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, h5, Complex.norm_real]
          norm_num
        refine ⟨v⁻¹, Subtype.ext ?_⟩
        show ((1 / 4 : ℝ) : ℂ) * ((v⁻¹⁻¹ : Circle) : ℂ) = κ z
        rw [inv_inv, hv, mul_div_cancel₀ _ (by norm_num)]
      · have h5 : ‖κ z - c‖ = 1 / 4 := le_antisymm ((hd z).2.2 w hwz hwn) g4'
        obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = (κ z - c) / ((1 / 4 : ℝ) : ℂ) := by
          refine ⟨⟨_, ?_⟩, rfl⟩
          show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, h5, Complex.norm_real]
          norm_num
        refine ⟨v⁻¹, Subtype.ext ?_⟩
        show holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((v⁻¹⁻¹ : Circle) : ℂ) = κ z
        rw [inv_inv, hv, holeCentre_one, show (1 / (4 * ((1 : ℕ) : ℝ))) = 1 / 4 by norm_num,
          ← hc, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
    obtain ⟨u, hu⟩ := key
    have h6 : w = ((ε i : ℝ) : ℂ) * u := (isOpenEmbedding_holeChart i).injective (by
      rw [hwz, hβ, hu, Homeomorph.symm_apply_apply])
    have h7 : ε i ≤ ‖w‖ := le_of_eq (by
      rw [h6, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hεpos i).le])
    have h8 := (hge1 i _).1 h7
    rw [norm_tubeProj] at h8
    exact le_antisymm ha ((one_le_pow_iff_of_nonneg (norm_nonneg _) (hφ i).ne_zero).1 h8)
  have hfill : ∀ i : Fin 3, ∃ (r : ℚ) (G : closedBall (0 : ℂ) 1 × Circle → M), r.den = q i ∧
      ((q i : ℤ) ∣ r.num * p i - 1 ∨ (q i : ℤ) ∣ r.num * p i + 1) ∧
      IsClosedEmbedding G ∧ range G = φ i '' {a | ‖a.1‖ ≤ 1} ∧
      range j ∩ range G = j '' {x | x.1 ∈ range (boundaryCircle 1 i)} ∧
      G '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range (boundaryCircle 1 i)} ∧
      ∀ t, G (solidTorusMeridian t) = j (slopeCurve (boundaryCircle 1 i) r t) := fun i =>
    S.exists_holeFilling (hφ i) hj hjp hjr hfi.injOn
      (fun z w => h.injective (by
        rw [hφp, hf', ← heu]
        congr 3))
      (hmeet i) fun u m hm => (hdisc i m).2 ⟨((ε i : ℝ) : ℂ) * u, le_of_eq (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hεpos i).le]), by rw [show S.fibreMk m = _ from hm, hf']⟩
  choose r G hrq hnum hGc hGr hGj hGT hGm using hfill
  have hdisj : ∀ i k, i ≠ k → Disjoint (range (G i)) (range (G k)) := by
    intro i k hik
    rw [Set.disjoint_left]
    intro m hmi hmk
    rw [hGr, hdisc] at hmi hmk
    obtain ⟨w, hw, hwm⟩ := hmi
    obtain ⟨w', hw', hwm'⟩ := hmk
    rcases eq_or_ne (h (S.fibreMk m)) ∞ with hb | hb
    · -- only the first chart reaches the point at infinity
      have key : ∀ (i : Fin 3) (w : ℂ), holeChart i w = ∞ → i = 0 := fun i w hi => by
        fin_cases i
        · rfl
        · exact (OnePoint.coe_ne_infty _ hi).elim
        · exact (OnePoint.coe_ne_infty _ hi).elim
      exact hik ((key i w (hwm.symm.trans hb)).trans (key k w' (hwm'.symm.trans hb)).symm)
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hb
      rw [← hz] at hwm hwm'
      have key : ∀ (i : Fin 3) (w : ℂ), ‖w‖ ≤ ε i → holeChart i w = (z : OnePoint ℂ) →
          (i = 0 ∧ 2 ≤ ‖κ z‖) ∨ (i = 1 ∧ ‖κ z‖ ≤ 1 / 4) ∨ (i = 2 ∧ ‖κ z - c‖ ≤ 1 / 4) :=
        fun i w hw hi => by
          fin_cases i
          · exact Or.inl ⟨rfl, (hd z).1 w hi hw⟩
          · exact Or.inr (Or.inl ⟨rfl, (hd z).2.1 w hi hw⟩)
          · exact Or.inr (Or.inr ⟨rfl, (hd z).2.2 w hi hw⟩)
      have hcn : ‖c‖ = 3 / 4 := by rw [hc, Complex.norm_real]; norm_num
      have t1 := norm_sub_norm_le (κ z) c
      have t2 := norm_sub_le (κ z) (κ z - c)
      rw [sub_sub_cancel] at t2
      rcases key i w hw hwm.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases key k w' hw' hwm'.symm with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
        first
          | exact hik (e1.trans d1.symm)
          | linarith
  have hcover : range j ∪ ⋃ i, range (G i) = univ := by
    refine eq_univ_of_forall fun m => ?_
    have hG : ∀ i w, ‖w‖ ≤ ε i → h (S.fibreMk m) = holeChart i w → m ∈ ⋃ i, range (G i) :=
      fun i w hw hm => mem_iUnion.2 ⟨i, by rw [hGr, hdisc]; exact ⟨w, hw, hm⟩⟩
    rcases eq_or_ne (h (S.fibreMk m)) ∞ with hb | hb
    · refine Or.inr (hG 0 0 (by simpa using (hεpos 0).le) ?_)
      simp [hb, holeChart]
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hb
      by_cases hzP : κ z ∈ holedAnnulus 1
      · exact Or.inl (by rw [hjr]; exact hmem.2 ⟨z, hz.symm, hzP⟩)
      · simp only [mem_holedAnnulus_one, ← hc, not_and_or, not_le] at hzP
        rcases hzP with hn | hn | hn
        · obtain ⟨w, hw, hwn⟩ := (hd' z).1 hn.le
          exact Or.inr (hG 0 w hwn (hz.symm.trans hw.symm))
        · obtain ⟨w, hw, hwn⟩ := (hd' z).2.1 hn.le
          exact Or.inr (hG 1 w hwn (hz.symm.trans hw.symm))
        · obtain ⟨w, hw, hwn⟩ := (hd' z).2.2 hn.le
          exact Or.inr (hG 2 w hwn (hz.symm.trans hw.symm))
  -- a copy in the lowest universe
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine ⟨r, isSeifertManifold_three_of_gluing ⟨hj, hGc, hdisj, hcover, hGj, hGT, hGm⟩,
    fun i => ⟨p i, φ i, (hrq i).symm ▸ hφ i, h.injective ?_, by rw [hrq]; exact hnum i⟩⟩
  rw [hφp, (tubeProj_eq_zero_iff (hφ i).ne_zero).2 rfl, discMap_zero,
    show e 0 = 0 by simp [e, discMap_zero]]
  fin_cases i
  · simp [hxi, holeChart]
  · simp [hx, holeChart]
  · simp [hy, holeChart, ← hc]

/-- **Seifert invariants over the sphere.**  A closed oriented 3-manifold with a Seifert
fibration whose space of fibres is the sphere, with at most three irregular points, is a Seifert
manifold `M(0, 0; r₁, r₂, r₃)`; with three, the denominators are at least `2`. -/
theorem SeifertFibration.exists_isSeifertManifold_of_sphere (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (hB : Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ))
    (hle : S.regularPartᶜ.encard ≤ 3) :
    ∃ r : List ℚ, r.length = 3 ∧ IsSeifertManifold 0 0 r M ∧
      (S.regularPartᶜ.encard = 3 → ∀ x ∈ r, 2 ≤ x.den) := by
  obtain ⟨h₀⟩ := hB
  -- three points that contain the irregular ones
  have h3 : (3 : ℕ∞) ≤ (univ : Set (Quotient S.fibres)).encard := by
    have h : ({h₀.symm ((0 : ℂ) : OnePoint ℂ), h₀.symm ((1 : ℂ) : OnePoint ℂ), h₀.symm ∞} :
        Set (Quotient S.fibres)).encard = 3 :=
      Set.encard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    exact h ▸ Set.encard_le_encard (subset_univ _)
  obtain ⟨T, hTsub, -, hT⟩ := Set.exists_superset_subset_encard_eq (subset_univ _) hle h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hT
  obtain ⟨r, hr, htube⟩ := S.exists_isSeifertManifold_of_three o h₀ (x := ![z, x, y])
    (fun i i' => by fin_cases i <;> fin_cases i' <;> simp [hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz,
      Ne.symm hyz])
    (hTsub.trans (by simp [Matrix.range_cons, Set.insert_subset_iff]))
  refine ⟨[r 0, r 1, r 2], rfl, hr, fun h3' x' hx' => ?_⟩
  -- the orders of three irregular points
  have hT' : S.regularPartᶜ = {x, y, z} :=
    ((Set.toFinite ({x, y, z} : Set (Quotient S.fibres))).subset hTsub).eq_of_subset_of_encard_le
      hTsub
      (by rw [h3', hT])
  have hq : ∀ i, 2 ≤ (r i).den := by
    intro i
    obtain ⟨p, φ, hφ, hφx, -⟩ := htube i
    by_contra hq
    have hq1 : (r i).den = 1 := by have := hφ.ne_zero; omega
    have hreg0 := (hq1 ▸ hφ : S.IsTube p 1 φ).mem_regularPart ((0 : ℂ), (1 : Circle))
    rw [hφx] at hreg0
    have hmem' : ![z, x, y] i ∈ S.regularPartᶜ := by
      rw [hT']
      fin_cases i <;> simp
    exact hmem' hreg0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl | rfl <;> exact hq _

end Manifold3
