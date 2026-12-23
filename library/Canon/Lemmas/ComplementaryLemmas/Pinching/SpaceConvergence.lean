/-
Quadrilaterals times an interval with a short strip are close to the two triangles.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Comparison
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceStructure

/-!
# Convergence to the pinched slab

Kleinian structures without nodes on the slab, in which the strip between two opposite mirrors gets
narrower and narrower, converge to the structure that has this strip as its node, although the strip
cuts the slab into two pieces.

## Main results

* `Pinching.exists_space_isClose`: a slab with a narrow strip is close to the pinched one.
* `Pinching.exists_tendsto_spacePinched`: the convergence.
-/

open Set Topology Filter UpperHalfPlane Matrix Hyperboloid OrbifoldWithBoundary
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- The identity of the slab is isotopic to the identity. -/
theorem isIsotopicToId_slab : Slab.orbifold.IsIsotopicToId id :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => rfl, fun _ =>
    ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, fun _ => ⟨MulEquiv.refl _⟩⟩⟩

/-- The points over the hull in the pinched slab and in a slab without nodes. -/
theorem spaceUnpinched_homeo_eq (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (he : IsMarking σ k e)
    (s : Bool) (p : triangle.chamber) (q : (quadrilateral k hk).chamber)
    (h : e (chamberHomeoQuad k hk q) = toRegion s p) :
    ((spaceUnpinched hσ hk hσ' he).homeo
      ⟨(), (isIdealPolygon_quadrilateral hk).hullPoint q⟩ : Slab) =
      spacePinched.homeo ⟨s, isIdealPolygon_triangle.hullPoint p⟩ := by
  refine ((isIdealPolygon_quadrilateral hk).spaceHomeo_hullPoint (quadrilateralHomeo hk e) ()
    q).trans (Eq.trans ?_ (isIdealPolygon_triangle.spaceHomeo_hullPoint triangleHomeo s p).symm)
  exact Prod.ext (congrArg regionHomeo h) rfl

/-- **A slab with a narrow strip is close to the pinched slab.** -/
theorem exists_space_isClose {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hσ : 0 < Real.sinh (ε₀ / 2))
    (hσ' : Real.sinh (ε₀ / 2) ≤ 1 / 4) : ∃ k₀ > 0, ∀ (k : ℝ) (hk : 0 < k), k ≤ k₀ →
      ∀ (e : Quad k ≃ₜ Region) (he : IsMarking (Real.sinh (ε₀ / 2)) k e), ∀ ε, ε₀ ≤ ε →
      spacePinched.IsClose ε (spaceUnpinched hσ hk hσ' he) := by
  obtain ⟨k₀, hk₀, h⟩ := exists_dist_le hσ hσ' hε₀
  refine ⟨min k₀ (1 / 2), lt_min hk₀ (by norm_num), ?_⟩
  intro k hk hkk e he ε hεε
  have hk1 := hkk.trans (min_le_left _ _)
  have hk2 := hkk.trans (min_le_right _ _)
  have hε : 0 ≤ ε := hε₀.le.trans hεε
  have hs : Real.sinh (ε₀ / 2) ≤ Real.sinh (ε / 2) := Real.sinh_le_sinh.2 (by linarith)
  have ex : ∀ s p, ∃ q, e (chamberHomeoQuad k hk q) = toRegion s p := fun s p =>
    ⟨(chamberHomeoQuad k hk).symm (e.symm (toRegion s p)), by simp⟩
  have rep : ∀ s p b, ((spaceUnpinched hσ hk hσ' he).homeo b : Slab) =
      id (spacePinched.homeo ⟨s, isIdealPolygon_triangle.hullPoint p⟩ : Slab) →
      ∃ q, e (chamberHomeoQuad k hk q) = toRegion s p ∧
        b = ⟨(), (isIdealPolygon_quadrilateral hk).hullPoint q⟩ := fun s p b hb => by
    obtain ⟨q, hq⟩ := ex s p
    exact ⟨q, hq, (spaceUnpinched hσ hk hσ' he).homeo.injective (Subtype.ext (hb.trans
      (spaceUnpinched_homeo_eq hσ hk hσ' he s p q hq).symm))⟩
  refine ⟨id, isIsotopicToId_slab, fun a ha => ?_, fun a₀ ha₀ => ?_⟩
  · obtain ⟨s, p, rfl, -⟩ := (isIdealPolygon_triangle.exists_finite_closure_iff hε a).1 ha
    obtain ⟨q, hq⟩ := ex s p
    exact ⟨_, spaceUnpinched_homeo_eq hσ hk hσ' he s p q hq⟩
  · obtain ⟨s, p₀, rfl, -⟩ := (isIdealPolygon_triangle.exists_finite_closure_iff hε a₀).1 ha₀
    refine ⟨range (Sigma.mk s), isOpen_range_sigmaMk.mem_nhds ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨a', rfl⟩, ha'⟩ b b' hb hb'
    obtain ⟨t, p, hp, hthick⟩ := (isIdealPolygon_triangle.exists_finite_closure_iff hε _).1 ha
    obtain ⟨t', p', hp', hthick'⟩ :=
      (isIdealPolygon_triangle.exists_finite_closure_iff hε _).1 ha'
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hp
    obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.1 hp'
    obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hp'
    obtain ⟨q, hq, rfl⟩ := rep _ _ _ hb
    obtain ⟨q', hq', rfl⟩ := rep _ _ _ hb'
    obtain ⟨h1, h2⟩ := h k hk hk1 hk2 e he _ p p' q q' hq hq'
      ((he.thick_iff hσ hk hk2 hq).1 fun i j hij => (hthick i j hij).imp hs.trans hs.trans)
      ((he.thick_iff hσ hk hk2 hq').1 fun i j hij => (hthick' i j hij).imp hs.trans hs.trans)
    have key : ∀ {x y z w : ℍ}, dist x y ≤ Real.exp ε₀ * dist z w →
        edist x y ≤ ENNReal.ofReal (Real.exp ε) * edist z w := fun hxy => by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal (hxy.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hεε) dist_nonneg))
    have e1 := isIdealPolygon_triangle.iInf_hyperbolicDist_eq s p p'
    have e2 := (isIdealPolygon_quadrilateral hk).iInf_hyperbolicDist_eq () q q'
    exact ⟨(e2.trans_le (key h1)).trans_eq (congrArg _ e1.symm),
      (e1.trans_le (key h2)).trans_eq (congrArg _ e2.symm)⟩

/-- **A strip that cuts the slab into two pieces can be pinched**: the pinched slab is the limit of
structures without nodes. -/
theorem exists_tendsto_spacePinched :
    ∃ K : ℕ → Slab.orbifold.KleinianStructureWithNodes, (∀ n, (K n).nodes = ∅) ∧
      Tendsto (fun n => (Quot.mk _ (K n) : nodalKleinianSpace Slab.orbifold)) atTop
        (@nhds _ (nodalKleinianSpace.topology Slab.orbifold) (Quot.mk _ spacePinched)) := by
  have h0 : ∀ n : ℕ, 0 < ((n : ℝ) + 4)⁻¹ := fun n => by positivity
  have hε : ∀ n : ℕ, 0 < 2 * Real.arsinh ((n : ℝ) + 4)⁻¹ := fun n =>
    mul_pos two_pos (Real.arsinh_pos_iff.2 (h0 n))
  have h1 : ∀ n : ℕ, Real.sinh (2 * Real.arsinh ((n : ℝ) + 4)⁻¹ / 2) = ((n : ℝ) + 4)⁻¹ :=
    fun n => by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  have hσ : ∀ n : ℕ, 0 < Real.sinh (2 * Real.arsinh ((n : ℝ) + 4)⁻¹ / 2) := fun n => by
    rw [h1]
    exact h0 n
  have hσ' : ∀ n : ℕ, Real.sinh (2 * Real.arsinh ((n : ℝ) + 4)⁻¹ / 2) ≤ 1 / 4 := fun n => by
    rw [h1, ← one_div]
    exact one_div_le_one_div_of_le four_pos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  choose k₀ hk₀ h using fun n => exists_space_isClose (hε n) (hσ n) (hσ' n)
  have hk : ∀ n, 0 < min (k₀ n) (Real.sinh (2 * Real.arsinh ((n : ℝ) + 4)⁻¹ / 2) ^ 2 / 100) :=
    fun n => lt_min (hk₀ n) (div_pos (pow_pos (hσ n) 2) (by norm_num))
  choose e he using fun n => exists_isMarking (hσ n) (hk n)
    ((le_div_iff₀' (by norm_num)).1 (min_le_right _ _)) (hσ' n)
  refine ⟨fun n => spaceUnpinched (hσ n) (hk n) (hσ' n) (he n), fun _ => rfl, ?_⟩
  let _ := nodalKleinianSpace.topology Slab.orbifold
  have h2 : Tendsto (fun n => (Quot.mk _ (spaceUnpinched (hσ n) (hk n) (hσ' n) (he n)) :
      nodalKleinianSpace Slab.orbifold)) atTop (⨅ ε > (0 : ℝ), 𝓟 {b | ∃ K₁ K₂,
        Quot.mk _ K₁ = (Quot.mk _ spacePinched : nodalKleinianSpace Slab.orbifold) ∧
          Quot.mk _ K₂ = b ∧ K₁.IsClose ε K₂}) := by
    refine tendsto_iInf.2 fun ε => tendsto_iInf.2 fun hε' => tendsto_principal.2 ?_
    have h3 : Tendsto (fun n : ℕ => 2 * Real.arsinh ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) := by
      have h4 := ((Real.continuous_arsinh.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (4 : ℝ) tendsto_natCast_atTop_atTop))).const_mul 2
      rwa [Real.arsinh_zero, mul_zero] at h4
    filter_upwards [h3.eventually_lt_const hε'] with n hn
    exact ⟨_, _, rfl, rfl, h n _ (hk n) (min_le_left _ _) (e n) (he n) ε hn.le⟩
  exact h2.trans (le_nhds_iff.2 fun s hs hs' => hs' _ hs)

end ComplementaryLemmas.Pinching
