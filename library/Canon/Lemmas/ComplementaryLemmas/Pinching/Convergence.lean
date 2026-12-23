/-
Quadrilaterals with a short arc converge to the two triangles.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Comparison
import Canon.Lemmas.ComplementaryLemmas.Pinching.Structure

/-!
# Pinching a separating arc

Ideal quadrilaterals in which the arc between two opposite sides gets shorter and shorter converge,
in the space of the structures with nodes on the square, to the structure that consists of two ideal
triangles and has this arc as its node, although the arc separates the square.

## Main results

* `Pinching.exists_isClose`: a quadrilateral with a short arc is close to the two triangles.
* `Pinching.tendsto_unpinched`: the convergence.
-/

open Set Topology Filter UpperHalfPlane Orbifold
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- The identity is isotopic to the identity. -/
theorem isIsotopicToId_id : Square.orbifold.IsIsotopicToId id :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => rfl, fun _ =>
    ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, fun _ => ⟨MulEquiv.refl _⟩⟩⟩

/-- **A quadrilateral with a short arc is close to the two triangles.** -/
theorem exists_isClose {ε' ε : ℝ} (hε' : 0 < ε') (hσ : 0 < Real.sinh (ε' / 2))
    (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) (hε : 0 < ε) : ∃ k₀ > 0, ∀ (k : ℝ) (hk : 0 < k), k ≤ k₀ →
      ∀ (e : Quad k ≃ₜ Region) (he : IsMarking (Real.sinh (ε' / 2)) k e),
      pinched.IsClose ε' ε (unpinched hσ hk hσ' he) := by
  obtain ⟨k₀, hk₀, h⟩ := exists_dist_le hσ hσ' hε
  refine ⟨min k₀ (1 / 2), lt_min hk₀ (by norm_num), ?_⟩
  intro k hk hkk e he
  have hk1 := hkk.trans (min_le_left _ _)
  have hk2 := hkk.trans (min_le_right _ _)
  have rep1 : ∀ a : Σ i, Quotient (MulAction.orbitRel (pinched.group i) ℍ),
      ∃ (s : Bool) (p : triangle.chamber), a = ⟨s, Quotient.mk _ (p : ℍ)⟩ := fun a =>
    ⟨a.1, triangle.quotientHomeo a.2, Sigma.ext rfl (heq_of_eq
      (triangle.quotientHomeo.symm_apply_apply a.2).symm)⟩
  have rep2 : ∀ b : Σ i, Quotient (MulAction.orbitRel ((unpinched hσ hk hσ' he).group i) ℍ),
      ∃ q : (quadrilateral k hk).chamber, b = ⟨(), Quotient.mk _ (q : ℍ)⟩ := fun b =>
    ⟨(quadrilateral k hk).quotientHomeo b.2, Sigma.ext rfl (heq_of_eq
      ((quadrilateral k hk).quotientHomeo.symm_apply_apply b.2).symm)⟩
  have corr : ∀ (s : Bool) (p : triangle.chamber) (q : (quadrilateral k hk).chamber),
      ((unpinched hσ hk hσ' he).homeo ⟨(), Quotient.mk _ (q : ℍ)⟩ : Square) =
        id (pinched.homeo ⟨s, Quotient.mk _ (p : ℍ)⟩ : Square) ↔
          e (chamberHomeoQuad k hk q) = toRegion s p := fun s p q => by
    rw [id, pinched_homeo_mk, unpinched_homeo_mk, regionHomeo.injective.eq_iff]
  refine ⟨id, isIsotopicToId_id, fun a ha => ?_, fun b hb => ?_, fun a₀ ha₀ => ?_⟩
  · obtain ⟨s, p, rfl⟩ := rep1 a
    obtain ⟨q, hq⟩ : ∃ q, e (chamberHomeoQuad k hk q) = toRegion s p :=
      ⟨(chamberHomeoQuad k hk).symm (e.symm (toRegion s p)), by simp⟩
    exact ⟨⟨(), Quotient.mk _ (q : ℍ)⟩, (DisjointMirrors.forall_finite_closure_iff _ hε'.le () q).2
      ((he.thick_iff hσ hk hk2 hq).1 ((triangle.forall_finite_closure_iff hε'.le s p).1 ha)),
      (corr s p q).2 hq⟩
  · obtain ⟨q, rfl⟩ := rep2 b
    have hb' := (DisjointMirrors.forall_finite_closure_iff _ hε'.le () q).1 hb
    obtain ⟨t, -, -, -, -, h1⟩ := he.far (chamberHomeoQuad k hk q)
      (le_max_iff.2 ((thick_quadrilateral_iff hk true).1 hb').1.2.2)
    obtain ⟨⟨s, p⟩, hp⟩ := triangleHomeo.surjective ⟨regionHomeo (e (chamberHomeoQuad k hk q)),
      fun h2 => by
        rw [regionHomeo_mem_segment.1 h2, zero_mul] at h1
        exact lt_irrefl _ h1⟩
    have hq : e (chamberHomeoQuad k hk q) = toRegion s p :=
      (regionHomeo.injective (congrArg Subtype.val hp)).symm
    exact ⟨⟨s, Quotient.mk _ (p : ℍ)⟩, (triangle.forall_finite_closure_iff hε'.le s p).2
      ((he.thick_iff hσ hk hk2 hq).2 hb'), (corr s p q).2 hq⟩
  · obtain ⟨s, p₀, rfl⟩ := rep1 a₀
    refine ⟨range (Sigma.mk s), isOpen_range_sigmaMk.mem_nhds ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨a', rfl⟩, ha'⟩ b b' hb hb'
    obtain ⟨p, rfl⟩ : ∃ p : triangle.chamber, a = Quotient.mk _ (p : ℍ) :=
      ⟨triangle.quotientHomeo a, (triangle.quotientHomeo.symm_apply_apply a).symm⟩
    obtain ⟨p', rfl⟩ : ∃ p : triangle.chamber, a' = Quotient.mk _ (p : ℍ) :=
      ⟨triangle.quotientHomeo a', (triangle.quotientHomeo.symm_apply_apply a').symm⟩
    obtain ⟨q, rfl⟩ := rep2 b
    obtain ⟨q', rfl⟩ := rep2 b'
    have hq := (corr s p q).1 hb
    have hq' := (corr s p' q').1 hb'
    obtain ⟨h1, h2⟩ := h k hk hk1 hk2 e he s p p' q q' hq hq'
      ((he.thick_iff hσ hk hk2 hq).1 ((triangle.forall_finite_closure_iff hε'.le s p).1 ha))
      ((he.thick_iff hσ hk hk2 hq').1 ((triangle.forall_finite_closure_iff hε'.le s p').1 ha'))
    have e1 : quotientEDist pinched.group ⟨s, Quotient.mk _ (p : ℍ)⟩ ⟨s, Quotient.mk _ (p' : ℍ)⟩ =
        edist (p : ℍ) p' := triangle.iInf_edist_eq s p p'
    have e2 : quotientEDist (unpinched hσ hk hσ' he).group ⟨(), Quotient.mk _ (q : ℍ)⟩
        ⟨(), Quotient.mk _ (q' : ℍ)⟩ = edist (q : ℍ) q' :=
      (quadrilateral k hk).iInf_edist_eq () q q'
    have key : ∀ {x y z w : ℍ}, dist x y ≤ Real.exp ε * dist z w →
        edist x y ≤ ENNReal.ofReal (Real.exp ε) * edist z w := fun hxy => by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal hxy
    exact ⟨(e2.trans_le (key h1)).trans_eq (congrArg _ e1.symm),
      (e1.trans_le (key h2)).trans_eq (congrArg _ e2.symm)⟩

/-- **Pinching a separating arc.** Ideal quadrilaterals in which the arc between two opposite sides
gets shorter and shorter converge to the two triangles that have this arc as their node. -/
theorem tendsto_unpinched {ε' : ℝ} (hε' : 0 < ε') (hσ : 0 < Real.sinh (ε' / 2))
    (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (hk0 : Tendsto k atTop (𝓝 0)) (e : ∀ n, Quad (k n) ≃ₜ Region)
    (he : ∀ n, IsMarking (Real.sinh (ε' / 2)) (k n) (e n)) :
    Tendsto (fun n => (Quot.mk _ (unpinched hσ (hk n) hσ' (he n)) :
      nodalHyperbolicSpace Square.orbifold)) atTop
      (@nhds _ (nodalHyperbolicSpace.topology Square.orbifold ε') (Quot.mk _ pinched)) := by
  let _ := nodalHyperbolicSpace.topology Square.orbifold ε'
  have h : Tendsto (fun n => (Quot.mk _ (unpinched hσ (hk n) hσ' (he n)) :
      nodalHyperbolicSpace Square.orbifold)) atTop (⨅ ε > (0 : ℝ), 𝓟 {b | ∃ m₁ m₂,
        Quot.mk _ m₁ = (Quot.mk _ pinched : nodalHyperbolicSpace Square.orbifold) ∧
          Quot.mk _ m₂ = b ∧ m₁.IsClose ε' ε m₂}) := by
    refine tendsto_iInf.2 fun ε => tendsto_iInf.2 fun hε => tendsto_principal.2 ?_
    obtain ⟨k₀, hk₀, h⟩ := exists_isClose hε' hσ hσ' hε
    filter_upwards [hk0.eventually_lt_const hk₀] with n hn
    exact ⟨_, _, rfl, rfl, h (k n) (hk n) hn.le (e n) (he n)⟩
  exact h.trans (le_nhds_iff.2 fun s hs hs' => hs' _ hs)

/-- **A separating arc can be pinched**: the two triangles are the limit of structures without
nodes. -/
theorem exists_tendsto_pinched {ε' : ℝ} (hε' : 0 < ε') (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) :
    ∃ m : ℕ → Square.orbifold.HyperbolicStructureWithNodes, (∀ n, (m n).nodes = ∅) ∧
      Tendsto (fun n => (Quot.mk _ (m n) : nodalHyperbolicSpace Square.orbifold)) atTop
        (@nhds _ (nodalHyperbolicSpace.topology Square.orbifold ε') (Quot.mk _ pinched)) := by
  have hσ : 0 < Real.sinh (ε' / 2) := Real.sinh_pos_iff.2 (half_pos hε')
  have hk : ∀ n : ℕ, 0 < Real.sinh (ε' / 2) ^ 2 / 100 * (1 / (n + 1)) := fun n => by positivity
  have h1 : ∀ n : ℕ, 100 * (Real.sinh (ε' / 2) ^ 2 / 100 * (1 / (n + 1))) ≤
      Real.sinh (ε' / 2) ^ 2 := fun n => by
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sinh (ε' / 2)))
    linarith
  choose e he using fun n => exists_isMarking hσ (hk n) (h1 n) hσ'
  refine ⟨fun n => unpinched hσ (hk n) hσ' (he n), fun _ => rfl,
    tendsto_unpinched hε' hσ hσ' hk ?_ e he⟩
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (Real.sinh (ε' / 2) ^ 2 / 100)
  rwa [mul_zero] at h2

/-- The two triangles have thick points at infinite distance. -/
theorem exists_quotientEDist_eq_top {ε' : ℝ} (hε' : 0 < ε') (hσ' : Real.sinh (ε' / 2) ≤ 1 / 4) :
    ∃ a ∈ quotientThickPart pinched.group ε', ∃ a' ∈ quotientThickPart pinched.group ε',
      quotientEDist pinched.group a a' = ∞ := by
  have h1 : basePoint.re = 0 := by simp [basePoint, UpperHalfPlane.re]
  have h2 : basePoint.im = 2 := by simp [basePoint, UpperHalfPlane.im]
  have h0 : ∀ i, Real.sinh (ε' / 2) ≤ triangle.height i basePoint := fun i => by
    refine hσ'.trans ?_
    fin_cases i
    · show _ ≤ leftSide.height basePoint
      rw [height_leftSide, h1, h2]
      norm_num
    · show _ ≤ bottomSide.height basePoint
      rw [height_bottomSide, h1, h2]
      norm_num
    · show _ ≤ (rightSide 0).height basePoint
      rw [height_rightSide, h1, h2]
      norm_num
  obtain ⟨o, ho⟩ : ∃ o : triangle.chamber, (o : ℍ) = basePoint :=
    ⟨⟨_, triangle.openChamber_subset triangle.base_mem_openChamber⟩, rfl⟩
  have h3 : ∀ s : Bool, (⟨s, Quotient.mk _ (o : ℍ)⟩ : Σ i, Quotient (MulAction.orbitRel
      (pinched.group i) ℍ)) ∈ quotientThickPart pinched.group ε' := fun s =>
    (triangle.forall_finite_closure_iff hε'.le s o).2 fun i _ _ => Or.inl (ho ▸ h0 i)
  exact ⟨_, h3 true, _, h3 false, iInf_eq_top.2 fun i => iInf_eq_top.2 fun z => iInf_eq_top.2
    fun w => iInf_eq_top.2 fun h => Bool.noConfusion
      ((Sigma.mk.inj_iff.1 h.1).1.symm.trans (Sigma.mk.inj_iff.1 h.2).1)⟩

/-- In the quadrilateral all distances are finite. -/
theorem quotientEDist_unpinched_ne_top (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4)
    (he : IsMarking σ k e) (b b') :
    quotientEDist (unpinched hσ hk hσ' he).group b b' ≠ ∞ := by
  obtain ⟨⟨⟩, ⟨z⟩⟩ := b
  obtain ⟨⟨⟩, ⟨w⟩⟩ := b'
  exact ((iInf_le_of_le () (iInf_le_of_le z (iInf_le_of_le w (iInf_le_of_le ⟨rfl, rfl⟩ le_rfl)))
    ).trans_lt (edist_lt_top z w)).ne

end ComplementaryLemmas.Pinching
