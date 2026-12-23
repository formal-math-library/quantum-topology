/-
The meridian of a knot of the 3-sphere in the Wirtinger group of a code.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.Menasco.FreeConjugacy
import Canon.Bridge.Proofs.Knot.Menasco.LinkMeridians
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The meridian of a knot in the Wirtinger group of a code

The group of a knot of the 3-sphere is the Wirtinger group of each of its codes, and the generators
of the code are conjugate to the meridian or to its inverse: a small loop about the knot is a power
of a generator, and the meridian generates the first homology.

## Main results

* `Knot.exists_mulEquiv_wirtingerGroup_of_isPeripheralPair`
* `Canon.UnorientedDiagram.Represents.exists_isDiagramOf`
-/

noncomputable section

open Set Filter Topology FundamentalGroup
open scoped Manifold

/-- An unoriented diagram of a knot or link of space is that of an oriented code of the link. -/
theorem Canon.UnorientedDiagram.Represents.exists_isDiagramOf {n : ℕ} {U : UnorientedDiagram}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : U.Represents L.toPeriodOne) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧
      (P.toLinkDiagram o).toUnorientedDiagram.IsIso U := by
  obtain ⟨D, hD, r, hr⟩ := id h
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_toLinkDiagram_isIso_of_represents hr
  have hU : P.toUnoriented.IsIso U :=
    ((Diagram.PD.isIso_toLinkDiagram_toUnoriented P o).symm.trans hP.toUnoriented).trans hD
  obtain ⟨o', ho'⟩ := Diagram.PD.exists_isDiagramOf_iff_represents.2 (h.of_isIso hU.symm)
  exact ⟨P, o', ho', (Diagram.PD.isIso_toLinkDiagram_toUnoriented P o').trans hU⟩

namespace Knot

open Canon Diagram

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}

/-- **The meridian among the generators of Wirtinger.**  The group of a knot of the 3-sphere is the
Wirtinger group of a code of the knot, and each generator of the code is conjugate to the meridian
or to its inverse. -/
theorem exists_mulEquiv_wirtingerGroup_of_isPeripheralPair (hD : P.IsDiagramOf o K)
    {x : K.toSphere.complement} {μ ℓ : FundamentalGroup K.toSphere.complement x}
    (hp : IsPeripheralPair K.toSphere μ ℓ) :
    ∃ F : (P.toLinkDiagram o).WirtingerGroup ≃* FundamentalGroup K.toSphere.complement x,
      ∀ y, IsConj (F ((P.toLinkDiagram o).arcGen y)) μ ∨
        IsConj (F ((P.toLinkDiagram o).arcGen y)) μ⁻¹ := by
  obtain ⟨T, -, -, c, hμ, -⟩ := hp
  obtain ⟨χ, hχ, -⟩ := Link.exists_monoidHom_meridianClass T 0
  obtain ⟨u, E, m, -, hgen, -, hpow, -⟩ := hD.exists_meridianClasses
  -- into the sphere
  have hAC : ∀ z, stereoInv z ∈ K.toSphere.carrier ↔ z ∈ K.carrier := fun z => by
    rw [Link.carrier_toSphere]
    exact ⟨fun ⟨z', hz', h⟩ => stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have hpole : spherePole ∉ K.toSphere.carrier := by
    rw [Link.carrier_toSphere]
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let ι : C(K.complement, K.toSphere.complement) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hpc : PathConnectedSpace K.toSphere.complement :=
    K.toSphere.pathConnectedSpace_complement_sphere
  have : PathConnectedSpace ↥(K.toSphere.carrierᶜ) := hpc
  have hpc₀ := K.pathConnectedSpace_complement
  let F₀ : FundamentalGroup K.complement u ≃* FundamentalGroup K.toSphere.complement (ι u) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι u)
      (map_bijective_of_coe_eq_stereoInv K.toSphere.isClosed_carrier hpole hAC ι (fun _ => rfl) u)
  let q : Path (ι u) x := hpc.somePath _ _
  let F := (E.symm.trans F₀).trans (fundamentalGroupMulEquivOfPath q)
  -- a small loop of the tube
  obtain ⟨N, hN, hNk⟩ := hpow 0 (K 0 0) (mem_range_self 0)
  have hcont : Continuous fun w : ℂ => T 0 (0, w) :=
    (T.contMDiff 0).continuous.comp (by fun_prop)
  have hev : ∀ᶠ w : ℂ in 𝓝 0, T 0 (0, w) ∈ stereoInv '' N := by
    refine hcont.continuousAt.eventually_mem ?_
    rw [T.core 0 0]
    exact isOpenEmbedding_stereoInv.isOpenMap.image_mem_nhds hN
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff.1 hev
  have hr2 : 0 < r / 2 := half_pos hr
  choose γ₀ hγN hγ using fun z : _root_.Circle => hrN (y := ((r / 2 : ℝ) : ℂ) * z) (by
    rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr2]
    exact half_lt_self hr)
  let γ : C(_root_.Circle, K.complement) :=
    ⟨fun z => ⟨γ₀ z, fun hz => T.mem_complement 0 0 (w := ((r / 2 : ℝ) : ℂ) * z)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hr2.ne') (Circle.coe_ne_zero z))
        (hγ z ▸ (hAC _).2 hz)⟩,
      (isOpenEmbedding_stereoInv.isEmbedding.continuous_iff.2 (by
        rw [show stereoInv ∘ γ₀ = fun z : _root_.Circle => T 0 (0, ((r / 2 : ℝ) : ℂ) * z) from
          funext hγ]
        exact hcont.comp (by fun_prop))).subtype_mk _⟩
  obtain ⟨k, hk⟩ := hNk γ hγN
  -- the meridian of the tube
  let β : C(_root_.Circle, K.toSphere.complement) :=
    ⟨fun z => ⟨T 0 (0, (z : ℂ)), T.mem_complement 0 0 (Circle.coe_ne_zero z)⟩,
      (hcont.comp (by fun_prop)).subtype_mk _⟩
  have hβ : β.Homotopic (ι.comp γ) := by
    have hpos : ∀ t : unitInterval, 0 < 1 - (t : ℝ) + t * (r / 2) := fun t => by
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [h]; linarith
      · have := mul_nonneg t.2.1 hr2.le
        linarith
    refine ⟨⟨⟨fun p => ⟨T 0 (0, ((1 - (p.1 : ℝ) + p.1 * (r / 2) : ℝ) : ℂ) * p.2),
      T.mem_complement 0 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos p.1).ne')
        (Circle.coe_ne_zero _))⟩, (hcont.comp (by fun_prop)).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · simp [β]
    · simpa [ι, γ] using (hγ z).symm
  have hβk : IsFreelyConj β ((F (E (m 0))) ^ k) := by
    have e : F (E (m 0)) = fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι u (m 0)) :=
      congrArg (fun g => fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι u g))
        (E.symm_apply_apply _)
    rw [e, ← map_zpow, ← map_zpow]
    exact ((hk.map ι (hpc₀.somePath _ _)).of_homotopic hβ).transfer q
  have hβμ : IsFreelyConj β μ := by
    have h : fundamentalGroupMulEquivOfPath c (curveClass β) = μ := by
      rw [← hμ]
      congr 1
      refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) (Path.ext (funext fun s =>
        Subtype.ext ?_))
      show T 0 (0, ((Circle.exp (2 * Real.pi * s) : _root_.Circle) : ℂ)) =
        T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))
      simp [Circle.coe_exp]
    exact h ▸ isFreelyConj_self β c
  have hconj : IsConj (F (E (m 0)) ^ k) μ := hβk.isConj hβμ
  have key := isConj_or_isConj_inv_of_zpow hconj
    (χ.comp (fundamentalGroupMulEquivOfPath c).symm.toMonoidHom) (by
      rw [← hμ]
      simpa using hχ)
  refine ⟨F, fun y => ?_⟩
  obtain ⟨i, hi⟩ := hgen y
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hy : IsConj (F ((P.toLinkDiagram o).arcGen y)) (F (E (m 0))) :=
    F.toMonoidHom.map_isConj hi.symm
  rcases key with h | h
  · exact .inl (hy.trans h)
  · obtain ⟨a, ha⟩ := isConj_iff.1 h
    exact .inr (hy.trans (isConj_iff.2 ⟨a, by rw [← ha]; group⟩))

end Knot

end
