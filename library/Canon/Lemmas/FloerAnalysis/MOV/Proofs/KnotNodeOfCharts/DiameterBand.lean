/-
A band of directions at the source which leave to the middle surface.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.Bridge.Proofs.Heegaard.SmoothSides

/-!
# A band of directions at the source

In suitable coordinates of the basin of the source no branch into a saddle leaves in a plane
through the origin.  So the directions near one great circle of this plane, seen in cone
coordinates as a strip about the first axis, all leave to the middle surface, and their feet make
an embedding of the plane in it.

## Main results

* `FloerAnalysis.MOV.exists_diameterBand`: the band.
-/

noncomputable section

open Set Function Filter Real Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon Canon.MorseDynamics

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A linear change of coordinates which sends the plane `y = 0` to the plane
`x + c y + c ^ 2 z = 0`. -/
def planeTilt (c : ℝ) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 1 - c * y 0 - c ^ 2 * y 2, y 0, y 2]
      invFun := fun x => !₂[x 1, x 0 + c * x 1 + c ^ 2 * x 2, x 2]
      map_add' := fun y z => by
        ext l; fin_cases l <;> simp
        ring
      map_smul' := fun s y => by
        ext l; fin_cases l <;> simp
        ring
      left_inv := fun y => by
        ext l; fin_cases l <;> simp
        ring
      right_inv := fun y => by
        ext l; fin_cases l <;> simp
        ring }

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- Coordinates of the basin in which every non-zero point of the plane `y = 0` leaves to the
middle surface. -/
theorem exists_isBasinMap_plane (m : H.MiddleSurface) :
    ∃ E : E3 → M.carrier, IsBasinMap H.flow H.source E ∧
      ∀ y : E3, y 1 = 0 → y ≠ 0 → E y ∈ range m.collar := by
  obtain ⟨E, hE⟩ := H.exists_isBasinChart
  obtain ⟨F, hF, hFx⟩ := LinearZeroFlow.exists_finite_branch_orbits (H := H.toLinearZeroFlow)
  have hW : {v : E3 | v ≠ 0 ∧ E v ∈ F}.Finite :=
    (hF.preimage hE.injective.injOn).subset fun v hv => hv.2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ v ∈ {v : E3 | v ≠ 0 ∧ E v ∈ F},
      v 0 + c * v 1 + c ^ 2 * v 2 ≠ 0 := by
    have hroots : ∀ v ∈ {v : E3 | v ≠ 0 ∧ E v ∈ F},
        {c : ℝ | v 0 + c * v 1 + c ^ 2 * v 2 = 0}.Finite := fun v hv => by
      open Polynomial in
      have hp : C (v 0) + C (v 1) * X + C (v 2) * X ^ 2 ≠ 0 := fun h => hv.1 <| by
        ext l
        fin_cases l
        · simpa using congrArg (Polynomial.coeff · 0) h
        · simpa using congrArg (Polynomial.coeff · 1) h
        · simpa using congrArg (Polynomial.coeff · 2) h
      refine (Polynomial.finite_setOfPred_isRoot hp).subset fun c hc => ?_
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at hc ⊢
      linear_combination hc
    obtain ⟨c, hc⟩ := (hW.biUnion hroots).exists_notMem
    exact ⟨c, fun v hv h => hc (mem_biUnion hv h)⟩
  refine ⟨E ∘ planeTilt c, hE.toIsBasinMap.comp_linearEquiv _, fun y hy1 hy0 => ?_⟩
  have hLy : planeTilt c y ≠ 0 := (planeTilt c).map_eq_zero_iff.not.2 hy0
  have hbot : Tendsto (fun t => H.flow t (E (planeTilt c y))) atBot (𝓝 H.source) :=
    hE.mem_range_iff.1 (mem_range_self _)
  have hsrc : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  rw [m.mem_range_iff]
  constructor
  · rintro (h | ⟨q, hq, hlim⟩)
    · exact hLy (hE.injective ((H.mem_zeros_zero_iff.1 h).trans hE.map_zero.symm))
    · obtain ⟨z, hz, t, ht⟩ := hFx _ q hq hlim
      have hz' : z = E (planeTilt c (exp (-t) • y)) := by
        rw [map_smul, hE.map_exp_smul, show E (planeTilt c y) = H.flow t z from ht.symm,
          H.isFlow.neg_apply]
      refine hc (planeTilt c (exp (-t) • y))
        ⟨(planeTilt c).map_eq_zero_iff.not.2 (smul_ne_zero (exp_pos _).ne' hy0), hz' ▸ hz⟩ ?_
      simp [planeTilt, hy1]
      ring
  · rintro (h | ⟨q, hq, hlim⟩)
    · exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) hsrc
        (tendsto_nhds_unique hbot (LinearZeroFlow.tendsto_atBot_self h) ▸ h)
    · exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one le_rfl hsrc
        (tendsto_nhds_unique hbot hlim ▸ hq)

/-- The coordinates of the source with a strip of directions about the first axis of cone
coordinates whose feet embed the plane in the middle surface. -/
theorem exists_diameterBand (m : H.MiddleSurface) :
    ∃ (E : E3 → M.carrier) (σ : E2 → m.surface.carrier) (τ : E2 → ℝ),
      IsBasinMap H.flow H.source E ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      ContDiff ℝ ∞ τ ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun q : E3 => m.collar (σ !₂[q 0, q 1], q 2)) ∧
      Injective (fun q : E3 => m.collar (σ !₂[q 0, q 1], q 2)) ∧
      ∀ x z : ℝ, E (Cone.coneMap !₂[z, x, 0]) = m.collar (σ !₂[x, 0], z + τ !₂[x, 0]) := by
  obtain ⟨E, hE, hplane⟩ := exists_isBasinMap_plane m
  set G : Set E3 := E ⁻¹' range m.collar
  have hG : IsOpen G := m.isLocalDiffeomorph.isOpen_range.preimage
    hE.isLocalDiffeomorph.contMDiff.continuous
  have hcone : ∀ t y, y ∈ G → exp t • y ∈ G := fun t y hy => by
    show E (exp t • y) ∈ range m.collar
    rw [hE.map_exp_smul]
    exact m.flow_mem_range hy t
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ u ∈ sphere (0 : E3) 1, |u 1| < δ → u ∈ G := by
    rcases (sphere (0 : E3) 1 \ G).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu _ => not_not.1 fun hn => h.le ⟨hu, hn⟩⟩
    obtain ⟨u₀, hu₀, hmin⟩ := ((isCompact_sphere (0 : E3) 1).diff hG).exists_isMinOn h
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).abs.continuousOn)
    refine ⟨|u₀ 1|, abs_pos.2 fun h0 => hu₀.2 (hplane u₀ h0 ?_), fun u hu hlt => ?_⟩
    · intro e
      simp [e] at hu₀
    · by_contra hn
      exact hlt.not_ge (hmin ⟨hu, hn⟩)
  set a : ℝ := δ / 4
  have ha : 0 < a := by positivity
  have hw : ∀ p : ℝ, |a * arctan p| < δ / 2 := fun p => by
    rw [abs_mul, abs_of_pos ha]
    have : |arctan p| < 2 := abs_lt.2
      ⟨by linarith [neg_pi_div_two_lt_arctan p, pi_le_four],
        by linarith [arctan_lt_pi_div_two p, pi_le_four]⟩
    calc a * |arctan p| < a * 2 := by gcongr
      _ = δ / 2 := by ring
  have hGmem : ∀ z : E3, |z 2| < δ / 2 → Cone.coneMap z ∈ G := fun z hz => by
    have hpos : 0 < 1 + z 1 ^ 2 + z 2 ^ 2 := by positivity
    set u : E3 := exp (-z 0) • Cone.coneMap z
    have hu : u ∈ sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Cone.norm_coneMap, Real.norm_eq_abs,
        abs_of_pos (exp_pos _), ← exp_add, neg_add_cancel, exp_zero]
    have hu1 : u 1 = 2 * z 2 / (1 + z 1 ^ 2 + z 2 ^ 2) := by
      simp [u, Cone.coneMap, exp_neg]
      field_simp
    have h := hcone (z 0) u <| hδG u hu <| by
      rw [hu1, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, abs_mul, abs_two]
      nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), abs_nonneg (z 2)]
    rwa [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul] at h
  -- the points over the strip at length one
  set b : E2 → M.carrier := fun p => E (Cone.coneMap !₂[0, p 0, a * arctan (p 1)])
  have hbmem : ∀ p, b p ∈ range m.collar := fun p => hGmem _ (by simpa using hw (p 1))
  have hproj : ∀ l, ContDiff ℝ ∞ fun p : E2 => p l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hb : ContMDiff (𝓡 2) (𝓡 3) ∞ b := by
    refine hE.isLocalDiffeomorph.contMDiff.comp (Cone.contDiff_coneMap.comp ?_).contMDiff
    refine (contDiff_piLp 2).2 fun l => ?_
    fin_cases l
    exacts [contDiff_const, hproj 0, contDiff_const.mul (contDiff_arctan.comp (hproj 1))]
  set σ : E2 → m.surface.carrier := fun p => m.foot (b p)
  set τ : E2 → ℝ := fun p => (m.coords (b p)).2
  have hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ := fun p =>
    contMDiffAt_fst.comp p ((m.contMDiffAt_coords (hbmem p)).comp p (hb p))
  have hτ : ContDiff ℝ ∞ τ := contMDiff_iff_contDiff.1 fun p =>
    contMDiffAt_snd.comp p ((m.contMDiffAt_coords (hbmem p)).comp p (hb p))
  have hline : ∀ (p : E2) (z : ℝ),
      E (Cone.coneMap !₂[z, p 0, a * arctan (p 1)]) = m.collar (σ p, z + τ p) := fun p z => by
    have e : (!₂[z, p 0, a * arctan (p 1)] : E3) = Cone.join ((!₂[0, p 0, a * arctan (p 1)] : E3) 0
        + z, Cone.planeProj !₂[0, p 0, a * arctan (p 1)]) := by
      ext l; fin_cases l <;> simp
    rw [e, Cone.coneMap_add_height, hE.map_exp_smul]
    show H.flow z (b p) = _
    rw [← m.collar_coords (hbmem p), m.flow_collar]
    rfl
  -- the change of coordinates to the strip
  set Λ : E3 → E3 := fun q => !₂[q 2 - τ !₂[q 0, q 1], q 0, a * arctan (q 1)]
  set Λ' : E3 → E3 := fun z => !₂[z 1, tan (z 2 / a), z 0 + τ !₂[z 1, tan (z 2 / a)]]
  set T : Set E3 := {z | |z 2 / a| < π / 2}
  have hp3 : ∀ l, ContDiff ℝ ∞ fun q : E3 => q l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hflat : ContDiff ℝ ∞ fun q : E3 => (!₂[q 0, q 1] : E2) := (contDiff_piLp 2).2 fun l => by
    fin_cases l
    exacts [hp3 0, hp3 1]
  have hT : IsOpen T := isOpen_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).div_const a).abs continuous_const
  let P : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toFun := Λ
      invFun := Λ'
      source := univ
      target := T
      map_source' := fun q _ => by
        show |Λ q 2 / a| < π / 2
        simp only [Λ, Matrix.cons_val]
        rw [mul_div_cancel_left₀ _ ha.ne', abs_lt]
        exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by
        ext l
        fin_cases l <;> simp [Λ, Λ', mul_div_cancel_left₀ _ ha.ne', tan_arctan]
      right_inv' := fun z hz => by
        obtain ⟨h1, h2⟩ := abs_lt.1 (show |z 2 / a| < π / 2 from hz)
        ext l
        fin_cases l <;> simp [Λ, Λ', arctan_tan h1 h2, mul_div_cancel₀ _ ha.ne']
      open_source := isOpen_univ
      open_target := hT
      contMDiffOn_toFun := ((contDiff_piLp 2).2 fun l => by
        fin_cases l
        exacts [(hp3 2).sub (hτ.comp hflat), hp3 0,
          contDiff_const.mul (contDiff_arctan.comp (hp3 1))]).contMDiff.contMDiffOn
      contMDiffOn_invFun := fun z hz => by
        obtain ⟨h1, h2⟩ := abs_lt.1 (show |z 2 / a| < π / 2 from hz)
        have htan : ContDiffAt ℝ ∞ (fun z : E3 => tan (z 2 / a)) z :=
          ContDiffAt.comp (g := Real.tan) (f := fun z : E3 => z 2 / a) z
            (contDiffAt_tan.2 (cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne')
            ((hp3 2).div_const a).contDiffAt
        have hflat' : ContDiffAt ℝ ∞ (fun z : E3 => (!₂[z 1, tan (z 2 / a)] : E2)) z :=
          (contDiffAt_piLp 2).2 fun l => by
            fin_cases l
            exacts [(hp3 1).contDiffAt, htan]
        refine (ContDiffAt.contMDiffAt ?_).contMDiffWithinAt
        exact (contDiffAt_piLp 2).2 fun l => by
          fin_cases l
          exacts [(hp3 1).contDiffAt, htan,
            (hp3 0).contDiffAt.add (hτ.contDiffAt.comp z hflat')] }
  have hΛ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Λ := fun q => ⟨P, mem_univ q, fun _ _ => rfl⟩
  set χ : E3 → M.carrier := fun q => m.collar (σ !₂[q 0, q 1], q 2)
  have hχeq : χ = E ∘ Cone.coneMap ∘ Λ := funext fun q => by
    have h := hline !₂[q 0, q 1] (q 2 - τ !₂[q 0, q 1])
    simp only [sub_add_cancel] at h
    exact h.symm
  have hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχeq ▸ fun q =>
    ((hΛ q).comp (K := 𝓡 3) (P := E3) (Cone.isLocalDiffeomorph_coneMap _)).comp (K := 𝓡 3)
      (P := M.carrier) (hE.isLocalDiffeomorph _)
  have hχi : Injective χ := hχeq ▸ hE.injective.comp
    ((LeftInverse.injective Cone.coneCoord_coneMap).comp
      (LeftInverse.injective fun q => P.left_inv' (mem_univ q)))
  -- the inverse of the feet
  have hσi : Injective σ := fun p p' e => by
    have h : χ !₂[p 0, p 1, 0] = χ !₂[p' 0, p' 1, 0] := by
      show m.collar (σ !₂[p 0, p 1], 0) = m.collar (σ !₂[p' 0, p' 1], 0)
      have hp : ∀ p : E2, (!₂[p 0, p 1] : E2) = p := fun p => by ext l; fin_cases l <;> rfl
      rw [hp, hp, e]
    ext l
    fin_cases l
    · exact congrArg (fun q : E3 => q 0) (hχi h)
    · exact congrArg (fun q : E3 => q 1) (hχi h)
  have hσl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ := by
    intro p
    have hrange : range σ = (fun y => m.collar (y, 0)) ⁻¹' range χ := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨!₂[p 0, p 1, 0], ?_⟩
        show m.collar (σ !₂[p 0, p 1], 0) = _
        congr
        ext l; fin_cases l <;> rfl
      · rintro ⟨q, hq⟩
        exact ⟨!₂[q 0, q 1], congrArg Prod.fst (m.injective hq)⟩
    refine ⟨
      { toFun := σ
        invFun := fun y => !₂[invFun χ (m.collar (y, 0)) 0, invFun χ (m.collar (y, 0)) 1]
        source := univ
        target := range σ
        map_source' := fun p _ => mem_range_self p
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun p _ => by
          have e : m.collar (σ p, 0) = χ !₂[p 0, p 1, 0] := by
            show _ = m.collar (σ !₂[p 0, p 1], 0)
            congr
            ext l; fin_cases l <;> rfl
          show (!₂[invFun χ (m.collar (σ p, 0)) 0, invFun χ (m.collar (σ p, 0)) 1] : E2) = p
          rw [e, leftInverse_invFun hχi]
          ext l; fin_cases l <;> rfl
        right_inv' := fun y hy => by
          obtain ⟨q, hq⟩ := (hrange.le hy : m.collar (y, 0) ∈ range χ)
          have hq' : χ q = m.collar (y, 0) := hq
          show σ _ = y
          rw [← hq', leftInverse_invFun hχi]
          exact congrArg Prod.fst (m.injective hq)
        open_source := isOpen_univ
        open_target := hrange ▸ hχ.isOpen_range.preimage
          (m.isLocalDiffeomorph.contMDiff.continuous.comp
            (continuous_id.prodMk continuous_const))
        contMDiffOn_toFun := hσ.contMDiffOn
        contMDiffOn_invFun := fun y hy => by
          have hy' : m.collar (y, 0) ∈ range χ := hrange.le hy
          have hinv : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun y => invFun χ (m.collar (y, 0))) y :=
            ((hχ.toPartialDiffeomorphOfInjective hχi).contMDiffOn_invFun.contMDiffAt
              (hχ.isOpen_range.mem_nhds hy')).comp y
              (m.isLocalDiffeomorph.contMDiff.comp
                (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
          exact (hflat.contMDiff.contMDiffAt.comp y hinv).contMDiffWithinAt },
      mem_univ p, fun _ _ => rfl⟩
  refine ⟨E, σ, τ, hE, hσl, hσi, hτ, hχ, hχi, fun x z => ?_⟩
  have h := hline !₂[x, 0] z
  simpa using h

end FloerAnalysis.MOV

end
