/-
Thickenings of embedded rectangles in three-manifolds.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Thickened rectangles

A thickening of a plane piece `P` of a three-manifold is a local diffeomorphism of an open set of
the plane times the line which is `P` at height zero.  Two thickenings which overlap over a
convex piece blend into one, the second turned over if the sides differ.  An immersed piece has
one near each point, so one over every rectangle on which it is injective, by cutting the
rectangle into small ones.

## Main definitions and results

* `FloerAnalysis.MOV.IsThickening`, `FloerAnalysis.MOV.IsThickenedOn`: bookkeeping of the proof.
* `FloerAnalysis.MOV.IsThickening.exists_blend`.
* `FloerAnalysis.MOV.isThickenedOn_box`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The points near which a map is a diffeomorphism form an open set. -/
theorem isOpen_setOf_isLocalDiffeomorphAt {f : ℂ × ℝ → M} :
    IsOpen {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f q} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨Φ, hx, heq⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun _ hy => ⟨Φ, hy, heq⟩

/-- A local diffeomorphism of an open set of the plane times the line which is `P` at height
zero. -/
structure IsThickening (P : ℂ → M) (B : ℂ × ℝ → M) (W : Set (ℂ × ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen W
  /-- The map is a local diffeomorphism on it. -/
  isLocalDiffeomorphAt : ∀ q ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ B q
  /-- At height zero it is the piece. -/
  eq : ∀ z, (z, 0) ∈ W → B (z, 0) = P z

/-- Some thickening is defined over all points of the set. -/
def IsThickenedOn (P : ℂ → M) (K : Set ℂ) : Prop :=
  ∃ B W, IsThickening P B W ∧ ∀ z ∈ K, ((z, 0) : ℂ × ℝ) ∈ W

/-- A smaller set is thickened by the same map. -/
theorem IsThickenedOn.mono {P : ℂ → M} {K K' : Set ℂ} (h : IsThickenedOn P K) (hK : K' ⊆ K) :
    IsThickenedOn P K' :=
  let ⟨B, W, hB, hW⟩ := h
  ⟨B, W, hB, fun z hz => hW z (hK hz)⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A thickening is injective near a compact set on which the piece is. -/
theorem IsThickening.exists_isOpen_injOn {P : ℂ → M} {B : ℂ × ℝ → M} {W : Set (ℂ × ℝ)}
    (h : IsThickening P B W) {K : Set ℂ} (hK : IsCompact K) (hKW : ∀ z ∈ K, (z, (0 : ℝ)) ∈ W)
    (hi : InjOn P K) :
    ∃ W' ⊆ W, IsOpen W' ∧ (∀ z ∈ K, (z, (0 : ℝ)) ∈ W') ∧ InjOn B W' := by
  set K₀ : Set (ℂ × ℝ) := K ×ˢ {0}
  have hmem : ∀ q ∈ K₀, q ∈ W := fun q hq => by
    obtain ⟨z, s⟩ := q
    obtain rfl : s = 0 := hq.2
    exact hKW z hq.1
  have hinj : InjOn B K₀ := by
    rintro ⟨z, s⟩ ⟨hz, rfl : s = 0⟩ ⟨z', s'⟩ ⟨hz', rfl : s' = 0⟩ he
    rw [h.eq z (hKW z hz), h.eq z' (hKW z' hz')] at he
    exact congrArg (fun w => (w, (0 : ℝ))) (hi hz hz' he)
  obtain ⟨T, hT, hKT, hTi⟩ := hinj.exists_isOpen_superset (hK.prod isCompact_singleton)
    (fun q hq => (h.isLocalDiffeomorphAt q (hmem q hq)).contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hΦ, heq⟩ := h.isLocalDiffeomorphAt q (hmem q hq)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb e => Φ.toPartialEquiv.injOn ha hb
        (by rwa [← heq ha, ← heq hb])⟩
  exact ⟨T ∩ W, inter_subset_right, hT.inter h.isOpen,
    fun z hz => ⟨hKT ⟨hz, rfl⟩, hKW z hz⟩, hTi.mono inter_subset_left⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two thickenings, over the two parts of a convex compact set cut by a strip, blend into one
which agrees near height zero with the first below the strip. -/
theorem IsThickening.exists_blend {P : ℂ → M} {A B : ℂ × ℝ → M} {WA WB : Set (ℂ × ℝ)}
    (hA : IsThickening P A WA) (hB : IsThickening P B WB) {K : Set ℂ} (hKc : IsCompact K)
    (hKv : Convex ℝ K) (hi : InjOn P K) (ℓ : ℂ →L[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (hKA : ∀ z ∈ K, ℓ z ≤ b → (z, (0 : ℝ)) ∈ WA) (hKB : ∀ z ∈ K, a ≤ ℓ z → (z, (0 : ℝ)) ∈ WB) :
    ∃ Ψ W, IsThickening P Ψ W ∧ (∀ z ∈ K, (z, (0 : ℝ)) ∈ W) ∧
      ∀ z ∈ K, ℓ z ≤ a → Ψ =ᶠ[𝓝 (z, (0 : ℝ))] A := by
  classical
  have hne : Nonempty (ℂ × ℝ) := ⟨(0, 0)⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the strip
  set S : Set ℂ := K ∩ {z | ℓ z ∈ Icc a b}
  have hSc : IsCompact S := hKc.inter_right (isClosed_Icc.preimage ℓ.continuous)
  have hSv : Convex ℝ S := hKv.inter ((convex_Icc a b).linear_preimage ℓ.toLinearMap)
  obtain ⟨W₀, hW₀B, hW₀, hSW₀, hBi⟩ :=
    hB.exists_isOpen_injOn hSc (fun z hz => hKB z hz.1 hz.2.1) (hi.mono inter_subset_left)
  have hBs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ B W₀ := fun q hq =>
    (hB.isLocalDiffeomorphAt q (hW₀B hq)).contMDiffAt.contMDiffWithinAt
  have hBinv : ∀ q ∈ W₀, map B (𝓝 q) = 𝓝 (B q) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn B W₀) (B q) := fun q hq =>
    map_nhds_and_contMDiffAt_invFunOn hW₀ hBs hBi hq
      ((hB.isLocalDiffeomorphAt q (hW₀B hq)).mfderivToContinuousLinearEquiv hn).bijective
  have hBo : IsOpen (B '' W₀) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hBinv q hq).1]
    exact image_mem_map (hW₀.mem_nhds hq)
  -- the change of coordinates
  set Q : ℂ × ℝ → ℂ × ℝ := invFunOn B W₀ ∘ A
  set O : Set (ℂ × ℝ) := (WA ∩ A ⁻¹' (B '' W₀)) ∩ W₀
  have hAc : ContinuousOn A WA := fun q hq =>
    (hA.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt.continuousWithinAt
  have hO : IsOpen O := (hAc.isOpen_inter_preimage hA.isOpen hBo).inter hW₀
  have hQW : ∀ q ∈ O, Q q ∈ W₀ ∧ B (Q q) = A q := fun q hq =>
    ⟨invFunOn_mem hq.1.2, invFunOn_eq hq.1.2⟩
  have hQs : ∀ q ∈ O, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Q q := fun q hq => by
    obtain ⟨h1, h2⟩ := hQW q hq
    exact (h2 ▸ (hBinv _ h1).2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn B W₀) (A q)).comp q
      (hA.isLocalDiffeomorphAt q hq.1.1).contMDiffAt
  have hQld : ∀ q ∈ O, Injective (fderiv ℝ Q q) := fun q hq => by
    obtain ⟨h1, -⟩ := hQW q hq
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (B ∘ Q) q :=
      (hA.isLocalDiffeomorphAt q hq.1.1).congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds hq) fun x hx => (hQW x hx).2)
    have := (((hB.isLocalDiffeomorphAt _ (hW₀B h1)).of_comp (hQs q hq).continuousAt hcomp
      ).mfderivToContinuousLinearEquiv hn).injective
    rw [← mfderiv_eq_fderiv]
    exact this
  have hQd : ∀ q ∈ O, HasFDerivAt Q (fderiv ℝ Q q) q := fun q hq =>
    ((contMDiffAt_iff_contDiffAt.1 (hQs q hq)).differentiableAt hn).hasFDerivAt
  have hQ0 : ∀ z, (z, (0 : ℝ)) ∈ O → Q (z, 0) = (z, 0) := fun z hz => by
    obtain ⟨h1, h2⟩ := hQW _ hz
    refine hBi h1 hz.2 (h2.trans ?_)
    rw [hA.eq z hz.1.1, hB.eq z (hW₀B hz.2)]
  have hQh : ∀ z, (z, (0 : ℝ)) ∈ O → ∀ h : ℂ, fderiv ℝ Q (z, 0) (h, 0) = (h, 0) := fun z hz h => by
    have h1 := (hQd _ hz).comp (f := fun w : ℂ => (w, (0 : ℝ))) z
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℝ) z))
    have h2 : HasFDerivAt (fun w : ℂ => Q (w, 0)) ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)).congr_of_eventuallyEq
        (eventually_of_mem ((hO.preimage (by fun_prop : Continuous fun w : ℂ => (w, (0 : ℝ))
          )).mem_nhds hz) hQ0)
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ => L h) (h1.unique h2)
  -- the side
  have hSO : ∀ z ∈ S, (z, (0 : ℝ)) ∈ O := fun z hz => by
    have hA' := hKA z hz.1 hz.2.2
    refine ⟨⟨hA', (z, 0), hSW₀ z hz, ?_⟩, hSW₀ z hz⟩
    rw [hA.eq z hA', hB.eq z (hW₀B (hSW₀ z hz))]
  set τ : ℂ → ℝ := fun z => (fderiv ℝ Q (z, 0) (0, 1)).2
  have hτc : ContinuousOn τ S := by
    have hQc : ContDiffOn ℝ ∞ Q O := fun q hq =>
      (contMDiffAt_iff_contDiffAt.1 (hQs q hq)).contDiffWithinAt
    exact continuous_snd.comp_continuousOn (((hQc.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      (by fun_prop : Continuous fun z : ℂ => (z, (0 : ℝ))).continuousOn hSO).clm_apply
        continuousOn_const)
  have hτ : ∀ z ∈ S, τ z ≠ 0 := fun z hz h0 => by
    have h1 : fderiv ℝ Q (z, 0) (0, 1) =
        fderiv ℝ Q (z, 0) ((fderiv ℝ Q (z, 0) (0, 1)).1, 0) := by
      rw [hQh z (hSO z hz)]
      exact Prod.ext rfl h0
    simpa using congrArg Prod.snd (hQld _ (hSO z hz) h1)
  obtain ⟨o, ho, hoτ⟩ : ∃ o : ℝ, o ≠ 0 ∧ ∀ z ∈ S, 0 < o * τ z := by
    by_cases hp : ∃ z ∈ S, 0 < τ z
    · obtain ⟨z₀, hz₀, h0⟩ := hp
      refine ⟨1, one_ne_zero, fun z hz => ?_⟩
      rw [one_mul]
      by_contra hle
      obtain ⟨x, hx, hx0⟩ :=
        hSv.isPreconnected.intermediate_value hz hz₀ hτc ⟨not_lt.1 hle, h0.le⟩
      exact hτ x hx hx0
    · push Not at hp
      exact ⟨-1, by norm_num, fun z hz => by linarith [(hp z hz).lt_of_ne (hτ z hz)]⟩
  -- the blend
  set a₁ := (2 * a + b) / 3 with ha₁d
  set b₁ := (a + 2 * b) / 3 with hb₁d
  have ha₁ : a < a₁ := by linarith
  have hab₁ : a₁ < b₁ := by linarith
  have hb₁ : b₁ < b := by linarith
  set χ : ℂ × ℝ → ℝ := fun q => Real.smoothTransition ((ℓ q.1 - a₁) / (b₁ - a₁))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((ℓ.contDiff.comp contDiff_fst).sub contDiff_const).div_const _)
  have hχ0 : ∀ q : ℂ × ℝ, ℓ q.1 ≤ a₁ → χ q = 0 := fun q hq =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) (sub_pos.2 hab₁).le)
  have hχ1 : ∀ q : ℂ × ℝ, b₁ ≤ ℓ q.1 → χ q = 1 := fun q hq =>
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab₁)).2 (by linarith))
  let L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (o • ContinuousLinearMap.snd ℝ ℂ ℝ)
  set C : ℂ × ℝ → ℂ × ℝ := fun q => Q q + χ q • (L q - Q q) with hCd
  have hC0 : ∀ z, (z, (0 : ℝ)) ∈ O → C (z, 0) = (z, 0) := fun z hz => by simp [C, L, hQ0 z hz]
  have hCld : ∀ z ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ C (z, 0) := fun z hz => by
    have hzO := hSO z hz
    have hCs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ C O := fun q hq => by
      have hq' := contMDiffAt_iff_contDiffAt.1 (hQs q hq)
      exact (hq'.add (hχ.contDiffAt.smul (L.contDiff.contDiffAt.sub hq'))
        ).contMDiffAt.contMDiffWithinAt
    refine isLocalDiffeomorphAt_of_bijective_mfderiv hO hCs hzO ?_
    rw [mfderiv_eq_fderiv]
    have hd := (hQd _ hzO).add ((hχ.differentiable hn (z, (0 : ℝ))).hasFDerivAt.smul
      (L.hasFDerivAt.sub (hQd _ hzO)))
    have hzero : L (z, (0 : ℝ)) - Q (z, 0) = 0 := by simp [L, hQ0 z hzO]
    rw [show fderiv ℝ C (z, 0) = _ from hd.fderiv]
    set c := χ (z, (0 : ℝ))
    have hval : ∀ x : ℂ × ℝ, (fderiv ℝ Q (z, 0) + (c • (L - fderiv ℝ Q (z, 0)) +
        (fderiv ℝ χ (z, 0)).smulRight (L (z, (0 : ℝ)) - Q (z, 0)))) x =
        (1 - c) • fderiv ℝ Q (z, 0) x + c • L x := fun x => by
      simp [hzero, sub_smul, smul_sub]
      abel
    have hinj : Injective fun x => (1 - c) • fderiv ℝ Q (z, 0) x + c • L x := by
      refine fun x y hxy => sub_eq_zero.1 ?_
      set d := x - y with hd'
      have hd0 : (1 - c) • fderiv ℝ Q (z, 0) d + c • L d = 0 := by
        simp only [hd', map_sub, smul_sub]
        linear_combination (norm := module) hxy
      have hdec : fderiv ℝ Q (z, 0) d = (d.1, 0) + d.2 • fderiv ℝ Q (z, 0) (0, 1) := by
        rw [← hQh z hzO d.1, ← map_smul, ← map_add]
        congr 1
        ext <;> simp
      rw [hdec] at hd0
      have h2 : d.2 * ((1 - c) * τ z + c * o) = 0 := by
        have := congrArg Prod.snd hd0
        simp [L] at this
        linear_combination this
      have h3 : (1 - c) * τ z + c * o ≠ 0 := fun h0 => by
        have hc0 : 0 ≤ c := Real.smoothTransition.nonneg _
        have hc1 : c ≤ 1 := Real.smoothTransition.le_one _
        have h4 : (1 - c) * (o * τ z) + c * (o * o) = 0 := by linear_combination o * h0
        rcases hc0.eq_or_lt with h5 | h5
        · rw [← h5] at h4
          linarith [hoτ z hz]
        · nlinarith [mul_pos h5 (mul_self_pos.2 ho), mul_nonneg (sub_nonneg.2 hc1) (hoτ z hz).le]
      have h5 : d.2 = 0 := (mul_eq_zero.1 h2).resolve_right h3
      refine Prod.ext ?_ h5
      have := congrArg Prod.fst hd0
      simp [L, h5] at this
      show d.1 = 0
      linear_combination this
    set D : (ℂ × ℝ) →L[ℝ] ℂ × ℝ := fderiv ℝ Q (z, 0) + (c • (L - fderiv ℝ Q (z, 0)) +
      (fderiv ℝ χ (z, 0)).smulRight (L (z, (0 : ℝ)) - Q (z, 0)))
    show Bijective D
    have hi' : Injective D := fun x y hxy => hinj ((hval x).symm.trans (hxy.trans (hval y)))
    exact ⟨hi', (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi'⟩
  set Ψ : ℂ × ℝ → M := fun q =>
    if ℓ q.1 < a₁ then A q else if ℓ q.1 ≤ b₁ then B (C q) else B (L q)
  have hℓ : Continuous fun q : ℂ × ℝ => ℓ q.1 := ℓ.continuous.comp continuous_fst
  set W₁ : Set (ℂ × ℝ) := WA ∩ {q | ℓ q.1 < a₁}
  set W₂ : Set (ℂ × ℝ) := O ∩ {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (B ∘ C) q}
  set W₃ : Set (ℂ × ℝ) := L ⁻¹' WB ∩ {q | b₁ < ℓ q.1}
  have h₁o : IsOpen W₁ := hA.isOpen.inter (isOpen_lt hℓ continuous_const)
  have h₂o : IsOpen W₂ := hO.inter isOpen_setOf_isLocalDiffeomorphAt
  have h₃o : IsOpen W₃ :=
    (hB.isOpen.preimage L.continuous).inter (isOpen_lt continuous_const hℓ)
  have e₁ : ∀ q ∈ W₁, Ψ =ᶠ[𝓝 q] A := fun q hq =>
    eventually_of_mem (h₁o.mem_nhds hq) fun x hx => if_pos hx.2
  have e₂ : ∀ q ∈ W₂, Ψ =ᶠ[𝓝 q] B ∘ C := fun q hq => eventually_of_mem (h₂o.mem_nhds hq)
    fun x hx => by
      show Ψ x = B (C x)
      simp only [Ψ]
      split_ifs with h1 h2
      · simp only [C, hχ0 x h1.le, zero_smul, add_zero]
        exact (hQW x hx.1).2.symm
      · rfl
      · simp only [C, hχ1 x (not_le.1 h2).le, one_smul, add_sub_cancel]
  have e₃ : ∀ q ∈ W₃, Ψ =ᶠ[𝓝 q] B ∘ L := fun q hq => eventually_of_mem (h₃o.mem_nhds hq)
    fun x hx => by
      have hx' : b₁ < ℓ x.1 := hx.2
      simp only [Ψ, if_neg (not_lt.2 (hab₁.trans hx').le), if_neg (not_le.2 hx'), comp_apply]
  have hLb : Bijective L := by
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, y.2 / o), by ext <;> simp [L, mul_div_cancel₀ _ ho]⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (by simpa [L] using h1) (by simpa [L, ho] using h2)
  have hLld : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ L q := fun q =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ L.contDiff.contMDiff.contMDiffOn
      (mem_univ q) (by rw [mfderiv_eq_fderiv, L.fderiv]; exact hLb)
  have hL0 : ∀ z : ℂ, L (z, (0 : ℝ)) = (z, 0) := fun z => by simp [L]
  refine ⟨Ψ, W₁ ∪ W₂ ∪ W₃, ⟨(h₁o.union h₂o).union h₃o, ?_, ?_⟩, fun z hz => ?_, fun z hz hza => ?_⟩
  · rintro q ((hq | hq) | hq)
    · exact (hA.isLocalDiffeomorphAt q hq.1).congr_of_eventuallyEq (e₁ q hq)
    · exact (hq.2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (B ∘ C) q).congr_of_eventuallyEq
        (e₂ q hq)
    · exact ((hLld q).comp _ _ (hB.isLocalDiffeomorphAt _ hq.1)).congr_of_eventuallyEq (e₃ q hq)
  · rintro z ((hz | hz) | hz)
    · rw [(e₁ _ hz).eq_of_nhds, hA.eq z hz.1]
    · rw [(e₂ _ hz).eq_of_nhds, comp_apply, hC0 z hz.1, hB.eq z (hW₀B hz.1.2)]
    · rw [(e₃ _ hz).eq_of_nhds, comp_apply, hL0, hB.eq z]
      simpa [hL0] using hz.1
  · by_cases h1 : ℓ z < a₁
    · exact .inl (.inl ⟨hKA z hz (by linarith), h1⟩)
    push Not at h1
    by_cases h2 : ℓ z ≤ b₁
    · have hzS : z ∈ S := ⟨hz, ha₁.le.trans h1, h2.trans hb₁.le⟩
      refine .inl (.inr ⟨hSO z hzS, (hCld z hzS).comp _ _ ?_⟩)
      rw [hC0 z (hSO z hzS)]
      exact hB.isLocalDiffeomorphAt _ (hKB z hz hzS.2.1)
    · push Not at h2
      refine .inr ⟨?_, h2⟩
      show L (z, (0 : ℝ)) ∈ WB
      rw [hL0]
      exact hKB z hz (by linarith)
  · exact e₁ _ ⟨hKA z hz (hza.trans hab.le), lt_of_le_of_lt hza ha₁⟩

omit [T2Space M] in
/-- An immersed piece has a thickening near each of its points. -/
theorem exists_thickening_at {P : ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ P V)
    (hd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P z)) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃ B W, IsThickening P B W ∧ (z₀, (0 : ℝ)) ∈ W := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (P z₀) with hφ
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞ :=
    ⟨φ.toPartialEquiv, φ.open_source, φ.open_target, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have hφd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ (P z₀) :=
    ⟨Φ, mem_chart_source _ _, fun _ _ => rfl⟩
  set V' := V ∩ P ⁻¹' φ.source
  have hV' : IsOpen V' := hP.continuousOn.isOpen_inter_preimage hV φ.open_source
  have hz' : z₀ ∈ V' := ⟨hz₀, mem_chart_source _ _⟩
  set G : ℂ → EuclideanSpace ℝ (Fin 3) := φ ∘ P
  have hG : ContDiffOn ℝ ∞ G V' := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (x := P z₀)).comp (hP.mono inter_subset_left) inter_subset_right)
  have hGd : HasFDerivAt G (fderiv ℝ G z₀) z₀ :=
    ((hG.contDiffAt (hV'.mem_nhds hz')).differentiableAt hn).hasFDerivAt
  have hGi : Injective (fderiv ℝ G z₀) := by
    have hc : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z₀ =
        (mfderiv (𝓡 3) (𝓡 3) φ (P z₀)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P z₀) :=
      mfderiv_comp z₀ (hφd.mdifferentiableAt hn)
        ((hP.contMDiffAt (hV.mem_nhds hz₀)).mdifferentiableAt hn)
    rw [← mfderiv_eq_fderiv, hc]
    exact (hφd.mfderivToContinuousLinearEquiv hn).injective.comp (hd z₀ hz₀)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ LinearMap.range (fderiv ℝ G z₀).toLinearMap := by
    by_contra hall
    push Not at hall
    have h1 := LinearMap.finrank_range_le (fderiv ℝ G z₀).toLinearMap
    rw [show LinearMap.range (fderiv ℝ G z₀).toLinearMap = ⊤ from eq_top_iff.2 fun x _ => hall x,
      finrank_top, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex] at h1
    omega
  set T : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => G q.1 + q.2 • w
  have hTs : ContDiffOn ℝ ∞ T (V' ×ˢ univ) :=
    (hG.comp contDiffOn_fst fun q hq => hq.1).add (contDiffOn_snd.smul contDiffOn_const)
  set O : Set (ℂ × ℝ) := (V' ×ˢ univ) ∩ T ⁻¹' φ.target
  have hO : IsOpen O := hTs.continuousOn.isOpen_inter_preimage (hV'.prod isOpen_univ) φ.open_target
  have hzO : (z₀, (0 : ℝ)) ∈ O :=
    ⟨⟨hz', trivial⟩, by simpa [T, G] using φ.map_source hz'.2⟩
  have hTd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ T (z₀, 0) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv hO
      (contMDiffOn_iff_contDiffOn.2 (hTs.mono inter_subset_left)) hzO ?_
    have hd' : HasFDerivAt T ((fderiv ℝ G z₀).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight w) (z₀, 0) :=
      (hGd.comp (f := fun q : ℂ × ℝ => q.1) (z₀, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (z₀, (0 : ℝ))))).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (z₀, (0 : ℝ)))).smul_const w)
    rw [mfderiv_eq_fderiv, hd'.fderiv]
    set D := (fderiv ℝ G z₀).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight w
    have hi : Injective D := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h : fderiv ℝ G z₀ x.1 + x.2 • w = 0 := by simpa [D] using hx
      have hx2 : x.2 = 0 := by
        by_contra hne
        refine hw ⟨-(x.2⁻¹ • x.1), ?_⟩
        show fderiv ℝ G z₀ (-(x.2⁻¹ • x.1)) = w
        rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_neg,
          inv_smul_smul₀ hne]
      rw [hx2, zero_smul, add_zero] at h
      exact Prod.ext (hGi (h.trans (map_zero _).symm)) hx2
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hi⟩
  have hB0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (φ.symm ∘ T) (z₀, 0) :=
    hTd.comp _ _ ⟨Φ.symm, hzO.2, fun _ _ => rfl⟩
  refine ⟨φ.symm ∘ T, O ∩ {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (φ.symm ∘ T) q},
    ⟨hO.inter isOpen_setOf_isLocalDiffeomorphAt, fun q hq => hq.2, fun z hz => ?_⟩, hzO, hB0⟩
  show φ.symm (T (z, 0)) = P z
  simp only [T, G, zero_smul, add_zero, comp_apply]
  exact φ.left_inv hz.1.1.1.2

/-- **Thickened rectangles.** An immersed piece has a thickening over every rectangle on which it
is injective. -/
theorem isThickenedOn_box {P : ℂ → M} {V : Set ℂ} (hV : IsOpen V)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ P V)
    (hd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P z)) {a b c d : ℝ}
    (hR : Icc a b ×ℂ Icc c d ⊆ V) (hi : InjOn P (Icc a b ×ℂ Icc c d)) :
    IsThickenedOn P (Icc a b ×ℂ Icc c d) := by
  set R : Set ℂ := Icc a b ×ℂ Icc c d
  have hbox : ∀ a b c d : ℝ, IsCompact (Icc a b ×ℂ Icc c d) ∧ Convex ℝ (Icc a b ×ℂ Icc c d) :=
    fun a b c d => ⟨isCompact_Icc.reProdIm isCompact_Icc,
      ((convex_Icc a b).linear_preimage Complex.reLm).inter
        ((convex_Icc c d).linear_preimage Complex.imLm)⟩
  -- gluing two rectangles side by side
  have hglue : ∀ {K K₁ K₂ : Set ℂ} (ℓ : ℂ →L[ℝ] ℝ) {p q : ℝ}, p < q → IsCompact K →
      Convex ℝ K → K ⊆ R → IsThickenedOn P K₁ → IsThickenedOn P K₂ →
      (∀ z ∈ K, ℓ z ≤ q → z ∈ K₁) → (∀ z ∈ K, p ≤ ℓ z → z ∈ K₂) → IsThickenedOn P K := by
    rintro K K₁ K₂ ℓ p q hpq hc hv hKR ⟨A, WA, hA, hKA⟩ ⟨B, WB, hB, hKB⟩ h1 h2
    obtain ⟨Ψ, W, hΨ, hKW, -⟩ := hA.exists_blend hB hc hv (hi.mono hKR) ℓ hpq
      (fun z hz hz' => hKA z (h1 z hz hz')) fun z hz hz' => hKB z (h2 z hz hz')
    exact ⟨Ψ, W, hΨ, hKW⟩
  -- small rectangles
  have hloc : ∀ z : R, ∃ B W, IsThickening P B W ∧ ((z : ℂ), (0 : ℝ)) ∈ W := fun z =>
    exists_thickening_at hV hP hd (hR z.2)
  choose B W hW hzW using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (hbox a b c d).1
    (c := fun z : R => (fun w : ℂ => (w, (0 : ℝ))) ⁻¹' W z)
    (fun z => (hW z).isOpen.preimage (by fun_prop))
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩
  have key : ∀ n : ℕ, ∀ a' b' c' d' : ℝ, Icc a' b' ×ℂ Icc c' d' ⊆ R →
      b' - a' ≤ δ / 4 * (3 / 2) ^ n → d' - c' ≤ δ / 4 * (3 / 2) ^ n →
      IsThickenedOn P (Icc a' b' ×ℂ Icc c' d') := by
    intro n
    induction n with
    | zero =>
      intro a' b' c' d' hsub hw hh
      rcases eq_empty_or_nonempty (Icc a' b' ×ℂ Icc c' d') with he | ⟨z₀, hz₀⟩
      · exact ⟨fun q => P q.1, ∅, ⟨isOpen_empty, fun q hq => hq.elim, fun z hz => hz.elim⟩,
          fun z hz => absurd hz (by simp [he])⟩
      obtain ⟨i, hi'⟩ := hball z₀ (hsub hz₀)
      refine ⟨B i, W i, hW i, fun z hz => hi' (Metric.mem_ball.2 ?_)⟩
      rw [Complex.dist_eq]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hz₀
      simp only [pow_zero, mul_one] at hw hh
      have hre : |(z - z₀).re| ≤ δ / 4 := by
        rw [Complex.sub_re, abs_le]; constructor <;> linarith
      have him : |(z - z₀).im| ≤ δ / 4 := by
        rw [Complex.sub_im, abs_le]; constructor <;> linarith
      linarith
    | succ n ih =>
      intro a' b' c' d' hsub hw hh
      have hwide : ∀ a'' b'' c'' d'' : ℝ, Icc a'' b'' ×ℂ Icc c'' d'' ⊆ R →
          b'' - a'' ≤ δ / 4 * (3 / 2) ^ (n + 1) → d'' - c'' ≤ δ / 4 * (3 / 2) ^ n →
          IsThickenedOn P (Icc a'' b'' ×ℂ Icc c'' d'') := by
        intro α β γ ε hs h1 h2
        rcases le_or_gt (β - α) (δ / 4 * (3 / 2) ^ n) with h | h
        · exact ih α β γ ε hs h h2
        have h0 : 0 < β - α := lt_trans (by positivity) h
        rw [pow_succ] at h1
        refine hglue Complex.reCLM (show (2 * α + β) / 3 < (α + 2 * β) / 3 by linarith)
          (hbox α β γ ε).1 (hbox α β γ ε).2 hs
          (ih α ((α + 2 * β) / 3) γ ε (fun z hz => hs ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩)
            (by linarith) h2)
          (ih ((2 * α + β) / 3) β γ ε (fun z hz => hs ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩)
            (by linarith) h2)
          (fun z hz hz' => ⟨⟨hz.1.1, hz'⟩, hz.2⟩) fun z hz hz' => ⟨⟨hz', hz.1.2⟩, hz.2⟩
      rcases le_or_gt (d' - c') (δ / 4 * (3 / 2) ^ n) with h | h
      · exact hwide a' b' c' d' hsub hw h
      have h0 : 0 < d' - c' := lt_trans (by positivity) h
      rw [pow_succ] at hh
      exact hglue Complex.imCLM (show (2 * c' + d') / 3 < (c' + 2 * d') / 3 by linarith)
        (hbox a' b' c' d').1 (hbox a' b' c' d').2 hsub
        (hwide a' b' c' ((c' + 2 * d') / 3)
          (fun z hz => hsub ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩) hw (by linarith))
        (hwide a' b' ((2 * c' + d') / 3) d'
          (fun z hz => hsub ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩) hw (by linarith))
        (fun z hz hz' => ⟨hz.1, hz.2.1, hz'⟩) fun z hz hz' => ⟨hz.1, hz', hz.2.2⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (b - a) (d - c) / (δ / 4))
    (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ (by positivity)] at hn
  refine key n a b c d subset_rfl ?_ ?_ <;>
    nlinarith [le_max_left (b - a) (d - c), le_max_right (b - a) (d - c)]

end FloerAnalysis.MOV

end
