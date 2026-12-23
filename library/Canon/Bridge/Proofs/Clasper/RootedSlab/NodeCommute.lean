/-
Two rooted pictures in two layers of a node, towards Habiro's Theorem 5.12 on pure braid
commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BoxCrossing
import Canon.Bridge.Proofs.Clasper.RootedSlab.CapSlide
import Canon.Lemmas.Clasper.RootedSlab.NodeLayers
import Canon.Lemmas.Clasper.RootedSlab.NodeRegions

/-!
# Surgeries in two layers at a node

Two rooted pictures of degrees `a` and `b` sit at the slots `1` and `2` of a node, the first in
a layer above the second, and a tangle meets the heights of both layers, left of the line
`re = 33 / 20`, in vertical lines.  With the layers exchanged the surgeries would do nothing up
to isotopy, as the caps of the tangle slide off.  As stacks commute up to the sum of the degrees,
the two surgeries change the tangle by a congruence of degree `a + b`.

## Main definitions and results

* `Clasper.RootedSlab.isCongruent_of_layers`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Clasper.RootedSlab

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The disc and the band at a slot `1` or `2` end before `re = 8/5` and stay within radius `8`. -/
theorem slotDir_mul_column_bounds {k : Fin 3} (hk : k ≠ 0) {ζ : ℂ}
    (h : ((0 : ℝ), ζ) ∈ column) :
    (slotDir k * ζ).re ≤ 8 / 5 ∧ ‖slotDir k * ζ‖ ≤ 8 := by
  rw [norm_mul, norm_slotDir, one_mul]
  rcases h.2 with h | h
  · replace h : ‖ζ - 1‖ ≤ 21 / 10 := h
    have h1 := norm_le_norm_add_norm_sub' ζ 1
    rw [norm_one] at h1
    refine ⟨?_, by linarith⟩
    have h2 := re_slotCoord_le_of_norm (j := k) (k := 0) (ζ := slotDir k * ζ) hk
      (by rwa [slotCoord, conj_slotDir_mul_cancel])
    rwa [show slotCoord 0 (slotDir k * ζ) = slotDir k * ζ by simp [slotCoord, slotDir_zero]] at h2
  · refine ⟨by linarith [re_slotDir_mul_lt hk h], ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    have := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos (by linarith : 0 < ζ.re)] at this
    linarith

/-- Multiplication of the plane by the direction of a slot, and its inverse. -/
private theorem exists_turn (k : Fin 3) : ∃ ρ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
    (∀ ζ, ρ ζ = slotCoord k ζ) ∧ ∀ ζ, (fderiv ℝ ρ ζ).det = 1 := by
  let ρ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun ζ => conj (slotDir k) * ζ
      invFun := fun ζ => slotDir k * ζ
      left_inv := fun ζ => slotDir_mul_slotCoord k ζ
      right_inv := fun ζ => conj_slotDir_mul_cancel k ζ
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  refine ⟨ρ, fun ζ => rfl, fun ζ => ?_⟩
  have h : HasFDerivAt ρ (conj (slotDir k) • ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).const_mul _
  have h2 : ((conj (slotDir k) • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ (conj (slotDir k)) := by
    ext z; simp
  rw [h.fderiv, ContinuousLinearMap.det, h2, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_slotDir, one_pow]

/-- A translation of the heights. -/
private theorem exists_shift (c : ℝ) : ∃ S : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
    (∀ z, S z = z - c) ∧ ∀ z, deriv S z = 1 :=
  ⟨{ toFun := fun z => z - c
     invFun := fun z => z + c
     left_inv := fun z => sub_add_cancel z c
     right_inv := fun z => add_sub_cancel_right z c
     contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
     contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff },
    fun _ => rfl, fun z => ((hasDerivAt_id' z).sub_const c).deriv⟩

/-- A chart of the slab seen from a layer of a slot. -/
theorem exists_layerChart (Θ : ProductChart) (k : Fin 3) {c : ℝ}
    (hc : ∀ r, |r| ≤ 95 / 100 → r + c ∈ Θ.height '' Ioo 0 1) :
    ∃ Θ' : ProductChart, (∀ z, Θ'.height z = Θ.height z - c) ∧
      (∀ ζ, Θ'.plane ζ = slotCoord k (Θ.plane ζ)) ∧
      ∀ x, slotLayer k c (Θ'.map x) = Θ.map x := by
  obtain ⟨ρ, hρ, hρd⟩ := exists_turn k
  obtain ⟨S, hS, hSd⟩ := exists_shift c
  refine ⟨⟨Θ.height.trans S, Θ.plane.trans ρ, fun ζ z => ?_, fun r hr => ?_⟩,
    fun z => hS _, fun ζ => hρ _, fun x => ?_⟩
  · have h1 : deriv (Θ.height.trans S) z = deriv Θ.height z := by
      have h := (S.contMDiff.contDiff.differentiable (by simp) (Θ.height z)).hasDerivAt.comp z
        (Θ.height.contMDiff.contDiff.differentiable (by simp) z).hasDerivAt
      rw [hSd, one_mul] at h
      exact h.deriv
    have h2 : LinearMap.det (fderiv ℝ (Θ.plane.trans ρ) ζ : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det (fderiv ℝ Θ.plane ζ : ℂ →ₗ[ℝ] ℂ) := by
      have h := (ρ.contMDiff.contDiff.differentiable (by simp) (Θ.plane ζ)).hasFDerivAt.comp ζ
        (Θ.plane.contMDiff.contDiff.differentiable (by simp) ζ).hasFDerivAt
      rw [show (Θ.plane.trans ρ : ℂ → ℂ) = ρ ∘ Θ.plane from rfl, h.fderiv,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact (congrArg (· * _) (hρd _)).trans (one_mul _)
    rw [h1, h2]
    exact Θ.pos ζ z
  · obtain ⟨z, hz, hzr⟩ := hc r hr
    exact ⟨z, hz, show S (Θ.height z) = r by rw [hS, hzr, add_sub_cancel_right]⟩
  · show (S (Θ.height (x 2)) + c, slotDir k * ρ _) = _
    rw [hS, hρ, slotDir_mul_slotCoord, sub_add_cancel]
    rfl

/-- What a surgery map carried to a layer does, seen from the layer. -/
theorem image_map_of_layer {Θ Θ' : ProductChart} {j f : ℝ × ℂ → ℝ × ℂ} (hj : Injective j)
    (hΘ : ∀ x, j (Θ'.map x) = Θ.map x) {A B : Set V}
    (h : Θ.map '' A = extend j (j ∘ f) id '' (Θ.map '' B)) :
    Θ'.map '' A = f '' (Θ'.map '' B) := by
  refine hj.image_injective ?_
  rw [← image_comp j, show j ∘ Θ'.map = Θ.map from funext hΘ, h, ← image_comp j f]
  simp only [image_image, comp_apply, ← hΘ, hj.extend_apply]

variable {ι ι' : Type*} {a b : ℕ} {τA : ι → ℝ × ℂ → ℝ × ℂ} {rA : ι} {ZA : Set ℂ}
  {fA : ℝ × ℂ → ℝ × ℂ} {τB : ι' → ℝ × ℂ → ℝ × ℂ} {rB : ι'} {ZB : Set ℂ} {fB : ℝ × ℂ → ℝ × ℂ}

/-- The lines that a picture of the layer sees in the disc and the band of its root are those
over its band points and over the hole. -/
private theorem mem_of_column {m : ℕ} {Z K : Set ℂ} {p : Fin m → ℂ}
    (hp : ∀ i, p i ∈ Z ∪ interior hole ∪ outer) {ζ : ℂ} (hζ : ∃ i, p i = ζ)
    (h : ‖ζ - 1‖ ≤ 21 / 10 ∨ ζ ∈ band) : ζ ∈ Z ∪ (K ∪ range p ∩ interior hole) := by
  obtain ⟨i, rfl⟩ := hζ
  rcases hp i with (hZ | hi) | ho
  · exact .inl hZ
  · exact .inr (.inr ⟨mem_range_self i, hi⟩)
  · rcases h with h | h
    · exact absurd h (not_le.2 ho.1)
    · exact absurd h ho.2

open Canon.SlabTangle in
/-- **Two layers at a node.**  The tangle `Γ` meets the heights `[-7/2, 7/2]` left of
`re = 33/20` exactly in the vertical lines over the points `q i`, each of which lies, seen from
the slot `1`, over a band point of the first picture, in its open hole or outside, and the same
for the slot `2`.  Below the box all that lies over the open hole at slot `1` is over a compact
part of it and inside the slab, and above the box the same holds at slot `2`.  Then surgery along
the first picture in the layer at `2` and along the second in the layer at `-2` changes `Γ` by a
congruence of degree `a + b`, as stacks commute up to that degree. -/
theorem isCongruent_of_layers (hA : IsRootPicture a τA rA ZA fA)
    (hB : IsRootPicture b τB rB ZB fB)
    (hcomm : ∀ (m : ℕ) (X Y : Canon.SlabTangle m 0),
      IsCongruent (2 * a) X (straight m 0) → IsCongruent (2 * b) Y (straight m 0) →
        IsCongruent (2 * (a + b)) (X.stackOn Y) (Y.stackOn X))
    (Θ : ProductChart) (hΘ : Icc (-(7 / 2 : ℝ)) (7 / 2) ⊆ Θ.height '' Ioo 0 1)
    {n m : ℕ} {Γ Γ' : Canon.SlabTangle n 0} {q : Fin m → ℂ} (hq : Injective q)
    (hmeet : Θ.map '' Γ.image ∩ Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ {ζ : ℂ | ζ.re < 33 / 20} =
      Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ range q)
    (hqA : ∀ i, slotCoord 1 (q i) ∈ ZA ∪ interior hole ∪ outer)
    (hqB : ∀ i, slotCoord 2 (q i) ∈ ZB ∪ interior hole ∪ outer)
    (hZA : ∀ ζ ∈ ZA, slotDir 1 * ζ ∈ range q) (hZB : ∀ ζ ∈ ZB, slotDir 2 * ζ ∈ range q)
    {KA KB : Set ℂ} (hKA : IsCompact KA) (hKA' : KA ⊆ interior hole)
    (hKB : IsCompact KB) (hKB' : KB ⊆ interior hole)
    (hcapA : ∀ x ∈ Θ.map '' Γ.image, x.1 < -(7 / 2) → slotCoord 1 x.2 ∈ interior hole →
      slotCoord 1 x.2 ∈ KA ∧ x.1 ∈ Θ.height '' Ioo 0 1)
    (hcapB : ∀ x ∈ Θ.map '' Γ.image, 7 / 2 < x.1 → slotCoord 2 x.2 ∈ interior hole →
      slotCoord 2 x.2 ∈ KB ∧ x.1 ∈ Θ.height '' Ioo 0 1)
    (hΓ' : ∀ i, Θ.map '' (Γ'.toFun i '' Icc 0 1) =
      extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id ''
        (extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id ''
          (Θ.map '' (Γ.toFun i '' Icc 0 1)))) :
    IsCongruent (2 * (a + b)) Γ' Γ := by
  obtain ⟨νA, SA, hfA, hSA⟩ := hA.exchange
  obtain ⟨νB, SB, hfB, hSB⟩ := hB.exchange
  -- the box
  let η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun z => 7 * z - 7 / 2
      invFun := fun r => (r + 7 / 2) / 7
      left_inv := fun z => by ring
      right_inv := fun r => by ring
      contMDiff_toFun := ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
      contMDiff_invFun := ((contDiff_id.add contDiff_const).div_const 7).contMDiff }
  have hη : ∀ z, η z = 7 * z - 7 / 2 := fun _ => rfl
  have hηI : η '' Icc 0 1 = Icc (-(7 / 2 : ℝ)) (7 / 2) := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun r hr =>
      ⟨(r + 7 / 2) / 7, ⟨by linarith [hr.1], by linarith [hr.2]⟩, η.right_inv r⟩
    rw [mem_preimage, hη]
    constructor <;> linarith [hz.1, hz.2]
  have hηcov : ∀ c : ℝ, |c| ≤ 2 → ∀ r, |r| ≤ 95 / 100 → r + c ∈ η '' Ioo 0 1 :=
    fun c hc r hr => by
      obtain ⟨c1, c2⟩ := abs_le.1 hc
      obtain ⟨r1, r2⟩ := abs_le.1 hr
      exact ⟨(r + c + 7 / 2) / 7, ⟨by linarith, by linarith⟩, η.right_inv _⟩
  have hcov : ∀ c : ℝ, |c| ≤ 2 → ∀ r, |r| ≤ 95 / 100 → r + c ∈ Θ.height '' Ioo 0 1 :=
    fun c hc r hr => hΘ (hηI ▸ image_mono Ioo_subset_Icc_self (hηcov c hc r hr))
  obtain ⟨Φ, hΦh, hΦ⟩ := exists_productChart η (fun r hr => by
    simpa using hηcov 0 (by norm_num) r hr) hq
  set D : Set ℂ := ({ζ | ζ.re ≤ 8 / 5} ∩ closedBall 0 8) ∪ range q with hD
  have hqW : ∀ i, (q i).re < 33 / 20 := fun i => by
    have h : ((0 : ℝ), q i) ∈ Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ range q :=
      ⟨⟨by norm_num, by norm_num⟩, mem_range_self i⟩
    exact (hmeet.symm ▸ h).2.2
  have hDc : IsCompact D := ((isCompact_closedBall 0 8).inter_left
    (isClosed_le Complex.continuous_re continuous_const)).union (finite_range q).isCompact
  obtain ⟨s, hs, hsi, hsd, hsW, hsD⟩ := exists_planeSqueeze_starConvex (c := 0) (A := D)
    (U := {ζ : ℂ | ζ.re < 33 / 20}) (isOpen_lt Complex.continuous_re continuous_const)
    ((convex_halfSpace_re_lt (33 / 20 : ℝ)).starConvex
      (show (0 : ℂ).re < 33 / 20 by norm_num))
    (show (0 : ℂ).re < 33 / 20 by norm_num) hDc
    (union_subset (fun ζ hζ =>
        (show ζ.re ≤ 8 / 5 from hζ.1).trans_lt (show (8 / 5 : ℝ) < 33 / 20 by norm_num))
      (range_subset_iff.2 hqW))
  have hsq : ∀ i, s (Φ.plane ⟨((i : Fin m) : ℝ) + 1, 0⟩) = q i := fun i => by
    rw [hΦ]
    exact hsD (.inr (mem_range_self i))
  have hmeet' : Θ.map '' Γ.image ∩ (η '' Icc 0 1) ×ˢ range s =
      (η '' Icc 0 1) ×ˢ range fun i : Fin m => s (Φ.plane ⟨(i : ℝ) + 1, 0⟩) := by
    rw [hηI, show (fun i : Fin m => s (Φ.plane ⟨(i : ℝ) + 1, 0⟩)) = q from funext hsq]
    refine Subset.antisymm (fun x hx => hmeet ▸ ⟨hx.1, hx.2.1, hsW hx.2.2⟩) fun x hx => ?_
    refine ⟨(hmeet.symm ▸ hx).1, hx.1, ?_⟩
    obtain ⟨i, hi⟩ := hx.2
    exact ⟨_, (hsq i).trans hi⟩
  obtain ⟨e, hc, he⟩ := exists_boxChart Θ η Φ.plane hs hsi
    (fun ζ z => hΦh ▸ Φ.pos ζ z) hsd (hηI ▸ hΘ) hmeet' (D := D) hDc.isBounded
  -- a chart of a layer read in a half of the box
  have hG : ∀ {k : Fin 3}, k ≠ 0 → ∀ {c d : ℝ} {Ξ : ProductChart},
      (∀ z, η (1 / 2 * z + d) = Ξ.height z + c) → (∀ ζ, Ξ.plane ζ = slotCoord k (Φ.plane ζ)) →
      ∀ x : V, ((0 : ℝ), (Ξ.map x).2) ∈ column ∨
          (Ξ.map x).2 ∈ range (fun i => slotCoord k (q i)) →
        slotLayer k c (Ξ.map x) =
          Θ.map (e (columnMap m (heightMap (1 / 2) d (by norm_num) x))) := by
    intro k hk c d Ξ hh hp x hx
    have h2 : (Ξ.map x).2 = slotCoord k (Φ.plane ⟨x 0, x 1⟩) := hp _
    have hmem : Φ.plane ⟨x 0, x 1⟩ ∈ D := by
      rcases hx with hx | ⟨i, hi⟩
      · refine .inl ⟨?_, mem_closedBall_zero_iff.2 ?_⟩
        · have := (slotDir_mul_column_bounds hk hx).1
          rwa [h2, slotDir_mul_slotCoord] at this
        · have := (slotDir_mul_column_bounds hk hx).2
          rwa [h2, slotDir_mul_slotCoord] at this
      · refine .inr ⟨i, ?_⟩
        have := congrArg (fun w => slotDir k * w) (hi.trans h2)
        simpa [slotDir_mul_slotCoord] using this
    rw [he _ (by simpa [heightMap_apply] using hmem)]
    refine Prod.ext ?_ ?_
    · simp [slotLayer, ProductChart.map, heightMap_apply, ← hh]
    · show slotDir k * (Ξ.map x).2 = _
      rw [h2, slotDir_mul_slotCoord]
      simpa [heightMap_apply] using (hsD hmem).symm
  obtain ⟨ρA, hρA, hρAd⟩ := exists_turn 1
  obtain ⟨ρB, hρB, hρBd⟩ := exists_turn 2
  let hgt : ℝ → (ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) := fun d =>
    { toFun := fun z => 7 / 2 * z - d
      invFun := fun r => 2 / 7 * (r + d)
      left_inv := fun z => by ring
      right_inv := fun r => by ring
      contMDiff_toFun := ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff }
  have hgt' : ∀ d z, deriv (hgt d) z = 7 / 2 := fun d z => by
    have h : HasDerivAt (hgt d) (7 / 2 * 1) z :=
      ((hasDerivAt_id' z).const_mul (7 / 2 : ℝ)).sub_const d
    rw [h.deriv, mul_one]
  have hdetΦ : ∀ ζ, 0 < LinearMap.det (fderiv ℝ Φ.plane ζ : ℂ →ₗ[ℝ] ℂ) := fun ζ => by
    have h := Φ.pos ζ 0
    have h7 : deriv Φ.height 0 = 7 := by
      rw [hΦh]
      have h' : HasDerivAt η (7 * 1) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_mul (7 : ℝ)).sub_const _
      rw [h'.deriv, mul_one]
    rw [h7] at h
    linarith
  have hlayer : ∀ (ρ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (d : ℝ), (∀ ζ, (fderiv ℝ ρ ζ).det = 1) →
      d ∈ Icc (3 / 2 : ℝ) 2 → ∃ Ξ : ProductChart, (∀ z, Ξ.height z = 7 / 2 * z - d) ∧
        ∀ ζ, Ξ.plane ζ = ρ (Φ.plane ζ) := by
    intro ρ d hρ hd
    refine ⟨⟨hgt d, Φ.plane.trans ρ, fun ζ z => ?_, fun r hr => ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · have h := (ρ.contMDiff.contDiff.differentiable (by simp) (Φ.plane ζ)).hasFDerivAt.comp ζ
        (Φ.plane.contMDiff.contDiff.differentiable (by simp) ζ).hasFDerivAt
      rw [hgt', show (Φ.plane.trans ρ : ℂ → ℂ) = ρ ∘ Φ.plane from rfl, h.fderiv,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (by norm_num)
        (lt_of_lt_of_eq (hdetΦ ζ) ((congrArg (· * _) (hρ _)).trans (one_mul _)).symm)
    · obtain ⟨r1, r2⟩ := abs_le.1 hr
      refine ⟨2 / 7 * (r + d), ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
      exact (hgt d).right_inv r
  obtain ⟨ΞA, hΞA, hpA⟩ := hlayer ρA 2 hρAd ⟨by norm_num, le_rfl⟩
  obtain ⟨ΞB, hΞB, hpB⟩ := hlayer ρB (3 / 2) hρBd ⟨le_rfl, by norm_num⟩
  simp only [hρA] at hpA
  simp only [hρB] at hpB
  -- the two pictures
  set pA : Fin m → ℂ := fun i => slotCoord 1 (q i)
  set pB : Fin m → ℂ := fun i => slotCoord 2 (q i)
  have hsub : ∀ {Z : Set ℂ} {p : Fin m → ℂ}, (∀ i, p i ∈ Z ∪ interior hole ∪ outer) →
      range p ⊆ Z ∪ hole ∪ outer := fun h => range_subset_iff.2 fun i =>
    (h i).imp (Or.imp_right fun hi => interior_subset hi) id
  have hfootA : ∀ i : Fin m, ΞA.plane ⟨(i : ℝ) + 1, 0⟩ = pA i := fun i => by rw [hpA, hΦ]
  have hfootB : ∀ i : Fin m, ΞB.plane ⟨(i : ℝ) + 1, 0⟩ = pB i := fun i => by rw [hpB, hΦ]
  have hlineA : ∀ i r, (r, pA i) ∉ GraphClasper.tubeCores τA := fun i r =>
    hA.notMem_tubeCores (hsub hqA (mem_range_self i)) r
  have hlineB : ∀ i r, (r, pB i) ∉ GraphClasper.tubeCores τB := fun i r =>
    hB.notMem_tubeCores (hsub hqB (mem_range_self i)) r
  obtain ⟨XA, hXA⟩ := hA.exists_isPicture ΞA hfootA (hsub hqA)
  obtain ⟨XB, hXB⟩ := hB.exists_isPicture ΞB hfootB (hsub hqB)
  have hcongA := hA.congruent ΞA m pA XA (hsub hqA) (fun ζ hζ => by
    obtain ⟨i, hi⟩ := hZA ζ hζ
    exact ⟨i, by simp [pA, hi, slotCoord, conj_slotDir_mul_cancel]⟩) hXA
  have hcongB := hB.congruent ΞB m pB XB (hsub hqB) (fun ζ hζ => by
    obtain ⟨i, hi⟩ := hZB ζ hζ
    exact ⟨i, by simp [pB, hi, slotCoord, conj_slotDir_mul_cancel]⟩) hXB
  -- the surgeries as they are
  have hactual : Γ'.IsIsotopic (hc.plug (XA.stackOn XB)) :=
    isIsotopic_plug_stackOn_of_isPicture hc hfA hSA hlineA hXA hfB hSB hlineB hXB
      (slotLayer_injective 1 2) (slotLayer_injective 2 (-2))
      (hG (by decide) (fun z => by rw [hη, hΞA]; ring) hpA)
      (hG (by decide) (fun z => by rw [hη, hΞB]; ring) hpB) hΓ'
  -- the layers exchanged
  obtain ⟨hgA, hXA'⟩ := carried_of_isPicture (Θ := Θ) hfA hSA hlineA hXA
    (slotLayer_injective 1 (-(3 / 2))) (G := e ∘ columnMap m ∘ heightMap (1 / 2) 0 (by norm_num))
    (hG (by decide) (fun z => by rw [hη, hΞA]; ring) hpA)
  obtain ⟨hgB, hXB'⟩ := carried_of_isPicture (Θ := Θ) hfB hSB hlineB hXB
    (slotLayer_injective 2 (3 / 2))
    (G := e ∘ columnMap m ∘ heightMap (1 / 2) (1 / 2) (by norm_num))
    (hG (by decide) (fun z => by rw [hη, hΞB]; ring) hpB)
  have hQ : ∀ i, Θ.map '' ((hc.plug ((straight m 0).stackOn XA)).toFun i '' Icc 0 1) =
      extend (slotLayer 1 (-(3 / 2))) (slotLayer 1 (-(3 / 2)) ∘ fA) id ''
        (Θ.map '' (Γ.toFun i '' Icc 0 1)) := fun i => by
    rw [hc.image_plug_stackOn_of_carried (gX := id) (fun x _ => rfl) hgA
      (fun p => (image_id _).symm) hXA' i]
    simp only [image_image, comp_apply, id_eq, Θ.map_inv]
  set Q := hc.plug ((straight m 0).stackOn XA) with hQdef
  set P := hc.plug (XB.stackOn XA) with hPdef
  have hP : ∀ i, Θ.map '' (P.toFun i '' Icc 0 1) =
      extend (slotLayer 2 (3 / 2)) (slotLayer 2 (3 / 2) ∘ fB) id ''
        (Θ.map '' (Q.toFun i '' Icc 0 1)) := fun i => by
    rw [hQ, hPdef, hc.image_plug_stackOn_of_carried hgB hgA hXB' hXA' i]
    simp only [image_image, comp_apply, Θ.map_inv]
  -- points in the box
  have hbox : ∀ x ∈ Θ.map '' Γ.image, x.1 ∈ Icc (-(7 / 2 : ℝ)) (7 / 2) → ∀ {k : Fin 3}, k ≠ 0 →
      ((0 : ℝ), slotCoord k x.2) ∈ column → (∃ i, slotCoord k (q i) = slotCoord k x.2) ∧
        x.1 ∈ Θ.height '' Ioo 0 1 := by
    intro x hx h1 k hk h2
    have h3 := (slotDir_mul_column_bounds hk h2).1
    rw [slotDir_mul_slotCoord] at h3
    have h4 : x ∈ Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ range q :=
      hmeet ▸ ⟨hx, h1, lt_of_le_of_lt h3 (by norm_num)⟩
    obtain ⟨i, hi⟩ := h4.2
    exact ⟨⟨i, by rw [hi]⟩, hΘ h1⟩
  -- the first slides off downwards
  obtain ⟨ΘA, hΘA, -, hΘAmap⟩ := exists_layerChart Θ 1 (c := -(3 / 2)) (hcov _ (by norm_num))
  have hQΓ : Q.IsIsotopic Γ := by
    refine hA.isIsotopic_of_caps_bot ΘA (K := KA ∪ range pA ∩ interior hole)
      (hKA.union ((finite_range pA).subset inter_subset_left).isCompact)
      (union_subset hKA' inter_subset_right) ?_ ?_
      fun i => image_map_of_layer (slotLayer_injective 1 _) hΘAmap (hQ i)
    · rintro _ ⟨y, hy, rfl⟩ h1 h2
      have hw := hΘAmap y
      obtain ⟨hi, -⟩ := hbox (Θ.map y) (mem_image_of_mem _ hy)
        (by rw [← hw]; show (ΘA.map y).1 + _ ∈ _
            constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2])
        (k := 1) (by decide) (by rw [← hw, slotCoord_slotLayer]; exact ⟨by norm_num, h2⟩)
      rw [← hw, slotCoord_slotLayer] at hi
      exact mem_of_column hqA hi h2
    · rintro _ ⟨y, hy, rfl⟩ h1 h2
      have hw := hΘAmap y
      have hcol : ((0 : ℝ), slotCoord 1 (Θ.map y).2) ∈ column := by
        rw [← hw, slotCoord_slotLayer]
        exact ⟨by norm_num, .inl ((interior_subset h1).1.trans (by norm_num))⟩
      have hfst : (Θ.map y).1 = (ΘA.map y).1 + -(3 / 2) := by rw [← hw]; rfl
      have key : (ΘA.map y).2 ∈ KA ∪ range pA ∩ interior hole ∧
          (Θ.map y).1 ∈ Θ.height '' Ioo 0 1 := by
        by_cases h3 : -(7 / 2) ≤ (Θ.map y).1
        · obtain ⟨⟨i, hi⟩, hh⟩ :=
            hbox (Θ.map y) (mem_image_of_mem _ hy) ⟨h3, by linarith⟩ (by decide) hcol
          rw [← hw, slotCoord_slotLayer] at hi
          exact ⟨.inr ⟨⟨i, hi⟩, h1⟩, hh⟩
        · obtain ⟨hK, hh⟩ := hcapA _ (mem_image_of_mem _ hy) (not_le.1 h3)
            (by rw [← hw, slotCoord_slotLayer]; exact h1)
          rw [← hw, slotCoord_slotLayer] at hK
          exact ⟨.inl hK, hh⟩
      obtain ⟨z, hz, hzh⟩ := key.2
      exact ⟨key.1, z, hz, by rw [hΘA, hzh, hfst]; ring⟩
  -- above the first layer nothing has moved
  have hsame : ∀ w ∈ Θ.map '' Q.image, -(1 / 2) ≤ w.1 → w ∈ Θ.map '' Γ.image := by
    rintro _ ⟨y, hy, rfl⟩ hh
    obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, hxy⟩ := (hQ i).subset (mem_image_of_mem _ hyi)
    have hxΓ : x ∈ Θ.map '' Γ.image := image_mono (subset_iUnion _ i) hx
    rw [← hxy] at hh ⊢
    by_cases hr : ∃ u, slotLayer 1 (-(3 / 2)) u = x
    · obtain ⟨u, rfl⟩ := hr
      rw [(slotLayer_injective 1 _).extend_apply, comp_apply] at hh ⊢
      by_cases huS : u ∈ SA
      · exfalso
        have hu := abs_lt.1 (hSA huS).1
        obtain ⟨⟨j, hj⟩, -⟩ := hbox _ hxΓ
          (by show u.1 + _ ∈ _; constructor <;> linarith [hu.1, hu.2]) (k := 1) (by decide)
          (by rw [slotCoord_slotLayer]; exact ⟨by norm_num, (hSA huS).2⟩)
        rw [slotCoord_slotLayer] at hj
        have hu' : (u.1, u.2) ∉ GraphClasper.tubeCores τA := by
          rw [← hj]
          exact hlineA j u.1
        have hfu := (hSA (apply_mem_of_mem hfA hu' huS)).1
        change -(1 / 2) ≤ (fA u).1 + _ at hh
        linarith [(abs_lt.1 hfu).2]
      · rwa [hfA.apply_of_notMem u huS]
    · rwa [extend_apply' _ _ _ hr]
  -- the second slides off upwards
  obtain ⟨ΘB, hΘB, -, hΘBmap⟩ := exists_layerChart Θ 2 (c := 3 / 2) (hcov _ (by norm_num))
  have hPQ : P.IsIsotopic Q := by
    refine hB.isIsotopic_of_caps_top ΘB (K := KB ∪ range pB ∩ interior hole)
      (hKB.union ((finite_range pB).subset inter_subset_left).isCompact)
      (union_subset hKB' inter_subset_right) ?_ ?_
      fun i => image_map_of_layer (slotLayer_injective 2 _) hΘBmap (hP i)
    · rintro _ ⟨y, hy, rfl⟩ h1 h2
      have hw := hΘBmap y
      have hfst : (Θ.map y).1 = (ΘB.map y).1 + 3 / 2 := by rw [← hw]; rfl
      obtain ⟨h1', h1''⟩ := abs_le.1 h1
      obtain ⟨hi, -⟩ := hbox (Θ.map y) (hsame _ (mem_image_of_mem _ hy) (by linarith))
        ⟨by linarith, by linarith⟩ (k := 2) (by decide)
        (by rw [← hw, slotCoord_slotLayer]; exact ⟨by norm_num, h2⟩)
      rw [← hw, slotCoord_slotLayer] at hi
      exact mem_of_column hqB hi h2
    · rintro _ ⟨y, hy, rfl⟩ h1 h2
      have hw := hΘBmap y
      have hfst : (Θ.map y).1 = (ΘB.map y).1 + 3 / 2 := by rw [← hw]; rfl
      have hmem := hsame _ (mem_image_of_mem _ hy) (by linarith)
      have hcol : ((0 : ℝ), slotCoord 2 (Θ.map y).2) ∈ column := by
        rw [← hw, slotCoord_slotLayer]
        exact ⟨by norm_num, .inl ((interior_subset h1).1.trans (by norm_num))⟩
      have key : (ΘB.map y).2 ∈ KB ∪ range pB ∩ interior hole ∧
          (Θ.map y).1 ∈ Θ.height '' Ioo 0 1 := by
        by_cases h3 : (Θ.map y).1 ≤ 7 / 2
        · obtain ⟨⟨i, hi⟩, hh⟩ :=
            hbox (Θ.map y) hmem ⟨by linarith, h3⟩ (by decide) hcol
          rw [← hw, slotCoord_slotLayer] at hi
          exact ⟨.inr ⟨⟨i, hi⟩, h1⟩, hh⟩
        · obtain ⟨hK, hh⟩ := hcapB _ hmem (not_le.1 h3)
            (by rw [← hw, slotCoord_slotLayer]; exact h1)
          rw [← hw, slotCoord_slotLayer] at hK
          exact ⟨.inl hK, hh⟩
      obtain ⟨z, hz, hzh⟩ := key.2
      exact ⟨key.1, z, hz, by rw [hΘB, hzh, hfst]; ring⟩
  exact .trans _ _ _ (hactual.isCongruent _) (.trans _ _ _
    (hc.plug_isCongruent (hcomm m XA XB hcongA hcongB))
    (.trans _ _ _ (hPQ.isCongruent _) (hQΓ.isCongruent _)))

end Clasper.RootedSlab

end
