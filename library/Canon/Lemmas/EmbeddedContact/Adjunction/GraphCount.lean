/-
The common points of two surfaces that are graphs over covers of a cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.EndCover
import Canon.Lemmas.EmbeddedContact.Adjunction.StrandZeros

/-!
# The common points of two graphs

Two surfaces that are graphs over covers of the cylinder over one closed orbit meet in the common
values of the two braids, with the same signs.

## Main results

* `EmbeddedContact.IsOrbitTube.hasIntersectionNumber_graphs`: the common points with their signs.
* `EmbeddedContact.IsEndCover.isCompact_common`: the common points along a homotopy.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {γ : ℝ → M} {Ψ : ℝ × ℂ → M} {T ρ x₀ x₁ : ℝ} {σ : ℤˣ} {p : D} {p' : D'} {a a' : ℕ} {R : ℂ → D}
  {R' : ℂ → D'} {g g' : ℂ → ℂ} {G : D → ℝ × M} {G' : D' → ℝ × M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A graph over a cover, in the coordinates of one of its sheets. -/
theorem IsEndCover.exists_graph (hR : IsEndCover p a x₀ R) (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w))
    (hG : ∀ b : ℂ, x₀ < b.re → G (R b) = tubePoint T Ψ σ (b, g b)) {b : ℂ} (hb : x₀ < b.re)
    (k : ℕ) : ∃ (β : D → ℂ) (P : ℂ →L[ℝ] ℂ), β (R (b + k * I)) = b ∧
      (∀ᶠ z in 𝓝 (R (b + k * I)), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ β z) ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) β (R (b + k * I)) P ∧ 0 < P.det ∧
          G =ᶠ[𝓝 (R (b + k * I))] fun z => tubePoint T Ψ σ (β z, g (β z + k * I)) := by
  have hb' : x₀ < (b + k * I).re := by simpa
  obtain ⟨β, P, hβ, hs, hP, hP0, he⟩ := hR.exists_inverse hb'
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ζ - k * I := contDiff_id.sub contDiff_const
  refine ⟨fun z => β z - k * I, P, by simp [hβ], hs.mono fun z hz =>
    h1.contMDiff.contMDiffAt.comp z hz, ?_, hP0, ?_⟩
  · exact (((hasFDerivAt_id (𝕜 := ℝ) _).sub_const (k * I : ℂ)).hasMFDerivAt.comp _ hP)
  · filter_upwards [he, hs.self_of_nhds.continuousAt.eventually
      ((isOpen_lt continuous_const continuous_re).mem_nhds (hβ.symm ▸ hb' : x₀ < (β _).re))]
      with z hz hz1
    have h2 : β z - k * I + k * I = β z := sub_add_cancel _ _
    rw [h2, tubePoint_sub_mul_I hΨ, ← hG _ hz1, hz]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Graphs of smooth functions over a cover are smooth. -/
theorem IsEndCover.eventually_contMDiffAt (hR : IsEndCover p a x₀ R)
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w))
    (hG : ∀ b : ℂ, x₀ < b.re → G (R b) = tubePoint T Ψ σ (b, g b))
    (hg : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ ∞ g b) {b : ℂ} (hb : x₀ < b.re) :
    ∀ᶠ z in 𝓝 (R b), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G z := by
  obtain ⟨β, -, hβ, hs, -, -, he⟩ := hR.exists_graph hΨ1 hG hb 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at hβ hs he
  filter_upwards [hs, he.eventuallyEq_nhds, hs.self_of_nhds.continuousAt.eventually
    ((isOpen_lt continuous_const continuous_re).mem_nhds (hβ.symm ▸ hb : x₀ < (β _).re))]
    with z h1 h2 h3
  exact ((contMDiff_tubePoint hΨ _).comp z ((contDiffAt_id.prodMk (hg _ h3)).contMDiffAt.comp z
    h1)).congr_of_eventuallyEq h2

/-- **The common points of two graphs** over covers of a cylinder are the common values of the two
braids. -/
theorem IsOrbitTube.hasIntersectionNumber_graphs [T2Space M] [T2Space D] [T2Space D']
    [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] (hΨ : IsOrbitTube α γ T Ψ) (hT : 0 < T)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ})
    (hpos : ∀ w : ℂ, ‖w‖ < ρ → ∀ b : ℂ, 0 < volume α (tubePoint T Ψ σ (b, w)).2
      ![tubePointDeriv T Ψ σ (b, w) (1, 0), tubePointDeriv T Ψ σ (b, w) (I, 0),
        tubePointDeriv T Ψ σ (b, w) (0, 1), tubePointDeriv T Ψ σ (b, w) (0, I)])
    (hR : IsEndCover p a x₀ R) (hR' : IsEndCover p' a' x₀ R') (hx : x₀ < x₁)
    (hg : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ ∞ g b ∧ ‖g b‖ < ρ) (hp : Function.Periodic g (a * I))
    {e : ℂ} (hg' : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ ∞ g' b ∧ ‖g' b + e‖ < ρ)
    (hp' : Function.Periodic g' (a' * I)) (hG : ∀ b : ℂ, x₀ < b.re →
      G (R b) = tubePoint T Ψ σ (b, g b)) (hG' : ∀ b : ℂ, x₀ < b.re →
        G' (R' b) = tubePoint T Ψ σ (b, g' b + e))
    (hreg : ∀ (q : ℕ × ℕ) (b : ℂ), x₁ < b.re → strandDifference g g' e q b = 0 →
      (fderiv ℝ (strandDifference g g' e q) b).det ≠ 0) {B : Finset (ℂ × Fin a × Fin a')}
    (hB : ∀ q, q ∈ B ↔ x₁ < q.1.re ∧ q.1.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧
      strandDifference g g' e (q.2.1, q.2.2) q.1 = 0) :
    HasIntersectionNumber α ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G G'
      (∑ q ∈ B, (SignType.sign
        (fderiv ℝ (strandDifference g g' e (q.2.1, q.2.2)) q.1).det : ℤ)) := by
  have hΩ : IsOpen ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) :=
    (hR.isOpen_image hx.le).prod (hR'.isOpen_image hx.le)
  have hGs {b : ℂ} (hb : x₁ < b.re) := hR.eventually_contMDiffAt hΨ.contMDiff hΨ.map_add_one hG
    (fun b hb => (hg b hb).1) (hx.trans hb)
  have hGs' {b : ℂ} (hb : x₁ < b.re) := hR'.eventually_contMDiffAt (g := fun b => g' b + e)
    hΨ.contMDiff hΨ.map_add_one hG' (fun b hb => (hg' b hb).1.add contDiffAt_const) (hx.trans hb)
  -- the common points
  let j (q : ℂ × Fin a × Fin a') : D × D' := (R (q.1 + (q.2.1 : ℕ) * I), R' (q.1 + (q.2.2 : ℕ) * I))
  have hj : BijOn j B (((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) ∩
      {r | G r.1 = G' r.2}) := by
    have h1 {b b' : ℂ} (hb : x₀ < b.re) (hb' : x₀ < b'.re) : G (R b) = G' (R' b') ↔
        g b = g' b' + e ∧ ∃ n : ℤ, b' = b + n * I := by
      rw [hG b hb, hG' b' hb', tubePoint_eq_iff hΨ.map_add_one hT hinj (hg b hb).2 (hg' b' hb').2]
    refine ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, ?_⟩
    · obtain ⟨h2, -, h3⟩ := (hB q).1 hq
      have h4 (k : ℕ) : x₁ < (q.1 + k * I).re := by simpa
      refine ⟨⟨⟨_, h4 _, rfl⟩, _, h4 _, rfl⟩, (h1 (hx.trans (h4 _)) (hx.trans (h4 _))).2
        ⟨sub_eq_zero.1 h3, q.2.2 - q.2.1, ?_⟩⟩
      push_cast
      ring
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
      obtain ⟨h4, h5, -⟩ := (hB q).1 hq
      obtain ⟨h4', h5', -⟩ := (hB q').1 hq'
      have h6 {a : ℕ} {i i' : Fin a} {n : ℤ}
          (h : q'.1 + (i' : ℕ) * I = q.1 + (i : ℕ) * I + n * (a * I)) : q.1 = q'.1 ∧ i = i' := by
        have h7 := congrArg im h
        simp only [add_im, mul_im, natCast_re, natCast_im, intCast_re, intCast_im, I_re, I_im,
          mul_one, mul_zero, add_zero, mul_re, sub_zero] at h7
        have h8 : (-1 : ℝ) < (i + n * a - i' : ℤ) := by
          push_cast
          linarith [h5.2, h5'.1]
        have h9 : ((i + n * a - i' : ℤ) : ℝ) < 1 := by
          push_cast
          linarith [h5'.2, h5.1]
        have h10 : (i' : ℤ) = i + n * a := by
          have h11 : -1 < (i + n * a - i' : ℤ) := by exact_mod_cast h8
          have h12 : (i + n * a - i' : ℤ) < 1 := by exact_mod_cast h9
          omega
        have h11 : (i' : ℤ) % a = (i + n * a) % a := congrArg (· % (a : ℤ)) h10
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at h11
        have h12 : ((i' : ℕ) : ℝ) = (i : ℕ) + n * a := by exact_mod_cast h10
        exact ⟨Complex.ext (by simpa using (congrArg re h).symm) (by linarith),
          Fin.ext (by exact_mod_cast h11.symm)⟩
      obtain ⟨n, hn⟩ := (hR.eq_iff (by simpa using hx.trans h4) (by simpa using hx.trans h4')).1 h2
      obtain ⟨n', hn'⟩ := (hR'.eq_iff (by simpa using hx.trans h4)
        (by simpa using hx.trans h4')).1 h3
      exact Prod.ext (h6 hn).1 (Prod.ext (h6 hn).2 (h6 hn').2)
    · rintro ⟨-, -⟩ ⟨⟨⟨b, hb, rfl⟩, b', hb', rfl⟩, h2⟩
      obtain ⟨h3, n, rfl⟩ := (h1 (hx.trans hb) (hx.trans hb')).1 h2
      have h4 {a : ℕ} (ha : 0 < a) (m : ℤ) : ∃ (i : Fin a) (l : ℤ), m = i + l * a := by
        have h5 := Int.emod_nonneg m (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)
        have h6 := Int.emod_lt_of_pos m (Nat.cast_pos.2 ha : (0 : ℤ) < a)
        refine ⟨⟨(m % a).toNat, by omega⟩, m / a, ?_⟩
        rw [Int.toNat_of_nonneg h5, Int.emod_add_ediv_mul]
      let m := ⌊b.im + 1 / 2⌋
      obtain ⟨i, l, hi⟩ := h4 hR.pos m
      obtain ⟨k, l', hk⟩ := h4 hR'.pos (m + n)
      have e1 : b = b - m * I + (i : ℕ) * I + l * (a * I) := by
        rw [hi]
        push_cast
        ring
      have e2 : b + n * I = b - m * I + (k : ℕ) * I + l' * (a' * I) := by
        have h5 : (n : ℂ) = (m + n : ℤ) - m := by push_cast; ring
        rw [h5, hk]
        push_cast
        ring
      have h5 (k : ℕ) : x₀ < (b - m * I + k * I).re := by simpa using hx.trans hb
      refine ⟨(b - m * I, i, k), (hB _).2 ⟨by simpa, ?_, ?_⟩, Prod.ext
        ((hR.eq_iff (h5 _) (hx.trans hb)).2 ⟨l, e1⟩)
          ((hR'.eq_iff (h5 _) (hx.trans hb')).2 ⟨l', e2⟩)⟩
      · have h6 : (b - m * I).im = b.im - m := by simp
        rw [h6]
        constructor <;> linarith [Int.floor_le (b.im + 1 / 2), Int.lt_floor_add_one (b.im + 1 / 2)]
      · have h6 : g (b - m * I + (i : ℕ) * I) = g b := by
          conv_rhs => rw [e1]
          exact (hp.int_mul l _).symm
        have h7 : g' (b - m * I + (k : ℕ) * I) = g' (b + n * I) := by
          conv_rhs => rw [e2]
          exact (hp'.int_mul l' _).symm
        rw [strandDifference, h6, h7, h3, sub_self]
  have hsign (q : ℂ × Fin a × Fin a') (hq : q ∈ B) : intersectionSign α G G' (j q).1 (j q).2 =
      SignType.sign (fderiv ℝ (strandDifference g g' e (q.2.1, q.2.2)) q.1).det := by
    obtain ⟨h1, -, h2⟩ := (hB q).1 hq
    have h0 := hx.trans h1
    obtain ⟨β, P, h3, -, h4, h5, h6⟩ := hR.exists_graph hΨ.map_add_one hG h0 q.2.1
    obtain ⟨β', P', h3', -, h4', h5', h6'⟩ := hR'.exists_graph (g := fun b => g' b + e)
      hΨ.map_add_one hG' h0 q.2.2
    have h7 (k : ℕ) : x₀ < (q.1 + k * I).re := by simpa
    have h8 (k : ℕ) : DifferentiableAt ℝ (fun b : ℂ => b + k * I) q.1 := by fun_prop
    exact intersectionSign_eq_sign_det (f := fun b => g (b + (q.2.1 : ℕ) * I))
      (f' := fun b => g' (b + (q.2.2 : ℕ) * I) + e) (hasMFDerivAt_tubePoint hΨ.contMDiff _)
      (hpos _ (hg _ (h7 _)).2 _) h4 h3 h5 h6
      (((hg _ (h7 _)).1.differentiableAt (by simp)).comp q.1 (h8 _)) h4' h3' h5' h6'
      ((((hg' _ (h7 _)).1.differentiableAt (by simp)).comp q.1 (h8 _)).add_const e)
      (sub_eq_zero.1 h2)
  have h1 := hasIntersectionNumber_of_transverse (α := α) hΩ (g := G) (g' := G') ?_ ?_ ?_ ?_
  · convert h1 using 1
    rw [intersectionCount, ← finsum_mem_eq_of_bijOn j hj fun q hq => (hsign q hq).symm,
      finsum_mem_coe_finset]
  · rintro ⟨-, -⟩ ⟨⟨b, hb, rfl⟩, b', hb', rfl⟩
    exact ((hGs hb).self_of_nhds.continuousAt.comp (x := (R b, R' b')) (f := Prod.fst)
      continuousAt_fst).prodMk ((hGs' hb').self_of_nhds.continuousAt.comp (x := (R b, R' b'))
        (f := Prod.snd) continuousAt_snd) |>.continuousWithinAt
  · exact (hj.image_eq ▸ B.finite_toSet.image j).isCompact
  · rintro ⟨-, -⟩ ⟨⟨b, hb, rfl⟩, b', hb', rfl⟩ -
    exact ⟨hGs hb, hGs' hb'⟩
  · intro r hr h
    obtain ⟨q, hq, rfl⟩ := hj.surjOn ⟨hr, h⟩
    obtain ⟨h1, -, h2⟩ := (hB q).1 hq
    rw [hsign q hq]
    have h3 (s : SignType) : s ≠ 0 → (s : ℤ) ≠ 0 := by decide +revert
    exact h3 _ (sign_ne_zero.2 (hreg _ _ h1 h2))

/-- Each point of the image is that of a point of a fundamental domain. -/
theorem IsEndCover.exists_im_mem (hR : IsEndCover p a x₀ R) {b : ℂ} (hb : x₀ < b.re) :
    ∃ b' : ℂ, b'.re = b.re ∧ b'.im ∈ Icc (0 : ℝ) a ∧ R b' = R b := by
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 hR.pos
  have h1 : (b - ⌊b.im / a⌋ * (a * I)).re = b.re := by simp
  have h2 : (b - ⌊b.im / a⌋ * (a * I)).im = b.im - ⌊b.im / a⌋ * a := by simp
  refine ⟨b - ⌊b.im / a⌋ * (a * I), h1, ?_, (hR.eq_iff (h1.symm ▸ hb) hb).2
    ⟨⌊b.im / a⌋, (sub_add_cancel _ _).symm⟩⟩
  rw [h2]
  have h3 := (le_div_iff₀ ha).1 (Int.floor_le (b.im / a))
  have h4 := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one (b.im / a))
  constructor <;> linarith

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The common points of two surfaces along a homotopy form a compact set, if they lie over a
compact part of a cylinder. -/
theorem IsEndCover.isCompact_common [T2Space M] [T2Space D] [T2Space D']
    (hR : IsEndCover p a x₀ R) (hR' : IsEndCover p' a' x₀ R') {x₂ x₃ : ℝ} (hx : x₀ < x₂)
    {H : ℝ → D' → ℝ × M}
    (hG : ContinuousOn G (R '' {b | x₀ < b.re}))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ (R' '' {b | x₀ < b.re})))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b b' : ℂ, x₀ < b.re → x₀ < b'.re → b.im ∈ Icc (0 : ℝ) a →
      b'.im ∈ Icc (0 : ℝ) a' → G (R b) = H t (R' b') → b.re ∈ Icc x₂ x₃ ∧ b'.re ∈ Icc x₂ x₃) :
    IsCompact {q : ℝ × D × D' | q.1 ∈ Icc (0 : ℝ) 1 ∧
      q.2 ∈ (R '' {b | x₀ < b.re}) ×ˢ (R' '' {b | x₀ < b.re}) ∧ G q.2.1 = H q.1 q.2.2} := by
  have hK (a : ℕ) : IsCompact (Icc x₂ x₃ ×ℂ Icc (0 : ℝ) a) := isCompact_Icc.reProdIm isCompact_Icc
  have h1 : IsCompact (Icc (0 : ℝ) 1 ×ˢ (R '' (Icc x₂ x₃ ×ℂ Icc (0 : ℝ) a)) ×ˢ
      (R' '' (Icc x₂ x₃ ×ℂ Icc (0 : ℝ) a'))) :=
    isCompact_Icc.prod (((hK a).image_of_continuousOn fun b hb =>
      (hR.continuousAt (hx.trans_le hb.1.1)).continuousWithinAt).prod
        ((hK a').image_of_continuousOn fun b hb =>
          (hR'.continuousAt (hx.trans_le hb.1.1)).continuousWithinAt))
  have h2 {a : ℕ} : Icc x₂ x₃ ×ℂ Icc (0 : ℝ) a ⊆ {b | x₀ < b.re} := fun b hb => hx.trans_le hb.1.1
  have h3 := h1.isClosed.isClosed_eq
    (hG.comp (f := fun q : ℝ × D × D' => q.2.1) (by fun_prop) fun q hq => image_mono h2 hq.2.1)
    (hH.comp (f := fun q : ℝ × D × D' => (q.1, q.2.2)) (by fun_prop) fun q hq =>
      ⟨hq.1, image_mono h2 hq.2.2⟩)
  convert h1.of_isClosed_subset h3 fun q hq => hq.1 using 1
  ext q
  constructor
  · obtain ⟨t, z, w⟩ := q
    rintro ⟨ht, ⟨⟨b, hb, rfl⟩, b', hb', rfl⟩, he⟩
    obtain ⟨c, hc, hca, hcb⟩ := hR.exists_im_mem hb
    obtain ⟨c', hc', hca', hcb'⟩ := hR'.exists_im_mem hb'
    obtain ⟨h4, h5⟩ := h t ht c c' (hc ▸ hb) (hc' ▸ hb') hca hca' (by rw [hcb, hcb']; exact he)
    exact ⟨⟨ht, ⟨c, ⟨h4, hca⟩, hcb⟩, c', ⟨h5, hca'⟩, hcb'⟩, he⟩
  · exact fun hq => ⟨hq.1.1, ⟨image_mono h2 hq.1.2.1, image_mono h2 hq.1.2.2⟩, hq.2⟩

end EmbeddedContact
