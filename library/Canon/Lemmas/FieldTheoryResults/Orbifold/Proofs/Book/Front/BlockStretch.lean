/-
Blocks stretched along their axis, small oriented discs and lines avoiding a curve.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.Fibred.UnivBall
import Canon.Lemmas.Skein.TwoCores.Generic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockExtend

/-!
# Stretched blocks

A block has the germ of a map that is injective and good on a thin plate which runs from the
rectangle as far to either side as is wanted, inside any open set about the rectangle's image.
Also: space is mapped onto small balls with its orientation, and of the small parallels to the
axis some one avoids a given curve.

## Main results

* `FieldTheoryResults.Orbifold.IsBlock.exists_stretch`: **stretched blocks**.
* `FieldTheoryResults.Orbifold.exists_oriented_disc`: small discs.
* `FieldTheoryResults.Orbifold.exists_parallel_avoiding`: a parallel avoiding a curve.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **Small discs**: an oriented embedding of space in a ball, the origin going to the centre. -/
theorem exists_oriented_disc (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
        Injective f ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f ∧
      f 0 = c ∧ ∀ v, f v ∈ ball c r := by
  set u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r with hu
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  obtain ⟨hs, -, hloc⟩ := blockShear_spec (φ := fun t => t + c 0) (α := fun _ => c 1)
    (β := fun _ => c 2) (μ := fun _ => (1 : ℝ)) (contDiff_id.add contDiff_const) contDiff_const
    contDiff_const contDiff_const (fun t => by simp) fun _ => one_pos
  set T := blockShear (fun t => t + c 0) (fun _ => c 1) (fun _ => c 2) fun _ => (1 : ℝ) with hT
  have hTx : ∀ x, T x = x + c := fun x => by
    ext j
    fin_cases j <;> simp [hT, blockShear, add_comm]
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T ∘ u) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := (Manifold.partialDiffeomorphUnivBall
        (0 : EuclideanSpace ℝ (Fin 3))
      hr).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (x := x) (by
        show x ∈ u.source
        simp [hus])) (hg := (hloc _).1)
  refine ⟨T ∘ u, hl, fun x y h => u.injOn (by simp [hus]) (by simp [hus]) ?_, fun x => ?_,
    by simp [hTx, hu], fun v => ?_⟩
  · simpa [hTx] using h
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => hl y) (mem_univ 0) ?_ (mem_univ x)
    have hdet : 0 < (fderiv ℝ u 0).det := by
      rw [hu, (Skein.Fibred.hasFDerivAt_univBall_zero hr).fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
      positivity
    exact (hloc _).2.comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
      ((hloc _).1.mdifferentiableAt (by simp))
        ((OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff.mdifferentiable (by simp) 0)
  · have h := u.map_source (x := v) (by simp [hus])
    rw [OpenPartialHomeomorph.univBall_target _ hr] at h
    simpa [hTx, dist_eq_norm] using h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **Stretched blocks**: the germ of a block is that of a map good on a plate from `A` to `B`,
with values in a given open set about the image of the rectangle. -/
theorem IsBlock.exists_stretch {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e)
    {O : Set M}
    (hO : IsOpen O) (heO : MapsTo e (holedRect g) O) {A B : ℝ} (hA : A ≤ -1 / 2)
    (hB : (g : ℝ) - 1 / 2 ≤ B) :
    ∃ (δ : ℝ) (V : Set (EuclideanSpace ℝ (Fin 3))) (Q : EuclideanSpace ℝ (Fin 3) → M), 0 < δ ∧ δ ≤ 1
        / 8 ∧ IsOpen V ∧ holedRect g ⊆ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ∈ Icc A B → x 0 ∉ Ioo (-1 / 2) ((g : ℝ) - 1 / 2) → |x 1|
          ≤ δ →
        |x 2| ≤ 1 / 2 → x ∈ V) ∧
      InjOn Q V ∧
      (∀ x ∈ V, Q x ∈ O ∧ IsLocalDiffeomorphAt (𝓡 3) I ∞ Q x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o Q x) ∧
      ∀ x ∈ holedRect g, Q =ᶠ[𝓝 x] e := by
  obtain ⟨δ, hδ, hδ8, hinj, hgood⟩ := he.exists_neighbourhood hO heO
  set a : ℝ := g - 1 / 2 with ha
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨φ, hφ, hd, hid, hsq⟩ := exists_increasing_squeeze (A := -1 / 2 - δ) (B := a + δ)
    (by linarith) (L := B - A + g + 1) (by linarith) hδ
  obtain ⟨hs, hsinj, hsloc⟩ := blockShear_spec hφ (contDiff_const (c := (0 : ℝ)))
    (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ))) hd fun _ => one_pos
  set S := blockShear φ (fun _ => (0 : ℝ)) (fun _ => 0) fun _ => 1 with hS
  have hSid : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ∈ Icc (-1 / 2 - δ) (a + δ) → S x = x := fun x hx
      => by
    ext j
    fin_cases j <;> simp [hS, blockShear, hid _ hx]
  refine ⟨δ, S ⁻¹' thickening (4 * δ) (holedRect g), e ∘ S, hδ, hδ8,
    isOpen_thickening.preimage hs.continuous, fun x hx => ?_, fun x hx hout h1 h2 => ?_,
    fun x hx y hy h => hsinj (hinj hx hy h), fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_preimage, hSid x ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩]
    exact self_subset_thickening (by linarith) _ hx
  · obtain ⟨s0, s1, s2⟩ := blockShear_apply φ (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 1) x
    obtain ⟨hlo, hup⟩ := hsq (x 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmono := (strictMono_of_deriv_pos hd).monotone
    have h2' : x 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_le.1 h2).1], (abs_le.1 h2).2⟩
    rcases le_or_gt (x 0) (-1 / 2) with h0 | h0
    · have := hid (-1 / 2) ⟨by linarith, by linarith⟩
      have := hmono h0
      refine mem_thickening_of_sum_abs_lt _ (mem_holedRect_left g h2') ?_
      simp only [hS, s0, s1, s2]
      simp
      rw [abs_of_nonpos (a := φ (x 0) - -1 / 2) (by linarith)]
      linarith
    · have h0' : a ≤ x 0 := le_of_not_gt fun h => hout ⟨h0, h⟩
      have := hid a ⟨by linarith, by linarith⟩
      have := hmono h0'
      refine mem_thickening_of_sum_abs_lt _ (mem_holedRect_right g h2') ?_
      simp only [hS, s0, s1, s2]
      simp
      rw [abs_of_nonneg (a := φ (x 0) - (↑g - 2⁻¹)) (by linarith)]
      linarith
  · obtain ⟨hm, hl, hp⟩ := hgood _ hx
    exact ⟨hm, IsLocalDiffeomorphAt.comp (hf := (hsloc x).1) (hg := hl),
      hp.comp (hsloc x).2 (hl.mdifferentiableAt (by simp))
        ((hsloc x).1.mdifferentiableAt (by simp))⟩
  · filter_upwards [(PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (a := -1 / 2 - δ) (b := a + δ) (x := x 0) (by linarith [hx.2.1.1])
        (by linarith [hx.2.1.2]))] with y hy
    rw [comp_apply, hSid y hy]

omit [IsManifold I ∞ M] in
/-- **A parallel avoiding a curve**: a small parallel of the axis misses, in an embedded open set,
the image of the axis under another map. -/
theorem exists_parallel_avoiding {P Q : EuclideanSpace ℝ (Fin 3) → M}
    {U V : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hV : IsOpen V)
    (hP : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) I ∞ P x)
    (hQ : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) I ∞ Q x) (hQi : InjOn Q V) {η : ℝ} (hη : 0 < η) :
    ∃ v w : ℝ, |v| < η ∧ |w| < η ∧ ∀ t s : ℝ, !₂[t, 0, 0] ∈ U → !₂[s, v, w] ∈ V →
      P !₂[t, 0, 0] ≠ Q !₂[s, v, w] := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[t, 0, 0] with hγdef
  have hγ : ContDiff ℝ ∞ γ := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [hγdef] <;> fun_prop
  have hQV : IsOpen (Q '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hxΨ, hΨ⟩ := hQ x hx
    refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Ψ.open_source.inter hV) inter_subset_left).mem_nhds ⟨x, ⟨hxΨ, hx⟩, (hΨ hxΨ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyV⟩, rfl⟩
    exact ⟨y, hyV, hΨ hy⟩
  set D := γ ⁻¹' (U ∩ P ⁻¹' (Q '' V))
  have hPc : ContinuousOn P U := fun x hx =>
    (hP x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hD : IsOpen D := (hPc.isOpen_inter_preimage hU hQV).preimage hγ.continuous
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
  set f : ℝ → ℝ × ℝ := fun t => π (invFunOn Q V (P (γ t))) with hf
  have hfs : ContDiffOn ℝ 1 f D := fun t ⟨htU, htV⟩ => by
    obtain ⟨y, hy, hyt⟩ := htV
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hV hQi hy (hQ y hy)).contMDiffAt
    rw [hyt] at h1
    exact ((π.contDiff.contMDiff.contMDiffAt.comp t
      (h1.comp t ((hP _ htU).contMDiffAt.comp t hγ.contMDiff.contMDiffAt))).contDiffAt.of_le
        (m := 1) (by exact_mod_cast le_top)).contDiffWithinAt
  obtain ⟨p, hp, hpη⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn (ι := Unit)
    (f := fun _ => f) (D := fun _ => D) (fun _ => hD) (fun _ => hfs)
    (by simp)).exists_dist_lt (0 : ℝ × ℝ) hη
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hpη
  refine ⟨p.1, p.2, by simpa using hpη.1, by simpa using hpη.2, fun t s htU hsV h => hp ?_⟩
  refine mem_iUnion.2 ⟨(), t, ⟨htU, ⟨_, hsV, h.symm⟩⟩, ?_⟩
  show π (invFunOn Q V (P !₂[t, 0, 0])) = p
  rw [h, hQi.leftInvOn_invFunOn hsV]
  ext <;> simp [π]

end FieldTheoryResults.Orbifold

end
