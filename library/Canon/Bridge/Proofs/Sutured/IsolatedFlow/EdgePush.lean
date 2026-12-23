/-
Moves of a side along its edge by translations cut off in charts.
-/
import Canon.Lemmas.Analysis.FamilyInverse
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# Moves along the edge of a side

A translation in a chart, cut off outside a compact set, is a diffeomorphism; it keeps a function
that is a coordinate of the chart if it moves at right angles to that coordinate.  Moves along the
edge of a side keep its height, its orientation and the sign of a second function, and are the
identity near the zeros of that function.

## Main definitions

* `Canon.Sutured.IsEdgeMove`, `Canon.Sutured.IsPushFamily`

## Main results

* `Canon.Sutured.exists_chartPush`, `Canon.Sutured.exists_edgePush`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff NNReal

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- `Ψ` keeps the height and the orientation, keeps the sign of `s` and is the identity near the
zeros of `s`. -/
structure IsEdgeMove (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ)
    (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  preserves : o.Preserves o Ψ
  height_eq : ∀ y, h (Ψ y) = h y
  pos_iff : ∀ y, 0 < s (Ψ y) ↔ 0 < s y
  eq_zero_iff : ∀ y, s (Ψ y) = 0 ↔ s y = 0
  eventually_eq : ∀ y, s y = 0 → ∀ᶠ z in 𝓝 y, Ψ z = z

/-- A smooth family of diffeomorphisms with smooth inverses, the identity at zero and outside a
compact subset of `O`, of which those at right angles to the first axis are moves along the
edge. -/
structure IsPushFamily (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (O : Set N)
    (τ : EuclideanSpace ℝ (Fin 3) → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
    (fun p : EuclideanSpace ℝ (Fin 3) × N => τ p.1 p.2)
  contMDiff_symm : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
    (fun p : EuclideanSpace ℝ (Fin 3) × N => (τ p.1).symm p.2)
  zero : ∀ y, τ 0 y = y
  fix : ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ v, ∀ y ∉ K, τ v y = y
  move : ∀ v, v 0 = 0 → IsEdgeMove o h s (τ v)

omit [T2Space N] in
/-- A push family in a set is one in every larger set. -/
theorem IsPushFamily.mono {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {O O' : Set N}
    {τ : EuclideanSpace ℝ (Fin 3) → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hτ : IsPushFamily o h s O τ)
    (hOO : O ⊆ O') : IsPushFamily o h s O' τ :=
  ⟨hτ.contMDiff, hτ.contMDiff_symm, hτ.zero,
    let ⟨K, hK, hKO, hfix⟩ := hτ.fix
    ⟨K, hK, hKO.trans hOO, hfix⟩, hτ.move⟩

namespace IsEdgeMove

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {Ψ Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}

omit [T2Space N] in
/-- Two moves in turn are a move. -/
theorem trans (hΨ : IsEdgeMove o h s Ψ) (hΘ : IsEdgeMove o h s Θ) :
    IsEdgeMove o h s (Ψ.trans Θ) where
  preserves := hΨ.preserves.diffeomorph_trans hΘ.preserves
  height_eq y := (hΘ.height_eq _).trans (hΨ.height_eq y)
  pos_iff y := (hΘ.pos_iff _).trans (hΨ.pos_iff y)
  eq_zero_iff y := (hΘ.eq_zero_iff _).trans (hΨ.eq_zero_iff y)
  eventually_eq y hy := by
    filter_upwards [hΨ.eventually_eq y hy, hΘ.eventually_eq y hy] with z h1 h2
    show Θ (Ψ z) = z
    rw [h1, h2]

omit [T2Space N] in
/-- The inverse of a move is a move. -/
theorem symm (hΨ : IsEdgeMove o h s Ψ) : IsEdgeMove o h s Ψ.symm where
  preserves := hΨ.preserves.diffeomorph_symm
  height_eq y := by
    conv_rhs => rw [← Ψ.apply_symm_apply y, hΨ.height_eq]
  pos_iff y := by
    conv_rhs => rw [← Ψ.apply_symm_apply y, hΨ.pos_iff]
  eq_zero_iff y := by
    conv_rhs => rw [← Ψ.apply_symm_apply y, hΨ.eq_zero_iff]
  eventually_eq y hy := (hΨ.eventually_eq y hy).mono fun z hz => by
    conv_lhs => rw [← hz]
    exact Ψ.symm_apply_apply z

end IsEdgeMove

omit [IsManifold (𝓡 3) ∞ N] in
/-- **Translations cut off in a chart.**  A smooth family of diffeomorphisms, the identity
outside a compact subset of an open set in the source of a chart, moves every point there along
the parameter and translates a given compact subset by every small parameter. -/
theorem exists_chartPush {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {L O : Set N} (hL : IsCompact L)
    (hO : IsOpen O) (hLO : L ⊆ O) (hOe : O ⊆ e.source) :
    ∃ (τ : EuclideanSpace ℝ (Fin 3) → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (K : Set N),
      IsCompact K ∧ K ⊆ O ∧
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : EuclideanSpace ℝ (Fin 3) × N => τ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : EuclideanSpace ℝ (Fin 3) × N => (τ p.1).symm p.2) ∧
      (∀ y, τ 0 y = y) ∧ (∀ v, ∀ y ∉ K, τ v y = y) ∧
      (∀ v, ∀ y ∈ e.source, τ v y ∈ e.source ∧ ∃ c : ℝ, e (τ v y) = e y + c • v) ∧
      ∀ᶠ v in 𝓝 0, ∀ y ∈ L, e (τ v y) = e y + v := by
  set W : Set (EuclideanSpace ℝ (Fin 3)) := e.target ∩ e.symm ⁻¹' O with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm hO
  have hLW : e '' L ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.map_source (hOe (hLO hy)), by
      show e.symm (e y) ∈ O
      rw [e.left_inv (hOe (hLO hy))]; exact hLO hy⟩
  obtain ⟨ρ, C, hρ, hC, hCW, hρ1, hρ0⟩ := Manifold.exists_cutoff_of_isCompact
    (hL.image_of_continuousOn (e.continuousOn.mono (hLO.trans hOe))) hWo hLW
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (HasCompactSupport.intro hC hρ0) hρ (by simp)
  set ε : ℝ := 1 / (2 * ((Lρ : ℝ) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨ε / 2, ε, half_pos hεpos, half_lt_self hεpos⟩
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v z => ρ z • b v • v with hg
  have hgs : ∀ v, ContDiff ℝ ∞ (g v) := fun v => hρ.smul contDiff_const
  have hsmall : ∀ v, ‖b v • v‖ ≤ ε := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases hv : ‖v‖ ≤ ε
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hv
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hv).le), zero_mul]
      exact hεpos.le
  have hk : ∀ v, Lρ * ‖b v • v‖₊ < 1 := fun v => by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h1 : (Lρ : ℝ) * ‖b v • v‖ ≤ Lρ * ε :=
      mul_le_mul_of_nonneg_left (hsmall v) Lρ.coe_nonneg
    have h2 : (Lρ : ℝ) * ε < 1 := by
      rw [hε, mul_one_div, div_lt_one (by positivity)]
      linarith [Lρ.coe_nonneg]
    linarith
  have hgL : ∀ v, LipschitzWith (Lρ * ‖b v • v‖₊) (g v) := fun v => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    push_cast
    have h1 : |ρ x - ρ y| ≤ Lρ * ‖x - y‖ := by simpa [dist_eq_norm] using hLρ.dist_le_mul x y
    calc |ρ x - ρ y| * ‖b v • v‖ ≤ Lρ * ‖x - y‖ * ‖b v • v‖ := by gcongr
      _ = Lρ * ‖b v • v‖ * ‖x - y‖ := by ring
  let H := fun v => LipschitzPerturbation.homeomorph (g v) (hgL v) (hk v)
  have hH : ∀ v z, H v z = z + ρ z • b v • v := fun v z => rfl
  have hid : ∀ v, ∀ z ∉ C, H v z = z := fun v z hz => by
    rw [hH, hρ0 z hz, zero_smul, add_zero]
  have hid' : ∀ v, ∀ z ∉ C, (H v).symm z = z := fun v z hz => by
    conv_lhs => rw [← hid v z hz]
    exact (H v).symm_apply_apply z
  have hmaps : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, Injective f →
      (∀ z ∉ C, f z = z) → ∀ z ∈ W, f z ∈ W := fun {f} hf hfid z hz => by
    by_contra hn
    exact hn (by rwa [hf (hfid _ fun hc => hn (hCW hc))])
  have hq : ∀ z ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.symm z := fun z hz =>
    isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he hz.1
  have hinj : InjOn e.symm W := e.symm.injOn.mono inter_subset_left
  have hinv : ∀ {f f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ z, f' (f z) = z) → (∀ z ∈ W, f z ∈ W) → ∀ x,
        Manifold.implantOn e.symm W f' (Manifold.implantOn e.symm W f x) = x := by
    intro f f' hff hf x
    by_cases hx : x ∈ e.symm '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj f hz, Manifold.implantOn_apply hinj f' (hf z hz), hff]
    · rw [Manifold.implantOn_of_notMem f hx, Manifold.implantOn_of_notMem f' hx]
  have hjoint : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanSpace ℝ (Fin 3) × N => Manifold.implantOn e.symm W (H p.1) p.2 :=
    Manifold.contMDiff_implantOn hWo hq hinj hC hCW
      (h := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => H p.1 p.2)
      (contDiff_snd.add ((hρ.comp contDiff_snd).smul
        ((b.contDiff.comp contDiff_fst).smul contDiff_fst)))
      hid fun v => hmaps (H v).injective (hid v)
  obtain ⟨H', hH', hH'H, hHH'⟩ := ContDiff.exists_family_inverse
    (f := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => H p.1 p.2)
    (contDiff_snd.add ((hρ.comp contDiff_snd).smul
      ((b.contDiff.comp contDiff_fst).smul contDiff_fst)))
    (fun v => (H v).bijective) fun v z => by
      rw [(LipschitzPerturbation.hasFDerivAt_homeomorph (hgL v) (hk v)
        ((hgs v).differentiable (by simp)) z).fderiv]
      exact ContinuousLinearEquiv.injective _
  have hH'eq : ∀ v z, H' (v, z) = (H v).symm z := fun v z =>
    ((H v).symm_apply_eq.2 (hHH' v z).symm).symm
  let τ : EuclideanSpace ℝ (Fin 3) → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun v =>
    { toFun := Manifold.implantOn e.symm W (H v)
      invFun := Manifold.implantOn e.symm W (H v).symm
      left_inv := hinv (H v).symm_apply_apply (hmaps (H v).injective (hid v))
      right_inv := hinv (H v).apply_symm_apply (hmaps (H v).symm.injective (hid' v))
      contMDiff_toFun := hjoint.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun :=
        (Manifold.contMDiff_implantOn (V := ℝ) hWo hq hinj hC hCW
          (h := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (H v).symm p.2)
          ((LipschitzPerturbation.contDiff_homeomorph_symm (hgL v) (hk v) (by simp) (hgs v)).comp
            contDiff_snd)
          (fun _ => hid' v) fun _ => hmaps (H v).symm.injective (hid' v)).comp
          ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id) }
  have hτ : ∀ v y, τ v y = Manifold.implantOn e.symm W (H v) y := fun _ _ => rfl
  refine ⟨τ, e.symm '' C, hC.image_of_continuousOn (e.continuousOn_symm.mono
    (hCW.trans inter_subset_left)), ?_, hjoint, ?_, fun y => ?_,
    fun v y hy => Manifold.implantOn_of_notMem_image hinj (hid v) hy, fun v y hy => ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hCW hz).2
  · exact (Manifold.contMDiff_implantOn hWo hq hinj hC hCW hH'
      (fun v z hz => (hH'eq v z).trans (hid' v z hz))
      fun v z hz => by rw [hH'eq]; exact hmaps (H v).symm.injective (hid' v) z hz).congr
      fun p => by
        show Manifold.implantOn e.symm W (H p.1).symm p.2 = _
        rw [show (fun z => H' (p.1, z)) = (H p.1).symm from funext (hH'eq p.1)]
  · exact Manifold.implantOn_of_notMem_image (C := ∅) hinj (fun z _ => by simp [hH]) (by simp)
  · by_cases hyW : y ∈ e.symm '' W
    · obtain ⟨z, hz, rfl⟩ := hyW
      have hm := hmaps (H v).injective (hid v) z hz
      rw [hτ, Manifold.implantOn_apply hinj _ hz]
      refine ⟨e.map_target hm.1, ρ z * b v, ?_⟩
      rw [e.right_inv hm.1, e.right_inv hz.1, hH, smul_smul]
    · rw [hτ, Manifold.implantOn_of_notMem _ hyW]
      exact ⟨hy, 0, by simp⟩
  · filter_upwards [Metric.closedBall_mem_nhds 0 (half_pos hεpos)] with v hv y hy
    have hyW : e y ∈ W := hLW (mem_image_of_mem e hy)
    have hm := hmaps (H v).injective (hid v) _ hyW
    have hτy : τ v y = e.symm (H v (e y)) := by
      conv_lhs => rw [← e.left_inv (hOe (hLO hy))]
      rw [hτ, Manifold.implantOn_apply hinj _ hyW]
    rw [hτy, e.right_inv hm.1, hH, hρ1 _ (mem_image_of_mem e hy), b.one_of_mem_closedBall hv,
      one_smul, one_smul]

/-- In a chart with the height as a coordinate and on a set where `s` has one sign, translations
at right angles to that coordinate are moves along the edge. -/
theorem exists_edgePush (o : Manifold.Orientation (𝓡 3) N) {h s : N → ℝ}
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (h0 : ∀ y ∈ e.source, e y 0 = h y) {L O : Set N}
    (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O) (hOe : O ⊆ e.source)
    (hsign : (∀ y ∈ O, 0 < s y) ∨ ∀ y ∈ O, s y < 0) :
    ∃ τ, IsPushFamily o h s O τ ∧
      (∀ v, ∀ y ∈ e.source, τ v y ∈ e.source) ∧
      ∀ᶠ v in 𝓝 0, ∀ y ∈ L, e (τ v y) = e y + v := by
  obtain ⟨τ, K, hK, hKO, hsm, hsm', hτ0, hfix, hline, htrans⟩ := exists_chartPush he hL hO hLO hOe
  have hmem : ∀ v, ∀ y ∈ O, τ v y ∈ O := fun v y hy => by
    by_contra hn
    have h1 : τ v y = y := (τ v).injective (hfix v _ fun hK' => hn (hKO hK'))
    exact hn (h1.symm ▸ hy)
  have hne : ∀ y ∈ O, s y ≠ 0 := fun y hy =>
    hsign.elim (fun hp => (hp y hy).ne') fun hn => (hn y hy).ne
  refine ⟨τ, ⟨hsm, hsm', hτ0, ⟨K, hK, hKO, hfix⟩,
    fun v hv => ⟨?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_⟩⟩,
    fun v y hy => (hline v y hy).1, htrans⟩
  · have h1 := o.preserves_of_diffeomorph_family (fun t : ℝ => τ (t • v))
      (hsm.comp (((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)).smul contMDiff_const).prodMk
        contMDiff_snd))
      (Diffeomorph.ext fun y => by
        show τ ((0 : ℝ) • v) y = y
        rw [zero_smul, hτ0]) 1
    simpa using h1
  · by_cases hy : y ∈ e.source
    · obtain ⟨hy', c, hc⟩ := hline v y hy
      rw [← h0 _ hy', hc, ← h0 y hy]
      simp [hv]
    · rw [hfix v y fun hy' => hy (hOe (hKO hy'))]
  · by_cases hy : y ∈ O
    · rcases hsign with hp | hn
      · simp [hp y hy, hp _ (hmem v y hy)]
      · simp [(hn y hy).not_gt, (hn _ (hmem v y hy)).not_gt]
    · rw [hfix v y fun hy' => hy (hKO hy')]
  · by_cases hy : y ∈ O
    · simp [hne y hy, hne _ (hmem v y hy)]
    · rw [hfix v y fun hy' => hy (hKO hy')]
  · exact (hK.isClosed.isOpen_compl.eventually_mem fun hy' => hne y (hKO hy') hy).mono
      fun z hz => hfix v z hz

end Canon.Sutured

end
