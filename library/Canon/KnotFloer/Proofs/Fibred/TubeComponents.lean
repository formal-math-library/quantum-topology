/-
The components of the tube of a sheet.
-/
import Canon.KnotFloer.Proofs.Fibred.SheetBasis
import Canon.KnotFloer.Proofs.Fibred.TubeFacts

/-!
# The components of a tube

A thin tube of a sheet in a side retracts onto the sheet by the flow of its collar, so each of
its components contains exactly one component of the sheet.  So the sheet meets the good part
of its tube in its components with rim points in both parts of the edge.

## Main results

* `FarFloer.FibredDetection.eventually_connectedComponentIn_sheetTube`
* `FarFloer.FibredDetection.eventually_sheet_inter_goodTube`
* `FarFloer.FibredDetection.eventually_exists_isCocycleBasis_goodTube`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {ψ : N → ℂ}

/-- A thin tube in the closed side retracts onto the sheet through the tube. -/
private theorem exists_retraction (hψ : P.IsSheet ψ) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e, ∃ H : I × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧
      ∀ x, 0 ≤ P.height x → 0 < (ψ x).re → |(ψ x).im| < a →
        (∀ u, 0 ≤ P.height (H (u, x)) ∧ 0 < (ψ (H (u, x))).re ∧
          (ψ (H (u, x))).im = (1 - (u : ℝ)) * (ψ x).im) ∧
        ψ (H (1, x)) = 1 := by
  obtain ⟨Φ, hΦ, hΦ0, e₁, he₁, h₁⟩ := exists_collarFlow hψ
  obtain ⟨Φ', hΦ', hΦ'0, e₂, he₂, h₂⟩ := exists_collarFlow (isSheet_conj hψ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun a ha => ?_⟩
  have him : Continuous fun x => (ψ x).im :=
    Complex.continuous_im.comp hψ.contMDiff.continuous
  let G : I × N → N := fun p => Φ' ((p.1 : ℝ) * max (-(ψ p.2).im) 0) p.2
  let H : I × N → N := fun p => Φ ((p.1 : ℝ) * max (ψ p.2).im 0) (G p)
  have hG : Continuous G := hΦ'.comp (((continuous_subtype_val.comp continuous_fst).mul
    ((him.comp continuous_snd).neg.max continuous_const)).prodMk continuous_snd)
  have hH : Continuous H := hΦ.comp (((continuous_subtype_val.comp continuous_fst).mul
    ((him.comp continuous_snd).max continuous_const)).prodMk hG)
  refine ⟨H, hH, fun x => by simp [H, G, hΦ0, hΦ'0], fun x hx hre hlt => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
  have key : ∀ u : I, 0 ≤ P.height (H (u, x)) ∧ 0 < (ψ (H (u, x))).re ∧
      (ψ (H (u, x))).im = (1 - (u : ℝ)) * (ψ x).im := by
    intro u
    rcases le_total 0 (ψ x).im with hv | hv
    · have hH' : H (u, x) = Φ ((u : ℝ) * (ψ x).im) x := by
        simp [H, G, max_eq_left hv, max_eq_right (neg_nonpos.2 hv), hΦ'0]
      have hu : (u : ℝ) * (ψ x).im ≤ (ψ x).im := mul_le_of_le_one_left hv u.2.2
      obtain ⟨k1, k2, k3, -⟩ := h₁ x hx hre (by linarith [min_le_left e₁ e₂, ha.2]) _
        ⟨mul_nonneg u.2.1 hv, by linarith⟩
      rw [hH']
      exact ⟨k3.elim (fun h => h.symm ▸ hx) fun h => le_trans he₁.le h.2, k2,
        by rw [k1]; ring⟩
    · have hH' : H (u, x) = Φ' ((u : ℝ) * -(ψ x).im) x := by
        simp [H, G, max_eq_right hv, max_eq_left (neg_nonneg.2 hv), hΦ0]
      have hu : (u : ℝ) * -(ψ x).im ≤ -(ψ x).im :=
        mul_le_of_le_one_left (neg_nonneg.2 hv) u.2.2
      obtain ⟨k1, k2, k3, -⟩ := h₂ x hx (by simpa using hre)
        (by simp only [Complex.conj_im]; linarith [min_le_right e₁ e₂, ha.2])
        ((u : ℝ) * -(ψ x).im)
        ⟨mul_nonneg u.2.1 (neg_nonneg.2 hv), by simp only [Complex.conj_im]; linarith⟩
      simp only [Complex.conj_im, Complex.conj_re] at k1 k2
      rw [hH']
      exact ⟨k3.elim (fun h => h.symm ▸ hx) fun h => le_trans he₂.le h.2, k2, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := key 1
  exact ⟨key, hψ.eq_one_of_im_eq_zero k1 (by simpa using k3) k2.le⟩

/-- **The components of a tube.**  Every component of a thin tube meets the sheet in exactly one
component of it. -/
theorem eventually_connectedComponentIn_sheetTube (hψ : P.IsSheet ψ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∀ x ∈ sheetTube P.height ψ e,
        (connectedComponentIn (sheetTube P.height ψ e) x ∩ P.sheet ψ).Nonempty) ∧
      ∀ x ∈ P.sheet ψ, connectedComponentIn (sheetTube P.height ψ e) x ∩ P.sheet ψ =
        connectedComponentIn (P.sheet ψ) x := by
  obtain ⟨e₀, he₀, hr⟩ := exists_retraction hψ
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < 1 / 4 by norm_num)
    (div_pos he₀ Real.two_pi_pos))] with e he
  have he4 : e < 1 / 4 := he.2.trans_le (min_le_left _ _)
  have hsin : 0 < Real.sin (2 * Real.pi * e) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [he.1, Real.pi_pos]) (by nlinarith [he4, Real.pi_pos])
  obtain ⟨H, hH, hH0, hT⟩ := hr (Real.sin (2 * Real.pi * e)) ⟨hsin, by
    have h1 := (lt_div_iff₀ Real.two_pi_pos).1 (he.2.trans_le (min_le_right _ _))
    linarith [Real.sin_le (show 0 ≤ 2 * Real.pi * e by nlinarith [he.1, Real.pi_pos])]⟩
  set T := sheetTube P.height ψ e
  have hmem : ∀ x, x ∈ T ↔ 0 ≤ P.height x ∧ 0 < (ψ x).re ∧
      |(ψ x).im| < Real.sin (2 * Real.pi * e) := fun x =>
    ⟨fun hx => (mem_sheetTube_iff (hψ.norm_eq_one x hx.1) he.1 he4).1 hx,
      fun hx => (mem_sheetTube_iff (hψ.norm_eq_one x hx.1) he.1 he4).2 hx⟩
  have hsT : P.sheet ψ ⊆ T := fun x hx =>
    (hmem x).2 ⟨hx.1, by simp [hx.2], by simpa [hx.2] using hsin⟩
  have hline : ∀ x ∈ T, ∀ u, H (u, x) ∈ T := fun x hx u => by
    obtain ⟨h1, h2, h3⟩ := (hmem x).1 hx
    obtain ⟨k1, k2, k3⟩ := (hT x h1 h2 h3).1 u
    refine (hmem _).2 ⟨k1, k2, lt_of_le_of_lt ?_ h3⟩
    rw [k3, abs_mul, abs_of_nonneg (by linarith [u.2.2] : (0 : ℝ) ≤ 1 - (u : ℝ))]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])
  have hend : ∀ x ∈ T, H (1, x) ∈ P.sheet ψ := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (hmem x).1 hx
    exact ⟨((hT x h1 h2 h3).1 1).1, (hT x h1 h2 h3).2⟩
  have horbit : ∀ (x : N) (S : Set N), (∀ u, H (u, x) ∈ S) →
      H (1, x) ∈ connectedComponentIn S x := fun x S hS =>
    (isPreconnected_range (hH.comp (continuous_id.prodMk continuous_const))
      |>.subset_connectedComponentIn ⟨0, hH0 x⟩ (range_subset_iff.2 hS)) (mem_range_self 1)
  refine ⟨fun x hx => ⟨H (1, x), horbit x T (hline x hx), hend x hx⟩, fun x hx => ?_⟩
  refine subset_antisymm (fun y hy => ?_) (subset_inter
    (connectedComponentIn_mono x hsT) (connectedComponentIn_subset _ _))
  have hsheet : ∀ z ∈ P.sheet ψ, H (1, z) ∈ connectedComponentIn (P.sheet ψ) z := fun z hz =>
    horbit z _ fun u => by
      obtain ⟨k1, k2, k3⟩ := (hT z hz.1 (by simp [hz.2]) (by simpa [hz.2] using hsin)).1 u
      exact ⟨k1, hψ.eq_one_of_im_eq_zero k1 (by rw [k3, hz.2]; simp) k2.le⟩
  have hone : H (1, y) ∈ connectedComponentIn (P.sheet ψ) (H (1, x)) :=
    ((isPreconnected_connectedComponentIn.image (fun z => H (1, z))
      (hH.comp (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn (hsT hx)))
        (F := P.sheet ψ)
        (image_subset_iff.2 fun z hz => hend z (connectedComponentIn_subset _ _ hz)))
      (mem_image_of_mem _ hy.1)
  rw [connectedComponentIn_eq (hsheet x hx), connectedComponentIn_eq hone,
    ← connectedComponentIn_eq (hsheet y hy.2)]
  exact mem_connectedComponentIn hy.2

/-- **The good part on the sheet.**  The sheet meets the good part of a thin tube in its good
components. -/
theorem eventually_sheet_inter_goodTube (hψ : P.IsSheet ψ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), P.sheet ψ ∩ goodTube P ψ e = goodSheet P ψ := by
  filter_upwards [eventually_connectedComponentIn_sheetTube hψ] with e he
  have hrim : P.rim ψ ⊆ P.sheet ψ := fun y hy => ⟨hy.1.ge, hy.2⟩
  ext x
  refine ⟨fun ⟨hx, _, hg⟩ => ⟨hx, ?_⟩, fun ⟨hx, hg⟩ => ⟨hx, ?_⟩⟩
  · obtain ⟨⟨y, hy, hy0, hyc⟩, z, hz, hz0, hzc⟩ := hg
    rw [← he.2 x hx]
    exact ⟨⟨y, ⟨hyc, hrim hy⟩, hy.1, hy0⟩, z, ⟨hzc, hrim hz⟩, hz.1, hz0⟩
  · rw [← he.2 x hx] at hg
    obtain ⟨⟨y, ⟨hyc, hys⟩, hy, hy0⟩, z, ⟨hzc, hzs⟩, hz, hz0⟩ := hg
    exact ⟨connectedComponentIn_nonempty_iff.1 ⟨y, hyc⟩, ⟨y, ⟨hy, hys.2⟩, hy0, hyc⟩,
      z, ⟨hz, hzs.2⟩, hz0, hzc⟩

omit [SigmaCompactSpace N] in
/-- The cocycle bases of the good part of a sheet in the form of the good tube. -/
theorem eventually_exists_isCocycleBasis_goodTube [CompactSpace N]
    (o : Manifold.Orientation (𝓡 3) N) (hψ : P.IsSheet ψ) (hm : P.MeetsEdge ψ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (n : ℕ) (u v : Fin n → N) (E : ∀ i, Path (u i) (v i)),
        IsCocycleBasis (openSheet P ψ ∩ goodTube P ψ e)
          (openSheet P ψ ∩ goodTube P ψ e ∩ sideGerm P.height P.sign η) E := by
  filter_upwards [eventually_sheet_inter_goodTube hψ] with e he
  have heq : openSheet P ψ ∩ goodTube P ψ e = openSheet P ψ ∩ goodSheet P ψ := by
    rw [← he, ← inter_assoc, inter_eq_left.2
      (show openSheet P ψ ⊆ P.sheet ψ from fun x hx => ⟨hx.1.le, hx.2⟩)]
  filter_upwards [eventually_exists_isCocycleBasis_goodSheet o hψ hm] with η hη
  rwa [heq, inter_right_comm]

end FarFloer.FibredDetection
