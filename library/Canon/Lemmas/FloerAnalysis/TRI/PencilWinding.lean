/-
The winding of the pencil form along a disc is the multiplicity at the point of the pencil.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DivisorPencil
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity

/-!
# Multiplicities from the pencil

Along a disc in the symmetric product let `G` be a section of the lines at `p`.  Where the disc
crosses the divisor of `pencilPoint p κ` transversally, `pencilEval κ (G z)` has a zero with a
derivative of the sign of the crossing, and it has no other zero.

## Main result

* `FloerAnalysis.hasWinding_pencilEval`: its winding is the multiplicity.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk Complex Metric Set Filter
open scoped Topology Manifold ContDiff

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- On the line of a tuple the form of `κ` is a multiple of the product over the entries. -/
theorem pencilEval_smul_coordVec (p : S) (κ a : ℂ) (P : Fin d → S) :
    pencilEval κ (a • coordVec p P) = a * ∏ k, pencilForm p κ (P k) :=
  pencilEval_smul_tupleVec κ a _

variable [T2Space S] [IsManifold 𝓘(ℂ) ω S] {X : Type*} [TopologicalSpace X]
  {q : (Fin d → S) → X} {p : S} {κ : ℂ}

open Classical in
/-- At a transverse crossing of the divisor of the point of `κ`, the form is differentiable with
a derivative of the sign of the crossing. -/
theorem exists_hasFDerivAt_pencilEval (hq : Topology.IsQuotientMap q)
    (hfib : ∀ P P' : Fin d → S, q P = q P' ↔ ∃ σ : Equiv.Perm (Fin d), P' = P ∘ σ)
    {u : C(closedBall (0 : ℂ) 1, X)} {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, q P = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec p P)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {ε : ℤ}
    (h : IsTransverseCrossing q (pencilPoint p κ) u z₀ ε) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => pencilEval κ (G z)) L z₀ ∧
      (ε = 1 ∨ ε = -1) ∧ 0 < ε * L.det := by
  set w := pencilPoint p κ with hw
  obtain ⟨huniq, r, L, hr0, hrc, hev, hL, hε, hdet⟩ := h
  obtain ⟨P₀, hP₀⟩ := hq.surjective (diskExtension u z₀)
  obtain ⟨k₀, hk₀, hk₀u⟩ := huniq P₀ hP₀
  -- local vectors of the entries, the standard one at `k₀`
  choose U Lv hU hmem hc hLv hLp using fun k => exists_pointPair_local p (P₀ k)
  have hv : ∀ k, ∃ (V : Set S) (l : S → ℂ × ℂ), IsOpen V ∧ P₀ k ∈ V ∧ ContinuousOn l V ∧
      (∀ y ∈ V, ∃ a : ℂ, a ≠ 0 ∧ pointPair p y = a • l y ∧ l y ≠ 0) ∧
      (k = k₀ → l = pointPair p) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      exact ⟨_, pointPair p, (chartAt ℂ p).open_source, hk₀ ▸ pencilPoint_mem_source p κ,
        continuousOn_pointPair p,
        fun y _ => ⟨1, one_ne_zero, (one_smul _ _).symm, pointPair_ne_zero p y⟩, fun _ => rfl⟩
    · refine ⟨U k, Lv k, hU k, hmem k, hc k, fun y hy => ?_, fun h => absurd h hk⟩
      obtain ⟨a, ha, hay⟩ := (hLv k y hy).2
      exact ⟨a, ha, hay, (hLv k y hy).1⟩
  choose V l hV hmV hlc hla hlk using hv
  set N : Set (Fin d → S) := univ.pi V with hN
  have hNo : IsOpen N := isOpen_set_pi finite_univ fun k _ => hV k
  have hP₀N : P₀ ∈ N := fun k _ => hmV k
  set tv : (Fin d → S) → Fin (d + 1) → ℂ := fun P => tupleVec fun k => l k (P k) with htv
  have htne : ∀ P ∈ N, tv P ≠ 0 := fun P hP => tupleVec_ne_zero fun k =>
    (hla k (P k) (hP k trivial)).choose_spec.2.2
  set Φ : (Fin d → S) × ℂ → ℂ := fun a =>
    pairing (tv a.1) (G a.2) / pairing (tv a.1) (tv a.1) *
      ∏ k ∈ Finset.univ.erase k₀, ((l k (a.1 k)).1 - κ * (l k (a.1 k)).2) with hΦ
  have hsect : ∀ P ∈ N, ∀ z ∈ closedBall (0 : ℂ) 1, q P = diskExtension u z →
      pencilEval κ (G z) = pencilForm p κ (P k₀) * Φ (P, z) ∧
        pairing (tv P) (G z) ≠ 0 := by
    intro P hP z hz hPz
    obtain ⟨a, ha, hGa⟩ := hGl z hz P hPz
    choose b hb hbl _ using fun k => hla k (P k) (hP k trivial)
    set c := ∏ k, b k with hcdef
    have hcv : coordVec p P = c • tv P := by
      rw [coordVec, htv, hcdef, ← tupleVec_smul]
      exact congrArg tupleVec (funext hbl)
    have hGt : G z = (a * c) • tv P := by rw [hGa, hcv, smul_smul]
    have hself := pairing_self_ne_zero (htne P hP)
    have hpg : pairing (tv P) (G z) = a * c * pairing (tv P) (tv P) := by
      rw [hGt]
      simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hc0 : a * c ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.2 fun k _ => hb k)
    refine ⟨?_, by rw [hpg]; exact mul_ne_zero hc0 hself⟩
    simp only [hΦ]
    rw [hpg, mul_div_assoc, div_self hself, mul_one, hGt, htv, pencilEval_smul_tupleVec,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hlk k₀ rfl]
    simp only [pencilForm]
    ring
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)
  have hΦc : ContinuousAt Φ (P₀, z₀) := by
    refine ContinuousOn.continuousAt ?_
      ((hNo.prod isOpen_ball).mem_nhds ⟨hP₀N, mem_ball_zero_iff.2 hz₀⟩ :
        N ×ˢ ball (0 : ℂ) 1 ∈ 𝓝 (P₀, z₀))
    have hG' : ContinuousOn (fun a : (Fin d → S) × ℂ => G a.2) (N ×ˢ ball (0 : ℂ) 1) :=
      hG.comp continuous_snd.continuousOn fun a ha => ball_subset_closedBall ha.2
    have hk : ∀ k, ContinuousOn (fun a : (Fin d → S) × ℂ => l k (a.1 k))
        (N ×ˢ ball (0 : ℂ) 1) := fun k =>
      (hlc k).comp ((continuous_apply k).comp continuous_fst).continuousOn
        fun a ha => ha.1 k trivial
    have htvc : ∀ i, ContinuousOn (fun a : (Fin d → S) × ℂ => tv a.1 i)
        (N ×ˢ ball (0 : ℂ) 1) := fun i =>
      ((continuous_apply i).comp continuous_tupleVec).comp_continuousOn (continuousOn_pi.2 hk)
    refine ((ContinuousOn.div ?_ ?_ fun a ha => pairing_self_ne_zero (htne a.1 ha.1))).mul ?_
    · exact continuousOn_finsetSum _ fun i _ => (continuous_conj.comp_continuousOn (htvc i)).mul
        ((continuous_apply i).comp_continuousOn hG')
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (htvc i)).mul (htvc i)
    · exact continuousOn_finsetProd _ fun k _ =>
        (continuous_fst.comp_continuousOn (hk k)).sub
          (continuousOn_const.mul (continuous_snd.comp_continuousOn (hk k)))
  set c := Φ (P₀, z₀) with hcdef
  have hc : c ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ (pairing_self_ne_zero (htne P₀ hP₀N)))
      (Finset.prod_ne_zero_iff.2 fun k hk h => ?_)
    · exact (hsect P₀ hP₀N z₀ (mem_closedBall_zero_iff.2 hz₀.le) hP₀).2
    · obtain ⟨b, -, hbl, -⟩ := hla k (P₀ k) (hmV k)
      refine Finset.ne_of_mem_erase hk (hk₀u k ((pencilForm_eq_zero_iff p κ).1 ?_))
      rw [pencilForm, hbl, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      linear_combination b * h
  -- neighbourhoods that separate `w` from the other points of `P₀`
  have hsep : ∀ k, ∃ (A B : Set S), IsOpen A ∧ IsOpen B ∧ w ∈ A ∧ P₀ k ∈ B ∧
      (k ≠ k₀ → Disjoint A B) := fun k => by
    by_cases hk : k = k₀
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, trivial, fun h => absurd hk h⟩
    · obtain ⟨A, B, hA, hB, hwA, hPB, hAB⟩ :=
        t2_separation fun e : w = P₀ k => hk (hk₀u k e.symm)
      exact ⟨A, B, hA, hB, hwA, hPB, fun _ => hAB⟩
  choose A B hA hB hwA hPB hAB using hsep
  have hW : ⋂ k, A k ∈ 𝓝 w := Filter.iInter_mem.2 fun k => (hA k).mem_nhds (hwA k)
  have hN₀ : univ.pi B ∈ 𝓝 P₀ :=
    (isOpen_set_pi finite_univ fun k _ => hB k).mem_nhds fun k _ => hPB k
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset hball ball_subset_closedBall)
  have hopen := MultiplicityUnique.isOpenMap_of_fibres hq hfib
  have hnear : ∀ e > 0, ∀ᶠ z in 𝓝 z₀, ∃ P ∈ N, z ∈ closedBall (0 : ℂ) 1 ∧
      q P = diskExtension u z ∧ r z = P k₀ ∧ ‖Φ (P, z) - c‖ < e := by
    intro e he
    have hΦe : {a | ‖Φ a - c‖ < e} ∈ 𝓝 (P₀, z₀) := by
      have := Metric.continuousAt_iff'.1 hΦc e he
      simp only [dist_eq_norm] at this
      exact this
    rw [nhds_prod_eq, mem_prod_iff] at hΦe
    obtain ⟨N₁, hN₁, Z₁, hZ₁, hsub⟩ := hΦe
    have himg : q '' (N ∩ univ.pi B ∩ N₁) ∈ 𝓝 (diskExtension u z₀) := by
      rw [← hP₀]
      exact hopen.image_mem_nhds (inter_mem (inter_mem (hNo.mem_nhds hP₀N) hN₀) hN₁)
    have hrW : ∀ᶠ z in 𝓝 z₀, r z ∈ ⋂ k, A k := hrc (by rwa [hr0])
    filter_upwards [hcu himg, hev, hrW, hZ₁, hball] with z hz1 hz2 hrz hz3 hzb
    obtain ⟨P, ⟨⟨hPN, hPB'⟩, hP1⟩, hqP⟩ := hz1
    obtain ⟨P', hqP', k, hk⟩ := hz2
    refine ⟨P, hPN, ball_subset_closedBall hzb, hqP, ?_, hsub (mk_mem_prod hP1 hz3)⟩
    obtain ⟨σ, rfl⟩ := (hfib P P').1 (hqP.trans hqP'.symm)
    by_contra hne
    have hσk : σ k ≠ k₀ := fun h => hne (by rw [← hk, Function.comp_apply, h])
    exact Set.disjoint_left.1 (hAB (σ k) hσk) (mem_iInter.1 hrz (σ k))
      (by rw [show r z = P (σ k) from hk.symm]; exact hPB' (σ k) trivial)
  set g : ℂ → ℂ := fun z => pencilEval κ (G z) with hgdef
  set v : ℂ → ℂ := fun z => pencilForm p κ (r z) with hvdef
  set hfun : ℂ → ℂ := fun z => if r z = w then c else g z / v z with hhdef
  have hvw : ∀ z, v z = 0 ↔ r z = w := fun z => pencilForm_eq_zero_iff p κ
  have hgeq : ∀ᶠ z in 𝓝 z₀, g z = v z * hfun z := by
    filter_upwards [hnear 1 one_pos] with z hz
    obtain ⟨P, hP, hzb, hqP, hrz, -⟩ := hz
    by_cases hzw : r z = w
    · simp only [hgdef, (hsect P hP z hzb hqP).1, ← hrz]
      rw [show pencilForm p κ (r z) = 0 from (hvw z).2 hzw]
      simp [(hvw z).2 hzw]
    · simp only [hhdef, if_neg hzw]
      rw [mul_div_cancel₀ _ fun h => hzw ((hvw z).1 h)]
  have hhc : ContinuousAt hfun z₀ := by
    rw [Metric.continuousAt_iff]
    intro e he
    rw [← Metric.eventually_nhds_iff]
    filter_upwards [hnear e he] with z hz
    obtain ⟨P, hP, hzb, hqP, hrz, hlt⟩ := hz
    rw [show hfun z₀ = c by simp [hhdef, hr0], dist_eq_norm]
    by_cases hzw : r z = w
    · simpa [hhdef, hzw] using he
    · have hne : pencilForm p κ (P k₀) ≠ 0 := fun h =>
        hzw ((hvw z).1 (by simpa only [hvdef, hrz] using h))
      have : hfun z = Φ (P, z) := by
        simp only [hhdef, if_neg hzw, hgdef, hvdef, (hsect P hP z hzb hqP).1, hrz]
        rw [mul_div_cancel_left₀ _ hne]
      rw [this]
      exact hlt
  -- the form along the entry near the point
  obtain ⟨H, hH, hHd⟩ := exists_hasFDerivAt_pencilForm p κ
  rw [← hw, ← hr0] at hHd
  have hL' : HasFDerivAt (fun z => chartAt ℂ (r z₀) (r z)) L z₀ := by rwa [hr0]
  have hvd : HasFDerivAt v (H.comp L) z₀ := by
    refine (HasFDerivAt.comp z₀ hHd hL').congr_of_eventuallyEq ?_
    have hsrc : ∀ᶠ z in 𝓝 z₀, r z ∈ (chartAt ℂ (r z₀)).source :=
      hrc ((chartAt ℂ (r z₀)).open_source.mem_nhds (mem_chart_source ℂ _))
    filter_upwards [hsrc] with z hz
    simp [hvdef, (chartAt ℂ (r z₀)).left_inv hz]
  have hder : HasFDerivAt g (c • H.comp L) z₀ := by
    have := MultiplicityUnique.hasFDerivAt_mul_of_eq_zero hvd ((hvw z₀).2 hr0) hhc
    rw [show hfun z₀ = c by simp [hhdef, hr0]] at this
    exact this.congr_of_eventuallyEq hgeq
  refine ⟨c • H.comp L, hder, hε, ?_⟩
  rw [clm_det_smul, clm_det_comp]
  have : (ε : ℝ) * (normSq c * (H.det * L.det)) = normSq c * H.det * (ε * L.det) := by ring
  rw [this]
  exact mul_pos (mul_pos (normSq_pos.2 hc) hH) hdet

/-- Along a disc of multiplicity `n` at the point of `κ`, the form of `κ` on a section of the
lines at `p` winds `n` times. -/
theorem hasWinding_pencilEval (hq : Topology.IsQuotientMap q)
    (hfib : ∀ P P' : Fin d → S, q P = q P' ↔ ∃ σ : Equiv.Perm (Fin d), P' = P ∘ σ)
    {u : C(closedBall (0 : ℂ) 1, X)} {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, q P = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec p P)
    {n : ℤ} (h : HasMultiplicity q (pencilPoint p κ) u n) :
    HasWinding (fun z => pencilEval κ (G z)) n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  refine hasWinding_sum_of_transverse ((continuous_pencilEval κ).comp_continuousOn hG)
    (fun z hz => ?_) fun z₀ hz₀ => ?_
  · rw [← hZ z hz]
    obtain ⟨P, hP⟩ := hq.surjective (diskExtension u z)
    obtain ⟨a, ha, hGa⟩ := hGl z hz P hP
    change pencilEval κ (G z) = 0 ↔ _
    rw [hGa, pencilEval_smul_coordVec, mul_eq_zero, or_iff_right ha, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, pencilForm_eq_zero_iff]
    refine ⟨fun hk => ⟨P, hP, hk⟩, ?_⟩
    rintro ⟨P', hP', k, hk⟩
    obtain ⟨σ, rfl⟩ := (hfib P P').1 (hP.trans hP'.symm)
    exact ⟨σ k, hk⟩
  · obtain ⟨h1, hcross⟩ := hcr z₀ hz₀
    exact ⟨h1, exists_hasFDerivAt_pencilEval hq hfib hG hGl h1 hcross⟩

end FloerAnalysis
