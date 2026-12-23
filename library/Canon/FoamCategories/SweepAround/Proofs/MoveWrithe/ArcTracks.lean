/-
The tracks of the extended arcs along a family over a disc.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.OuterPoints
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Params
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Track
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Tracks of extended arcs

The two outer ends of a lifted extended arc rest on the family, so their parameters bound a track.
At the end this track runs along the extended arc of the second diagram that begins with the same
segment: both leave the resting first end along the resting short piece, and neither can pass the
far end of the other, which rests outside the disc.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.IsDiscFamily.exists_isArcTrack`: the track.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold Real
open FloerLinks.MovePlacement (EdgeChain)
open FloerLinks.SameLink (point point_one)

namespace FloerLinks.OnePigment.MoveWrithe

set_option maxSynthPendingDepth 3

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m n : ℕ} {ε : ℝ}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Lifted segments depend only on the points of the link. -/
theorem IsSegmentLift.of_carrier_eq {D : DrawnDiagram} {n n' : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsSegmentLift D L h γ) (he : L'.carrier = L.carrier) : IsSegmentLift D L' h γ where
  continuousOn := hg.continuousOn
  mem e s hs := he.symm ▸ hg.mem e s hs
  proj := hg.proj
  join := hg.join
  cover x hx := hg.cover x (he ▸ hx)
  over := hg.over

/-- A resting point has a continuous parameter with a given first value. -/
theorem exists_param_of_start (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2)
    {R : EuclideanSpace ℝ (Fin 3)} (hR : ∀ t ∈ Icc (0 : ℝ) 1, R ∈ (Φ t).carrier) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {i : Fin n} {x : ℝ} (hx : Φ t₀ i x = R) :
    ∃ ρ, ContinuousOn ρ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Φ t i (ρ t) = R) ∧ ρ t₀ = x := by
  obtain ⟨j, ρ, hρ, h⟩ := exists_param hΦ continuousOn_const hR
  obtain ⟨rfl, k, hk⟩ := (Φ t₀).injective (hx.trans (h t₀ ht₀).symm)
  refine ⟨fun t => ρ t + k * (2 * π), hρ.add continuousOn_const, fun t ht => ?_, by
    show ρ t₀ + k * (2 * π) = x; linarith⟩
  exact (((Φ t).periodic i).int_mul k (ρ t)).trans (h t ht)

/-- The parameter of a path in a link, with a given first value. -/
theorem exists_pathParam
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContinuousOn c (Icc 0 1))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ L.carrier) (hinj : InjOn c (Icc 0 1))
    {i : Fin n} {x : ℝ} (hx : L i x = c 0) :
    ∃ φ, ContinuousOn φ (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, L i (φ u) = c u) ∧ φ 0 = x ∧
      (StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) ∧ |φ 1 - φ 0| < 2 * π := by
  have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
  obtain ⟨j, ρ, hρ, h⟩ := exists_param (Φ := fun _ => L)
    (fun l => (L.contMDiff l).continuous.comp continuous_snd) hc hmem
  obtain ⟨rfl, k, hk⟩ := L.injective (hx.trans (h 0 h00).symm)
  set φ := fun u => ρ u + k * (2 * π) with hφdef
  have hφ : ContinuousOn φ (Icc 0 1) := hρ.add continuousOn_const
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, L i (φ u) = c u := fun u hu =>
    ((L.periodic i).int_mul k (ρ u)).trans (h u hu)
  have hφinj : InjOn φ (Icc 0 1) := fun u hu v hv e =>
    hinj hu hv (by rw [← hval u hu, ← hval v hv, e])
  refine ⟨φ, hφ, hval, by show ρ 0 + k * (2 * π) = x; linarith,
    hφ.strictMonoOn_of_injOn_Icc' zero_le_one hφinj, ?_⟩
  -- less than one period
  by_contra hlong
  obtain ⟨y, hy, hne, hyl⟩ : ∃ y ∈ uIcc (φ 0) (φ 1), y ≠ φ 0 ∧ L i y = L i (φ 0) := by
    rcases le_abs.1 (not_lt.1 hlong) with h' | h'
    · exact ⟨φ 0 + 2 * π, mem_uIcc.2 (.inl ⟨by linarith [Real.pi_pos], by linarith⟩),
        by linarith [Real.pi_pos], L.periodic i (φ 0)⟩
    · exact ⟨φ 0 - 2 * π, mem_uIcc.2 (.inr ⟨by linarith, by linarith [Real.pi_pos]⟩),
        by linarith [Real.pi_pos], (L.periodic i).sub_eq (φ 0)⟩
  obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) hy
  rw [uIcc_of_le zero_le_one] at hu
  exact hne (congrArg φ (hinj hu h00 (by rw [← hval u hu, hyl, hval 0 h00])))

/-- A path between the parameters of the ends is a change of parameters of the track. -/
theorem runsTrack_of_param {c : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {α β : ℝ → ℝ} {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hval : ∀ u ∈ Icc (0 : ℝ) 1, Φ t i (φ u) = c u)
    (hmono : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (h₀ : φ 0 = α t)
    (h₁ : φ 1 = β t) (hne : α t ≠ β t) : RunsTrack Φ i α β t c := by
  have hd : β t - α t ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨fun u => (φ u - α t) / (β t - α t), (hφ.sub continuousOn_const).div_const _,
    fun u hu => ?_, by simp [h₀], by simp only [h₁]; exact div_self hd, fun u hu => ?_⟩
  · have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
    have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
    rcases hmono with hm | hm
    · have a := hm.monotoneOn h00 hu hu.1
      have b := hm.monotoneOn hu h11 hu.2
      have hp : 0 < β t - α t := h₁ ▸ h₀ ▸ sub_pos.2 (hm h00 h11 one_pos)
      rw [h₀] at a
      rw [h₁] at b
      exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩
    · have a := hm.antitoneOn h00 hu hu.1
      have b := hm.antitoneOn hu h11 hu.2
      have hp : β t - α t < 0 := h₁ ▸ h₀ ▸ sub_neg.2 (hm h00 h11 one_pos)
      rw [h₀] at a
      rw [h₁] at b
      exact ⟨div_nonneg_of_nonpos (by linarith) hp.le,
        (div_le_one_of_neg hp).2 (by linarith)⟩
  · rw [trackPoint, div_mul_cancel₀ _ hd, add_sub_cancel, hval u hu]

/-- A value strictly between the ends is taken inside. -/
theorem exists_mem_Ioo_of_between {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {y : ℝ}
    (h : φ 0 < y ∧ y < φ 1 ∨ φ 1 < y ∧ y < φ 0) : ∃ u ∈ Ioo (0 : ℝ) 1, φ u = y := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  exacts [intermediate_value_Ioo zero_le_one hφ ⟨a, b⟩,
    intermediate_value_Ioo' zero_le_one hφ ⟨a, b⟩]

set_option maxHeartbeats 1000000 in
/-- **The track of an extended arc.**  Its far end is that of the extended arc of the second
diagram with the same first segment, and those two arcs are joined by it. -/
theorem IsDiscFamily.exists_isArcTrack (hfam : IsDiscFamily X Y U Φ)
    (hA : AgreeOutside X.diagram Y.diagram U m)
    {γ : Fin X.diagram.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : Fin Y.diagram.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsSegmentLift X.diagram X.link X.chart γ)
    (hg' : IsSegmentLift Y.diagram Y.link Y.chart γ') (hcut : IsCut X.diagram ε)
    (hcut' : IsCut Y.diagram ε) {C : EdgeChain X.diagram} {C' : EdgeChain Y.diagram}
    (hC : IsExtendedArc X.diagram U ε C) (hC' : IsExtendedArc Y.diagram U ε C')
    (htail : Y.diagram.tail (C'.edge 0) = X.diagram.tail (C.edge 0))
    (hhead : Y.diagram.head (C'.edge 0) = X.diagram.head (C.edge 0)) :
    IsArcTrack Φ γ γ' C C' ∧
      Y.diagram.tail (C'.edge (C'.length - 1)) = X.diagram.tail (C.edge (C.length - 1)) := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -, -⟩ := id hA
  obtain ⟨hε₀, hε₁, -⟩ := id hcut
  have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
  have hεc : ε ∈ Ioc 0 ε ∨ ε ∈ Ico (1 - ε) 1 := .inl ⟨hε₀, le_rfl⟩
  -- the first piece is one on both sides
  have hstub : ∀ s ∈ Ico (1 - ε) 1, point X.diagram (C.edge 0) s ∉ U ∧
      γ' (C'.edge 0) s = γ (C.edge 0) s := by
    intro s hs
    have hout : point X.diagram (C.edge 0) s ∉ U :=
      point_notMem hU hfit hC.start_out ⟨zero_le_one, le_rfl⟩ ⟨by linarith [hs.1], hs.2.le⟩
        hs.2.ne (by rw [point_one]; exact hC.head_start_mem)
    refine ⟨hout, segmentLift_eq_of_agree hg hg' hcut hfam.chart_eq (fun x hx => ?_) htail hhead
      (.inr hs) hout⟩
    rw [← hfam.stop]
    exact hfam.rest 1 h11 x hx
  obtain ⟨hP₀, hQ₀, hPout, hQout⟩ := hC.end_facts hg hcut hU hfit
  obtain ⟨hP₁, hQ₁, -, hQout'⟩ := hC'.end_facts hg' hcut' hU hfit'
  set c := chainLift γ C
  set c' := chainLift γ' C'
  have hPc : (1 - ε) ∈ Ioc 0 ε ∨ (1 - ε) ∈ Ico (1 - ε) 1 := .inr ⟨le_rfl, by linarith⟩
  have hstart : c' 0 = c 0 := by rw [hP₁, hP₀, (hstub _ ⟨le_rfl, by linarith⟩).2]
  -- the far ends on both diagrams
  obtain ⟨f, hf, hft, hfh⟩ := exists_outer_eq hA hC.stop_out
  obtain ⟨f', hf', hft', hfh'⟩ := exists_outer_eq hA.symm hC'.stop_out
  have hQeq : γ' f ε = c 1 := by
    rw [hQ₀]
    refine segmentLift_eq_of_agree hg hg' hcut hfam.chart_eq (fun x hx => ?_) hft hfh hεc hQout
    rw [← hfam.stop]
    exact hfam.rest 1 h11 x hx
  have hfout : point Y.diagram f ε ∉ U := by rwa [point, hft, hfh]
  have hf'out : point X.diagram f' ε ∉ U := by rwa [point, hft', hfh']
  have hQ'eq : c' 1 = γ f' ε := by
    rw [hQ₁]
    refine segmentLift_eq_of_agree hg hg' hcut hfam.chart_eq (fun x hx => ?_) hft'.symm hfh'.symm
      hεc hf'out
    rw [← hfam.stop]
    exact hfam.rest 1 h11 x hx
  -- what rests
  set sR := 1 - ε / 2
  have hsR : sR ∈ Ico (1 - ε) 1 := ⟨by simp only [sR]; linarith, by simp only [sR]; linarith⟩
  set R := γ (C.edge 0) sR
  have rP : ∀ t ∈ Icc (0 : ℝ) 1, c 0 ∈ (Φ t).carrier ∧
      ∀ x ∈ (Φ t).carrier, planeProj x = planeProj (c 0) → x = c 0 := by
    rw [hP₀]; exact hfam.stays hg hcut hPc hPout
  have rQ : ∀ t ∈ Icc (0 : ℝ) 1, c 1 ∈ (Φ t).carrier ∧
      ∀ x ∈ (Φ t).carrier, planeProj x = planeProj (c 1) → x = c 1 := by
    rw [hQ₀]; exact hfam.stays hg hcut hεc hQout
  have rQ' : ∀ t ∈ Icc (0 : ℝ) 1, c' 1 ∈ (Φ t).carrier := fun t ht => by
    rw [hQ'eq]; exact (hfam.stays hg hcut hεc hf'out t ht).1
  have rR : ∀ t ∈ Icc (0 : ℝ) 1, R ∈ (Φ t).carrier := fun t ht =>
    (hfam.stays hg hcut (.inr hsR) (hstub _ hsR).1 t ht).1
  -- the two lifted arcs
  have hg0 : IsSegmentLift X.diagram (Φ 0) X.chart γ := hg.of_carrier_eq hfam.start
  have hg1 : IsSegmentLift Y.diagram (Φ 1) Y.chart γ' := hg'.of_carrier_eq hfam.stop
  obtain ⟨i, x₀, hx₀⟩ := mem_iUnion.1 (hg0.chainLift_mem C h00)
  obtain ⟨φ, hφ, hval, hφ₀, hmono, hshort⟩ :=
    exists_pathParam (c := c) (hg0.continuousOn_chainLift C)
    (fun u hu => hg0.chainLift_mem C hu) (hg0.injOn_chainLift hC hcut hU hfit) hx₀
  have hlo := hC.lo_zero
  have hhi := hC.hi_zero
  have hL : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  set uR := C.time 0 sR
  have huR : uR ∈ Ioo (0 : ℝ) 1 := by
    have h3 : (3 : ℝ) ≤ C.length := by exact_mod_cast hC.three_le
    have e : uR = 1 / 2 / C.length := by
      simp only [uR, EdgeChain.time, hlo, hhi, sR]
      rw [show 1 - ε / 2 - (1 - ε) = 1 / 2 * ε by ring, sub_sub_cancel,
        mul_div_cancel_right₀ _ hε₀.ne', Nat.cast_zero, zero_add]
    rw [e]
    exact ⟨by positivity, by rw [div_lt_one hL]; linarith⟩
  have hR : c uR = R := hg.chainLift_time C C.length_pos
    (by rw [hlo, hhi]; exact Ico_subset_Icc_self hsR)
  obtain ⟨α, hα, hαP, hα0⟩ := exists_param_of_start hfam.continuous (fun t ht => (rP t ht).1) h00
    (hval 0 h00)
  obtain ⟨β, hβ, hβQ, hβ0⟩ := exists_param_of_start hfam.continuous (fun t ht => (rQ t ht).1) h00
    (hval 1 h11)
  obtain ⟨ρ, hρ, hρR, hρ0⟩ := exists_param_of_start hfam.continuous rR h00
    (show Φ 0 i (φ uR) = R from (hval uR (Ioo_subset_Icc_self huR)).trans hR)
  have hcinj := hg.injOn_chainLift hC hcut hU hfit
  have hPQ : c 0 ≠ c 1 := fun e => zero_ne_one (hcinj h00 h11 e)
  have hPR : c 0 ≠ R := fun e =>
    huR.1.ne (hcinj h00 (Ioo_subset_Icc_self huR) (e.trans hR.symm))
  have hQR : c 1 ≠ R := fun e =>
    huR.2.ne' (hcinj h11 (Ioo_subset_Icc_self huR) (e.trans hR.symm))
  -- three parameters keep their order and their distances
  have hne₁ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≠ α t := fun t ht e =>
    hPR (by rw [← hαP t ht, ← hρR t ht, e])
  have hne₂ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≠ β t := fun t ht e =>
    hQR (by rw [← hβQ t ht, ← hρR t ht, e])
  have hper : ∀ (t : ℝ) (k : ℤ) x, Φ t i (x + k * (2 * π)) = Φ t i x := fun t k x =>
    ((Φ t).periodic i).int_mul k x
  have hrange : |β 1 - α 1| < 2 * π := by
    have hd : ContinuousOn (fun t => β t - α t) (Icc 0 1) := hβ.sub hα
    have hne : ∀ (k : ℤ), ∀ t ∈ Icc (0 : ℝ) 1, β t - α t ≠ k * (2 * π) := fun k t ht e =>
      hPQ (by rw [← hαP t ht, ← hβQ t ht, show β t = α t + k * (2 * π) by linarith, hper])
    have a := lt_iff_lt_zero_of_ne hd continuousOn_const (fun t ht => hne 1 t ht) h11
    have b := lt_iff_lt_zero_of_ne continuousOn_const hd (fun t ht => (hne (-1) t ht).symm) h11
    push_cast at a b
    rw [← hα0, ← hβ0] at hshort
    rw [abs_lt] at hshort ⊢
    exact ⟨by linarith [b.2 (by linarith [hshort.1])], by linarith [a.2 (by linarith [hshort.2])]⟩
  have hbetween : α 1 < ρ 1 ∧ ρ 1 < β 1 ∨ β 1 < ρ 1 ∧ ρ 1 < α 1 := by
    have a := lt_iff_lt_zero_of_ne hα hρ (fun t ht => (hne₁ t ht).symm) h11
    have b := lt_iff_lt_zero_of_ne hρ hβ hne₂ h11
    have a' := lt_iff_lt_zero_of_ne hρ hα hne₁ h11
    have b' := lt_iff_lt_zero_of_ne hβ hρ (fun t ht => (hne₂ t ht).symm) h11
    rcases hmono with hm | hm
    · exact .inl ⟨a.2 (hα0 ▸ hρ0 ▸ hm h00 (Ioo_subset_Icc_self huR) huR.1),
        b.2 (hρ0 ▸ hβ0 ▸ hm (Ioo_subset_Icc_self huR) h11 huR.2)⟩
    · exact .inr ⟨b'.2 (hρ0 ▸ hβ0 ▸ hm (Ioo_subset_Icc_self huR) h11 huR.2),
        a'.2 (hα0 ▸ hρ0 ▸ hm h00 (Ioo_subset_Icc_self huR) huR.1)⟩
  -- the second arc leaves the first end the same way
  obtain ⟨ψ, hψ, hval', hψ₀, hmono', -⟩ :=
    exists_pathParam (c := c') (hg1.continuousOn_chainLift C')
    (fun u hu => hg1.chainLift_mem C' hu) (hg1.injOn_chainLift hC' hcut' hU hfit')
    (show Φ 1 i (α 1) = c' 0 from (hαP 1 h11).trans hstart.symm)
  have hlo' := hC'.lo_zero
  have hhi' := hC'.hi_zero
  have hL' : (0 : ℝ) < C'.length := Nat.cast_pos.2 C'.length_pos
  set uR' := C'.time 0 sR
  have huR' : uR' ∈ Ioo (0 : ℝ) 1 := by
    have h3 : (3 : ℝ) ≤ C'.length := by exact_mod_cast hC'.three_le
    have e : uR' = 1 / 2 / C'.length := by
      simp only [uR', EdgeChain.time, hlo', hhi', sR]
      rw [show 1 - ε / 2 - (1 - ε) = 1 / 2 * ε by ring, sub_sub_cancel,
        mul_div_cancel_right₀ _ hε₀.ne', Nat.cast_zero, zero_add]
    rw [e]
    exact ⟨by positivity, by rw [div_lt_one hL']; linarith⟩
  have hR' : c' uR' = R := (hg'.chainLift_time C' C'.length_pos
    (by rw [hlo', hhi']; exact Ico_subset_Icc_self hsR)).trans (hstub _ hsR).2
  have hnoQ : ∀ u ∈ Icc (0 : ℝ) uR', c' u ≠ c 1 := by
    intro u hu e
    obtain ⟨j, hj, τ, hτ, -, rfl, he⟩ :=
      hg'.exists_chainLift_eq C' ⟨hu.1, hu.2.trans huR'.2.le⟩
    have hτ₀ := (C'.lo_lt_hi hj).2.1
    have hq : 0 ≤ (τ - C'.lo j) / (C'.hi j - C'.lo j) :=
      div_nonneg (by linarith [hτ.1]) (by linarith)
    have hj0 : j = 0 := by
      by_contra hj0
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj0
      have hhalf : (sR - (1 - ε)) / ε < 1 := by rw [div_lt_one hε₀]; simp only [sR]; linarith
      have h2 := hu.2
      simp only [uR', EdgeChain.time, hlo', hhi', Nat.cast_zero, zero_add] at h2
      rw [div_le_div_iff_of_pos_right hL', show (1 : ℝ) - (1 - ε) = ε by ring] at h2
      linarith
    subst hj0
    rw [hlo', hhi'] at hτ
    rcases hτ.2.eq_or_lt with h1 | h1
    · have h2 := hu.2
      subst h1
      simp only [uR', EdgeChain.time, hlo', hhi', Nat.cast_zero, zero_add] at h2
      rw [div_le_div_iff_of_pos_right hL', div_le_div_iff_of_pos_right (by linarith)] at h2
      linarith [hsR.2]
    · have hτs : τ ∈ Ico (1 - ε) 1 := ⟨hτ.1, h1⟩
      change c' _ = _ at he
      rw [e, (hstub τ hτs).2, ← hg.chainLift_time C C.length_pos
        (show τ ∈ Icc (C.lo 0) (C.hi 0) by rw [hlo, hhi]; exact hτ)] at he
      have hmem := C.time_mem C.length_pos (show τ ∈ Icc (C.lo 0) (C.hi 0) by rwa [hlo, hhi])
      have := hcinj h11 hmem he
      rw [EdgeChain.time, hlo, hhi, eq_div_iff hL.ne', Nat.cast_zero, zero_add, one_mul,
        eq_div_iff (by linarith)] at this
      have h3 : (3 : ℝ) ≤ C.length := by exact_mod_cast hC.three_le
      nlinarith [hτ.2]
  have hψR : ψ uR' = ρ 1 := by
    obtain ⟨-, k, hk⟩ := (Φ 1).injective
      ((hval' uR' (Ioo_subset_Icc_self huR')).trans (hR'.trans (hρR 1 h11).symm))
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [sub_eq_zero] using hk
    exfalso
    obtain ⟨l, hl⟩ := exists_uIcc_of_between hbetween hrange hk0
    rw [show ρ 1 + k * (2 * π) = ψ uR' by linarith, ← hψ₀] at hl
    obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc (hψ.mono (by
      rw [uIcc_of_le huR'.1.le]; exact Icc_subset_Icc le_rfl huR'.2.le)) hl
    rw [uIcc_of_le huR'.1.le] at hu
    exact hnoQ u hu (by
      rw [← hval' u ⟨hu.1, hu.2.trans huR'.2.le⟩, hue, hper, hβQ 1 h11])
  have hside : α 1 < ρ 1 ∧ α 1 < ψ 1 ∨ ρ 1 < α 1 ∧ ψ 1 < α 1 := by
    rw [← hψR, ← hψ₀]
    rcases hmono' with hm | hm
    exacts [.inl ⟨hm h00 (Ioo_subset_Icc_self huR') huR'.1, hm h00 h11 one_pos⟩,
      .inr ⟨hm h00 (Ioo_subset_Icc_self huR') huR'.1, hm h00 h11 one_pos⟩]
  -- neither passes the far end of the other
  have htime₁ : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → c u = c' 1 →
      f' = C.edge (C.length - 1) ∧ u = 1 := by
    intro u hu e
    have hp : planeProj (c u) = X.chart (point X.diagram f' ε) := by
      rw [e, hQ'eq, hg.proj f' ε ⟨hε₀.le, by linarith⟩]
    rcases hC.time_eq_of_proj hg hcut hU hεc hf'out hu hp with ⟨-, hb, -⟩ | ⟨he, -, ht⟩
    · linarith [hb.1]
    · refine ⟨he, ht.trans ?_⟩
      rw [EdgeChain.time, hC.lo_last, hC.hi_last, sub_zero, div_self hε₀.ne',
        Nat.cast_sub C.length_pos, Nat.cast_one, sub_add_cancel,
        div_self (Nat.cast_ne_zero.2 C.length_pos.ne')]
  have htime₂ : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → c' u = c 1 → u = 1 := by
    intro u hu e
    have hp : planeProj (c' u) = Y.chart (point Y.diagram f ε) := by
      rw [e, ← hQeq, hg'.proj f ε ⟨hε₀.le, by linarith⟩]
    rcases hC'.time_eq_of_proj hg' hcut' hU hεc hfout hu hp with ⟨-, hb, -⟩ | ⟨-, -, ht⟩
    · linarith [hb.1]
    · rw [ht, EdgeChain.time, hC'.lo_last, hC'.hi_last, sub_zero, div_self hε₀.ne',
        Nat.cast_sub C'.length_pos, Nat.cast_one, sub_add_cancel,
        div_self (Nat.cast_ne_zero.2 C'.length_pos.ne')]
  obtain ⟨κ, hκ, hκQ, hκ1⟩ := exists_param_of_start hfam.continuous rQ' h11 (hval' 1 h11)
  have hend : ψ 1 = β 1 := by
    by_contra hne
    by_cases hin : α 1 < ψ 1 ∧ ψ 1 < β 1 ∨ β 1 < ψ 1 ∧ ψ 1 < α 1
    · rw [← hκ1] at hin
      have hin₀ : φ 0 < κ 0 ∧ κ 0 < φ 1 ∨ φ 1 < κ 0 ∧ κ 0 < φ 0 := by
        have na : ∀ t ∈ Icc (0 : ℝ) 1, κ t ≠ α t := fun t ht e => by
          have h := hκQ t ht
          rw [e, hαP t ht, ← hstart] at h
          exact zero_ne_one (hg1.injOn_chainLift hC' hcut' hU hfit' h00 h11 h)
        have nb : ∀ t ∈ Icc (0 : ℝ) 1, κ t ≠ β t := fun t ht e => by
          have h := hκQ t ht
          rw [e, hβQ t ht] at h
          obtain ⟨-, k, hk⟩ := (Φ 1).injective ((hβQ 1 h11).trans (h.trans (hval' 1 h11).symm))
          obtain rfl | hk0 := eq_or_ne k 0
          · exact hne (by simp only [Int.cast_zero, zero_mul] at hk; linarith)
          have hlt : |(k : ℝ) * (2 * π)| < 2 * π := by
            rw [← hk, abs_lt]
            rw [abs_lt] at hrange
            rw [hκ1] at hin
            rcases hin with hin | hin <;> constructor <;> linarith
          rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          linarith
        have a := lt_iff_lt_zero_of_ne hα hκ (fun t ht => (na t ht).symm) h11
        have b := lt_iff_lt_zero_of_ne hκ hβ nb h11
        have a' := lt_iff_lt_zero_of_ne hκ hα na h11
        have b' := lt_iff_lt_zero_of_ne hβ hκ (fun t ht => (nb t ht).symm) h11
        rw [← hα0, ← hβ0]
        exact hin.imp (fun h => ⟨a.1 h.1, b.1 h.2⟩) fun h => ⟨b'.1 h.1, a'.1 h.2⟩
      obtain ⟨u, hu, hue⟩ := exists_mem_Ioo_of_between hφ hin₀
      refine hu.2.ne (htime₁ (Ioo_subset_Icc_self hu) ?_).2
      rw [← hκQ 0 h00, ← hue]
      exact (hval u (Ioo_subset_Icc_self hu)).symm
    · have hin' : ψ 0 < β 1 ∧ β 1 < ψ 1 ∨ ψ 1 < β 1 ∧ β 1 < ψ 0 := by
        rw [hψ₀]
        rcases hbetween with hb | hb <;> rcases hside with hs | hs
        · exact .inl ⟨by linarith, (Ne.lt_or_gt hne).resolve_left fun h => hin (.inl ⟨hs.2, h⟩)⟩
        · linarith
        · linarith
        · exact .inr ⟨(Ne.lt_or_gt hne).resolve_right fun h => hin (.inr ⟨h, hs.2⟩), by linarith⟩
      obtain ⟨u, hu, hue⟩ := exists_mem_Ioo_of_between hψ hin'
      refine hu.2.ne (htime₂ (Ioo_subset_Icc_self hu) ?_)
      rw [← hval' u (Ioo_subset_Icc_self hu), hue, hβQ 1 h11]
  have hQQ : c' 1 = c 1 := by rw [← hval' 1 h11, hend, hβQ 1 h11]
  have hαβ : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ β t := fun t ht e =>
    hPQ (by rw [← hαP t ht, ← hβQ t ht, e])
  refine ⟨⟨i, α, β, ⟨hα, hβ, hαP, hβQ⟩,
    runsTrack_of_param hφ hval hmono hα0.symm hβ0.symm (hαβ 0 h00),
    runsTrack_of_param hψ hval' hmono' hψ₀ hend (hαβ 1 h11), fun t ht x hx u hu hp => ?_⟩, ?_⟩
  · rcases hu with rfl | rfl
    exacts [(rP t ht).2 x hx hp, (rQ t ht).2 x hx hp]
  · rw [← (htime₁ h11 hQQ.symm).1]
    exact hft'.symm

end FloerLinks.OnePigment.MoveWrithe

end
