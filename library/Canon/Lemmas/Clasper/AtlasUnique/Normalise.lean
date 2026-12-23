/-
Normalising a second atlas of a decomposed surface with respect to a first one.
-/
import Canon.Lemmas.Clasper.AtlasUnique.ChordTransition
import Canon.Lemmas.Clasper.AtlasUnique.Rotate
import Canon.Lemmas.Clasper.AtlasCompare

/-!
# Aligning two atlases of the same decomposed surface

Given two atlases of star charts of one decomposed surface, turning some charts of the second one
over and rotating its charts of nodes by whole slots makes it aligned to the first one at every
constituent.  It then has the same incidences and the same twists.

## Main results

* `Clasper.IsAtlas.edge_eq_of_aligned`: aligned atlases have the same edge at every place.
* `Clasper.IsAtlas.twist_eq_of_aligned`: aligned atlases have the same twists.
* `Clasper.IsAtlas.exists_aligned`: the normalisation.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ}

/-- Turning over maps each standard piece into itself. -/
theorem turn_mem_stdPiece (b : Bool) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ stdPiece c) : turn b p ∈ stdPiece c := by
  cases b
  · exact hp
  rcases c with l | d | v
  exacts [turnOver_mem_stdAnnulus hp, turnOver_mem_stdDisc hp, turnOver_mem_stdDisc hp]

/-- Rotating by whole slots maps each standard piece into itself. -/
theorem slotRot_mem_stdPiece (m : Fin 3) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ stdPiece c) : slotRot m p ∈ stdPiece c := by
  rcases c with l | d | v
  · exact ⟨slotRot_mem_stdDisc m hp.1, by simpa [slotRot, norm_slotDir] using hp.2⟩
  all_goals exact slotRot_mem_stdDisc m hp

/-- The points of the unit circle are inner points of every piece. -/
theorem mem_interior_piecePlane_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : z ∈ interior (piecePlane c) := by
  rw [interior_piecePlane]
  refine ⟨interior_maximal (ball_subset_closedBall.trans closedBall_two_subset_discPlane)
    isOpen_ball (by rw [mem_ball_zero_iff, hz]; norm_num), fun h => ?_⟩
  have := mem_closedBall_zero_iff.1 (holePlane_subset c h)
  rw [hz] at this
  norm_num at this

/-- The Jacobian of a symmetry of the band, read in its plane. -/
theorem det_bandSwap (t : Bool) :
    (fderiv ℝ (fun w : ℂ => (bandSwap t (0, w)).2) 0).det = (if t then -1 else 1) ∧
      ∀ z, fderiv ℝ (fun w : ℂ => (bandSwap t (0, w)).2) z =
        fderiv ℝ (fun w : ℂ => (bandSwap t (0, w)).2) 0 := by
  cases t
  · have e : (fun w : ℂ => (bandSwap false (0, w)).2) =
        (-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) := by
      funext w; simp [bandSwap]
    simp only [e, ContinuousLinearMap.fderiv, implies_true, and_true]
    simp [Manifold.det_eq_complexCross, complexCross]
  · have e : (fun w : ℂ => (bandSwap true (0, w)).2) =
        (-(Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) := by
      funext w; simp [bandSwap]
    simp only [e, ContinuousLinearMap.fderiv, implies_true, and_true]
    simp [Manifold.det_eq_complexCross, complexCross]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [FiniteDimensional ℝ E] in
/-- Two transitions from one piece which differ by a symmetry `L` of the plane of the piece:
the maps and, inside the piece, their Jacobians differ by `L`. -/
theorem IsAtlas.transition_comp (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {q q₁ : ℝ × ℂ → M} {U : Set ℂ} {φ φ₁ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hU : IsOpen U) (hAU : piecePlane c ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hA : φ '' piecePlane c = piecePlane c) (heq : ∀ z ∈ piecePlane c, χ c (0, φ z) = q (0, z))
    (hA₁ : φ₁ '' piecePlane c = piecePlane c)
    (heq₁ : ∀ z ∈ piecePlane c, χ c (0, φ₁ z) = q₁ (0, z))
    (hL : MapsTo L (piecePlane c) (piecePlane c))
    (hq : ∀ z ∈ piecePlane c, q₁ (0, z) = q (0, L z)) :
    EqOn φ₁ (φ ∘ L) (piecePlane c) ∧
      ∀ z ∈ interior (piecePlane c), (fderiv ℝ φ₁ z).det = (fderiv ℝ φ (L z)).det * L.det := by
  have hEq : EqOn φ₁ (φ ∘ L) (piecePlane c) := fun z hz => by
    refine congrArg Prod.snd (h.injOn_coreDomain c
      (mk_zero_mem_coreDomain (hA₁.le (mem_image_of_mem φ₁ hz)))
      (mk_zero_mem_coreDomain (hA.le (mem_image_of_mem φ (hL hz)))) ?_)
    rw [heq₁ z hz, hq z hz, heq _ (hL hz)]
  refine ⟨hEq, fun z hz => ?_⟩
  have hd : HasFDerivAt φ (fderiv ℝ φ (L z)) (L z) :=
    ((hφ.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hAU (hL (interior_subset hz))))).hasFDerivAt
  have hev : φ₁ =ᶠ[𝓝 z] φ ∘ L := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with w hw using hEq hw
  rw [hev.fderiv_eq, (hd.comp z L.hasFDerivAt).fderiv]
  rw [Manifold.det_eq_complexCross, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    complexCross_map, ← Manifold.det_eq_complexCross]

omit [FiniteDimensional ℝ E] in
/-- Aligned atlases have the same edge at a place. -/
theorem IsAtlas.edge_eq_of_aligned (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (hal : Aligned χ χ' (endConstituent x)) :
    (ends' x).1 = (ends x).1 := by
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, -, hfr, heq, -, hfix⟩ := hal
  obtain ⟨i, hik, hi⟩ := exists_discCap (endSlot x) false
  obtain ⟨u, u', -, -, -, hu⟩ := discShape.exists_param hU
    ((frontier_discPlane_subset_piecePlane _).trans hAU) hφ hinj hdet hfr (i₀ := i)
    (hfix i).1 (hfix i).2 i
  have hpt : ∀ t : ℝ, discShape.pt i t = bandLine (endSlot x) ⟨-(3 / 5), t⟩ := fun t => by
    change discPoint i t = _
    rw [discPoint_chord hi, hik, bandLine]
    congr 1
    apply Complex.ext <;> simp
    norm_num
  have h0 : (0 : ℝ) ∈ Icc (discShape.lo i) (discShape.hi i) := by
    simp [discShape, discEnd, hi]
    norm_num
  obtain ⟨hu0, hφ0, -⟩ := hu 0 h0
  have hin : ∀ t ∈ Icc (discShape.lo i) (discShape.hi i),
      bandLine (endSlot x) ⟨-(3 / 5), t⟩ ∈ piecePlane (endConstituent x) ∧
        (⟨-(3 / 5), t⟩ : ℂ) ∈ bandPlane := fun t ht => by
    refine ⟨hpt t ▸ frontier_discPlane_subset_piecePlane _ (discShape.pt_mem_frontier i ht), ?_⟩
    exact ⟨by norm_num, abs_le.2 (by simpa [discShape, discEnd, hi] using ht)⟩
  have hmem : χ (endConstituent x) (0, bandLine (endSlot x) ⟨-(3 / 5), u 0⟩) ∈
      edge (ends' x).1 := by
    rw [← hpt, ← hφ0, heq _ (hpt 0 ▸ (hin 0 h0).1), h'.edge_eq x, hpt]
    exact ⟨(0, ⟨-(3 / 5), 0⟩), ⟨rfl, (hin 0 h0).2⟩, rfl⟩
  obtain ⟨y, hy, hye, w, hw, hp⟩ := (h.chart_mem_edge_iff
    (coreDomain_subset _ (mk_zero_mem_coreDomain (hin _ hu0).1)) _).1 hmem
  have hd := piecePlane_subset _ (hin _ hu0).1
  have h1 : slotCoord (endSlot y) (bandLine (endSlot x) ⟨-(3 / 5), u 0⟩) = w.re + 13 / 5 := by
    rw [show bandLine (endSlot x) ⟨-(3 / 5), u 0⟩ = (slotRot (endSlot y) (bandShift (0, w))).2
      from congrArg Prod.snd hp, slotCoord_slotRot_bandShift]
  have hk : endSlot y = endSlot x := eq_of_slotCoord_eq_two hd
    (le_antisymm (hd.2 _) (by linarith [(abs_le.1 hw.1).1]))
    (by rw [slotCoord_bandLine]; norm_num)
  rw [← hye, eq_of_endConstituent_eq_of_endSlot_eq hy hk]

/-- The transition on a band of aligned atlases has positive Jacobian. -/
theorem IsAtlas.exists_bandTransition_of_aligned
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (hal : Aligned χ χ' (endConstituent x)) :
    ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ bandPlane ⊆ U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
      (∀ z ∈ U, 0 < (fderiv ℝ φ z).det) ∧ φ '' bandPlane = bandPlane ∧
      φ '' interior bandPlane = interior bandPlane ∧
      φ '' frontier bandPlane = frontier bandPlane ∧
      (∀ z ∈ bandPlane, bandChart χ x (0, φ z) = bandChart χ' x (0, z)) ∧
      ∀ z ∈ U, ∀ r ∈ bandBox, bandChart χ x r = bandChart χ' x (0, z) → φ z = r.2 := by
  have he := h.edge_eq_of_aligned h' x hal
  obtain ⟨V, ψ, hV, hVc, -, hψ, -⟩ := h.exists_chordTransition h' x he hal
  obtain ⟨U, φ, hU, hBU, hφ, hinj, hdet, hB, hBi, hBf, heq, huniq⟩ :=
    h.exists_bandTransition h' x he
  have hconv : Convex ℝ bandPlane := bandShape.convex
  have hcl : (⟨-(3 / 5), 0⟩ : ℂ) ∈ closure (interior bandPlane) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨0, bandShape.zero_mem⟩]
    exact subset_closure ⟨by norm_num, by norm_num⟩
  obtain ⟨z₁, hz₁V, hz₁⟩ := mem_closure_iff.1 hcl V hV (hVc 0 (by norm_num))
  have hev : ψ =ᶠ[𝓝 z₁] φ := by
    filter_upwards [hV.mem_nhds hz₁V, isOpen_interior.mem_nhds hz₁] with z hz hzi
    obtain ⟨-, -, -, hb, -, hq, -, -⟩ := hψ z hz
    refine congrArg Prod.snd (h.injOn_bandChart x hb
      (mem_bandBox_of_mem_bandPlane (hB.le (mem_image_of_mem φ (interior_subset hzi)))) ?_)
    rw [hq, heq z (interior_subset hzi)]
  have hpos₁ : 0 < (fderiv ℝ φ z₁).det := by
    rw [← hev.fderiv_eq]
    exact (hψ z₁ hz₁V).2.2.2.2.2.2.1
  have hc : ContinuousOn (fun z => (fderiv ℝ φ z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hU (by simp))
  have hpos : ∀ z ∈ bandPlane, 0 < (fderiv ℝ φ z).det := fun z hz => by
    by_contra hle
    obtain ⟨w, hw, hw0⟩ := hconv.isPreconnected.intermediate_value hz (interior_subset hz₁)
      (hc.mono hBU) ⟨not_lt.1 hle, hpos₁.le⟩
    exact hdet w (hBU hw) hw0
  exact ⟨U ∩ (fun z => (fderiv ℝ φ z).det) ⁻¹' Ioi 0, φ, hc.isOpen_inter_preimage hU isOpen_Ioi,
    fun z hz => ⟨hBU hz, hpos z hz⟩, hφ.mono inter_subset_left, hinj.mono inter_subset_left,
    fun z hz => hz.2, hB, hBi, hBf, heq, fun z hz => huniq z hz.1⟩

/-- Aligned atlases with the same incidences have the same twists. -/
theorem IsAtlas.twist_eq_of_aligned (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist' χ') (hal : ∀ c, Aligned χ χ' c) :
    twist' = twist := by
  funext e
  obtain ⟨x, hx⟩ : ∃ x, ends.symm (e, false) = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, ends.symm (e, true) = y := ⟨_, rfl⟩
  have hxe : (ends x).1 = e := by rw [← hx, Equiv.apply_symm_apply]
  have hye : (ends y).1 = e := by rw [← hy, Equiv.apply_symm_apply]
  have hne : x ≠ y := by
    rintro rfl
    exact Bool.false_ne_true (congrArg Prod.snd (ends.symm.injective (hx.trans hy.symm)))
  obtain ⟨U, φ, hU, hBU, hφ, -, hdet, hB, hBi, -, heq, -⟩ :=
    h.exists_bandTransition_of_aligned h' x (hal _)
  obtain ⟨U', φ', hU', hBU', hφ', -, hdet', hB', -, -, heq', -⟩ :=
    h.exists_bandTransition_of_aligned h' y (hal _)
  -- the symmetries in the plane of the band
  let σ : Bool → ℂ → ℂ := fun t w => (bandSwap t (0, w)).2
  have hσ : ∀ t w, bandSwap t (0, w) = (0, σ t w) := fun t w => by
    cases t <;> simp [σ, bandSwap]
  have hσB : ∀ t, ∀ w ∈ bandPlane, σ t w ∈ bandPlane := fun t w hw => by
    cases t <;> simpa [σ, bandSwap, bandPlane] using hw
  have hσd : ∀ t, Differentiable ℝ (σ t) := fun t => by
    cases t
    · exact (differentiable_id.neg : Differentiable ℝ fun w : ℂ => -w)
    · exact (Complex.conjCLE.differentiable.neg : Differentiable ℝ fun w : ℂ => -conj w)
  have hEq : EqOn φ (σ (twist e) ∘ φ' ∘ σ (twist' e)) bandPlane := fun z hz => by
    have hz' := hσB (twist' e) z hz
    have hw : φ' (σ (twist' e) z) ∈ bandPlane := hB'.le (mem_image_of_mem φ' hz')
    refine congrArg Prod.snd (h.injOn_bandChart x
      (mem_bandBox_of_mem_bandPlane (hB.le (mem_image_of_mem φ hz)))
      (mem_bandBox_of_mem_bandPlane (hσB _ _ hw)) ?_)
    rw [heq z hz, h'.bandChart_bandSwap hne (hxe.trans hye.symm) (mem_bandBox_of_mem_bandPlane hz),
      hxe, hσ, ← heq' _ hz',
      h.bandChart_bandSwap hne.symm (hye.trans hxe.symm) (mem_bandBox_of_mem_bandPlane hw), hye,
      hσ]
  have hpreserve : (0 : ℂ) ∈ interior bandPlane := bandShape.zero_mem
  have hev : φ =ᶠ[𝓝 0] σ (twist e) ∘ φ' ∘ σ (twist' e) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hpreserve] with z hz using hEq hz
  have h0 : σ (twist' e) 0 ∈ bandPlane := hσB _ _ (interior_subset hpreserve)
  have hd := ((hσd (twist e) _).hasFDerivAt.comp (0 : ℂ)
    ((((hφ'.differentiableOn (by simp)).differentiableAt (hU'.mem_nhds (hBU' h0))).hasFDerivAt).comp
      (0 : ℂ) (hσd (twist' e) 0).hasFDerivAt))
  have hpos := hdet 0 (hBU (interior_subset hpreserve))
  rw [hev.fderiv_eq, hd.fderiv, Manifold.det_eq_complexCross] at hpos
  simp only [ContinuousLinearMap.comp_apply] at hpos
  rw [complexCross_map, complexCross_map, ← Manifold.det_eq_complexCross, (det_bandSwap (twist e)).2,
    (det_bandSwap (twist e)).1, (det_bandSwap (twist' e)).1] at hpos
  have hpos' := hdet' _ (hBU' h0)
  revert hpos
  generalize (fderiv ℝ φ' (σ (twist' e) 0)).det = a at hpos' ⊢
  cases twist e <;> cases twist' e <;> simp <;> linarith

/-- **Aligning a second atlas to a first one.**  After turning some charts over and rotating
charts of nodes by whole slots, the second atlas is aligned to the first at every constituent,
has the same incidences and twists, covers the same set and carries the same tubes. -/
theorem IsAtlas.exists_aligned (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ') :
    ∃ (χ'' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M)
      (π : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
      (S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool),
      IsAtlas o γ' leaf diskLeaf node edge ends twist χ'' ∧ (∀ c, Aligned χ χ'' c) ∧
      (⋃ c, χ'' c '' chartDomain c) = (⋃ c, χ' c '' chartDomain c) ∧
      ∀ x, endConstituent (π x) = endConstituent x ∧ (ends' (π x)).1 = (ends x).1 ∧
        ∀ p, χ'' (endConstituent x) (slotRot (endSlot x) (stdTube p)) =
          χ' (endConstituent x)
            (slotRot (endSlot (π x)) (stdTube (Clasper.turn (S (endConstituent x)) p))) := by
  classical
  have hone : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, (1 : ℂ) ∈ interior (piecePlane c) :=
    mem_interior_piecePlane_of_norm_eq_one norm_one
  -- turning over
  choose U₀ φ₀ hU₀ hAU₀ hφ₀ hinj₀ hdet₀ hA₀ hint₀ hfr₀ heq₀ hun₀ hchord₀ using
    fun c => h.exists_discTransition h' c
  let S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool := fun c => decide ((fderiv ℝ (φ₀ c) 1).det < 0)
  have h₁ := h'.turn S
  set χ₁ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M := fun c => χ' c ∘ Clasper.turn (S c) with hχ₁
  choose U₁ φ₁ hU₁ hAU₁ hφ₁ hinj₁ hdet₁ hA₁ hint₁ hfr₁ heq₁ hun₁ hchord₁ using
    fun c => h.exists_discTransition h₁ c
  let τ : Bool → ℂ →L[ℝ] ℂ := fun b => if b then Complex.conjCLE else ContinuousLinearMap.id ℝ ℂ
  have hτ : ∀ b z, Clasper.turn b ((0 : ℝ), z) = (0, τ b z) := fun b z => by
    cases b <;> simp [τ, Clasper.turn, turnOver]
  have hτA : ∀ b, ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, MapsTo (τ b) (piecePlane c)
      (piecePlane c) := fun b c z hz => by
    have h2 := turn_mem_stdPiece b ((mem_stdPiece_iff c (0, z)).2 ⟨rfl, hz⟩)
    rw [hτ, mem_stdPiece_iff] at h2
    exact h2.2
  have hpos₁ : ∀ c, 0 < (fderiv ℝ (φ₁ c) 1).det := fun c => by
    obtain ⟨-, hd⟩ := h.transition_comp (q := χ' c) (q₁ := χ₁ c) (L := τ (S c)) (hU₀ c) (hAU₀ c)
      (hφ₀ c) (hA₀ c) (heq₀ c) (hA₁ c) (heq₁ c) (hτA _ c)
      (fun z _ => by simp only [hχ₁, comp_apply, hτ])
    rw [hd 1 (hone c)]
    have hne := hdet₀ c 1 (hAU₀ c (interior_subset (hone c)))
    by_cases hS : (fderiv ℝ (φ₀ c) 1).det < 0
    · have e : τ (S c) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by simp [τ, S, hS]
      have e1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
        simp [Manifold.det_eq_complexCross, complexCross]
      rw [e, e1]
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one]
      linarith
    · have e : τ (S c) = ContinuousLinearMap.id ℝ ℂ := by simp [τ, S, hS]
      rw [e]
      simp only [ContinuousLinearMap.id_apply]
      simp [ContinuousLinearMap.det]
      exact lt_of_le_of_ne (not_lt.1 hS) (Ne.symm hne)
  -- rotating
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      ∀ c, endConstituent (x₀ c) = c ∧ endSlot (x₀ c) = 0 :=
    ⟨Sum.map id (Sum.map id fun v => (v, 0)), by rintro (l | d | v) <;> exact ⟨rfl, rfl⟩⟩
  choose y₀ hy₀ hy₀' using fun c =>
    exists_slot_map_chord (hAU₁ c) (hφ₁ c) (hA₁ c) (hchord₁ c) (x₀ c) (hx₀ c).1
  let r : Fin nn → Fin 3 := fun v => -endSlot (y₀ (Sum.inr (Sum.inr v)))
  have hr : ∀ c, rotateAt r c = -endSlot (y₀ c) := by
    rintro (l | d | v)
    · rcases hb : y₀ (Sum.inl l) with l' | d' | vk <;> have := hy₀ (Sum.inl l) <;>
        rw [hb] at this <;> cases this
      simp [rotateAt, endSlot]
    · rcases hb : y₀ (Sum.inr (Sum.inl d)) with l' | d' | vk <;>
        have := hy₀ (Sum.inr (Sum.inl d)) <;> rw [hb] at this <;> cases this
      simp [rotateAt, endSlot]
    · rfl
  have h₂ := h₁.rotate r
  set χ₂ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M := fun c => χ₁ c ∘ slotRot (rotateAt r c)
    with hχ₂
  let R : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ →L[ℝ] ℂ := fun c =>
    slotDir (rotateAt r c) • ContinuousLinearMap.id ℝ ℂ
  have hal : ∀ c, Aligned χ χ₂ c := fun c => by
    obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, hint, hfr, heq, huniq, -⟩ :=
      h.exists_discTransition h₂ c
    have hRA : MapsTo (R c) (piecePlane c) (piecePlane c) := fun z hz => by
      have h2 := slotRot_mem_stdPiece (rotateAt r c) ((mem_stdPiece_iff c (0, z)).2 ⟨rfl, hz⟩)
      exact ((mem_stdPiece_iff c _).1 h2).2
    obtain ⟨hEq, hd⟩ := h.transition_comp (q := χ₁ c) (q₁ := χ₂ c) (L := R c) (hU₁ c) (hAU₁ c)
      (hφ₁ c) (hA₁ c) (heq₁ c) hA heq hRA (fun z _ => rfl)
    have hcancel : slotDir (rotateAt r c) * slotDir (endSlot (y₀ c)) = 1 := by
      rw [hr, ← slotDir_add, neg_add_cancel, slotDir_eq_cases]
      rfl
    have hz₁ : slotDir (endSlot (y₀ c)) ∈ interior (piecePlane c) :=
      mem_interior_piecePlane_of_norm_eq_one (norm_slotDir _) c
    have hpos : 0 < (fderiv ℝ φ (slotDir (endSlot (y₀ c)))).det := by
      rw [hd _ hz₁]
      have e1 : (R c).det = 1 := by
        rw [Manifold.det_eq_complexCross]
        simp only [R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [complexCross_unit_mul (norm_slotDir _)]
        simp [complexCross]
      have e2 : R c (slotDir (endSlot (y₀ c))) = 1 := hcancel
      rw [e1, e2, mul_one]
      exact hpos₁ c
    have hk : ∀ z ∈ discPlane, slotCoord (endSlot (y₀ c)) z = 2 →
        φ z ∈ discPlane ∧ slotCoord (endSlot (y₀ c)) (φ z) = 2 := fun z hz hz2 => by
      obtain ⟨i, hik, hi⟩ := exists_discCap (endSlot (y₀ c)) false
      have hzA : z ∈ piecePlane c := by
        obtain ⟨t, ht, rfl⟩ := (discShape_mem_cap_iff hi z).2 ⟨hz, hik.symm ▸ hz2⟩
        exact frontier_discPlane_subset_piecePlane c (discShape.pt_mem_frontier i ht)
      rw [hEq hzA]
      refine hy₀' c _ (piecePlane_subset c (hRA hzA)) ?_
      rw [(hx₀ c).2, ← hz2]
      simp [R, slotCoord, hr, conj_slotDir, ← mul_assoc, ← slotDir_add]
    obtain ⟨U', hU'U, hU'o, hAU', hdet', hfix⟩ :=
      exists_fixed_caps hU hAU hφ hinj hdet hA hfr (interior_subset hz₁) hpos hk
    exact ⟨U', φ, hU'o, hAU', hφ.mono hU'U, hinj.mono hU'U, hdet', hA, hint, hfr, heq,
      fun z hz => huniq z (hU'U hz), hfix⟩
  have he := fun x => h.edge_eq_of_aligned h₂ x (hal _)
  have h₃ := h₂.congr_ends (ends' := ends) fun x => (he x).symm
  have htw := h.twist_eq_of_aligned h₃ hal
  refine ⟨χ₂, (rotatePlace r).trans (turnPlace S), S, htw ▸ h₃, hal, iUnion_congr fun c => ?_,
    fun x => ⟨?_, ?_, fun p => ?_⟩⟩
  · show (fun q => χ' c (Clasper.turn (S c) (slotRot (rotateAt r c) q))) '' chartDomain c = _
    rw [← image_image (χ' c), ← image_image (Clasper.turn (S c)), slotRot_image_chartDomain,
      turn_image_chartDomain]
  · rw [Equiv.trans_apply, endConstituent_turnPlace, endConstituent_rotatePlace]
  · rw [Equiv.trans_apply, ← he x]
    rfl
  · show χ' (endConstituent x) (Clasper.turn (S (endConstituent x))
      (slotRot (rotateAt r (endConstituent x)) (slotRot (endSlot x) (stdTube p)))) = _
    rw [slotRot_slotRot, turn_slotRot, turn_stdTube, Equiv.trans_apply, endSlot_turnPlace,
      endConstituent_rotatePlace, endSlot_rotatePlace]

end Clasper
