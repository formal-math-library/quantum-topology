/-
Moves of a manifold supported in a collar.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Collar

/-!
# Moves supported in a collar

In a collar read in a chart of its surface every homeomorphism of space that fixes the points
below the plane and those off a small ball gives one of the manifold, fixed on the boundary.

## Main results

* `FieldTheoryResults.Orbifold.exists_collarMove`: the moves.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval
open DefectTQFT (collarChart)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A family of maps that is continuous in an open part and the identity off a compact set of it
is continuous. -/
private theorem continuous_of_extend {T A Y : Type} [TopologicalSpace T] [TopologicalSpace A]
    [T2Space A] [TopologicalSpace Y] {j : Y → A} (hj : IsOpenEmbedding j) {K : Set Y}
    (hK : IsCompact K) {W : T × Y → Y} (hW : Continuous W) {f : T × A → A}
    (hf : ∀ t p, f (t, j p) = j (W (t, p))) (hout : ∀ t, ∀ x ∉ j '' K, f (t, x) = x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range j
  · obtain ⟨p, rfl⟩ := hx
    have h : IsOpenEmbedding (Prod.map (id : T → T) j) := IsOpenEmbedding.id.prodMap hj
    have heq : f ∘ Prod.map (id : T → T) j = fun z => j (W z) := funext fun z => hf z.1 z.2
    have h' : ContinuousAt (f ∘ Prod.map (id : T → T) j) (t, p) := by
      rw [heq]
      exact (hj.continuous.comp hW).continuousAt
    have h'' := h.continuousAt_iff.1 h'
    exact h''
  · have hx' : x ∉ j '' K := fun ⟨p, _, h⟩ => hx ⟨p, h⟩
    have hn : (Prod.snd ⁻¹' (j '' K)ᶜ : Set (T × A)) ∈ 𝓝 (t, x) :=
      ((hK.image hj.continuous).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hx'
    refine continuousAt_snd.congr ?_
    filter_upwards [hn] with z hz
    exact (hout z.1 z.2 hz).symm

/-- A homeomorphism of an open part that is the identity off a compact set extends by the
identity. -/
private theorem exists_extend_homeomorph {A Y : Type} [TopologicalSpace A]
    [T2Space A] [TopologicalSpace Y] {j : Y → A} (hj : IsOpenEmbedding j) (e : Y ≃ₜ Y) {K : Set Y}
    (hK : IsCompact K) (he : ∀ p, p ∉ K → e p = p) :
    ∃ Θ : A ≃ₜ A, (∀ p, Θ (j p) = j (e p)) ∧ ∀ x, x ∉ j '' K → Θ x = x := by
  have h1 : ∀ (u : Y → Y) (p : Y), Function.extend j (j ∘ u) id (j p) = j (u p) :=
    fun u p => hj.injective.extend_apply _ _ p
  have h2 : ∀ (u : Y → Y) (x : A), x ∉ range j → Function.extend j (j ∘ u) id x = x :=
    fun u x hx => Function.extend_apply' _ _ x hx
  have h3 : ∀ u : Y → Y, (∀ p, p ∉ K → u p = p) → ∀ x, x ∉ j '' K →
      Function.extend j (j ∘ u) id x = x := by
    intro u hu x hx
    by_cases h : x ∈ range j
    · obtain ⟨p, rfl⟩ := h
      rw [h1 u p, hu p fun hp => hx (mem_image_of_mem j hp)]
    · exact h2 u x h
  have h4 : ∀ u : Y → Y, Continuous u → (∀ p, p ∉ K → u p = p) →
      Continuous (Function.extend j (j ∘ u) id) := by
    intro u hc hu
    have h : Continuous fun z : Unit × A => Function.extend j (j ∘ u) id z.2 :=
      continuous_of_extend (W := fun z : Unit × Y => u z.2) hj hK (hc.comp continuous_snd)
        (fun _ p => h1 u p) (fun _ x hx => h3 u hu x hx)
    exact h.comp (show Continuous fun x : A => ((), x) by fun_prop)
  have h5 : ∀ u v : Y → Y, (∀ p, v (u p) = p) → ∀ x,
      Function.extend j (j ∘ v) id (Function.extend j (j ∘ u) id x) = x := by
    intro u v h x
    by_cases hx : x ∈ range j
    · obtain ⟨p, rfl⟩ := hx
      rw [h1 u p, h1 v (u p), h]
    · rw [h2 u x hx, h2 v x hx]
  have he' : ∀ p, p ∉ K → e.symm p = p := fun p hp => by
    have := e.symm_apply_apply p
    rwa [he p hp] at this
  exact ⟨{ toFun := Function.extend j (j ∘ e) id
           invFun := Function.extend j (j ∘ e.symm) id
           left_inv := h5 e e.symm e.symm_apply_apply
           right_inv := h5 e.symm e e.apply_symm_apply
           continuous_toFun := h4 e e.continuous he
           continuous_invFun := h4 e.symm e.symm.continuous he' }, h1 e, h3 e he⟩

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {c : EuclideanHalfSpace 1 × F → X} {g : ℝ × ℝ → F}

/-- **Moves supported in a collar.**  In a collar read in a chart of its surface a homeomorphism
of space that fixes the points below the plane and those off a small ball gives one of the
manifold, homotopic to the identity by maps fixed on the boundary and off the image of the ball,
and a local diffeomorphism wherever off the boundary the homeomorphism is one. -/
theorem exists_collarMove (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {B : Set X}
    (hB : ∀ q, c q ∈ B ↔ q.1.1 0 = 0) (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) :
    ∃ W ∈ 𝓝 (0 : ℝ × ℝ × ℝ), ∀ U ∈ 𝓝 (collarChart c g 0), ∃ R > 0,
      IsCompact (collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2})) ∧
      collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2}) ⊆ U ∧
      ∀ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ z, z ∉ closedBall 0 R → e z = z) →
        (∀ z, z.2.2 ≤ 0 → e z = z) →
        ∃ (Θ : X ≃ₜ X) (G : (ContinuousMap.id X).Homotopy (Θ : C(X, X))),
          (∀ t y, (y ∉ collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2}) ∨ y ∈ B) →
            G (t, y) = y) ∧
          (∀ z ∈ W, 0 ≤ z.2.2 → Θ (collarChart c g z) = collarChart c g (e z)) ∧
          (∀ y, y ∉ collarChart c g '' (closedBall 0 R ∩ {p | 0 ≤ p.2.2}) →
            IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
          ∀ z ∈ closedBall 0 R, 0 < z.2.2 →
            IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ e z →
              IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ (collarChart c g z) := by
  classical
  obtain ⟨N, hN, hN0, hj⟩ := DefectTQFT.exists_isOpenEmbedding_collarChart hc hg
  obtain ⟨Φ, h0, hΦ⟩ := hg
  let Y := {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2}
  have : Nonempty Y := ⟨⟨0, hN0, le_rfl⟩⟩
  set jY : Y → X := fun p => collarChart c g p with hjY
  have hmem : N ∩ {p | (p.1, p.2.1) ∈ Φ.source} ∈ 𝓝 (0 : ℝ × ℝ × ℝ) :=
    (hN.inter (Φ.open_source.preimage (by fun_prop))).mem_nhds ⟨hN0, h0⟩
  refine ⟨N, hN.mem_nhds hN0, fun U hU => ?_⟩
  have hnear : ∀ᶠ p in 𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] (0 : ℝ × ℝ × ℝ), collarChart c g p ∈ U := by
    rw [nhdsWithin_eq_map_subtype_coe (show (0 : ℝ × ℝ × ℝ) ∈ {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} from
      le_refl (0 : ℝ)), eventually_map]
    refine ContinuousAt.preimage_mem_nhds ?_ hU
    have hg0 : ContinuousAt g 0 := (Φ.toOpenPartialHomeomorph.continuousAt h0).congr
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds h0)).symm
    exact hc.continuous.continuousAt.comp
      ((Manifold.continuous_halfLineMk.comp (by fun_prop)).continuousAt.prodMk
        (hg0.comp_of_eq (Continuous.continuousAt (by fun_prop)) rfl))
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hmem (mem_nhdsWithin_iff_eventually.1 hnear))
  set S : Set (ℝ × ℝ × ℝ) := closedBall 0 R ∩ {p | 0 ≤ p.2.2} with hS
  have hSc : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hSconv : Convex ℝ S := (convex_closedBall _ _).inter fun x hx y hy a b ha hb _ =>
    show 0 ≤ a * x.2.2 + b * y.2.2 from add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hSN : ∀ p ∈ S, p ∈ N ∧ 0 ≤ p.2.2 := fun p hp => ⟨(hball hp.1).1.1, hp.2⟩
  set SY : Set Y := Subtype.val ⁻¹' S with hSY
  have hval : Subtype.val '' SY = S :=
    image_preimage_eq_of_subset fun p hp => ⟨⟨p, hSN p hp⟩, rfl⟩
  have hSYc : IsCompact SY := Subtype.isCompact_iff.2 (hval ▸ hSc)
  have himage : jY '' SY = collarChart c g '' S := by rw [← hval, image_image]
  refine ⟨R, hR, himage ▸ hSYc.image hj.continuous, image_subset_iff.2 fun p hp =>
    (hball hp.1).2 hp.2, fun e he hlow => ?_⟩
  -- the moves of the half space
  have hfix : ∀ p, p ∉ S → 0 ≤ p.2.2 → e p = p := fun p hp h => he p fun hb => hp ⟨hb, h⟩
  have hkeep : ∀ p, 0 ≤ p.2.2 → 0 ≤ (e p).2.2 := fun p hp => by
    by_contra h
    have := e.injective (hlow _ (not_le.1 h).le)
    rw [this] at h
    exact h hp
  have hkeepS : ∀ p ∈ S, e p ∈ S := fun p hp => by
    refine ⟨?_, hkeep p hp.2⟩
    by_contra h
    exact h ((e.injective (he _ h)).symm ▸ hp.1)
  have hiff : ∀ p, (p ∈ N ∧ 0 ≤ p.2.2) ↔ e p ∈ N ∧ 0 ≤ (e p).2.2 := fun p => by
    by_cases hp : p ∈ S
    · exact iff_of_true (hSN p hp) (hSN _ (hkeepS p hp))
    · rcases le_total 0 p.2.2 with h | h
      · rw [hfix p hp h]
      · rw [hlow p h]
  let eY : Y ≃ₜ Y := e.subtype hiff
  have heY : ∀ p : Y, ((eY p : Y) : ℝ × ℝ × ℝ) = e p := fun p => rfl
  obtain ⟨Θ, hΘ, hout⟩ := exists_extend_homeomorph (j := jY) hj eY hSYc fun p hp =>
    Subtype.ext ((heY p).trans (hfix _ hp p.2.2))
  -- the segments give the homotopy
  set ψ : OpenPartialHomeomorph X Y := (hj.toOpenPartialHomeomorph jY).symm with hψ
  have hψsymm : ∀ p : Y, ψ.symm p = jY p := fun p => rfl
  have hψsrc : ∀ x, x ∈ ψ.source ↔ x ∈ range jY := fun x => by simp [hψ, hjY]
  have hψleft : ∀ p : Y, ψ (jY p) = p := fun p => hj.toOpenPartialHomeomorph_left_inv jY
  have hseg : ∀ (t : I) (p : Y), (p : ℝ × ℝ × ℝ) + (t : ℝ) • (e p - p) ∈ N ∧
      0 ≤ ((p : ℝ × ℝ × ℝ) + (t : ℝ) • (e p - p)).2.2 := fun t p => by
    by_cases hp : (p : ℝ × ℝ × ℝ) ∈ S
    · exact hSN _ (hSconv.add_smul_sub_mem hp (hkeepS _ hp) t.2)
    · simpa [hfix _ hp p.2.2] using p.2
  let W : I → Y → Y := fun t p => ⟨_, hseg t p⟩
  have hW : Continuous fun z : I × Y => W z.1 z.2 := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((e.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
          (continuous_subtype_val.comp continuous_snd)))) _
  have hWout : ∀ t, ∀ p ∉ SY, W t p = p := fun t p hp =>
    Subtype.ext (by simp [W, hfix _ (show (p : ℝ × ℝ × ℝ) ∉ S from hp) p.2.2])
  have hcont : Continuous fun z : I × X =>
      if z.2 ∈ ψ.source then ψ.symm (W z.1 (ψ z.2)) else z.2 := by
    refine continuous_of_extend (j := jY) hj hSYc hW (fun t p => ?_) (fun t x hx => ?_)
    · show (if jY p ∈ ψ.source then ψ.symm (W t (ψ (jY p))) else jY p) = jY (W t p)
      rw [if_pos ((hψsrc _).2 (mem_range_self p)), hψleft, hψsymm]
    · show (if x ∈ ψ.source then ψ.symm (W t (ψ x)) else x) = x
      split_ifs with h
      · obtain ⟨p, rfl⟩ := (hψsrc x).1 h
        rw [hψleft, hψsymm, hWout t p fun hp => hx (mem_image_of_mem jY hp)]
      · rfl
  let G : (ContinuousMap.id X).Homotopy (Θ : C(X, X)) :=
    { toFun := fun z => if z.2 ∈ ψ.source then ψ.symm (W z.1 (ψ z.2)) else z.2
      continuous_toFun := hcont
      map_zero_left := fun x => by
        show (if x ∈ ψ.source then ψ.symm (W 0 (ψ x)) else x) = x
        split_ifs with hx
        · rw [show W 0 (ψ x) = ψ x from Subtype.ext (by simp [W]), ψ.left_inv hx]
        · rfl
      map_one_left := fun x => by
        show (if x ∈ ψ.source then ψ.symm (W 1 (ψ x)) else x) = Θ x
        split_ifs with hx
        · obtain ⟨p, rfl⟩ := (hψsrc x).1 hx
          rw [hψleft, hψsymm, show W 1 p = eY p from Subtype.ext (by simp [W, heY])]
          exact (hΘ p).symm
        · exact (hout x fun ⟨p, _, h⟩ => hx ((hψsrc x).2 ⟨p, h⟩)).symm }
  have hΘc : ∀ p ∈ N, 0 ≤ p.2.2 → Θ (collarChart c g p) = collarChart c g (e p) :=
    fun p hp h => hΘ ⟨p, hp, h⟩
  refine ⟨Θ, G, fun t y hy => ?_, hΘc, fun y hy => ?_,
    fun z hz hpos hloc => ?_⟩
  · show (if y ∈ ψ.source then ψ.symm (W t (ψ y)) else y) = y
    split_ifs with hys
    · obtain ⟨p, rfl⟩ := (hψsrc y).1 hys
      rw [hψleft, hψsymm]
      refine congrArg jY ?_
      rcases hy with hy | hy
      · exact hWout t p fun hp => hy (himage ▸ mem_image_of_mem jY hp)
      · have hz : (p : ℝ × ℝ × ℝ).2.2 = 0 := by
          have := (hB _).1 hy
          rwa [show (Manifold.halfLineMk (p : ℝ × ℝ × ℝ).2.2).1 0 = (p : ℝ × ℝ × ℝ).2.2 from
            Manifold.halfLineCoord_mk_of_nonneg p.2.2] at this
        exact Subtype.ext (by simp [W, hlow _ hz.le])
    · rfl
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡∂ 3) X ∞).isLocalDiffeomorph y) ?_
    filter_upwards [(himage ▸ (hSYc.image hj.continuous).isClosed).isOpen_compl.mem_nhds hy]
      with w hw
    exact (hout w (himage.symm ▸ hw)).symm
  · have hchart : ∀ p ∈ S, 0 < p.2.2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (collarChart c g) p := fun p hp h =>
      DefectTQFT.isLocalDiffeomorphAt_collarChart hd ⟨Φ, (hball hp.1).1.2, hΦ⟩ h
    have hez : 0 < (e z).2.2 := by
      refine (hkeep z hpos.le).lt_of_ne fun h => hpos.ne' ?_
      have := e.injective (hlow _ h.ge)
      rw [← this]
      exact h.symm
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hchart z ⟨hz, hpos.le⟩ hpos)
      (hloc.comp _ _ (hchart _ (hkeepS z ⟨hz, hpos.le⟩) hez)) ?_
    filter_upwards [hN.mem_nhds (hball hz).1.1,
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
        (show (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) z < (Prod.snd ∘ Prod.snd) z from hpos)] with u hu hu'
    exact hΘc u hu hu'.le

end FieldTheoryResults.Orbifold

end
