/-
The standard handlebody as a cobordism from `F_g` to the disc.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.TopManifold.Boundary

/-!
# The handlebody as a cobordism from `F_g` to `F₀`

The boundary of the standard handlebody `V_g` is the model surface of `(g, 0)` lowered by one, so
`V_g` is a cobordism from `F_g` to the disc.

## Main results

* `FiniteTypeFoundations.exists_capCobordism`.
* `FiniteTypeFoundations.firstHomologyMap_handlebodyInclusion_meridianClass`: the meridians die
  in the handlebody.
-/

open Set Topology TopManifold AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- A handlebody is connected. -/
theorem connectedSpace_standardHandlebody (g : ℕ) : ConnectedSpace (standardHandlebody g) := by
  have := pathConnectedSpace_standardSurface g
  refine isConnected_iff_connectedSpace.1 ⟨⟨_, standardSurface_subset_standardHandlebody g
    (surfaceBasepoint g).2⟩, ?_⟩
  refine isPreconnected_of_forall (-2 • vertical) fun q hq => ?_
  have hbox : ∀ v : Space, |v 0| ≤ 1 → |v 1| ≤ 1 → v 2 ∈ Icc (-2 : ℝ) 0 →
      v ∈ standardHandlebody g := fun v a b c => ⟨a, b, Or.inl c⟩
  have hseg : ∀ v ∈ lowerBox, segment ℝ (-2 • vertical : Space) v ⊆ standardHandlebody g :=
    fun v hv w hw => by
      obtain ⟨a, b, c⟩ := convex_lowerBox.segment_subset
        (show (-2 • vertical : Space) ∈ lowerBox from
          ⟨by simp [vertical], by simp [vertical], by simp [vertical]⟩) hv hw
      exact hbox w a b c
  rcases hq.2.2 with hz | ⟨hz, i, hi⟩
  · exact ⟨_, hseg q ⟨hq.1, hq.2.1, hz⟩, left_mem_segment _ _ _, right_mem_segment _ _ _,
      (convex_segment _ _).isPreconnected⟩
  · set X := handleCoord g i q with hX
    set R := √(X ^ 2 + q 2 ^ 2) with hR
    have hs : (R - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 := by
      have : (R - 1 / 4) ^ 2 + q 1 ^ 2 ≤ (1 / 12) ^ 2 := hi
      linarith [sq_nonneg (q 1)]
    have hRb := abs_le.1 (abs_le_of_sq_le_sq hs (by norm_num))
    have hR2 : R ^ 2 = X ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
    let c : ℝ → Space := fun t => handlePoint i (R * Real.cos t) (q 1) (R * Real.sin t)
    have hc : MapsTo c (Icc 0 Real.pi) (standardHandlebody g) := fun t ht => by
      refine ⟨abs_handlePoint_zero_le i ?_ _ _, hq.2.1, Or.inr
        ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_mem_Icc ht), i, ?_⟩⟩
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_one₀ (by linarith) (abs_nonneg _) (Real.abs_cos_le_one t)
      · have e : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
          linear_combination R ^ 2 * Real.cos_sq_add_sin_sq t
        have h0 : handleCoord g i (c t) = R * Real.cos t := by
          simp [c, handleCoord_handlePoint]
        rw [coreDistSq, h0, show c t 1 = q 1 from rfl, show c t 2 = R * Real.sin t from rfl, e,
          Real.sqrt_sq (Real.sqrt_nonneg _)]
        exact hi
    have hcos : -1 ≤ X / R ∧ X / R ≤ 1 := by
      have : |X| ≤ R := (Real.sqrt_sq_eq_abs X).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 2)]))
      rw [abs_le] at this
      rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hqc : c (Real.arccos (X / R)) = q := by
      have ec : R * Real.cos (Real.arccos (X / R)) = X := by
        rw [Real.cos_arccos hcos.1 hcos.2]
        field_simp [(by linarith : R ≠ 0)]
      have es : R * Real.sin (Real.arccos (X / R)) = q 2 := by
        rw [Real.sin_arccos, ← Real.sqrt_sq (show 0 ≤ R by linarith), ← Real.sqrt_mul (sq_nonneg R)]
        rw [Real.sqrt_sq (show 0 ≤ R by linarith)]
        rw [show R ^ 2 * (1 - (X / R) ^ 2) = q 2 ^ 2 by
          field_simp [(by linarith : R ≠ 0)]; linarith, Real.sqrt_sq hz]
      ext l
      fin_cases l
      · show handlePoint i (R * Real.cos _) _ _ 0 = q 0
        rw [ec, hX]
        simp [handlePoint, handleCoord]
        field_simp
        ring
      · rfl
      · exact es
    have h0 : c 0 ∈ lowerBox :=
      ⟨(hc ⟨le_rfl, Real.pi_pos.le⟩).1, hq.2.1, by simp [c, handlePoint]⟩
    exact ⟨segment ℝ (-2 • vertical : Space) (c 0) ∪ c '' Icc 0 Real.pi,
      union_subset (hseg _ h0) hc.image_subset, Or.inl (left_mem_segment _ _ _),
      Or.inr ⟨_, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, hqc⟩,
      (convex_segment _ _).isPreconnected.union (c 0) (right_mem_segment _ _ _)
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
        (isPreconnected_Icc.image c (by unfold c handlePoint; fun_prop))⟩

/-- A point of the handlebody is interior in space exactly when it is off the boundary. -/
theorem mem_boundary_standardHandlebody (x : standardHandlebody g) :
    x ∈ boundary 3 (standardHandlebody g) ↔ (x : Space) ∉ interior (standardHandlebody g) := by
  have hV := isTopologicalManifold_standardHandlebody g
  constructor
  · intro hx hint
    have ho : IsOpenEmbedding (inclusion (interior_subset (s := standardHandlebody g))) :=
      ⟨IsEmbedding.inclusion interior_subset, by
        rw [range_inclusion]; exact isOpen_interior.preimage continuous_subtype_val⟩
    rw [show x = ⟨x.1, interior_subset hint⟩ from rfl] at hx
    have hb := (mem_boundary_iff_of_isOpenEmbedding ho ⟨x.1, hint⟩).1 hx
    have : Nonempty (interior (standardHandlebody g)) := ⟨⟨x.1, hint⟩⟩
    exact notMem_boundary_of_mem_source
      ((isOpen_interior.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val)
      (by simp) hb
  · intro hx
    by_contra hb
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph (standardHandlebody g) Space, x ∈ Ψ.source := by
      by_contra hc
      exact hb ((hV.mem_boundary_iff x).2 hc)
    let f : Ψ.target → Space := fun u => (Ψ.symm u : standardHandlebody g)
    have hf : Continuous f :=
      continuous_subtype_val.comp (Ψ.continuousOn_symm.domRestrict)
    have hfi : Function.Injective f := fun u v e =>
      Subtype.ext (Ψ.symm.injOn u.2 v.2 (Subtype.ext e))
    have ho := (Brouwer.isOpenMap_of_continuous_of_injective (E := Space) (F := Space) rfl
      continuous_id Function.injective_id
      (fun u : Ψ.target => by
        have : Nonempty Ψ.target := ⟨u⟩
        exact ⟨(Ψ.open_target.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val,
          by simp⟩)
      (fun y : Space => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) hf hfi).isOpen_range
    have hsub : range f ⊆ standardHandlebody g := range_subset_iff.2 fun u => (Ψ.symm u).2
    exact hx (interior_maximal hsub ho
      ⟨⟨Ψ x, Ψ.map_source hΨ⟩, congrArg Subtype.val (Ψ.left_inv hΨ)⟩)

/-- The lowered model surface of `(g, 0)` in space. -/
theorem mem_modelSurface_cap {q : Space} :
    q + vertical ∈ modelSurface g 0 ↔ q ∈ standardSurface g ∨
      (max |q 0| |q 1| = 1 ∧ q 2 ∈ Icc (-2) 0) ∨ (|q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 = -2) := by
  constructor
  · rintro ((⟨p, hp, e⟩ | ⟨hm, h2⟩) | ⟨p, hp, e⟩)
    · exact Or.inl (by rwa [← add_right_cancel e])
    · refine Or.inr (Or.inl ⟨by simpa [vertical] using hm, ?_⟩)
      have := abs_le.1 (by simpa [vertical] using h2 : |q 2 + 1| ≤ 1)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h0, h1, -, ⟨h2, -⟩ | ⟨i, -⟩⟩ := hp
      · refine Or.inr (Or.inr ?_)
        have e0 := congrArg (· 0) e
        have e1 := congrArg (· 1) e
        have e2 := congrArg (· 2) e
        simp [vertical] at e0 e1 e2
        exact ⟨e0 ▸ h0, e1 ▸ h1, by linarith⟩
      · exact i.elim0
  · rintro (h | ⟨hm, h2, h2'⟩ | ⟨h0, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
    · exact Or.inl (Or.inr ⟨by simpa [vertical] using hm,
        by simpa [vertical] using abs_le.2 ⟨by linarith, by linarith⟩⟩)
    · refine Or.inr ⟨q + 2 • vertical, ⟨by simpa [vertical] using h0,
        by simpa [vertical] using h1, by simp [vertical, h2],
        Or.inl ⟨by simp [vertical, h2], fun i => i.elim0⟩⟩, ?_⟩
      simp only [two_smul]
      abel

/-- The boundary of the handlebody is the lowered model surface. -/
theorem notMem_interior_standardHandlebody_iff {q : Space} (hq : q ∈ standardHandlebody g) :
    q ∉ interior (standardHandlebody g) ↔ q + vertical ∈ modelSurface g 0 := by
  rw [mem_modelSurface_cap]
  constructor
  · intro hn
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨hs, hside, hbot⟩ := hc
    obtain ⟨hx, hy, hz⟩ := hq
    have hc2 : ∀ i, Continuous (coreDistSq g i) := fun i => by
      unfold coreDistSq handleCoord; fun_prop
    have hO : ∀ i, coreDistSq g i q < (1 / 12) ^ 2 → 0 ≤ q 2 → False := fun i hi h2 => by
      refine hn (interior_maximal (t := {v : Space | coreDistSq g i v < (1 / 12) ^ 2 ∧
        -2 < v 2}) (fun v hv => ?_) ((isOpen_lt (hc2 i) continuous_const).and
        (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous))
        ⟨hi, by linarith⟩)
      have hd : |handleCoord g i v| ≤ 1 / 3 := by
        have h := hv.1
        unfold coreDistSq at h
        have := (abs_le.1 (abs_le_of_sq_le_sq (show (√(handleCoord g i v ^ 2 + v 2 ^ 2) - 1 / 4) ^ 2
          ≤ (1 / 12) ^ 2 by linarith [sq_nonneg (v 1)]) (by norm_num))).2
        linarith [(Real.sqrt_sq_eq_abs (handleCoord g i v)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (v 2))))]
      refine ⟨(abs_zero_lt_one (lt_of_le_of_lt hd (by norm_num))).le, ?_, ?_⟩
      · have : v 1 ^ 2 ≤ 1 := by
          have h := hv.1
          unfold coreDistSq at h
          nlinarith [sq_nonneg (√(handleCoord g i v ^ 2 + v 2 ^ 2) - 1 / 4)]
        exact (abs_le_one_iff_mul_self_le_one).2 (by linarith [sq (v 1)])
      · rcases le_total (v 2) 0 with h | h
        · exact Or.inl ⟨hv.2.le, h⟩
        · exact Or.inr ⟨h, i, hv.1.le⟩
    rcases hz with ⟨h1, h2⟩ | ⟨h2, i, hi⟩
    · have hne : q 2 ≠ -2 := fun e => hbot ⟨hx, hy, e⟩
      have hlt : max |q 0| |q 1| < 1 :=
        lt_of_le_of_ne (max_le hx hy) fun e => hside ⟨e, h1, h2⟩
      rcases h2.eq_or_lt with e | h2
      · obtain ⟨i, hi⟩ : ∃ i, coreDistSq g i q < (1 / 12) ^ 2 := by
          by_contra hall
          simp only [not_exists, not_lt] at hall
          exact hs ⟨hx, hy, e.ge, Or.inl ⟨e, hall⟩⟩
        exact hO i hi e.ge
      · have hsub : lowerBoxInterior ⊆ standardHandlebody g := fun v hv =>
          ⟨hv.1.le, hv.2.1.le, Or.inl ⟨hv.2.2.1.le, hv.2.2.2.le⟩⟩
        exact hn (interior_maximal hsub isOpen_lowerBoxInterior
          ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt,
            lt_of_le_of_ne h1 (Ne.symm hne), h2⟩)
    · rcases hi.eq_or_lt with e | hi
      · exact hs ⟨hx, hy, h2, Or.inr ⟨i, e⟩⟩
      · exact hO i hi h2
  · rintro (h | h)
    · exact (mem_boundary_standardHandlebody ⟨q, hq⟩).1
        (standardSurface_subset_boundary g ⟨⟨q, h⟩, rfl⟩)
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hint
    have hin : ∀ (l : Fin 3) (c : ℝ), |c| = 1 →
        q + (c * (r / 2)) • EuclideanSpace.single l 1 ∈ standardHandlebody g := fun l c hc => by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
        Real.norm_eq_abs, hc, PiLp.norm_single, norm_one, mul_one, one_mul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    rcases h with ⟨hm, -⟩ | ⟨-, -, h2⟩
    · obtain ⟨l, hl, hql⟩ : ∃ l : Fin 3, (l = 0 ∨ l = 1) ∧ |q l| = 1 := by
        rcases max_choice |q 0| |q 1| with e | e
        exacts [⟨0, Or.inl rfl, e.symm.trans hm⟩, ⟨1, Or.inr rfl, e.symm.trans hm⟩]
      have hmem := hin l (q l) hql
      have hb : |q l + q l * (r / 2)| ≤ 1 := by
        rcases hl with rfl | rfl
        exacts [by simpa using hmem.1, by simpa using hmem.2.1]
      rw [show q l + q l * (r / 2) = q l * (1 + r / 2) by ring, abs_mul, hql, one_mul,
        abs_of_pos (by linarith)] at hb
      linarith
    · have hmem := hin 2 (-1) (by simp)
      rcases hmem.2.2 with h | h
      · have := h.1; simp [h2] at this; linarith
      · have := h.1; simp [h2] at this; linarith

/-- A meridian bounds a disc in the handlebody. -/
theorem firstHomologyMap_handlebodyInclusion_meridianClass (i : Fin g) :
    firstHomologyMap (handlebodyInclusion g) (meridianClass i) = 0 := by
  let D : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ (1 / 12) ^ 2}
  have hD : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    simp only [D, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hu hv ⊢
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (u.1 - v.1)) (sq_nonneg (u.2 - v.2)))]
  have hmem : ∀ u : D, handlePoint i 0 u.1.1 (1 / 4 + u.1.2) ∈ standardHandlebody g := fun u => by
    have hu : u.1.1 ^ 2 + u.1.2 ^ 2 ≤ (1 / 12) ^ 2 := u.2
    have h1 := abs_le.1 (abs_le_of_sq_le_sq
      (show u.1.1 ^ 2 ≤ (1 / 12) ^ 2 by nlinarith) (by norm_num))
    have h2 := abs_le.1 (abs_le_of_sq_le_sq
      (show u.1.2 ^ 2 ≤ (1 / 12) ^ 2 by nlinarith) (by norm_num))
    refine ⟨abs_handlePoint_zero_le i (by simp) _ _, abs_le.2 ⟨?_, ?_⟩, Or.inr ⟨?_, i, ?_⟩⟩
    · show -1 ≤ u.1.1; linarith
    · show u.1.1 ≤ 1; linarith
    · show 0 ≤ 1 / 4 + u.1.2; linarith
    · rw [coreDistSq, handleCoord_handlePoint, sub_self, add_zero]
      show (√(0 ^ 2 + (1 / 4 + u.1.2) ^ 2) - 1 / 4) ^ 2 + u.1.1 ^ 2 ≤ _
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
      linarith
  let f : C(D, standardHandlebody g) :=
    ⟨fun u => ⟨_, hmem u⟩, Continuous.subtype_mk (by unfold handlePoint; fun_prop) _⟩
  have hfi : Function.Injective f := fun u v e => by
    have e' : handlePoint i 0 u.1.1 (1 / 4 + u.1.2) = handlePoint i 0 v.1.1 (1 / 4 + v.1.2) :=
      congrArg Subtype.val e
    refine Subtype.ext (Prod.ext (congrArg (· 1) e' : _) ?_)
    have h2 : 1 / 4 + u.1.2 = 1 / 4 + v.1.2 := congrArg (· 2) e'
    linarith
  have : CompactSpace D := by
    have hsub : D ⊆ Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) := fun u hu => by
      have hu' : u.1 ^ 2 + u.2 ^ 2 ≤ (1 / 12) ^ 2 := hu
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    exact isCompact_iff_compactSpace.1 (isCompact_Icc.of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) hsub)
  have : ContractibleSpace D := hD.contractibleSpace ⟨0, by simp [D]⟩
  have : Subsingleton (SingularHomology.integralH1 D) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  unfold meridianClass loopHomology
  refine (Hurewicz.loopClass_map _ (handlebodyInclusion g) _ _).trans ?_
  obtain ⟨x, hx⟩ := SingularHomology.integralH1.loopClass_mem_range_map
    (f.continuous.isClosedEmbedding hfi).isEmbedding
    (Path.map (x := (⟨meridianPoint i 0, meridianPoint_mem i 0⟩ : standardSurface g))
      (y := ⟨meridianPoint i 0, meridianPoint_mem i 0⟩)
      { toFun := fun t => ⟨meridianPoint i (2 * Real.pi * (t : ℝ)), meridianPoint_mem i _⟩
        continuous_toFun := ((continuous_meridianPoint i).comp (by fun_prop)).subtype_mk _
        source' := by simp
        target' := by simp [meridianPoint] } (handlebodyInclusion g).continuous)
    fun t => ⟨⟨(Real.sin (2 * Real.pi * t) / 12, Real.cos (2 * Real.pi * t) / 12), by
      simp only [D, mem_ofPred_eq]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]⟩, Subtype.ext rfl⟩
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact hx.symm

/-- **The handlebody is a cobordism from `F_g` to `F₀`.** -/
theorem exists_capCobordism (g : ℕ) :
    ∃ (M : Cobordism g 0) (e : M.carrier ≃ₜ standardHandlebody g),
      ∀ p, (e (M.param p) : Space) = p - vertical := by
  have := connectedSpace_standardHandlebody g
  have hV := isTopologicalManifold_standardHandlebody g
  have hmem : ∀ p ∈ modelSurface g 0, p - vertical ∈ standardHandlebody g := fun p hp => by
    have h := (mem_modelSurface_cap (g := g) (q := p - vertical)).1 (by rwa [sub_add_cancel])
    rcases h with h | ⟨hm, h2⟩ | ⟨h0, h1, h2⟩
    · exact standardSurface_subset_standardHandlebody g h
    · exact ⟨(le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le, Or.inl h2⟩
    · exact ⟨h0, h1, Or.inl ⟨h2.ge, by linarith⟩⟩
  let m : C(modelSurface g 0, standardHandlebody g) :=
    ⟨fun p => ⟨p.1 - vertical, hmem p p.2⟩, by fun_prop⟩
  have hr : range m = manifoldBoundary 3 (standardHandlebody g) := by
    ext x
    refine Iff.trans ?_ ((mem_boundary_standardHandlebody x).trans
      (notMem_interior_standardHandlebody_iff x.2)).symm
    constructor
    · rintro ⟨p, rfl⟩
      exact (sub_add_cancel p.1 vertical).symm ▸ p.2
    · exact fun h => ⟨⟨_, h⟩, Subtype.ext (add_sub_cancel_right x.1 vertical)⟩
  have hme : IsEmbedding m := by
    refine IsEmbedding.of_comp (g := Subtype.val) m.continuous continuous_subtype_val ?_
    exact (Homeomorph.subRight vertical).isEmbedding.comp IsEmbedding.subtypeVal
  have hor : Nonempty (TopManifold.Orientation 3 (standardHandlebody g)) := by
    have hg : IsOpenEmbedding
        ((manifoldInterior 3 (standardHandlebody g)).domRestrict Subtype.val) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have : range ((manifoldInterior 3 (standardHandlebody g)).domRestrict Subtype.val) =
          interior (standardHandlebody g) := by
        ext v
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩
          by_contra hn
          exact hx ((mem_boundary_standardHandlebody x).2 hn)
        · exact fun hv => ⟨⟨⟨v, interior_subset hv⟩, fun {_} hb =>
            (mem_boundary_standardHandlebody _).1 hb hv⟩, rfl⟩
      rw [this]
      exact isOpen_interior
    obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace ℤ 3
    obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq _ hg ν
    exact BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation
      (fun x => haveI : Nonempty (manifoldInterior 3 (standardHandlebody g)) := ⟨x⟩
        ⟨hg.toOpenPartialHomeomorph _, mem_univ x⟩) ρ
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation hV hme hr hor
  exact ⟨⟨standardHandlebody g, hV, inferInstance, inferInstance, o, m, hme, hr, ho⟩,
    Homeomorph.refl _, fun _ => rfl⟩

end FiniteTypeFoundations

end
