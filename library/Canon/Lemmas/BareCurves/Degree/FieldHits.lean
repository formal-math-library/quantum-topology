/-
The hits of a curve with the sheets of a field of directions, by its class.
-/
import Canon.Lemmas.BareCurves.Degree.Line
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# Hits with the sheets of a field of directions

A field of directions that is never opposite to a fixed vector can be turned into the constant field
of this vector.  The covectors of a curve are moved along, and its hits with the sheets of the field
do not change.

## Main results

* `BareCurves.map_map_sphereClass`: classes of spheres in pairs of spaces are natural.
* `BareCurves.exists_hits_hom`: the hits depend on the class of the curve only.
-/

open AlgebraicTopology JHolomorphic KnotContact Manifold Metric Set SkeinCount
open SkeinsOnBranes.Flat TopologicalSpace
open scoped RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Linear maps that turn a field of vectors into a constant one. -/
private theorem exists_turn {ξ : Space → Space} (hξ : Continuous ξ) {c : Space} (hc : c ≠ 0)
    (hξc : ∀ x, ∀ s ≤ (0 : ℝ), ξ x ≠ s • c) : ∃ A : ℝ → Space → Space →ₗ[ℝ] Space,
      Continuous (fun q : ℝ × Phase => A q.1 q.2.1 q.2.2) ∧ (∀ x, A 0 x = LinearMap.id) ∧
        (∀ x, A 1 x (ξ x) = c) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (A t x) := by
  let m (x : Space) : Space := ‖c‖ • ξ x + ‖ξ x‖ • c
  have hc0 := norm_pos_iff.2 hc
  have hξ0 (x) : 0 < ‖ξ x‖ := norm_pos_iff.2 fun h => hξc x 0 le_rfl (by rw [h, zero_smul])
  have hm (x) : 0 < ‖m x‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h => hξc x (-(‖c‖⁻¹ * ‖ξ x‖))
      (neg_nonpos.2 (by positivity)) ?_) 2
    rw [neg_smul, ← smul_smul, ← smul_neg, eq_inv_smul_iff₀ hc0.ne']
    exact eq_neg_of_add_eq_zero_left h
  have h0 (x) : ‖m x‖ ^ 2 = 2 * ‖c‖ * ⟪m x, ξ x⟫ ∧ ‖m x‖ ^ 2 = 2 * ‖ξ x‖ * ⟪m x, c⟫ := by
    simp only [m, norm_add_sq_real, norm_smul, norm_norm, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (ξ x) c]
    constructor <;> ring
  let l (x : Space) : Space →ₗ[ℝ] ℝ := ⟪m x, ξ x⟫⁻¹ • innerₛₗ ℝ (m x)
  have h1 (x) : 0 < ⟪m x, ξ x⟫ := pos_of_mul_pos_right ((hm x).trans_eq (h0 x).1) (by positivity)
  have h2 (x) : 0 < l x c := mul_pos (inv_pos.2 (h1 x))
    (pos_of_mul_pos_right ((hm x).trans_eq (h0 x).2) (by positivity))
  have hl (x) : l x (ξ x) = 1 := inv_mul_cancel₀ (h1 x).ne'
  refine ⟨fun t x => LinearMap.id + (t • l x).smulRight (c - ξ x), ?_, fun x => ?_, fun x => ?_,
    fun t ht x => (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
  · have h3 : Continuous fun q : ℝ × Phase => ⟪m q.2.1, ξ q.2.1⟫⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun q => (h1 _).ne'
    have h4 : Continuous fun q : ℝ × Phase => q.2.2 +
        (q.1 * (⟪m q.2.1, ξ q.2.1⟫⁻¹ * ⟪m q.2.1, q.2.2⟫)) • (c - ξ q.2.1) := by
      fun_prop
    exact h4
  · ext1 y
    simp
  · simp [hl]
  · have h3 : y + (t * l x y) • (c - ξ x) = 0 := hy
    have h4 := congrArg (l x) h3
    rw [map_add, map_smul, map_sub, hl, map_zero, smul_eq_mul] at h4
    have h5 : l x y * ((1 - t) + t * l x c) = 0 := by linear_combination h4
    have h6 : 0 < (1 - t) + t * l x c := by
      rcases ht.1.eq_or_lt with rfl | h
      · simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos h (h2 x))
    simpa [(mul_eq_zero.1 h5).resolve_right h6.ne'] using h3

/-- The hits with the sheets of a field of directions are those with the sheets of a constant field,
when the covectors are moved along. -/
private theorem sheetHits_turn {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {ξ : Space → Space} (hξ : Continuous ξ) {c : Space} (hc : c ≠ 0)
    {A : ℝ → Space → Space →ₗ[ℝ] Space} (hA : Continuous fun q : ℝ × Phase => A q.1 q.2.1 q.2.2)
    (hA0 : ∀ x, A 0 x = LinearMap.id) (hA1 : ∀ x, A 1 x (ξ x) = c)
    (hAi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (A t x)) {v : S → Phase}
    (hv : Continuous v) (hv0 : ∀ p, (v p).2 ≠ 0)
    (hvb : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ s : ℝ, (v p).2 ≠ s • ξ (v p).1) :
    sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) v =
      sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
        fun p => ((v p).1, A 1 (v p).1 (v p).2) := by
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  have hU (p) : p ∈ thickening (ball 0 (1 / 2)) ↔ ‖Homfly.shadow p‖ < 1 / 2 := by
    change Homfly.shadow p ∈ interior (ball 0 (1 / 2)) ↔ _
    rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
  -- the curve and both sheets at the time `t`
  let W := wall (thickening (ball (0 : ℂ) (1 / 2)))
  let b : W ⊕ W → Space := Sum.elim (fun w => discPoint (edgeInv w.1)) fun w =>
    discPoint (edgeInv w.1)
  let r : W ⊕ W → ℝ := Sum.elim (fun w => w.1.1 0) fun w => -w.1.1 0
  let F (t : ℝ) (p : S) : Phase := ((v p).1, A t (v p).1 (v p).2)
  let G (t : ℝ) (w : W ⊕ W) : Phase := (b w, r w • A t (b w) (ξ (b w)))
  have hb : Continuous b := by
    have h1 : Continuous fun w : W => discPoint (edgeInv w.1) :=
      (contMDiff_zeroSheet (ξ := fun _ => c) (fun p => (hU p).1) contDiff_const).continuous.fst
    exact h1.sumElim h1
  have hr : Continuous r := Continuous.sumElim (by fun_prop) (by fun_prop)
  have hF : Continuous fun q : ℝ × S => F q.1 q.2 := by fun_prop
  have hG : Continuous fun q : ℝ × (W ⊕ W) => G q.1 q.2 := by fun_prop
  have hG0 : G 0 = Sum.elim (zeroSheet ξ) (zeroSheet (-ξ)) := funext fun w => by
    rcases w with w | w <;> simp [G, b, r, hA0, zeroSheet]
  have hG1 : G 1 = Sum.elim (zeroSheet fun _ => c) (zeroSheet fun _ => -c) := funext fun w => by
    rcases w with w | w <;> simp [G, b, r, hA1, zeroSheet]
  have hF0 : F 0 = v := funext fun p => by simp [F, hA0]
  -- the hits do not depend on the time, and they form a compact set
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hFG {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p w) :
      F t p = G t w ↔ (v p).1 = b w ∧ (v p).2 = r w • ξ (b w) := by
    refine Prod.ext_iff.trans (and_congr_right fun h => ?_)
    change A t (v p).1 (v p).2 = r w • A t (b w) (ξ (b w)) ↔ _
    rw [h, ← map_smul, (hAi t ht _).eq_iff]
  have hset {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      hitSet univ (phaseRoom ∘ F t) (phaseRoom ∘ G t) = {q | F 1 q.1 = G 1 q.2} := by
    ext ⟨p, w⟩
    have h1 : F t p = G t w ↔ F 1 p = G 1 w := (hFG ht p w).trans (hFG h01 p w).symm
    refine ⟨fun h => h1.1 (T.injective (by simpa [hT] using h.2.2)), fun h => ⟨⟨trivial, ?_⟩, ?_,
      congrArg phaseRoom (h1.2 h)⟩⟩
    all_goals obtain ⟨h2, h3⟩ := (hFG h01 p w).1 h
    · by_contra h4
      exact hvb p (((𝓡∂ 2).compl_interior (M := S)).subset h4) _ (h2 ▸ h3)
    · by_contra h4
      obtain ⟨m, rfl⟩ := ((isBoundary_wallEdge _).sumMap (isBoundary_wallEdge _)).2.2.1.superset
        (((𝓡∂ 4).compl_interior (M := W ⊕ W)).subset h4)
      have h5 (m) : (wallEdge (thickening (ball (0 : ℂ) (1 / 2))) m).1.1 0 = 0 :=
        congrFun (edgeLinear_apply _) 0
      refine hv0 p (h3.trans ?_)
      rcases m with m | m <;> simp [r, h5]
  have hc1 : IsCompact {q : S × (W ⊕ W) | F 1 q.1 = G 1 q.2} := by
    have h1 : IsProperMap (G 1) := by
      rw [hG1]
      exact TopologicalFour.HalfSpaceModels.isProperMap_sumElim
        (isProperMap_zeroSheet (fun p => (hU p).1) (fun p => (hU p).2) contDiff_const fun _ => hc)
        (isProperMap_zeroSheet (fun p => (hU p).1) (fun p => (hU p).2) contDiff_const
          fun _ => neg_ne_zero.2 hc)
    refine (isCompact_univ.prod (h1.isCompact_preimage
      (isCompact_range (f := F 1) (by fun_prop)))).of_isClosed_subset
        (isClosed_eq (by fun_prop) (by fun_prop)) fun q hq => ⟨trivial, q.1, hq⟩
  have hfc (t) : ContinuousOn (phaseRoom ∘ F t) univ := by
    simp only [← hT]
    fun_prop
  have hgc (t) : Continuous (phaseRoom ∘ G t) := by
    simp only [← hT]
    fun_prop
  obtain ⟨n, hn⟩ := exists_hasHits (f := phaseRoom ∘ F 0) (g := phaseRoom ∘ G 0)
    (o := (halfOrientation.restrictOpens W).sum (halfOrientation.restrictOpens W)) isOpen_univ
      (hfc 0) (hgc 0) (hset ⟨le_rfl, zero_le_one⟩ ▸ hc1)
  have h1 := hn.of_homotopy (f := fun t => phaseRoom ∘ F t) (g := fun t => phaseRoom ∘ G t)
    isOpen_univ (by simp only [← hT]; fun_prop) (by simp only [← hT]; fun_prop) (by
      convert isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hc1 using 1
      ext q
      exact and_congr_right fun h => Set.ext_iff.1 (hset h) q.2)
  have h2 := hn.hitNumber_eq isOpen_univ (hfc 0) (hgc 0)
  have h3 := h1.hitNumber_eq isOpen_univ (hfc 1) (hgc 1)
  rw [hG0, hF0] at h2
  rw [hG1] at h3
  exact h2.trans h3.symm

/-- Classes of spheres in pairs of spaces are natural. -/
theorem map_map_sphereClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {L : Set Y}
    {L' : Set Z} (f : C(Y, Z)) (hf : MapsTo f L L') {P : OnePoint ℂ → Y} (hP : Continuous P) :
    (relativeHomology.map ℤ f (subset_univ L) (subset_univ L') (mapsTo_univ _ _) hf 2).hom
        ((relativeHomology.map ℤ (ContinuousMap.id Y) (subset_univ ∅) (subset_univ L)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) =
      (relativeHomology.map ℤ (ContinuousMap.id Z) (subset_univ ∅) (subset_univ L')
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass (f ∘ P)) := by
  rw [← map_sphereClass f hP]
  have h := relativeHomology.map_comp_map_eq ℤ (ContinuousMap.id Y) f f (ContinuousMap.id Z) rfl
    (subset_univ ∅) (subset_univ L) (subset_univ ∅) (subset_univ L') (mapsTo_univ _ _)
    (mapsTo_empty _ _) (mapsTo_univ _ _) hf (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _)
    (mapsTo_empty _ _) 2
  exact congrArg (fun φ => φ.hom (sphereClass P)) h

/-- **The hits with the sheets of a field of directions** depend on the class of the curve only.
The sphere of covectors of length one has two hits. -/
theorem exists_hits_hom {U : Opens Phase} (hU : ∀ q, q ∈ U ↔ q.2 ≠ 0) {ξ : Space → Space}
    (hξ : Continuous ξ) {c : Space} (hc : c ≠ 0) (hξc : ∀ x, ∀ s ≤ (0 : ℝ), ξ x ≠ s • c) :
    ∃ a : relativeHomology ℤ (univ : Set U) {q | ∀ s : ℝ, q.1.2 ≠ s • ξ q.1.1} (subset_univ _) 2 →+
        ℤ,
      (∀ P : OnePoint ℂ → U, Continuous P →
        (∀ z, (P z).1 = (0, !₂[-sphereVector z 0, sphereVector z 1, -sphereVector z 2])) →
        a ((relativeHomology.map ℤ (ContinuousMap.id U) (subset_univ ∅) (subset_univ _)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = 2) ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (v : S → U) (A), HasClass _ v A →
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ))
          (fun p => (v p).1) = a A := by
  obtain ⟨A, hA, hA0, hA1, hAi⟩ := exists_turn hξ hc hξc
  obtain ⟨a, ha, ha'⟩ := exists_line_hom (Q := ⟨{y | y ≠ 0}, isOpen_ne⟩) (fun _ => Iff.rfl) hc
  have hne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (q : U) : A t q.1.1 q.1.2 ≠ 0 :=
    (map_ne_zero_iff _ (hAi t ht _)).2 ((hU _).1 q.2)
  let R : C(U, (⟨{y | y ≠ 0}, isOpen_ne⟩ : Opens Space)) :=
    ⟨fun q => ⟨A 1 q.1.1 q.1.2, hne ⟨zero_le_one, le_rfl⟩ q⟩, by fun_prop⟩
  have hR : MapsTo R {q | ∀ s : ℝ, q.1.2 ≠ s • ξ q.1.1} {y | ∀ s : ℝ, y.1 ≠ s • c} :=
    fun q hq s h => hq s (hAi 1 ⟨zero_le_one, le_rfl⟩ q.1.1 (by rw [map_smul, hA1]; exact h))
  refine ⟨a.comp (relativeHomology.map ℤ R (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hR
    2).hom.toAddMonoidHom, fun P hP hPz => ?_, fun S _ _ _ _ v B hB => ?_⟩
  · refine (congrArg a (map_map_sphereClass R hR hP)).trans ?_
    let H (t : unitInterval) (z : OnePoint ℂ) : (⟨{y | y ≠ 0}, isOpen_ne⟩ : Opens Space) :=
      ⟨A t (P z).1.1 (P z).1.2, hne t.2 _⟩
    have hH : Continuous fun q : unitInterval × OnePoint ℂ => H q.1 q.2 := by fun_prop
    refine Eq.trans ?_ (ha (H 0) (by fun_prop) fun z => ?_)
    · exact congrArg (fun x => a ((relativeHomology.map ℤ _ _ _ _ _ 2).hom x))
        (sphereClass_eq_of_homotopy hH).symm
    · simp [H, hA0, hPz]
  · have h1 := hB.map R hR
    obtain ⟨hv, hvb, -⟩ := hB
    exact (sheetHits_turn hξ hc hA hA0 hA1 hAi (v := fun p => (v p).1) (by fun_prop)
      (fun p => (hU _).1 (v p).2) hvb).trans (ha' S (fun p => (v p).1.1) (R ∘ v) _ (by fun_prop) h1)

end BareCurves
