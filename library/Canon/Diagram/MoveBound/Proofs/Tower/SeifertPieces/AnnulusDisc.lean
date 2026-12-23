/-
An annulus of space coned at one rim to a straightened disc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscStraighten
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscTriangles
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An annulus capped at one rim

The cone over one rim of a polyhedral annulus of space, in one dimension higher, caps it to a
polyhedral disc.  So the capped annulus is straightened to a triangle, the other rim going to the
boundary, with boundedly many pieces.

## Main definitions

* `LowDimensionalTopology.Tower.annulusRim`, `LowDimensionalTopology.Tower.cappedAnnulus`.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_cappedAnnulus`: the capped annulus is a disc.
* `LowDimensionalTopology.Tower.exists_isStraightened_cappedAnnulus`: **the straightened cap**.
-/

open Set Metric Topology Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The points of an annulus at height `v`. -/
def annulusRim {A : Set (EuclideanSpace ℝ (Fin 3))} (e : A ≃ₜ Circle × unitInterval)
    (v : unitInterval) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Subtype.val '' {x : A | (e x).2 = v}

/-- The annulus at height zero with the cone over its rim of height one. -/
def cappedAnnulus {A : Set (EuclideanSpace ℝ (Fin 3))} (e : A ≃ₜ Circle × unitInterval) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ '' A ∪ coneSet (annulusRim e 1)

variable {A : Set (EuclideanSpace ℝ (Fin 3))} (e : A ≃ₜ Circle × unitInterval)

/-- A rim lies in the annulus. -/
theorem annulusRim_subset (v : unitInterval) : annulusRim e v ⊆ A :=
  image_subset_iff.2 fun x _ => x.2

/-- **The capped annulus is a disc**, the free rim going to the circle. -/
theorem exists_homeomorph_cappedAnnulus :
    ∃ E : cappedAnnulus e ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Subtype.val '' {p | ‖(E p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ '' annulusRim e 0 := by
  let pt : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (e.symm (p.1, projIcc 0 1 zero_le_one (2 - p.2)) : EuclideanSpace ℝ (Fin 3))
  have hpt : Continuous pt := by fun_prop
  let G : Circle × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p =>
    if 1 ≤ p.2 then (pt p, 0) else conePoint (pt (p.1, 1), p.2)
  have hG : Continuous G := by
    refine Continuous.if_le (hpt.prodMk continuous_const) (continuous_conePoint.comp
      ((hpt.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
      continuous_const continuous_snd fun p hp => ?_
    simp only [conePoint, ← hp, one_smul, sub_self, pt]
  let q : Circle × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    (p.2 / 2) • Complex.orthonormalBasisOneI.repr (p.1 : ℂ)
  have hq : Continuous q := by
    refine (continuous_snd.div_const 2).smul ?_
    exact Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hnorm : ∀ p : Circle × ℝ, 0 ≤ p.2 → ‖q p‖ = p.2 / 2 := fun p hp => by
    simp [q, norm_smul, Circle.norm_coe, abs_of_nonneg hp]
  set S : Set (Circle × ℝ) := univ ×ˢ Icc 0 2
  have hS : IsCompact S := isCompact_univ.prod isCompact_Icc
  have hrim1 : ∀ z : Circle, pt (z, 1) ∈ annulusRim e 1 := fun z => by
    refine ⟨_, ?_, rfl⟩
    rw [mem_ofPred_eq, Homeomorph.apply_symm_apply]
    exact Subtype.ext (by norm_num [projIcc_of_mem])
  have hGS : G '' S = cappedAnnulus e := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      by_cases h : 1 ≤ p.2
      · exact .inl ⟨pt p, (e.symm _).2, by simp [G, h]⟩
      · exact .inr ⟨(pt (p.1, 1), p.2), ⟨hrim1 _, hp.2.1, le_of_not_ge h⟩, by simp [G, h]⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨⟨x, c⟩, ⟨⟨y, hy, rfl⟩, hc⟩, rfl⟩)
      · set u := (e ⟨x, hx⟩).2
        refine ⟨((e ⟨x, hx⟩).1, 2 - (u : ℝ)), ⟨trivial, by linarith [u.2.2], by linarith [u.2.1]⟩,
          ?_⟩
        simp only [G, if_pos (show (1 : ℝ) ≤ 2 - u by linarith [u.2.2]), pt]
        simp [u]
      · have hy' : e.symm ((e y).1, (1 : unitInterval)) = y := by
          rw [← show (e y).2 = 1 from hy]; simp
        have hp : pt ((e y).1, 1) = y := by
          simp only [pt, show (projIcc 0 1 zero_le_one (2 - 1 : ℝ)) = (1 : unitInterval) from
            Subtype.ext (by norm_num [projIcc_of_mem]), hy']
        refine ⟨((e y).1, c), ⟨trivial, hc.1, by linarith [hc.2]⟩, ?_⟩
        rcases hc.2.lt_or_eq with h | rfl
        · simp [G, not_le.2 h, hp]
        · simp [G, hp, conePoint]
  -- one fibre, the apex over the centre
  have hptinj : ∀ p ∈ S, ∀ p' ∈ S, 1 ≤ p.2 → 1 ≤ p'.2 → pt p = pt p' → p = p' :=
    fun p hp p' hp' h h' he => by
      have := e.symm.injective (Subtype.ext he)
      rw [Prod.mk.injEq] at this
      refine Prod.ext this.1 ?_
      have h2 := congrArg Subtype.val this.2
      rw [projIcc_of_mem _ ⟨by linarith [hp.2.2], by linarith⟩,
        projIcc_of_mem _ ⟨by linarith [hp'.2.2], by linarith⟩] at h2
      linarith [h2]
  have hfib : ∀ p ∈ S, ∀ p' ∈ S, G p = G p' ↔ q p = q p' := by
    intro p hp p' hp'
    have hpq : q p = q p' ↔ p.2 = p'.2 ∧ (p.2 = 0 ∨ p.1 = p'.1) := by
      refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
      · have h₁ : p.2 = p'.2 := by
          have := congrArg norm h
          rw [hnorm p hp.2.1, hnorm p' hp'.2.1] at this
          linarith
        refine ⟨h₁, or_iff_not_imp_left.2 fun h0 => ?_⟩
        simp only [q, ← h₁] at h
        exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective
          (smul_right_injective _ (div_ne_zero h0 two_ne_zero) h))
      · rcases h₂ with h | h
        · simp [q, ← h₁, h]
        · simp [q, ← h₁, h]
    rw [hpq]
    constructor
    · intro h
      have h2 := congrArg Prod.snd h
      by_cases a : 1 ≤ p.2 <;> by_cases a' : 1 ≤ p'.2 <;>
        simp only [G, if_pos, if_neg, a, a', not_false_eq_true, conePoint] at h h2
      · obtain rfl := hptinj p hp p' hp' a a' (congrArg Prod.fst h)
        exact ⟨rfl, .inr rfl⟩
      · exact absurd h2 (by intro e; linarith)
      · exact absurd h2 (by intro e; linarith)
      · have hc : p.2 = p'.2 := by linarith
        refine ⟨hc, or_iff_not_imp_left.2 fun h0 => ?_⟩
        have := smul_right_injective _ h0 (by simpa [← hc] using congrArg Prod.fst h :
          p.2 • pt (p.1, 1) = p.2 • pt (p'.1, 1))
        exact (Prod.mk.inj (hptinj (p.1, 1) ⟨trivial, zero_le_one, one_le_two⟩ (p'.1, 1)
          ⟨trivial, zero_le_one, one_le_two⟩ le_rfl le_rfl this)).1
    · rintro ⟨h₁, h₂ | h₂⟩
      · simp [G, ← h₁, h₂, conePoint, not_le.2 (one_pos (α := ℝ))]
      · rw [Prod.ext h₂ h₁]
  have hqS : q '' S = closedBall 0 1 := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff, hnorm p hp.2.1]
      linarith [hp.2.2]
    · rw [mem_closedBall_zero_iff] at hy
      set z : ℂ := Complex.orthonormalBasisOneI.repr.symm y
      have hz : ‖z‖ = ‖y‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map y
      refine ⟨(Circle.exp z.arg, 2 * ‖y‖), ⟨trivial, by positivity, by linarith⟩, ?_⟩
      have : ((2 * ‖y‖) / 2) • (Circle.exp z.arg : ℂ) = z := by
        rw [Circle.coe_exp, mul_div_cancel_left₀ _ two_ne_zero, ← hz, Complex.real_smul,
          Complex.norm_mul_exp_arg_mul_I]
      rw [show q (Circle.exp z.arg, 2 * ‖y‖) = Complex.orthonormalBasisOneI.repr
        (((2 * ‖y‖) / 2) • (Circle.exp z.arg : ℂ)) from (map_smul _ _ _).symm, this]
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply y
  -- the map that q makes of G
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) × ℝ := fun y =>
    G (Function.invFunOn q S y)
  have hh : ∀ p ∈ S, h (q p) = G p := fun p hp =>
    (hfib _ (Function.invFunOn_mem ⟨p, hp, rfl⟩) p hp).2 (Function.invFunOn_eq ⟨p, hp, rfl⟩)
  have hhc : ContinuousOn h (closedBall 0 1) :=
    hqS ▸ continuousOn_image_of_comp hS hq.continuousOn (hG.continuousOn.congr hh)
  have hhm : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, h y ∈ cappedAnnulus e :=
    fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hqS.superset hy
      rw [hh p hp, ← hGS]
      exact mem_image_of_mem G hp
  let H : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → cappedAnnulus e := fun y =>
    ⟨h y, hhm y y.2⟩
  have hHb : Function.Bijective H := by
    refine ⟨fun y y' he => Subtype.ext ?_, fun x => ?_⟩
    · obtain ⟨p, hp, hpy⟩ := hqS.superset y.2
      obtain ⟨p', hp', hpy'⟩ := hqS.superset y'.2
      have he' : h y = h y' := congrArg Subtype.val he
      rw [← hpy, ← hpy', hh p hp, hh p' hp', hfib p hp p' hp', hpy, hpy'] at he'
      exact he'
    · obtain ⟨p, hp, hpx⟩ := hGS.superset x.2
      exact ⟨⟨q p, hqS ▸ mem_image_of_mem q hp⟩, Subtype.ext ((hh p hp).trans hpx)⟩
  let Φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ cappedAnnulus e :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hHb)
      (hhc.domRestrict.subtype_mk _)
  refine ⟨Φ.symm, ?_⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rw [mem_ofPred_eq, Homeomorph.symm_apply_apply] at hx
    obtain ⟨p, hp, hpy⟩ := hqS.superset y.2
    have h2 : p.2 = 2 := by rw [← hpy, hnorm p hp.2.1] at hx; linarith
    refine ⟨pt p, ⟨e.symm _, ?_, rfl⟩, ?_⟩
    · rw [mem_ofPred_eq, Homeomorph.apply_symm_apply]
      exact Subtype.ext (by simp [h2])
    · show _ = h y
      rw [← hpy, hh p hp]
      simp [G, h2]
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    set p : Circle × ℝ := ((e y).1, 2)
    have hp : p ∈ S := ⟨trivial, by norm_num [p], le_rfl⟩
    have hpy : pt p = y := by
      simp only [pt, p, show (projIcc 0 1 zero_le_one (2 - 2 : ℝ)) = (e y).2 from by
        rw [show (e y).2 = 0 from hy]; exact Subtype.ext (by norm_num [projIcc_of_mem])]
      simp
    refine ⟨Φ ⟨q p, hqS ▸ mem_image_of_mem q hp⟩, ?_, ?_⟩
    · rw [mem_ofPred_eq, Homeomorph.symm_apply_apply, hnorm p hp.2.1]
      norm_num [p]
    · show h (q p) = _
      rw [hh p hp]
      simp [G, p] at hpy ⊢
      exact hpy

/-- **The straightened cap**: the capped annulus of a polyhedral annulus with polyhedral rim is
straightened to a triangle, the free rim to its boundary, with boundedly many pieces. -/
theorem exists_isStraightened_cappedAnnulus {t : ℕ} (hA : IsPolyhedronWith t A)
    (hR : IsPolyhedronWith t (annulusRim e 1)) :
    ∃ b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ),
      IsStraightened (3 ^ (24 * 16 ^ ((2 * (2 * t * 160) + 1) ^ 4 + 1) ^ 5)) b (cappedAnnulus e)
        (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ '' annulusRim e 0) := by
  classical
  obtain ⟨n, hn, T₀, hT₀⟩ := hA
  obtain ⟨n', hn', T₁, hT₁⟩ := hR
  set ι := LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  let S : Fin n ⊕ Fin n' → Finset (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    Sum.elim (fun i => (Finset.univ.image (T₀ i)).image ι)
      fun i => insert (coneApex _) ((Finset.univ.image (T₁ i)).image ι)
  have hS : ∀ j, (S j).card ≤ 5 := by
    rintro (i | i)
    · exact (Finset.card_image_le.trans Finset.card_image_le).trans (by simp)
    · refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := Finset.univ.image (T₁ i)) (f := ι)
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := T₁ i)
      simp at this ⊢
      omega
  obtain ⟨T, hcard, hT, hint, hun, -, -⟩ := exists_complex_of_hulls S hS
    (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin 3) × ℝ →ᵃ[ℝ] ℝ))
  have hD : ⋃ j, convexHull ℝ (S j : Set _) = cappedAnnulus e := by
    rw [iUnion_sum, cappedAnnulus]
    congr 1
    · rw [hT₀, image_iUnion]
      refine iUnion_congr fun i => ?_
      simp only [S, Sum.elim_inl, Finset.coe_image, Finset.coe_univ, image_univ]
      exact (ι.image_convexHull _).symm
    · ext x
      simp only [mem_iUnion, S, Sum.elim_inr, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
        image_univ, coneSet, hT₁]
      constructor
      · rintro ⟨i, hx⟩
        have hx' : x ∈ convexHull ℝ (insert (coneApex _) (ι '' (Finset.univ.image (T₁ i) :
            Finset (EuclideanSpace ℝ (Fin 3))))) := by simpa [image_univ] using hx
        rcases eq_apex_or_of_mem_hull hx' with rfl | ⟨c, hc, y, hy, rfl⟩
        · exact ⟨(T₁ i 0, 0), ⟨mem_iUnion.2 ⟨i, subset_convexHull ℝ _ (mem_range_self 0)⟩,
            left_mem_Icc.2 zero_le_one⟩, by simp [conePoint, coneApex]⟩
        · exact ⟨(y, c), ⟨mem_iUnion.2 ⟨i, by simpa [image_univ] using hy⟩, hc.1.le, hc.2⟩, rfl⟩
      · rintro ⟨⟨y, c⟩, ⟨hy, hc⟩, rfl⟩
        obtain ⟨i, hy⟩ := mem_iUnion.1 hy
        refine ⟨i, ?_⟩
        have := mk_mem_hull (s := Finset.univ.image (T₁ i)) hc (y := y) (by simpa using hy)
        simpa [image_univ, ι, conePoint] using this
  obtain ⟨E, hE⟩ := exists_homeomorph_cappedAnnulus e
  obtain ⟨T', hT', hdisc, hU, hb⟩ := exists_discTriangles
    (fun s hs => ⟨(hT s hs).1, (hT s hs).2.2.1, (hT s hs).2.2.2.1⟩) hint
    ((Homeomorph.setCongr (hun.symm.trans hD)).trans E)
  obtain ⟨b, hst⟩ := exists_isStraightened_disc hdisc (g := id)
    (fun s hs => (hT s (hT' hs)).2.2.1) fun s hs u hu => by
      simpa using hint s (hT' hs) u (hT' hu)
  simp only [image_id, hU, hb] at hst
  refine ⟨b, ?_⟩
  have hU' := hun.symm.trans hD
  have hrim : Subtype.val '' {x | ‖(((Homeomorph.setCongr hU').trans E) x :
      EuclideanSpace ℝ (Fin 2))‖ = 1} = ι '' annulusRim e 0 := by
    rw [← hE]
    refine subset_antisymm ?_ ?_ <;> rintro _ ⟨⟨y, hy⟩, hy1, rfl⟩
    · exact ⟨⟨y, hU'.subset hy⟩, hy1, rfl⟩
    · exact ⟨⟨y, hU'.superset hy⟩, hy1, rfl⟩
  rw [hrim, hU'] at hst
  refine hst.mono ?_
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) = 4 := by simp
  rw [hd] at hcard ⊢
  refine Nat.pow_le_pow_right three_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by norm_num) ((Finset.card_le_card hT').trans (hcard.trans ?_))))
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero]
  gcongr
  omega
  all_goals norm_num

end LowDimensionalTopology.Tower
