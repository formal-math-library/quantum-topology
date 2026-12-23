/-
An equivariant homeomorphism of hyperbolic space is homotopic to the identity, cusps adjoined.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.Hyperbolic.SiteCells.Segment
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Equivariant homeomorphisms and the cusp compactification

A homeomorphism of hyperbolic space commuting with the group maps deep horoballs at a parabolic
fixed point into deep horoballs at the same point, as the points outside the deep horoballs form
finitely many orbits of compact sets and the stabiliser of the point fixes no other. The segments
from its values to the points then give a homotopy to the identity on the cusp compactification.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_mapsTo_horoball`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_homotopic_id`
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups OnePoint unitInterval

namespace Hyperbolic.CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The points above a height in the upper half-space form a connected set. -/
theorem isPreconnected_setOf_lt_t {T : ℝ} (hT : 0 < T) :
    IsPreconnected {q : UpperHalfSpace | T < q.t} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have e : Subtype.val '' {q : UpperHalfSpace | T < q.t} = {p : ℂ × ℝ | T < p.2} := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hp => ⟨⟨p, hT.trans hp⟩, hp, rfl⟩⟩
  refine e.symm ▸ ?_
  exact (convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear T).isPreconnected

variable (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
  (F : UpperHalfSpace ≃ₜ UpperHalfSpace) (hF : ∀ γ ∈ S.Γ, ∀ x, F (γ x) = γ (F x))

include hΓ h hF in
/-- **Deep horoballs go into deep horoballs at the same point.** -/
theorem exists_mapsTo_horoball (p : S.Cusp) {A : SL(2, ℂ)} (hA : moebiusAtInfinity A ∞ = p.1) :
    ∃ B : SL(2, ℂ), moebiusAtInfinity B ∞ = p.1 ∧ MapsTo F (horoball B) (horoball A) := by
  let _ := cuspAction hΓ
  obtain ⟨c, hc, hball⟩ := exists_horoball_eq_of_infty_eq (hA.trans (h.coord_infty hΓ p).symm)
  set T := max c 1
  have hT : 0 < T := hc.trans_le (le_max_left c 1)
  have hsub : h.above hΓ T p ⊆ horoball A := by
    rw [hball]
    exact image_mono fun q hq => (le_max_left c 1).trans_lt hq
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix
    h.linearIndependent h.shift_meridian h.shift_longitude hK hcov (fun _ => T) fun _ => hT
  obtain ⟨hA₀, -⟩ := (h.exists_coord hΓ p).choose_spec
  set A₀ := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  obtain ⟨T', hT', hfar⟩ := S.exists_forall_lt_t_apply_notMem
    (by simpa using (h.linearIndependent i).ne_zero 0) (h.shift_meridian i)
    (hK'.image F.symm.continuous)
  have hT'0 : 0 < T' := one_pos.trans_le hT'
  have hin : h.above hΓ T' p ⊆ ⋃ q : S.Cusp, F ⁻¹' h.above hΓ T q := by
    rintro _ ⟨q, hq, rfl⟩
    set x := h.coord hΓ p • q with hx
    obtain ⟨γ, hγ, hmem | hmem⟩ := hcov' (F x)
    · refine (hfar q hq (γ * moebius A₀) (S.Γ.mul_mem hγ hA₀) ⟨_, hmem, ?_⟩).elim
      show F.symm (γ (F x)) = γ (A₀ • g i • q)
      rw [← hF γ hγ, F.symm_apply_apply, ← mul_smul]
      rfl
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      rw [horoball_mul_dilationMatrix] at hj
      obtain ⟨u, hu, hue⟩ := hj
      obtain ⟨A₁, hA₁⟩ := MonoidHom.mem_range.1 (hΓ (S.Γ.inv_mem hγ))
      have hA₁Γ : moebius A₁ ∈ S.Γ := hA₁ ▸ S.Γ.inv_mem hγ
      refine mem_iUnion.2 ⟨⟨_, h.isParabolicFixedPoint_centre hΓ hA₁Γ j⟩, ?_⟩
      show F x ∈ h.above hΓ T _
      rw [h.above_eq hΓ T (i := j) hA₁Γ rfl]
      refine ⟨u, hu, ?_⟩
      show (A₁ * g j) • u = F x
      rw [mul_smul, show g j • u = γ (F x) from hue]
      show moebius A₁ (γ (F x)) = F x
      rw [hA₁]
      exact γ.symm_apply_apply (F x)
  set x₀ := h.coord hΓ p • UpperHalfSpace.mk 0 (T' + 1) (by positivity)
  have hx₀ : x₀ ∈ h.above hΓ T' p := ⟨_, lt_add_one T', rfl⟩
  obtain ⟨q₀, hq₀⟩ := mem_iUnion.1 (hin hx₀)
  have hconn : h.above hΓ T' p ⊆ F ⁻¹' h.above hΓ T q₀ := by
    have hdisj : Disjoint (F ⁻¹' h.above hΓ T q₀)
        (⋃ (q) (_ : q ≠ q₀), F ⁻¹' h.above hΓ T q) := by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
      exact hq (h.eq_of_mem_above hΓ (le_max_right c 1) (le_max_right c 1) hxq hx)
    refine ((isPreconnected_setOf_lt_t hT'0).image (fun q => h.coord hΓ p • q)
      (continuous_const_smul _).continuousOn).subset_left_of_subset_union
      ((h.isOpen_above hΓ T q₀).preimage F.continuous)
      (isOpen_iUnion fun q => isOpen_iUnion fun _ =>
        (h.isOpen_above hΓ T q).preimage F.continuous) hdisj (fun x hx => ?_) ⟨x₀, hx₀, hq₀⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hin hx)
    by_cases e : q = q₀
    exacts [Or.inl (e ▸ hq), Or.inr (mem_iUnion₂.2 ⟨q, e, hq⟩)]
  set μ : S.Γ := ⟨moebius A₀, hA₀⟩ * m i * ⟨moebius A₀, hA₀⟩⁻¹
  have hμ : ∀ q, (μ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h.coord hΓ p • q) =
      h.coord hΓ p • UpperHalfSpace.shift (a i) q := fun q => by
    show moebius A₀ ((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((moebius A₀).symm ((A₀ * g i) • q))) = (A₀ * g i) • UpperHalfSpace.shift (a i) q
    rw [mul_smul A₀ (g i) q, show A₀ • g i • q = moebius A₀ (g i • q) from rfl,
      IsometryEquiv.symm_apply_apply, h.shift_meridian, mul_smul]
    rfl
  have hfix : μ • q₀ = q₀ := by
    refine h.eq_of_mem_above hΓ (T := T) (T' := T) (le_max_right c 1) (le_max_right c 1)
      (x := μ • F x₀) ((h.smul_mem_above hΓ T μ q₀ _).2 hq₀) ?_
    show (μ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (F x₀) ∈ _
    rw [← hF μ μ.2, hμ]
    exact hconn ⟨_, lt_add_one T', rfl⟩
  have hq : q₀ = p := Subtype.ext ((SiteCells.eq_of_shift_of_moebiusAtInfinity_eq
    (by simpa using (h.linearIndependent i).ne_zero 0)
    (fun q => (moebius_lift_apply hΓ μ _).trans (hμ q)) (congrArg Subtype.val hfix)).trans
      (h.coord_infty hΓ p))
  refine ⟨h.coord hΓ p * dilationMatrix T' hT'0,
    (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p), fun x hx => hsub ?_⟩
  rw [horoball_mul_dilationMatrix] at hx
  exact hq ▸ hconn hx

/-- The segments from the values of a map to the points, with the cusps fixed. -/
def homotopyFun (F : UpperHalfSpace → UpperHalfSpace) (z : I × CuspidalHalfSpace S.Γ) :
    CuspidalHalfSpace S.Γ :=
  Sum.elim (fun x => CuspidalHalfSpace.ofPoint (SiteCells.segmentPoint (F x) x z.1))
    CuspidalHalfSpace.ofCusp z.2

include hΓ h hF in
/-- The segments give a continuous map. -/
theorem continuous_homotopyFun : Continuous (homotopyFun (S := S) F) := by
  set j : I × UpperHalfSpace → I × CuspidalHalfSpace S.Γ :=
    Prod.map id CuspidalHalfSpace.ofPoint
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap CuspidalHalfSpace.isOpenEmbedding_ofPoint
  have hc : Continuous fun z : I × UpperHalfSpace =>
      SiteCells.segmentPoint (F z.2) z.2 z.1 :=
    SiteCells.continuous_segmentPoint (F.continuous.comp continuous_snd) continuous_snd
      continuous_fst
  refine continuous_generateFrom_iff.2 fun W hW => ?_
  have hWo : IsOpen W := TopologicalSpace.GenerateOpen.basic _ hW
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨s, x | p⟩ hz
  · have ho : IsOpen ((homotopyFun (S := S) F ∘ j) ⁻¹' W) :=
      (hWo.preimage CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous).preimage hc
    refine Filter.mem_of_superset (hj.isOpenMap _ ho |>.mem_nhds ⟨(s, x), hz, rfl⟩) ?_
    rintro _ ⟨z, hz', rfl⟩
    exact hz'
  · obtain ⟨A, hA, hAW⟩ := (CuspidalHalfSpace.isOpen_iff.1 hWo).2 p hz
    obtain ⟨B, hB, hBA⟩ := h.exists_mapsTo_horoball hΓ F hF p hA
    obtain ⟨C, hC, hCsub⟩ := exists_horoball_subset_inter (hA.trans hB.symm)
    refine Filter.mem_of_superset ((isOpen_univ.prod (CuspidalHalfSpace.isOpen_insert_horoball C p
      (hC.trans hB))).mem_nhds ⟨trivial, mem_insert _ _⟩) ?_
    rintro ⟨t, y⟩ ⟨-, rfl | ⟨u, hu, rfl⟩⟩
    · exact hz
    · exact hAW (SiteCells.segmentPoint_mem_horoball (hBA (hCsub hu).2) (hCsub hu).1 t)

include hΓ h hF in
/-- **An equivariant homeomorphism is homotopic to the identity on the compactification.** -/
theorem exists_homotopic_id :
    ∃ Φ : C(CuspCompactification S.Γ, CuspCompactification S.Γ),
      (∀ x, Φ (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) =
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint (F x))) ∧
      Φ.Homotopic (ContinuousMap.id _) := by
  let H : I × CuspCompactification S.Γ → CuspCompactification S.Γ := fun z =>
    Quot.lift (fun y => CuspCompactification.mk (homotopyFun F (z.1, y))) (fun y y' hy => by
      rcases y with x | p <;> rcases y' with x' | p'
      · obtain ⟨γ, hγ, rfl⟩ := hy
        obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
        refine Quot.sound ⟨moebius A, hγ, ?_⟩
        rw [hF _ hγ]
        exact (SiteCells.segmentPoint_smul A (F x) x z.1).symm
      · exact hy.elim
      · exact hy.elim
      · exact Quot.sound hy) z.2
  have hq : IsOpenQuotientMap (Prod.map id CuspCompactification.mk :
      I × CuspidalHalfSpace S.Γ → I × CuspCompactification S.Γ) :=
    IsOpenQuotientMap.id.prodMap ⟨CuspCompactification.surjective_mk,
      CuspCompactification.continuous_mk, CuspCompactification.isOpenMap_mk hΓ⟩
  have hH : Continuous H := hq.isQuotientMap.continuous_iff.2
    (CuspCompactification.continuous_mk.comp (h.continuous_homotopyFun hΓ F hF))
  refine ⟨⟨fun c => H (0, c), hH.comp (Continuous.prodMk_right _)⟩, fun x => ?_, ⟨?_⟩⟩
  · show CuspCompactification.mk (CuspidalHalfSpace.ofPoint _) = _
    rw [SiteCells.segmentPoint_zero]
  · exact {
      toFun := H
      continuous_toFun := hH
      map_zero_left := fun c => rfl
      map_one_left := fun c => by
        obtain ⟨y, rfl⟩ := CuspCompactification.surjective_mk c
        rcases y with x | p
        · show CuspCompactification.mk (CuspidalHalfSpace.ofPoint _) = _
          rw [SiteCells.segmentPoint_one]
          rfl
        · rfl }

end Hyperbolic.CompleteStructure.IsCuspCoordinates

end
