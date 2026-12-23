/-
The Euler characteristic of a surface after surgery along a band.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Band
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# Surgery along a band lowers the Euler characteristic by one

Inside the chart two half discs become one disc, and outside the core nothing changes.

## Main results

* `Canon.SurgeryBand.hasEulerChar_surface`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open BandModel

/-- Two separate contractible plane pieces have Euler characteristic two. -/
private theorem hasEulerChar_ends {J : Set ℝ}
    (h : ∀ c : ℝ, HasEulerChar ↥{p : EuclideanHalfSpace 3 | p.1 1 = c ∧ radiusSq p.1 ∈ J} 1) :
    HasEulerChar
      ↥{p : EuclideanHalfSpace 3 | (p.1 1 = 0 ∨ p.1 1 = 1) ∧ radiusSq p.1 ∈ J} 2 := by
  set E : Set (EuclideanHalfSpace 3) := {p | (p.1 1 = 0 ∨ p.1 1 = 1) ∧ radiusSq p.1 ∈ J}
  let U : Set E := {p | p.1.1 1 < 1 / 2}
  let V : Set E := {p | 1 / 2 < p.1.1 1}
  have hc : Continuous fun p : E => p.1.1 1 := by fun_prop
  have part : ∀ (c : ℝ) (W : Set E), (c = 0 ∨ c = 1) → (∀ p : E, p ∈ W ↔ p.1.1 1 = c) →
      HasEulerChar W 1 := fun c W hc hW => (h c).of_homeomorph
    { toFun := fun p => ⟨⟨p.1, by rw [p.2.1]; exact hc, p.2.2⟩, (hW _).2 p.2.1⟩
      invFun := fun p => ⟨p.1.1, (hW _).1 p.2, p.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine HasEulerChar.of_disjoint (U := U) (V := V) (a := 1) (b := 1)
    (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc) ?_ ?_
    (part 0 U (.inl rfl) fun p => ?_) (part 1 V (.inr rfl) fun p => ?_)
  · refine eq_univ_of_forall fun p => ?_
    rcases p.2.1 with h | h <;> simp [U, V, h]
  · exact disjoint_left.2 fun p (h1 : p.1.1 1 < 1 / 2) h2 => lt_asymm h1 h2
  · constructor
    · intro (h : p.1.1 1 < 1 / 2)
      exact p.2.1.resolve_right fun h' => by linarith
    · intro h
      show p.1.1 1 < 1 / 2
      rw [h]; norm_num
  · constructor
    · intro (h : 1 / 2 < p.1.1 1)
      exact p.2.1.resolve_left fun h' => by linarith
    · intro h
      show 1 / 2 < p.1.1 1
      rw [h]; norm_num

/-- A half disc is contractible. -/
private theorem hasEulerChar_halfDisc (c : ℝ) :
    HasEulerChar ↥{p : EuclideanHalfSpace 3 | p.1 1 = c ∧ radiusSq p.1 ∈ Iio (1 : ℝ)} 1 := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 ≤ v 0 ∧ v 1 = c ∧ radiusSq v < 1}
  have hconv : Convex ℝ K := by
    intro v hv w hw a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (a • v + b • w) 0
      simpa using add_nonneg (mul_nonneg ha hv.1) (mul_nonneg hb hw.1)
    · simp [hv.2.1, hw.2.1, ← add_mul, hab]
    · obtain rfl : b = 1 - a := by linarith
      have h1 := hv.2.2
      have h2 := hw.2.2
      simp only [radiusSq] at h1 h2
      simp [radiusSq]
      have : a * (v 0 ^ 2 + v 2 ^ 2) + (1 - a) * (w 0 ^ 2 + w 2 ^ 2) < 1 := by
        rcases ha.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hb]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v 0 - w 0)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v 2 - w 2))]
  have : ContractibleSpace K := hconv.contractibleSpace
    ⟨!₂[0, c, 0], by simp, by simp, by simp [radiusSq]⟩
  exact hasEulerChar_of_contractible.of_homeomorph
    (X := K)
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- Half an annulus is contractible. -/
private theorem hasEulerChar_halfAnnulus (c : ℝ) :
    HasEulerChar ↥{p : EuclideanHalfSpace 3 | p.1 1 = c ∧ radiusSq p.1 ∈ Ioo (1 / 2 : ℝ) 1} 1 := by
  obtain ⟨φ⟩ := nonempty_sheet_homeomorph c (J := Ioo (1 / 2 : ℝ) 1)
    fun r hr => one_half_pos.trans hr.1
  have h1 : ContractibleSpace (Ioo (1 / 2 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  have h2 : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by norm_num))
  exact hasEulerChar_of_contractible.of_homeomorph φ.symm

namespace SurgeryBand

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {S : Set M} (B : SurgeryBand S)

omit [T2Space M] in
/-- A part of a set inside the chart is its image there. -/
private theorem hasEulerChar_part {A W : Set M} {T : Set (EuclideanHalfSpace 3)}
    (hW : W ⊆ B.chart.source) (hT : T ⊆ B.chart.target)
    (hAT : ∀ x ∈ B.chart.source, x ∈ A ∧ x ∈ W ↔ B.chart x ∈ T) {a : ℤ}
    (h : HasEulerChar T a) : HasEulerChar (Subtype.val ⁻¹' W : Set A) a :=
  h.of_homeomorph
    { toFun := fun p =>
        have hm := (hAT _ (B.chart.map_target (hT p.2))).2 (by rw [B.chart.right_inv (hT p.2)]; exact p.2)
        ⟨⟨B.chart.symm p, hm.1⟩, hm.2⟩
      invFun := fun x => ⟨B.chart x.1, (hAT _ (hW x.2)).1 ⟨x.1.2, x.2⟩⟩
      left_inv := fun p => Subtype.ext (B.chart.right_inv (hT p.2))
      right_inv := fun x => Subtype.ext (Subtype.ext (B.chart.left_inv (hW x.2)))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact B.chart.continuousOn_symm.comp_continuous continuous_subtype_val fun p => hT p.2
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact B.chart.continuousOn.comp_continuous (by fun_prop) fun x => hW x.2 }

/-- Surgery along a band lowers the Euler characteristic by one. -/
theorem hasEulerChar_surface {a : ℤ} (ha : HasEulerChar S a) :
    HasEulerChar B.surface (a - 1) := by
  have hsub : ∀ J : Set ℝ, J ⊆ Iio 1 →
      {p : EuclideanHalfSpace 3 | (p.1 1 = 0 ∨ p.1 1 = 1) ∧ radiusSq p.1 ∈ J} ⊆
        B.chart.target := fun J hJ p hp => B.target_eq.ge ⟨by
      rcases hp.1 with h | h <;> rw [h] <;> constructor <;> linarith [B.margin_pos], hJ hp.2⟩
  have hcov : ∀ A : Set M,
      (Subtype.val ⁻¹' B.chart.source : Set A) ∪ Subtype.val ⁻¹' B.coreᶜ = univ := fun A =>
    eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun h => B.core_subset (not_not.1 h)
  have ho : ∀ A : Set M, IsOpen (Subtype.val ⁻¹' B.chart.source : Set A) ∧
      IsOpen (Subtype.val ⁻¹' B.coreᶜ : Set A) := fun A =>
    ⟨B.chart.open_source.preimage continuous_subtype_val,
      B.isClosed_core.isOpen_compl.preimage continuous_subtype_val⟩
  -- the overlap is the same for both surfaces
  have hover : ∀ A : Set M, (∀ x ∉ B.core, x ∈ A ↔ x ∈ S) →
      HasEulerChar ↥((Subtype.val ⁻¹' B.chart.source : Set A) ∩ Subtype.val ⁻¹' B.coreᶜ) 2 := by
    intro A hA
    refine B.hasEulerChar_part inter_subset_left (hsub _ fun r hr => hr.2) (fun x hx => ?_)
      (hasEulerChar_ends hasEulerChar_halfAnnulus)
    show x ∈ A ∧ (_ ∧ x ∉ B.core) ↔ _
    rw [and_iff_right hx]
    constructor
    · rintro ⟨hxA, hxc⟩
      have hend := (B.mem_iff_of_source hx).1 ((hA x hxc).1 hxA)
      refine ⟨hend, ?_, (B.coord_mem hx).2⟩
      refine lt_of_not_ge fun hr => hxc (B.mem_core_iff.2 ⟨hx, ?_, hr⟩)
      rcases hend with h | h <;> rw [h] <;> constructor <;> linarith [B.margin_pos]
    · rintro ⟨hend, hr, -⟩
      have hxc : x ∉ B.core := fun hc => (B.mem_core_iff.1 hc).2.2.not_gt hr
      exact ⟨(hA x hxc).2 (B.mem_of_end x hx hend), hxc⟩
  have hS2 : HasEulerChar (Subtype.val ⁻¹' B.chart.source : Set S) 2 := by
    refine B.hasEulerChar_part subset_rfl (hsub _ subset_rfl) (fun x hx => ?_)
      (hasEulerChar_ends hasEulerChar_halfDisc)
    rw [and_iff_left hx, B.mem_iff_of_source hx]
    exact (and_iff_left (B.coord_mem hx).2).symm
  have hF1 : HasEulerChar (Subtype.val ⁻¹' B.chart.source : Set B.surface) 1 := by
    have := contractibleSpace_surface B.margin_pos B.margin_lt
    refine B.hasEulerChar_part subset_rfl (fun p hp => B.target_eq.ge ⟨hp.1, hp.2.1⟩)
      (fun x hx => ?_) (hasEulerChar_of_contractible (X := BandModel.surface B.margin))
    rw [and_iff_left hx, B.mem_surface_iff_of_source hx]
  obtain ⟨b, hb⟩ := HasEulerChar.exists_of_cover (ho S).2 (ho S).1
    (by rw [union_comm]; exact hcov S) ha
    (by rw [inter_comm]; exact hover S fun _ _ => Iff.rfl)
  have hab := (hS2.of_cover (ho S).1 (ho S).2 (hcov S) hb (hover S fun _ _ => Iff.rfl)).unique ha
  have hb' : HasEulerChar (Subtype.val ⁻¹' B.coreᶜ : Set B.surface) b := hb.of_homeomorph
    { toFun := fun x => ⟨⟨x.1.1, (B.mem_surface_iff_of_notMem_core x.2).2 x.1.2⟩, x.2⟩
      invFun := fun x => ⟨⟨x.1.1, (B.mem_surface_iff_of_notMem_core x.2).1 x.1.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := hF1.of_cover (ho B.surface).1 (ho B.surface).2 (hcov _) hb'
    (hover _ fun _ h => B.mem_surface_iff_of_notMem_core h)
  rwa [show a - 1 = 1 + b - 2 by omega]

end SurgeryBand

end Canon

end
