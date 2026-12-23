import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies

/-!
# Beads outside the intervals are confined

A bead outside the intervals has all its times between the first and the last intervals, so over
compact sets of parameters the beads lie in compact sets.  Hence the parameters at which some bead
lies in a closed set are closed, and avoiding a continuous system of intervals is open.

## Main results

* `HigherFusion.Bead.isClosed_setOf_exists_bead`
* `HigherFusion.Bead.isOpen_setOf_avoidsIntervals`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- **Beads in a closed set.** In a family outside the intervals the parameters over which some
bead lies in a given closed set of points form a closed set. -/
theorem isClosed_setOf_exists_bead (hv : IsTangFamily v) (ha : ∀ s, AvoidsIntervals c (v s))
    {D : Set (totalSet fun s ↦ (v s).base)} (hD : IsClosed D) :
    IsClosed {s | ∃ x ∈ D, x.1.2 = s ∧
      ∃ z, (v s).label x.1.1 = some z ∧ IsMiddle c z.1.1.2} := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hgrid : ∀ s i j, G.grid.lo i j s = (v s).base.lo i j ∧
      G.grid.hi i j s = (v s).base.hi i j := fun s i j ↦
    ⟨congrFun (congrFun (congrArg (·.lo) (congrFun hG s)) i) j,
      congrFun (congrFun (congrArg (·.hi) (congrFun hG s)) i) j⟩
  let B : Set (totalSet fun s ↦ (v s).base) := D ∩ {x | IsMiddle c (w x).1.1.2}
  have hB : IsClosed B := hD.inter ((isClosed_setOf_isMiddle c).preimage
    (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw))))
  obtain ⟨C, hC, hCB⟩ := isClosed_induced_iff.1 hB
  let a : Fin (2 + 1) → P → ℝ := fun i s ↦ G.grid.hi i 0 s
  let b : Fin (2 + 1) → P → ℝ := fun i s ↦ G.grid.lo i (Fin.last (K i)) s
  let pt : (Fin (2 + 1) → I) × P → Canon.Bordism.Ambient (2 + 1) × P := fun q ↦
    ((0, fun i ↦ a i q.2 + (q.1 i : ℝ) * (b i q.2 - a i q.2)), q.2)
  have hpt : Continuous pt := by
    refine (continuous_const.prodMk (continuous_pi fun i ↦ ?_)).prodMk continuous_snd
    have hr : Continuous fun q : (Fin (2 + 1) → I) × P ↦ ((q.1 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    exact ((G.grid.hi i 0).continuous.comp continuous_snd).add
      (hr.mul (((G.grid.lo i (Fin.last (K i))).continuous.comp continuous_snd).sub
          ((G.grid.hi i 0).continuous.comp continuous_snd)))
  -- the closed set of the parametrised points
  let Q : Set ((Fin (2 + 1) → I) × P) :=
    {q | (∀ i, a i q.2 ≤ b i q.2) ∧ pt q ∈ closure (Subtype.val '' B)}
  have hQ : IsClosed Q := by
    refine IsClosed.inter (show IsClosed {q : (Fin (2 + 1) → I) × P | ∀ i, a i q.2 ≤ b i q.2} from
      ?_) (isClosed_closure.preimage hpt)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le
      ((G.grid.hi i 0).continuous.comp continuous_snd)
      ((G.grid.lo i _).continuous.comp continuous_snd)
  convert isClosedMap_snd_of_compactSpace Q hQ using 1
  ext s
  constructor
  · rintro ⟨⟨⟨e, t⟩, het⟩, hxD, rfl, z, hz, hzm⟩
    have hzw : z = w ⟨(e, t), het⟩ := Option.some_injective _ (hz.symm.trans (hwv _).1)
    have he0 : e.1 = 0 := hv.fst_eq_zero t e het
    have hbox := hM.mem_box (e, t) ((Set.ext_iff.1 (fibre_part_eq_union G hG t) e).2 het)
    have hin : ∀ i, a i t < e.2 i ∧ e.2 i < b i t := fun i ↦ by
      have h0 := ha t e z hz hzm i 0
      have h1 := ha t e z hz hzm i (Fin.last (K i))
      rw [← (hgrid t i 0).1, ← (hgrid t i 0).2] at h0
      rw [← (hgrid t i (Fin.last (K i))).1, ← (hgrid t i (Fin.last (K i))).2] at h1
      obtain ⟨hl, hr⟩ : e.2 i ∈ Ioo (G.grid.lo i 0 t) (G.grid.hi i (Fin.last (K i)) t) := hbox i
      exact ⟨not_le.1 fun h ↦ h0 ⟨hl.le, h⟩, not_le.1 fun h ↦ h1 ⟨h, hr.le⟩⟩
    have hlt : ∀ i, 0 < b i t - a i t := fun i ↦ sub_pos.2 ((hin i).1.trans (hin i).2)
    refine ⟨(fun i ↦ ⟨(e.2 i - a i t) / (b i t - a i t),
      div_nonneg (sub_nonneg.2 (hin i).1.le) (hlt i).le,
      (div_le_one (hlt i)).2 (by linarith [(hin i).2])⟩, t),
      ⟨fun i ↦ (sub_pos.1 (hlt i)).le, ?_⟩, rfl⟩
    refine subset_closure ⟨⟨(e, t), het⟩, ⟨hxD, ?_⟩, ?_⟩
    · change IsMiddle c (w ⟨(e, t), het⟩).1.1.2
      rw [← hzw]
      exact hzm
    · refine Prod.ext (Prod.ext he0 (funext fun i ↦ ?_)) rfl
      change e.2 i = a i t + (e.2 i - a i t) / (b i t - a i t) * (b i t - a i t)
      rw [div_mul_cancel₀ _ (hlt i).ne']
      ring
  · rintro ⟨⟨r, t⟩, ⟨hab, hcl⟩, rfl⟩
    -- the point is in the box, so in the family, so a bead
    have hbox : paramTime (pt (r, t)) ∈ G.grid.box := fun i ↦ by
      change a i t + (r i : ℝ) * (b i t - a i t) ∈
        Ioo (G.grid.lo i 0 t) (G.grid.hi i (Fin.last (K i)) t)
      have h1 : 0 ≤ (r i : ℝ) * (b i t - a i t) := mul_nonneg (r i).2.1 (sub_nonneg.2 (hab i))
      have h2 : (r i : ℝ) * (b i t - a i t) ≤ b i t - a i t :=
        mul_le_of_le_one_left (sub_nonneg.2 (hab i)) (r i).2.2
      have h3 : G.grid.lo i 0 t < a i t := G.grid.lo_lt_hi i 0 t
      have h4 : b i t < G.grid.hi i (Fin.last (K i)) t := G.grid.lo_lt_hi i _ t
      constructor <;> linarith
    have hpart : pt (r, t) ∈ G.part 0 := hM.isClosed _ (closure_mono (by
      rintro _ ⟨x, -, rfl⟩
      exact (Set.ext_iff.1 (fibre_part_eq_union G hG x.1.2) x.1.1).2 x.2) hcl) hbox
    let x : totalSet fun s ↦ (v s).base :=
      ⟨pt (r, t), (Set.ext_iff.1 (fibre_part_eq_union G hG t) _).1 hpart⟩
    have hxB : x ∈ B := by
      rw [← hCB]
      exact closure_minimal (image_subset_iff.2 fun y hy ↦ by rwa [← hCB] at hy) hC hcl
    exact ⟨x, hxB.1, rfl, w x, (hwv x).1, hxB.2⟩

/-- **Avoiding moving intervals is open.** -/
theorem isOpen_setOf_avoidsIntervals (hv : IsTangFamily v) (ha : ∀ s, AvoidsIntervals c (v s))
    {b : P → FamilyMember (2 + 1) 1 K} (hb : IsMemberFamily 1 b) :
    IsOpen {s | AvoidsIntervals c (⟨b s, (v s).label⟩ : TangMember (beadPlane S) K)} := by
  obtain ⟨G, rfl⟩ := hb
  have hD : IsClosed {x : totalSet fun s ↦ (v s).base | ∃ i j, x.1.1.2 i ∈
      Icc (G.grid.lo i j x.1.2) (G.grid.hi i j x.1.2)} := by
    simp only [Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦ ?_
    have ht : Continuous fun x : totalSet fun s ↦ (v s).base ↦ x.1.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    have hs : Continuous fun x : totalSet fun s ↦ (v s).base ↦ x.1.2 :=
      continuous_snd.comp continuous_subtype_val
    exact (isClosed_le ((G.grid.lo i j).continuous.comp hs) ht).inter
      (isClosed_le ht ((G.grid.hi i j).continuous.comp hs))
  rw [show {s | AvoidsIntervals c (⟨G.member s, (v s).label⟩ : TangMember (beadPlane S) K)} =
    {s | ∃ x ∈ {x : totalSet fun s ↦ (v s).base | ∃ i j, x.1.1.2 i ∈
      Icc (G.grid.lo i j x.1.2) (G.grid.hi i j x.1.2)},
      x.1.2 = s ∧ ∃ z, (v s).label x.1.1 = some z ∧ IsMiddle c z.1.1.2}ᶜ from ?_]
  · exact (isClosed_setOf_exists_bead hv ha hD).isOpen_compl
  ext s
  constructor
  · rintro h ⟨⟨⟨e, t⟩, het⟩, ⟨i, j, hij⟩, rfl, z, hz, hzm⟩
    exact h e z hz hzm i j hij
  · intro h e z hz hzm i j hij
    exact h ⟨⟨(e, s), hv.mem_union hz⟩, ⟨i, j, hij⟩, rfl, z, hz, hzm⟩

end HigherFusion.Bead

end
