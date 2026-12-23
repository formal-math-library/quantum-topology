/-
The faces that come apart over a lens.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.System

/-!
# The faces at the seam over a lens

Every first triangle under the lens has exactly two free faces upstairs: one just after the seam,
at the triangle, and one just before it, at the last triangle that the monodromy takes to it.

## Main definitions

* `FieldTheoryResults.Orbifold.IsSeamFace`: the face just after or just before the seam at a triangle.

## Main results

* `FieldTheoryResults.Orbifold.IsSeamFace.outgoing_eq`: the direction of its strand.
* `FieldTheoryResults.Orbifold.IsLensLift.exists_seamFaceEquiv`: the free faces are these faces.
-/

open Set Function Filter Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}

/-- The face just after the seam at the first triangle `r` (`above = false`), or just before it
at the last triangle that goes to `r` (`above = true`). -/
def IsSeamFace (L : Layering Y U μ) (a : Fin L.flips × Fin 4) (r : Fin L.size) (above : Bool) :
    Prop :=
  if above then
    (L.height (L.stageOf a).1
        (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter) = 1 ∧
      L.closing (L.stageOf a).2 = r)
  else
    L.height (L.stageOf a).1
        (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter) = 0 ∧
      (L.stageOf a).2 = r

namespace IsSeamFace

variable {L : Layering Y U μ} {a : Fin L.flips × Fin 4} {r : Fin L.size} {above : Bool}

/-- Just after the seam a seam face is its first triangle at the time zero. -/
theorem eq_zero (h : IsSeamFace L a r false) : L.tri (L.stageOf a).1 (L.stageOf a).2 = L.tri 0 r ∧
    ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
      L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 0 := by
  obtain ⟨h₀, h₁⟩ := forall_height_zero L (L.stageOf_le a) Layering.barycenter_pos h.1
  exact ⟨h₀.trans (congrArg _ h.2), h₁⟩

/-- Just before the seam a seam face is its last triangle at the time one. -/
theorem eq_one (h : IsSeamFace L a r true) :
    L.tri (L.stageOf a).1 (L.stageOf a).2 = L.tri L.flips (L.closing.symm r) ∧
      ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
        L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 1 := by
  obtain ⟨h₀, h₁⟩ := forall_height_one L (L.stageOf_le a) Layering.barycenter_pos h.1
  exact ⟨h₀.trans (congrArg _ (L.closing.eq_symm_apply.2 h.2)), h₁⟩

/-- A seam face is at one triangle on one side. -/
theorem unique {r' : Fin L.size} {above' : Bool} (h : IsSeamFace L a r above)
    (h' : IsSeamFace L a r' above') : r = r' ∧ above = above' := by
  cases above <;> cases above'
  · exact ⟨h.2.symm.trans h'.2, rfl⟩
  · exact absurd (h.1.symm.trans h'.1) zero_ne_one
  · exact absurd (h.1.symm.trans h'.1) one_ne_zero
  · exact ⟨h.2.symm.trans h'.2, rfl⟩

/-- **The strand leaves a seam face** upwards when the first triangle is rising. -/
theorem outgoing_eq (h : IsSeamFace L a r above) :
    (L.positive a.1 == DualModel.isUpper a.2) = (L.rising 0 r == above) := by
  have hout := L.outgoing_stageOf a
  have hpos := Layering.barycenter_pos
  cases above
  · have hl := isLower_of_height_zero L a hpos h.1
    have hr : L.rising 0 r = L.rising (L.stageOf a).1 (L.stageOf a).2 := by
      obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hpos (Nat.zero_le _) (L.stageOf_le a)
        (Or.inr rfl) ((L.height_zero _).trans h.1.symm)
      rw [← h.2]
      exact (L.stable_of_keeps (Nat.zero_le _) (L.stageOf_le a) hkeep).2.1
    rw [hr]
    cases hA : (L.positive a.1 == DualModel.isUpper a.2) <;>
      cases hB : L.rising (L.stageOf a).1 (L.stageOf a).2 <;> simp_all
  · have hl := not_isLower_of_height_one L a hpos h.1
    have hr : L.rising 0 r = L.rising (L.stageOf a).1 (L.stageOf a).2 := by
      obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hpos (L.stageOf_le a) le_rfl (Or.inl rfl)
        (h.1.trans (L.height_flips _ (L.tri_mem _ (L.stageOf_le a) _ _ hpos)).symm)
      rw [← h.2, L.rising_closing]
      exact (L.stable_of_keeps (L.stageOf_le a) le_rfl hkeep).2.1.symm
    rw [hr]
    cases hA : (L.positive a.1 == DualModel.isUpper a.2) <;>
      cases hB : L.rising (L.stageOf a).1 (L.stageOf a).2 <;> simp_all

end IsSeamFace

variable {L : Layering Y U μ} {f : C(Y × Icc (0 : ℝ) 1, M)} {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ}
  {H : IsLensProfile ρ χ h} {hμ : Continuous μ} [CompactSpace Y] [T2Space M]
  (hf : IsBookMap U μ f) {η : M ≃ₜ M}

omit [CompactSpace Y] [T2Space M] in
include hf in
/-- There is a face just after the seam at every first triangle and one just before it. -/
theorem exists_isSeamFace (r : Fin L.size) (above : Bool) : ∃ a, IsSeamFace L a r above := by
  have hpos := Layering.barycenter_pos
  set q := (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  cases above
  · obtain ⟨a, ha, hl⟩ := L.exists_lower 0 r
    have e := (L.stagePoint_atFace hf (Nat.zero_le _) ha hpos).symm.trans
      (L.cellMap_face hf a q)
    rcases (hf.eq_iff _ (L.tri_mem _ (Nat.zero_le _) r q hpos) _ _ _).1 e with
      ⟨e₁, e₂⟩ | ⟨e₁, -, -⟩ | ⟨-, e₂, -⟩
    · have h0 : L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 0 := by
        rw [← L.stageHeight_coe (L.stageOf_le a), ← e₂, L.stageHeight_coe (Nat.zero_le _),
          L.height_zero]
      obtain ⟨et, -⟩ := forall_height_zero L (L.stageOf_le a) hpos h0
      rw [et] at e₁
      exact ⟨a, h0, ((L.tri_eq 0 (Nat.zero_le _) _ _ _ _ hpos e₁).1).symm⟩
    · rw [L.stageHeight_coe (Nat.zero_le _), L.height_zero] at e₁
      exact absurd e₁ zero_ne_one
    · rw [L.stageHeight_coe (L.stageOf_le a)] at e₂
      exact absurd hl (not_isLower_of_height_one L a hpos e₂)
  · obtain ⟨a, ha, hl⟩ := L.exists_upper L.flips (L.closing.symm r)
    have e := (L.stagePoint_atFace hf le_rfl ha hpos).symm.trans (L.cellMap_face hf a q)
    have hU := L.tri_mem _ le_rfl (L.closing.symm r) q hpos
    rcases (hf.eq_iff _ hU _ _ _).1 e with ⟨e₁, e₂⟩ | ⟨-, e₂, -⟩ | ⟨e₁, -, -⟩
    · have h1 : L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 1 := by
        rw [← L.stageHeight_coe (L.stageOf_le a), ← e₂, L.stageHeight_coe le_rfl,
          L.height_flips _ hU]
      obtain ⟨et, -⟩ := forall_height_one L (L.stageOf_le a) hpos h1
      rw [et] at e₁
      refine ⟨a, h1, ?_⟩
      rw [← (L.tri_eq _ le_rfl _ _ _ _ hpos e₁).1, Equiv.apply_symm_apply]
    · rw [L.stageHeight_coe (L.stageOf_le a)] at e₂
      exact absurd (isLower_of_height_zero L a hpos e₂) hl
    · rw [L.stageHeight_coe le_rfl, L.height_flips _ hU] at e₁
      exact absurd e₁ one_ne_zero

variable {ℓ : Fin L.flips → C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ))}
  (hℓ : IsLensLift hf η ℓ) {S : Fin L.flips → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ} {d : Fin L.flips × Fin 4 → ℝ}
  (hT : L.IsTimed hf S η τ d)
  (hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → 0 < ρ (L.tri 0 i q)) ∨
    ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → ρ (L.tri 0 i q) = 0)
include hℓ hT hρ

/-- A seam face upstairs is the pushed triangle. -/
theorem IsLensLift.seamFace_eq {a : Fin L.flips × Fin 4} {r : Fin L.size} {above : Bool}
    (h : IsSeamFace L a r above) (q : stdSimplex ℝ (Fin 3)) :
    ℓ a.1 (stdSimplex.map a.2.succAbove q) =
      ⟨_, mem_range_self (if above then (L.tri L.flips (L.closing.symm r) q, 1)
        else (L.tri 0 r q, 0))⟩ := by
  have hone : ∀ (k : ℕ) (i : Fin L.size) (t : Icc (0 : ℝ) 1), Continuous fun q =>
      (⟨_, mem_range_self (L.tri k i q, t)⟩ : range (lensMap H f hμ)) := fun k i t =>
    ((lensMap H f hμ).continuous.comp
      ((L.tri k i).continuous.prodMk continuous_const)).subtype_mk _
  cases above <;> simp only [Bool.false_eq_true, if_false, if_true]
  · refine congrFun (Continuous.ext_on Layering.dense_pos_simplex
      ((ℓ a.1).continuous.comp (stdSimplex.continuous_map _)) (hone 0 r 0) fun q hq => ?_) q
    obtain ⟨et, hh⟩ := h.eq_zero
    rw [comp_apply, hℓ.face_eq hf hT hρ a hq]
    refine Subtype.ext (congrArg (lensMap H f hμ) (Prod.ext (congrFun (congrArg DFunLike.coe et) q) ?_))
    exact Subtype.ext ((L.stageHeight_coe (L.stageOf_le a) _).trans (hh q hq))
  · refine congrFun (Continuous.ext_on Layering.dense_pos_simplex
      ((ℓ a.1).continuous.comp (stdSimplex.continuous_map _)) (hone _ _ 1) fun q hq => ?_) q
    obtain ⟨et, hh⟩ := h.eq_one
    rw [comp_apply, hℓ.face_eq hf hT hρ a hq]
    refine Subtype.ext (congrArg (lensMap H f hμ) (Prod.ext (congrFun (congrArg DFunLike.coe et) q) ?_))
    exact Subtype.ext ((L.stageHeight_coe (L.stageOf_le a) _).trans (hh q hq))

/-- **The free faces upstairs are the seam faces at the triangles under the lens.** -/
theorem IsLensLift.exists_seamFaceEquiv :
    ∃ att : {a // type_of% ((hℓ.cutMate_eq_none_iff hf hT hρ a Layering.barycenter_pos).2 _)} ≃
        {r // 0 < ρ (L.tri 0 r stdSimplex.barycenter)} × Bool,
      ∀ a, IsSeamFace L a.1 (att a).1.1 (att a).2 := by
  classical
  have hpos := Layering.barycenter_pos
  set q := (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  have hiff := fun a => hℓ.cutMate_eq_none_iff hf hT hρ a hpos
  have hex : ∀ a : {a // type_of% ((hiff a).2 _)},
      ∃ z : {r // 0 < ρ (L.tri 0 r q)} × Bool, IsSeamFace L a.1 z.1.1 z.2 := fun a => by
    rcases (hiff a.1).1 a.2 with ⟨h₀, hp⟩ | ⟨h₁, hp⟩
    · rw [(forall_height_zero L (L.stageOf_le a.1) hpos h₀).1] at hp
      exact ⟨(⟨_, hp⟩, false), h₀, rfl⟩
    · rw [(forall_height_one L (L.stageOf_le a.1) hpos h₁).1, L.tri_closing] at hp
      exact ⟨(⟨_, hp⟩, true), h₁, rfl⟩
  choose att hatt using hex
  refine ⟨Equiv.ofBijective att ⟨fun a a' e => ?_, fun ⟨⟨r, hr⟩, s⟩ => ?_⟩, hatt⟩
  · have hs := hℓ.seamFace_eq hf hT hρ (hatt a) q
    rw [e, ← hℓ.seamFace_eq hf hT hρ (hatt a') q] at hs
    have hcard : (Finset.univ.filter fun i => stdSimplex.map a.1.2.succAbove q i = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi i' hi' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
        have one : ∀ i, stdSimplex.map a.1.2.succAbove q i = 0 → i = a.1.2 := fun i hi => by
          rcases Fin.eq_self_or_eq_succAbove a.1.2 i with rfl | ⟨m, rfl⟩
          · rfl
          · exact absurd ((stdSimplex.map_succAbove_apply _ q m).symm.trans hi) (hpos m).ne'
        rw [one i hi, one i' hi']
    rcases (hℓ.lensSystem hf hT hρ).cell_injective a.1.1 a'.1.1 _ _ hcard hs with
      ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, -, -⟩
    · exact Subtype.ext (Prod.ext e₁ (Layering.face_eq_face hpos e₂).1)
    · obtain rfl : j = a.1.2 := by
        rcases Fin.eq_self_or_eq_succAbove a.1.2 j with rfl | ⟨m, rfl⟩
        · rfl
        · exact absurd ((stdSimplex.map_succAbove_apply _ q m).symm.trans hj) (hpos m).ne'
      exact absurd (hm.symm.trans a.2) (Option.some_ne_none _)
  · obtain ⟨a, ha⟩ := exists_isSeamFace hf (L := L) r s
    have hfree : type_of% ((hiff a).2 _) := by
      refine (hiff a).2 ?_
      cases s
      · refine Or.inl ⟨ha.1, ?_⟩
        rw [ha.eq_zero.1]
        exact hr
      · refine Or.inr ⟨ha.1, ?_⟩
        rw [ha.eq_one.1, L.tri_closing, Equiv.apply_symm_apply]
        exact hr
    refine ⟨⟨a, hfree⟩, ?_⟩
    obtain ⟨e₁, e₂⟩ := (hatt ⟨a, hfree⟩).unique ha
    exact Prod.ext (Subtype.ext e₁) e₂

end FieldTheoryResults.Orbifold

end
