/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# The double points between two rows

In a front picture the ribbons are seen without stops, so double points cannot gather on the
diagonal and their heights make a compact set.  At a row there is none, so between two rows all
lie in one window strictly inside.

## Main results

* `RibbonGraphB.Diagram.IsFrontPicture.exists_doubleWindow`: the window.
-/

open CategoryTheory MonoidalCategory Set Filter Asymptotics
open scoped Topology

universe v u

/-- **A curve with a derivative other than zero is injective nearby**, even in pairs. -/
theorem HasStrictDerivAt.eventually_eq_imp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {s : ℝ} (h : HasStrictDerivAt f v s) (hv : v ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s, s), f p.1 = f p.2 → p.1 = p.2 := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  filter_upwards [h.isLittleO.def (half_pos hv')] with p hp e
  by_contra hne
  have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  simp [e, norm_smul] at hp
  nlinarith [mul_pos hd hv', Real.norm_eq_abs (p.1 - p.2)]

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **No double point is at a row.** -/
theorem Row.height_ne_of_double (P : D.Row) {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (D.strand r s).2 = (D.strand r' s').2) (hne : (r, s) ≠ (r', s')) :
    (D.strand r s).2.2 ≠ P.height := fun h => by
  obtain ⟨i, rfl, rfl⟩ := P.isRow.all r s hs h
  obtain ⟨j, rfl, rfl⟩ := P.isRow.all r' s' hs' (by rw [← e]; exact h)
  exact hne (by rw [P.isRow.ordered.injective (congrArg Prod.fst e)])

/-- **All double points between two rows are in one window** strictly between them. -/
theorem IsFrontPicture.exists_doubleWindow (hD : D.IsFrontPicture) (P Q : D.Row)
    (hlt : P.height < Q.height) :
    ∃ w : ℝ × ℝ, P.height < w.1 ∧ w.1 < w.2 ∧ w.2 < Q.height ∧
      ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
          (D.strand r s).2.2 ∈ Icc P.height Q.height → (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  have hc : ∀ r, Continuous fun s => (D.strand r s).2 := fun r =>
    (D.strand_contDiff r).continuous.snd
  let U : Fin D.graph.ribbons → Set (ℝ × ℝ) := fun r =>
    interior {p | (D.strand r p.1).2 = (D.strand r p.2).2 → p.1 = p.2}
  have hdiag : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (s, s) ∈ U r := fun r s hs => by
    have h : HasStrictDerivAt (fun s => (D.strand r s).2) (deriv (D.strand r) s).2 s :=
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasStrictFDerivAt.comp_hasStrictDerivAt s
        (((D.strand_contDiff r).contDiffAt (x := s)).hasStrictDerivAt (by simp)) :)
    exact mem_interior_iff_mem_nhds.2 (h.eventually_eq_imp_eq (hD.immersed r s hs))
  let K : Fin D.graph.ribbons × Fin D.graph.ribbons → Set (ℝ × ℝ) := fun q =>
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p | (D.strand q.1 p.1).2 = (D.strand q.2 p.2).2} ∩
      (if q.1 = q.2 then (U q.1)ᶜ else univ) ∩
      (fun p => (D.strand q.1 p.1).2.2) ⁻¹' Icc P.height Q.height
  let S : Set ℝ := ⋃ q, (fun p => (D.strand q.1 p.1).2.2) '' K q
  have hS : IsCompact S := isCompact_iUnion fun q => by
    refine IsCompact.image ?_ ((hc q.1).snd.comp continuous_fst)
    refine ((((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))).inter_right
      (isClosed_eq ((hc _).comp continuous_fst) ((hc _).comp continuous_snd))).inter_right
      ?_).inter_right (isClosed_Icc.preimage ((hc q.1).snd.comp continuous_fst))
    split_ifs
    exacts [isOpen_interior.isClosed_compl, isClosed_univ]
  have hsub : S ⊆ Ioo P.height Q.height := by
    intro x hx
    obtain ⟨⟨r, r'⟩, ⟨s, s'⟩, ⟨⟨⟨⟨hs, hs'⟩, e⟩, hU⟩, hm⟩, rfl⟩ := mem_iUnion.1 hx
    have hne : (r, s) ≠ (r', s') := fun h => by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp only [if_true] at hU
      exact hU (hdiag r s hs)
    exact ⟨lt_of_le_of_ne hm.1 (P.height_ne_of_double hs hs' e hne).symm,
      lt_of_le_of_ne hm.2 (Q.height_ne_of_double hs hs' e hne)⟩
  have hwin : ∃ u v, P.height < u ∧ u < v ∧ v < Q.height ∧ S ⊆ Ioo u v := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨P.height + (Q.height - P.height) / 3, P.height + 2 * (Q.height - P.height) / 3,
        by linarith, by linarith, by linarith, h ▸ empty_subset _⟩
    obtain ⟨u, hu⟩ := hS.exists_isLeast h
    obtain ⟨v, hv⟩ := hS.exists_isGreatest h
    have h₁ := (hsub hu.1).1
    have h₂ := (hsub hv.1).2
    have h₃ := hu.2 hv.1
    exact ⟨(P.height + u) / 2, (v + Q.height) / 2, by linarith, by linarith, by linarith,
      fun x hx => ⟨by linarith [hu.2 hx], by linarith [hv.2 hx]⟩⟩
  obtain ⟨u, v, h₁, h₂, h₃, hS'⟩ := hwin
  refine ⟨(u, v), h₁, h₂, h₃, fun r r' s hs s' hs' e hne hm => hS' ?_⟩
  refine mem_iUnion.2 ⟨(r, r'), (s, s'), ⟨⟨⟨⟨hs, hs'⟩, e⟩, ?_⟩, hm⟩, rfl⟩
  show (s, s') ∈ if r = r' then (U r)ᶜ else univ
  split_ifs with h
  · subst h
    exact fun hU => hne (Prod.ext rfl (interior_subset hU e))
  · exact mem_univ _

end RibbonGraphB.Diagram
