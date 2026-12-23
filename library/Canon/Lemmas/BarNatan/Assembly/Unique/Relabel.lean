/-
Relabelling steps of movies of tangle diagrams are determined by the curves.
-/
import Canon.Lemmas.BarNatan.Assembly.RelabellingMovie
import Canon.Lemmas.BarNatan.Assembly.Steps
import Canon.Lemmas.BarNatan.Union.StepRelabel

/-!
# Relabellings that keep the same curves

A step of a movie that only relabels the record is determined by its effect on the curves, and so
are the entries of its chain map.  Two such steps in succession are one.

## Main results

* `BarNatan.OrientedTangleDiagram.Renaming.entry_eq_of_strand_eq`: relabellings with the same effect
  on the curves have the same entries.
* `BarNatan.TangleStep.entry_eq_of_common_eq`: the same for the steps of movies.
* `BarNatan.TangleStep.exists_comp`: two relabellings in succession are a relabelling.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

namespace OrientedTangleDiagram.Renaming

/-- Relabellings with the same effect on the curves carry the crossings to the same crossings. -/
theorem cross_eq_of_strand_eq {R S : X.Renaming Y} (h : R.strand = S.strand) :
    R.cross = S.cross := by
  refine Equiv.ext fun c => ?_
  have h1 := ((R.strand_thru (Sum.inr ⟨c, 0⟩)).symm.trans (congrFun h _)).trans
    (S.strand_thru (Sum.inr ⟨c, 0⟩))
  have h2 := (R.start_relabel (Sum.inr ⟨c, 0⟩)).trans (S.start_relabel (Sum.inr ⟨c, 0⟩)).symm
  rcases Curves.eq_or_eq_of_thru Y.arcs.pair_pair h1 with h3 | h3
  · exact (Sigma.mk.inj (Sum.inr_injective h3)).1.symm
  · rw [h3, Y.start_pair] at h2
    exact absurd h2 (by cases Y.start (TangleDiagram.relabel R.cross R.turn _) <;> decide)

/-- **Relabellings with the same effect on the curves** have the same product cobordisms. -/
theorem entry_eq_of_strand_eq {R S : X.Renaming Y} (h : R.strand = S.strand) :
    R.entry = S.entry := by
  funext a a'
  have hc := cross_eq_of_strand_eq h
  by_cases ha : ∀ c, a' (R.cross c) = a c
  · have ha' : ∀ c, a' (S.cross c) = a c := hc ▸ ha
    rw [R.entry_eq ha, S.entry_eq ha']
    refine congrArg Smoothing.Iso.hom (X.iso_ext a fun c => ?_)
    rw [R.stateIso_stateCurve, S.stateIso_stateCurve, h]
  · rw [R.entry_eq_zero ha, S.entry_eq_zero (hc ▸ ha)]

/-- The product cobordisms of two relabellings in succession. -/
theorem sum_entry_comp_entry (R : X.Renaming Y) (S : Y.Renaming Z) (k : Y.State → ℤ) (a : X.State)
    (c : Z.State) : ∑ b, k b • R.entry a b ≫ S.entry b c =
      k (cubeReindex R.cross a) • (R.trans S).entry a c := by
  have h0 : ∀ c, cubeReindex R.cross a (R.cross c) = a c := cubeReindex_apply _ _
  rw [Finset.sum_eq_single (cubeReindex R.cross a)]
  · rw [R.entry_eq h0]
    congr 1
    by_cases hc : ∀ d, c (S.cross d) = cubeReindex R.cross a d
    · have hc' : ∀ d, c ((R.trans S).cross d) = a d := fun d => (hc _).trans (h0 d)
      rw [S.entry_eq hc, (R.trans S).entry_eq hc', Smoothing.Iso.hom_comp_hom]
      refine congrArg Smoothing.Iso.hom (X.iso_ext a fun d => ?_)
      rw [Smoothing.Iso.curve_trans, R.stateIso_stateCurve, S.stateIso_stateCurve,
        (R.trans S).stateIso_stateCurve]
      rfl
    · rw [S.entry_eq_zero hc, Limits.comp_zero, (R.trans S).entry_eq_zero fun h => hc fun d => ?_]
      obtain ⟨d, rfl⟩ := R.cross.surjective d
      exact (h d).trans (h0 d).symm
  · intro b _ hb
    rw [R.entry_eq_zero fun h => hb (funext fun d => ?_), Limits.zero_comp, smul_zero]
    obtain ⟨d, rfl⟩ := R.cross.surjective d
    exact (h d).trans (h0 d).symm
  · exact fun h => absurd (Finset.mem_univ _) h

end OrientedTangleDiagram.Renaming

namespace TangleStep

open OrientedTangleDiagram (Renaming)

/-- A step without an elementary string interaction is a relabelling, seen on the curves. -/
theorem exists_renaming (ρ : TangleStep X Y) (h : ρ.interaction = none) :
    ∃ R : X.Renaming Y, ρ.Common = (fun u v => R.strand u = v) ∧ ∀ a a', ρ.entry a a' =
      cubeInvSign inferInstance (LinearOrder.lift' R.cross R.cross.injective) a • R.entry a a' := by
  obtain ⟨e, r, π, hr, rfl⟩ := ρ.exists_eq_relabel h
  obtain ⟨R, rfl, rfl, hπ⟩ := hr.exists_renaming
  exact ⟨R, common_eq (keeps_relabel_iff R hr hπ), R.tangleRelabelEntry_eq hr hπ⟩

/-- **Relabellings that keep the same curves** have the same entries. -/
theorem entry_eq_of_common_eq {ρ σ : TangleStep X Y} (hρ : ρ.interaction = none)
    (hσ : σ.interaction = none) (h : ρ.Common = σ.Common) : ρ.entry = σ.entry := by
  obtain ⟨R, hR, hR'⟩ := ρ.exists_renaming hρ
  obtain ⟨S, hS, hS'⟩ := σ.exists_renaming hσ
  have hs : R.strand = S.strand := funext fun u =>
    ((congrFun₂ ((hR.symm.trans h).trans hS) u (R.strand u)).mp rfl).symm
  have hc := Renaming.cross_eq_of_strand_eq hs
  funext a a'
  rw [hR', hS', Renaming.entry_eq_of_strand_eq hs]
  simp only [hc]

/-- **Two relabellings in succession** are a relabelling. -/
theorem exists_comp {ρ : TangleStep X Y} {σ : TangleStep Y Z} (hρ : ρ.interaction = none)
    (hσ : σ.interaction = none) : ∃ τ : TangleStep X Z, τ.interaction = none ∧
      (∀ u w, τ.Common u w ↔ ∃ v, ρ.Common u v ∧ σ.Common v w) ∧
      ∀ a c, τ.entry a c = ∑ b, ρ.entry a b ≫ σ.entry b c := by
  obtain ⟨R, hR, hR'⟩ := ρ.exists_renaming hρ
  obtain ⟨S, hS, hS'⟩ := σ.exists_renaming hσ
  obtain ⟨π, h, hπ⟩ := (R.trans S).exists_isRelabelling
  refine ⟨.relabel _ _ π h, rfl, fun u w => ?_, fun a c => ?_⟩
  · rw [common_eq (K := fun u w => (R.trans S).strand u = w) (keeps_relabel_iff _ h hπ), hR, hS]
    simp [Renaming.trans]
  · refine ((R.trans S).tangleRelabelEntry_eq h hπ a c).trans ?_
    simp only [hR', hS', Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul]
    have h1 := R.sum_entry_comp_entry S (fun b => cubeInvSign inferInstance
      (LinearOrder.lift' S.cross S.cross.injective) b * cubeInvSign inferInstance
        (LinearOrder.lift' R.cross R.cross.injective) a) a c
    refine Eq.trans ?_ h1.symm
    congr 1
    have h2 := cubeInvSign_comp_equiv R.cross inferInstance
      (LinearOrder.lift' S.cross S.cross.injective) (cubeReindex R.cross a)
    rw [← h2, mul_comm]
    have h3 : cubeReindex R.cross a ∘ R.cross = a := funext (cubeReindex_apply _ _)
    rw [h3]
    exact (cubeInvSign_mul_cubeInvSign _ _ _ _).symm

end TangleStep

end BarNatan
