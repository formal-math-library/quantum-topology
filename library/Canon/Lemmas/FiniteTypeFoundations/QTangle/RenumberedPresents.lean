import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutTarget
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Renumbered
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.EndPlaces

/-!
# Diagrams of isotopic tangles

A diagram presents a tangle isotopic with fixed ends to the presented one, the components numbered
afresh as the isotopy carries them.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.exists_renumber`: after a fixed-end isotopy.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB

variable {a c : ℕ}

/-- Two ends on one line with as many ends on the left are the same. -/
theorem eq_of_endRank_eq (T : TangleB a c) {e e' : Fin a × Bool}
    (ht : T.IsTopEnd e ↔ T.IsTopEnd e') (hr : endRank T e = endRank T e') : e = e' := by
  have key : ∀ {e e' : Fin a × Bool}, (T.IsTopEnd e ↔ T.IsTopEnd e') →
      (T.endPoint e).1 < (T.endPoint e').1 → endRank T e < endRank T e' := fun {e e'} ht hlt => by
    refine ncard_lt_ncard ?_ (toFinite _)
    exact ⟨fun d hd => ⟨hd.1.trans ht, hd.2.trans hlt⟩,
      fun hs => lt_irrefl (T.endPoint e).1 (hs ⟨ht, hlt⟩).2⟩
  refine T.endPoint_injective ?_
  have hx : (T.endPoint e).1 = (T.endPoint e').1 := le_antisymm
    (not_lt.1 fun h => (key ht.symm h).ne hr.symm) (not_lt.1 fun h => (key ht h).ne hr)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · exact (T.endPoint_mem_endLines e).2.2.1.trans (T.endPoint_mem_endLines e').2.2.1.symm
  · by_cases h : T.IsTopEnd e
    · exact (show (T.endPoint e).2.2 = T.height from h).trans
        (show (T.endPoint e').2.2 = T.height from ht.1 h).symm
    · exact ((T.not_isTopEnd_iff _).1 h).trans
        ((T.not_isTopEnd_iff _).1 fun h' => h (ht.2 h')).symm

namespace QTangleDecomposition

variable {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- A drawn tangle with its components numbered afresh is drawn with the new numbers. -/
theorem Draws.renumbered {T : FramedTangleB a c} (h : D.Draws e T.toTangleB)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) :
    D.Draws (e.trans (Equiv.sumCongr σ.symm τ.symm))
      (FiniteTypeFoundations.renumbered T σ τ).toTangleB := by
  obtain ⟨hcl, z, hlt, hpos, hH, hab, hbe, hwin, hlev⟩ := h
  have hC : DrawnTangle.IsCut T.toTangleB D.top D.bottom D.levels z :=
    ⟨D.joins, hlt, hpos, hH, hab, hbe, hwin, fun j hj => (hlev ⟨j, Nat.lt_succ_of_le hj⟩).1⟩
  set U := FiniteTypeFoundations.renumbered T σ τ
  have hoc : U.toTangleB.orientedCarrier = T.toTangleB.orientedCarrier :=
    orientedCarrier_renumbered
  have hcar : U.toTangleB.carrier = T.toTangleB.carrier := by
    rw [← image_fst_orientedCarrier, hoc, image_fst_orientedCarrier]
  have hwd : ∀ {p q : ℝ} {w}, 0 ≤ p → q ≤ T.height →
      T.toTangleB.IsWordIn 0 T.width p q [] w → U.toTangleB.IsWordIn 0 U.width p q [] w := by
    intro p q w hp hq hw
    have h' := IsWordIn.of_orientedCarrier (S := U.toTangleB) (d := 0) hw hp hq fun p v _ _ => by
      rw [hoc, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
    rwa [add_zero, add_zero] at h'
  have hz : ∀ j ≤ D.levels.length, 0 < z j ∧ z j < T.height := fun j hj => hC.mem_Ioo hj
  refine ⟨fun x => ?_, z, hlt, hpos, hH, hwd (hz 0 (Nat.zero_le _)).1.le le_rfl hab,
    hwd le_rfl (hz _ le_rfl).2.le hbe,
    fun j => hwd (hz _ j.2).1.le (hz _ j.2.le).2.le (hwin j),
    fun j => ⟨?_, fun x i hx => ?_⟩⟩
  · rw [hcl x, Equiv.trans_apply, Equiv.sumCongr_apply]
    cases e x <;> rfl
  · have h' := (hlev j).1.of_orientedCarrier_window (S := U.toTangleB) (dx := 0) (dz := 0)
      T.width_pos.le fun p v _ _ _ => by
        rw [hoc, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
    simp only [add_zero] at h'
    exact h'
  · obtain ⟨t, ht, htz, hti⟩ := (hlev j).2 x i hx
    have hcomp : U.toTangleB.comp ((e.trans (Equiv.sumCongr σ.symm τ.symm)) x) =
        T.toTangleB.comp (e x) := by
      rw [Equiv.trans_apply, Equiv.sumCongr_apply]
      cases e x <;> simp [U, FiniteTypeFoundations.renumbered, TangleB.comp]
    refine ⟨t, ?_, by rw [hcomp]; exact htz, by rw [hcomp, hcar]; exact hti⟩
    rw [Equiv.trans_apply, Equiv.sumCongr_apply]
    cases he : e x <;> simp_all [familyDomain]

variable {S : FramedTangleB a c}

/-- **A diagram presents the tangles isotopic with fixed ends**, the components numbered as the
isotopy carries them. -/
theorem Presents.exists_renumber {S' : FramedTangleB a c} (hD : D.Presents e S)
    (h : S.FixedEndIsotopic S') :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)), (∀ i, S'.arc (σ i) 0 = S.arc i 0) ∧
      D.Presents (e.trans (Equiv.sumCongr σ τ)) S' := by
  obtain ⟨T, T₁, hb, hT, hR, F, hF, ⟨φ₀, ψ₀, h0⟩, φ₁, ψ₁, h1⟩ := id hD
  have hfree : T.FreeEndIsotopic S' := FramedTangleB.FreeEndIsotopic.trans
    ⟨T₁, hR, F, hF, ⟨1, 1, φ₀, ψ₀, h0⟩, ⟨1, 1, φ₁, ψ₁, h1⟩⟩ h.isotopic.freeEndIsotopic
  obtain ⟨σ, τ, T₂, hR', hF'⟩ := exists_numbered_of_freeEndIsotopic hfree
  have hD' : D.Presents (e.trans (Equiv.sumCongr σ.symm τ.symm)) S' :=
    ⟨_, T₂, isBlackboard_renumbered hb, hT.renumbered σ τ, hR', hF'⟩
  refine ⟨σ.symm, τ.symm, fun i => ?_, hD'⟩
  obtain ⟨π, hπ⟩ := h.exists_perm_endPoint
  have hH : S'.height = S.height := h.toTangleB.height_eq.symm
  have hm : S.toTangleB.EndsMatch S'.toTangleB π :=
    ⟨fun d => (by rw [IsTopEnd, IsTopEnd, hπ d, hH]),
      fun d d' _ hlt => by rw [hπ d, hπ d']; exact hlt⟩
  have hx : (e.trans (Equiv.sumCongr σ.symm τ.symm)) (e.symm (Sum.inl i)) = Sum.inl (σ.symm i) := by
    simp
  obtain ⟨t₁, r₁⟩ := hD.entryPlace_eq (x := e.symm (Sum.inl i)) (e.apply_symm_apply _)
  obtain ⟨t₂, r₂⟩ := hD'.entryPlace_eq hx
  have hs : (σ.symm i, false) = (π i, false) := eq_of_endRank_eq S'.toTangleB
    ((t₂.symm.trans t₁).trans (hm.1 (i, false)).symm)
    ((r₂.symm.trans r₁).trans (endRank_eq_of_endsMatch hm (i, false)).symm)
  rw [(Prod.mk.inj hs).1]
  exact hπ (i, false)

end QTangleDecomposition

end FiniteTypeFoundations

end
