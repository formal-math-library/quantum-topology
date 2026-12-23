import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.Cancel

/-!
# Changing the identification at the target of a counit

A lift is asked to give, on a disc with a cut circle, a 2-morphism that becomes a counit after
some invertible 2-morphism at its target.  Following that 2-morphism by any invertible one does
not change whether such an identification exists.  So the clause does not see which representative
of the value on the empty 1-manifold is taken.

## Main results

* `CobordismProgram.exists_identification_iff`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

section Segal

variable {Z : SimplicialObject SSet.{w}} {u v w : HoArrow Z}

/-- An arrow followed by the identity of its target is that arrow. -/
theorem isComposite_id_right_of_segal (hZ : IsSegalSpace Z) (u : HoArrow Z) :
    HoArrow.IsComposite u (HoArrow.id u.tgt) u := by
  obtain ⟨x, y, c⟩ := u
  exact ⟨x, y, y, c, _, c, SegalComposition.id_right hZ c, rfl, rfl, rfl⟩

/-- The identity of the source followed by an arrow is that arrow. -/
theorem isComposite_id_left_of_segal (hZ : IsSegalSpace Z) (u : HoArrow Z) :
    HoArrow.IsComposite (HoArrow.id u.src) u u := by
  obtain ⟨x, y, c⟩ := u
  exact ⟨x, x, y, _, c, c, SegalComposition.id_left hZ c, rfl, rfl, rfl⟩

/-- The other way of associating a composite. -/
theorem isComposite_assoc_of_segal_symm (hZ : IsSegalSpace Z) {a b c ab bc x : HoArrow Z}
    (h₁ : HoArrow.IsComposite a b ab) (h₂ : HoArrow.IsComposite b c bc)
    (h₃ : HoArrow.IsComposite a bc x) : HoArrow.IsComposite ab c x := by
  obtain ⟨y, hy⟩ := exists_isComposite_of_segal hZ (u := ab) (v := c)
    (h₁.endpoints.2.2.trans h₂.endpoints.1)
  exact (isComposite_unique_of_segal hZ (isComposite_assoc_of_segal hZ h₁ h₂ hy) h₃) ▸ hy

/-- An invertible arrow has a two-sided inverse. -/
theorem exists_inverse_of_segal (hZ : IsSegalSpace Z) (hu : u.IsIso) :
    ∃ g, HoArrow.IsComposite u g (HoArrow.id u.src) ∧
      HoArrow.IsComposite g u (HoArrow.id u.tgt) := by
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := hu
  have hs : g'.src = u.tgt := hg'.endpoints.2.1.symm.trans (HoArrow.src_id _)
  obtain ⟨y, hy⟩ := exists_isComposite_of_segal hZ (u := HoArrow.id u.tgt) (v := g)
    ((HoArrow.tgt_id _).trans hg.endpoints.1)
  have h₁ := isComposite_assoc_of_segal hZ hg' hg hy
  have h₂ := isComposite_id_right_of_segal hZ g'
  rw [hg'.endpoints.1] at h₂
  have h₃ := isComposite_id_left_of_segal hZ g
  rw [← hg.endpoints.1] at h₃
  have e : g = g' := ((isComposite_unique_of_segal hZ hy h₃).symm.trans
    (isComposite_unique_of_segal hZ h₁ h₂))
  exact ⟨g, hg, e ▸ hg'⟩

/-- A composite of invertible arrows is invertible. -/
theorem isIso_of_isComposite_segal (hZ : IsSegalSpace Z) (h : HoArrow.IsComposite u v w)
    (hu : u.IsIso) (hv : v.IsIso) : w.IsIso := by
  obtain ⟨a, hua, hau⟩ := exists_inverse_of_segal hZ hu
  obtain ⟨b, hvb, hbv⟩ := exists_inverse_of_segal hZ hv
  have hba : b.tgt = a.src :=
    hbv.endpoints.1.trans (h.endpoints.1.symm.trans
      ((hau.endpoints.2.1.symm.trans (HoArrow.src_id _)).symm))
  obtain ⟨i, hi⟩ := exists_isComposite_of_segal hZ hba
  constructor
  · refine ⟨i, ?_⟩
    have h₁ := isComposite_id_left_of_segal hZ a
    rw [show a.src = v.src from (hau.endpoints.2.1.symm.trans (HoArrow.src_id _)).trans
      h.endpoints.1] at h₁
    have hvi := isComposite_assoc_of_segal hZ hvb hi h₁
    have hwi := isComposite_assoc_of_segal_symm hZ h hvi hua
    rwa [h.endpoints.2.1]
  · refine ⟨i, ?_⟩
    have h₁ := isComposite_id_left_of_segal hZ v
    rw [← h.endpoints.1] at h₁
    have hav := isComposite_assoc_of_segal hZ hau h h₁
    have hiw := isComposite_assoc_of_segal_symm hZ hi hav hbv
    rwa [h.endpoints.2.2]

end Segal

variable {Y : NUpleSimplicialSpace.{0} (1 + 1)}

/-- Whether some invertible 2-morphism at the target makes a 2-morphism a counit for a triangle
does not change when the 2-morphism is followed by an invertible one. -/
theorem exists_identification_iff (hY : IsCompleteNFoldSegal Y)
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {v r w : HoArrow (pairLevels Y _⦋1⦌)}
    (hr : r.IsIso) (hvr : HoArrow.IsComposite v r w) :
    (∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow Y hY t e) ↔
    ∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite w q e ∧
      IsCounitArrow Y hY t e := by
  have hS : IsSegalSpace (pairLevels Y _⦋1⦌) := isSegalSpace_pairLevels_obj hY (op ⦋1⦌)
  constructor
  · rintro ⟨q, e, hq, hvq, he⟩
    obtain ⟨s, hrs, hsr⟩ := exists_inverse_of_segal hS hr
    obtain ⟨q', hq'⟩ := exists_isComposite_of_segal hS (u := s) (v := q)
      (hrs.endpoints.2.2.symm.trans ((HoArrow.tgt_id _).trans
        (hvr.endpoints.1.symm.trans hvq.endpoints.1)))
    have hid := isComposite_id_left_of_segal hS q
    rw [← hvq.endpoints.1, hvr.endpoints.1] at hid
    have hrq := isComposite_assoc_of_segal hS hrs hq' hid
    have hs : s.IsIso := by
      refine ⟨⟨r, ?_⟩, r, ?_⟩
      · rw [show s.src = r.tgt from hsr.endpoints.2.1.symm.trans (HoArrow.src_id _)]
        exact hsr
      · rw [show s.tgt = r.src from hrs.endpoints.2.2.symm.trans (HoArrow.tgt_id _)]
        exact hrs
    exact ⟨q', e, isIso_of_isComposite_segal hS hq' hs hq,
      isComposite_assoc_of_segal_symm hS hvr hrq hvq, he⟩
  · rintro ⟨q, e, hq, hwq, he⟩
    obtain ⟨q', hq'⟩ := exists_isComposite_of_segal hS (u := r) (v := q)
      (hvr.endpoints.2.2.symm.trans hwq.endpoints.1)
    exact ⟨q', e, isIso_of_isComposite_segal hS hq' hr hq,
      isComposite_assoc_of_segal hS hvr hq' hwq, he⟩

end CobordismProgram
