/-
The Reeb and radial components of a cylindrical structure.
-/
import Canon.KnotContact.CylindricalStructure

/-!
# Components along the Reeb field and along the symplectisation

For a cylindrical structure `J` at a covector `p` the two numbers `⟪p, v.1⟫ / ‖p‖` and
`⟪p, v.2⟫ / ‖p‖ ^ 2` are exchanged by `J` up to one sign, and `dp ∧ dq` is not negative on the
complex lines of the contact planes.

* `ContactCurves.ConormalDGA.inner_apply_fst`, `ContactCurves.ConormalDGA.inner_apply_snd`.
* `ContactCurves.ConormalDGA.le_liouvillePairing`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The part of a vector in the contact plane. -/
def contactPart (x v : Phase) : Phase :=
  v - (⟪x.2, v.2⟫ / ‖x.2‖ ^ 2) • ((0 : Space), x.2) -
    (⟪x.2, v.1⟫ * ‖x.2‖⁻¹) • (‖x.2‖⁻¹ • x.2, (0 : Space))

/-- The part of a vector in the contact plane lies there. -/
theorem contactPart_mem {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    contactPart x v ∈ contactSpace x := by
  have hn := norm_ne_zero_iff.2 hx
  constructor <;>
    simp only [contactPart, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero,
      sub_zero, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] <;>
    field_simp <;> ring

/-- A cylindrical structure on a vector, in the three components. -/
theorem apply_eq (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    J x v = J x (contactPart x v) + (⟪x.2, v.2⟫ / ‖x.2‖ ^ 2) • (‖x.2‖⁻¹ • x.2, (0 : Space)) -
      (⟪x.2, v.1⟫ * ‖x.2‖⁻¹) • ((0 : Space), x.2) := by
  have h := hJ.apply_apply x hx (0, x.2)
  rw [hJ.apply_radial x hx] at h
  simp only [contactPart, map_sub, map_smul, hJ.apply_radial x hx, h, smul_neg]
  abel

/-- The horizontal component of `J v` along the covector is the radial one of `v`. -/
theorem inner_apply_fst (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ⟪x.2, (J x v).1⟫ * ‖x.2‖⁻¹ = ⟪x.2, v.2⟫ / ‖x.2‖ ^ 2 := by
  have hn := norm_ne_zero_iff.2 hx
  rw [apply_eq hJ hx v]
  simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_zero, sub_zero, inner_add_right,
    (hJ.mapsTo_contact x hx _ (contactPart_mem hx v)).1, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The radial component of `J v` is minus the horizontal one of `v` along the covector. -/
theorem inner_apply_snd (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ⟪x.2, (J x v).2⟫ / ‖x.2‖ ^ 2 = -(⟪x.2, v.1⟫ * ‖x.2‖⁻¹) := by
  have hn := norm_ne_zero_iff.2 hx
  rw [apply_eq hJ hx v]
  simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, inner_sub_right,
    (hJ.mapsTo_contact x hx _ (contactPart_mem hx v)).2, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- On a complex line `dp ∧ dq` is at least its part in the Reeb and radial directions. -/
theorem le_liouvillePairing (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (w : Phase) :
    ‖x.2‖ * ((⟪x.2, w.2⟫ / ‖x.2‖ ^ 2) ^ 2 + (⟪x.2, w.1⟫ * ‖x.2‖⁻¹) ^ 2) ≤
      liouvillePairing (-J x w) w := by
  have hn := norm_ne_zero_iff.2 hx
  have key : ∀ ξ ∈ contactSpace x, ∀ η ∈ contactSpace x, ∀ a b : ℝ,
      liouvillePairing (-(η + a • (‖x.2‖⁻¹ • x.2, (0 : Space)) - b • ((0 : Space), x.2)))
          (ξ + a • ((0 : Space), x.2) + b • (‖x.2‖⁻¹ • x.2, (0 : Space))) =
        liouvillePairing ξ η + ‖x.2‖ * (a ^ 2 + b ^ 2) := by
    intro ξ hξ η hη a b
    simp only [liouvillePairing, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, sub_zero,
      inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, hξ.1, hξ.2, hη.1, hη.2,
      real_inner_comm x.2 η.2, real_inner_comm x.2 ξ.2, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hξ := contactPart_mem hx w
  have hw : w = contactPart x w + (⟪x.2, w.2⟫ / ‖x.2‖ ^ 2) • ((0 : Space), x.2) +
      (⟪x.2, w.1⟫ * ‖x.2‖⁻¹) • (‖x.2‖⁻¹ • x.2, (0 : Space)) := by
    simp only [contactPart]
    abel
  have hnn : 0 ≤ liouvillePairing (contactPart x w) (J x (contactPart x w)) := by
    rcases eq_or_ne (contactPart x w) 0 with e | e
    · simp [e, liouvillePairing]
    · exact (hJ.pairing_pos x hx _ hξ e).le
  have := key _ hξ _ (hJ.mapsTo_contact x hx _ hξ) (⟪x.2, w.2⟫ / ‖x.2‖ ^ 2)
    (⟪x.2, w.1⟫ * ‖x.2‖⁻¹)
  rw [← apply_eq hJ hx w, ← hw] at this
  linarith

end ContactCurves.ConormalDGA

end
