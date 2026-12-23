/-
The Poincaré sphere is the link of a surface.
-/
import Canon.Lemmas.Checks.Manifold3.KleinDerivatives
import Canon.Lemmas.Checks.Manifold3.KleinFibres
import Canon.Lemmas.Checks.Manifold3.KleinInvariance
import Canon.Lemmas.Checks.Manifold3.QuotientLink

/-!
# The Poincaré sphere is the link of the surface `x² + y³ + z⁵ = 0`

Klein's forms of degrees `30`, `20` and `12` are constant exactly on the orbits of the binary
icosahedral group, and have all points of the surface as values.

## Main results

* `Checks.Klein.isModel`: the forms as a model of the orbit space.
-/

open Complex Metric Set Manifold3
open scoped Quaternion

noncomputable section

namespace Checks.Klein

/-- The first complex coordinate of the vector of a quaternion. -/
theorem lensFst_linearIsometryEquivTuple (a : ℍ[ℝ]) :
    lensFst (Quaternion.linearIsometryEquivTuple a) = quatFst a := by
  apply Complex.ext <;> simp [lensFst_apply, quatFst]

/-- The second complex coordinate of the vector of a quaternion. -/
theorem lensSnd_linearIsometryEquivTuple (a : ℍ[ℝ]) :
    lensSnd (Quaternion.linearIsometryEquivTuple a) = quatSnd a := by
  apply Complex.ext <;> simp [lensSnd_apply, quatSnd]

/-- A quaternion is determined by its complex coordinates. -/
theorem quat_injective {a b : ℍ[ℝ]} (h1 : quatFst a = quatFst b) (h2 : quatSnd a = quatSnd b) :
    a = b := by
  simp only [quatFst, quatSnd, Complex.mk.injEq, neg_inj] at h1 h2
  exact QuaternionAlgebra.ext h1.1 h1.2 h2.1 h2.2

/-- The forms take the same values exactly on the orbits of the group. -/
theorem forms_eq_iff (a b : ℍ[ℝ]) :
    (form12 (quatFst a) (quatSnd a) = form12 (quatFst b) (quatSnd b) ∧
      form20 (quatFst a) (quatSnd a) = form20 (quatFst b) (quatSnd b) ∧
      form30 (quatFst a) (quatSnd a) = form30 (quatFst b) (quatSnd b)) ↔
    ∃ g ∈ Quaternion.binaryIcosahedral, b = (g : ℍ[ℝ]) * a := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : quatFst 0 = 0 ∧ quatSnd 0 = 0 := by simp [quatFst, quatSnd, Complex.ext_iff]
    by_cases ha : quatFst a = 0 ∧ quatSnd a = 0
    · have hb := eq_zero_of_forms_eq_zero (u := quatFst b) (v := quatSnd b)
        (by rw [← h.1, ha.1, ha.2]; simp [form12, oct12, oct6])
        (by rw [← h.2.1, ha.1, ha.2]; simp [form20, oct12, oct8, oct6])
      exact ⟨1, one_mem _, by
        rw [Metric.unitSphere.coe_one, one_mul]
        exact quat_injective (hb.1.trans ha.1.symm) (hb.2.trans ha.2.symm)⟩
    · by_contra! hb
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ha h0
      have := Fintype.ofFinite Quaternion.binaryIcosahedral
      let c : Option Quaternion.binaryIcosahedral → ℍ[ℝ] :=
        fun o => o.elim b fun g => (g : ℍ[ℝ]) * a
      have hc : Function.Injective fun o => (quatFst (c o), quatSnd (c o)) := by
        intro o o' e
        have e : c o = c o' := quat_injective (Prod.mk.inj e).1 (Prod.mk.inj e).2
        rcases o with _ | g <;> rcases o' with _ | g'
        · rfl
        · exact absurd e (hb g' g'.2)
        · exact absurd e.symm (hb g g.2)
        · exact congrArg some (Subtype.ext (Subtype.ext (mul_right_cancel₀ ha0 e)))
      have h1 := card_le_of_forms_eq ha (S := Finset.univ.map ⟨_, hc⟩) fun p hp => by
        obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hp
        rcases o with _ | g
        · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
        · exact ⟨form12_eq_of_mem g.2 a, form20_eq_of_mem g.2 a, form30_eq_of_mem g.2 a⟩
      rw [Finset.card_map, Finset.card_univ, Fintype.card_option, ← Nat.card_eq_fintype_card,
        Quaternion.card_binaryIcosahedral] at h1
      omega
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(form12_eq_of_mem hg a).symm, (form20_eq_of_mem hg a).symm, (form30_eq_of_mem hg a).symm⟩

/-- **Klein's forms are a model of the orbit space** of the binary icosahedral group. -/
theorem isModel {k : ℂ} (hk : k ^ 2 = 60 * root5) :
    QuotientLink.IsModel Quaternion.binaryIcosahedral ![2, 3, 5] ![15, 10, 6] 30 (map k)
      (fun x => mapD k x 1 0) (fun x => mapD k x 0 1) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : root5 = 0 := by linear_combination -hk / 60
    simpa [h0] using root5_sq
  exact {
    weight_pos i := by fin_cases i <;> simp
    degree_pos := by norm_num
    mul_weight i := by fin_cases i <;> rfl
    contDiff := contDiff_map k
    fderiv_apply := fderiv_map k
    map_smul t ht x := by
      ext i
      rw [QuotientLink.weightScale_log_apply _ ht]
      simp only [map, map_smul, Complex.real_smul, isForm_form12.map_mul, isForm_form20.map_mul,
        isForm_form30.map_mul]
      fin_cases i <;> simp
      ring
    independent x hx := linearIndependent_mapD hk0 hx
    surface x := by
      simp only [Fin.sum_univ_three, map]
      simp
      linear_combination form30 (lensFst x) (lensSnd x) ^ 2 * hk -
        form20_pow_three (lensFst x) (lensSnd x)
    fibre a b := by
      rw [← forms_eq_iff]
      simp only [map, lensFst_linearIsometryEquivTuple, lensSnd_linearIsometryEquivTuple]
      simp [hk0]
      tauto
    surjective z hz := by
      simp only [Fin.sum_univ_three] at hz
      obtain ⟨u, v, h0, h1, h2⟩ := exists_forms_eq hk hz
      obtain ⟨a, rfl, rfl⟩ : ∃ a : ℍ[ℝ], quatFst a = u ∧ quatSnd a = v :=
        ⟨⟨u.re, u.im, v.re, -v.im⟩, rfl, by simp [quatSnd]⟩
      refine ⟨Quaternion.linearIsometryEquivTuple a, ?_⟩
      ext i
      simp only [map, lensFst_linearIsometryEquivTuple, lensSnd_linearIsometryEquivTuple, h0,
        h1, h2]
      fin_cases i <;> rfl }

end Checks.Klein
