import Canon.Lemmas.Algebra.SimplicialModules.Cone
import Canon.Lemmas.Algebra.SimplicialModules.DifferentialGroup
import Mathlib.Algebra.DirectSum.Basic

/-!
# Totalizations of columns

A sequence of groups with differentials `G q` and maps `F q : G (q + 1) → G q` that commute with
them and compose to zero has a totalization.  If every `F q` with `q` odd is bijective on
homology, the zeroth column is the totalization up to homology.  This applies to an alternating
sum of an odd number of maps that agree after a map bijective on homology.

## Main definitions and results

* `SimplicialDifferential.columnTotal d F`.
* `SimplicialDifferential.isHomologyEquiv_zero_column`.
* `SimplicialDifferential.IsHomologyEquiv.of_comp`, `of_comp_right`.
-/

universe u

open DirectSum

namespace SimplicialDifferential

variable {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] {DU : U →+ U}
  {DV : V →+ V} {DW : W →+ W} {G : U →+ V} {G' : V →+ W}

/-- The second of two maps is bijective on homology when the first and the composite are. -/
theorem IsHomologyEquiv.of_comp (hG : ∀ x, G (DU x) = DV (G x))
    (hG' : ∀ x, G' (DV x) = DW (G' x)) (h : IsHomologyEquiv DU DV G)
    (h' : IsHomologyEquiv DU DW (G'.comp G)) : IsHomologyEquiv DV DW G' := by
  refine ⟨fun y hy => ?_, fun v hv ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x, hx, z, hz⟩ := h'.1 y hy
    exact ⟨G x, by rw [← hG, hx, map_zero], z, hz⟩
  · obtain ⟨x, hx, z', hz'⟩ := h.1 v hv
    obtain ⟨w, rfl⟩ := h'.2 x hx ⟨z + G' z', by
      rw [map_add, hz, ← hG', hz', map_sub, AddMonoidHom.comp_apply]
      abel⟩
    exact ⟨G w - z', by rw [map_sub, ← hG, hz', sub_sub_cancel]⟩

/-- The first of two maps is bijective on homology when the second and the composite are. -/
theorem IsHomologyEquiv.of_comp_right (hG : ∀ x, G (DU x) = DV (G x))
    (hG' : ∀ x, G' (DV x) = DW (G' x)) (h : IsHomologyEquiv DV DW G')
    (h' : IsHomologyEquiv DU DW (G'.comp G)) : IsHomologyEquiv DU DV G := by
  refine ⟨fun v hv => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x, hx, z, hz⟩ := h'.1 (G' v) (by rw [← hG', hv, map_zero])
    obtain ⟨w, hw⟩ := h.2 (G x - v) (by rw [map_sub, ← hG, hx, hv, map_zero, sub_zero])
      ⟨z, by rw [hz, map_sub, AddMonoidHom.comp_apply]⟩
    exact ⟨x, hx, w, hw⟩
  · exact h'.2 x hx ⟨G' z, by rw [← hG', hz, AddMonoidHom.comp_apply]⟩

variable {G : ℕ → Type u} [∀ q, AddCommGroup (G q)] (d : ∀ q, G q →+ G q)
  (F : ∀ q, G (q + 1) →+ G q)

/-- The differential of the totalization of columns. -/
noncomputable def columnTotal : (⨁ q, G q) →+ ⨁ q, G q :=
  DirectSum.toAddMonoid fun q => ((-1 : ℤ) ^ q) • (DirectSum.of G q).comp (d q) +
    match q with
    | 0 => 0
    | q + 1 => (DirectSum.of G q).comp (F q)

/-- The components of the differential. -/
theorem columnTotal_apply (x : ⨁ q, G q) (q : ℕ) :
    columnTotal d F x q = ((-1 : ℤ) ^ q) • d q (x q) + F q (x (q + 1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy, smul_add]
    abel
  | of p y =>
    rw [columnTotal, DirectSum.toAddMonoid_of, AddMonoidHom.add_apply]
    cases p with
    | zero =>
      rcases eq_or_ne q 0 with rfl | hq
      · simp [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero 0)]
      · simp [DirectSum.of_eq_of_ne _ _ _ hq, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero q)]
    | succ p =>
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, DirectSum.add_apply,
        DirectSum.smul_apply]
      congr 1
      · rcases eq_or_ne q (p + 1) with rfl | hq
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hq]
      · rcases eq_or_ne q p with rfl | hq
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hq,
            DirectSum.of_eq_of_ne _ _ _ (show q + 1 ≠ p + 1 by omega)]

variable (hd : ∀ q x, d q (d q x) = 0) (hFd : ∀ q x, F q (d (q + 1) x) = d q (F q x))
  (hFF : ∀ q x, F q (F (q + 1) x) = 0)

include hd hFd hFF in
/-- The differential has square zero. -/
theorem columnTotal_columnTotal (x : ⨁ q, G q) : columnTotal d F (columnTotal d F x) = 0 := by
  refine DFinsupp.ext fun q => ?_
  rw [columnTotal_apply, columnTotal_apply, columnTotal_apply]
  simp only [map_add, map_zsmul, hd, smul_zero, zero_add, hFF, add_zero, pow_succ, mul_neg_one,
    neg_smul, map_neg, hFd, DFinsupp.zero_apply]
  exact add_neg_cancel (G := G q) _

omit hd hFd hFF in
/-- An element vanishes from some column on. -/
theorem exists_forall_apply_eq_zero (x : ⨁ q, G q) : ∃ N, ∀ q, N ≤ q → x q = 0 := by
  classical
  refine ⟨x.support.sup id + 1, fun q hq => ?_⟩
  by_contra hne
  have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hne)
  simp at this
  omega

include hd hFd hFF in
/-- **The zeroth column is the totalization up to homology** when every second map is bijective on
homology. -/
theorem isHomologyEquiv_zero_column
    (hodd : ∀ i, IsHomologyEquiv (d (2 * i + 1 + 1)) (d (2 * i + 1)) (F (2 * i + 1))) :
    IsHomologyEquiv (d 0) (columnTotal d F) (DirectSum.of G 0) := by
  classical
  have hDD := columnTotal_columnTotal d F hd hFd hFF
  -- removing the last column
  have hstep : ∀ (n : ℕ) (x : ⨁ q, G q), (∀ q, n + 2 ≤ q → x q = 0) →
      (∀ q, 1 ≤ q + 1 → q ≠ 0 → columnTotal d F x q = 0) →
        ∃ z, ∀ q, n + 1 ≤ q → x q - columnTotal d F z q = 0 := by
    intro n x hx hD
    have htop : d (n + 1) (x (n + 1)) = 0 := by
      have h := hD (n + 1) (by omega) (by omega)
      rw [columnTotal_apply, hx (n + 1 + 1) le_rfl, map_zero, add_zero] at h
      have h' := congrArg (((-1 : ℤ) ^ (n + 1)) • ·) h
      simpa [smul_smul, ← mul_pow] using h'
    have hof : ∀ (m : ℕ) (w : G m) (q : ℕ), m < q → columnTotal d F (DirectSum.of G m w) q = 0 :=
      fun m w q hq => by
        rw [columnTotal_apply, DirectSum.of_eq_of_ne _ _ _ hq.ne',
          DirectSum.of_eq_of_ne _ _ _ (show q + 1 ≠ m by omega), map_zero, map_zero, smul_zero,
          add_zero]
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨y, hy, w, hw⟩ := (hodd i).1 _ htop
      refine ⟨DirectSum.of G (2 * i + 1 + 1) y +
        DirectSum.of G (2 * i + 1) (((-1 : ℤ) ^ (2 * i + 1)) • -w), fun q hq => ?_⟩
      rw [map_add, DirectSum.add_apply]
      rcases eq_or_lt_of_le hq with rfl | hlt
      · rw [columnTotal_apply, columnTotal_apply, DirectSum.of_eq_same, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (show 2 * i + 1 ≠ 2 * i + 1 + 1 by omega),
          DirectSum.of_eq_of_ne _ _ _ (show 2 * i + 1 + 1 ≠ 2 * i + 1 by omega), map_zero,
          map_zero, smul_zero, zero_add, add_zero, map_zsmul, smul_smul, ← mul_pow, neg_one_mul,
          neg_neg, one_pow, one_smul, map_neg, hw]
        abel
      · rw [hof _ _ _ hlt, add_zero, hx q (by omega)]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
        · rw [columnTotal_apply, DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne _ _ _ (show (2 * i + 1).succ + 1 ≠ 2 * i + 1 + 1 by omega)]
          simp [hy]
        · rw [hof _ _ _ hlt', sub_zero]
    · have h := hD (2 * i + 1) (by omega) (by omega)
      rw [columnTotal_apply] at h
      obtain ⟨w, hw⟩ := (hodd i).2 _ htop ⟨-(((-1 : ℤ) ^ (2 * i + 1)) • x (2 * i + 1)), by
        rw [map_neg, map_zsmul, neg_eq_iff_add_eq_zero, h]⟩
      refine ⟨DirectSum.of G (2 * i + 1 + 1) (((-1 : ℤ) ^ (2 * i + 1 + 1)) • w), fun q hq => ?_⟩
      rcases eq_or_lt_of_le hq with rfl | hlt
      · rw [columnTotal_apply, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ (show 2 * i + 1 + 1 + 1 ≠ 2 * i + 1 + 1 by omega),
          map_zero, add_zero, map_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
          one_smul, hw, sub_self]
      · rw [hof _ _ _ hlt, sub_zero, hx q (by omega)]
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero y
    induction N generalizing y with
    | zero =>
      exact ⟨0, map_zero _, 0, by rw [map_zero, map_zero, zero_sub,
        show y = 0 from DFinsupp.ext fun q => hN q (Nat.zero_le q), neg_zero]⟩
    | succ N ih =>
      cases N with
      | zero =>
        have e : DirectSum.of G 0 (y 0) = y := DFinsupp.ext fun q => by
          cases q with
          | zero => rw [DirectSum.of_eq_same]
          | succ q => rw [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero q), hN _ (by omega)]
        have h := congrArg (fun v : ⨁ q, G q => v 0) hy
        simp only [columnTotal_apply, hN 1 le_rfl, map_zero, add_zero, pow_zero, one_smul,
          DFinsupp.zero_apply] at h
        exact ⟨y 0, h, 0, by rw [map_zero, e, sub_self]⟩
      | succ n =>
        obtain ⟨z, hz⟩ := hstep n y hN fun q _ _ => by rw [hy, DFinsupp.zero_apply]
        obtain ⟨x, hx, z', hz'⟩ := ih (y - columnTotal d F z)
          (by rw [map_sub, hy, hDD, sub_zero]) fun q hq => by
            rw [DirectSum.sub_apply]
            exact hz q hq
        exact ⟨x, hx, z' - z, by rw [map_sub, hz']; abel⟩
  · obtain ⟨N, hN⟩ := exists_forall_apply_eq_zero z
    induction N generalizing z with
    | zero =>
      obtain rfl : z = 0 := DFinsupp.ext fun q => hN q (Nat.zero_le q)
      have h := congrArg (fun v : ⨁ q, G q => v 0) hz
      simp only [map_zero, DFinsupp.zero_apply, DirectSum.of_eq_same] at h
      exact ⟨0, by rw [map_zero, h]⟩
    | succ N ih =>
      cases N with
      | zero =>
        have h := congrArg (fun v : ⨁ q, G q => v 0) hz
        simp only [columnTotal_apply, hN 1 le_rfl, map_zero, add_zero, pow_zero, one_smul,
          DirectSum.of_eq_same] at h
        exact ⟨z 0, h⟩
      | succ n =>
        obtain ⟨v, hv⟩ := hstep n z hN fun q _ hq => by
          rw [hz, DirectSum.of_eq_of_ne _ _ _ hq]
        exact ih (z - columnTotal d F v) (by rw [map_sub, hz, hDD, sub_zero]) fun q hq => by
          rw [DirectSum.sub_apply]
          exact hv q hq

end SimplicialDifferential
