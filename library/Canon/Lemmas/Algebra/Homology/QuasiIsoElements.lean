import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso

/-!
# Quasi-isomorphisms of complexes of modules, read on elements

A map `φ : K ⟶ L` of cochain complexes of modules is a quasi-isomorphism exactly when every
relative cycle is a relative boundary: if `d x = 0` and `φ x + d y = 0`, then `x = -d x'` and
`y = φ x' + d y'` for some `x'`, `y'`. This is the exactness of the mapping cone in elements; it
is the form in which filtrations of total complexes are used.

## Main results

* `CochainComplex.quasiIso_iff_relativeBoundary`
-/

universe v u

open CategoryTheory

namespace CochainComplex

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

theorem f_d_apply (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) :=
  congr($(φ.comm i j) x)

/-- A map of complexes of modules is a quasi-isomorphism iff every relative cycle is a relative
boundary. -/
theorem quasiIso_iff_relativeBoundary (φ : K ⟶ L) : QuasiIso φ ↔
    ∀ (k n m o : ℤ), k + 1 = n → n + 1 = m → m + 1 = o → ∀ (x : K.X m) (y : L.X n),
      K.d m o x = 0 → φ.f m x + L.d n m y = 0 →
        ∃ (x' : K.X n) (y' : L.X k), K.d n m x' = -x ∧ φ.f n x' + L.d k n y' = y := by
  have hiff (i j l : ℤ) (h : i + 1 = j) (h' : j + 1 = l) :=
    HomologicalComplex.moduleCat_quasiIsoAt_iff φ i j l ((ComplexShape.up ℤ).prev_eq' h)
      ((ComplexShape.up ℤ).next_eq' h')
  rw [quasiIso_iff]
  constructor
  · intro hφ k n m o hk hn hm x y hx hxy
    obtain ⟨x₀, hx₀⟩ := ((hiff n m o hn hm).1 (hφ m)).2 x (-y) hx
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hxy)
    obtain ⟨a, w, ha, hw⟩ := ((hiff k n m hk hn).1 (hφ n)).1 (y + φ.f n x₀)
      (by rw [map_add, f_d_apply, ← hx₀, add_comm, hxy])
    refine ⟨-x₀ + a, w, ?_, ?_⟩
    · rw [map_add, map_neg, ha, add_zero, hx₀]
    · rw [map_add, map_neg, add_assoc, ← hw]
      abel
  · intro h n
    rw [hiff (n - 1) n (n + 1) (sub_add_cancel n 1) rfl]
    refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
    · obtain ⟨x', y', hx', hy'⟩ := h (n - 1) n (n + 1) (n + 1 + 1) (sub_add_cancel n 1) rfl rfl 0
        z (map_zero _) (by rw [map_zero, zero_add]; exact hz)
      exact ⟨x', y', by rw [hx', neg_zero], hy'.symm⟩
    · obtain ⟨x', _, hx', _⟩ := h (n - 1 - 1) (n - 1) n (n + 1) (sub_add_cancel _ 1)
        (sub_add_cancel n 1) rfl x (-w) hx (by rw [map_neg, hw, add_neg_cancel])
      exact ⟨-x', by rw [map_neg, hx', neg_neg]⟩

end CochainComplex
