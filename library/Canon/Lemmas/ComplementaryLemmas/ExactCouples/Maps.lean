import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic.CoupleMap
import Canon.Lemmas.ComplementaryLemmas.ExactCouples.Detection

/-!
# Maps of exact couples and differentials

A map of exact couples commutes with the differentials of the spectral sequences, carries permanent
cycles to permanent cycles, preserves the filtration of `D^{0,*}`, and sends a class detected by `x`
to a class weakly detected by the image of `x`.
-/

universe w

open CategoryTheory ComplementaryLemmas.ExactCouples

noncomputable section

namespace ComplementaryLemmas.CoupleMap

variable {X Y : ExactCouple.{w}} {d : ℤ} (f : CoupleMap X Y d)

/-- A map of exact couples commutes with the maps `iᵃ`. -/
theorem D_iIter (a : ℕ) : ∀ (s t n m : ℤ) (h : s + a = t) (hm : n + d = m) (x : X.D t n),
    (f.D s n m hm).hom ((X.iIter a s t n h).hom x) =
      (Y.iIter a s t m h).hom ((f.D t n m hm).hom x) := by
  induction a with
  | zero =>
    intro s t n m h hm x
    obtain rfl : t = s := by omega
    rfl
  | succ a ih =>
    intro s t n m h hm x
    have e := ConcreteCategory.congr_hom (f.i_comp s (s + 1) rfl n m hm)
      ((X.iIter a (s + 1) t n (by omega)).hom x)
    exact e.trans (congrArg (Y.i s (s + 1) rfl m).hom (ih (s + 1) t n m (by omega) hm x))

/-- The action on pages, on the class of a cycle. -/
theorem page_pageMk (r : ℕ+) (s n m : ℤ) (hm : n + d = m) (x : cycles X r s n) :
    f.page r s n m hm (pageMk X r s n x) =
      pageMk Y r s m ⟨(f.E s n m hm).hom x, f.E_mem_cycles _ s n m hm x x.2⟩ := rfl

/-- A map of exact couples commutes with the differentials `d_r`. -/
theorem page_d (r : ℕ+) (s n m : ℤ) (hm : n + d = m) (hm' : n + 1 + d = m + 1)
    (x : X.page r s n) :
    f.page r (s + r) (n + 1) (m + 1) hm' ((X.d r s n).hom x) =
      (Y.d r s m).hom (f.page r s n m hm x) := by
  obtain ⟨z, rfl⟩ : ∃ z, pageMk X r s n z = x := QuotientAddGroup.mk'_surjective _ x
  have h : s + 1 + r.natPred = s + r := by have := PNat.natPred_add_one r; omega
  obtain ⟨y, hy⟩ := (range_iIter X r.natPred (s + 1) (s + r) (n + 1) h).ge z.2
  rw [d_pageMk r z y h hy, page_pageMk, page_pageMk,
    d_pageMk r _ ((f.D (s + r) (n + 1) (m + 1) hm').hom y) h]
  · exact congrArg (pageMk Y r (s + r) (m + 1)) (Subtype.ext
      (ConcreteCategory.congr_hom (f.j_comp (s + r) (n + 1) (m + 1) hm') y))
  · rw [← D_iIter, hy]
    exact ConcreteCategory.congr_hom
      (f.k_comp s (s + 1) rfl n (n + 1) rfl m (m + 1) rfl hm hm') z.1

/-- A map of exact couples sends a permanent cycle `e` of `E_2` with class `x` in `E_∞` to a
permanent cycle with class the image of `x`. -/
theorem survivesTo {s n : ℤ} (m : ℤ) (hm : n + d = m) {e : X.page 2 s n} {x : X.pageInfty s n}
    (h : X.SurvivesTo e x) : Y.SurvivesTo (f.page 2 s n m hm e) (f.pageInfty s n m hm x) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(f.E s n m hm).hom z, AddSubgroup.mem_iInf.2 fun a =>
    f.E_mem_cycles a s n m hm z (AddSubgroup.mem_iInf.1 hz a), rfl, rfl⟩

/-- A map of exact couples does not lower the filtration of `D^{0,*}`. -/
theorem D_mem_filtration {s : ℕ} {n : ℤ} (m : ℤ) (hm : n + d = m) {y : X.D 0 n}
    (hy : y ∈ X.filtration s n) : (f.D 0 n m hm).hom y ∈ Y.filtration s m := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨(f.D s n m hm).hom z, (f.D_iIter s 0 s n m (zero_add _) hm z).symm⟩

/-- A map of exact couples commutes with `y ↦ [j y]`. -/
theorem pageInfty_toPageInfty (s n m : ℤ) (hm : n + d = m) (y : X.D s n) :
    f.pageInfty s n m hm (X.toPageInfty s n y) = Y.toPageInfty s m ((f.D s n m hm).hom y) :=
  congrArg (QuotientAddGroup.mk' _)
    (Subtype.ext (ConcreteCategory.congr_hom (f.j_comp s n m hm) y))

/-- A map of exact couples sends a class detected by `x` to a class weakly detected by the image of
`x`, if `i` is injective in negative filtration in the target. -/
theorem weaklyDetects (hY : ∀ s₀ s₁ h n, s₀ < 0 → Function.Injective (Y.i s₀ s₁ h n).hom) {s : ℕ}
    {n : ℤ} (m : ℤ) (hm : n + d = m) {y : X.D 0 n} {x : X.pageInfty s n}
    (h : X.WeaklyDetects y s x) :
    Y.WeaklyDetects ((f.D 0 n m hm).hom y) s (f.pageInfty s n m hm x) := by
  obtain ⟨-, y', rfl, rfl⟩ | ⟨rfl, h⟩ := h
  · rw [f.D_iIter s 0 s n m (zero_add _) hm, pageInfty_toPageInfty]
    exact weaklyDetects_toPageInfty hY _
  · exact Or.inr ⟨map_zero _, f.D_mem_filtration m hm h⟩

end ComplementaryLemmas.CoupleMap
