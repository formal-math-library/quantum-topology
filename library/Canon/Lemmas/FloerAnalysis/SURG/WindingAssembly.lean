/-
The hat homology of a winding diagram from the hooks in its classes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseHypothesis
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.FloerAnalysis.SURG.HookWindow
import Mathlib.Data.ZMod.Basic

/-!
# Assembling the classes of a winding diagram

The hat complex of a winding diagram with `n` turns splits into `n` classes labelled modulo `n`.
When the classes of the labels `l₀ - s` have the rank of the hook of `s` for the `s` in a range,
the others have rank one and the hooks outside the range and the window of `n` are the column or
the row, of rank one, the homology is the sum of the homologies of the hooks over the window.

## Main results

* `FloerAnalysis.Surgery.regionRank_graph`: the rank of a subquotient with one basis element over
  each generator, such as the column and the row.
* `FloerAnalysis.Surgery.regionRank_column_eq_constantPart`, `regionRank_row_eq`.
* `FloerAnalysis.Surgery.regionRank_max_shift`: hooks of gradings that differ by a constant.
* `FloerAnalysis.Surgery.finrank_eq_sum_slopeWindow_of_classes`.
* `FloerAnalysis.Surgery.nonempty_linearEquiv_directSum_hatSurgeryHomology`.
-/

open HeegaardFloer KnotFloer Finsupp Module

open scoped DirectSum

namespace FloerAnalysis.Surgery

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ}

/-- A subquotient whose basis is the graph of a function `σ` has the homology of the complex on
the generators with the entries of `D` along the graph. -/
theorem regionRank_graph {S : Set (ℤ × ℤ)} (σ : G → ℤ)
    (hS : ∀ x a, (a, a + A x) ∈ S ↔ a = σ x) {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hd : ∀ x y, D (single (x, σ x) 1) (y, σ y) = d (single x 1) y) :
    regionRank D A S = finrank (ZMod 2) (differentialHomology d) := by
  let e : G ≃ (regionBasis A S : Set (G × ℤ)) :=
    { toFun := fun x => ⟨(x, σ x), (hS x _).2 rfl⟩
      invFun := fun p => (p : G × ℤ).1
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl ((hS _ _).1 p.2).symm) }
  refine ((homologyEquivOfEquiv (Finsupp.domLCongr (R := ZMod 2) e) ?_).finrank_eq).symm
  refine Counts.ext_entries fun x q => ?_
  obtain ⟨y, rfl⟩ := e.surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
    Equiv.symm_apply_apply]
  rw [projection_apply_single]
  exact (hd x y).symm

/-- The hook of `s + k` for the levels `A + k` is that of `s` for the levels `A`. -/
theorem regionRank_max_shift {A' : G → ℤ} {k : ℤ} (h : ∀ x, A' x = A x + k) (s : ℤ) :
    regionRank D A' {p : ℤ × ℤ | max p.1 (p.2 - (s + k)) = 0} =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} := by
  have : regionBasis A' {p : ℤ × ℤ | max p.1 (p.2 - (s + k)) = 0} =
      (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G × ℤ)) := by
    ext ⟨x, a⟩
    simp only [regionBasis, Set.mem_ofPred_eq, h x]
    grind
  rw [regionRank, regionRank, this]

/-- The labels `l₀ - s` of the window of `n` are all the labels modulo `n`, each once. -/
theorem sum_zmod_eq_sum_slopeWindow {n : ℕ} [NeZero n] (r : ZMod n → ℕ) (l₀ : ℤ) :
    ∑ l, r l = ∑ s ∈ slopeWindow n, r ((l₀ - s : ℤ) : ZMod n) := by
  classical
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hinj : Set.InjOn (fun s : ℤ => ((l₀ - s : ℤ) : ZMod n)) (slopeWindow n : Set ℤ) := by
    intro s hs t ht h
    rw [Finset.mem_coe, mem_slopeWindow] at hs ht
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 h
    have h1 : -(n : ℤ) < n * j := by omega
    have h2 : (n : ℤ) * j < n := by omega
    have : j = 0 := by
      rcases lt_trichotomy j 0 with hj | hj | hj
      · nlinarith
      · exact hj
      · nlinarith
    subst this
    grind
  have hcard : ((slopeWindow (n : ℤ)).image fun s : ℤ => ((l₀ - s : ℤ) : ZMod n)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn hinj, ZMod.card]
      exact_mod_cast card_slopeWindow hn)
  rw [← hcard, Finset.sum_image hinj]

/-- **The classes add up to the window.**  If the class of `l₀ - s` has rank `d s` for the `s`
with `P s`, the other classes have rank `c`, and `d` is `c` at the `s` without `P s` or outside
the window, then the homology has the dimension of the sum of `d` over the window. -/
theorem finrank_eq_sum_slopeWindow_of_classes {X : Type*} [Finite X] {n : ℕ} [NeZero n]
    {lab : X → ZMod n} {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) (l₀ : ℤ) {P : ℤ → Prop} {d : ℤ → ℕ}
    {c : ℕ}
    (middle : ∀ s, P s → finrank (ZMod 2)
      (differentialHomology (levelComponent lab lab {((l₀ - s : ℤ) : ZMod n)} δ)) = d s)
    (ends : ∀ l, (∀ s, P s → l ≠ ((l₀ - s : ℤ) : ZMod n)) →
      finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) = c)
    (far : ∀ s, ¬ P s ∨ s ∉ slopeWindow n → d s = c) :
    finrank (ZMod 2) (differentialHomology δ) = ∑ s ∈ slopeWindow n, d s := by
  rw [finrank_differentialHomology_eq_sum_classes hlab, sum_zmod_eq_sum_slopeWindow _ l₀]
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hP : P s
  · exact middle s hP
  rw [far s (Or.inl hP)]
  by_cases h : ∃ t, P t ∧ ((l₀ - s : ℤ) : ZMod n) = ((l₀ - t : ℤ) : ZMod n)
  · obtain ⟨t, ht, hst⟩ := h
    rw [hst, middle t ht]
    refine far t (Or.inr fun htW => hP ?_)
    rw [mem_slopeWindow] at hs htW
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 hst
    have h1 : -(n : ℤ) < n * j := by omega
    have h2 : (n : ℤ) * j < n := by omega
    have : j = 0 := by
      rcases lt_trichotomy j 0 with hj | hj | hj
      · nlinarith
      · exact hj
      · nlinarith
    subst this
    rwa [show s = t by grind]
  · exact ends _ fun t ht hne => h ⟨t, ht, hne⟩

section KnotComplex

variable {G : Type} (C : KnotComplex G)

/-- The hook of a knot complex has a finite dimensional homology. -/
theorem finite_hatSurgeryHomology (s : ℤ) :
    Module.Finite (ZMod 2) (hatSurgeryHomology C s) := by
  have := C.finite_generator
  have : Finite (regionBasis C.alexander (hookRegion s) : Set (G × ℤ)) :=
    finite_region fun x a b ha hb => by
      simp only [hookRegion, Set.mem_ofPred_eq] at ha hb
      grind
  exact finite_differentialHomology _

/-- The column has the homology of the complex at `U = 0`. -/
theorem regionRank_column_eq_constantPart :
    regionRank (infinityDifferential C.differential) C.alexander {p : ℤ × ℤ | p.1 = 0} =
      finrank (ZMod 2) (differentialHomology (constantPart C.differential)) :=
  regionRank_graph (fun _ => 0) (fun _ _ => Iff.rfl)
    fun x y => infinityDifferential_single_self C x y 0

/-- The row has the homology of any complex on the generators with the entries of the full
differential between the elements of second level zero, as the hat complex at the second
basepoint (`infinityDifferential_row_eq`). -/
theorem regionRank_row_eq {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hd : ∀ x y, infinityDifferential C.differential (single (x, 0 - C.alexander x) 1)
      (y, 0 - C.alexander y) = d (single x 1) y) :
    regionRank (infinityDifferential C.differential) C.alexander {p : ℤ × ℤ | p.2 = 0} =
      finrank (ZMod 2) (differentialHomology d) :=
  regionRank_graph (fun x => 0 - C.alexander x)
    (fun x a => by simp only [Set.mem_ofPred_eq]; grind) hd

/-- Beyond the levels of the generators the hook has rank one when the column and the row have. -/
theorem finrank_hatSurgeryHomology_eq_one
    (hcol : regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0} = 1)
    (hrow : regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.2 = 0} = 1) {s : ℤ}
    (h : (∀ x, C.alexander x ≤ s) ∨ ∀ x, s ≤ C.alexander x) :
    finrank (ZMod 2) (hatSurgeryHomology C s) = 1 := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  rcases h with h | h
  · exact (regionRank_max_of_le h).trans hcol
  · exact (regionRank_max_of_ge (infinityDifferential_translate C) h).trans hrow

/-- **The hat homology of a winding diagram.**  It is the sum over the window of the homologies
of the hooks when the classes of `l₀ - s` have the rank of the hook of `s` for `P s`, the others
rank one, and the `s` without `P s` or outside the window are beyond the levels of the
generators, the column and the row having rank one. -/
theorem nonempty_linearEquiv_directSum_hatSurgeryHomology {X : Type} [Finite X] {n : ℕ}
    [NeZero n] {lab : X → ZMod n} {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) (l₀ : ℤ) {P : ℤ → Prop}
    (middle : ∀ s, P s → finrank (ZMod 2)
      (differentialHomology (levelComponent lab lab {((l₀ - s : ℤ) : ZMod n)} δ)) =
        finrank (ZMod 2) (hatSurgeryHomology C s))
    (ends : ∀ l, (∀ s, P s → l ≠ ((l₀ - s : ℤ) : ZMod n)) →
      finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) = 1)
    (beyond : ∀ s, ¬ P s ∨ s ∉ slopeWindow n →
      (∀ x, C.alexander x ≤ s) ∨ ∀ x, s ≤ C.alexander x)
    (hcol : regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0} = 1)
    (hrow : regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.2 = 0} = 1) :
    Nonempty (differentialHomology δ ≃ₗ[ZMod 2]
      ⨁ s : {s : ℤ // -(n : ℤ) < 2 * s ∧ 2 * s ≤ n}, hatSurgeryHomology C (s : ℤ)) := by
  have : ∀ s, Module.Finite (ZMod 2) (hatSurgeryHomology C s) := finite_hatSurgeryHomology C
  have : Module.Finite (ZMod 2) (differentialHomology δ) := finite_differentialHomology δ
  exact nonempty_linearEquiv_directSum_window _ _
    (finrank_eq_sum_slopeWindow_of_classes hlab l₀ middle ends fun s hs =>
      finrank_hatSurgeryHomology_eq_one C hcol hrow (beyond s hs))

end KnotComplex

end FloerAnalysis.Surgery
