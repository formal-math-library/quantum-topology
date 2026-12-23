/-
Homogeneous homology classes of filtered complexes at a given level.
-/
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Mirror.WPower
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Homogeneous classes of a filtered complex

The levels at which a filtered complex has a class of a given Maslov degree are unchanged by
filtered homotopy equivalences and move with the shifts of the two gradings.  A complex with
one-dimensional homology has classes in one degree only, and there they detect its least level
with a non-zero class, which is `τ` for the hat complex of a knot.

## Main definitions and results

* `FloerAnalysis.HasClass C e m`: a cycle of degree `e` and level `m` is no boundary.
* `FloerAnalysis.hasClass_iff_of_equivalent`, `FloerAnalysis.hasClass_shift_iff`.
* `FloerAnalysis.inducedFiltration_ne_bot_iff_exists_hasClass`.
* `FloerAnalysis.degree_eq_of_hasClass`: one-dimensional homology has one degree.
-/

open GridConcordance GridConcordance.FilteredComplex

namespace FloerAnalysis

variable {C D : FilteredComplex}

/-- A cycle of Maslov degree `e` and level at most `m` is not a boundary. -/
def HasClass (C : FilteredComplex) (e m : ℤ) : Prop :=
  ∃ v, v ∈ C.grading e ∧ v ∈ C.filtration m ∧ C.d v = 0 ∧ v ∉ LinearMap.range C.d

/-- A class at a level is one at every higher level. -/
theorem HasClass.mono {e m m' : ℤ} (h : HasClass C e m) (hm : m ≤ m') : HasClass C e m' := by
  obtain ⟨v, hv, hl, hd, hr⟩ := h
  exact ⟨v, hv, C.monotone_filtration hm hl, hd, hr⟩

/-- An equivalence carries homogeneous classes of every level along. -/
theorem HasClass.of_equivalent (h : C.Equivalent D) {e m : ℤ} (hc : HasClass C e m) :
    HasClass D e m := by
  obtain ⟨-, -, f, g, k, k', hfe, -, -, -, hfm, -, -, -, hf, hg, hgf, -⟩ := h
  obtain ⟨v, hv, hl, hd, hr⟩ := hc
  have hdf : D.d (f v) = 0 := by
    rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hd, map_zero]
  refine ⟨f v, hfe e v hv, hfm m v hl, hdf, fun ⟨u, hu⟩ => hr ⟨g u - k v, ?_⟩⟩
  have h1 := LinearMap.congr_fun hgf v
  have h2 : g (D.d u) = C.d (g u) := LinearMap.congr_fun hg u
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hd, map_zero, add_zero] at h1
  rw [map_sub, h1, ← h2, hu]
  abel

/-- Equivalent complexes have homogeneous classes at the same levels. -/
theorem hasClass_iff_of_equivalent (h : C.Equivalent D) (e m : ℤ) :
    HasClass C e m ↔ HasClass D e m :=
  ⟨fun hc => hc.of_equivalent h, fun hc => hc.of_equivalent h.symm⟩

/-- The degree `e` of a shifted complex is the degree `e - s` of the complex. -/
theorem mem_grading_shift_iff (C : FilteredComplex) (s t e : ℤ) (v : C.Generator →₀ ZMod 2) :
    v ∈ (shiftComplex C s t).grading e ↔ v ∈ C.grading (e - s) := by
  refine (Finsupp.mem_supported (R := ZMod 2) v).trans ((forall₂_congr fun x _ => ?_).trans
    (Finsupp.mem_supported (R := ZMod 2) v).symm)
  change C.maslov x + s = e ↔ C.maslov x = e - s
  omega

/-- The level `m` of a shifted complex is the level `m - t` of the complex. -/
theorem mem_filtration_shift_iff (C : FilteredComplex) (s t m : ℤ) (v : C.Generator →₀ ZMod 2) :
    v ∈ (shiftComplex C s t).filtration m ↔ v ∈ C.filtration (m - t) := by
  refine (Finsupp.mem_supported (R := ZMod 2) v).trans ((forall₂_congr fun x _ => ?_).trans
    (Finsupp.mem_supported (R := ZMod 2) v).symm)
  change C.level x + t ≤ m ↔ C.level x ≤ m - t
  omega

/-- Classes move with the shifts of the gradings. -/
theorem hasClass_shift_iff (C : FilteredComplex) (s t e m : ℤ) :
    HasClass (shiftComplex C s t) e m ↔ HasClass C (e - s) (m - t) :=
  exists_congr fun v => and_congr (mem_grading_shift_iff C s t e v)
    (and_congr (mem_filtration_shift_iff C s t m v) Iff.rfl)

/-- The differential carries the part of degree `e` of a chain to the part of degree `e - 1` of
its boundary. -/
theorem filter_maslov_d (C : FilteredComplex) (e : ℤ) (v : C.Generator →₀ ZMod 2) :
    (C.d v).filter (fun x => C.maslov x = e - 1) = C.d (v.filter fun x => C.maslov x = e) := by
  classical
  set P : C.Generator → Prop := fun x => C.maslov x = e with hP
  have h₁ : C.d (v.filter P) ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y | C.maslov y = e - 1} := by
    refine Counts.apply_mem_supported (R := ZMod 2) (s := {x | P x}) (fun x hx y hy => ?_) ?_
    · have := C.maslov_of_mem_support x y (Finsupp.mem_support_iff.2 hy)
      change C.maslov y = e - 1
      rw [this, show C.maslov x = e from hx]
    · rw [Finsupp.mem_supported]
      exact fun x hx => (Finset.mem_filter.1 (Finsupp.support_filter P v ▸ hx)).2
  have h₂ : C.d (v.filter fun x => ¬ P x) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {y | ¬ C.maslov y = e - 1} := by
    refine Counts.apply_mem_supported (R := ZMod 2) (s := {x | ¬ P x})
      (t := {y | ¬ C.maslov y = e - 1}) (fun x hx y hy hye => hx ?_) ?_
    · have := C.maslov_of_mem_support x y (Finsupp.mem_support_iff.2 hy)
      change C.maslov x = e
      omega
    · rw [Finsupp.mem_supported]
      exact fun x hx => (Finset.mem_filter.1
        (Finsupp.support_filter (fun x => ¬ P x) v ▸ Finset.mem_coe.1 hx)).2
  rw [Finsupp.mem_supported] at h₁ h₂
  rw [show C.d v = C.d (v.filter P) + C.d (v.filter fun x => ¬ P x) by
    rw [← map_add, Finsupp.filter_add_filter_not], Finsupp.filter_add]
  rw [(Finsupp.filter_eq_self_iff (fun y => C.maslov y = e - 1) _).2
      fun y hy => h₁ (Finsupp.mem_support_iff.2 hy),
    (Finsupp.filter_eq_zero_iff (fun y => C.maslov y = e - 1) _).2 fun y hy => by
      by_contra hne
      exact h₂ (Finsupp.mem_support_iff.2 hne) hy, add_zero]

/-- A level has a non-zero class exactly when it has a homogeneous one. -/
theorem inducedFiltration_ne_bot_iff_exists_hasClass (C : FilteredComplex) (m : ℤ) :
    _root_.FilteredComplex.inducedFiltration C.d C.filtration m ≠ ⊥ ↔ ∃ e, HasClass C e m := by
  classical
  rw [_root_.FilteredComplex.inducedFiltration_ne_bot_iff]
  refine ⟨fun ⟨v, hl, hd, hr⟩ => ?_, fun ⟨e, v, _, hl, hd, hr⟩ => ⟨v, hl, hd, hr⟩⟩
  by_contra hno
  push Not at hno
  have hv : ∀ e, v.filter (fun x => C.maslov x = e) ∈ LinearMap.range C.d := fun e => by
    by_contra hne
    refine hno e ⟨_, ?_, ?_, ?_, hne⟩
    · rw [grading, Finsupp.mem_supported, Finsupp.support_filter]
      exact fun x hx => (Finset.mem_filter.1 hx).2
    · rw [FilteredComplex.filtration, Finsupp.mem_supported, Finsupp.support_filter]
      exact fun x hx => (Finsupp.mem_supported _ _).1 hl (Finset.mem_filter.1 hx).1
    · rw [← filter_maslov_d, hd, Finsupp.filter_zero]
  have hsum : v = ∑ e ∈ v.support.image C.maslov, v.filter (fun x => C.maslov x = e) := by
    ext x
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply, Finset.sum_ite_eq, Finset.mem_image, Finsupp.mem_support_iff]
    split_ifs with hx
    · rfl
    · by_contra h0
      exact hx ⟨x, h0, rfl⟩
  exact hr (hsum ▸ Submodule.sum_mem _ fun e _ => hv e)

/-- A complex with one-dimensional homology has classes in one degree only. -/
theorem degree_eq_of_hasClass
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    {e e' m m' : ℤ} (hc : HasClass C e m) (hc' : HasClass C e' m') : e = e' := by
  classical
  obtain ⟨v, hv, -, hd, hr⟩ := hc
  obtain ⟨v', hv', -, hd', hr'⟩ := hc'
  by_contra hne
  have hle : LinearMap.ker C.d = LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {v} := by
    refine (Submodule.eq_of_le_of_finrank_le (sup_le ?_ ?_) ?_).symm
    · exact LinearMap.range_le_ker_iff.2 C.d_comp_d
    · rwa [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    · rw [h]
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne le_sup_left fun h0 => hr (by
          rw [h0]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  have hmem : v' ∈ LinearMap.ker C.d := hd'
  rw [hle] at hmem
  obtain ⟨_, ⟨u, rfl⟩, w, hw, huw⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine hr' ⟨u.filter (fun x => C.maslov x = e' + 1), ?_⟩
  rw [← filter_maslov_d, show e' + 1 - 1 = e' from add_sub_cancel_right e' 1,
    show C.d u = v' - a • v from eq_sub_of_add_eq huw, Finsupp.filter_sub,
    (Finsupp.filter_eq_self_iff (fun y => C.maslov y = e') _).2 fun y hy =>
      (Finsupp.mem_supported _ _).1 hv' (Finsupp.mem_support_iff.2 hy),
    (Finsupp.filter_eq_zero_iff (fun y => C.maslov y = e') _).2 fun y hy => by
      have hvy : v y = 0 := by
        by_contra h0
        exact hne (((Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 h0)).symm.trans hy)
      rw [Finsupp.smul_apply, hvy, smul_zero], sub_zero]

end FloerAnalysis
