/-
Tests for completions for filtrations.
-/
import Canon.GoldmanTuraev.Completion
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Tests for completions for filtrations

* For a decreasing family the completion is the inverse limit of the quotients, and for the
  powers of an ideal it is Mathlib's adic completion.
* The filtration of the completion induces that of the module, is decreasing with it and
  separated, and its quotients are those of the module.
* For the trivial family `F m = ⊥` the module is its own completion; for `F m = ⊤` it is zero.
* The finite sequences, filtered by where they start, have as completion all sequences: the
  constant sequence `1` is in the completion and is no finite sequence, and a family of residues
  that do not fit together is not in it.
-/

noncomputable section

namespace GoldmanTuraev.CompletionSanity

open Submodule

/-- The finite rational sequences that start at the place `m` or later. -/
def tailFiltration (m : ℕ) : Submodule ℚ (ℕ →₀ ℚ) :=
  Finsupp.supported ℚ ℚ (Set.Ici m)

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For a decreasing family, the completion is the inverse limit: the families in which every
higher residue maps to the lower one. -/
theorem mem_iff_factor (F : ℕ → Submodule R M) (hF : Antitone F) (s : (m : ℕ) → M ⧸ F m) :
    s ∈ filtrationCompletion F ↔ ∀ m m' (h : m ≤ m'), factor (hF h) (s m') = s m := by
  constructor
  · intro hs m m' h
    obtain ⟨a, ha, ha'⟩ := hs m m'
    rw [← ha', ← ha]
    rfl
  · intro hs m m'
    rcases le_total m m' with h | h
    · obtain ⟨a, ha⟩ := (F m').mkQ_surjective (s m')
      exact ⟨a, by rw [← hs m m' h, ← ha]; rfl, ha⟩
    · obtain ⟨a, ha⟩ := (F m).mkQ_surjective (s m)
      exact ⟨a, ha, by rw [← hs m' m h, ← ha]; rfl⟩

/-- For the powers of an ideal the completion is Mathlib's adic completion, as a submodule of
the product of the quotients. -/
theorem filtrationCompletion_pow_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    filtrationCompletion (fun n => (I ^ n • ⊤ : Submodule R M)) = AdicCompletion.submodule I M := by
  have hanti : Antitone fun n => (I ^ n • ⊤ : Submodule R M) := fun _ _ h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  exact Submodule.ext fun s =>
    (mem_iff_factor _ hanti s).trans ⟨fun h {_ _} hmn => h _ _ hmn, fun h _ _ hmn => h hmn⟩

/-- The image of an element has its residue at every level. -/
theorem of_apply (F : ℕ → Submodule R M) (a : M) (m : ℕ) :
    (filtrationCompletion.of F a).1 m = (F m).mkQ a :=
  rfl

/-- The filtration of the completion restricts to the one of the module. -/
theorem of_mem_filtration_iff (F : ℕ → Submodule R M) (a : M) (p : ℕ) :
    filtrationCompletion.of F a ∈ filtrationCompletion.filtration F p ↔ a ∈ F p :=
  Submodule.Quotient.mk_eq_zero _

/-- An element of the first level of the finite sequences is not in the second. -/
theorem filtration_strict :
    filtrationCompletion.of tailFiltration (Finsupp.single 1 1) ∈
        filtrationCompletion.filtration tailFiltration 1 ∧
      filtrationCompletion.of tailFiltration (Finsupp.single 1 1) ∉
        filtrationCompletion.filtration tailFiltration 2 := by
  rw [of_mem_filtration_iff, of_mem_filtration_iff]
  simp [tailFiltration, Finsupp.mem_supported]

/-- For a decreasing family the filtration of the completion is decreasing. -/
theorem filtration_antitone (F : ℕ → Submodule R M) (hF : Antitone F) :
    Antitone (filtrationCompletion.filtration F) := fun p q h s hs => by
  change s.1 p = 0
  rw [← (mem_iff_factor F hF s.1).1 s.2 p q h, show s.1 q = 0 from hs, map_zero]

/-- The filtration of the completion is separated. -/
theorem filtration_separated (F : ℕ → Submodule R M) :
    ⨅ p, filtrationCompletion.filtration F p = ⊥ := by
  rw [eq_bot_iff]
  exact fun s hs => Subtype.ext (funext fun p => (Submodule.mem_iInf _).1 hs p)

/-- The quotient of the completion by a level is that of the module: the projection to it is
onto, and the module is dense. -/
theorem exists_of_sub_mem_filtration (F : ℕ → Submodule R M) (s : filtrationCompletion F) (p : ℕ) :
    ∃ a, s - filtrationCompletion.of F a ∈ filtrationCompletion.filtration F p := by
  obtain ⟨a, ha⟩ := (F p).mkQ_surjective (s.1 p)
  exact ⟨a, sub_eq_zero.2 ha.symm⟩

/-- A module is complete for every family with a zero member: an element of the completion is
fixed by its residue at that level. -/
theorem of_bijective_of_eq_bot {F : ℕ → Submodule R M} {k : ℕ} (hk : F k = ⊥) :
    Function.Bijective (filtrationCompletion.of F) := by
  have hinj : Function.Injective (F k).mkQ := by
    rw [← LinearMap.ker_eq_bot, ker_mkQ, hk]
  constructor
  · exact fun a b h => hinj (congrArg (fun s : filtrationCompletion F => s.1 k) h)
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha, -⟩ := hs k k
    refine ⟨a, Subtype.ext (funext fun m => ?_)⟩
    obtain ⟨b, hb, hb'⟩ := hs k m
    obtain rfl := hinj (ha.trans hb.symm)
    exact hb'

/-- For the zero family a module is its own completion. -/
theorem of_bot_bijective :
    Function.Bijective (filtrationCompletion.of fun _ : ℕ => (⊥ : Submodule R M)) :=
  of_bijective_of_eq_bot (k := 0) rfl

/-- For the whole family the completion is zero. -/
theorem completion_top (s : filtrationCompletion fun _ : ℕ => (⊤ : Submodule R M)) : s = 0 := by
  refine Subtype.ext (funext fun m => ?_)
  obtain ⟨a, ha⟩ := (⊤ : Submodule R M).mkQ_surjective (s.1 m)
  rw [← ha]
  exact (Submodule.Quotient.mk_eq_zero _).2 mem_top

/-- The residues of the sequence `1, 1, 1, …`. -/
def ones (m : ℕ) : (ℕ →₀ ℚ) ⧸ tailFiltration m :=
  (tailFiltration m).mkQ (∑ i ∈ Finset.range m, Finsupp.single i 1)

theorem ones_mem : ones ∈ filtrationCompletion tailFiltration := by
  intro m m'
  refine ⟨∑ i ∈ Finset.range (max m m'), Finsupp.single i 1, ?_, ?_⟩ <;>
    · refine (Submodule.Quotient.eq _).2 ((Finsupp.mem_supported' ℚ _).2 fun i hi => ?_)
      simp only [Set.mem_Ici, not_le] at hi
      simp [Finsupp.single_apply, Finset.sum_ite_eq', hi]

/-- The completion can be larger than the module: the constant sequence `1` comes from no finite
sequence. -/
theorem of_not_surjective :
    ¬Function.Surjective (filtrationCompletion.of tailFiltration) := by
  intro h
  obtain ⟨a, ha⟩ := h ⟨ones, ones_mem⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset a.support
  have hm : (tailFiltration (i + 1)).mkQ a = ones (i + 1) :=
    congrArg (fun s : filtrationCompletion tailFiltration => s.1 (i + 1)) ha
  have h0 := (Finsupp.mem_supported' ℚ _).1 ((Submodule.Quotient.eq _).1 hm) i (by simp)
  simp [Finsupp.notMem_support_iff.1 hi, Finsupp.single_apply] at h0

/-- Residues that do not fit together are not in the completion. -/
theorem not_mem :
    (fun m => (tailFiltration m).mkQ (Finsupp.single 0 (m : ℚ))) ∉
      filtrationCompletion tailFiltration := by
  intro h
  obtain ⟨a, h1, h2⟩ := h 1 2
  have e1 := (Finsupp.mem_supported' ℚ _).1 ((Submodule.Quotient.eq _).1 h1) 0 (by simp)
  have e2 := (Finsupp.mem_supported' ℚ _).1 ((Submodule.Quotient.eq _).1 h2) 0 (by simp)
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at e1 e2
  norm_num at e1 e2
  simp [sub_eq_zero] at e1 e2
  rw [e1] at e2
  norm_num at e2

end GoldmanTuraev.CompletionSanity

end
