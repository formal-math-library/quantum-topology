/-
The shifts of a cube of graded spaces: each crossing has one at merges and one at splits.
-/
import Canon.Lemmas.Diagram.OneCircleInterlacement
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Axioms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The shifts of a cube of graded spaces

By the binomial dimensions a merge keeps degrees or lowers them by one and a split keeps them or
raises them by one.  Along a square at which two crossings keep their behaviour the composites do
not vanish, and the two shifts of a crossing agree, since the extreme degrees would otherwise lie
in a kernel or an image where they cannot.  So a crossing has one shift at merges and one at
splits.  At a state with one circle interlaced crossings have the same two shifts, and at an
interlaced pair of splits of one circle these differ by one.  When all crossings are joined by
interlacing, the degrees or the reversed degrees are normal.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 6.1
and 6.2.

## Main results

* `FloerAnalysis.Rigidity.IsGradedCube.shift_eq`: a crossing has one shift at merges and one at
  splits.
* `FloerAnalysis.Rigidity.IsGradedCube.reflect`: the reversed degrees.
* `FloerAnalysis.Rigidity.IsGradedCube.exists_isNormal`: normal degrees exist.
-/

namespace FloerAnalysis.Rigidity

open Diagram Diagram.PD Module

/-! ### Homogeneous maps -/

section Shift

variable {M N L : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
  [AddCommGroup L] [Module (ZMod 2) L] {F : M →ₗ[ZMod 2] N} {G : N →ₗ[ZMod 2] L}
  {P : ℤ → Submodule (ZMod 2) M} {Q : ℤ → Submodule (ZMod 2) N}
  {R : ℤ → Submodule (ZMod 2) L} {σ τ : ℤ}

theorem IsShift.mem (h : IsShift F P Q σ) {j : ℤ} {x : M} (hx : x ∈ P j) :
    F x ∈ Q (j + σ) :=
  h j (Submodule.mem_map_of_mem hx)

theorem IsShift.comp (hF : IsShift F P Q σ) (hG : IsShift G Q R τ) :
    IsShift (G ∘ₗ F) P R (σ + τ) := fun j => by
  rw [Submodule.map_comp, ← add_assoc]
  exact (Submodule.map_mono (hF j)).trans (hG _)

/-- A map that does not vanish has at most one shift. -/
theorem IsShift.unique (hF : IsShift F P Q σ) (hF' : IsShift F P Q τ) (hP : iSup P = ⊤)
    (hQ : iSupIndep Q) (h0 : F ≠ 0) : σ = τ := by
  by_contra hne
  refine h0 (LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_))
  rw [← hP]
  refine iSup_le fun j x hx => ?_
  have hd : Disjoint (Q (j + σ)) (Q (j + τ)) :=
    hQ.pairwiseDisjoint fun e => hne (add_left_cancel e)
  exact LinearMap.mem_ker.2 (Submodule.disjoint_def.1 hd _ (hF.mem hx) (hF'.mem hx))

/-- Degrees reversed at both ends. -/
theorem IsShift.reflect {P' : ℤ → Submodule (ZMod 2) M} {Q' : ℤ → Submodule (ZMod 2) N}
    {a b : ℤ} (h : IsShift F P Q σ) (hP : ∀ j, P' j = P (a - j))
    (hQ : ∀ j, Q' j = Q (b - j)) : IsShift F P' Q' (b - a - σ) := fun j => by
  rw [hP, hQ, show b - (j + (b - a - σ)) = a - j + σ by ring]
  exact h _

/-- The image avoids a degree that comes from no degree. -/
theorem IsShift.range_le (h : IsShift F P Q σ) (hP : iSup P = ⊤) {i : ℤ}
    (hi : P (i - σ) = ⊥) : LinearMap.range F ≤ ⨆ m ≠ i, Q m := by
  rw [← Submodule.map_top, ← hP, Submodule.map_iSup]
  refine iSup_le fun j => ?_
  rcases eq_or_ne (j + σ) i with e | e
  · rw [show j = i - σ by omega, hi, Submodule.map_bot]
    exact bot_le
  · exact (h j).trans (le_iSup₂_of_le (j + σ) e le_rfl)

/-- The component of a vector in one degree is what the map sees in the shifted degree. -/
theorem IsShift.exists_component (h : IsShift F P Q σ) (hP : iSup P = ⊤) (hQ : iSupIndep Q)
    (j : ℤ) (x : M) (hx : F x ∈ Q (j + σ)) :
    ∃ a ∈ P j, ∃ r ∈ ⨆ i ≠ j, P i, x = a + r ∧ F a = F x := by
  have hmem : x ∈ P j ⊔ ⨆ i ≠ j, P i := by
    rw [← iSup_split_single P j, hP]
    trivial
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.1 hmem
  refine ⟨a, ha, r, hr, rfl, ?_⟩
  have hle : (⨆ i ≠ j, P i).map F ≤ ⨆ m ≠ j + σ, Q m := by
    simp only [Submodule.map_iSup]
    exact iSup₂_le fun i hi =>
      (h i).trans (le_iSup₂_of_le (i + σ) (fun e => hi (add_right_cancel e)) le_rfl)
  have hFr : F r ∈ Q (j + σ) := by
    have := Submodule.sub_mem _ hx (h.mem ha)
    rwa [map_add, add_sub_cancel_left] at this
  rw [map_add, Submodule.disjoint_def.1 (hQ (j + σ)) _ hFr (hle (Submodule.mem_map_of_mem hr)),
    add_zero]

/-- The kernel avoids a degree on which the map is one to one. -/
theorem IsShift.ker_le (h : IsShift F P Q σ) (hP : iSup P = ⊤) (hQ : iSupIndep Q) {j : ℤ}
    (hj : Disjoint (P j) (LinearMap.ker F)) : LinearMap.ker F ≤ ⨆ i ≠ j, P i := fun x hx => by
  obtain ⟨a, ha, r, hr, rfl, hFa⟩ :=
    h.exists_component hP hQ j x (by rw [LinearMap.mem_ker.1 hx]; exact zero_mem _)
  rw [LinearMap.mem_ker.1 hx] at hFa
  rwa [Submodule.disjoint_def.1 hj a ha (LinearMap.mem_ker.2 hFa), zero_add]

/-- A line with an image in a degree that is not zero is not killed by a map onto. -/
theorem IsShift.disjoint_ker (h : IsShift F P Q σ) (hP : iSup P = ⊤) (hQ : iSupIndep Q)
    (hF : Function.Surjective F) {j : ℤ} (h1 : finrank (ZMod 2) (P j) = 1)
    (hne : Q (j + σ) ≠ ⊥) : Disjoint (P j) (LinearMap.ker F) := by
  have : FiniteDimensional (ZMod 2) (P j) := Module.finite_of_finrank_eq_succ h1
  by_contra hd
  rw [disjoint_iff] at hd
  have hle : P j ⊓ LinearMap.ker F = P j :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by
      rw [h1]
      exact Submodule.one_le_finrank_iff.2 hd)
  refine hne (eq_bot_iff.2 fun y hy => ?_)
  obtain ⟨x, rfl⟩ := hF y
  obtain ⟨a, ha, -, -, -, hFa⟩ := h.exists_component hP hQ j x hy
  rw [Submodule.mem_bot, ← hFa]
  exact LinearMap.mem_ker.1 (inf_eq_left.1 hle ha)

/-- A one to one map fills a line of the target that a nonzero degree goes to. -/
theorem IsShift.le_range (h : IsShift F P Q σ) (hF : Function.Injective F) {j : ℤ}
    (h1 : finrank (ZMod 2) (Q (j + σ)) = 1) (hne : P j ≠ ⊥) :
    Q (j + σ) ≤ LinearMap.range F := by
  have : FiniteDimensional (ZMod 2) (Q (j + σ)) := Module.finite_of_finrank_eq_succ h1
  have : FiniteDimensional (ZMod 2) ((P j).map F) := Submodule.finiteDimensional_of_le (h j)
  have hne' : (P j).map F ≠ ⊥ := fun e => hne <| by
    rw [← Submodule.map_bot F] at e
    exact Submodule.map_injective_of_injective hF e
  rw [← Submodule.eq_of_le_of_finrank_le (h j)
    (by rw [h1]; exact Submodule.one_le_finrank_iff.2 hne')]
  exact LinearMap.map_le_range

end Shift

/-! ### The cube -/

namespace IsGradedCube

variable {E : PD} {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  {part : ∀ s, ℤ → Submodule (ZMod 2) (V s)} {F : ∀ s t, V s →ₗ[ZMod 2] V t}

variable (h : IsGradedCube part F)
include h

theorem iSup_part (s : E.State) : iSup (part s) = ⊤ :=
  (h.internal s).submodule_iSup_eq_top

theorem iSupIndep_part (s : E.State) : iSupIndep (part s) :=
  (h.internal s).submodule_iSupIndep

theorem part_eq_bot (s : E.State) (j : ℤ) (hj : j < 0 ∨ ((circles s - 1 : ℕ) : ℤ) < j) :
    part s j = ⊥ := by
  have := h.finite s
  rw [← Submodule.finrank_eq_zero, h.finrank_part]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

theorem part_ne_bot (s : E.State) (j : ℤ) (h0 : 0 ≤ j) (h1 : j ≤ ((circles s - 1 : ℕ) : ℤ)) :
    part s j ≠ ⊥ := by
  have := h.finite s
  rw [Ne, ← Submodule.finrank_eq_zero, h.finrank_part, if_pos h0]
  exact (Nat.choose_pos (by omega)).ne'

theorem range_of_part_ne_bot (s : E.State) (j : ℤ) (hj : part s j ≠ ⊥) :
    0 ≤ j ∧ j ≤ ((circles s - 1 : ℕ) : ℤ) := by
  by_contra h'
  exact hj (h.part_eq_bot s j (by omega))

/-- The lowest and the highest degree are lines. -/
theorem finrank_extreme (s : E.State) (j : ℤ) (hj : j = 0 ∨ j = ((circles s - 1 : ℕ) : ℤ)) :
    finrank (ZMod 2) (part s j) = 1 := by
  rcases hj with rfl | rfl <;> simp [h.finrank_part]

/-- The dimension of a space. -/
theorem finrank_space (s : E.State) : finrank (ZMod 2) (V s) = 2 ^ (circles s - 1) := by
  have := h.finite s
  set n := circles s - 1 with hn
  let ι : Fin (n + 1) → ℤ := fun i => ((i : ℕ) : ℤ)
  have hint : DirectSum.IsInternal fun i => part s (ι i) := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(h.iSupIndep_part s).comp fun i k e => Fin.ext (Int.ofNat_inj.1 e), eq_top_iff.2 ?_⟩
    rw [← h.iSup_part s]
    refine iSup_le fun j => ?_
    by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
    · exact le_iSup_of_le ⟨j.toNat, by omega⟩ (by simp [ι, hj.1])
    · rw [h.part_eq_bot s j (by omega)]
      exact bot_le
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hint).finrank_eq,
    Module.finrank_directSum]
  have hι : ∀ i : Fin (n + 1), finrank (ZMod 2) (part s (ι i)) = n.choose i := fun i => by
    simp [ι, h.finrank_part, hn]
  rw [Finset.sum_congr rfl fun i _ => hι i, Fin.sum_univ_eq_sum_range fun i => n.choose i]
  exact Nat.sum_range_choose n

omit h in
theorem one_le_circles (s : E.State) (c : E.Crossing) : 1 ≤ circles s :=
  Fintype.card_pos_iff.2 ⟨E.dartCircle s (c, 0)⟩

omit h in
/-- A merge goes from two circles or more to one less. -/
theorem circles_merge {s : E.State} {c : E.Crossing} (hc : ¬ E.IsSelfMeet s c) :
    circles (toggle s c) + 1 = circles s := by
  rcases card_circle_toggle s c with h' | h'
  exacts [absurd h'.1 hc, h'.2]

omit h in
/-- A split adds a circle. -/
theorem circles_split {s : E.State} {c : E.Crossing} (hc : E.IsSelfMeet s c) :
    circles (toggle s c) = circles s + 1 := by
  rcases card_circle_toggle s c with h' | h'
  exacts [h'.2, absurd hc h'.1]

theorem exists_ne_zero (s : E.State) (j : ℤ) (h0 : 0 ≤ j)
    (h1 : j ≤ ((circles s - 1 : ℕ) : ℤ)) : ∃ x ∈ part s j, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (h.part_ne_bot s j h0 h1)

theorem merge_ne_zero {s : E.State} {c : E.Crossing} (h0 : s c = false)
    (hc : ¬ E.IsSelfMeet s c) : F s (toggle s c) ≠ 0 := fun e => by
  obtain ⟨y, -, hy⟩ := h.exists_ne_zero (toggle s c) 0 le_rfl (by omega)
  obtain ⟨x, hx⟩ := h.surjective s c h0 hc y
  exact hy (by rw [← hx, e, LinearMap.zero_apply])

theorem split_ne_zero {s : E.State} {c : E.Crossing} (h0 : s c = false)
    (hc : E.IsSelfMeet s c) : F s (toggle s c) ≠ 0 := fun e => by
  obtain ⟨x, -, hx⟩ := h.exists_ne_zero s 0 le_rfl (by omega)
  exact hx (h.injective s c h0 hc (by simp [e]))

/-- An edge has at most one shift. -/
theorem shift_unique {s : E.State} {c : E.Crossing} (h0 : s c = false) {σ τ : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hτ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) τ) : σ = τ := by
  refine hσ.unique hτ (h.iSup_part s) (h.iSupIndep_part _) ?_
  by_cases hc : E.IsSelfMeet s c
  exacts [h.split_ne_zero h0 hc, h.merge_ne_zero h0 hc]

/-- A merge keeps degrees or lowers them by one. -/
theorem merge_shift {s : E.State} {c : E.Crossing} (h0 : s c = false) (hc : ¬ E.IsSelfMeet s c)
    {σ : ℤ} (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ) :
    σ = 0 ∨ σ = -1 := by
  have ht := circles_merge hc
  have h1 := one_le_circles (toggle s c) c
  have key : ∀ i, part (toggle s c) i ≠ ⊥ → part s (i - σ) ≠ ⊥ := fun i hi hb => hi <| by
    have := hσ.range_le (h.iSup_part s) hb
    rw [LinearMap.range_eq_top.2 (h.surjective s c h0 hc), top_le_iff] at this
    simpa [this] using h.iSupIndep_part (toggle s c) i
  have a := h.range_of_part_ne_bot _ _ (key 0 (h.part_ne_bot _ _ le_rfl (by omega)))
  have b := h.range_of_part_ne_bot _ _
    (key _ (h.part_ne_bot (toggle s c) ((circles (toggle s c) - 1 : ℕ) : ℤ) (by omega) le_rfl))
  omega

/-- A split keeps degrees or raises them by one. -/
theorem split_shift {s : E.State} {c : E.Crossing} (h0 : s c = false) (hc : E.IsSelfMeet s c)
    {σ : ℤ} (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ) :
    σ = 0 ∨ σ = 1 := by
  have ht := circles_split hc
  have h1 := one_le_circles s c
  have key : ∀ j, part s j ≠ ⊥ → part (toggle s c) (j + σ) ≠ ⊥ := fun j hj hb => by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    have := hσ.mem hx
    rw [hb, Submodule.mem_bot] at this
    exact hx0 (h.injective s c h0 hc (by rw [this, map_zero]))
  have a := h.range_of_part_ne_bot _ _ (key 0 (h.part_ne_bot _ _ le_rfl (by omega)))
  have b := h.range_of_part_ne_bot _ _
    (key _ (h.part_ne_bot s ((circles s - 1 : ℕ) : ℤ) (by omega) le_rfl))
  omega

/-! ### Squares -/

/-- Two merges that stay merges keep their shifts. -/
theorem shift_merge_merge {s : E.State} {c g : E.Crossing} (hc : s c = false) (hg : s g = false)
    (hne : c ≠ g) (mc : ¬ E.IsSelfMeet s c) (mg : ¬ E.IsSelfMeet s g)
    (mgc : ¬ E.IsSelfMeet (toggle s g) c) (mcg : ¬ E.IsSelfMeet (toggle s c) g) {σ τ ρ π : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hρ : IsShift (F s (toggle s g)) (part s) (part (toggle s g)) ρ)
    (hτ : IsShift (F (toggle s g) (toggle (toggle s g) c)) (part (toggle s g))
      (part (toggle (toggle s g) c)) τ)
    (hπ : IsShift (F (toggle s c) (toggle (toggle s c) g)) (part (toggle s c))
      (part (toggle (toggle s c) g)) π) : σ = τ := by
  have hgc : toggle s g c = false := by rw [toggle_of_ne s hne, hc]
  have hcg : toggle s c g = false := by rw [toggle_of_ne s hne.symm, hg]
  have comm := h.comm s c g hc hg hne
  have sR := h.surjective _ _ hgc mgc
  have vτ := h.merge_shift hgc mgc hτ
  have vπ := h.merge_shift hcg mcg hπ
  rw [toggle_comm s g c] at hτ sR
  set T := toggle (toggle s c) g with hT
  have surj : Function.Surjective (F (toggle s c) T ∘ₗ F s (toggle s c)) :=
    (h.surjective _ _ hcg mcg).comp (h.surjective _ _ hc mc)
  have n1 := circles_merge mc
  have n2 := circles_merge mg
  have n3 := circles_merge mcg
  rw [← hT] at n3
  have k1 := one_le_circles T c
  have hcomp₁ := hσ.comp hπ
  have hcomp₂ := hρ.comp hτ
  rw [← comm] at hcomp₂
  have e := hcomp₁.unique hcomp₂ (h.iSup_part s) (h.iSupIndep_part T) fun e => by
    obtain ⟨y, -, hy⟩ := h.exists_ne_zero T 0 le_rfl (by omega)
    obtain ⟨x, hx⟩ := surj y
    exact hy (by rw [← hx, e, LinearMap.zero_apply])
  rcases eq_or_ne σ ρ with rfl | hne'
  swap
  · have := h.merge_shift hc mc hσ
    have := h.merge_shift hg mg hρ
    omega
  by_contra hστ
  -- an extreme degree that both merges keep and the composite kills
  have v := h.merge_shift hc mc hσ
  obtain ⟨j, hj, hj1, hj2, hj3⟩ : ∃ j : ℤ, (j = 0 ∨ j = ((circles s - 1 : ℕ) : ℤ)) ∧
      0 ≤ j + σ ∧ j + σ ≤ ((circles (toggle s c) - 1 : ℕ) : ℤ) ∧
      (j + (σ + π) < 0 ∨ ((circles T - 1 : ℕ) : ℤ) < j + (σ + π)) := by
    rcases v with v | v
    · exact ⟨0, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨_, Or.inr rfl, by omega, by omega, by omega⟩
  have dc := hσ.disjoint_ker (h.iSup_part s) (h.iSupIndep_part _) (h.surjective _ _ hc mc)
    (h.finrank_extreme s j hj) (h.part_ne_bot _ _ hj1 hj2)
  have dg := hρ.disjoint_ker (h.iSup_part s) (h.iSupIndep_part _) (h.surjective _ _ hg mg)
    (h.finrank_extreme s j hj) (h.part_ne_bot _ _ hj1 (by omega))
  have := h.finite s
  have hsup : LinearMap.ker (F s (toggle s c)) ⊔ LinearMap.ker (F s (toggle s g)) =
      LinearMap.ker (F (toggle s c) T ∘ₗ F s (toggle s c)) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (LinearMap.ker_le_ker_comp _ _) ?_) ?_
    · rw [comm]
      exact LinearMap.ker_le_ker_comp _ _
    · have r0 := LinearMap.finrank_range_add_finrank_ker
        (F (toggle s c) T ∘ₗ F s (toggle s c))
      have r1 := LinearMap.finrank_range_add_finrank_ker (F s (toggle s c))
      have r2 := LinearMap.finrank_range_add_finrank_ker (F s (toggle s g))
      have r3 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker (F s (toggle s c))) (LinearMap.ker (F s (toggle s g)))
      rw [LinearMap.range_eq_top.2 surj, finrank_top, h.finrank_space, h.finrank_space] at r0
      rw [LinearMap.range_eq_top.2 (h.surjective _ _ hc mc), finrank_top, h.finrank_space,
        h.finrank_space] at r1
      rw [LinearMap.range_eq_top.2 (h.surjective _ _ hg mg), finrank_top, h.finrank_space,
        h.finrank_space] at r2
      rw [h.finrank_ker_inf s c g hc hg hne mc mg mcg] at r3
      obtain ⟨m, hm⟩ : ∃ m, circles s = m + 3 := ⟨circles s - 3, by omega⟩
      rw [show circles s - 1 = m + 2 by omega, show circles T - 1 = m by omega] at r0
      rw [show circles s - 1 = m + 2 by omega, show circles (toggle s c) - 1 = m + 1 by omega]
        at r1
      rw [show circles s - 1 = m + 2 by omega, show circles (toggle s g) - 1 = m + 1 by omega]
        at r2
      rw [show circles s - 3 = m by omega] at r3
      simp only [pow_succ] at r0 r1 r2
      omega
  have hkill : part s j ≤ LinearMap.ker (F (toggle s c) T ∘ₗ F s (toggle s c)) := fun x hx => by
    have := hcomp₁.mem hx
    rw [h.part_eq_bot T _ hj3, Submodule.mem_bot] at this
    exact this
  rw [← hsup] at hkill
  exact h.part_ne_bot s j (by omega) (by omega) (Disjoint.eq_bot_of_le (h.iSupIndep_part s j)
    (hkill.trans (sup_le (hσ.ker_le (h.iSup_part s) (h.iSupIndep_part _) dc)
      (hρ.ker_le (h.iSup_part s) (h.iSupIndep_part _) dg))))

/-- A merge and a split that keep their behaviour keep their shifts. -/
theorem shift_merge_split {s : E.State} {c g : E.Crossing} (hc : s c = false) (hg : s g = false)
    (hne : c ≠ g) (mc : ¬ E.IsSelfMeet s c) (mg : E.IsSelfMeet s g)
    (mgc : ¬ E.IsSelfMeet (toggle s g) c) (mcg : E.IsSelfMeet (toggle s c) g) {σ τ ρ π : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hρ : IsShift (F s (toggle s g)) (part s) (part (toggle s g)) ρ)
    (hτ : IsShift (F (toggle s g) (toggle (toggle s g) c)) (part (toggle s g))
      (part (toggle (toggle s g) c)) τ)
    (hπ : IsShift (F (toggle s c) (toggle (toggle s c) g)) (part (toggle s c))
      (part (toggle (toggle s c) g)) π) : σ = τ ∧ ρ = π := by
  have hgc : toggle s g c = false := by rw [toggle_of_ne s hne, hc]
  have hcg : toggle s c g = false := by rw [toggle_of_ne s hne.symm, hg]
  have vσ := h.merge_shift hc mc hσ
  have vρ := h.split_shift hg mg hρ
  have vτ := h.merge_shift hgc mgc hτ
  have vπ := h.split_shift hcg mcg hπ
  have comm := h.comm s c g hc hg hne
  have sR := h.surjective _ _ hgc mgc
  rw [toggle_comm s g c] at hτ sR
  set T := toggle (toggle s c) g with hT
  have n1 := circles_merge mc
  have n2 := circles_split mg
  have n3 := circles_split mcg
  rw [← hT] at n3
  have k1 := one_le_circles (toggle s c) c
  have hcomp₁ := hσ.comp hπ
  have hcomp₂ := hρ.comp hτ
  rw [← comm] at hcomp₂
  have e := hcomp₁.unique hcomp₂ (h.iSup_part s) (h.iSupIndep_part T) fun e => by
    obtain ⟨y, -, hy⟩ := h.exists_ne_zero (toggle s c) 0 le_rfl (by omega)
    obtain ⟨x, rfl⟩ := h.surjective s c hc mc y
    exact hy (h.injective _ _ hcg mcg (by
      rw [map_zero]
      exact LinearMap.congr_fun e x))
  by_contra hστ
  -- an extreme degree that the merge kills and the other way keeps
  obtain ⟨j, h0, h1, hk, hj⟩ : ∃ j : ℤ, 0 ≤ j ∧ j ≤ ((circles s - 1 : ℕ) : ℤ) ∧
      (j + σ < 0 ∨ ((circles (toggle s c) - 1 : ℕ) : ℤ) < j + σ) ∧
      (j + ρ = 0 ∨ j + ρ = ((circles (toggle s g) - 1 : ℕ) : ℤ)) := by
    rcases vσ with v | v
    · exact ⟨_, by omega, le_rfl, by omega, by omega⟩
    · exact ⟨0, le_rfl, by omega, by omega, by omega⟩
  have d := hτ.disjoint_ker (h.iSup_part _) (h.iSupIndep_part _) sR (h.finrank_extreme _ _ hj)
    (h.part_ne_bot T _ (by omega) (by omega))
  obtain ⟨x, hx, hx0⟩ := h.exists_ne_zero s j h0 h1
  have hzero : F s (toggle s c) x = 0 := by
    have := hσ.mem hx
    rwa [h.part_eq_bot _ _ hk, Submodule.mem_bot] at this
  have := LinearMap.congr_fun comm x
  simp only [LinearMap.comp_apply, hzero, map_zero] at this
  exact hx0 (h.injective s g hg mg ((Submodule.disjoint_def.1 d _ (hρ.mem hx)
    (LinearMap.mem_ker.2 this.symm)).trans (map_zero _).symm))

/-- Two splits that stay splits keep their shifts. -/
theorem shift_split_split {s : E.State} {c g : E.Crossing} (hc : s c = false) (hg : s g = false)
    (hne : c ≠ g) (mc : E.IsSelfMeet s c) (mg : E.IsSelfMeet s g)
    (mgc : E.IsSelfMeet (toggle s g) c) (mcg : E.IsSelfMeet (toggle s c) g) {σ τ ρ π : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hρ : IsShift (F s (toggle s g)) (part s) (part (toggle s g)) ρ)
    (hτ : IsShift (F (toggle s g) (toggle (toggle s g) c)) (part (toggle s g))
      (part (toggle (toggle s g) c)) τ)
    (hπ : IsShift (F (toggle s c) (toggle (toggle s c) g)) (part (toggle s c))
      (part (toggle (toggle s c) g)) π) : σ = τ := by
  have hgc : toggle s g c = false := by rw [toggle_of_ne s hne, hc]
  have hcg : toggle s c g = false := by rw [toggle_of_ne s hne.symm, hg]
  have vσ := h.split_shift hc mc hσ
  have vρ := h.split_shift hg mg hρ
  have vτ := h.split_shift hgc mgc hτ
  have vπ := h.split_shift hcg mcg hπ
  have comm := h.comm s c g hc hg hne
  have hrange := h.finrank_range_sup s c g hc hg hne mc mg mcg
  have iR := h.injective _ _ hgc mgc
  rw [toggle_comm s g c] at hτ iR
  set T := toggle (toggle s c) g with hT
  have inj : Function.Injective (F (toggle s c) T ∘ₗ F s (toggle s c)) :=
    (h.injective _ _ hcg mcg).comp (h.injective _ _ hc mc)
  have n1 := circles_split mc
  have n2 := circles_split mg
  have n3 := circles_split mcg
  rw [← hT] at n3
  have k1 := one_le_circles s c
  have hcomp₁ := hσ.comp hπ
  have hcomp₂ := hρ.comp hτ
  rw [← comm] at hcomp₂
  have e := hcomp₁.unique hcomp₂ (h.iSup_part s) (h.iSupIndep_part T) fun e => by
    obtain ⟨x, -, hx⟩ := h.exists_ne_zero s 0 le_rfl (by omega)
    exact hx (inj (by simp [e]))
  by_contra hστ
  -- an extreme degree in both images that the composite misses
  obtain ⟨j, hj, hm, hg1, hg2⟩ : ∃ j : ℤ, (j = 0 ∨ j = ((circles T - 1 : ℕ) : ℤ)) ∧
      (j - (σ + π) < 0 ∨ ((circles s - 1 : ℕ) : ℤ) < j - (σ + π)) ∧
      (0 ≤ j - π ∧ j - π ≤ ((circles (toggle s c) - 1 : ℕ) : ℤ)) ∧
      (0 ≤ j - τ ∧ j - τ ≤ ((circles (toggle s g) - 1 : ℕ) : ℤ)) := by
    rcases vσ with v | v
    · exact ⟨_, Or.inr rfl, by omega, by omega, by omega⟩
    · exact ⟨0, Or.inl rfl, by omega, by omega, by omega⟩
  have l1 := hπ.le_range (h.injective _ _ hcg mcg) (j := j - π)
    (by rw [sub_add_cancel]; exact h.finrank_extreme T j hj) (h.part_ne_bot _ _ hg1.1 hg1.2)
  have l2 := hτ.le_range iR (j := j - τ)
    (by rw [sub_add_cancel]; exact h.finrank_extreme T j hj) (h.part_ne_bot _ _ hg2.1 hg2.2)
  rw [sub_add_cancel] at l1 l2
  have := h.finite T
  have hinf : LinearMap.range (F (toggle s c) T ∘ₗ F s (toggle s c)) =
      LinearMap.range (F (toggle s c) T) ⊓ LinearMap.range (F (toggle s g) T) := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf (LinearMap.range_comp_le_range _ _) ?_) ?_
    · rw [comm]
      exact LinearMap.range_comp_le_range _ _
    · have r3 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (F (toggle s c) T)) (LinearMap.range (F (toggle s g) T))
      rw [hrange, LinearMap.finrank_range_of_inj (h.injective _ _ hcg mcg),
        LinearMap.finrank_range_of_inj iR, h.finrank_space, h.finrank_space] at r3
      rw [LinearMap.finrank_range_of_inj inj, h.finrank_space]
      rw [show circles (toggle s c) - 1 = circles s - 1 + 1 by omega,
        show circles (toggle s g) - 1 = circles s - 1 + 1 by omega, pow_succ] at r3
      omega
  have l3 := le_inf l1 l2
  rw [← hinf] at l3
  have hjr : 0 ≤ j ∧ j ≤ ((circles T - 1 : ℕ) : ℤ) := by omega
  exact h.part_ne_bot T j hjr.1 hjr.2 (Disjoint.eq_bot_of_le (h.iSupIndep_part T j)
    (l3.trans (hcomp₁.range_le (h.iSup_part s) (h.part_eq_bot s _ hm))))

/-- Changing another crossing without changing the behaviour keeps the shift. -/
theorem shift_step {s : E.State} {c g : E.Crossing} (hc : s c = false) (hg : s g = false)
    (hne : c ≠ g) (hiff : E.IsSelfMeet (toggle s g) c ↔ E.IsSelfMeet s c) {σ τ : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hτ : IsShift (F (toggle s g) (toggle (toggle s g) c)) (part (toggle s g))
      (part (toggle (toggle s g) c)) τ) : σ = τ := by
  obtain ⟨ρ, hρ⟩ := h.homogeneous s g hg
  obtain ⟨π, hπ⟩ := h.homogeneous (toggle s c) g (by rw [toggle_of_ne s hne.symm, hg])
  have hiff' := (isSelfMeet_square s c g).1 hiff
  by_cases mc : E.IsSelfMeet s c <;> by_cases mg : E.IsSelfMeet s g
  · exact h.shift_split_split hc hg hne mc mg (hiff.2 mc) (hiff'.2 mg) hσ hρ hτ hπ
  · exact (h.shift_merge_split hg hc hne.symm mg mc (mt hiff'.1 mg) (hiff.2 mc) hρ hσ hπ hτ).2
  · exact (h.shift_merge_split hc hg hne mc mg (mt hiff.1 mc) (hiff'.2 mg) hσ hρ hτ hπ).1
  · exact h.shift_merge_merge hc hg hne mc mg (mt hiff.1 mc) (mt hiff'.1 mg) hσ hρ hτ hπ

/-- **A crossing has one shift at merges and one at splits.** -/
theorem shift_eq {s t : E.State} {c : E.Crossing} (hs : s c = false) (ht : t c = false)
    (hiff : E.IsSelfMeet s c ↔ E.IsSelfMeet t c) {σ τ : ℤ}
    (hσ : IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ)
    (hτ : IsShift (F t (toggle t c)) (part t) (part (toggle t c)) τ) : σ = τ := by
  let R : E.State → E.State → Prop := fun a b => a c = b c ∧ (a c = false → ∀ σ τ : ℤ,
    IsShift (F a (toggle a c)) (part a) (part (toggle a c)) σ →
      IsShift (F b (toggle b c)) (part b) (part (toggle b c)) τ → σ = τ)
  suffices key : ∀ a b, Relation.EqvGen (E.ToggleStep c) a b → R a b from
    (key s t (eqvGen_toggle (hs.trans ht.symm) hiff)).2 hs σ τ hσ hτ
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨g, hg, rfl, hiff⟩ := hab
    refine ⟨(toggle_of_ne a hg.symm).symm, fun ha σ τ hσ hτ => ?_⟩
    rcases hag : a g with _ | _
    · exact h.shift_step ha hag hg.symm hiff.symm hσ hτ
    · have e : toggle (toggle a g) g = a := toggle_toggle a g
      exact (h.shift_step (s := toggle a g) (c := c) (g := g)
        (by rw [toggle_of_ne a hg.symm, ha]) (by rw [toggle_self, hag, Bool.not_true]) hg.symm
        (by rw [e]; exact hiff) hτ (by rw [e]; exact hσ)).symm
  | refl a => exact ⟨rfl, fun ha σ τ => h.shift_unique ha⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hb σ τ hσ hτ => (ih.2 (ih.1.trans hb) τ σ hτ hσ).symm⟩
  | trans a b e _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ha σ τ hσ hτ => ?_⟩
    obtain ⟨ρ, hρ⟩ := h.homogeneous b c (ih.1.symm.trans ha)
    exact (ih.2 ha σ ρ hσ hρ).trans (ih'.2 (ih.1.symm.trans ha) ρ τ hρ hτ)

/-- The shift of a crossing at merges, and the one at splits. -/
theorem exists_weight (c : E.Crossing) (p : Prop) : ∃ m : ℤ, ∀ (s : E.State) (σ : ℤ),
    s c = false → (E.IsSelfMeet s c ↔ p) →
      IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ → σ = m := by
  by_cases hex : ∃ s : E.State, s c = false ∧ (E.IsSelfMeet s c ↔ p)
  · obtain ⟨s₀, h0, hp⟩ := hex
    obtain ⟨m, hm⟩ := h.homogeneous s₀ c h0
    exact ⟨m, fun s σ hs hsp hσ => h.shift_eq hs h0 (hsp.trans hp.symm) hσ hm⟩
  · exact ⟨0, fun s σ hs hsp => absurd ⟨s, hs, hsp⟩ hex⟩

/-! ### Interlaced crossings -/

/-- Parallel merges have the same shift. -/
theorem parallel_merge_shift {s : E.State} {a b : E.Crossing} (ha : s a = false)
    (hb : s b = false) (hne : a ≠ b) (ma : ¬ E.IsSelfMeet s a) (mb : ¬ E.IsSelfMeet s b)
    (sab : E.IsSelfMeet (toggle s a) b) (sba : E.IsSelfMeet (toggle s b) a) {σ σ' τ τ' : ℤ}
    (hσ : IsShift (F s (toggle s a)) (part s) (part (toggle s a)) σ)
    (hσ' : IsShift (F s (toggle s b)) (part s) (part (toggle s b)) σ')
    (hτ : IsShift (F (toggle s a) (toggle (toggle s a) b)) (part (toggle s a))
      (part (toggle (toggle s a) b)) τ)
    (hτ' : IsShift (F (toggle s b) (toggle (toggle s b) a)) (part (toggle s b))
      (part (toggle (toggle s b) a)) τ') : σ = σ' ∧ τ = τ' := by
  have hab : toggle s a b = false := by rw [toggle_of_ne s hne.symm, hb]
  have hba : toggle s b a = false := by rw [toggle_of_ne s hne, ha]
  have comm := h.comm s a b ha hb hne
  have iR := h.injective _ _ hba sba
  rw [toggle_comm s b a] at hτ' iR
  set T := toggle (toggle s a) b with hT
  have n1 := circles_merge ma
  have n2 := circles_merge mb
  have k1 := one_le_circles (toggle s a) a
  have vσ := h.merge_shift ha ma hσ
  have vσ' := h.merge_shift hb mb hσ'
  have hσσ : σ = σ' := by
    by_contra hne'
    -- an extreme degree that one merge keeps and the other kills
    obtain ⟨j, hj, hj1, hj2, hk⟩ : ∃ j : ℤ, (j = 0 ∨ j = ((circles s - 1 : ℕ) : ℤ)) ∧
        0 ≤ j + σ ∧ j + σ ≤ ((circles (toggle s a) - 1 : ℕ) : ℤ) ∧
        (j + σ' < 0 ∨ ((circles (toggle s b) - 1 : ℕ) : ℤ) < j + σ') := by
      rcases vσ with v | v
      · exact ⟨0, Or.inl rfl, by omega, by omega, by omega⟩
      · exact ⟨_, Or.inr rfl, by omega, by omega, by omega⟩
    have d := hσ.disjoint_ker (h.iSup_part s) (h.iSupIndep_part _) (h.surjective _ _ ha ma)
      (h.finrank_extreme s j hj) (h.part_ne_bot _ _ hj1 hj2)
    obtain ⟨x, hx, hx0⟩ := h.exists_ne_zero s j (by omega) (by omega)
    have hzero : F s (toggle s b) x = 0 := by
      have := hσ'.mem hx
      rwa [h.part_eq_bot _ _ hk, Submodule.mem_bot] at this
    have := LinearMap.congr_fun comm x
    simp only [LinearMap.comp_apply, hzero, map_zero] at this
    exact hx0 (Submodule.disjoint_def.1 d x hx (LinearMap.mem_ker.2
      (h.injective _ _ hab sab (this.trans (map_zero _).symm))))
  have hcomp₁ := hσ.comp hτ
  have hcomp₂ := hσ'.comp hτ'
  rw [← comm] at hcomp₂
  have e := hcomp₁.unique hcomp₂ (h.iSup_part s) (h.iSupIndep_part T) fun e => by
    obtain ⟨y, -, hy⟩ := h.exists_ne_zero (toggle s a) 0 le_rfl (by omega)
    obtain ⟨x, rfl⟩ := h.surjective s a ha ma y
    exact hy (h.injective _ _ hab sab (by rw [map_zero]; exact LinearMap.congr_fun e x))
  omega

/-- Interlaced splits of one circle, each followed by the merge at the other: the shifts of the
merges agree and those of the splits exceed them by one. -/
theorem bottom_shift {s : E.State} {a b : E.Crossing} (ha : s a = false) (hb : s b = false)
    (hs : circles s = 1) (hab : Interlace s a b) {σ σ' τ τ' : ℤ}
    (hσ : IsShift (F s (toggle s a)) (part s) (part (toggle s a)) σ)
    (hσ' : IsShift (F s (toggle s b)) (part s) (part (toggle s b)) σ')
    (hτ : IsShift (F (toggle s a) (toggle (toggle s a) b)) (part (toggle s a))
      (part (toggle (toggle s a) b)) τ)
    (hτ' : IsShift (F (toggle s b) (toggle (toggle s b) a)) (part (toggle s b))
      (part (toggle (toggle s b) a)) τ') : τ = τ' ∧ σ = τ + 1 ∧ σ' = τ + 1 := by
  have hne := hab.1
  have sa := isSelfMeet_of_card_eq_one hs a
  have sb := isSelfMeet_of_card_eq_one hs b
  have hab' : toggle s a b = false := by rw [toggle_of_ne s hne.symm, hb]
  have hba' : toggle s b a = false := by rw [toggle_of_ne s hne, ha]
  have mba : ¬ E.IsSelfMeet (toggle s b) a := (interlace_symm hs hab).2
  have vσ := h.split_shift ha sa hσ
  have vσ' := h.split_shift hb sb hσ'
  have vτ := h.merge_shift hab' hab.2 hτ
  have vτ' := h.merge_shift hba' mba hτ'
  have eq : σ + τ = σ' + τ' := h.shift_square s a b ha hb hs hab σ τ σ' τ' hσ hτ hσ'
    (by rw [toggle_comm s a b]; exact hτ')
  have n1 := circles_split sa
  have n3 := circles_merge hab.2
  -- the composite would not vanish on the line
  have key : σ + τ ≠ 0 := fun e => by
    have d := hτ.disjoint_ker (h.iSup_part _) (h.iSupIndep_part _)
      (h.surjective _ _ hab' hab.2) (h.finrank_extreme (toggle s a) (0 + σ) (by omega))
      (h.part_ne_bot _ _ (by omega) (by omega))
    obtain ⟨x, hx, hx0⟩ := h.exists_ne_zero s 0 le_rfl (by omega)
    exact hx0 (h.injective s a ha sa ((Submodule.disjoint_def.1 d _ (hσ.mem hx)
      (LinearMap.mem_ker.2 (LinearMap.congr_fun (h.zero_comp s a b ha hb hs hab) x))).trans
        (map_zero _).symm))
  omega

/-- The reversed degrees. -/
theorem reflect :
    IsGradedCube (fun s j => part s (((circles s - 1 : ℕ) : ℤ) - j)) F where
  finite := h.finite
  internal s := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(h.iSupIndep_part s).comp fun i k e => sub_right_injective e, ?_⟩
    exact ((Equiv.subLeft ((circles s - 1 : ℕ) : ℤ)).surjective.iSup_comp (part s)).trans
      (h.iSup_part s)
  finrank_part s j := by
    rw [h.finrank_part]
    split_ifs with h0 h1 h1
    · rw [← Nat.choose_symm (show j.toNat ≤ circles s - 1 by omega)]
      congr 1
      omega
    · exact Nat.choose_eq_zero_of_lt (by omega)
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · rfl
  homogeneous s c hc := by
    obtain ⟨σ, hσ⟩ := h.homogeneous s c hc
    exact ⟨_, hσ.reflect (fun j => rfl) (fun j => rfl)⟩
  surjective := h.surjective
  injective := h.injective
  comm := h.comm
  finrank_ker_inf := h.finrank_ker_inf
  finrank_range_sup := h.finrank_range_sup
  zero_comp := h.zero_comp
  shift_square s a b ha hb hs hab σ τ σ' τ' hσ hτ hσ' hτ' := by
    have := h.shift_square s a b ha hb hs hab _ _ _ _
      (hσ.reflect (fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
        fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
      (hτ.reflect (fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
        fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
      (hσ'.reflect (fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
        fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
      (hτ'.reflect (fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
        fun j => congrArg (part _) (sub_sub_cancel _ j).symm)
    omega

/-- **Normal degrees exist**: when interlacing joins all crossings on one circle and some pair of
splits of one circle interlaces, the degrees or the reversed degrees are normal. -/
theorem exists_isNormal (T₀ : E.State) (hT₀ : circles T₀ = 1)
    (hjoin : ∀ a b : E.Crossing, Relation.EqvGen (Interlace T₀) a b)
    (hbottom : ∃ (s : E.State) (a b : E.Crossing),
      s a = false ∧ s b = false ∧ circles s = 1 ∧ Interlace s a b) :
    ∃ part', IsGradedCube part' F ∧ IsNormal part' F := by
  choose M hM using fun c => h.exists_weight c False
  choose S hS using fun c => h.exists_weight c True
  have hM' : ∀ {s c σ}, s c = false → ¬ E.IsSelfMeet s c →
      IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ → σ = M c :=
    fun hs hc => hM _ _ _ hs (iff_false_intro hc)
  have hS' : ∀ {s c σ}, s c = false → E.IsSelfMeet s c →
      IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ → σ = S c :=
    fun hs hc => hS _ _ _ hs (iff_true_intro hc)
  have bottom : ∀ s a b, s a = false → s b = false → circles s = 1 → Interlace s a b →
      M a = M b ∧ S a = S b ∧ S a = M a + 1 := fun s a b ha hb hs hab => by
    have ha' : toggle s b a = false := by rw [toggle_of_ne s hab.1, ha]
    have hb' : toggle s a b = false := by rw [toggle_of_ne s hab.1.symm, hb]
    obtain ⟨σ, hσ⟩ := h.homogeneous s a ha
    obtain ⟨σ', hσ'⟩ := h.homogeneous s b hb
    obtain ⟨τ, hτ⟩ := h.homogeneous _ b hb'
    obtain ⟨τ', hτ'⟩ := h.homogeneous _ a ha'
    have := h.bottom_shift ha hb hs hab hσ hσ' hτ hτ'
    rw [hS' ha (isSelfMeet_of_card_eq_one hs a) hσ,
      hS' hb (isSelfMeet_of_card_eq_one hs b) hσ', hM' hb' hab.2 hτ,
      hM' ha' (interlace_symm hs hab).2 hτ'] at this
    omega
  -- at `T₀` a pair is such a bottom or two parallel merges from a corner with two circles
  have mixed : ∀ a b, T₀ a = true → T₀ b = false → Interlace T₀ a b →
      M a = M b ∧ S a = S b := fun a b ha hb hab => by
    have sa := isSelfMeet_of_card_eq_one hT₀ a
    have sb := isSelfMeet_of_card_eq_one hT₀ b
    have hsa : toggle T₀ a a = false := by rw [toggle_self, ha, Bool.not_true]
    have hsb : toggle T₀ a b = false := by rw [toggle_of_ne _ hab.1.symm, hb]
    have ma : ¬ E.IsSelfMeet (toggle T₀ a) a := fun e => (isSelfMeet_toggle_self T₀ a).1 e sa
    have sab : E.IsSelfMeet (toggle (toggle T₀ a) a) b := by rwa [toggle_toggle]
    have sba : E.IsSelfMeet (toggle (toggle T₀ a) b) a := by
      rw [toggle_comm, isSelfMeet_toggle_self]
      exact (interlace_symm hT₀ hab).2
    have hba : toggle (toggle T₀ a) b a = false := by rw [toggle_of_ne _ hab.1, hsa]
    have hab0 : toggle (toggle T₀ a) a b = false := by rw [toggle_toggle, hb]
    obtain ⟨σ, hσ⟩ := h.homogeneous _ a hsa
    obtain ⟨σ', hσ'⟩ := h.homogeneous _ b hsb
    obtain ⟨τ, hτ⟩ := h.homogeneous _ b hab0
    obtain ⟨τ', hτ'⟩ := h.homogeneous _ a hba
    have := h.parallel_merge_shift hsa hsb hab.1 ma hab.2 sab sba hσ hσ' hτ hτ'
    rw [hM' hsa ma hσ, hM' hsb hab.2 hσ', hS' hab0 sab hτ, hS' hba sba hτ'] at this
    exact ⟨this.1, this.2.symm⟩
  have pair : ∀ a b, Interlace T₀ a b → M a = M b ∧ S a = S b := fun a b hab => by
    have hba := interlace_symm hT₀ hab
    rcases ha : T₀ a with _ | _ <;> rcases hb : T₀ b with _ | _
    · exact ⟨(bottom T₀ a b ha hb hT₀ hab).1, (bottom T₀ a b ha hb hT₀ hab).2.1⟩
    · exact ⟨(mixed b a hb ha hba).1.symm, (mixed b a hb ha hba).2.symm⟩
    · exact mixed a b ha hb hab
    · have sa := isSelfMeet_of_card_eq_one hT₀ a
      have sb := isSelfMeet_of_card_eq_one hT₀ b
      have hone : circles (toggle (toggle T₀ a) b) = 1 := by
        have := circles_split sa
        have := circles_merge hab.2
        omega
      have hint : Interlace (toggle (toggle T₀ a) b) a b := by
        refine ⟨hab.1, ?_⟩
        rw [toggle_comm T₀ a b, toggle_toggle, isSelfMeet_toggle_self]
        exact not_not.2 sb
      have := bottom _ a b (by rw [toggle_of_ne _ hab.1, toggle_self, ha, Bool.not_true])
        (by rw [toggle_self, toggle_of_ne _ hab.1.symm, hb, Bool.not_true]) hone hint
      exact ⟨this.1, this.2.1⟩
  have all : ∀ a b, M a = M b ∧ S a = S b := fun a b => by
    induction hjoin a b with
    | rel a b hab => exact pair a b hab
    | refl a => exact ⟨rfl, rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans a b e _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  obtain ⟨s₁, a₁, b₁, ha₁, hb₁, hs₁, hab₁⟩ := hbottom
  obtain ⟨-, -, hSM⟩ := bottom s₁ a₁ b₁ ha₁ hb₁ hs₁ hab₁
  have hb₁' : toggle s₁ a₁ b₁ = false := by rw [toggle_of_ne _ hab₁.1.symm, hb₁]
  obtain ⟨τ, hτ⟩ := h.homogeneous _ b₁ hb₁'
  have vM := h.merge_shift hb₁' hab₁.2 hτ
  rw [hM' hb₁' hab₁.2 hτ, ← (all a₁ b₁).1] at vM
  rcases vM with vM | vM
  · refine ⟨part, h, ⟨fun s c hs hc => ?_, fun s c hs hc => ?_⟩⟩
    · obtain ⟨σ, hσ⟩ := h.homogeneous s c hs
      convert hσ using 1
      rw [hM' hs hc hσ, (all c a₁).1, vM]
    · obtain ⟨σ, hσ⟩ := h.homogeneous s c hs
      convert hσ using 1
      rw [hS' hs hc hσ, (all c a₁).2, hSM, vM, zero_add]
  · refine ⟨_, h.reflect, ⟨fun s c hs hc => ?_, fun s c hs hc => ?_⟩⟩
    · obtain ⟨σ, hσ⟩ := h.homogeneous s c hs
      have := circles_merge hc
      have := one_le_circles (toggle s c) c
      have hv : σ = -1 := by rw [hM' hs hc hσ, (all c a₁).1, vM]
      convert hσ.reflect (fun j => rfl) (fun j => rfl) using 1
      omega
    · obtain ⟨σ, hσ⟩ := h.homogeneous s c hs
      have := circles_split hc
      have := one_le_circles s c
      have hv : σ = 0 := by rw [hS' hs hc hσ, (all c a₁).2, hSM, vM]; rfl
      convert hσ.reflect (fun j => rfl) (fun j => rfl) using 1
      omega

end IsGradedCube

end FloerAnalysis.Rigidity
