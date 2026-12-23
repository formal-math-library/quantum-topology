import Canon.Homology.FilteredComplex
import Canon.Homology.FiniteFiltration
import Canon.Homology.SpectralSequence
import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic
import Canon.Lemmas.Homology.PageHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Tests for filtered complexes of modules

* A two-term cochain complex `ℚ → ℚ` with its source filtered one step lower than its target has
  finite length; its differential is not zero and raises the degree, and the filtration drops.
* An endomorphism with non-zero square, a whole module put in two degrees, and a non-zero
  differential out of a degree with no next one are excluded.
* A complex in one degree with an endless descending filtration, and one whose filtration ends
  grow with the degree, are filtered complexes that are not of finite length.
* The filtered chain complexes in the sense of `ChainComplex.Filtration` are the filtered
  complexes of shape `ComplexShape.down ℤ`, and finite length is the existence of a finite length
  filtration in the sense of `FilteredComplex.FiniteLengthFiltration` with the same steps.
* The homology of each page is the next page, and an exhaustive filtration that reaches zero in
  every degree has a convergent spectral sequence; so have one of finite length and a canonically
  bounded one.
-/

namespace FilteredComplex.OfModules

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}

/-! ### The laws in use -/

/-- Elements of two different terms coincide only when they vanish. -/
theorem eq_zero_of_mem_of_mem (C : OfModules.{u, v} R c) {i k : ι} {p q : ℤ} (h : i ≠ k)
    {x : C.space} (hx : x ∈ C.piece i p) (hx' : x ∈ C.piece k q) : x = 0 :=
  Submodule.disjoint_def.1 (C.iSupIndep_component.pairwiseDisjoint h) x
    (C.piece_le_component i p hx) (C.piece_le_component k q hx')

/-- The module is the internal direct sum of the terms. -/
theorem isInternal [DecidableEq ι] (C : OfModules.{u, v} R c) :
    DirectSum.IsInternal C.component :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top C.iSupIndep_component
    C.iSup_component

/-- The differential applied twice is zero. -/
theorem differential_differential (C : OfModules.{u, v} R c) (x : C.space) :
    C.differential (C.differential x) = 0 :=
  LinearMap.congr_fun C.differential_comp_self x

/-- Over the rationals: each step of the filtration contains the next. -/
theorem piece_succ_le_rat :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (i p : ℤ), C.piece i (p + 1) ≤ C.piece i p :=
  fun C i _ => C.antitone i (by omega)

/-- Over the rationals: the differential of a cochain complex carries an element of a step to the
step of the same index one degree higher. -/
theorem differential_mem_piece_rat :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (i p : ℤ), ∀ x ∈ C.piece i p,
      C.differential x ∈ C.piece (i + 1) p :=
  fun C i p _ hx => C.piece_le_comap i (i + 1) p rfl hx

/-- A chain complex in non-negative degrees has no differential out of degree zero. -/
theorem differential_eq_zero_of_down :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.down ℕ)), ∀ x ∈ C.component 0,
      C.differential x = 0 :=
  fun C _ hx => C.component_le_ker 0 (fun k => Nat.succ_ne_zero k) hx

/-- The homology of the page of index `r` of a filtered cochain complex is the page of index
`r + 1`, in every degree. -/
theorem page_succ_equiv (C : OfModules.{u, v} R (ComplexShape.up ℤ)) (r i p : ℤ) :
    Nonempty ((↥(LinearMap.ker (FilteredComplex.pageDifferential
        C.differential C.differential C.differential (C.piece (i - 1)) (C.piece i)
        (C.piece (i + 1)) (C.piece (i + 2)) C.differential_comp_self C.differential_comp_self
        r (p + r))) ⧸
      (LinearMap.range (FilteredComplex.pageDifferential
        C.differential C.differential C.differential (C.piece (i - 2)) (C.piece (i - 1))
        (C.piece i) (C.piece (i + 1)) C.differential_comp_self C.differential_comp_self
        r p)).submoduleOf _) ≃ₗ[R]
      FilteredComplex.page C.differential C.differential (C.piece (i - 1)) (C.piece i)
        (C.piece (i + 1)) (r + 1) (p + r)) :=
  FilteredComplex.nonempty_homology_pageDifferential_equiv _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => C.antitone _ (by omega)) (fun _ => C.antitone _ (by omega))
    (fun _ => C.antitone _ (by omega)) r p

/-- Over the rationals, in a complex of one term whose differential goes from the term to itself:
every boundary is a cycle. -/
theorem range_le_ker_refl :
    ∀ C : OfModules.{0, 0} ℚ (ComplexShape.refl Unit),
      LinearMap.range C.differential ≤ LinearMap.ker C.differential := by
  rintro C _ ⟨x, rfl⟩
  exact C.differential_differential x

/-- Over the rationals: elements of the terms of three degrees with sum zero are zero, which is
more than that two of the terms meet in zero. -/
theorem eq_zero_of_add_add_eq_zero :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)), ∀ x ∈ C.component 0, ∀ y ∈ C.component 1,
      ∀ z ∈ C.component 2, x + y + z = 0 → x = 0 := by
  intro C x hx y hy z hz h
  have hyz : -(y + z) ∈ ⨆ (k : ℤ) (_ : k ≠ 0), C.component k :=
    neg_mem (add_mem (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) hy))
      (Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (by decide) hz)))
  rw [add_assoc, add_eq_zero_iff_eq_neg] at h
  exact Submodule.disjoint_def.1 (C.iSupIndep_component 0) x hx (h ▸ hyz)

/-! ### A two-term complex -/

/-- The steps of the filtration of the two-term complex: the first coordinate in degree `0` up to
the filtration degree `0`, the second in degree `1` up to the filtration degree `1`. -/
def twoTermPiece (i p : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i = 0 ∧ p ≤ 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if i = 1 ∧ p ≤ 1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  else ⊥

/-- The two-term complex `x ↦ x` from degree `0` to degree `1`, which raises the filtration
degree from `0` to `1`. -/
noncomputable def twoTerm : OfModules.{0, 0} ℚ (ComplexShape.up ℤ) where
  space := ModuleCat.of ℚ (ℚ × ℚ)
  differential := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  component i := twoTermPiece i 0
  piece := twoTermPiece
  antitone i p q h := by
    unfold twoTermPiece
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  piece_le_component i p := by
    unfold twoTermPiece
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  iSupIndep_component := by
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    change x ∈ twoTermPiece i 0 at hx
    unfold twoTermPiece at hx
    split_ifs at hx with h₀ h₁
    · have hle : ⨆ (k : ℤ) (_ : k ≠ i), twoTermPiece k 0 ≤
          LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := iSup₂_le fun k hk => by
        unfold twoTermPiece
        split_ifs <;> first | exact le_rfl | exact bot_le | omega
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hle hx'
      have h1 : a = 0 := (congrArg Prod.fst hb).symm
      simp [h1]
    · have hle : ⨆ (k : ℤ) (_ : k ≠ i), twoTermPiece k 0 ≤
          LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := iSup₂_le fun k hk => by
        unfold twoTermPiece
        split_ifs <;> first | exact le_rfl | exact bot_le | omega
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hle hx'
      have h1 : a = 0 := (congrArg Prod.snd hb).symm
      simp [h1]
    · exact (Submodule.mem_bot ℚ).1 hx
  iSup_component := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    rw [show (a, b) = LinearMap.inl ℚ ℚ ℚ a + LinearMap.inr ℚ ℚ ℚ b by simp]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)
    · rw [twoTermPiece, if_pos (by decide)]
      exact ⟨a, rfl⟩
    · rw [twoTermPiece, if_neg (by decide), if_pos (by decide)]
      exact ⟨b, rfl⟩
  differential_comp_self := LinearMap.ext fun x => by simp
  component_le_comap i k hik x hx := by
    obtain rfl : i + 1 = k := hik
    unfold twoTermPiece at hx
    rw [Submodule.mem_comap]
    split_ifs at hx with h₀ h₁
    · unfold twoTermPiece
      rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨x.1, rfl⟩
    · obtain ⟨b, rfl⟩ := hx
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr, LinearMap.fst_apply]
      exact zero_mem _
    · rw [(Submodule.mem_bot ℚ).1 hx, map_zero]
      exact zero_mem _
  component_le_ker i h := absurd rfl (h (i + 1))
  piece_le_comap i k p hik x hx := by
    obtain rfl : i + 1 = k := hik
    unfold twoTermPiece at hx
    rw [Submodule.mem_comap]
    split_ifs at hx with h₀ h₁
    · unfold twoTermPiece
      rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨x.1, rfl⟩
    · obtain ⟨b, rfl⟩ := hx
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr, LinearMap.fst_apply]
      exact zero_mem _
    · rw [(Submodule.mem_bot ℚ).1 hx, map_zero]
      exact zero_mem _

/-- The differential of some filtered cochain complex carries a non-zero element of a step in
degree `0` to a non-zero element in degree `1`. -/
theorem exists_differential_raises :
    ∃ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (x : C.space),
      x ∈ C.piece 0 0 ∧ C.differential x ≠ 0 ∧ C.differential x ∈ C.piece 1 0 := by
  refine ⟨twoTerm, ((1, 0) : ℚ × ℚ), ?_, ?_, ?_⟩
  · change ((1, 0) : ℚ × ℚ) ∈ twoTermPiece 0 0
    rw [twoTermPiece, if_pos (by decide)]
    exact ⟨1, rfl⟩
  · change ((0, (1 : ℚ)) : ℚ × ℚ) ≠ 0
    simp
  · change ((0, (1 : ℚ)) : ℚ × ℚ) ∈ twoTermPiece 1 0
    rw [twoTermPiece, if_neg (by decide), if_pos (by decide)]
    exact ⟨1, rfl⟩

/-- The steps from degree `0` to degree `1` keep the filtration degree: some complex carries an
element of the step `0` to one that is in the step `1`, while the element itself is not. -/
theorem exists_piece_lt :
    ∃ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (x : C.space),
      x ∈ C.piece 0 0 ∧ x ∉ C.piece 0 1 := by
  refine ⟨twoTerm, ((1, 0) : ℚ × ℚ), ?_, ?_⟩
  · change ((1, 0) : ℚ × ℚ) ∈ twoTermPiece 0 0
    rw [twoTermPiece, if_pos (by decide)]
    exact ⟨1, rfl⟩
  · change ((1, 0) : ℚ × ℚ) ∉ twoTermPiece 0 1
    rw [twoTermPiece, if_neg (by decide), if_neg (by decide)]
    simp

/-- The two-term complex has finite length. -/
theorem hasFiniteLength_twoTerm : twoTerm.HasFiniteLength := by
  refine ⟨0, 2, fun i p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · change twoTermPiece i p = twoTermPiece i 0
    unfold twoTermPiece
    split_ifs <;> first | rfl | omega
  · change twoTermPiece i p = ⊥
    unfold twoTermPiece
    split_ifs <;> first | rfl | omega

/-- Some complex that is not zero has finite length. -/
theorem exists_hasFiniteLength_ne_zero :
    ∃ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ), C.HasFiniteLength ∧ ∃ x : C.space, x ≠ 0 := by
  refine ⟨twoTerm, hasFiniteLength_twoTerm, ((1, 0) : ℚ × ℚ), ?_⟩
  change ((1, 0) : ℚ × ℚ) ≠ 0
  simp

/-- The filtration of the two-term complex is not canonically constant: finite length allows
steps strictly between the whole complex and zero. -/
theorem exists_hasFiniteLength_strict :
    ∃ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (p : ℤ), C.HasFiniteLength ∧
      (∃ i, C.piece i p ≠ ⊥) ∧ ∃ i, C.piece i p ≠ C.component i := by
  refine ⟨twoTerm, 1, hasFiniteLength_twoTerm, ⟨1, ?_⟩, 0, ?_⟩
  · change twoTermPiece 1 1 ≠ ⊥
    rw [twoTermPiece, if_neg (by decide), if_pos (by decide)]
    intro h
    have h1 : ((0, (1 : ℚ)) : ℚ × ℚ) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := h ▸ ⟨1, rfl⟩
    simp at h1
  · change twoTermPiece 0 1 ≠ twoTermPiece 0 0
    rw [twoTermPiece, if_neg (by decide), if_neg (by decide), twoTermPiece, if_pos (by decide)]
    intro h
    have h1 : (((1 : ℚ), 0) : ℚ × ℚ) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := h.symm ▸ ⟨1, rfl⟩
    simp at h1

/-- The identity `ℚ → ℚ` from degree `0` to degree `1`, filtered alike on both: the steps up to
`0` are everything and those after it are zero. -/
noncomputable def flatTwoTerm : OfModules.{0, 0} ℚ (ComplexShape.up ℤ) where
  space := ModuleCat.of ℚ (ℚ × ℚ)
  differential := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  component i := twoTermPiece i 0
  piece i p := if p ≤ 0 then twoTermPiece i 0 else ⊥
  antitone i p q h := by
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_rfl | omega
  piece_le_component i p := by
    split_ifs <;> first | exact bot_le | exact le_rfl
  iSupIndep_component := twoTerm.iSupIndep_component
  iSup_component := twoTerm.iSup_component
  differential_comp_self := twoTerm.differential_comp_self
  component_le_comap := twoTerm.component_le_comap
  component_le_ker := twoTerm.component_le_ker
  piece_le_comap i k p hik := by
    split_ifs
    · exact twoTerm.component_le_comap i k hik
    · exact bot_le

/-- The differential need not raise the filtration degree: some complex carries an element of a
step to one that lies in that step and not in the next. -/
theorem exists_differential_keeps_degree :
    ∃ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (x : C.space),
      x ∈ C.piece 0 0 ∧ C.differential x ∉ C.piece 1 1 := by
  refine ⟨flatTwoTerm, ((1, 0) : ℚ × ℚ), ?_, ?_⟩
  · change ((1, 0) : ℚ × ℚ) ∈ if (0 : ℤ) ≤ 0 then twoTermPiece 0 0 else ⊥
    rw [if_pos le_rfl, twoTermPiece, if_pos (by decide)]
    exact ⟨1, rfl⟩
  · change ((0, (1 : ℚ)) : ℚ × ℚ) ∉ if (1 : ℤ) ≤ 0 then twoTermPiece 1 0 else ⊥
    rw [if_neg (by decide)]
    simp

/-! ### What is not a filtered complex -/

/-- No filtered complex has an endomorphism with non-zero square as its differential. -/
theorem differential_ne_id (C : OfModules.{u, v} R c) [Nontrivial C.space] :
    C.differential ≠ LinearMap.id := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : C.space)
  exact hx (by simpa [h] using C.differential_differential x)

/-- No filtered complex of rational vector spaces puts a non-zero space whole in degree `0` and
whole in degree `1`. -/
theorem subsingleton_of_pieces_eq_top :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (p : ℤ), C.piece 0 p = ⊤ → C.piece 1 p = ⊤ →
      ∀ x : C.space, x = 0 :=
  fun C p h h' x => C.eq_zero_of_mem_of_mem (i := 0) (k := 1) (by decide) (p := p) (q := p)
    (h ▸ trivial) (h' ▸ trivial)

/-- The terms fill the module: not all of them vanish unless the module does. -/
theorem subsingleton_of_components_eq_bot :
    ∀ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ), (∀ i, C.component i = ⊥) →
      ∀ x : C.space, x = 0 := by
  intro C h x
  have hx : x ∈ (⊥ : Submodule ℚ C.space) := by
    have h1 := C.iSup_component
    simp only [h, iSup_bot] at h1
    exact h1 ▸ Submodule.mem_top
  exact (Submodule.mem_bot ℚ).1 hx

/-- The module `ℚ` in degree `0`, with given steps. -/
noncomputable def oneTerm (P : ℤ → Submodule ℚ ℚ) (hP : Antitone P) :
    OfModules.{0, 0} ℚ (ComplexShape.up ℤ) where
  space := ModuleCat.of ℚ ℚ
  differential := 0
  component i := if i = 0 then ⊤ else ⊥
  piece i p := if i = 0 then P p else ⊥
  antitone i p q h := by
    split_ifs
    · exact hP h
    · exact le_rfl
  piece_le_component i p := by
    split_ifs <;> first | exact le_top | exact le_rfl
  iSupIndep_component i := by
    beta_reduce
    by_cases hi : i = 0
    · subst hi
      refine Disjoint.mono_right (iSup₂_le fun k hk => ?_) disjoint_bot_right
      rw [if_neg hk]
    · rw [if_neg hi]
      exact disjoint_bot_left
  iSup_component := top_le_iff.1 (le_iSup_of_le 0 (le_of_eq (if_pos rfl).symm))
  differential_comp_self := LinearMap.ext fun _ => rfl
  component_le_comap _ _ _ x _ := by simp
  component_le_ker _ _ x _ := by simp
  piece_le_comap _ _ _ _ x _ := by simp

/-- The filtration need not exhaust the complex: a module with all steps zero is a filtered
complex, and it is not of finite length. -/
theorem exists_not_hasFiniteLength_of_piece_eq_bot :
    ∃ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ),
      (∀ i p, C.piece i p = ⊥) ∧ ¬ C.HasFiniteLength := by
  refine ⟨oneTerm (fun _ => ⊥) fun _ _ _ => le_rfl, fun i p => ite_self ⊥, ?_⟩
  rintro ⟨p₀, p₁, hp⟩
  have h := (hp 0 p₀).1 le_rfl
  change (if (0 : ℤ) = 0 then (⊥ : Submodule ℚ ℚ) else ⊥) = if (0 : ℤ) = 0 then ⊤ else ⊥ at h
  rw [if_pos rfl, if_pos rfl] at h
  exact bot_ne_top h

/-! ### Filtrations that are not bounded -/

/-- The module `⨁_ℕ ℚ` in degree `0`, the step `p` spanned by the basis vectors of index `k` with
`p ≤ -k`: it grows without end as `p` decreases. -/
noncomputable def tail : OfModules.{0, 0} ℚ (ComplexShape.up ℤ) where
  space := ModuleCat.of ℚ (ℕ →₀ ℚ)
  differential := 0
  component i := if i = 0 then ⊤ else ⊥
  piece i p := if i = 0 then Finsupp.supported ℚ ℚ {k : ℕ | p ≤ -(k : ℤ)} else ⊥
  antitone i p q h := by
    split_ifs
    · exact Finsupp.supported_mono fun k hk => le_trans h hk
    · exact le_rfl
  piece_le_component i p := by
    split_ifs <;> first | exact le_top | exact le_rfl
  iSupIndep_component i := by
    beta_reduce
    by_cases hi : i = 0
    · subst hi
      refine Disjoint.mono_right (iSup₂_le fun k hk => ?_) disjoint_bot_right
      rw [if_neg hk]
    · rw [if_neg hi]
      exact disjoint_bot_left
  iSup_component := top_le_iff.1 (le_iSup_of_le 0 (le_of_eq (if_pos rfl).symm))
  differential_comp_self := LinearMap.ext fun _ => rfl
  component_le_comap _ _ _ x _ := by simp
  component_le_ker _ _ x _ := by simp
  piece_le_comap _ _ _ _ x _ := by simp

/-- The complex with an endlessly growing filtration is not bounded. -/
theorem not_hasFiniteLength_tail : ¬ tail.HasFiniteLength := by
  intro h
  obtain ⟨p₀, p₁, hp⟩ := h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -(k : ℤ) < p₀ := ⟨(-p₀).toNat + 1, by omega⟩
  have h1 := (hp 0 p₀).1 le_rfl
  change (if (0 : ℤ) = 0 then Finsupp.supported ℚ ℚ {l : ℕ | p₀ ≤ -(l : ℤ)} else ⊥) =
    (if (0 : ℤ) = 0 then ⊤ else ⊥) at h1
  rw [if_pos rfl, if_pos rfl] at h1
  have h2 : Finsupp.single k (1 : ℚ) ∈ Finsupp.supported ℚ ℚ {l : ℕ | p₀ ≤ -(l : ℤ)} :=
    h1 ▸ Submodule.mem_top
  have h3 := (Finsupp.mem_supported ℚ _).1 h2
    (Finset.mem_coe.2 (by simp : k ∈ (Finsupp.single k (1 : ℚ)).support))
  exact absurd h3 (not_le.2 hk)

/-- Boundedness asks for both bounds: some filtered complex has steps that vanish from one index
on and is not bounded. -/
theorem exists_not_hasFiniteLength_of_bot :
    ∃ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ),
      (∃ p₁ : ℤ, ∀ i p, p₁ ≤ p → C.piece i p = ⊥) ∧ ¬ C.HasFiniteLength := by
  refine ⟨tail, ⟨1, fun i p hp => ?_⟩, not_hasFiniteLength_tail⟩
  change (if i = 0 then Finsupp.supported ℚ ℚ {l : ℕ | p ≤ -(l : ℤ)} else ⊥) = ⊥
  rw [show {l : ℕ | p ≤ -(l : ℤ)} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun l h => by
    have h1 : p ≤ -(l : ℤ) := h
    omega]
  simp

/-- Boundedness asks for both bounds: a constant filtration by the whole complex is not
bounded. -/
theorem exists_not_hasFiniteLength_of_top :
    ∃ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ),
      (∀ i p, C.piece i p = C.component i) ∧ ¬ C.HasFiniteLength := by
  refine ⟨oneTerm (fun _ => ⊤) fun _ _ _ => le_rfl, fun i p => rfl, ?_⟩
  rintro ⟨p₀, p₁, hp⟩
  have h := (hp 0 p₁).2 le_rfl
  change (if (0 : ℤ) = 0 then (⊤ : Submodule ℚ ℚ) else ⊥) = ⊥ at h
  rw [if_pos rfl] at h
  exact bot_ne_top h.symm

/-- The module `⨁_ℤ ℚ` with the basis vector `k` in degree `k` and the filtration degrees up to
`k`. -/
noncomputable def staircase : OfModules.{0, 0} ℚ (ComplexShape.up ℤ) where
  space := ModuleCat.of ℚ (ℤ →₀ ℚ)
  differential := 0
  component i := Finsupp.supported ℚ ℚ {i}
  piece i p := Finsupp.supported ℚ ℚ {k : ℤ | k = i ∧ p ≤ k}
  antitone i p q h := Finsupp.supported_mono fun k hk => ⟨hk.1, le_trans h hk.2⟩
  piece_le_component i p := Finsupp.supported_mono fun k hk => hk.1
  iSupIndep_component i := by
    refine Disjoint.mono_right (iSup₂_le fun k hk => Finsupp.supported_mono
      (t := {l : ℤ | l ≠ i}) fun l hl => ?_)
      (Finsupp.disjoint_supported_supported (Set.disjoint_left.2 fun l hl hl' => hl' hl))
    rw [Set.mem_singleton_iff.1 hl]
    exact hk
  iSup_component := by
    rw [eq_top_iff]
    rintro f -
    induction f using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem hf hg
    | single k a => exact Submodule.mem_iSup_of_mem k (Finsupp.single_mem_supported ℚ a rfl)
  differential_comp_self := LinearMap.ext fun _ => rfl
  component_le_comap _ _ _ x _ := by simp
  component_le_ker _ _ x _ := by simp
  piece_le_comap _ _ _ _ x _ := by simp

/-- A filtration whose ends grow with the degree does not have finite length. -/
theorem not_hasFiniteLength_staircase : ¬ staircase.HasFiniteLength := by
  intro h
  obtain ⟨p₀, p₁, hp⟩ := h
  have h1 := (hp p₁ p₁).2 le_rfl
  change Finsupp.supported ℚ ℚ {k : ℤ | k = p₁ ∧ p₁ ≤ k} = ⊥ at h1
  have h2 : Finsupp.single p₁ (1 : ℚ) ∈ Finsupp.supported ℚ ℚ {k : ℤ | k = p₁ ∧ p₁ ≤ k} :=
    Finsupp.single_mem_supported ℚ 1 ⟨rfl, le_rfl⟩
  rw [h1] at h2
  exact Finsupp.single_ne_zero.2 one_ne_zero ((Submodule.mem_bot ℚ).1 h2)

/-- Finite length asks for ends uniform in the degrees: some filtered complex has a finite
filtration in every degree and is not of finite length. -/
theorem exists_not_hasFiniteLength_finite :
    ∃ C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ), (∀ i, ∃ p₀ p₁ : ℤ, ∀ p,
      (p ≤ p₀ → C.piece i p = C.component i) ∧ (p₁ ≤ p → C.piece i p = ⊥)) ∧
      ¬ C.HasFiniteLength := by
  refine ⟨staircase, fun i => ⟨i, i + 1, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩,
    not_hasFiniteLength_staircase⟩
  · change Finsupp.supported ℚ ℚ {k : ℤ | k = i ∧ p ≤ k} = Finsupp.supported ℚ ℚ {i}
    rw [show {k : ℤ | k = i ∧ p ≤ k} = {i} from
      Set.ext fun k => ⟨fun h => h.1, fun h => ⟨h, hp.trans (le_of_eq (Eq.symm h))⟩⟩]
  · change Finsupp.supported ℚ ℚ {k : ℤ | k = i ∧ p ≤ k} = ⊥
    rw [show {k : ℤ | k = i ∧ p ≤ k} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun k h => by
      have h1 := h.1
      have h2 := h.2
      omega]
    simp

/-! ### Boundedness gives convergence -/

/-- A boundary in the term that follows the term `i` is the boundary of an element of the term
`i`. -/
theorem piece_inf_range_le (C : OfModules.{u, v} R c) {i k : ι} (hik : c.Rel i k) (p : ℤ) :
    C.piece k p ⊓ LinearMap.range C.differential ≤ (C.component i).map C.differential := by
  classical
  rintro x ⟨hx, y, rfl⟩
  have hy : y ∈ (⊤ : Submodule R C.space) := trivial
  rw [← C.iSup_component, iSup_split_single _ i] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  have hda : C.differential a ∈ C.component k := C.component_le_comap i k hik ha
  have hdb : C.differential b ∈ ⨆ (q) (_ : q ≠ k), C.component q := by
    have h : (⨆ (q) (_ : q ≠ i), C.component q) ≤
        (⨆ (q) (_ : q ≠ k), C.component q).comap C.differential :=
      iSup₂_le fun q hq z hz => by
        by_cases hn : ∃ r, c.Rel q r
        · obtain ⟨r, hr⟩ := hn
          exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem
            (fun e => hq (c.prev_eq (e ▸ hr) hik)) (C.component_le_comap q r hr hz))
        · rw [Submodule.mem_comap,
            LinearMap.mem_ker.1 (C.component_le_ker q (fun r hr => hn ⟨r, hr⟩) hz)]
          exact zero_mem _
    exact h hb
  have hdb' : C.differential b ∈ C.component k := by
    have h := sub_mem (C.piece_le_component k p hx) hda
    rwa [map_add, add_sub_cancel_left] at h
  have h0 : C.differential b = 0 :=
    Submodule.disjoint_def.1 (C.iSupIndep_component k) _ hdb' hdb
  rw [map_add, h0, add_zero]
  exact Submodule.mem_map_of_mem ha

/-- Over the rationals: a boundary that lies in a step of degree `i` comes from the term of degree
`i - 1`, whether or not the steps exhaust the terms. -/
theorem piece_inf_range_le_rat :
    ∀ (C : OfModules.{0, 0} ℚ (ComplexShape.up ℤ)) (i p : ℤ),
      C.piece i p ⊓ LinearMap.range C.differential ≤ (C.component (i - 1)).map C.differential :=
  fun C i p => C.piece_inf_range_le (show i - 1 + 1 = i by ring) p

/-- The images of the cycles up to filtration, taken over all `r`, are the images of elements of
some step that have filtration degree `p`. -/
theorem iSup_map_cycles_eq_inf_map_iSup {A B : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (d : A →ₗ[R] B) {FA : ℤ → Submodule R A} (hA : Antitone FA)
    (FB : ℤ → Submodule R B) (p : ℤ) :
    (⨆ r : ℕ, (FilteredComplex.cycles d FA FB (r - 1) (p - r + 1)).map d) =
      FB p ⊓ (⨆ q, FA q).map d := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨ha₁, ha₂⟩ := FilteredComplex.mem_cycles.mp ha
    rw [show p - (r : ℤ) + 1 + ((r : ℤ) - 1) = p by ring] at ha₂
    exact ⟨ha₂, a, Submodule.mem_iSup_of_mem _ ha₁, rfl⟩
  · rintro _ ⟨hz, a, ha, rfl⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed FA hA.directed_le).1 ha
    refine Submodule.mem_iSup_of_mem (p + 1 - q).toNat ⟨a, FilteredComplex.mem_cycles.mpr
      ⟨hA (by omega) hq, ?_⟩, rfl⟩
    rwa [show p - ((p + 1 - q).toNat : ℤ) + 1 + (((p + 1 - q).toNat : ℤ) - 1) = p by ring]

/-- **Exhaustive filtrations that reach zero converge.** If the steps of each degree exhaust the
term of that degree and one of them is zero, at an index that may depend on the degree, then the
spectral sequence of a filtered cochain complex converges in every degree. -/
theorem converges_of_exhaustive (C : OfModules.{u, v} R (ComplexShape.up ℤ))
    (h₀ : ∀ i, ⨆ p, C.piece i p = C.component i) (h₁ : ∀ i, ∃ p, C.piece i p = ⊥) (i : ℤ) :
    FilteredComplex.Converges C.differential C.differential (C.piece (i - 1)) (C.piece i)
      (C.piece (i + 1)) := by
  obtain ⟨s, hs⟩ := h₁ (i + 1)
  have hi : i - 1 + 1 = i := by ring
  refine ⟨⟨C.differential_comp_self, fun _ => C.antitone _ (by omega),
    fun _ => C.antitone _ (by omega), fun _ => C.antitone _ (by omega),
    fun q => C.piece_le_comap _ _ q hi, fun q => C.piece_le_comap _ _ q rfl⟩, fun p => ?_⟩
  have hI : C.piece i p ⊓ LinearMap.range C.differential ≤
      C.piece i p ⊓ LinearMap.ker C.differential := by
    refine inf_le_inf_left _ ?_
    rintro _ ⟨x, rfl⟩
    exact C.differential_differential x
  refine FilteredComplex.exists_subquotient_sup_equiv hI
    (FilteredComplex.iInf_cycles_sup_eq _ _ _ (C.antitone _) hs p) ?_ ?_
  · rw [iSup_map_cycles_eq_inf_map_iSup _ (C.antitone _), h₀]
    congr 1
    exact le_antisymm (inf_le_inf_left _ LinearMap.map_le_range)
      (le_inf inf_le_left (C.piece_inf_range_le hi p))
  · rw [inf_right_comm, inf_eq_right.2 (C.antitone i (lt_add_one p).le)]

/-- A filtered cochain complex of finite length has a convergent spectral sequence in every
degree. -/
theorem converges_of_hasFiniteLength (C : OfModules.{u, v} R (ComplexShape.up ℤ))
    (hC : C.HasFiniteLength) (i : ℤ) :
    FilteredComplex.Converges C.differential C.differential (C.piece (i - 1)) (C.piece i)
      (C.piece (i + 1)) := by
  obtain ⟨p₀, p₁, hp⟩ := hC
  exact C.converges_of_exhaustive
    (fun k => le_antisymm (iSup_le (C.piece_le_component k))
      (((hp k p₀).1 le_rfl).ge.trans (le_iSup _ p₀)))
    (fun k => ⟨p₁, (hp k p₁).2 le_rfl⟩) i

/-- A canonically bounded filtration, with step `0` the whole complex and step `i + 1` zero in
degree `i`, has a convergent spectral sequence in every degree. -/
theorem converges_of_canonicallyBounded (C : OfModules.{u, v} R (ComplexShape.up ℤ))
    (h₀ : ∀ i, C.piece i 0 = C.component i) (h₁ : ∀ i, C.piece i (i + 1) = ⊥) (i : ℤ) :
    FilteredComplex.Converges C.differential C.differential (C.piece (i - 1)) (C.piece i)
      (C.piece (i + 1)) :=
  C.converges_of_exhaustive
    (fun k => le_antisymm (iSup_le (C.piece_le_component k)) ((h₀ k).ge.trans (le_iSup _ 0)))
    (fun k => ⟨k + 1, h₁ k⟩) i

/-! ### The complexes of Mathlib -/

open scoped Classical in
/-- The complex of shape `c` whose module in degree `i` is the term `i`. -/
noncomputable def toComplex (C : OfModules.{u, v} R c) :
    HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (C.component i)
  d i k := if h : c.Rel i k then
      ModuleCat.ofHom ((C.differential ∘ₗ (C.component i).subtype).codRestrict (C.component k)
        fun x => C.component_le_comap i k h x.2)
    else 0
  shape i k h := dif_neg h
  d_comp_d' i k l hik hkl := by
    rw [dif_pos hik, dif_pos hkl]
    ext x
    exact C.differential_differential x.1

/-- The differentials of the complex keep the steps. -/
theorem toComplex_map_le (C : OfModules.{u, v} R c) (p : ℤ) (i k : ι)
    {x : C.component i} (hx : x.1 ∈ C.piece i p) :
    Subtype.val (p := fun y => y ∈ C.component k) ((C.toComplex.d i k).hom x) ∈ C.piece k p := by
  by_cases h : c.Rel i k
  · simp only [toComplex, dif_pos h]
    exact C.piece_le_comap i k p h hx
  · simp only [toComplex, dif_neg h, ModuleCat.hom_zero]
    exact zero_mem _

/-- Finite length says that the steps form a finite length filtration of the complex in the sense
of `FilteredComplex.FiniteLengthFiltration`. -/
theorem hasFiniteLength_iff_finiteLengthFiltration (C : OfModules.{u, v} R c) :
    C.HasFiniteLength ↔ ∃ F : FiniteLengthFiltration C.toComplex,
      ∀ p i, F.term p i = (C.piece i p).submoduleOf (C.component i) := by
  constructor
  · rintro ⟨p₀, p₁, hp⟩
    refine ⟨⟨min p₀ p₁, max p₀ p₁, min_le_max,
      fun p i => (C.piece i p).submoduleOf (C.component i),
      fun p q h i => Submodule.comap_mono (C.antitone i h), fun p i k => ?_,
      funext fun i => ?_, funext fun i => ?_⟩, fun _ _ => rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact C.toComplex_map_le p i k hx
    · exact Submodule.submoduleOf_eq_top.2 ((hp i _).1 (min_le_left p₀ p₁)).ge
    · show (C.piece i (max p₀ p₁)).submoduleOf _ = ⊥
      rw [(hp i _).2 (le_max_right p₀ p₁)]
      exact (Submodule.comap_bot _).trans (Submodule.ker_subtype _)
  · rintro ⟨F, hterm⟩
    refine ⟨F.lower, F.upper, fun i p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · exact le_antisymm (C.piece_le_component i p)
        ((Submodule.submoduleOf_eq_top.1
          ((hterm _ i).symm.trans (congrFun F.term_lower i))).trans (C.antitone i hp))
    · refine eq_bot_iff.2 fun x hx => ?_
      have h0 : (⟨x, C.piece_le_component i p hx⟩ : ↥(C.component i)) ∈ F.term F.upper i := by
        rw [hterm]
        exact C.antitone i hp hx
      erw [F.term_upper, Pi.bot_apply, Submodule.mem_bot] at h0
      exact (Submodule.mem_bot R).2 (congrArg Subtype.val h0)

/-! ### Filtered chain complexes -/

/-- The steps of a filtered complex of chain complex shape form a filtration in the sense of
`ChainComplex.Filtration`, with `F_p` the step `-p`. -/
theorem exists_chainFiltration (C : OfModules.{u, v} R (ComplexShape.down ℤ)) :
    ∃ F : ChainComplex.Filtration C.toComplex,
      ∀ p n, F.piece p n = (C.piece n (-p)).submoduleOf (C.component n) :=
  ⟨⟨fun p n => (C.piece n (-p)).submoduleOf (C.component n),
    fun _ _ h n => Submodule.comap_mono (C.antitone n (neg_le_neg h)),
    fun p n k _ hx => C.toComplex_map_le (-p) n k hx⟩, fun _ _ => rfl⟩

/-- The differential of a chain complex on the sum of its modules. -/
noncomputable def totalDifferential (A : ChainComplex (ModuleCat.{v} R) ℤ) :
    (DirectSum ℤ fun n => A.X n) →ₗ[R] DirectSum ℤ fun n => A.X n :=
  DirectSum.toModule R ℤ _ fun n =>
    DirectSum.lof R ℤ (fun n => A.X n) (n - 1) ∘ₗ (A.d n (n - 1)).hom

/-- The value of the differential on an element of one degree. -/
theorem totalDifferential_lof (A : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (a : A.X n) :
    totalDifferential A (DirectSum.lof R ℤ (fun n => A.X n) n a) =
      DirectSum.lof R ℤ (fun n => A.X n) (n - 1) ((A.d n (n - 1)).hom a) :=
  DirectSum.toModule_lof R (φ := fun k =>
    DirectSum.lof R ℤ (fun n => A.X n) (k - 1) ∘ₗ (A.d k (k - 1)).hom) n a

/-- Every filtered chain complex is a filtered complex of shape `ComplexShape.down ℤ`: the terms
are the modules of the complex inside their sum, and the step `p` is `F_(-p)`. -/
noncomputable def ofChainFiltration {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration) :
    OfModules.{u, v} R (ComplexShape.down ℤ) where
  space := ModuleCat.of R (DirectSum ℤ fun n => A.X n)
  differential := totalDifferential A
  component n := LinearMap.range (DirectSum.lof R ℤ (fun n => A.X n) n)
  piece n p := (F.piece (-p) n).map (DirectSum.lof R ℤ (fun n => A.X n) n)
  antitone n _ _ h := Submodule.map_mono (F.mono (neg_le_neg h) n)
  piece_le_component n _ := LinearMap.map_le_range
  iSupIndep_component n := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ h
    have hle : (⨆ (k) (_ : k ≠ n), LinearMap.range (DirectSum.lof R ℤ (fun n => A.X n) k)) ≤
        LinearMap.ker (DirectSum.component R ℤ (fun n => A.X n) n) :=
      iSup₂_le fun k hk => by
        rintro _ ⟨b, rfl⟩
        rw [LinearMap.mem_ker, DirectSum.component.of, dif_neg hk]
    have h0 : DirectSum.component R ℤ (fun n => A.X n) n
        (DirectSum.lof R ℤ (fun n => A.X n) n a) = 0 := hle h
    rw [DirectSum.component.lof_self] at h0
    rw [h0, map_zero]
  iSup_component := by
    rw [eq_top_iff]
    rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n a => exact Submodule.mem_iSup_of_mem n ⟨a, rfl⟩
    | add x y hx hy => exact add_mem hx hy
  differential_comp_self := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, totalDifferential_lof, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (A.d (n - 1) (n - 1 - 1)).hom, ← ModuleCat.hom_comp, A.d_comp_d]
    simp
  component_le_comap n k hnk := by
    obtain rfl : k = n - 1 := eq_sub_of_add_eq hnk
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (totalDifferential_lof A n a).symm⟩
  component_le_ker n h := absurd (sub_add_cancel n 1) (h (n - 1))
  piece_le_comap n k p hnk := by
    obtain rfl : k = n - 1 := eq_sub_of_add_eq hnk
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, F.map_d (-p) n (n - 1) a ha, (totalDifferential_lof A n a).symm⟩

/-- The filtration of a chain complex is recovered from its filtered complex. -/
theorem comap_piece_ofChainFiltration {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)
    (p n : ℤ) :
    ((ofChainFiltration F).piece n (-p)).comap (DirectSum.lof R ℤ (fun n => A.X n) n) =
      F.piece p n := by
  change ((F.piece (- -p) n).map (DirectSum.lof R ℤ (fun n => A.X n) n)).comap _ = _
  rw [Submodule.comap_map_eq_of_injective (Function.LeftInverse.injective
    (g := DirectSum.component R ℤ (fun n => A.X n) n)
    fun a => DirectSum.component.lof_self (R := R) (M := fun n => ↑(A.X n)) n a), neg_neg]

end FilteredComplex.OfModules
