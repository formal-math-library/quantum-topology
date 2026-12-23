/-
Classes and residual fields of the interval with both ends in one representation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalEdge
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.IntervalPairs
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Classes of the interval

Bases of the cohomology of the interval relative to both ends, to one and to none, and, with both
ends in the `A`-representation, a graded basis of the residual fields made of a class and its dual.

## Main definitions

* `BVBFV.IntervalEdge.basesBoth`, `BVBFV.IntervalEdge.basesOne`, `BVBFV.IntervalEdge.basesNone`:
  the bases.
-/

open scoped Manifold ContDiff
open Module Manifold BVBFV.IntervalModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalEdge

/-- The interval with both ends in the `A`-representation. -/
abbrev both : PolarisedManifold 0 := interval (Set.univ : Set Ends)

/-- The interval with the left end in the `A`-representation. -/
abbrev mixed : PolarisedManifold 0 := interval ({Sum.inl 0} : Set Ends)

/-- The interval with no end in the `A`-representation. -/
abbrev none : PolarisedManifold 0 := interval (∅ : Set Ends)

/-- The left end is not all of the boundary. -/
theorem left_ne_univ : ({Sum.inl 0} : Set Ends) ≠ Set.univ := fun h => by
  have h' : (Sum.inr 0 : Ends) ∈ ({Sum.inl 0} : Set Ends) := h ▸ Set.mem_univ _
  simp at h'

/-- No end is in the `B`-representation. -/
theorem bPart_both : both.bPart = (∅ : Set Ends) :=
  Set.compl_univ

/-- The class of `dt`. -/
def dtClass : both.cohomologyA 1 :=
  both.classA 1 (IntervalForms.closedDt Set.univ)

/-- The class of the constant one, relative to nothing. -/
def oneClass : none.cohomologyA 0 :=
  none.classA 0 (IntervalForms.closedOne rfl)

/-- The class of the constant one in `H(M, ∂₂M)`. -/
def oneClassB : both.cohomologyB 0 :=
  both.classB 0 (IntervalForms.closedOne bPart_both)

/-- The class of the constant one spans `H⁰(M, ∂₂M)`. -/
theorem bijective_smul_oneClassB : Function.Bijective fun a : ℝ => a • oneClassB :=
  IntervalForms.bijective_smul_classOne bPart_both

/-- Relative to both ends there are only classes of degree one. -/
theorem subsingleton_cohomologyA_both {p : ℕ} (hp : p ≠ 1) : Subsingleton (both.cohomologyA p) := by
  rcases p with _ | _ | p
  · exact IntervalForms.subsingleton_cohomology_zero Set.univ_nonempty
  · exact absurd rfl hp
  · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)

/-- With both ends in the `A`-representation `H(M, ∂₂M)` has only classes of degree zero. -/
theorem subsingleton_cohomologyB_both {q : ℕ} (hq : q ≠ 0) : Subsingleton (both.cohomologyB q) := by
  rcases q with _ | _ | q
  · exact absurd rfl hq
  · exact IntervalForms.subsingleton_cohomology_one fun h => by
      have h' : (Sum.inl 0 : Ends) ∈ (∅ : Set Ends) := bPart_both ▸ h ▸ Set.mem_univ _
      exact h'
  · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)

/-- Multiples of a class that spans a line, scaled. -/
theorem bijective_smul_smul {X : Type*} [AddCommGroup X] [Module ℝ X] {x : X} {c : ℝ} (hc : c ≠ 0)
    (h : Function.Bijective fun a : ℝ => a • x) :
    Function.Bijective (LinearMap.toSpanSingleton ℝ X (c • x)) := by
  have he : ⇑(LinearMap.toSpanSingleton ℝ X (c • x)) = (fun a : ℝ => a • x) ∘ fun a => a * c :=
    funext fun a => by simp [smul_smul]
  rw [he]
  exact h.comp (mulRight_bijective₀ c hc)

/-- The basis with one vector of a line. -/
def lineBasis {X : Type*} [AddCommGroup X] [Module ℝ X] {x : X} {c : ℝ} (hc : c ≠ 0)
    (h : Function.Bijective fun a : ℝ => a • x) : Basis (Fin 1) ℝ X :=
  (Basis.singleton (Fin 1) ℝ).map (LinearEquiv.ofBijective _ (bijective_smul_smul hc h))

/-- Its vector. -/
theorem lineBasis_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {x : X} {c : ℝ} (hc : c ≠ 0)
    (h : Function.Bijective fun a : ℝ => a • x) (i : Fin 1) : lineBasis hc h i = c • x := by
  simp [lineBasis]

/-- The empty basis of a space without nonzero vectors. -/
def emptyBasis {X : Type*} [AddCommGroup X] [Module ℝ X] (h : Subsingleton X) :
    Basis (Fin 0) ℝ X :=
  haveI := h
  Basis.empty _

/-- The basis `c dt` relative to both ends. -/
def basesBoth {c : ℝ} (hc : c ≠ 0) : ∀ p, Basis (Fin (bettiBoth p)) ℝ (both.cohomologyA p)
  | 0 => emptyBasis (subsingleton_cohomologyA_both (by decide))
  | 1 => lineBasis hc (IntervalForms.bijective_smul_classDt rfl)
  | _ + 2 => emptyBasis (subsingleton_cohomologyA_both (by omega))

/-- Its class of degree one. -/
theorem basesBoth_apply {c : ℝ} (hc : c ≠ 0) (i : Fin (bettiBoth 1)) :
    basesBoth hc 1 i = c • dtClass :=
  lineBasis_apply hc (IntervalForms.bijective_smul_classDt rfl) i

/-- The empty bases relative to one end. -/
def basesOne : ∀ p, Basis (Fin (bettiOne p)) ℝ (mixed.cohomologyA p)
  | 0 =>
    emptyBasis (IntervalForms.subsingleton_cohomology_zero (s := ({Sum.inl 0} : Set Ends))
      (Set.singleton_nonempty _))
  | 1 =>
    emptyBasis (IntervalForms.subsingleton_cohomology_one left_ne_univ)
  | p + 2 =>
    emptyBasis (IntervalForms.subsingleton_cohomology_of_two_le (s := ({Sum.inl 0} : Set Ends))
      (q := p + 2) (by omega))

/-- The basis `c` relative to nothing. -/
def basesNone {c : ℝ} (hc : c ≠ 0) : ∀ p, Basis (Fin (bettiNone p)) ℝ (none.cohomologyA p)
  | 0 => lineBasis hc (IntervalForms.bijective_smul_classOne rfl)
  | 1 =>
    emptyBasis (IntervalForms.subsingleton_cohomology_one (s := (∅ : Set Ends)) Set.empty_ne_univ)
  | p + 2 =>
    emptyBasis (IntervalForms.subsingleton_cohomology_of_two_le (s := (∅ : Set Ends))
      (q := p + 2) (by omega))

/-- Its class of degree zero. -/
theorem basesNone_apply {c : ℝ} (hc : c ≠ 0) (i : Fin (bettiNone 0)) :
    basesNone hc 0 i = c • oneClass :=
  lineBasis_apply hc (IntervalForms.bijective_smul_classOne rfl) i

/-- The classes dual to `c dt`. -/
def dualBoth (c : ℝ) : ∀ p, Fin (bettiBoth p) → both.cohomologyB (0 + 1 - p)
  | 1 => fun _ => (-c⁻¹) • oneClassB
  | 0 => fun i => i.elim0
  | _ + 2 => fun i => i.elim0

/-- The constant times `dt` integrates to one. -/
theorem wedgeIntegral_one_dt :
    both.wedgeIntegral (IntervalForms.closedOne bPart_both).1.1
      (IntervalForms.closedDt (Set.univ : Set Ends)).1.1 = 1 := by
  refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 1) (Orientation.icc 0 1)) ?_)
    IntervalForms.integral_dt
  funext z
  ext v
  exact (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 1)) _ _ v).trans
    (one_mul _)

/-- The classes are dual for the BV pairing. -/
theorem residualPairing_dualBoth {c : ℝ} (hc : c ≠ 0) (p : ℕ) (hp : p ≤ 0 + 1)
    (i j : Fin (bettiBoth p)) :
    residualPairing both (((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ)) (1 - p)
      (residualB both (0 + 1 - p) (dualBoth c p i)) (residualA both p (basesBoth hc p j)) =
        if i = j then 1 else 0 := by
  rcases p with _ | _ | p
  · exact i.elim0
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [if_pos rfl, basesBoth_apply]
    simp only [dualBoth, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h := residualPairing_classes both (p := 1) (q := 0)
      (IntervalForms.closedDt (Set.univ : Set Ends)) (IntervalForms.closedOne bPart_both)
    rw [wedgeIntegral_one_dt] at h
    erw [h]
    field_simp
    norm_num
  · omega

/-- A graded basis of the residual fields is made of `c dt` and its dual. -/
theorem exists_gradedBasis_both {c : ℝ} (hc : c ≠ 0) :
    ∃ e : GradedBasis (ResidualFields both), ∀ (g : ℤ) (v : ResidualFields both g),
      v ∈ Set.range (e g) ↔
      (∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields both g) =
          ⟨1 - p, residualA both p (basesBoth hc p i)⟩) ∨
        ∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields both g) =
          ⟨((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ), residualB both (0 + 1 - p) (dualBoth c p i)⟩ := by
  have hind : ∀ p, p ≠ 1 → IsEmpty (Fin (bettiBoth p)) := fun p hp =>
    ⟨fun i => (basesBoth hc p).ne_zero i
      (@Subsingleton.elim _ (subsingleton_cohomologyA_both hp) _ _)⟩
  have hg : ∀ g, ∃ (m : ℕ) (β : Basis (Fin m) ℝ (ResidualFields both g)), ∀ v,
      v ∈ Set.range β ↔
      (∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields both g) =
          ⟨1 - p, residualA both p (basesBoth hc p i)⟩) ∨
        ∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields both g) =
          ⟨((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ), residualB both (0 + 1 - p) (dualBoth c p i)⟩ := by
    intro g
    by_cases h0 : g = 1 - ((1 : ℕ) : ℤ)
    · subst h0
      have hbij : Function.Bijective (residualA both 1) := by
        refine ⟨fun x y h => (compA_residualA_self both 1 x).symm.trans
            ((congrArg _ h).trans (compA_residualA_self both 1 y)),
          fun v => ⟨compA both _ 1 v,
            sub_eq_zero.1 (eq_zero_of_comp both (fun p => ?_) fun q => ?_)⟩⟩
        · rcases eq_or_ne p 1 with rfl | hp
          · rw [map_sub, compA_residualA_self, sub_self]
          · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
        · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
      refine ⟨1, (basesBoth hc 1).map (LinearEquiv.ofBijective _ hbij), fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        exact .inl ⟨1, le_rfl, i, rfl⟩
      · rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩)
        · obtain rfl : p = 1 := by have := congrArg Sigma.fst hi; simp only at this; omega
          exact ⟨i, (eq_of_heq (Sigma.mk.inj hi).2).symm⟩
        · have := congrArg Sigma.fst hi
          simp only at this
          omega
    by_cases h1 : g = ((0 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ)
    · subst h1
      have hbij : Function.Bijective (residualB both 0) := by
        refine ⟨fun x y h => (compB_residualB_self both 0 x).symm.trans
            ((congrArg _ h).trans (compB_residualB_self both 0 y)),
          fun v => ⟨compB both _ 0 v,
            sub_eq_zero.1 (eq_zero_of_comp both (fun p => ?_) fun q => ?_)⟩⟩
        · rcases eq_or_ne p 1 with rfl | hp
          · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
          · exact @Subsingleton.elim _ (subsingleton_cohomologyA_both hp) _ _
        · rcases eq_or_ne q 0 with rfl | hq
          · rw [map_sub, compB_residualB_self, sub_self]
          · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
      refine ⟨1, (lineBasis (X := both.cohomologyB 0) (x := oneClassB)
        (neg_ne_zero.2 (inv_ne_zero hc)) bijective_smul_oneClassB).map
        (LinearEquiv.ofBijective _ hbij), fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        refine .inr ⟨1, le_rfl, i, Sigma.ext rfl (heq_of_eq ?_)⟩
        exact congrArg (residualB both 0) (lineBasis_apply (neg_ne_zero.2 (inv_ne_zero hc))
          bijective_smul_oneClassB i)
      · rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩)
        · have := congrArg Sigma.fst hi
          simp only at this
          omega
        · obtain rfl : p = 1 := by have := congrArg Sigma.fst hi; simp only at this; omega
          refine ⟨i, ((eq_of_heq (Sigma.mk.inj hi).2).trans ?_).symm⟩
          exact (congrArg (residualB both 0) (lineBasis_apply (neg_ne_zero.2 (inv_ne_zero hc))
            bijective_smul_oneClassB i)).symm
    have : Subsingleton (ResidualFields both g) := subsingleton_of_forall_eq 0 fun v =>
      eq_zero_of_comp both (fun p => by
        rcases eq_or_ne p 1 with rfl | hp
        · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
        · exact @Subsingleton.elim _ (subsingleton_cohomologyA_both hp) _ _) fun q => by
        rcases eq_or_ne q 0 with rfl | hq
        · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
        · exact @Subsingleton.elim _ (subsingleton_cohomologyB_both hq) _ _
    refine ⟨0, Basis.empty _, fun v => ⟨fun ⟨i, _⟩ => i.elim0, ?_⟩⟩
    rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩) <;>
      rcases eq_or_ne p 1 with rfl | hp1
    · exact absurd (congrArg Sigma.fst hi) h0
    · exact (hind p hp1).elim i
    · exact absurd (congrArg Sigma.fst hi) h1
    · exact (hind p hp1).elim i
  choose m β hβ using hg
  refine ⟨fun g => (β g).reindex (finCongr
    ((finrank_eq_card_basis (β g)).trans (Fintype.card_fin _)).symm), fun g v => ?_⟩
  rw [Basis.range_reindex]
  exact hβ g v

/-- A graded basis made of `c dt` and its dual. -/
def gradedBasisBoth {c : ℝ} (hc : c ≠ 0) : GradedBasis (ResidualFields both) :=
  (exists_gradedBasis_both hc).choose

/-- Both ends are in the `B`-representation. -/
theorem bPart_none : none.bPart = (Set.univ : Set Ends) :=
  Set.compl_empty

/-- The class of `dt` in `H(M, ∂₂M)`. -/
def dtClassB : none.cohomologyB 1 :=
  none.classB 1 (IntervalForms.closedDt _)

/-- The class of `dt` spans `H¹(M, ∂₂M)`. -/
theorem bijective_smul_dtClassB : Function.Bijective fun a : ℝ => a • dtClassB :=
  IntervalForms.bijective_smul_classDt bPart_none

/-- Relative to nothing there are only classes of degree zero. -/
theorem subsingleton_cohomologyA_none {p : ℕ} (hp : p ≠ 0) : Subsingleton (none.cohomologyA p) := by
  rcases p with _ | _ | p
  · exact absurd rfl hp
  · exact IntervalForms.subsingleton_cohomology_one Set.empty_ne_univ
  · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)

/-- With both ends in the `B`-representation `H(M, ∂₂M)` has only classes of degree one. -/
theorem subsingleton_cohomologyB_none {q : ℕ} (hq : q ≠ 1) :
    Subsingleton (none.cohomologyB q) := by
  rcases q with _ | _ | q
  · exact IntervalForms.subsingleton_cohomology_zero ⟨Sum.inl 0, Set.notMem_empty _⟩
  · exact absurd rfl hq
  · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)

/-- The classes `a dt` in `H(M, ∂₂M)`, dual to `c` for `a = -c⁻¹`. -/
def dualNone (a : ℝ) : ∀ p, Fin (bettiNone p) → none.cohomologyB (0 + 1 - p)
  | 0 => fun _ => a • dtClassB
  | 1 => fun i => i.elim0
  | _ + 2 => fun i => i.elim0

/-- `dt` times the constant integrates to one. -/
theorem wedgeIntegral_dt_one :
    none.wedgeIntegral (IntervalForms.closedDt none.bPart).1.1
      (IntervalForms.closedOne (s := (∅ : Set Ends)) rfl).1.1 = 1 := by
  refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 1) (Orientation.icc 0 1)) ?_)
    IntervalForms.integral_dt
  funext z
  ext v
  exact (wedgeAt_one_zero_apply (V := EuclideanSpace ℝ (Fin 1))
    (IntervalForms.dt z) _ v).trans (mul_one _)

/-- The classes are dual for the BV pairing. -/
theorem residualPairing_dualNone {c : ℝ} (hc : c ≠ 0) (p : ℕ) (hp : p ≤ 0 + 1)
    (i j : Fin (bettiNone p)) :
    residualPairing none (((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ)) (1 - p)
      (residualB none (0 + 1 - p) (dualNone (-c⁻¹) p i))
      (residualA none p (basesNone hc p j)) = if i = j then 1 else 0 := by
  rcases p with _ | _ | p
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [if_pos rfl, basesNone_apply]
    simp only [dualNone, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h := residualPairing_classes none (p := 0) (q := 1)
      (IntervalForms.closedOne (s := (∅ : Set Ends)) rfl) (IntervalForms.closedDt none.bPart)
    rw [wedgeIntegral_dt_one] at h
    erw [h]
    field_simp
    norm_num
  · exact i.elim0
  · omega

/-- A graded basis of the residual fields is made of `c` and a multiple of `dt`. -/
theorem exists_gradedBasis_none {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) :
    ∃ e : GradedBasis (ResidualFields none), ∀ (g : ℤ) (v : ResidualFields none g),
      v ∈ Set.range (e g) ↔
      (∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields none g) =
          ⟨1 - p, residualA none p (basesNone hc p i)⟩) ∨
        ∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields none g) =
          ⟨((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ), residualB none (0 + 1 - p) (dualNone a p i)⟩ := by
  have hind : ∀ p, p ≠ 0 → IsEmpty (Fin (bettiNone p)) := fun p hp =>
    ⟨fun i => (basesNone hc p).ne_zero i
      (@Subsingleton.elim _ (subsingleton_cohomologyA_none hp) _ _)⟩
  have hg : ∀ g, ∃ (m : ℕ) (β : Basis (Fin m) ℝ (ResidualFields none g)), ∀ v,
      v ∈ Set.range β ↔
      (∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields none g) =
          ⟨1 - p, residualA none p (basesNone hc p i)⟩) ∨
        ∃ p ≤ (0 : ℕ) + 1, ∃ i, (⟨g, v⟩ : Σ g, ResidualFields none g) =
          ⟨((0 : ℕ) : ℤ) - 1 - (0 + 1 - p : ℕ), residualB none (0 + 1 - p) (dualNone a p i)⟩ := by
    intro g
    by_cases h0 : g = 1 - ((0 : ℕ) : ℤ)
    · subst h0
      have hbij : Function.Bijective (residualA none 0) := by
        refine ⟨fun x y h => (compA_residualA_self none 0 x).symm.trans
            ((congrArg _ h).trans (compA_residualA_self none 0 y)),
          fun v => ⟨compA none _ 0 v,
            sub_eq_zero.1 (eq_zero_of_comp none (fun p => ?_) fun q => ?_)⟩⟩
        · rcases eq_or_ne p 0 with rfl | hp
          · rw [map_sub, compA_residualA_self, sub_self]
          · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
        · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
      refine ⟨1, (basesNone hc 0).map (LinearEquiv.ofBijective _ hbij), fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        exact .inl ⟨0, by omega, i, rfl⟩
      · rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩)
        · obtain rfl : p = 0 := by have := congrArg Sigma.fst hi; simp only at this; omega
          exact ⟨i, (eq_of_heq (Sigma.mk.inj hi).2).symm⟩
        · have := congrArg Sigma.fst hi
          simp only at this
          omega
    by_cases h1 : g = ((0 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ)
    · subst h1
      have hbij : Function.Bijective (residualB none 1) := by
        refine ⟨fun x y h => (compB_residualB_self none 1 x).symm.trans
            ((congrArg _ h).trans (compB_residualB_self none 1 y)),
          fun v => ⟨compB none _ 1 v,
            sub_eq_zero.1 (eq_zero_of_comp none (fun p => ?_) fun q => ?_)⟩⟩
        · rcases eq_or_ne p 0 with rfl | hp
          · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
          · exact @Subsingleton.elim _ (subsingleton_cohomologyA_none hp) _ _
        · rcases eq_or_ne q 1 with rfl | hq
          · rw [map_sub, compB_residualB_self, sub_self]
          · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
      refine ⟨1, (lineBasis (X := none.cohomologyB 1) (x := dtClassB) ha
        bijective_smul_dtClassB).map (LinearEquiv.ofBijective _ hbij), fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        refine .inr ⟨0, by omega, i, Sigma.ext rfl (heq_of_eq ?_)⟩
        exact congrArg (residualB none 1) (lineBasis_apply ha bijective_smul_dtClassB i)
      · rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩)
        · have := congrArg Sigma.fst hi
          simp only at this
          omega
        · obtain rfl : p = 0 := by have := congrArg Sigma.fst hi; simp only at this; omega
          refine ⟨i, ((eq_of_heq (Sigma.mk.inj hi).2).trans ?_).symm⟩
          exact (congrArg (residualB none 1) (lineBasis_apply ha bijective_smul_dtClassB i)).symm
    have : Subsingleton (ResidualFields none g) := subsingleton_of_forall_eq 0 fun v =>
      eq_zero_of_comp none (fun p => by
        rcases eq_or_ne p 0 with rfl | hp
        · rw [compA, dif_neg (by omega), LinearMap.zero_apply]
        · exact @Subsingleton.elim _ (subsingleton_cohomologyA_none hp) _ _) fun q => by
        rcases eq_or_ne q 1 with rfl | hq
        · rw [compB, dif_neg (by omega), LinearMap.zero_apply]
        · exact @Subsingleton.elim _ (subsingleton_cohomologyB_none hq) _ _
    refine ⟨0, Basis.empty _, fun v => ⟨fun ⟨i, _⟩ => i.elim0, ?_⟩⟩
    rintro (⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩) <;>
      rcases eq_or_ne p 0 with rfl | hp1
    · exact absurd (congrArg Sigma.fst hi) h0
    · exact (hind p hp1).elim i
    · exact absurd (congrArg Sigma.fst hi) h1
    · exact (hind p hp1).elim i
  choose m β hβ using hg
  refine ⟨fun g => (β g).reindex (finCongr
    ((finrank_eq_card_basis (β g)).trans (Fintype.card_fin _)).symm), fun g v => ?_⟩
  rw [Basis.range_reindex]
  exact hβ g v

/-- A graded basis made of `c` and `a dt`. -/
def gradedBasisNone {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) : GradedBasis (ResidualFields none) :=
  (exists_gradedBasis_none hc ha).choose

/-- **Scaling the dual class scales the Berezinian.** -/
theorem berezinian_gradedBasisNone {c a a' : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    berezinian (gradedBasisNone hc ha) (gradedBasisNone hc ha') = a' / a := by
  have he := (exists_gradedBasis_none hc ha).choose_spec
  have he' := (exists_gradedBasis_none hc ha').choose_spec
  have hind : ∀ p, p ≠ 0 → IsEmpty (Fin (bettiNone p)) := fun p hp =>
    ⟨fun i => (basesNone hc p).ne_zero i
      (@Subsingleton.elim _ (subsingleton_cohomologyA_none hp) _ _)⟩
  have hB : ∀ i, gradedBasisNone hc ha (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) i =
        residualB none 1 (a • dtClassB) ∧
      gradedBasisNone hc ha' (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) i =
        residualB none 1 (a' • dtClassB) := by
    have key : ∀ {b : ℝ} (hb : b ≠ 0) i, gradedBasisNone hc hb (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) i =
        residualB none 1 (b • dtClassB) := fun {b} hb i => by
      rcases ((exists_gradedBasis_none hc hb).choose_spec _ _).1 ⟨i, rfl⟩ with
        ⟨p, hp, j, hj⟩ | ⟨p, hp, j, hj⟩
      · have := congrArg Sigma.fst hj
        simp only at this
        omega
      · obtain rfl : p = 0 := by
          by_contra hne
          exact (hind p hne).false j
        exact eq_of_heq (Sigma.mk.inj hj).2
    exact fun i => ⟨key ha i, key ha' i⟩
  have hrank : Fintype.card
      (Fin (finrank ℝ (ResidualFields none (((0 : ℕ) : ℤ) - 1 - (1 : ℕ))))) = 1 := by
    obtain ⟨i, -⟩ := (he (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) _).2
      (Or.inr ⟨0, by omega, (0 : Fin 1), rfl⟩)
    exact Fintype.card_eq_one_iff.2 ⟨i, fun j =>
      (gradedBasisNone hc ha _).injective ((hB j).1.trans (hB i).1.symm)⟩
  rw [berezinian, finprod_eq_single _ (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) fun g hg => ?_]
  · have hsm : ⇑(gradedBasisNone hc ha' (((0 : ℕ) : ℤ) - 1 - (1 : ℕ))) =
        fun i => (a' / a) • gradedBasisNone hc ha (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)) i := by
      funext i
      rw [(hB i).1, (hB i).2, ← map_smul, smul_smul, div_mul_cancel₀ _ ha]
    rw [hsm, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, hrank, pow_one]
    norm_num [Int.negOnePow_even 2 even_two]
  · have heq : ∀ i, gradedBasisNone hc ha' g i ∈ Set.range (gradedBasisNone hc ha g) := fun i => by
      refine (he g _).2 ?_
      rcases (he' g _).1 ⟨i, rfl⟩ with h | ⟨p, hp, j, hj⟩
      · exact Or.inl h
      · obtain rfl : p = 0 := by
          by_contra hne
          exact (hind p hne).false j
        exact absurd (congrArg Sigma.fst hj) (by simpa using hg)
    have hone : ∀ i i' : Fin (finrank ℝ (ResidualFields none g)), i = i' := by
      intro i i'
      refine (gradedBasisNone hc ha g).injective ?_
      rcases (he g _).1 ⟨i, rfl⟩ with ⟨p, hp, j, hj⟩ | ⟨p, hp, j, hj⟩ <;>
        rcases (he g _).1 ⟨i', rfl⟩ with ⟨p', hp', j', hj'⟩ | ⟨p', hp', j', hj'⟩
      all_goals
        obtain rfl : p = 0 := by
          by_contra hne
          exact (hind p hne).false j
      all_goals
        obtain rfl : p' = 0 := by
          by_contra hne
          exact (hind p' hne).false j'
      · rw [Subsingleton.elim (α := Fin 1) j' j] at hj'
        exact eq_of_heq (Sigma.mk.inj (hj.trans hj'.symm)).2
      · exact absurd (congrArg Sigma.fst hj') (by simpa using hg)
      · exact absurd (congrArg Sigma.fst hj) (by simpa using hg)
      · exact absurd (congrArg Sigma.fst hj) (by simpa using hg)
    have hfun : ⇑(gradedBasisNone hc ha' g) = ⇑(gradedBasisNone hc ha g) := funext fun i => by
      obtain ⟨i', hi'⟩ := heq i
      rw [← hi', hone i' i]
    rw [hfun, Basis.det_self, one_zpow]

/-- There are no residual fields of the interval with ends of both kinds. -/
theorem subsingleton_residualFields_mixed (g : ℤ) : Subsingleton (ResidualFields mixed g) := by
  have hA : ∀ p, Subsingleton (mixed.cohomologyA p) := by
    rintro (_ | _ | p)
    · exact IntervalForms.subsingleton_cohomology_zero (Set.singleton_nonempty _)
    · exact IntervalForms.subsingleton_cohomology_one left_ne_univ
    · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)
  have hB : ∀ q, Subsingleton (mixed.cohomologyB q) := by
    rintro (_ | _ | q)
    · exact IntervalForms.subsingleton_cohomology_zero (s := ({Sum.inl 0} : Set Ends)ᶜ)
        ⟨Sum.inr 0, by simp⟩
    · exact IntervalForms.subsingleton_cohomology_one (s := ({Sum.inl 0} : Set Ends)ᶜ) fun h => by
        have h' : (Sum.inl 0 : Ends) ∈ ({Sum.inl 0} : Set Ends)ᶜ := h ▸ Set.mem_univ _
        simp at h'
    · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)
  exact subsingleton_of_forall_eq 0 fun v => eq_zero_of_comp mixed
    (fun p => (hA p).elim _ _) fun q => (hB q).elim _ _

end BVBFV.IntervalEdge

end
