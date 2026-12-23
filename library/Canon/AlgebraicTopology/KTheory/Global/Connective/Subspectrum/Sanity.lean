import Canon.AlgebraicTopology.KTheory.Global.Connective.Subspectrum
import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration.Sanity
import Canon.AlgebraicTopology.KTheory.Global.Connective.Real.Sanity
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.FiltrationColimit
import Mathlib.Topology.Instances.Discrete

/-!
# Tests for exhaustive filtrations

An orthogonal spectrum with the same based space at every level, a filtration of it by finite
sets when the space is discrete, the constant filtration of any spectrum, the filtration of
connective `K`-theory by rank, families of sets that are no filtration, and the universal property
of the colimit.
-/

noncomputable section

namespace ExhaustiveFiltrationSanity

open CategoryTheory OnePoint
open scoped Matrix
open OrthogonalSpectrum

variable (Y : Type) [TopologicalSpace Y] (y₀ : Y)

/-- The based space `Y` at every level, with trivial action and with structure maps that are
constant when the added block is nonempty. -/
def levelwise : OrthogonalSpectrum.{0} where
  X _ := Y
  base _ := y₀
  act _ _ x := x
  σ _ m _ _ x v := if m = 0 then v.elim y₀ fun _ => x else y₀
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [if_true]
      have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      refine continuous_prod_of_discrete_right.2 fun v => ?_
      induction v using OnePoint.rec with
      | infty => exact continuous_const
      | coe v => exact continuous_id
    · simp only [if_neg hm.ne']
      exact continuous_const
  σ_base n m k h v := by
    split_ifs
    · induction v using OnePoint.rec <;> rfl
    · rfl
  σ_infty n m k h x := by
    split_ifs
    · rfl
    · rfl
  σ_zero n x := by simp
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0
    · by_cases hp : p = 0
      · simp [hm, hp]
      · simp [hm, hp]
    · by_cases hp : p = 0
      · simp [hm, hp]
      · simp [hm, hp]
  σ_equivariant n m k h A B C hC x v := by
    split_ifs
    · induction v using OnePoint.rec <;> rfl
    · rfl

/-- The family `n ↦ {base} ∪ S m` of subsets of `levelwise Y y₀`. -/
def family (S : ℕ → Set Y) : ℕ → ∀ n, Set ((levelwise Y y₀).X n) :=
  fun m _ => insert y₀ (S m)

/-- For a discrete space, an increasing exhausting sequence of sets is an exhaustive filtration. -/
def discreteFiltration [DiscreteTopology Y] (S : ℕ → Set Y) (hS : Monotone S)
    (hu : ∀ y, ∃ m, y ∈ S m) : ExhaustiveFiltration (levelwise Y y₀) where
  level := family Y y₀ S
  base_mem _ _ := Set.mem_insert _ _
  act_mem _ _ _ _ hx := hx
  σ_mem m n p k h x v hx := by
    show (if p = 0 then v.elim y₀ fun _ => x else y₀) ∈ insert y₀ (S m)
    split_ifs
    · induction v using OnePoint.rec with
      | infty => exact Set.mem_insert _ _
      | coe v => exact hx
    · exact Set.mem_insert _ _
  monotone _ _ _ h := Set.insert_subset_insert (hS h)
  exhaustive _ y := (hu y).imp fun _ hm => Set.mem_insert_of_mem _ hm
  isOpen_of _ s _ := isOpen_discrete (α := Y) s

/-- The natural numbers are filtered by their initial segments. -/
theorem exists_filtration_nat :
    ∃ F : ExhaustiveFiltration (levelwise ℕ 0), F.level = family ℕ 0 Set.Iic :=
  ⟨discreteFiltration ℕ 0 Set.Iic (fun _ _ h => Set.Iic_subset_Iic.2 h) fun y => ⟨y, le_refl y⟩,
    rfl⟩

/-- The finite initial segments together with the point at infinity cover `OnePoint ℕ`, but the
space is not their colimit: the point at infinity is open in each of them and not in the space. -/
theorem not_filtration_onePoint :
    ¬ ∃ F : ExhaustiveFiltration (levelwise (OnePoint ℕ) ∞),
      F.level = family (OnePoint ℕ) ∞ fun m => OnePoint.some '' Set.Iic m := by
  rintro ⟨F, hF⟩
  have hne : ¬ IsOpen ({∞} : Set (OnePoint ℕ)) := fun h => by
    have h' := ((OnePoint.isOpen_iff_of_mem (Set.mem_singleton (∞ : OnePoint ℕ))).1 h).2
    have : (OnePoint.some ⁻¹' ({∞} : Set (OnePoint ℕ)))ᶜ = (Set.univ : Set ℕ) := by
      ext x
      simp
    rw [this] at h'
    exact Set.infinite_univ (α := ℕ) h'.finite_of_discrete
  refine hne (F.isOpen_of 0 {∞} fun m => ?_)
  have hfin : Finite (F.level m 0) := by
    rw [hF]
    exact (((Set.finite_Iic m).image OnePoint.some).insert ∞).to_subtype
  have : T1Space (F.level m 0) :=
    inferInstanceAs (T1Space {x : OnePoint ℕ // x ∈ F.level m 0})
  exact isOpen_discrete _

/-- A constant sequence of proper subsets is no exhaustive filtration. -/
theorem not_filtration_const :
    ¬ ∃ F : ExhaustiveFiltration (levelwise ℕ 0), F.level = family ℕ 0 fun _ => ∅ := by
  rintro ⟨F, hF⟩
  obtain ⟨m, hm⟩ := F.exhaustive 0 (1 : ℕ)
  rw [hF] at hm
  rcases hm with h | h
  · exact Nat.one_ne_zero h
  · exact h

/-- A decreasing sequence is no exhaustive filtration. -/
theorem not_filtration_antitone :
    ¬ ∃ F : ExhaustiveFiltration (levelwise ℕ 0), F.level = family ℕ 0 Set.Ici := by
  rintro ⟨F, hF⟩
  have h := F.monotone 0 (show 0 ≤ 2 by omega)
    (show (1 : ℕ) ∈ F.level 0 0 by rw [hF]; exact Or.inr (Nat.zero_le 1))
  rw [hF] at h
  rcases h with h | h
  · exact Nat.one_ne_zero h
  · exact absurd (show 2 ≤ 1 from h) (by omega)

/-- `Bool` without nontrivial open sets, at every level, with structure maps that keep a point. -/
def keeping : OrthogonalSpectrum.{0} :=
  letI : TopologicalSpace Bool := ⊤
  { X := fun _ => Bool
    base := fun _ => false
    act := fun _ _ x => x
    σ := fun _ _ _ _ x v => v.elim false fun _ => x
    act_one := fun _ _ => rfl
    act_mul := fun _ _ _ _ => rfl
    act_base := fun _ _ => rfl
    continuous_act := fun _ => continuous_snd
    continuous_σ := fun _ _ _ _ => continuous_top
    σ_base := fun _ _ _ _ v => by induction v using OnePoint.rec <;> rfl
    σ_infty := fun _ _ _ _ _ => rfl
    σ_zero := fun n x => by simp
    σ_assoc := fun _ _ _ _ _ _ _ _ _ _ => rfl
    σ_equivariant := fun n m k h A B C hC x v => by
      induction v using OnePoint.rec <;> rfl }

/-- An increasing exhausting sequence not closed under the structure maps is no filtration: the
point `true` enters the stage `m` at the levels up to `m` only. -/
theorem not_filtration_σ :
    ¬ ∃ F : ExhaustiveFiltration keeping, F.level = fun m n => {x : Bool | x = false ∨ n ≤ m} := by
  rintro ⟨F, hF⟩
  have h := F.σ_mem 0 0 1 1 rfl true ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
    (hF ▸ Or.inr (le_refl 0))
  rw [hF] at h
  rcases h with h | h
  · exact Bool.noConfusion h
  · exact absurd h (by omega)

/-- Every spectrum, with whatever structure maps, has the constant filtration. -/
theorem exists_filtration_univ (X : OrthogonalSpectrum.{0}) :
    ∃ F : ExhaustiveFiltration X, ∀ m n, F.level m n = Set.univ :=
  ⟨{ level := fun _ _ => Set.univ
     base_mem := fun _ _ => Set.mem_univ _
     act_mem := fun _ _ _ _ _ => Set.mem_univ _
     σ_mem := fun _ _ _ _ _ _ _ _ => Set.mem_univ _
     monotone := fun _ _ _ _ => subset_rfl
     exhaustive := fun _ _ => ⟨0, Set.mem_univ _⟩
     isOpen_of := fun n s hs => by
      obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 (hs 0)
      exact (Set.ext fun x => Set.ext_iff.1 hts ⟨x, Set.mem_univ x⟩ : t = s) ▸ ht },
    fun _ _ => rfl⟩

/-- The point `true` enters at the stage `1`: its suspensions are no basepoints and lie in the
stage `1`, not in the stage `0`. -/
theorem exists_filtration_keeping :
    ∃ F : ExhaustiveFiltration keeping,
      (F.level = fun m _ => {x : Bool | x = false ∨ 1 ≤ m}) ∧
      keeping.σ 0 1 1 rfl true ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ∈ F.level 1 1 ∧
      keeping.σ 0 1 1 rfl true ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ∉ F.level 0 1 := by
  refine ⟨{ level := fun m _ => {x : Bool | x = false ∨ 1 ≤ m}
            base_mem := fun _ _ => Or.inl rfl
            act_mem := fun _ _ _ _ hx => hx
            σ_mem := fun m n p k h x v hx => ?_
            monotone := fun _ a b hab x hx => hx.imp_right fun h => le_trans h hab
            exhaustive := fun _ _ => ⟨1, Or.inr (le_refl 1)⟩
            isOpen_of := fun n s hs => ?_ }, rfl, Or.inr (le_refl 1), ?_⟩
  · induction v using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe v => exact hx
  · obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 (hs 1)
    have hst : s = t := Set.ext fun x => (Set.ext_iff.1 hts ⟨x, Or.inr (le_refl 1)⟩).symm
    exact hst ▸ ht
  · rintro (h | h)
    · exact Bool.noConfusion h
    · exact absurd h (by omega)

/-- Connective `K`-theory is filtered by rank: the unit is of rank one. -/
theorem exists_filtration_rank :
    ∃ F : ExhaustiveFiltration GlobalKTheory.ku.toSpectrum,
      GlobalKTheory.ku.obj.ι ∈ F.level 1 0 ∧ GlobalKTheory.ku.obj.ι ∉ F.level 0 0 :=
  ⟨GlobalKTheory.kuRankFiltration, GlobalKTheory.ι_mem_kuRankFiltration, fun h =>
    GlobalKTheoryRankFiltrationSanity.rankOne_ι_ne_base
      (Subtype.ext (GlobalKTheoryRankFiltrationSanity.eq_base_of_mem_zero 0 _ h))⟩

/-- The source's rank filtration of `ku` is one: the `m`-th stage consists of the configurations
whose subspaces have dimensions adding up to at most `m`, and at every positive level each stage
is a proper subset of the next. -/
theorem exists_filtration_kuRank :
    ∃ F : ExhaustiveFiltration GlobalKTheory.ku.toSpectrum,
      (∀ m n (E : GlobalKTheory.Level n),
        E ∈ F.level m n ↔ ∑ᶠ a, Module.finrank ℂ (E.space a) ≤ m) ∧
      ∀ m n, F.level m (n + 1) ⊂ F.level (m + 1) (n + 1) :=
  ⟨GlobalKTheory.kuRankFiltration, GlobalKTheoryRankFiltrationSanity.mem_iff, fun m n =>
    (Set.ssubset_iff_of_subset
      (GlobalKTheory.kuRankFiltration.monotone (n + 1) (Nat.le_succ m))).2
      ⟨_, GlobalKTheoryRankFiltrationSanity.strict n m⟩⟩

/-- The source's rank filtration of `ko` is one: the `m`-th stage consists of the real
configurations of total dimension at most `m`, and at every positive level each stage is a proper
subset of the next. -/
theorem exists_filtration_koRank :
    ∃ F : ExhaustiveFiltration GlobalKTheory.ko.toSpectrum,
      (∀ m n (E : GlobalKTheory.Level n) (hE : GlobalKTheory.IsRealConfiguration E),
        (⟨E, hE⟩ : {E : GlobalKTheory.Level n // GlobalKTheory.IsRealConfiguration E}) ∈
          F.level m n ↔ ∑ᶠ a, Module.finrank ℂ (E.space a) ≤ m) ∧
      ∀ m n, F.level m (n + 1) ⊂ F.level (m + 1) (n + 1) :=
  ⟨GlobalKTheory.koRankFiltration,
    fun m n E _ => GlobalKTheoryRankFiltrationSanity.mem_iff m n E, fun m n =>
    (Set.ssubset_iff_of_subset
      (GlobalKTheory.koRankFiltration.monotone (n + 1) (Nat.le_succ m))).2
      ⟨⟨GlobalKTheoryRankFiltrationSanity.powerLines n m,
        GlobalKTheoryRealSanity.isReal_labelledLines _ _ _
          fun a => GlobalKTheoryRealSanity.conj_varPow 0 a.1⟩,
        GlobalKTheoryRankFiltrationSanity.strict n m⟩⟩

/-- A sequence of subsets without the basepoint is no filtration: its first set is empty. -/
theorem not_filtration_base :
    ¬ ∃ F : ExhaustiveFiltration (levelwise ℕ 0), F.level = fun m _ => Set.Iio m := by
  rintro ⟨F, hF⟩
  have h : (0 : ℕ) ∈ F.level 0 0 := F.base_mem 0 0
  rw [hF] at h
  exact Nat.not_lt_zero 0 h

/-- The real line at every level, an orthogonal matrix acting by its determinant, with structure
maps that are constant when the added block is nonempty. -/
def reversing : OrthogonalSpectrum.{0} where
  X _ := ℝ
  base _ := 0
  act _ A x := A.1.det * x
  σ _ m _ _ x v := if m = 0 then v.elim 0 fun _ => x else 0
  act_one _ x := by simp
  act_mul _ A B x := by simp [Matrix.det_mul, mul_assoc]
  act_base _ _ := mul_zero _
  continuous_act _ :=
    ((Continuous.matrix_det continuous_subtype_val).comp continuous_fst).mul continuous_snd
  continuous_σ n m k h := (levelwise ℝ 0).continuous_σ n m k h
  σ_base := (levelwise ℝ 0).σ_base
  σ_infty := (levelwise ℝ 0).σ_infty
  σ_zero := (levelwise ℝ 0).σ_zero
  σ_assoc := (levelwise ℝ 0).σ_assoc
  σ_equivariant n m k h A B C hC x v := by
    split_ifs with hm
    · subst hm
      induction v using OnePoint.rec with
      | infty => simp
      | coe v =>
        simp [hC, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, -Matrix.reindex_apply]
    · simp

/-- An increasing exhausting sequence not closed under the action is no filtration: a reflection
carries `1` out of the first set. -/
theorem not_filtration_act :
    ¬ ∃ F : ExhaustiveFiltration reversing,
      F.level = fun m _ => {x : ℝ | x = 0 ∨ x = 1 ∨ 1 ≤ m} := by
  rintro ⟨F, hF⟩
  have hA : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).2 (by simp)
  have h := F.act_mem 0 1 ⟨_, hA⟩ (1 : ℝ) (hF ▸ Or.inr (Or.inl rfl))
  rw [hF] at h
  have hv : reversing.act 1 ⟨_, hA⟩ (1 : ℝ) = (-1 : ℝ) := by
    show Matrix.det (-1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 = -1
    simp [Matrix.det_unique]
  rw [hv] at h
  rcases h with h | h | h <;> norm_num at h

/-- A map out of a level is continuous exactly when its restriction to every stage is. -/
theorem continuous_iff_stages {X : OrthogonalSpectrum.{0}} (F : ExhaustiveFiltration X) {n : ℕ}
    {Z : Type} [TopologicalSpace Z] (f : X.X n → Z) :
    Continuous f ↔ ∀ m, Continuous (f ∘ (F.inclusion m).f n) :=
  ⟨fun hf m => hf.comp ((F.inclusion m).continuous_f n), fun h =>
    continuous_def.2 fun U hU => F.isOpen_of n _ fun m => (h m).isOpen_preimage U hU⟩

/-- The stages are nested and their union is the whole level. -/
theorem iUnion_level {X : OrthogonalSpectrum.{0}} (F : ExhaustiveFiltration X) (n : ℕ) :
    (∀ m, F.level m n ⊆ F.level (m + 1) n) ∧ (⋃ m, F.level m n) = Set.univ :=
  ⟨fun m => F.monotone n (Nat.le_succ m),
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (F.exhaustive n x)⟩

/-- A filtered spectrum is the colimit of its subspectra: compatible maps out of the stages extend
to exactly one map out of the spectrum. -/
theorem existsUnique_extension {X Z : OrthogonalSpectrum.{0}} (F : ExhaustiveFiltration X)
    (φ : ∀ m, F.stage m ⟶ Z) (hφ : ∀ (m m' : ℕ) (h : m ≤ m'), F.step h ≫ φ m' = φ m) :
    ∃! ψ : X ⟶ Z, ∀ m, F.inclusion m ≫ ψ = φ m :=
  FoundationalLemmas.GlobalKTheory.existsUnique_extension F φ hφ

end ExhaustiveFiltrationSanity

end
