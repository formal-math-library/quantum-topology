import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.RankClosed
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.RankMultiplicative
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.RankOne
import Canon.Lemmas.GlobalKTheory.Examples

/-!
# Tests for the rank filtration of `ku`

The rank as a sum of dimensions, the strictly increasing exhaustive sequence, the points of rank
one, an exact product of ranks, and the ring `ku[1]` with its inclusion and modules.
-/

noncomputable section

namespace GlobalKTheoryRankFiltrationSanity

open CategoryTheory MvPolynomial
open scoped InnerProductSpace OnePoint Matrix
open GlobalKTheory

/-- The total dimension of orthogonal subspaces is the sum of their dimensions. -/
theorem totalDim_eq_finsum {n : ℕ} (E : Level n) :
    totalDim E = ∑ᶠ a, Module.finrank ℂ (E.space a) := by
  classical
  set s := (Config.finite_support E).toFinset
  have key : ∀ t : Finset (OnePoint (Fin n → ℝ)),
      Module.finrank ℂ ↥(⨆ a ∈ t, E.space a) = ∑ a ∈ t, Module.finrank ℂ (E.space a) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [show (⨆ a ∈ (∅ : Finset (OnePoint (Fin n → ℝ))), E.space a) = ⊥ by simp, finrank_bot,
        Finset.sum_empty]
    | insert a t ha ht =>
      have := Config.finiteDimensional_space E a
      have : FiniteDimensional ℂ ↥(⨆ b ∈ t, E.space b) :=
        haveI := E.finiteDimensional_iSup
        Submodule.finiteDimensional_of_le (iSup₂_le fun b _ => le_iSup E.space b)
      have hd : E.space a ⊓ (⨆ b ∈ t, E.space b) = ⊥ :=
        disjoint_iff.1 (Submodule.IsOrtho.disjoint (Submodule.isOrtho_iSup_right.2 fun b =>
          Submodule.isOrtho_iSup_right.2 fun hb => E.pairwise_isOrtho fun h => ha (h ▸ hb)))
      have h := Submodule.finrank_sup_add_finrank_inf_eq (E.space a) (⨆ b ∈ t, E.space b)
      rw [hd, finrank_bot, add_zero, ht] at h
      rw [Finset.iSup_insert, h, Finset.sum_insert ha]
  have hsup : (⨆ a, E.space a) = ⨆ a ∈ s, E.space a := by
    refine le_antisymm (iSup_le fun a => ?_) (iSup₂_le fun a _ => le_iSup E.space a)
    by_cases ha : E.space a = ⊥
    · rw [ha]; exact bot_le
    · exact le_iSup₂ (f := fun a (_ : a ∈ s) => E.space a) a ((Set.Finite.mem_toFinset _).2 ha)
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun a ha => ?_]
  · show Module.finrank ℂ ↥(⨆ a, E.space a) = _
    rw [hsup, key]
  refine Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 fun h => ha ?_)
  show Module.finrank ℂ ↥(E.space a) = 0
  rw [h, finrank_bot]

/-- A configuration is in `ku[m]` exactly when the dimensions of its subspaces add up to at most
`m`. -/
theorem mem_iff (m n : ℕ) (E : Level n) :
    E ∈ kuRankFiltration.level m n ↔ ∑ᶠ a, Module.finrank ℂ (E.space a) ≤ m := by
  rw [← totalDim_eq_finsum]
  rfl

/-- The lines of the first `m + 1` powers of a variable, at distinct labels. -/
def powerLines (n m : ℕ) : Level (n + 1) :=
  labelledLines (r := m + 1) (fun a => varPow 0 a.1)
    (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)]) fun a _ => (a.1 : ℝ)

/-- These lines have total dimension `m + 1`. -/
theorem totalDim_powerLines (n m : ℕ) : totalDim (powerLines n m) = m + 1 :=
  finrank_labelledLines _ _ (fun a => varPow_ne_zero 0 a.1) _

/-- The sequence increases strictly at every positive level. -/
theorem strict (n m : ℕ) : powerLines n m ∈ kuRankFiltration.level (m + 1) (n + 1) ∧
    powerLines n m ∉ kuRankFiltration.level m (n + 1) := by
  constructor
  · exact (totalDim_powerLines n m).le
  · intro h
    have h' : totalDim (powerLines n m) ≤ m := h
    rw [totalDim_powerLines] at h'
    omega

/-- Three orthogonal lines are not in `ku[2]`. -/
theorem three_not_mem_two :
    labelledLines (n := 1) (r := 3) (fun a => varPow 0 a.1)
      (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)])
      (fun a _ => (a.1 : ℝ)) ∉ kuRankFiltration.level 2 1 := (strict 0 2).2

/-- Two orthogonal lines are not in `ku[1]`. -/
theorem two_not_mem_one :
    labelledLines (n := 1) (r := 2) (fun a => varPow 0 a.1)
      (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)])
      (fun a _ => (a.1 : ℝ)) ∉ kuRankFiltration.level 1 1 := (strict 0 1).2

/-- The steps are nested and their union is everything. -/
theorem union_eq_univ (n : ℕ) :
    (∀ m, kuRankFiltration.level m n ⊆ kuRankFiltration.level (m + 1) n) ∧
      (⋃ m, kuRankFiltration.level m n) = Set.univ :=
  ⟨fun m => kuRankFiltration.monotone n (Nat.le_succ m),
    Set.eq_univ_of_forall fun E => Set.mem_iUnion.2 (kuRankFiltration.exhaustive n E)⟩

/-- The zeroth step has only the basepoint. -/
theorem eq_base_of_mem_zero (n : ℕ) (E : Level n) (h : E ∈ kuRankFiltration.level 0 n) :
    E = levelBase n := by
  have := E.finiteDimensional_iSup
  have h0 : (⨆ a, E.space a) = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
  refine level_ext fun w => ?_
  have := (le_iSup E.space (w : OnePoint (Fin n → ℝ))).trans h0.le
  rw [le_bot_iff] at this
  rw [this]
  rfl

/-- A point of `ku[1]` is concentrated at one label and is there a line. -/
theorem rank_one_point (n : ℕ) (E : Level n) (h : E ∈ kuRankFiltration.level 1 n)
    {a : OnePoint (Fin n → ℝ)} (ha : E.space a ≠ ⊥) :
    Module.finrank ℂ (E.space a) = 1 ∧ ∀ b, b ≠ a → E.space b = ⊥ := by
  classical
  have hfd := fun b => Config.finiteDimensional_space E b
  have hsum := (mem_iff 1 n E).1 h
  have hfin : (Function.support fun b => Module.finrank ℂ (E.space b)).Finite :=
    (Config.finite_support E).subset fun b hb hz => hb (by
      show Module.finrank ℂ ↥(E.space b) = 0
      rw [hz, finrank_bot])
  have hpos : 1 ≤ Module.finrank ℂ (E.space a) :=
    Nat.one_le_iff_ne_zero.2 fun h0 => ha (Submodule.finrank_eq_zero.1 h0)
  refine ⟨le_antisymm ((single_le_finsum a hfin fun _ => Nat.zero_le _).trans hsum) hpos,
    fun b hb => Submodule.finrank_eq_zero.1 ?_⟩
  rw [finsum_eq_sum _ hfin] at hsum
  by_contra hne
  have h2 := Finset.sum_le_sum_of_subset (f := fun b => Module.finrank ℂ (E.space b))
    (show {a, b} ⊆ hfin.toFinset by
      intro c hc
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Nat.one_le_iff_ne_zero.1 hpos
      · rw [Finset.mem_singleton] at hc; subst hc; exact hne)
  rw [Finset.sum_pair (Ne.symm hb)] at h2
  omega

/-- Two lines times two lines has total dimension four: the product of a point of `ku[2]` with a
point of `ku[2]` lies in `ku[4]` and not in `ku[3]`. -/
theorem pairing_exact :
    ∃ x : (kuRankFiltration.stage 2).X 1,
      ((kuRankPairings.1 2 2).map 1 1 2 rfl x x).1 ∈ kuRankFiltration.level 4 2 ∧
      ((kuRankPairings.1 2 2).map 1 1 2 rfl x x).1 ∉ kuRankFiltration.level 3 2 := by
  set E : Level 1 := labelledLines (r := 2) (fun a => varPow 0 a.1)
    (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)]) fun _ => 0
  have hE : totalDim E ≤ 2 :=
    (finrank_labelledLines _ _ (fun a => varPow_ne_zero 0 a.1) _).le
  refine ⟨⟨E, hE⟩, μ_mem_kuRankFiltration 2 2 1 1 2 rfl E E hE hE, fun h => ?_⟩
  have h3 : totalDim (levelMul (rfl : 1 + 1 = 2) E E) ≤ 3 := h
  set z : Fin 2 × Fin 2 → Fock 2 := fun q =>
    Fock.mulMap (rfl : 1 + 1 = 2) (varPow 0 q.1.1) (varPow 0 q.2.1)
  have horth : ∀ q q', q ≠ q' → ⟪z q, z q'⟫_ℂ = 0 := fun q q' hq => by
    rw [Fock.inner_mulMap, inner_varPow, inner_varPow]
    by_cases h1 : q.1.1 = q'.1.1
    · rw [if_neg fun h2 => hq (Prod.ext (Fin.ext h1) (Fin.ext h2)), mul_zero]
    · rw [if_neg h1, zero_mul]
  have hne : ∀ q, z q ≠ 0 := fun q hq => by
    have := Fock.inner_mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) q.1.1) (varPow 0 q.1.1)
      (varPow (0 : Fin 1) q.2.1) (varPow 0 q.2.1)
    change ⟪z q, z q⟫_ℂ = _ at this
    rw [hq, inner_zero_left, inner_varPow, inner_varPow, if_pos rfl, if_pos rfl] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) this.symm
  have hmem : ∀ a : Fin 2, varPow 0 a.1 ∈ E.space ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) :=
    fun a => by
      rw [space_labelledLines]
      exact le_iSup₂ (f := fun (b : Fin 2) (_ : (0 : Fin 1 → ℝ) = 0) => ℂ ∙ varPow (0 : Fin 1) b.1)
        a rfl (Submodule.mem_span_singleton_self _)
  have hle : Submodule.span ℂ (Set.range z) ≤
      ⨆ w, (levelMul (rfl : 1 + 1 = 2) E E).space w := Submodule.span_le.2 <| by
    rintro _ ⟨q, rfl⟩
    refine Submodule.mem_iSup_of_mem ((0 : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) ?_
    rw [space_levelMul]
    exact mulMap_mem_subspaceProduct _ (hmem q.1) (hmem q.2)
  have := (levelMul (rfl : 1 + 1 = 2) E E).finiteDimensional_iSup
  have h4 := (Submodule.finrank_mono hle).trans h3
  rw [finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth)] at h4
  simp at h4

/-- `ku[1]` has the first step of the filtration as its underlying spectrum. -/
theorem rankOne_toSpectrum : kuRankOne.toSpectrum = kuRankFiltration.stage 1 := rfl

/-- The product of `ku[1]` is the pairing. -/
theorem rankOne_μ (n m k : ℕ) (h : n + m = k) (x y) :
    (kuRankOne.obj.μ n m k h x y).1 = ((kuRankPairings.1 1 1).map n m k h x y).1 := rfl

/-- The unit of `ku[1]` is not its basepoint. -/
theorem rankOne_ι_ne_base : kuRankOne.obj.ι ≠ kuRankOne.obj.base 0 := fun h => by
  have h0 : (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = levelBase 0 :=
    congrArg Subtype.val h
  have h' := congrArg (fun E : Level 0 => E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) h0
  simp only [space_unitPoint, if_pos] at h'
  change (ℂ ∙ (1 : Fock 0)) = ⊥ at h'
  rw [Submodule.span_singleton_eq_bot] at h'
  exact one_ne_zero (α := MvPolynomial (Fin 0) ℂ) h'

/-- The inclusion of `ku[1]` into `ku` is the inclusion of the first step, and is not onto. -/
theorem inclusion_spec (n : ℕ) : Function.Injective (kuRankOneInclusion.hom.f n) ∧
    (∀ x, kuRankOneInclusion.hom.f n x = x.1) ∧
      powerLines 0 1 ∉ Set.range (kuRankOneInclusion.hom.f 1) := by
  refine ⟨Subtype.val_injective, fun _ => rfl, ?_⟩
  rintro ⟨x, hx⟩
  exact (strict 0 1).2 (hx ▸ x.2)

/-- The action of `ku[1]` on itself is its product. -/
theorem module_one (n m k : ℕ) (h : n + m = k) (x y) :
    ((kuRankModule 1).1.map n m k h x y).1 = (kuRankOne.obj.μ n m k h x y).1 := rfl

/-- The dimension is multiplicative: a product lies in `ku[m]` exactly when the product of the
two dimension sums is at most `m`. -/
theorem μ_mem_iff (m n p k : ℕ) (h : n + p = k) (E : Level n) (F : Level p) :
    ku.obj.μ n p k h E F ∈ kuRankFiltration.level m k ↔
      (∑ᶠ a, Module.finrank ℂ (E.space a)) * (∑ᶠ b, Module.finrank ℂ (F.space b)) ≤ m := by
  rw [← totalDim_eq_finsum, ← totalDim_eq_finsum]
  exact FoundationalLemmas.GlobalKTheory.μ_mem_level_iff m h E F

/-- A suspension by a finite point lies in `ku[m]` exactly when the point does. -/
theorem σ_mem_iff (m n p k : ℕ) (h : n + p = k) (E : Level n) (v : Fin p → ℝ) :
    ku.obj.σ n p k h E (v : OnePoint (Fin p → ℝ)) ∈ kuRankFiltration.level m k ↔
      E ∈ kuRankFiltration.level m n :=
  FoundationalLemmas.GlobalKTheory.σ_mem_level_iff m h E v

/-- Away from the basepoint a point of `ku[1]` is a line with a finite label, and both are
determined by the point. -/
theorem rank_one_classification (n : ℕ) :
    (∀ E : Level n, E ∈ kuRankFiltration.level 1 n ↔ E = levelBase n ∨
      ∃ (f : Fock n) (v : Fin n → ℝ), f ≠ 0 ∧
        E = FoundationalLemmas.GlobalKTheory.linePoint f v) ∧
    (∀ (f g : Fock n) (v w : Fin n → ℝ), f ≠ 0 →
      (FoundationalLemmas.GlobalKTheory.linePoint f v =
        FoundationalLemmas.GlobalKTheory.linePoint g w ↔ v = w ∧ (ℂ ∙ f) = ℂ ∙ g)) :=
  ⟨fun E => FoundationalLemmas.GlobalKTheory.mem_level_one_iff E,
    fun _ _ v w hf => FoundationalLemmas.GlobalKTheory.linePoint_eq_iff hf v w⟩

/-- The product of `ku[1]` multiplies the lines and concatenates the labels. -/
theorem rankOne_μ_lines {n p k : ℕ} (h : n + p = k) (f : Fock n) (g : Fock p) (v : Fin n → ℝ)
    (w : Fin p → ℝ) :
    (kuRankOne.obj.μ n p k h ⟨_, FoundationalLemmas.GlobalKTheory.linePoint_mem_level_one f v⟩
        ⟨_, FoundationalLemmas.GlobalKTheory.linePoint_mem_level_one g w⟩).1 =
      FoundationalLemmas.GlobalKTheory.linePoint (Fock.mulMap h f g)
        (Fin.append v w ∘ Fin.cast h.symm) :=
  FoundationalLemmas.GlobalKTheory.μ_linePoint h f g v w

/-- Each step is a closed part of its level. -/
theorem isClosed_level (m n : ℕ) : IsClosed (X := Level n) (kuRankFiltration.level m n) :=
  FoundationalLemmas.GlobalKTheory.isClosed_kuRankFiltration_level m n

/-- The points of `ku` that come from `ku[1]` are those of rank at most one, all of them. -/
theorem range_rankOneInclusion (n : ℕ) :
    Set.range (kuRankOneInclusion.hom.f n) = kuRankFiltration.level 1 n :=
  Subtype.range_coe

/-- At level zero there is only the line of `1`, so the first step is already everything. -/
theorem level_zero_full (m : ℕ) (E : Level 0) : E ∈ kuRankFiltration.level (m + 1) 0 := by
  refine le_trans ((Submodule.finrank_mono (t := ℂ ∙ (1 : Fock 0)) fun f _ => ?_).trans
    (finrank_span_singleton (fun h => one_ne_zero (α := MvPolynomial (Fin 0) ℂ) h)).le)
    (Nat.le_add_left 1 m)
  refine Submodule.mem_span_singleton.2 ⟨coeff 0 (Fock.poly f), ?_⟩
  show coeff 0 (Fock.poly f) • (1 : MvPolynomial (Fin 0) ℂ) = Fock.poly f
  rw [smul_eq_C_mul, mul_one]
  exact (eq_C_of_isEmpty _).symm

/-- The pairings commute up to the exchange of the two blocks of coordinates. -/
theorem pairings_comm (a b n p k : ℕ) (h : n + p = k) (h' : p + n = k) (x y) :
    ((kuRankPairings.1 a b).map n p k h x y).1 =
      ku.obj.act k (OrthogonalSpectrum.blockSwap n p k h)
        ((kuRankPairings.1 b a).map p n k h' y x).1 :=
  ku.property n p k h h' x.1 y.1

/-- The actions of `ku[1]` on the steps commute with the inclusions of steps. -/
theorem module_step {m m' : ℕ} (hm : m ≤ m') (n p k : ℕ) (h : n + p = k) (r x) :
    (kuRankFiltration.step hm).f k ((kuRankModule m).1.map n p k h r x) =
      (kuRankModule m').1.map n p k h r ((kuRankFiltration.step hm).f p x) :=
  rfl

/-- An orthogonal matrix keeps the rank, and moves the line and the label of a point of rank one,
which is not the basepoint. -/
theorem act_rank_one {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) {f : Fock n}
    (hf : f ≠ 0) (v : Fin n → ℝ) :
    totalDim (levelAct A E) = totalDim E ∧
      FoundationalLemmas.GlobalKTheory.linePoint f v ≠ levelBase n ∧
      ku.obj.act n A (FoundationalLemmas.GlobalKTheory.linePoint f v) =
        FoundationalLemmas.GlobalKTheory.linePoint (Fock.act A.1 f) (A.1 *ᵥ v) :=
  ⟨FoundationalLemmas.GlobalKTheory.totalDim_levelAct A E,
    FoundationalLemmas.GlobalKTheory.linePoint_ne_levelBase hf v,
    FoundationalLemmas.GlobalKTheory.act_linePoint A f v⟩

/-- For all `a` and `b` the product of `a + 1` lines with `b + 1` lines has rank
`(a + 1) * (b + 1)` exactly. -/
theorem pairing_powerLines (a b c : ℕ) :
    ((kuRankPairings.1 (a + 1) (b + 1)).map 1 1 2 rfl ⟨powerLines 0 a, (strict 0 a).1⟩
        ⟨powerLines 0 b, (strict 0 b).1⟩).1 ∈ kuRankFiltration.level c 2 ↔
      (a + 1) * (b + 1) ≤ c := by
  have h := FoundationalLemmas.GlobalKTheory.μ_mem_level_iff c (rfl : 1 + 1 = 2) (powerLines 0 a)
    (powerLines 0 b)
  rw [totalDim_powerLines, totalDim_powerLines] at h
  exact h

/-- The inclusion keeps a line of rank one: its generator, whatever its complex coefficients,
still lies at its label. -/
theorem inclusion_line_mem {n : ℕ} (f : Fock n) (v : Fin n → ℝ)
    (h : labelledLines (r := 1) (fun _ => f) (fun a b h => absurd (Subsingleton.elim a b) h)
      (fun _ => v) ∈ kuRankFiltration.level 1 n) :
    f ∈ (kuRankOneInclusion.hom.f n ⟨_, h⟩).space (v : OnePoint (Fin n → ℝ)) :=
  show f ∈ (labelledLines _ _ _).space _ by
    rw [space_labelledLines]
    exact le_iSup₂ (f := fun (_ : Fin 1) (_ : v = v) => ℂ ∙ f) 0 rfl
      (Submodule.mem_span_singleton_self _)

/-- At every step the action of `ku[1]` is the pairing of the first step with that step. -/
theorem module_eq_pairing (m n p k : ℕ) (h : n + p = k) (r x) :
    ((kuRankModule m).1.map n p k h r x).1 = ((kuRankPairings.1 1 m).map n p k h r x).1 :=
  rfl

/-- The pairings commute with the inclusions of steps in both variables. -/
theorem pairings_step {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (n p k : ℕ) (h : n + p = k)
    (x y) :
    ((kuRankPairings.1 a' b').map n p k h ((kuRankFiltration.step ha).f n x)
        ((kuRankFiltration.step hb).f p y)).1 = ((kuRankPairings.1 a b).map n p k h x y).1 :=
  rfl

/-- An orthogonal matrix carries each step exactly onto itself. -/
theorem act_mem_iff (m n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) :
    ku.obj.act n A E ∈ kuRankFiltration.level m n ↔ E ∈ kuRankFiltration.level m n := by
  show totalDim (levelAct A E) ≤ m ↔ totalDim E ≤ m
  rw [FoundationalLemmas.GlobalKTheory.totalDim_levelAct]

end GlobalKTheoryRankFiltrationSanity

end
