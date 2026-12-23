import Canon.AlgebraicTopology.Spectrum.LMS.Universe
import Canon.AlgebraicTopology.Spectrum.LMS.Universe.Sanity

open Module CoordinateFree CoordinateFree.GUniverse CoordinateFree.EquivariantSanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LMS.Universe

/-- The ambient space `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
abbrev SignSpace : Type := WithLp 2 (↥realInfty × ↥realInfty)

/-- The inclusion `x ↦ (x, 0)` of `ℝ^∞` as the first summand. -/
def inlFst : ↥realInfty →ₗ[ℝ] SignSpace :=
  (WithLp.linearEquiv 2 ℝ (↥realInfty × ↥realInfty)).symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ ↥realInfty ↥realInfty

theorem inlFst_fst (x : ↥realInfty) : (inlFst x).fst = x := rfl

theorem inlFst_snd (x : ↥realInfty) : (inlFst x).snd = 0 := rfl

theorem injective_inlFst : Function.Injective inlFst := fun _ _ h =>
  congrArg WithLp.fst h

/-- `ℝ^∞ ⊕ 0 ⊆ ℝ^∞ ⊕ (ℝ^∞)^σ`, fixed pointwise by `ℤˣ`, of countably infinite dimension: the
trivial summand of the complete `ℤˣ`-universe (LMS §II.1). -/
def signTrivialSummand : signRealUniverse.TrivialSummand where
  carrier := LinearMap.range inlFst
  act_eq g u hu := by
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hu
    refine dbl_ext (signAct_fst g _) ?_
    change (signAct g (inlFst x)).snd = (inlFst x).snd
    rw [signAct_snd, inlFst_snd, smul_zero]
  rank_eq := by
    rw [rank_range_of_injective inlFst injective_inlFst]
    exact isUniverse_realInfty.rank_eq_aleph0

/-- The standard basis vector `eᵢ` of `ℝ^∞`. -/
def basisVec (i : ℕ) : ↥realInfty :=
  ⟨lp.single 2 i 1, Submodule.subset_span (Set.mem_range_self i)⟩

/-- `ℝⁿ ⊆ ℝ^∞`: the span of `e₀, …, eₙ₋₁`. -/
def realN (n : ℕ) : Submodule ℝ ↥realInfty :=
  Submodule.span ℝ (basisVec '' Set.Iio n)

instance (n : ℕ) : FiniteDimensional ℝ (realN n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)

theorem monotone_realN : Monotone realN := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem realN_zero : realN 0 = ⊥ := by
  simp [realN]

theorem exists_mem_realN (x : ↥realInfty) : ∃ n, x ∈ realN n := by
  have hle : Submodule.span ℝ (((↑) : ↥realInfty → lp (fun _ : ℕ => ℝ) 2) ⁻¹'
      Set.range fun n : ℕ => lp.single 2 n (1 : ℝ)) ≤ ⨆ n, realN n := by
    refine Submodule.span_le.2 fun y hy => ?_
    obtain ⟨i, hi⟩ := hy
    have hyi : y = basisVec i := Subtype.ext hi.symm
    exact Submodule.mem_iSup_of_mem (i + 1)
      (Submodule.subset_span ⟨i, Set.mem_Iio.2 (Nat.lt_succ_self i), hyi.symm⟩)
  rw [Submodule.span_span_coe_preimage] at hle
  exact (Submodule.mem_iSup_of_directed _ monotone_realN.directed_le).1 (hle Submodule.mem_top)

/-- `Aₙ = ℝⁿ ⊕ (ℝⁿ)^σ = {u | u.fst ∈ ℝⁿ, u.snd ∈ ℝⁿ}`. -/
def signSpace (n : ℕ) : Submodule ℝ SignSpace :=
  ((realN n).prod (realN n)).comap
    (WithLp.linearEquiv 2 ℝ (↥realInfty × ↥realInfty)).toLinearMap

theorem mem_signSpace {n : ℕ} {u : SignSpace} :
    u ∈ signSpace n ↔ u.fst ∈ realN n ∧ u.snd ∈ realN n :=
  Iff.rfl

/-- The coordinates `Aₙ → ℝⁿ × ℝⁿ`, an injective linear map. -/
def signSpaceCoord (n : ℕ) : signSpace n →ₗ[ℝ] realN n × realN n where
  toFun u := (⟨u.1.fst, (mem_signSpace.1 u.2).1⟩, ⟨u.1.snd, (mem_signSpace.1 u.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (n : ℕ) : FiniteDimensional ℝ (signSpace n) :=
  Module.Finite.of_injective (signSpaceCoord n) fun _ _ h => Subtype.ext (dbl_ext
    (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))

/-- The indexing sequence `Aₙ = ℝⁿ ⊕ (ℝⁿ)^σ` of the complete `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`:
`A₀ = 0`, `Aₙ ⊆ Aₙ₊₁`, `⋃ Aₙ = U` (LMS §II.1). -/
def signIndexingSequence : signRealUniverse.IndexingSequence where
  space := signSpace
  space_mem n := ⟨inferInstance, fun g u hu => by
    refine mem_signSpace.2 ⟨?_, ?_⟩
    · change (signAct g u).fst ∈ _
      rw [signAct_fst]
      exact (mem_signSpace.1 hu).1
    · change (signAct g u).snd ∈ _
      rw [signAct_snd]
      exact Submodule.smul_mem _ _ (mem_signSpace.1 hu).2⟩
  monotone_space _ _ h _ hu :=
    mem_signSpace.2 ⟨monotone_realN h (mem_signSpace.1 hu).1,
      monotone_realN h (mem_signSpace.1 hu).2⟩
  space_zero := by
    refine eq_bot_iff.2 fun u hu => (Submodule.mem_bot ℝ).2 ?_
    rw [mem_signSpace, realN_zero, Submodule.mem_bot, Submodule.mem_bot] at hu
    exact dbl_ext hu.1 hu.2
  exists_mem u := by
    obtain ⟨a, ha⟩ := exists_mem_realN u.fst
    obtain ⟨b, hb⟩ := exists_mem_realN u.snd
    exact ⟨max a b, mem_signSpace.2 ⟨monotone_realN (le_max_left a b) ha,
      monotone_realN (le_max_right a b) hb⟩⟩

/-- The indexing set `{Aₙ | n ∈ ℕ}` of the complete `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`, the spaces
of the indexing sequence `Aₙ = ℝⁿ ⊕ (ℝⁿ)^σ` (LMS §II.1). -/
def signIndexingSet : signRealUniverse.IndexingSet where
  carrier := Set.range signSpace
  subset_indexingSet := by
    rintro _ ⟨n, rfl⟩
    exact signIndexingSequence.space_mem n
  exists_indexingSequence := ⟨signIndexingSequence, fun n => ⟨n, rfl⟩⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.LMS.Universe
