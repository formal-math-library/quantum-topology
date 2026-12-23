/-
Tests for the colour of a level and for invariance under slides.
-/
import Canon.Export.Invariant.AlcoveColour
import Canon.RootSystem.QuantumDimension.Sanity
import Canon.RootSystem.LevelWeights.Sanity
import Canon.Kirby.HandleSlide.Sanity
import Canon.Lemmas.Export.Invariant.PowerSubstitution
import Canon.Lemmas.QuantumInvariant.ColouredValue
import Canon.Lemmas.QuantumInvariant.TrivialColourStrong
import Canon.Lemmas.RootSystem.LevelWeightsRankOne

/-!
# Tests for `Export.alcoveColour` and `Export.IsSlideColour`

* in type `A₁` the colour of level `k` has the coefficient `1` at `0`, `v + v⁻¹` at `1` for
  `k ≥ 1`, and `0` at `k + 1` and at negative weights; in type `B₂` the coefficients of the spin
  and the vector module, with `v = X²`;
* for every simple Lie algebra the coefficient at `0` is `1`, the support is the set of the
  weights of level at most `k`, and the coefficient of `V_μ` is the trace of `K_{-2ρ}` on `V_μ`;
* colours that allow slides are closed under linear combinations;
* at `ζ = 1`, the classical limit, every Laurent polynomial colour allows slides, in particular the
  colour of every level;
* at `ζ = -1` a colour `∑ a_n V_n` of `sl₂` allows slides exactly when the alternating sum
  `∑ (-1) ^ n (n + 1) a_n` vanishes: `2 V_0 + V_1` does, and the colour of no level does;
* the trivial colour allows no slides at some root of unity;
* a colour that allows slides satisfies the strong clause of `WRT.Lie.IsStrongKirbyColor`.
-/

open scoped Manifold ContDiff

namespace Export.AlcoveColourSanity

open QuantumGroup QuantumInvariant WRT.Lie CartanDatum CartanDatum.QuantumDimensionSanity

noncomputable section

/-- Property. Writing `v` as `X ^ D` is a homomorphism from the rational functions of `v` to those
of `X`, and it carries the quantum dimensions to the coefficients of the colour. -/
theorem exists_ringHom_alcoveColour {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) :
    ∃ φ : RatFunc ℚ →+* RatFunc ℂ, φ RatFunc.X = RatFunc.X ^ C.index ∧
      ∀ k, ∀ μ ∈ C.levelWeights k, alcoveColour C k μ = φ (C.quantumDimension μ) := by
  obtain ⟨φ, hφ, h⟩ := exists_ringHom_eval_ratParam (C.index_pos hC)
  exact ⟨φ, hφ, fun k μ hμ => by rw [alcoveColour, if_pos hμ, h]⟩

/-- Value. The weight `0` has the coefficient `1` at every level of type `A₁`. -/
theorem alcoveColour_zero : ∀ k : ℕ, alcoveColour (typeA 1) k 0 = 1 := by
  intro k
  unfold alcoveColour
  rw [if_pos ((typeA1_mem_levelWeights_iff (K := k) (x := 0)).2 ⟨le_rfl, by simp⟩),
    quantumDimension_zero isSimple_typeA1]
  exact RatFunc.eval_one _ _

/-- Value. The weight `1` of type `A₁` has the coefficient `v + v⁻¹ = X ^ 2 + X ^ (-2)` at every
level `k ≥ 1`. -/
theorem alcoveColour_one : ∀ k : ℕ, 1 ≤ k → alcoveColour (typeA 1) k ![1] =
    (RatFunc.X : RatFunc ℂ) ^ (2 : ℤ) + (RatFunc.X : RatFunc ℂ) ^ (-2 : ℤ) := by
  intro k hk
  obtain ⟨φ, hφ, h⟩ := exists_ringHom_alcoveColour isSimple_typeA1.1
  rw [h k _ (typeA1_mem_levelWeights_iff.2 ⟨by norm_num, by simp; omega⟩),
    quantumDimension_typeA1_one, map_add, map_inv₀, hφ, index_typeA_one, zpow_neg]

/-- Value. In type `B₂`, where `D = 2` and the dual Coxeter number is `3`, the spin module has the
coefficient `v⁴ + v² + v⁻² + v⁻⁴` and the vector module `v⁶ + v² + 1 + v⁻² + v⁻⁶`, with `v = X²`, at
every level `k ≥ 1`. -/
theorem alcoveColour_typeB2 : ∀ k : ℕ, 1 ≤ k →
    alcoveColour typeB2 k ![1, 0] =
      (RatFunc.X : RatFunc ℂ) ^ 8 + RatFunc.X ^ 4 + (RatFunc.X ^ 4)⁻¹ + (RatFunc.X ^ 8)⁻¹ ∧
    alcoveColour typeB2 k ![0, 1] =
      (RatFunc.X : RatFunc ℂ) ^ 12 + RatFunc.X ^ 4 + 1 + (RatFunc.X ^ 4)⁻¹ +
        (RatFunc.X ^ 12)⁻¹ := by
  intro k hk
  obtain ⟨φ, hφ, h⟩ := exists_ringHom_alcoveColour isSimple_typeB2.1
  rw [show typeB2.index = 2 by decide, zpow_ofNat] at hφ
  rw [h k _ ((LevelWeightsSanity.mem_levelWeights_typeB2 _ _).2 (by simp; omega)),
    h k _ ((LevelWeightsSanity.mem_levelWeights_typeB2 _ _).2 (by simp; omega)),
    quantumDimension_typeB2_spin, quantumDimension_typeB2_vector]
  constructor <;> simp only [map_add, map_inv₀, map_pow, map_one, hφ, ← pow_mul]

/-- Value. The weights `k + 1` and `-1` of type `A₁` have the coefficient `0` at level `k`. -/
theorem alcoveColour_outside : ∀ k : ℕ,
    alcoveColour (typeA 1) k (fun _ => (k : ℤ) + 1) = 0 ∧
      alcoveColour (typeA 1) k (fun _ => -1) = 0 := by
  intro k
  constructor <;> unfold alcoveColour <;> rw [if_neg] <;> intro h
  · have := ((typeA1_mem_levelWeights_iff).1 h).2
    simp at this
  · have := ((typeA1_mem_levelWeights_iff).1 h).1
    simp at this

/-- Property. For every simple Lie algebra and every level the trivial module has the coefficient
`1`. -/
theorem alcoveColour_zero_of_isSimple {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (k : ℕ) : alcoveColour C k 0 = 1 := by
  unfold alcoveColour
  rw [if_pos (LevelWeightsSanity.zero_mem_levelWeights C hC.1 hC.2.1 k), quantumDimension_zero hC]
  exact RatFunc.eval_one _ _

/-- Property. For every simple Lie algebra the colour of level `k` has exactly the weights of level
at most `k` as its support, so it is a finite sum: reading the quantum dimensions as rational
functions of `X ^ D` loses none of them. -/
theorem support_alcoveColour {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (k : ℕ) : Function.support (alcoveColour C k) = C.levelWeights k := by
  ext μ
  rw [Function.mem_support]
  by_cases hμ : μ ∈ C.levelWeights k
  · obtain ⟨φ, -, h⟩ := exists_ringHom_alcoveColour hC.1
    rw [h k μ hμ]
    exact iff_of_true ((map_ne_zero φ).2 (quantumDimension_ne_zero hC hμ.2.2.1)) hμ
  · rw [alcoveColour, if_neg hμ]
    exact iff_of_false (fun h => h rfl) hμ

/-- Link. The coefficient of `V_μ` is the trace of `K_{-2ρ}` on `V_μ`, its quantum dimension in the
theory of the link invariant, computed in any sum of highest weight modules that contains `V_μ`. -/
theorem alcoveColour_eq_quantumDim {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col) {k : ℕ}
    {μ : I → ℤ} (hμ : μ ∈ C.levelWeights k) (hcol : μ ∈ Set.range col) :
    alcoveColour C k μ = IsStrongKirbyLevel.quantumDim C ratParam ρ col μ := by
  obtain ⟨φ, hφ, h⟩ := exists_ringHom_alcoveColour hC.1
  rw [h k μ hμ,
    quantumDim_eq_map_quantumDimension C ratParam ρ hC not_isOfFinOrder_ratFuncX hρ hcol]
  rw [hφ, Units.val_zpow_eq_zpow_val]
  rfl

/-- Property. The coefficients of the colour are Laurent polynomials in `X`. -/
theorem alcoveColour_mem_laurentRing {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (k : ℕ) (μ : I → ℤ) : alcoveColour C k μ ∈ laurentRing ℂ := by
  by_cases hμ : μ ∈ C.levelWeights k
  · obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C ratParam hC.1
      (pow_index_pow_ne_one C ratParam hC.1 (not_isOfFinOrder_ratFuncX (F := ℂ))) hμ.2.2.1
    rw [alcoveColour_eq_quantumDim hC hρ hμ ⟨⟨0, hN⟩, rfl⟩]
    exact sum_K_neg_twoRho_mem_laurentRing hC.1 hρ μ
  · rw [alcoveColour, if_neg hμ]
    exact Subring.zero_mem _

/-! ### Slides -/

/-- The coefficients `0` and `1` of a single module are Laurent polynomials. -/
theorem single_mem_laurentRing {I : Type} [DecidableEq I] [Fintype I] (ν μ : I → ℤ) :
    (Pi.single ν 1 : (I → ℤ) → RatFunc ℂ) μ ∈ laurentRing ℂ := by
  rw [Pi.single_apply]
  split_ifs
  exacts [Subring.one_mem _, Subring.zero_mem _]

/-- Link. A colour that allows slides satisfies the strong clause of a strong Kirby colour, in
which the other components carry weights of the root lattice. -/
theorem strong_clause_of_isSlideColour {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {ζ : ℂ} {Ω : (I → ℤ) → RatFunc ℂ} (h : IsSlideColour C ζ Ω) {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hΩ : Function.support Ω ⊆ Set.range col)
    {n n' m m' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e') (f : Fin m ≃ Fin m')
    (i j : Fin m) (β : Fin m → I → ℤ) (hs : Kirby.IsHandleSlideAt f i j L L')
    (hc : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (hβ : ∀ a, a ≠ j → C.toWeight (β a) ∈ Set.range col) :
    colouredValue C ζ ρ col w₀ w e
        (fun a => if a = j then Ω else Pi.single (C.toWeight (β a)) 1) =
      colouredValue C ζ ρ col w₀ w' e'
        (fun b => if f.symm b = j then Ω else Pi.single (C.toWeight (β (f.symm b))) 1) :=
  h N ρ col w₀ hρ hw₀ hΩ n n' m m' w w' L L' e e' hw hw' f i j (fun a => C.toWeight (β a))
    hs hc hβ

/-- Property. Colours that allow slides are closed under linear combinations, here of colours with
finitely many modules and Laurent polynomials as coefficients. -/
theorem isSlideColour_smul_add {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}
    (hζ : ζ ≠ 0) {x y : (I → ℤ) → RatFunc ℂ} (hx : IsSlideColour C ζ x) (hy : IsSlideColour C ζ y)
    (hxL : ∀ μ, x μ ∈ laurentRing ℂ) (hyL : ∀ μ, y μ ∈ laurentRing ℂ)
    (hfin : (Function.support x ∪ Function.support y).Finite)
    (hdom : ∀ μ ∈ Function.support x ∪ Function.support y, C.IsDominant μ) {t : RatFunc ℂ}
    (ht : t ∈ laurentRing ℂ) : IsSlideColour C ζ (t • x + y) := by
  classical
  intro N ρ col w₀ hρ hw₀ hsupp n n' m m' w w' L L' e e' hw hw' f i j κ hs hc hκ
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hq := pow_index_pow_ne_one C ratParam hC (not_isOfFinOrder_ratFuncX (F := ℂ))
  obtain ⟨N', ρ', col', hρ', hcol'⟩ := exists_isHighestWeightSum C ratParam hC hq
    (hfin.toFinset ∪ Finset.univ.image col) fun μ hμ => by
      rcases Finset.mem_union.1 hμ with h | h
      · exact hdom μ (hfin.mem_toFinset.1 h)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
        exact hρ.nonneg hq a
  have hsub : Set.range col ⊆ Set.range col' := by
    rintro _ ⟨a, rfl⟩
    exact (hcol' _).1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hxs : Function.support x ⊆ Set.range col' := fun μ hμ =>
    (hcol' μ).1 (Finset.mem_union_left _ (hfin.mem_toFinset.2 (Or.inl hμ)))
  have hys : Function.support y ⊆ Set.range col' := fun μ hμ =>
    (hcol' μ).1 (Finset.mem_union_left _ (hfin.mem_toFinset.2 (Or.inr hμ)))
  have hS : ∀ {m : ℕ} (j : Fin m) (κ : Fin m → I → ℤ), (∀ a, a ≠ j → κ a ∈ Set.range col) →
      ∀ a, Function.support (if a = j then t • x + y else Pi.single (κ a) 1) ⊆
        Set.range col ∩ Set.range col' := by
    intro m j κ hκ a
    split_ifs with h
    · exact fun μ hμ => ⟨hsupp hμ, hsub (hsupp hμ)⟩
    · exact Pi.support_single_subset.trans
        (Set.singleton_subset_iff.2 ⟨hκ a h, hsub (hκ a h)⟩)
  have hf : ∀ z : (I → ℤ) → RatFunc ℂ,
      (fun b => if f.symm b = j then z else Pi.single (κ (f.symm b)) 1) =
        fun b => if b = f j then z else Pi.single (κ (f.symm b)) 1 :=
    fun z => funext fun b => if_congr (Equiv.symm_apply_eq f) rfl rfl
  rw [colouredValue_eq_of_isHighestWeightSum hρ hρ' hw₀ _ (hS j κ hκ), hf,
    colouredValue_eq_of_isHighestWeightSum hρ hρ' hw₀ _ (hS (f j) (fun b => κ (f.symm b))
      fun b hb => hκ _ fun h => hb ((Equiv.symm_apply_eq f).1 h)),
    colouredValue_smul_add hζ hρ' hw₀ hw.bijective.1 j (fun _ => single_mem_laurentRing _)
      hxL hyL ht,
    colouredValue_smul_add hζ hρ' hw₀ hw'.bijective.1 (f j) (fun _ => single_mem_laurentRing _)
      hxL hyL ht,
    ← hf, ← hf,
    hx N' ρ' col' w₀ hρ' hw₀ hxs n n' m m' w w' L L' e e' hw hw' f i j κ hs hc
      fun a ha => hsub (hκ a ha),
    hy N' ρ' col' w₀ hρ' hw₀ hys n n' m m' w w' L L' e e' hw hw' f i j κ hs hc
      fun a ha => hsub (hκ a ha)]

/-- Example. In the classical limit `ζ = 1`, where the invariant of a link is the product over its
components of the dimensions of the colours, every colour with Laurent polynomial coefficients
allows slides. -/
theorem isSlideColour_one {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {Ω : (I → ℤ) → RatFunc ℂ} (hΩ : ∀ μ, Ω μ ∈ laurentRing ℂ) : IsSlideColour C 1 Ω := by
  classical
  intro N ρ col w₀ hρ hw₀ _ n n' m m' w w' L L' e e' hw hw' f i j κ _ _ _
  have hκ : ∀ (a : Fin m) μ, (if a = j then Ω else Pi.single (κ a) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs
    · exact hΩ μ
    · rw [Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  have key : ∀ {n m : ℕ} (w : List (Fin (n - 1) × Bool))
      {e : Fin m → ReshetikhinTuraev.Component w}, Function.Bijective e →
      ∀ κ : Fin m → (I → ℤ) → RatFunc ℂ, (∀ a μ, κ a μ ∈ laurentRing ℂ) →
        colouredValue C 1 ρ col w₀ w e κ =
          ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (κ a (col b)) := by
    intro n m w e he κ hκ
    have h := eval_one_braidValue (F := ℂ) hρ hw₀ w (fun k μ => ∑ a, if e a = k then κ a μ else 0)
      fun k μ => Subring.sum_mem _ fun a _ => by
        split_ifs
        · exact hκ a μ
        · exact Subring.zero_mem _
    refine h.trans (Fintype.prod_bijective e he _ _ fun a => ?_).symm
    refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
    rw [Fintype.sum_eq_single a (fun c hc => if_neg fun h => hc (he.1 h)), if_pos rfl]
  rw [key w hw.bijective _ hκ, key w' hw'.bijective _ fun b μ => hκ (f.symm b) μ]
  exact Fintype.prod_equiv f _ _ fun a => by rw [f.symm_apply_apply]

/-- Example. In the classical limit the colour of every level allows slides. -/
theorem isSlideColour_one_alcoveColour {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) (k : ℕ) : IsSlideColour C 1 (alcoveColour C k) :=
  isSlideColour_one C (alcoveColour_mem_laurentRing hC k)

/-- Value. At `ζ = -1`, where `v = 1` and a component of framing `f` coloured by `V_n` contributes
`(-1) ^ (n f) (n + 1)` to the invariant, a colour `Ω = ∑ a_n V_n` of `sl₂` allows slides exactly
when `∑ (-1) ^ n (n + 1) a_n` is zero: a slide over a component of odd framing changes the framing
of the other component by an odd number. -/
theorem isSlideColour_neg_one_iff {Ω : (Fin 1 → ℤ) → RatFunc ℂ} (hL : ∀ μ, Ω μ ∈ laurentRing ℂ)
    (hfin : (Function.support Ω).Finite) (hdom : ∀ μ ∈ Function.support Ω, 0 ≤ μ 0) :
    IsSlideColour (typeA 1) (-1) Ω ↔
      ∑ᶠ n : ℕ, (-1) ^ n * (n + 1) * RatFunc.eval (RingHom.id ℂ) (-1) (Ω fun _ => n) = 0 := by
  classical
  have hodd : ∀ {f : ℤ}, Odd f →
      ∑ᶠ n : ℕ, (-1) ^ (n * f) * (n + 1) * RatFunc.eval (RingHom.id ℂ) (-1) (Ω fun _ => n) =
        ∑ᶠ n : ℕ, (-1) ^ n * (n + 1) * RatFunc.eval (RingHom.id ℂ) (-1) (Ω fun _ => n) :=
    fun hf => finsum_congr fun n => by
      rw [mul_comm (n : ℤ), zpow_mul, hf.neg_one_zpow, zpow_natCast]
  have hLκ : ∀ {m : ℕ} (j : Fin m) (κ : Fin m → Fin 1 → ℤ) a μ,
      (if a = j then Ω else Pi.single (κ a) 1) μ ∈ laurentRing ℂ := by
    intro m j κ a μ
    split_ifs
    exacts [hL μ, single_mem_laurentRing _ μ]
  have hsκ : ∀ {N : ℕ} {col : Fin N → Fin 1 → ℤ} {m : ℕ} (j : Fin m) (κ : Fin m → Fin 1 → ℤ),
      Function.support Ω ⊆ Set.range col → (∀ a, a ≠ j → κ a ∈ Set.range col) → ∀ a,
        Function.support (if a = j then Ω else Pi.single (κ a) 1) ⊆ Set.range col := by
    intro N col m j κ h1 h2 a
    split_ifs with h
    exacts [h1, Pi.support_single_subset.trans (Set.singleton_subset_iff.2 (h2 a h))]
  constructor
  · intro h
    have hq := pow_index_pow_ne_one (typeA 1) ratParam isSimple_typeA_one.1
      (not_isOfFinOrder_ratFuncX (F := ℂ))
    obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum (typeA 1) ratParam
      isSimple_typeA_one.1 hq (insert (fun _ => 1) hfin.toFinset) fun μ hμ i => by
        rw [Subsingleton.elim i 0]
        rcases Finset.mem_insert.1 hμ with rfl | hμ
        exacts [zero_le_one, hdom μ (hfin.mem_toFinset.1 hμ)]
    have hsupp : Function.support Ω ⊆ Set.range col := fun μ hμ =>
      (hcol μ).1 (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hμ))
    have h1 : (fun _ => 1 : Fin 1 → ℤ) ∈ Set.range col := (hcol _).1 (Finset.mem_insert_self _ _)
    obtain ⟨n, w, e, hw⟩ := Knot.IntFramedLink.exists_isFramedClosure
      (⟨Kirby.complexHopf, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    obtain ⟨n', w', e', hw'⟩ := Knot.IntFramedLink.exists_isFramedClosure
      (⟨Kirby.hopfSlide 1, ![1, 0 + 1 + 2]⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    have key := h N ρ col [0] hρ isLongestWord_typeA_one hsupp n n' 2 2 w w' _ _ e e' hw hw'
      (Equiv.refl _) 1 0 (fun _ _ => 1) (Kirby.isHandleSlideAt_hopfSlide 0 1)
      (Kirby.hopfSlide_codirected_left 1) fun _ _ => h1
    have hV : ∀ f : ℤ, ∑ᶠ n : ℕ, (-1 : ℂ) ^ (n * f) * (n + 1) * RatFunc.eval (RingHom.id ℂ) (-1)
        ((Pi.single (fun _ => 1) 1 : (Fin 1 → ℤ) → RatFunc ℂ) fun _ => n) = 2 * (-1) ^ f := by
      intro f
      rw [finsum_eq_single _ 1 fun n hn => by
        rw [Pi.single_eq_of_ne fun h => hn (by simpa using congrFun h 0), RatFunc.eval_zero,
          mul_zero]]
      norm_num
      ring
    have e2 : (fun b => if (Equiv.refl (Fin 2)).symm b = 0 then Ω
        else Pi.single ((fun _ _ => 1 : Fin 2 → Fin 1 → ℤ) ((Equiv.refl (Fin 2)).symm b)) 1) =
        fun b => if b = 0 then Ω else Pi.single ((fun _ _ => 1 : Fin 2 → Fin 1 → ℤ) b) 1 := rfl
    rw [e2, colouredValue_neg_one_of_isFramedClosure hρ isLongestWord_typeA_one hw (hLκ 0 _)
        (hsκ 0 _ hsupp fun _ _ => h1),
      colouredValue_neg_one_of_isFramedClosure hρ isLongestWord_typeA_one hw' (hLκ 0 _)
        (hsκ 0 _ hsupp fun _ _ => h1), Fin.prod_univ_two, Fin.prod_univ_two] at key
    simp only [if_pos, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, if_false] at key
    rw [hodd odd_one, hV, hV] at key
    norm_num at key
    linear_combination (1 / 4 : ℂ) * key
  · intro h0 N ρ col w₀ hρ hw₀ hsupp n n' m m' w w' L L' e e' hw hw' f i j κ hs _ hκ
    have hf : (fun b => if f.symm b = j then Ω else Pi.single (κ (f.symm b)) 1) =
        fun b => if b = f j then Ω else Pi.single (κ (f.symm b)) 1 :=
      funext fun b => if_congr (Equiv.symm_apply_eq f) rfl rfl
    rw [hf, colouredValue_neg_one_of_isFramedClosure hρ hw₀ hw (hLκ j κ) (hsκ j κ hsupp hκ),
      colouredValue_neg_one_of_isFramedClosure hρ hw₀ hw' (hLκ (f j) fun b => κ (f.symm b))
        (hsκ (f j) (fun b => κ (f.symm b)) hsupp fun b hb =>
          hκ _ fun h => hb ((Equiv.symm_apply_eq f).1 h)), ← f.prod_comp]
    obtain ⟨hij, hkeep, ε, T, b, -, -, -, -, -, -, hfi⟩ := hs
    rcases Int.even_or_odd (L.framing j) with hj | hj
    · refine Finset.prod_congr rfl fun a _ => finsum_congr fun c => ?_
      have hpar : (-1 : ℂ) ^ (c * L'.framing (f a)) = (-1) ^ (c * L.framing a) := by
        by_cases ha : a = i
        · subst ha
          rw [hfi, add_assoc, mul_add, zpow_add₀ (by norm_num),
            ((hj.add (even_two_mul _)).mul_left _).neg_one_zpow, mul_one]
        · rw [(hkeep a ha).2]
      rw [hpar, f.symm_apply_apply]
      simp only [f.injective.eq_iff]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j), Finset.prod_eq_zero (Finset.mem_univ j)]
      · rw [if_pos rfl, hodd, h0]
        rwa [(hkeep j hij.symm).2]
      · rw [if_pos rfl, hodd hj, h0]

/-- Example. The colour `2 V_0 + V_1` of `sl₂` allows slides at `ζ = -1`. -/
theorem isSlideColour_neg_one_two_add : IsSlideColour (typeA 1) (-1)
    ((2 : RatFunc ℂ) • Pi.single 0 1 + Pi.single (fun _ => 1) 1) := by
  have h01 : (fun _ => 1 : Fin 1 → ℤ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : (Fin 1 → ℤ) → RatFunc ℂ,
    Ω = (2 : RatFunc ℂ) • Pi.single 0 1 + Pi.single (fun _ => 1) 1 := ⟨_, rfl⟩
  have e0 : Ω 0 = 2 := by simp [hΩ, h01.symm]
  have e1 : Ω (fun _ => 1) = 1 := by simp [hΩ, h01]
  have hsub : Function.support Ω ⊆ {0, fun _ => 1} := fun μ hμ => by
    by_contra h
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hμ (by simp [hΩ, h.1, h.2])
  rw [← hΩ]
  refine (isSlideColour_neg_one_iff (fun μ => hΩ ▸ Subring.add_mem _ (Subring.mul_mem _
    (ofNat_mem _ 2) (single_mem_laurentRing _ _)) (single_mem_laurentRing _ _))
    ((Set.toFinite _).subset hsub) fun μ hμ => ?_).2 ?_
  · rcases hsub hμ with rfl | rfl
    exacts [le_rfl, zero_le_one]
  rw [finsum_eq_finsetSum_of_support_subset (s := {0, 1}) _ fun n hn => ?_,
    Finset.sum_pair zero_ne_one, show (fun _ => ((0 : ℕ) : ℤ) : Fin 1 → ℤ) = 0 from rfl,
    show (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) = fun _ => 1 from rfl, e0, e1, RatFunc.eval_one,
    ← map_ofNat (algebraMap (Polynomial ℂ) (RatFunc ℂ)), RatFunc.eval_algebraMap]
  · norm_num
  · rcases hsub fun h => right_ne_zero_of_mul hn (by rw [h, RatFunc.eval_zero]) with h | h
    · simpa using Or.inl (congrFun h 0)
    · simpa using Or.inr (congrFun h 0)

/-- Non-example. The colour of no level of `sl₂` allows slides at `ζ = -1`, which is not the root of
any level: the alternating sum of the squares `1, 4, …, (k + 1) ^ 2` is not zero. -/
theorem not_isSlideColour_neg_one_alcoveColour (k : ℕ) :
    ¬ IsSlideColour (typeA 1) (-1) (alcoveColour (typeA 1) k) := by
  have hval : ∀ n ≤ k, RatFunc.eval (RingHom.id ℂ) (-1) (alcoveColour (typeA 1) k fun _ => n) =
      n + 1 := by
    intro n hn
    have hμ : (fun _ => n : Fin 1 → ℤ) ∈ (typeA 1).levelWeights k :=
      typeA1_mem_levelWeights_iff.2 ⟨Int.natCast_nonneg n, Int.ofNat_le.2 hn⟩
    have hs := not_isOfFinOrder_ratFuncX (F := ℂ)
    obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const (typeA 1) ratParam isSimple_typeA_one.1
      (pow_index_pow_ne_one (typeA 1) ratParam isSimple_typeA_one.1 hs) hμ.2.2.1
    rw [alcoveColour_eq_quantumDim isSimple_typeA_one hρ hμ ⟨⟨0, hN⟩, rfl⟩]
    refine (hρ.eval_neg_one_sum_K_neg_twoRho_sl2 _).trans ?_
    have := hρ.card_sl2 hs ⟨0, hN⟩
    rw [this]
    simp
  have hsum : ∀ j : ℕ, 2 * ∑ n ∈ Finset.range (j + 1), (-1 : ℂ) ^ n * (n + 1) * (n + 1) =
      (-1) ^ j * (j + 1) * (j + 2) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsupp : ∀ μ ∈ Function.support (alcoveColour (typeA 1) k), 0 ≤ μ 0 ∧ μ 0 ≤ k :=
    fun μ hμ => typeA1_mem_levelWeights_iff.1 (support_alcoveColour isSimple_typeA_one k ▸ hμ)
  have hfin : (Function.support (alcoveColour (typeA 1) k)).Finite := by
    refine ((Set.finite_Icc (0 : ℤ) k).image fun x (_ : Fin 1) => x).subset fun μ hμ =>
      ⟨μ 0, hsupp μ hμ, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
  intro h
  have key := (isSlideColour_neg_one_iff (alcoveColour_mem_laurentRing isSimple_typeA_one k) hfin
    fun μ hμ => (hsupp μ hμ).1).1 h
  rw [finsum_eq_finsetSum_of_support_subset (s := Finset.range (k + 1)) _ fun n hn => ?_,
    Finset.sum_congr rfl fun n hn => by rw [hval n (Finset.mem_range_succ_iff.1 hn)]] at key
  · have h2 := hsum k
    rw [key, mul_zero] at h2
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero k (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_add_one_ne_zero k)) ?_ h2.symm
    exact_mod_cast (Nat.succ_ne_zero (k + 1))
  · have := (hsupp _ fun h => right_ne_zero_of_mul hn (by rw [h, RatFunc.eval_zero])).2
    exact Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Int.ofNat_le.1 this))

/-- Non-example. The trivial colour `V_0` of `sl₂` allows no slides at some root of unity: sliding
one circle of the Hopf link over the other changes the framing of the first by `2`. -/
theorem exists_not_isSlideColour_single_zero :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ¬ IsSlideColour (typeA 1) ζ (Pi.single 0 1) := by
  have hslide := Kirby.isHandleSlideAt_hopfSlide 0 0
  obtain ⟨ζ, hζ, hne⟩ := exists_not_isStrongKirbyColor_single_zero hslide
    (fun s t h => Kirby.hopfSlide_codirected_left 0 s t h) Kirby.isotopic_hopfSlide_zero.symm
    (by norm_num)
  refine ⟨ζ, hζ, fun h => hne ⟨isSimple_typeA_one, hζ, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (Set.finite_singleton 0).subset Pi.support_single_subset
  · intro μ hμ i
    rw [Set.eq_of_mem_singleton (Pi.support_single_subset hμ)]
    rfl
  · intro μ
    rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro N ρ col w₀ hρ hw₀ hsupp
    have h0 : (0 : Fin 1 → ℤ) ∈ Set.range col := hsupp (by simp)
    refine ⟨?_, ?_, fun n n' m m' w w' L L' e e' hw hw' => ⟨fun _ => ?_, fun _ => ?_, ?_⟩⟩
    · rw [value_single_zero ζ hρ hw₀ h0]; exact one_ne_zero
    · rw [value_single_zero ζ hρ hw₀ h0]; exact one_ne_zero
    · rw [value_single_zero ζ hρ hw₀ h0, value_single_zero ζ hρ hw₀ h0]
    · rw [value_single_zero ζ hρ hw₀ h0, value_single_zero ζ hρ hw₀ h0]
    · exact fun f i j β hs hc hβ =>
        strong_clause_of_isSlideColour h hρ hw₀ hsupp hw hw' f i j β hs hc hβ

end

end Export.AlcoveColourSanity
