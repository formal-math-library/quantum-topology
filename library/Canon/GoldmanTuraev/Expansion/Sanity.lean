/-
Tests for expansions that carry the operations of loops to those of cyclic words.
-/
import Canon.GoldmanTuraev.Expansion
import Canon.GoldmanTuraev.Expansion.Basic.Sanity
import Canon.GoldmanTuraev.Homomorphic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.ExponentialExpansion
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.LowestCobracket
import Canon.Lemmas.GoldmanTuraev.Solutions.NonHomomorphic
import Canon.Lemmas.Supplements.GoldmanTuraev.RowOfHoles
import Canon.Lemmas.Supplements.GoldmanTuraev.TuraevOnly

/-!
# Tests for expansions that carry the operations of loops

* The operations are carried exactly if the expansion is homomorphic; they are then the necklace
  bracket and `δ^alg`.  So it is for a special expansion exactly if the bracket and the framed
  cobracket go to their associated graded operations.
* The squares of the bracket and the framed cobracket commute: on loops the bracket has the source's
  sign, minus Goldman's, and the framed cobracket the plain one.  Turaev's cobracket goes to `δ^alg`
  on the pairs of nonempty words, and the double bracket and the self-intersection map of based
  loops go to maps that induce the two operations.
* For an automorphism `F` that solves the first equation of the Kashiwara–Vergne problem, the
  expansion `F⁻¹ ∘ θ^exp` carries the operations exactly if `F` solves the second equation too, up
  to linear terms.
* A disc with two holes has an expansion that carries the operations, and a special one that does
  not; the exponential expansion does not, nor does a conjugate of a homomorphic expansion, although
  it has the same transferred operations.  On a disc with six holes some special expansion carries
  Turaev's cobracket to `δ^alg`, but not the framed one.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.CarriesOperationsSanity

open scoped TensorProduct

open _root_.GoldmanTuraev _root_.GoldmanTuraev.ExpansionSanity KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
  {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}

/-- **The source's notion.**  The operations are carried to `B` and `D` exactly if `θ` is a
homomorphic expansion, `B` is the necklace bracket and `D` is `δ^alg`. -/
theorem carriesOperations_special (hf : IsInducedMap θ f) :
    CarriesOperations γ θ f B D ↔
      IsHomomorphicExpansion γ θ ∧ B = necklaceBracket ∧ D = divCobracket := by
  constructor
  · rintro ⟨hθ, hB, hD, rfl⟩
    exact ⟨⟨hθ, f, hf, hD⟩, carriesBracket_unique hB (special_carries_necklace hθ hf), rfl⟩
  · rintro ⟨⟨hθ, f', hf', hD⟩, rfl, rfl⟩
    obtain rfl : f' = f := funext fun p => by
      obtain ⟨α, rfl⟩ := P.classOf_surjective p
      rw [hf', hf]
    exact ⟨hθ, special_carries_necklace hθ hf, hD, rfl⟩

/-- **The squares of the bracket and of the framed cobracket commute.**  For loops `x`, `y` the
bracket `B` of their images is minus the image of Goldman's bracket, and the coefficients of `D` are
those of the image of `δ⁺`. -/
theorem carriesOperations_loops (h : CarriesOperations γ θ f B D) (x y : LoopModule K P)
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    B (extendLoops f x) (extendLoops f y) = -extendLoops f (goldmanBracket K P x y) ∧
      D (extendLoops f x) cd = pairCoeff f cd (framedTuraevCobracket K P x) := by
  rw [carriesBracket_goldman h.carriesBracket, neg_neg]
  exact ⟨rfl, carriesFramed_value h.carriesFramedCobracket x cd⟩

/-- **Turaev's cobracket** is carried to `D`, and to every operation that agrees with `D` on the
pairs of nonempty words. -/
theorem carriesOperations_turaev (h : CarriesOperations γ θ f B D)
    (D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K) :
    CarriesTuraevCobracket γ θ f D' ↔
      ∀ a cd, cd.1.length ≠ 0 ∧ cd.2.length ≠ 0 → D' a cd = D a cd := by
  have hT := carriesFramed_turaev h.carriesFramedCobracket
  refine ⟨fun h' a cd => carriesTuraev_unique h' hT a cd, fun h' => ?_⟩
  obtain ⟨hθ, hf, δ', h1, h2, h3⟩ := hT
  exact ⟨hθ, hf, δ', h1, h2, fun s m cd hcd hl a ha =>
    (h3 s m cd hcd hl a ha).trans (h' _ cd hcd).symm⟩

/-- **The based operations are carried too, and induce the others.**  There are exactly one `κ_θ`
and exactly one `μ_θ`.  The coefficient of `B(|a|, |b|)` at a cyclic word is the sum of those of
`κ_θ(a, b)` at all cuts of its words into two, and `D|a|` is `|a| ∧ 1` minus the alternating part
of `μ_θ(a)` with the second factor made cyclic. -/
theorem carriesOperations_based (h : CarriesOperations γ θ f B D) :
    ∃ κθ μθ, (∀ T, CarriesDoubleBracket θ T ↔ T = κθ) ∧
      (∀ T, CarriesSelfIntersectionMap θ T ↔ T = μθ) ∧
      (∀ a b c, B (Ass.cyclicClass a) (Ass.cyclicClass b) c = ∑ w ∈ c.lists.toFinset,
        ∑ i ∈ Finset.range (w.length + 1), κθ a b (w.take i, w.drop i)) ∧
      ∀ a c d, D (Ass.cyclicClass a) (c, d) =
        ((if d = Cycle.nil then Ass.cyclicClass a c else 0) -
          if c = Cycle.nil then Ass.cyclicClass a d else 0) -
        (∑ v ∈ d.lists.toFinset, μθ a (c, v) - ∑ v ∈ c.lists.toFinset, μθ a (d, v)) := by
  obtain ⟨κθ, hκ, hB⟩ := exists_carriesDoubleBracket_induces h.carriesBracket
  obtain ⟨μθ, hμ, hD⟩ := exists_carriesSelfIntersectionMap_induces h.carriesFramedCobracket
  have hθ := h.isSpecialExpansion.isGroupLike
  have uκ := existsUnique_carriesDoubleBracket hθ.2.1 (coeff_of_isGroupLikeExpansion hθ)
  have uμ := existsUnique_carriesSelfIntersectionMap hθ.2.1 (coeff_of_isGroupLikeExpansion hθ)
  refine ⟨κθ, μθ, fun T => ⟨fun hT => uκ.unique hT hκ, fun e => e ▸ hκ⟩,
    fun T => ⟨fun hT => uμ.unique hT hμ, fun e => e ▸ hμ⟩,
    fun a b c => (hB a b c).trans (finsum_append_eq c _), fun a c d => ?_⟩
  rw [hD, finsum_coe_eq, finsum_coe_eq, add_comm, sub_eq_add_neg _ (Finset.sum _ _ - _)]

/-- **The expansion `F⁻¹ ∘ θ^exp`**, for a tangential automorphism `F = e^u` that takes
`x₁ + ⋯ + xₙ` to `log (e^{x₁} ⋯ e^{xₙ})`, carries the operations exactly if `F` solves the
Kashiwara–Vergne problem, up to multiples of the `xᵢ` in `u`. -/
theorem tanExp_carriesOperations (hγ : P.IsStandardSystem γ) {u : Fin n → Ass K (Fin n)}
    (hu : u ∈ tangentialDerivations K n) (hF : tanExp u (∑ i, Ass.gen i) = bchList n) :
    ∃ (θ : P.Pi →* Ass K (Fin n)) (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)),
      (∀ i, tanExp u (θ (γ i)) = exp (Ass.gen i)) ∧
        (CarriesOperations γ θ f necklaceBracket divCobracket ↔
          ∃ c : Fin n → K, IsKVSolution fun i => u i + c i • Ass.gen i) := by
  have hlie := mem_tangentialDerivations_iff.1 hu
  obtain ⟨θ, hθ, hv, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hlie hF
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  refine ⟨θ, f, fun i => ?_, ?_⟩
  · rw [hv]
    exact LinearMap.congr_fun (tanExp_mul_tanExp_neg u) _
  rw [carriesOperations_special hf, and_iff_left ⟨rfl, rfl⟩]
  constructor
  · intro h
    obtain ⟨u', hu', hfit', hD⟩ := h.exists_hasDufloFunction
    choose c hc using exists_eq_add_smul_gen_of_tanExp_gen_eq hlie hu' fun i =>
      (hfit i).trans (hfit' i).symm
    obtain rfl : u' = fun i => u i + c i • Ass.gen i := funext hc
    exact ⟨c, mem_tangentialDerivations_iff.2 hu', tanExp_sum_eq_bchList_of_fits hθ hfit', hD⟩
  · rintro ⟨c, hc, -, hD⟩
    refine hθ.isHomomorphic (mem_tangentialDerivations_iff.1 hc) (fun i => ?_) hD
    have e : (-fun j => u j + c j • Ass.gen j) = fun j => (-u) j + (-c) j • Ass.gen j := by
      funext j
      simp [add_comm]
    rw [← hfit i]
    simp only [tanExp, e, tupleDer_add_smul_gen]

/-- **A disc with two holes**: there is an expansion that carries the operations, to the necklace
bracket and `δ^alg`.  The bracket does not go to minus the necklace bracket, nor the framed
cobracket to `-δ^alg`, and neither of them to `0`. -/
theorem twoHoles_carriesOperations :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (θ : TwoHoles.twoHoles.Pi →* Ass ℚ (Fin 2))
      (f : Goldman.FreeLoopClass TwoHoles.twoHoles.carrier → CyclicSeries ℚ (Fin 2)),
      CarriesOperations γ θ f necklaceBracket divCobracket ∧
        ¬CarriesBracket γ θ f (-necklaceBracket) ∧ ¬CarriesFramedCobracket γ θ f (-divCobracket) ∧
        (∀ D, ¬CarriesOperations γ θ f 0 D) ∧ ∀ B, ¬CarriesOperations γ θ f B 0 := by
  obtain ⟨γ, θ, f, hθ, hf, hB, hC, -, h1, h0, h4, -, h3⟩ := twoHoles_carries
  exact ⟨γ, θ, f, ⟨hθ, hB, hC, rfl⟩, h1, h4, fun D h => h0 h.carriesBracket,
    fun B h => h3 h.carriesFramedCobracket⟩

end FurtherTheory.CarriesOperationsSanity

namespace Supplements.CarriesOperationsSanity

open FurtherTheory FurtherTheory.CarriesOperationsSanity GoldmanTuraev GoldmanTuraev.ExpansionSanity
  KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- **The associated graded operations.**  A special expansion carries the operations to the
associated graded bracket and framed cobracket as soon as it carries each of the two. -/
theorem carriesOperations_graded (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f) :
    CarriesOperations γ θ f (gradedBracket hθ hf) (gradedFramedCobracket hθ hf) ↔
      CarriesBracket γ θ f (gradedBracket hθ hf) ∧
        CarriesFramedCobracket γ θ f (gradedFramedCobracket hθ hf) :=
  ⟨fun h => ⟨h.carriesBracket, h.carriesFramedCobracket⟩,
    fun h => ⟨hθ, h.1, h.2, gradedFramedCobracket_eq_divCobracket hθ hf⟩⟩

/-- **The exponential expansion** of a disc with two holes is group-like, but it does not carry the
operations: its bracket has terms beside the necklace bracket. -/
theorem exponential_not_carriesOperations {P : PlanarSurface 2} {γ : Fin 2 → P.Pi}
    (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin 2)) (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin 2))
      (B : CyclicSeries K (Fin 2) → CyclicSeries K (Fin 2) → CyclicSeries K (Fin 2)),
      (∀ i, θ (γ i) = exp (Ass.gen i)) ∧ CarriesBracket γ θ f B ∧ B ≠ necklaceBracket ∧
        ∀ B D, ¬CarriesOperations γ θ f B D := by
  obtain ⟨θ, hexp, he⟩ := exists_exponentialExpansion K hγ
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  obtain ⟨B, hB, -⟩ := existsUnique_carriesBracket (f := f) ⟨hexp, hγ, coeff_singleton_apply_lift
    hexp fun i => ⟨0, zero_mem _, by simp [he i, exp_zero]⟩⟩ hf
  exact ⟨θ, f, B, he, hB, fun e => exponential_not_carries_necklace he (e ▸ hB),
    fun B D h => exponential_not_special he h.isSpecialExpansion⟩

/-- **A special expansion that does not carry the operations**: on a disc with two holes the bracket
always goes to the necklace bracket, but the framed cobracket may have terms beside its lowest part
`δ^alg`. -/
theorem twoHoles_special_not_carriesOperations :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (θ : TwoHoles.twoHoles.Pi →* Ass ℚ (Fin 2))
      (f : Goldman.FreeLoopClass TwoHoles.twoHoles.carrier → CyclicSeries ℚ (Fin 2))
      (D : CyclicSeries ℚ (Fin 2) → Cycle (Fin 2) × Cycle (Fin 2) → ℚ),
      IsSpecialExpansion γ θ ∧ CarriesBracket γ θ f necklaceBracket ∧
        CarriesFramedCobracket γ θ f D ∧
        (∀ (a : CyclicSeries ℚ (Fin 2)) (p : ℕ), (∀ u : Cycle (Fin 2), u.length < p → a u = 0) →
          ∀ c d : Cycle (Fin 2), c.length + d.length < p → D a (c, d) = divCobracket a (c, d)) ∧
        ∀ B D, ¬CarriesOperations γ θ f B D := by
  obtain ⟨γ, hγ, -⟩ := TwoHoles.exists_isStandardSystem
  obtain ⟨u, hu, hF, hne⟩ := exists_tanExp_sum_not_hasDufloFunction ℚ
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hF
  obtain ⟨f, hf⟩ := exists_isInducedMap TwoHoles.twoHoles.classOf_surjective θ
  obtain ⟨D, hD, -⟩ := existsUnique_carriesFramed hθ.isGroupLike hf
  obtain ⟨θ', f', -, -, hC⟩ := exists_carries_divCobracket (K := ℚ) hγ
  refine ⟨γ, θ, f, D, hθ, special_carries_necklace hθ hf, hD,
    fun a p ha c d hcd => carriesFramedCobracket_lowest hD hC ha hcd, fun B D h => ?_⟩
  obtain ⟨u', hu', hfit', hd⟩ :=
    ((carriesOperations_special hf).1 h).1.exists_hasDufloFunction
  choose c hc using exists_eq_add_smul_gen_of_tanExp_gen_eq hu hu' fun i =>
    (hfit i).trans (hfit' i).symm
  exact hne c (by rw [funext hc] at hd; exact hd)

/-- **Turaev's cobracket is not enough**: on a disc with six holes some special expansion carries it
to `δ^alg`, on the pairs of nonempty words, but does not carry the framed cobracket to `δ^alg`. -/
theorem sixHoles_turaev_not_carriesOperations :
    ∃ (γ : Fin 6 → (rowOfHoles 6).Pi) (θ : (rowOfHoles 6).Pi →* Ass ℚ (Fin 6))
      (f : Goldman.FreeLoopClass (rowOfHoles 6).carrier → CyclicSeries ℚ (Fin 6)),
      IsSpecialExpansion γ θ ∧ CarriesBracket γ θ f necklaceBracket ∧
        CarriesTuraevCobracket γ θ f divCobracket ∧ ∀ B D, ¬CarriesOperations γ θ f B D := by
  obtain ⟨γ, hγ⟩ := (rowOfHoles 6).exists_isStandardSystem
  obtain ⟨θ, f, hθ, hf, hT, hF⟩ := exists_carriesTuraev_not_carriesFramed ℚ hγ
  exact ⟨γ, θ, f, hθ, special_carries_necklace hθ hf, hT,
    fun B D h => hF (h.eq_divCobracket ▸ h.carriesFramedCobracket)⟩

/-- Conjugating the values of a group-like expansion by the exponential of a Lie series gives a
group-like expansion with the same map of free classes. -/
theorem exists_conj (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) {a : Ass K (Fin n)}
    (ha : a ∈ lie K (Fin n)) :
    ∃ θ' : P.Pi →* Ass K (Fin n), (∀ α, θ' α = exp a * θ α * exp (-a)) ∧
      IsGroupLikeExpansion γ θ' ∧ IsInducedMap θ' f := by
  have h0 := coeff_nil_of_mem_lie ha
  refine ⟨{ toFun := fun α => exp a * θ α * exp (-a)
            map_one' := by rw [map_one, mul_one, Ass.exp_mul_exp_neg h0]
            map_mul' := fun α β => by
              rw [map_mul]
              simp only [mul_assoc]
              rw [← mul_assoc (exp (-a)), Ass.exp_neg_mul_exp h0, one_mul] }, fun α => rfl,
    ⟨fun α => ?_, h.2.1, fun w i => ?_⟩, fun α => ?_⟩
  · obtain ⟨u, hu, e⟩ := h.1 α
    exact ⟨ch (ch a u) (-a), ch_mem_lie (ch_mem_lie ha hu) (neg_mem ha),
      by rw [exp_ch, exp_ch, ← e]; rfl⟩
  · rw [← h.2.2 w i]
    change Ass.coeff [i] (exp a * θ (FreeGroup.lift γ w) * exp (-a)) = _
    simp [Ass.coeff_mul, Finset.sum_range_succ, Ass.coeff_exp, Ass.coeff_one,
      coeff_nil_of_exp h.1]
  · rw [hf]
    change _ = Ass.cyclicClass (exp a * θ α * exp (-a))
    rw [Ass.cyclicClass_mul_comm, ← mul_assoc, Ass.exp_neg_mul_exp h0, one_mul]

/-- **A conjugate of a homomorphic expansion** has the same transferred operations, the necklace
bracket and `δ^alg`, but with the factor `e^x` it is not special: its value at `γ₁ γ₂` is not
`e^{x + y}`. -/
theorem twoHoles_conj_not_carriesOperations :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (θ θ' : TwoHoles.twoHoles.Pi →* Ass ℚ (Fin 2))
      (f : Goldman.FreeLoopClass TwoHoles.twoHoles.carrier → CyclicSeries ℚ (Fin 2)),
      CarriesOperations γ θ f necklaceBracket divCobracket ∧
        (∀ α, θ' α = exp (Ass.gen 0) * θ α * exp (-Ass.gen 0)) ∧
        CarriesBracket γ θ' f necklaceBracket ∧ CarriesFramedCobracket γ θ' f divCobracket ∧
        ∀ B D, ¬CarriesOperations γ θ' f B D := by
  obtain ⟨γ, θ, f, h, -⟩ := twoHoles_carriesOperations
  obtain ⟨θ', e, hg, hf⟩ := exists_conj h.isSpecialExpansion.isGroupLike h.carriesBracket.2.1
    (gen_mem_lie 0)
  refine ⟨γ, θ, θ', f, h, e, ⟨hg, hf, h.carriesBracket.2.2⟩,
    ⟨hg, hf, h.carriesFramedCobracket.2.2⟩, fun B D h' => ?_⟩
  have key := congrArg (Ass.coeff [0, 1]) ((e _).symm.trans h'.isSpecialExpansion.2.2.1)
  rw [h.isSpecialExpansion.2.2.1] at key
  simp [Ass.coeff_mul, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] at key
  simp [pow_two, Ass.coeff_mul, Finset.sum_range_succ, Ass.coeff_gen] at key

end Supplements.CarriesOperationsSanity

end
