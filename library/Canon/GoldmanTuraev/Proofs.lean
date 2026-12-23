/-
Homomorphic expansions of planar surfaces: proofs.
-/
import Canon.GoldmanTuraev.Statements
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.FreeLoopOperations
import Canon.Lemmas.GoldmanTuraev.Assembly.Homomorphic
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated

/-!
# Homomorphic expansions of planar surfaces: proofs

A Drinfeld series gives a solution of the Kashiwara–Vergne problem in `n` letters, and the expansion
of a solution carries both operations on loops.

## Main results

* `GoldmanTuraev.exists_homomorphicExpansion_proved`
* `GoldmanTuraev.homomorphicExpansion_iff_kvSolution_proved`
* `GoldmanTuraev.associator_homomorphicExpansion_proved`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

/-- **Homomorphic expansions exist** for a genus zero surface.

Route: the source's proof: Drinfeld series exist (`GoldmanTuraev.exists_isDrinfeldSeries`) and have
a pair of Alekseev and Torossian (`GoldmanTuraev.exists_isAlekseevTorossianPair`), from which their
construction and its iteration make a solution of the Kashiwara–Vergne problem in `n` letters
(`GoldmanTuraev.exists_isKVSolution_iteratedInverse`), hence a special expansion
(`GoldmanTuraev.exists_isSpecialExpansion_tanExp`, Lemma `lem:Fspe`), which transports both
operations (`GoldmanTuraev.IsSpecialExpansion.carriesFramed_divCobracket`,
`GoldmanTuraev.IsSpecialExpansion.carriesBracket_necklace`, Theorem `thm:main`): `F⁻¹` changes the
divergence by its Jacobian (`GoldmanTuraev.linearCombination_classCobracket`, Step 1), which is
central by the second equation (`GoldmanTuraev.necklaceBracket_sum_evalSeries_eq_zero`, Steps 3 to
5). Departures: the operations are shown to be well defined by computing them from crossings with
rays as combinatorial formulas in the free group (`GoldmanTuraev.exists_operations_hasFormulas`);
the multiplicative description of both operations is proved for these formulas
(`GoldmanTuraev.linearCombination_bracket`, `GoldmanTuraev.linearCombination_cobracket`) instead of
through the homotopy intersection form and the self-intersection map; the completions are handled by
`GoldmanTuraev.carriesBracket_of_transport` and `GoldmanTuraev.carriesModulo_of_transport`. -/
theorem exists_homomorphicExpansion_proved (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    (∃! br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P, IsGoldmanBracket K br) ∧
    IsGoldmanBracket K (goldmanBracket K P) ∧
    (∃! δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P,
      IsTuraevCobracket K δ ∧ δ (trivialLoop K P) = 0) ∧
    IsTuraevCobracket K (turaevCobracket K P) ∧ turaevCobracket K P (trivialLoop K P) = 0 ∧
    (∀ p q x y, x ∈ loopFiltration K P p → y ∈ loopFiltration K P q →
      goldmanBracket K P x y ∈ loopFiltration K P (p + q - 1)) ∧
    (∀ m x, x ∈ loopFiltration K P m →
      turaevCobracket K P x ∈ (pairFiltration K P (m - 1)).map (trivialPairs K P).mkQ) ∧
    ∃ (θ : P.Pi →* Ass K (Fin n))
      (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
      (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
      IsLinearMap K (completedLoops f) ∧ Function.Bijective (completedLoops f) ∧
      (∀ s m, s ∈ filtrationCompletion.filtration (loopFiltration K P) m ↔
        ∀ c : Cycle (Fin n), c.length < m → completedLoops f s c = 0) ∧
      CarriesBracket γ θ f (gradedBracket hθ hf) ∧
      CarriesTuraevCobracket γ θ f (gradedCobracket hθ hf) := by
  obtain ⟨c, hF, hT⟩ := exists_hasFormulas K hγ
  have hG := (existsUnique_isGoldmanBracket K P).exists.choose_spec
  have hTs := (existsUnique_isTuraevCobracket K P).exists.choose_spec
  have h1 : turaevCobracket K P (trivialLoop K P) = 0 := by
    rw [hT, LinearMap.comp_apply, hF.cobracket_trivialLoop, map_zero]
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨v, a, hva⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, -, hu, hsum, hD⟩ := exists_isKVSolution_iteratedInverse n hva
  rw [mem_tangentialDerivations_iff] at hu
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hsum
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  have hC := hθ.carriesFramed_divCobracket hf hu hfit hD
  refine ⟨existsUnique_isGoldmanBracket K P, hG,
    ⟨_, ⟨hTs, h1⟩, fun d hd => (existsUnique_isTuraevCobracket K P).unique hd.1 hTs⟩, hTs, h1,
    fun p q x y hx hy => ?_, fun m x hx => ?_, θ, f, hθ, hf,
    hθ.isGroupLike.completedLoops_isLinearMap hf, hθ.isGroupLike.completedLoops_bijective hf,
    hθ.isGroupLike.mem_filtration_iff hf,
    by rw [hθ.gradedBracket_eq hf]; exact hθ.carriesBracket_necklace hf,
    hθ.carriesTuraev_graded hf hC⟩
  · have h := hθ.isGroupLike.bracket_mem hf (hθ.extendLoops_curveBracket hf) hx hy
    rw [curveBracket, LinearMap.neg_apply, LinearMap.neg_apply] at h
    exact neg_mem_iff.1 h
  · refine hθ.isGroupLike.cobracket_mem hf hθ.2.2.2.1.1.2 P.classOf_surjective
      (ρ := fun u cd => wordCobracket (cycleWord u) cd)
      (S := {cd | cd.1.length ≠ 0 ∧ cd.2.length ≠ 0})
      (fun _ hz _ hcd => pairCoeff_eq_zero_of_mem_trivialPairs hf hz hcd)
      (fun _ hcd => wordLift_tmul_mem_trivialPairs γ hcd) (fun y b hb cd hcd => ?_) hx
    rw [hT] at hb
    have hz := pairCoeff_eq_zero_of_mem_trivialPairs hf ((Submodule.Quotient.eq _).1 hb) hcd
    rw [map_sub, sub_eq_zero] at hz
    exact hz.trans (hC.pairCoeff_cobracket y cd)

/-- **Genus zero homomorphic expansions are Kashiwara–Vergne solutions.**

Route: the source's proof: a special expansion is `F⁻¹ ∘ θ^exp` for an `F = exp u` with the first
equation (`GoldmanTuraev.exists_tanExp_neg_gen_eq_log`,
`GoldmanTuraev.tanExp_sum_eq_bchList_of_fits`, `GoldmanTuraev.exists_isSpecialExpansion_tanExp`,
Lemma `lem:Fspe`); it always transports the bracket (`GoldmanTuraev.linearCombination_classBracket`,
Theorem `thm:MT` of Massuyeau and Turaev) and transports the cobracket exactly when the transported
Jacobian is central (`GoldmanTuraev.forall_linearCombination_classCobracket_iff`, Theorem
`thm:main2`), because `θ^exp` carries it to minus the multiplicative divergence
(`GoldmanTuraev.linearCombination_cobracket`, Proposition `prop:mult_div`), `F⁻¹` carries
multiplicative fields to additive ones (`GoldmanTuraev.adTuple_fieldTuple`) and changes the
divergence by its Jacobian (`GoldmanTuraev.pairClass_tanExp_tdivLift_of_mem_lie`), and the
divergence of an additive field is the divergence cobracket
(`GoldmanTuraev.pairClass_tdivLift_cyclicGradient`, Proposition `prop:add'_div`). By the centre of
the necklace bracket (`GoldmanTuraev.exists_eq_of_forall_necklaceBracket_eq_zero`) this means that
`F` changed by multiples of the letters has a Duflo function
(`GoldmanTuraev.exists_hasLeftDufloFunction_add_smul_gen_iff`,
`GoldmanTuraev.eq_of_hasLeftDufloFunction`), as in Proposition `thm:krvd` and its Lemma `lem:x=0`.
Departures: the operations are computed from crossings with rays as combinatorial formulas in the
free group (`GoldmanTuraev.exists_operations_hasFormulas`), on which the multiplicative description
is proved; the computations use the first-letter Jacobian, compared with the source's by
`GoldmanTuraev.hasDufloFunction_iff`; transport on completions is
`GoldmanTuraev.carriesModulo_of_transport`. -/
theorem homomorphicExpansion_iff_kvSolution_proved (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    IsGoldmanBracket K (goldmanBracket K P) ∧
    (∀ br, IsGoldmanBracket K br → br = goldmanBracket K P) ∧
    IsFramedTuraevCobracket K (framedTuraevCobracket K P) ∧
    (∀ δ, IsFramedTuraevCobracket K δ → δ = framedTuraevCobracket K P) ∧
    framedTuraevCobracket K P (trivialLoop K P) = 0 ∧
    let Tuple := ↥(tangentialDerivations K n)
    let Fits := fun (θ : P.Pi →* Ass K (Fin n)) (u : Tuple) =>
      ∀ i, tanExp (-u.1) (Ass.gen i) = log (θ (γ i))
    (∀ u : Tuple, (∀ i, Ass.gen i * u.1 i = u.1 i * Ass.gen i) ↔
      ∀ i, ∃ c : K, u.1 i = c • Ass.gen i) ∧
    (∀ u : Tuple, tanExp u.1 (∑ i, Ass.gen i) = bchList n →
      ((HasDufloFunction u.1 ↔ ∃ h : PowerSeries K, jacobian u.1 = dufloSeries h (bchList n)) ∧
        (HasDufloFunction u.1 ↔ ∃ h : PowerSeries K,
          (fun c : Cycle (Fin n) => -((-1 : K) ^ c.length * jacobian u.1 c.reverse)) =
            dufloSeries h (bchList n)))) ∧
    (∀ θ, IsSpecialExpansion γ θ →
      (∀ f, IsInducedMap θ f → CarriesBracket γ θ f necklaceBracket) ∧
      (∃ u, Fits θ u) ∧
      (∀ u u', Fits θ u → Fits θ u' → ∀ i, ∃ c : K, u'.1 i = u.1 i + c • Ass.gen i) ∧
      (∀ u, Fits θ u → tanExp u.1 (∑ i, Ass.gen i) = bchList n) ∧
      (IsHomomorphicExpansion γ θ ↔ ∃ u, Fits θ u ∧ HasDufloFunction u.1) ∧
      ∀ u u', Fits θ u → Fits θ u' → HasDufloFunction u.1 → HasDufloFunction u'.1 → u = u') ∧
    (∀ θ, IsHomomorphicExpansion γ θ → ∃! u : Tuple, Fits θ u ∧ IsKVSolution u.1) ∧
    ∀ u : Tuple, IsKVSolution u.1 → ∃! θ : P.Pi →* Ass K (Fin n),
      (IsHomomorphicExpansion γ θ ∧ Fits θ u) ∧
        ∀ i, θ (γ i) = tanExp (-u.1) (exp (Ass.gen i)) := by
  let _ : LieRing (Ass K (Fin n)) := LieRing.ofAssociativeRing
  obtain ⟨c, hF, -⟩ := exists_hasFormulas K hγ
  have hG := (existsUnique_isGoldmanBracket K P).exists.choose_spec
  have hδ := (existsUnique_isFramedTuraevCobracket K P).exists.choose_spec
  refine ⟨hG, fun br h => (existsUnique_isGoldmanBracket K P).unique h hG, hδ,
    fun δ h => (existsUnique_isFramedTuraevCobracket K P).unique h hδ,
    hF.cobracket_trivialLoop, ?_⟩
  intro Tuple Fits
  have hlie : ∀ u : Tuple, ∀ i, u.1 i ∈ lie K (Fin n) := fun u =>
    mem_tangentialDerivations_iff.1 u.2
  have hdiff : ∀ θ, ∀ u u' : Tuple, Fits θ u → Fits θ u' →
      ∀ i, ∃ c : K, u'.1 i = u.1 i + c • Ass.gen i := fun θ u u' h h' =>
    exists_eq_add_smul_gen_of_tanExp_gen_eq (hlie u) (hlie u') fun i => (h i).trans (h' i).symm
  have hleft : ∀ θ, IsSpecialExpansion γ θ → ∀ u : Tuple, Fits θ u →
      (HasDufloFunction u.1 ↔ HasLeftDufloFunction u.1) := fun θ hθ u h =>
    hasDufloFunction_iff (hlie u) (tanExp_sum_eq_bchList_of_fits hθ h)
  have huniq : ∀ θ, IsSpecialExpansion γ θ → ∀ u u' : Tuple, Fits θ u → Fits θ u' →
      HasDufloFunction u.1 → HasDufloFunction u'.1 → u = u' := fun θ hθ u u' h h' hd hd' =>
    Subtype.ext (eq_of_hasLeftDufloFunction (hlie u) (hlie u') (tanExp_sum_eq_bchList_of_fits hθ h)
      (tanExp_sum_eq_bchList_of_fits hθ h') (hdiff θ u u' h h') ((hleft θ hθ u h).1 hd)
      ((hleft θ hθ u' h').1 hd'))
  have hiff : ∀ θ, IsSpecialExpansion γ θ →
      (IsHomomorphicExpansion γ θ ↔ ∃ u, Fits θ u ∧ HasDufloFunction u.1) := by
    refine fun θ hθ => ⟨fun h => ?_, ?_⟩
    · obtain ⟨u, hu, hfit, hD⟩ := h.exists_hasDufloFunction
      exact ⟨⟨u, mem_tangentialDerivations_iff.2 hu⟩, hfit, hD⟩
    · rintro ⟨u, hfit, hD⟩
      exact hθ.isHomomorphic (hlie u) hfit hD
  refine ⟨fun u => forall_congr' fun i => gen_mul_comm_iff_exists_smul (hlie u i) i,
    fun u hsum => ?_,
    fun θ hθ => ⟨fun f hf => hθ.carriesBracket_necklace hf, ?_, hdiff θ,
      fun u hu => tanExp_sum_eq_bchList_of_fits hθ hu, hiff θ hθ, huniq θ hθ⟩,
    fun θ hH => ?_, fun u hu => ?_⟩
  · have hb : bchList n ∈ lie K (Fin n) := by
      rw [← hsum]
      exact tanExp_mem_lie (hlie u) (Submodule.sum_mem (lie K (Fin n)).toSubmodule
        fun i _ => gen_mem_lie i)
    have e : (fun c : Cycle (Fin n) => -((-1 : K) ^ c.length * jacobian u.1 c.reverse)) =
        leftJacobian u.1 := funext fun c => by
      rw [leftJacobian_eq_neg_cyclicClass_antipode (hlie u), Pi.neg_apply,
        Ass.cyclicClass_antipode_apply, jacobian_eq_cyclicClass_jacRep]
    exact ⟨(hasDufloFunction_iff (hlie u) hsum).trans
        (hasLeftDufloFunction_iff_jacobian (hlie u) hb),
      (hasDufloFunction_iff (hlie u) hsum).trans (by rw [e]; rfl)⟩
  · obtain ⟨u, hu, hfit⟩ := exists_tanExp_neg_gen_eq_log hθ
    exact ⟨⟨u, mem_tangentialDerivations_iff.2 hu⟩, hfit⟩
  · have hθ : IsSpecialExpansion γ θ := hH.1
    obtain ⟨u, hfit, hD⟩ := (hiff θ hθ).1 hH
    exact ⟨u, ⟨hfit, u.2, tanExp_sum_eq_bchList_of_fits hθ hfit, hD⟩,
      fun u' hu' => huniq θ hθ u' u hu'.1 hfit hu'.2.2.2 hD⟩
  · obtain ⟨θ, hθ, hv, hfit⟩ := exists_isSpecialExpansion_tanExp hγ (hlie u) hu.2.1
    exact ⟨θ, ⟨⟨(hiff θ hθ).2 ⟨u, hfit, hu.2.2⟩, hfit⟩, hv⟩,
      fun θ' h' => hom_eq_of_forall_apply_eq hγ.1.2 fun i => (h'.2 i).trans (hv i).symm⟩

/-- **Drinfeld associators give homomorphic expansions.**

Route: as in Alekseev–Kawazumi–Kuno–Naef rather than by Massuyeau's Kontsevich integral: the pair of
Alekseev and Torossian of the associator exists and is unique in its derivation
(`GoldmanTuraev.exists_isAlekseevTorossianPair`, `GoldmanTuraev.eq_of_isAlekseevTorossianPair`), it
solves the Kashiwara–Vergne problem in two letters
(`GoldmanTuraev.isKVSolution_neg_of_isAlekseevTorossianPair`) and its iteration the one in `n`
letters (`GoldmanTuraev.exists_isKVSolution_iteratedInverse`), and the expansion of a solution
(`GoldmanTuraev.exists_isSpecialExpansion_tanExp`) carries the bracket to the necklace bracket
(`GoldmanTuraev.IsSpecialExpansion.carriesBracket_necklace`) and the cobracket to the divergence
cobracket (`GoldmanTuraev.IsSpecialExpansion.carriesFramed_divCobracket`). Departures: Massuyeau's
three-dimensional formulas and the braid form of the integral are not needed. The operations of
Goldman and Turaev, well defined by `GoldmanTuraev.existsUnique_isGoldmanBracket` and
`GoldmanTuraev.existsUnique_isFramedTuraevCobracket`, are computed from crossings with rays as
combinatorial formulas in the free group (`GoldmanTuraev.exists_operations_hasFormulas`). -/
theorem associator_homomorphicExpansion_proved (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (_hn : 1 ≤ n)
    (P : PlanarSurface n) (γ : Fin n → P.Pi) (hγ : P.IsStandardSystem γ) :
    IsGoldmanBracket K (goldmanBracket K P) ∧
    IsFramedTuraevCobracket K (framedTuraevCobracket K P) ∧
    (∀ br, IsGoldmanBracket K br → br = goldmanBracket K P) ∧
    (∀ δ, IsFramedTuraevCobracket K δ → δ = framedTuraevCobracket K P) ∧
    ∀ Φ : Ass K (Fin 2), Associator.IsDrinfeldSeries Φ →
      ∃ (θ : P.Pi →* Ass K (Fin n))
        (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
        (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
        IsLinearMap K (completedLoops f) ∧ Function.Bijective (completedLoops f) ∧
        CarriesBracket γ θ f (gradedBracket hθ hf) ∧
        CarriesFramedCobracket γ θ f (gradedFramedCobracket hθ hf) ∧
        (∃ u a, IsAlekseevTorossianPair Φ u a) ∧
        ∀ (u : tder K 2) (a : PowerSeries K), IsAlekseevTorossianPair Φ u a →
          IsKVSolution (-(u : Fin 2 → Ass K (Fin 2))) ∧
          ∃ v : Fin n → Ass K (Fin n), IsKVSolution v ∧
            tanExp (-v) = iteratedInverse n (-(u : Fin 2 → Ass K (Fin 2))) ∧
            ∀ i, θ (γ i) = tanExp (-v) (exp (Ass.gen i)) := by
  have hG := (existsUnique_isGoldmanBracket K P).exists.choose_spec
  have hδ := (existsUnique_isFramedTuraevCobracket K P).exists.choose_spec
  refine ⟨hG, hδ, fun br h => (existsUnique_isGoldmanBracket K P).unique h hG,
    fun δ h => (existsUnique_isFramedTuraevCobracket K P).unique h hδ, fun Φ hΦ => ?_⟩
  obtain ⟨v, a, hva⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, hit, hU⟩ := exists_isKVSolution_iteratedInverse n hva
  have hu := mem_tangentialDerivations_iff.1 hU.1
  obtain ⟨θ, hθ, hv, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hU.2.1
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  have hC := hθ.carriesFramed_divCobracket hf hu hfit hU.2.2
  refine ⟨θ, f, hθ, hf, hθ.isGroupLike.completedLoops_isLinearMap hf,
    hθ.isGroupLike.completedLoops_bijective hf,
    by rw [hθ.gradedBracket_eq hf]; exact hθ.carriesBracket_necklace hf,
    by rw [hθ.gradedFramedCobracket_eq hf hC]; exact hC,
    ⟨v, a, hva⟩, fun w b hwb => ?_⟩
  obtain rfl := eq_of_isAlekseevTorossianPair hwb hva
  exact ⟨isKVSolution_neg_of_isAlekseevTorossianPair hwb, u, hU, hit, hv⟩

end GoldmanTuraev

end
