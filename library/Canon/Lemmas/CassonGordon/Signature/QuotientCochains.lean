/-
Cochains of the quotient of a free action of a finite group.
-/
import Canon.Lemmas.CassonGordon.Twisted.LiftOrientation
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Finite quotient coverings

Let `p : E → B` be a quotient covering for a finite abelian group `H`.  Pull-back identifies the
cochains of `B` with the invariant cochains of `E`, so averaging shows that `p^*` identifies the
rational cohomology of `B` with the invariant classes.  A section of `p` on points labels the
lifts, so `p` is the cover of a cocycle in the sense of `Twisted/Cover` and the sum of the lifts
of a fundamental chain is one: the cup pairing upstairs is `|H|` times that downstairs.

## Main results

* `CassonGordon.injective_map_quotient`, `CassonGordon.exists_map_quotient_eq`: cohomology.
* `CassonGordon.exists_isCocycleCover_quotient`: the labelling of the lifts.
* `CassonGordon.cupPairing_quotient`: the factor `|H|`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
  Knot.CassonGordon

noncomputable section

namespace CassonGordon

variable {E B H : Type} [TopologicalSpace E] [TopologicalSpace B] [CommGroup H] [MulAction H E]
  {p : C(E, B)} (hp : IsQuotientCoveringMap p H) {n : ℕ}

/-- The homeomorphism of an element of the group. -/
def quotientDeck (hp : IsQuotientCoveringMap p H) (h : H) : C(E, E) :=
  ⟨fun e => h • e, hp.continuous_const_smul h⟩

include hp in
/-- Every simplex lifts through a given point over its first vertex. -/
theorem exists_lift_quotient (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌) (e₀ : E)
    (he₀ : p e₀ = toMap σ (stdSimplex.vertex 0)) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌,
      singularSimplexMap n p τ = σ ∧ toMap τ (stdSimplex.vertex 0) = e₀ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts (toMap σ) (stdSimplex.vertex 0) e₀ he₀
  refine ⟨ofMap F, ext_toMap fun t => ?_, by rw [toMap_ofMap]; exact hF0⟩
  rw [toMap_singularSimplexMap, toMap_ofMap]
  exact congrFun hF t

include hp in
/-- Two lifts which agree at the first vertex agree. -/
theorem lift_quotient_unique {τ τ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : singularSimplexMap n p τ = singularSimplexMap n p τ')
    (h0 : toMap τ (stdSimplex.vertex 0) = toMap τ' (stdSimplex.vertex 0)) : τ = τ' := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact ext_toMap (congrFun (hp.isCoveringMap.eq_of_comp_eq (toMap τ).continuous
    (toMap τ').continuous (funext fun t => congrArg (fun q => toMap q t) h) _ h0))

include hp in
/-- Two lifts differ by an element of the group. -/
theorem exists_deck_lift_eq {τ τ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : singularSimplexMap n p τ' = singularSimplexMap n p τ) :
    ∃ g : H, singularSimplexMap n (quotientDeck hp g) τ = τ' := by
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
    (congrArg (fun q => toMap q (stdSimplex.vertex 0)) h)
  refine ⟨g, lift_quotient_unique hp (ext_toMap fun t => ?_) hg⟩
  refine Eq.trans ?_ (congrArg (fun q => toMap q t) h).symm
  exact hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩

include hp in
/-- The pull-back of cochains is injective. -/
theorem injective_cochainMap_quotient :
    Function.Injective (singularCochainMap ℚ ℚ n p) := fun θ θ' h => funext fun σ => by
  obtain ⟨e₀, he₀⟩ := hp.surjective (toMap σ (stdSimplex.vertex 0))
  obtain ⟨τ, hτ, -⟩ := exists_lift_quotient hp σ e₀ he₀
  rw [← hτ]
  exact congrFun h τ

include hp in
/-- The pull-backs are invariant. -/
theorem cochainMap_deck_quotient (g : H) (θ : singularCochain B ℚ n) :
    singularCochainMap ℚ ℚ n (quotientDeck hp g) (singularCochainMap ℚ ℚ n p θ) =
      singularCochainMap ℚ ℚ n p θ :=
  funext fun _ => congrArg θ (ext_toMap fun _ => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩)

include hp in
/-- The invariant cochains are pull-backs. -/
theorem exists_cochainMap_quotient_eq {φ : singularCochain E ℚ n}
    (h : ∀ g : H, singularCochainMap ℚ ℚ n (quotientDeck hp g) φ = φ) :
    ∃ θ, singularCochainMap ℚ ℚ n p θ = φ := by
  choose e he using fun σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌ =>
    hp.surjective (toMap σ (stdSimplex.vertex 0))
  choose s hs _ using fun σ => exists_lift_quotient hp σ (e σ) (he σ)
  refine ⟨fun σ => φ (s σ), funext fun τ => ?_⟩
  obtain ⟨g, hg⟩ := exists_deck_lift_eq hp (τ := τ) (τ' := s (singularSimplexMap n p τ)) (hs _)
  change φ (s (singularSimplexMap n p τ)) = φ τ
  rw [← hg]
  exact congrFun (h g) τ

variable [Fintype H]

/-- The average of a cochain over the group. -/
def averageCochain (hp : IsQuotientCoveringMap p H) (n : ℕ) :
    singularCochain E ℚ n →ₗ[ℚ] singularCochain E ℚ n :=
  (Fintype.card H : ℚ)⁻¹ • ∑ g : H, singularCochainMap ℚ ℚ n (quotientDeck hp g)

/-- The average on a value. -/
theorem averageCochain_apply (φ : singularCochain E ℚ n) :
    averageCochain hp n φ = (Fintype.card H : ℚ)⁻¹ •
      ∑ g : H, singularCochainMap ℚ ℚ n (quotientDeck hp g) φ := by
  rw [averageCochain, LinearMap.smul_apply, LinearMap.sum_apply]

/-- An average is invariant. -/
theorem cochainMap_deck_average (g : H) (φ : singularCochain E ℚ n) :
    singularCochainMap ℚ ℚ n (quotientDeck hp g) (averageCochain hp n φ) =
      averageCochain hp n φ := by
  rw [averageCochain_apply, map_smul, map_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun g' => ?_)
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
  exact congrArg (fun f => singularCochainMap ℚ ℚ n f φ)
    (ContinuousMap.ext fun e => (mul_smul g' g e).symm)

/-- An invariant cochain is its average. -/
theorem averageCochain_eq_self {φ : singularCochain E ℚ n}
    (h : ∀ g : H, singularCochainMap ℚ ℚ n (quotientDeck hp g) φ = φ) :
    averageCochain hp n φ = φ := by
  rw [averageCochain_apply, Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
    one_smul]

/-- The average commutes with the coboundary. -/
theorem singularCoboundary_average (φ : singularCochain E ℚ n) :
    singularCoboundary ℚ E ℚ n (averageCochain hp n φ) =
      averageCochain hp (n + 1) (singularCoboundary ℚ E ℚ n φ) := by
  rw [averageCochain_apply, averageCochain_apply, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => (singularCochainMap_singularCoboundary ℚ ℚ n _ φ).symm)

/-- The average of a cocycle is a cocycle. -/
theorem averageCochain_mem_cocycles {φ : singularCochain E ℚ n}
    (hφ : φ ∈ singularCocyclesB ℚ E ℚ n) : averageCochain hp n φ ∈ singularCocyclesB ℚ E ℚ n := by
  rw [mem_singularCocycles_iff, singularCoboundary_average, mem_singularCocycles_iff.1 hφ, map_zero]

include hp in
/-- **Pull-back is injective on cohomology.** -/
theorem injective_map_quotient (k : ℕ) :
    Function.Injective (singularCohomologyB.map ℚ ℚ k p) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨⟨θ, hθ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff] at hc
  refine singularCohomologyB.mk_eq_zero_iff.2 ?_
  cases k with
  | zero =>
    refine mem_singularCoboundaries_zero_iff.2 (injective_cochainMap_quotient hp ?_)
    rw [map_zero]
    exact mem_singularCoboundaries_zero_iff.1 hc
  | succ m =>
    obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 hc
    obtain ⟨η, hη⟩ := exists_cochainMap_quotient_eq hp (φ := averageCochain hp m ψ)
      fun g => cochainMap_deck_average hp g ψ
    refine mem_singularCoboundaries_succ_iff.2 ⟨η, injective_cochainMap_quotient hp ?_⟩
    rw [singularCochainMap_singularCoboundary, hη, singularCoboundary_average, hψ,
      coe_singularCocycleMap]
    exact averageCochain_eq_self hp fun g => cochainMap_deck_quotient hp g θ

include hp in
/-- **The invariant classes are the pull-backs.** -/
theorem exists_map_quotient_eq {k : ℕ} {c : singularCohomologyB ℚ E ℚ k}
    (hc : ∀ g : H, singularCohomologyB.map ℚ ℚ k (quotientDeck hp g) c = c) :
    ∃ b, singularCohomologyB.map ℚ ℚ k p b = c := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨θ, hθ⟩ := exists_cochainMap_quotient_eq hp (φ := averageCochain hp k φ)
    fun g => cochainMap_deck_average hp g φ
  have hθc : θ ∈ singularCocyclesB ℚ B ℚ k := by
    refine mem_singularCocycles_iff.2 (injective_cochainMap_quotient hp ?_)
    rw [singularCochainMap_singularCoboundary, hθ,
      mem_singularCocycles_iff.1 (averageCochain_mem_cocycles hp hφ), map_zero]
  refine ⟨Submodule.Quotient.mk ⟨θ, hθc⟩, singularCohomologyB.mk_eq_mk_iff.2 ?_⟩
  change singularCochainMap ℚ ℚ k p θ - φ ∈ _
  rw [hθ, averageCochain_apply, show
    (Fintype.card H : ℚ)⁻¹ • ∑ g : H, singularCochainMap ℚ ℚ k (quotientDeck hp g) φ - φ =
      (Fintype.card H : ℚ)⁻¹ • ∑ g : H,
        (singularCochainMap ℚ ℚ k (quotientDeck hp g) φ - φ) by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
  exact singularCohomologyB.mk_eq_mk_iff.1 (hc g)

omit [Fintype H] in
include hp in
/-- **The labelling of the lifts.**  A quotient covering is the cover of a cochain, the values
being translated by the group. -/
theorem exists_isCocycleCover_quotient :
    ∃ (a : singularCochain B (Additive H) 1) (b : E → Additive H), IsCocycleCover a p b ∧
      ∀ (g : H) e, b (g • e) = Additive.ofMul g + b e := by
  choose s hs using hp.surjective
  have hcancel : ∀ (g g' : H) (e : E), g • e = g' • e → g = g' := fun g g' e h => by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ _ h
  choose b hb using fun e : E => hp.apply_eq_iff_mem_orbit.1 (hs (p e)).symm
  have hbeq : ∀ (g : H) e, b (g • e) = g * b e := fun g e => by
    refine hcancel _ _ (s (p e)) ?_
    rw [mul_smul]
    have h1 : p (g • e) = p e := hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
    have h2 := hb (g • e)
    simp only [h1] at h2
    exact h2.trans (congrArg (g • ·) (hb e)).symm
  have hbs : ∀ y, b (s y) = 1 := fun y => by
    refine hcancel _ _ (s y) ?_
    rw [one_smul]
    have h2 := hb (s y)
    simp only [hs] at h2
    exact h2
  have hlift : ∀ (m : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋m⦌) (g : H),
      ∃! τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌,
        singularSimplexMap m p τ = σ ∧ b (toMap τ (stdSimplex.vertex 0)) = g := fun m σ g => by
    obtain ⟨τ, hτ, hτ0⟩ := exists_lift_quotient hp σ (g • s (toMap σ (stdSimplex.vertex 0)))
      ((hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).trans (hs _))
    refine ⟨τ, ⟨hτ, by rw [hτ0, hbeq, hbs, mul_one]⟩, fun τ' hτ' =>
      lift_quotient_unique hp (hτ'.1.trans hτ.symm) ?_⟩
    rw [hτ0, ← hb (toMap τ' _), hτ'.2]
    exact congrArg (fun x => g • s x) (congrArg (fun q => toMap q (stdSimplex.vertex 0)) hτ'.1)
  refine ⟨fun σ => Additive.ofMul (b (toMap (hlift 1 σ 1).choose (stdSimplex.vertex 1))),
    fun e => Additive.ofMul (b e), ⟨fun e => ?_, fun m σ g => hlift m σ (Additive.toMul g)⟩,
    fun g e => congrArg Additive.ofMul (hbeq g e)⟩
  obtain ⟨h1, h2⟩ := (hlift 1 (singularSimplexMap 1 p e) 1).choose_spec.1
  generalize (hlift 1 (singularSimplexMap 1 p e) 1).choose = τ at h1 h2 ⊢
  obtain ⟨g, hg⟩ := exists_deck_lift_eq hp h1.symm
  have hv : ∀ v, b (toMap e v) = g * b (toMap τ v) := fun v => by
    rw [← hg, ← hbeq]
    rfl
  change Additive.ofMul (b (toMap e (stdSimplex.vertex 0))) + Additive.ofMul _ = Additive.ofMul _
  rw [hv, hv, h2, mul_one, ← ofMul_mul]

omit [Fintype H] in
/-- The preimage of a compact set is compact. -/
theorem isCompact_preimage_quotient [Finite H] [T2Space B] [LocallyCompactSpace E]
    (hp : IsQuotientCoveringMap p H) {K : Set B} (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
  choose e he using hp.surjective
  choose C hC hCn using fun b : B => exists_compact_mem_nhds (e b)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun b => p '' C b) fun b _ => by
    have h := hp.isOpenQuotientMap.isOpenMap.image_mem_nhds (hCn b)
    rwa [he] at h
  have := hp.toContinuousConstSMul
  refine IsCompact.of_isClosed_subset
    (t.finite_toSet.isCompact_biUnion fun b _ => isCompact_iUnion fun g : H =>
      (hC b).image (continuous_const_smul g)) (hK.isClosed.preimage p.continuous) fun x hx => ?_
  obtain ⟨b, hb, y, hy, hyx⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hyx.symm
  exact mem_iUnion₂.2 ⟨b, hb, mem_iUnion.2 ⟨g, y, hy, hg⟩⟩

include hp in
/-- The pull-back of a cocycle with compact support has compact support. -/
theorem cochainMap_quotient_mem [T2Space B] [LocallyCompactSpace E] {k : ℕ}
    {θ : singularCochain B ℚ k} (hθ : θ ∈ compactSupportCocycles (univ : Set B) k) :
    singularCochainMap ℚ ℚ k p θ ∈ compactSupportCocycles (univ : Set E) k := by
  obtain ⟨⟨K, hK, -, hθK⟩, hδ⟩ := hθ
  exact mem_compactSupportCocycles.2 ⟨⟨p ⁻¹' K, isCompact_preimage_quotient hp hK, subset_univ _,
    IsVanishingOn.singularCochainMap ℚ p hθK⟩, by
    rw [← singularCochainMap_singularCoboundary, show singularCoboundary ℚ B ℚ k θ = 0 from hδ,
      map_zero]⟩

include hp in
/-- **The pairing upstairs is `|H|` times the pairing downstairs.** -/
theorem cupPairing_quotient [T2Space B] [T2Space E] [LocallyCompactSpace E]
    {O : singularChain B n → B → Prop} (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n)
    {ψ : singularCochain B ℚ j} (hψ : ψ ∈ singularCocyclesB ℚ B ℚ j)
    {θ : singularCochain B ℚ q} (hθ : θ ∈ compactSupportCocycles (univ : Set B) q) :
    Oriented.cupPairing (pullbackOrientation p O) univ (singularCochainMap ℚ ℚ j p ψ)
        (singularCochainMap ℚ ℚ q p θ) =
      (Fintype.card H : ℚ) * Oriented.cupPairing O univ ψ θ := by
  obtain ⟨a, b, hab, -⟩ := exists_isCocycleCover_quotient hp
  obtain ⟨⟨K, hK, -, hθK⟩, hδ⟩ := hθ
  have hδ' : singularCoboundary ℚ B ℚ q θ = 0 := hδ
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hK
  have hmem : ∀ {Z : Type} [TopologicalSpace Z] (c : singularChain Z n),
      c ∈ singularChainsIn Z univ n := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  rw [Oriented.cupPairing_eq (hO.pullback hp.isCoveringMap.isLocalHomeomorph) isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact (singularCocycleMap ℚ ℚ j p ⟨ψ, hψ⟩).2)
      (by rw [← singularCochainMap_singularCoboundary, hδ', map_zero])
      (isCompact_preimage_quotient hp hK) (subset_univ _)
      (IsVanishingOn.singularCochainMap ℚ p hθK) (hmem _)
      (hab.isOrientedFundamentalChain_liftChain hp.isCoveringMap hO hz),
    Oriented.cupPairing_eq hO isOpen_univ hjq (by rw [cocyclesOn_univ]; exact hψ) hδ' hK
      (subset_univ _) hθK (hmem _) hz,
    ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq (R := ℚ)]
  generalize cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ θ = χ
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hab.liftChain_single, map_zsmul, map_zsmul, map_sum, map_sum, Finsupp.linearCombination_single]
  rw [Finset.sum_congr rfl fun g _ => by
    rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul,
      (hab.liftSimplex_spec σ g).1]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_additive]
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  ring

end CassonGordon
