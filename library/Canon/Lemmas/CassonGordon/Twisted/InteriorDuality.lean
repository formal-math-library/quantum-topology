/-
Relative cocycles orthogonal to all relative cocycles.
-/
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Duality.RelativeRationalClasses

/-!
# The radical of a relative cup product

Let `S` be a closed subset of a space `X` with a neighbourhood deforming onto it, let the identity
of `X` be homotopic to a map into the complement of `S`, let that complement be an oriented
manifold and let the chain `z` restrict to its fundamental chains.  A rational relative cocycle
whose cup products with the relative cocycles of the complementary degree all vanish on `z` is
zero on the cycles of `X`.

## Main results

* `Knot.CassonGordon.linearCombination_eq_zero_of_forall_cup_eq_zero`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace Knot.CassonGordon

variable {X : Type} [TopologicalSpace X] [T2Space X] {S N : Set X} {n : ℕ}

/-- **A relative class orthogonal to all is zero absolutely.** -/
theorem linearCombination_eq_zero_of_forall_cup_eq_zero (hS : IsClosed S) (hSN : S ⊆ N)
    (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (P : C(unitInterval × X, X))
    (hP0 : ∀ x, P (0, x) = x) (hP1 : ∀ x, P (1, x) ∉ S) (hn : n ≠ 0)
    {O : singularChain (Sᶜ : Set X) n → (Sᶜ : Set X) → Prop} (hO : IsOrientation O)
    {z : singularChain X n} (hzS : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hz : ∀ K : Set (Sᶜ : Set X), IsCompact K → ∃ c, IsOrientedFundamentalChain O K c ∧
      HomologousRel (Subtype.val '' K)ᶜ z (singularChainPush n (subsetInclusion Sᶜ) c))
    {j q : ℕ} (hjq : j + 1 + q = n) {ψ : singularCochain X ℚ (j + 1)}
    (hψS : IsVanishingOn ψ S) (hψd : singularCoboundary ℚ X ℚ (j + 1) ψ = 0)
    (hpair : ∀ Ψ : singularCochain X ℚ q, IsVanishingOn Ψ S → singularCoboundary ℚ X ℚ q Ψ = 0 →
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (j + 1) q n ψ Ψ) z = 0)
    {c : singularChain X (j + 1)} (hc : singularChainBoundary X (j + 1) c = 0) :
    Finsupp.linearCombination ℤ ψ c = 0 := by
  classical
  subst hjq
  obtain ⟨η, hηS, hη⟩ := exists_isVanishingOn_sub_coboundary_of_deformation hSN H h0 h1 h1S hψS hψd
  set ψ' := ψ - singularCoboundary ℚ X ℚ j η with hψ'
  have hψ'd : singularCoboundary ℚ X ℚ (j + 1) ψ' = 0 := by
    rw [map_sub, hψd, singularCoboundary_sq_apply, sub_zero]
  set ι := subsetInclusion (Sᶜ : Set X)
  set ψM := singularCochainMap ℚ ℚ (j + 1) ι ψ'
  have hψM : ψM ∈ cocyclesOn (univ : Set (Sᶜ : Set X)) (j + 1) := by
    rw [cocyclesOn_univ]
    exact (singularCocycleMap ℚ ℚ (j + 1) ι ⟨ψ', hψ'd⟩).2
  -- the restriction to the complement pairs to zero with every cocycle with compact support
  have hzero : ψM ∈ coboundariesOn (univ : Set (Sᶜ : Set X)) (j + 1) := by
    refine (Oriented.isPoincareDualityOn_univ hO hn).mem_coboundariesOn hψM fun q' hq' φ hφ => ?_
    have hq : q' = q := by omega
    subst q'
    obtain ⟨⟨K, hK, -, hφK⟩, hφd⟩ := hφ
    obtain ⟨c', hc', hzc⟩ := hz K hK
    set K' : Set X := Subtype.val '' K
    have hK' : IsClosed K' := (hK.image continuous_subtype_val).isClosed
    have hKS : K' ⊆ Sᶜ := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    set Ψ₀ := extendByZero (Sᶜ : Set X) φ
    have hΨ₀K : IsVanishingOn Ψ₀ K'ᶜ := fun σ hσ => by
      by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ (Sᶜ : Set X)
      · show extendByZero _ φ σ = 0
        rw [extendByZero_apply_of_mem φ σ h]
        exact hφK _ fun t ht => hσ t ⟨_, ht, toMap_restrictSimplex σ h t⟩
      · exact dif_neg h
    have hΨ₀S : IsVanishingOn (singularCoboundary ℚ X ℚ q Ψ₀) (Sᶜ : Set X) := fun σ hσ => by
      have h := congrFun (singularCochainMap_singularCoboundary ℚ ℚ q ι Ψ₀)
        (restrictSimplex σ hσ)
      rw [show singularCochainMap ℚ ℚ q ι Ψ₀ = φ from
          funext (extendByZero_singularSimplexMap φ),
        show singularCoboundary ℚ _ ℚ q φ = 0 from hφd, singularCochainMap_apply] at h
      exact (congrArg _ (singularSimplexMap_restrictSimplex σ hσ)).symm.trans h
    obtain ⟨Ψ, hΨd, hΨS, hΨK⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) hS.isOpen_compl
      hK'.isOpen_compl Ψ₀ hΨ₀S (hΨ₀K.singularCoboundary ℚ)
    have huniv : (Sᶜ : Set X) ∪ K'ᶜ = univ := eq_univ_of_forall fun x =>
      or_iff_not_imp_right.2 fun h => hKS (not_not.1 h)
    rw [huniv, isVanishingOn_univ_iff] at hΨd
    have hΨK' : IsVanishingOn Ψ K'ᶜ := by simpa using hΨK.add hΨ₀K
    have hΨM : singularCochainMap ℚ ℚ q ι Ψ = φ := funext fun τ => by
      rw [singularCochainMap_apply, ← extendByZero_singularSimplexMap φ τ]
      exact sub_eq_zero.1 (hΨS _ fun t => (SingularSimplex.toMap τ t).2)
    have hcup : singularCoboundary ℚ X ℚ (j + 1 + q)
        (cochainCupAux (LinearMap.mul ℚ ℚ) (j + 1) q (j + 1 + q) ψ' Ψ) = 0 := by
      rw [singularCoboundary_cochainCupAux, hψ'd, hΨd]
      simp
    rw [Oriented.cupPairing_eq hO isOpen_univ rfl hψM hφd hK (subset_univ _) hφK
        ((mem_singularChainsIn_iff c').2 fun _ _ _ => mem_univ _) hc', ← hΨM,
      ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq,
      ← (hzc.linearCombination_eq (R := ℚ) (hΨK'.cochainCupAux_right _ _ _ _) hcup)]
    rw [hψ', map_sub, LinearMap.sub_apply, linearCombination_sub_cochain,
      hpair Ψ (hΨK'.mono fun x hx h => hKS h hx) hΨd, zero_sub, neg_eq_zero]
    have hd := singularCoboundary_cochainCupAux (X := X) (LinearMap.mul ℚ ℚ) j q η Ψ
    rw [hΨd, map_zero, smul_zero, add_zero] at hd
    have hw : IsVanishingOn (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) η Ψ) S :=
      hηS.cochainCupAux_left _ _ _ _
    have key : ∀ {N₁ N₂ : ℕ} (_ : N₁ = N₂) (z : singularChain X N₂),
        singularChainBoundary X N₂ z ∈ singularChainsIn X S (N₂ - 1) →
        N₁ = j + q + 1 →
        Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℚ ℚ) (j + 1) q N₂ (singularCoboundary ℚ X ℚ j η) Ψ) z =
          0 := by
      rintro N₁ _ rfl z hz rfl
      rw [← hd, linearCombination_singularCoboundary_eq]
      exact hw.linearCombination_eq_zero hz
    exact key (N₁ := j + 1 + q) rfl z hzS (by omega)
  -- cycles are pushed into the complement
  have hψ'c : Finsupp.linearCombination ℤ ψ' c = Finsupp.linearCombination ℤ ψ c := by
    rw [hψ', linearCombination_sub_cochain, linearCombination_singularCoboundary_eq, hc, map_zero,
      sub_zero]
  rw [← hψ'c]
  let g : C(X, (Sᶜ : Set X)) := ⟨fun x => ⟨P (1, x), hP1 x⟩,
    (P.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have h := linearCombination_singularChainPush_eq_of_homotopy P (T := univ) (fun _ => mem_univ _)
    (φ := ψ') (by rw [cocyclesOn_univ]; exact hψ'd) hc
  have hid : singularChainPush (j + 1) (ContinuousMap.id X) c = c :=
    (Finsupp.mapDomain_congr fun _ _ => rfl).trans Finsupp.mapDomain_id
  rw [show homotopySlice P 0 = ContinuousMap.id X from ContinuousMap.ext hP0, hid, show homotopySlice P 1 = ι.comp g from ContinuousMap.ext fun _ => rfl,
    singularChainPush_comp, ← linearCombination_singularCochainMap_eq (R := ℚ)] at h
  rw [← h]
  obtain ⟨η', hη'⟩ := mem_coboundariesOn_succ.1 hzero
  rw [isVanishingOn_univ_iff, sub_eq_zero] at hη'
  rw [show singularCochainMap ℚ ℚ (j + 1) ι ψ' = ψM from rfl, hη',
    linearCombination_singularCoboundary_eq, singularChainBoundary_singularChainPush, hc, map_zero,
    map_zero]

end Knot.CassonGordon
