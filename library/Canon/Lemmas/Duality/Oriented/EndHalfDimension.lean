/-
The classes of a compact manifold which extend over an open manifold having it as an end make up
at least half of the middle cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Duality.Oriented.EndLagrangian.Basic
import Canon.Lemmas.Duality.Oriented.EndLagrangian

/-!
# Half lives

Let `V` be a compact oriented manifold of dimension `n = k + k` and `M` an oriented manifold of
dimension `n + 1` having `V` as an end.  Nothing is asked of the parity of `k`, of the components
of `V` or of the two orientations.  A class of `V` which is orthogonal to the restrictions of the
classes of `M`, multiplied by the locally constant factor which compares the orientations,
extends over `M`; as the pairing of `V` has no kernel, the classes which extend fill at least half
of `H^k(V; ℚ)`.

## Main results

* `AlgebraicTopology.End.finrank_le_two_mul_finrank_restrictionClasses`.
-/

open CategoryTheory Simplicial Opposite Set Topology Module

noncomputable section

namespace AlgebraicTopology

section Scale

variable {X : Type} [TopologicalSpace X] {μ : X → ℚ}

/-- Multiplication of rational classes by a locally constant factor. -/
theorem exists_linearMap_scaleCochain (hμ : IsLocallyConstant μ) (k : ℕ) :
    ∃ f : singularCohomologyB ℚ X ℚ k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k,
      ∀ (φ : singularCochain X ℚ k) (hφ : φ ∈ singularCocyclesB ℚ X ℚ k),
        f (cocycleClass hφ) = cocycleClass (scaleCochain_mem_singularCocycles hμ hφ) := by
  let g : singularCocyclesB ℚ X ℚ k →ₗ[ℚ] singularCocyclesB ℚ X ℚ k :=
    { toFun := fun φ => ⟨scaleCochain μ φ.1, scaleCochain_mem_singularCocycles hμ φ.2⟩
      map_add' := fun φ ψ => Subtype.ext (scaleCochain_add (μ := μ) φ.1 ψ.1)
      map_smul' := fun r φ => Subtype.ext (scaleCochain_smul (μ := μ) r φ.1) }
  let s : singularCocyclesB ℚ X ℚ k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k :=
    ((singularCoboundariesB ℚ X ℚ k).submoduleOf (singularCocyclesB ℚ X ℚ k)).mkQ.comp g
  refine ⟨Submodule.liftQ _ s fun φ hφ => ?_, fun φ hφ => rfl⟩
  refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  show scaleCochain μ φ.1 ∈ singularCoboundariesB ℚ X ℚ k
  cases k with
  | zero =>
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℚ).1 hφ
    rw [h0]
    exact (Submodule.mem_bot ℚ).2 (funext fun σ => mul_zero _)
  | succ i =>
    obtain ⟨η, hη⟩ := hφ
    exact ⟨scaleCochain μ η, by rw [singularCoboundary_scaleCochain hμ, hη]; rfl⟩

end Scale

namespace End

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M] {β : C(ℝ × V, M)}
  (hβ : IsOpenEmbedding β) [T2Space M] [T2Space V] [CompactSpace V] {n k : ℕ}
  {O : singularChain V n → V → Prop} {O' : singularChain M (n + 1) → M → Prop}

include hβ in
/-- **Half lives.**  The classes of `V` which extend over `M` have at least half the dimension of
`H^k(V; ℚ)`. -/
theorem finrank_le_two_mul_finrank_restrictionClasses (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) (hk : k + k = n)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ) :
    finrank ℚ (singularCohomologyB ℚ V ℚ k) ≤ 2 * finrank ℚ (restrictionClasses β k) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  obtain ⟨μ, hμ, -, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  obtain ⟨f, hf⟩ := exists_linearMap_scaleCochain hμ k
  have hv : ∀ χ : singularCochain V ℚ k, IsVanishingOn χ (univ : Set V)ᶜ := fun χ => by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  set i := slice β (-1) with hi
  have hres : ∀ {φ : singularCochain M ℚ k}, φ ∈ singularCocyclesB ℚ M ℚ k →
      singularCochainMap ℚ ℚ k i φ ∈ singularCocyclesB ℚ V ℚ k := fun hφ => by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hφ, map_zero]
  -- what is orthogonal to the scaled restrictions extends
  have hle : (Oriented.selfPairing hO hk).orthogonal ((restrictionClasses β k).map f) ≤
      restrictionClasses β k := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq x
    obtain ⟨χ, hχd, hχ, -⟩ := exists_spread hβ hb
    have hcs : singularCoboundary ℚ M ℚ k χ ∈ compactSupportCocycles (univ : Set M) (k + 1) :=
      ⟨⟨(band β)ᶜ, hcpt, subset_univ _, by rwa [compl_compl]⟩,
        singularCoboundary_sq_apply ℚ M ℚ k χ⟩
    have hkn : k + (k + 1) = n + 1 := by omega
    have hpair : ∀ ψ ∈ cocyclesOn (univ : Set M) k,
        Oriented.cupPairing O' univ ψ (singularCoboundary ℚ M ℚ k χ) = 0 := by
      intro ψ hψ
      have hψ' : ψ ∈ singularCocyclesB ℚ M ℚ k := by rwa [← cocyclesOn_univ]
      rw [Oriented.cupPairing_eq hO' isOpen_univ hkn hψ hcs.2 hcpt (subset_univ _)
        (by rw [compl_compl]; exact hχd) ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
      have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
        (show n + 1 = k + k + 1 by omega) ψ χ z
      rw [LinearMap.mem_ker.1 hψ', map_zero, LinearMap.zero_apply, linearCombination_zero_cochain,
        zero_add] at h
      have h0 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) k k n ψ χ)
          (singularChainBoundary M (n + 1) z) = 0 := by
        rw [← hcz, linearCombination_cup_spread (show n = k + k from hk.symm)
          (LinearMap.mem_ker.1 hψ') hb hχ hc]
        have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) k k n (singularCochainMap ℚ ℚ k i ψ) b ∈
            singularCocyclesB ℚ V ℚ n := by
          subst hk
          exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) (hres hψ') hb
        rw [hkey _ hcup z₀ hz₀, ← cochainCupAux_scaleCochain hμ,
          ← Oriented.selfPairing_mk_eq hO hk (scaleCochain_mem_singularCocycles hμ (hres hψ')) hb
            isCompact_univ (hv _) hz₀, ← hf _ (hres hψ')]
        exact hx _ (Submodule.mem_map_of_mem ⟨cocycleClass hψ', rfl⟩)
      exact (smul_eq_zero.1 (h.symm.trans h0)).resolve_left (pow_ne_zero _ (by norm_num))
    have hcob : singularCoboundary ℚ M ℚ k χ ∈ compactSupportCoboundaries univ (k + 1) := by
      by_contra hnot
      obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
      obtain ⟨ψ, hψ, hψl⟩ :=
        (Oriented.isPoincareDualityOn_univ hO' (Nat.succ_ne_zero n)).exists_cupPairing_eq hkn l
          fun φ hφ => by
            rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
            exact Submodule.mem_map_of_mem hφ
      exact hl ((hψl _ hcs).symm.trans (hpair ψ hψ))
    obtain ⟨η, hη, hdη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
    exact mem_restrictionClasses_of_coboundary hβ hclosed hb hχ hη
      (by rw [map_sub, hdη, sub_self])
  -- count dimensions
  have hker : LinearMap.ker (Oriented.selfPairing hO hk) = ⊥ := (Submodule.eq_bot_iff _).2
    fun x hx => Oriented.eq_zero_of_selfPairing hO hn hk fun y => by
      rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := Oriented.selfPairing hO hk) ((restrictionClasses β k).map f)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le f (restrictionClasses β k)
  rw [hker, inf_bot_eq, finrank_bot] at h
  omega

end End

end AlgebraicTopology
