/-
The signature of a cup form on a relative cohomology that one cycle detects.
-/
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Manifold.SignaturePoint
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# A cup form of rank one

Let `g` be a cycle of degree `m` of a space `X` such that a nonzero multiple of every relative
`m`-cycle of the pair `(X, S)` is homologous, relative to `S`, to a multiple of `g`.  By the
universal coefficient theorem the real relative cohomology of degree `m` is then at most a
line, on which the value on `g` is a coordinate.  A quadratic form on it that takes a negative
value is therefore negative definite, and its signature is `-1`.

* `AlgebraicTopology.relativeCohomology.evalChain_injective_of_forall_homologousRel`: the
  value on `g` is injective on the real relative cohomology.
* `AlgebraicTopology.sigPos_sub_sigNeg_eq_neg_one`: the quadratic form given by the cup
  squares of relative cocycles, evaluated on a chain `z`, has signature `-1` as soon as
  one cup square has a negative value on `z`.
-/

open CategoryTheory Simplicial Opposite Module

namespace AlgebraicTopology

universe u

/-- **A cycle that generates the relative cycles rationally detects the real relative
classes.**  Let `g` be a relative `m`-cycle of `(X, S)` such that a nonzero multiple of every
relative `m`-cycle is homologous, relative to `S`, to a multiple of `g`.  Then a real relative
cohomology class of degree `m` that takes the value zero on `g` is zero. -/
theorem relativeCohomology.evalChain_injective_of_forall_homologousRel {X : Type u}
    [TopologicalSpace X] {S : Set X} {m : ℕ} (g : singularChain X m)
    (hg : singularChainBoundary X m g ∈ singularChainsIn X S (m - 1))
    (hgen : ∀ c : singularChain X m,
      singularChainBoundary X m c ∈ singularChainsIn X S (m - 1) →
        ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel S (n • c) (k • g)) :
    Function.Injective (relativeCohomology.evalChain ℝ ℝ g hg) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relativeCohomology.evalChain_mk] at hx
  have hφS : IsVanishingOn (φ : singularCochain X ℝ m) S :=
    mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 φ.2).1
  have hφδ : singularCoboundary ℝ X ℝ m (φ : singularCochain X ℝ m) = 0 :=
    mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2
  have hvan : ∀ c ∈ relativeCycles X S m,
      Finsupp.linearCombination ℤ (φ : singularCochain X ℝ m) c = 0 := by
    intro c hc
    obtain ⟨n, k, hn, h⟩ := hgen c hc
    have h1 := HomologousRel.linearCombination_eq (R := ℝ) hφS hφδ h
    rw [map_zsmul, map_zsmul, hx, smul_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_left hn
  rw [Submodule.Quotient.mk_eq_zero]
  change (φ : singularCochain X ℝ m) ∈ relativeCoboundaries ℝ X ℝ S m
  cases m with
  | zero =>
    rw [eq_zero_of_forall_relativeCycles hvan]
    exact Submodule.zero_mem _
  | succ m' =>
    obtain ⟨χ, hχ, hδ⟩ :=
      exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ) hvan
    exact ⟨χ, mem_relativeCochains_iff_forall.2 hχ, hδ⟩

/-- **The signature of a cup form of rank one.**  Let `Q` be a quadratic form on the real
relative cohomology of degree `m` of `(X, S)` whose value on the class of a relative cocycle
`φ` is the value of the cup square of `φ` on a chain `z`.  Suppose that a cycle `g` generates
the relative `m`-cycles rationally: a nonzero multiple of every relative cycle is homologous,
relative to `S`, to a multiple of `g`.  If the cup square of some relative cocycle `κ` has a
negative value on `z`, then `Q` has one negative square and no positive one. -/
theorem sigPos_sub_sigNeg_eq_neg_one {X : Type} [TopologicalSpace X] {S : Set X} {m : ℕ}
    {z : singularChain X (m + m)} (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S m, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z)
    (g : singularChain X m) (hg : singularChainBoundary X m g = 0)
    (hgen : ∀ c : singularChain X m,
      singularChainBoundary X m c ∈ singularChainsIn X S (m - 1) →
        ∃ n k : ℤ, n ≠ 0 ∧ HomologousRel S (n • c) (k • g))
    (κ : relativeCocycles ℝ X ℝ S m)
    (hκ : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m κ.1 κ.1) z < 0) :
    (sigPos Q : ℤ) - (sigNeg Q : ℤ) = -1 := by
  have hgS : singularChainBoundary X m g ∈ singularChainsIn X S (m - 1) := by
    rw [hg]
    exact Submodule.zero_mem _
  have hinj := relativeCohomology.evalChain_injective_of_forall_homologousRel g hgS hgen
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S m) :=
    FiniteDimensional.of_injective _ hinj
  have hle : finrank ℝ (relativeCohomology ℝ X ℝ S m) ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [finrank_self] at h
  have hneg : Q (Submodule.Quotient.mk κ) < 0 := by
    rw [hQ]
    exact hκ
  have hQκ : Q (Submodule.Quotient.mk κ) ≠ 0 := hneg.ne
  have hκ0 : (Submodule.Quotient.mk κ : relativeCohomology ℝ X ℝ S m) ≠ 0 := fun h =>
    hQκ (by rw [h, map_zero])
  have hge : 0 < finrank ℝ (relativeCohomology ℝ X ℝ S m) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hκ0⟩
  have h1 : finrank ℝ (relativeCohomology ℝ X ℝ S m) = 1 := by omega
  have hℓκ : relativeCohomology.evalChain ℝ ℝ g hgS (Submodule.Quotient.mk κ) ≠ 0 := fun h =>
    hκ0 (hinj (by rw [h, map_zero]))
  have hQx : ∀ x : relativeCohomology ℝ X ℝ S m, Q x =
      (relativeCohomology.evalChain ℝ ℝ g hgS x /
        relativeCohomology.evalChain ℝ ℝ g hgS (Submodule.Quotient.mk κ)) ^ 2 *
          Q (Submodule.Quotient.mk κ) := by
    intro x
    have hx : x = (relativeCohomology.evalChain ℝ ℝ g hgS x /
        relativeCohomology.evalChain ℝ ℝ g hgS (Submodule.Quotient.mk κ)) •
          (Submodule.Quotient.mk κ : relativeCohomology ℝ X ℝ S m) :=
      hinj (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓκ])
    conv_lhs => rw [hx]
    rw [QuadraticMap.map_smul, smul_eq_mul]
    ring
  have hsq : ∀ x : relativeCohomology ℝ X ℝ S m, x ≠ 0 →
      0 < (relativeCohomology.evalChain ℝ ℝ g hgS x /
        relativeCohomology.evalChain ℝ ℝ g hgS (Submodule.Quotient.mk κ)) ^ 2 := by
    intro x hx
    have hℓx : relativeCohomology.evalChain ℝ ℝ g hgS x ≠ 0 := fun h =>
      hx (hinj (by rw [h, map_zero]))
    positivity
  have hpd : (-Q).PosDef := by
    intro x hx
    rw [neg_apply, hQx x, neg_pos]
    exact mul_neg_of_pos_of_neg (hsq x hx) hneg
  have h := QuadraticForm.sigPos_sub_sigNeg_of_posDef hpd
  rw [sigPos_neg, sigNeg_neg, h1] at h
  omega

end AlgebraicTopology
