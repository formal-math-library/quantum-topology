import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.ChainPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible

open DijkgraafWitten Real

noncomputable section

namespace DijkgraafWittenChainPairingSanity

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {G A : Type*} [Group G] [AddCommGroup A]

/-- On one continuous simplex with multiplicity `m` the pairing is
`m • α(ρ g₀₁, ρ g₁₂, ρ g₂₃)`. -/
theorem chainPairing_single (α : (Fin 3 → G) → A) (ρ : FundamentalGroup.Concat M x₀ →* G)
    (p : ∀ x, Path x₀ x) {σ : (Fin 3 → ℝ) → M} (hσ : Continuous σ) (m : ℤ) :
    chainPairing α ρ p (Finsupp.single σ m) =
      m • α ![ρ (edgeHolonomy p hσ 0 1), ρ (edgeHolonomy p hσ 1 2),
        ρ (edgeHolonomy p hσ 2 3)] := by
  rw [chainPairing, Finsupp.sum_single_index (by simp), dif_pos hσ]

/-- A map that is not continuous contributes `0`, whatever its multiplicity. -/
theorem chainPairing_single_of_not_continuous (α : (Fin 3 → G) → A)
    (ρ : FundamentalGroup.Concat M x₀ →* G) (p : ∀ x, Path x₀ x) {σ : (Fin 3 → ℝ) → M}
    (hσ : ¬ Continuous σ) (m : ℤ) : chainPairing α ρ p (Finsupp.single σ m) = 0 := by
  rw [chainPairing, Finsupp.sum_single_index (by simp), dif_neg hσ]

/-- The pairing is additive in the chain: multiplicities count, with their signs. -/
theorem chainPairing_add (α : (Fin 3 → G) → A) (ρ : FundamentalGroup.Concat M x₀ →* G)
    (p : ∀ x, Path x₀ x) (c c' : ((Fin 3 → ℝ) → M) →₀ ℤ) :
    chainPairing α ρ p (c + c') = chainPairing α ρ p c + chainPairing α ρ p c' := by
  unfold chainPairing
  refine Finsupp.sum_add_index' (fun σ ↦ by simp) fun σ m n ↦ ?_
  split_ifs <;> simp [add_smul]

/-- Along the edges of one simplex the edge holonomies compose, `g_{ij} g_{jk} = g_{ik}` in
`π₁(M, x₀)` (field convention: first `g_{ij}`, then `g_{jk}`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition A.5. -/
theorem edgeHolonomy_mul (p : ∀ x, Path x₀ x) {σ : (Fin 3 → ℝ) → M} (hσ : Continuous σ)
    (i j k : Fin 4) :
    edgeHolonomy p hσ i j * edgeHolonomy p hσ j k = edgeHolonomy p hσ i k := by
  let σc : C(Fin 3 → ℝ, M) := ⟨σ, hσ⟩
  let seg : ∀ a b : Fin 4, Path (tetraVertex a) (tetraVertex b) := fun a b ↦
    { toFun := fun s ↦ (1 - (s : ℝ)) • tetraVertex a + (s : ℝ) • tetraVertex b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hseg : ∀ a b, edgePath hσ a b = (seg a b).map hσ := fun a b ↦ rfl
  have hflat : ((edgePath hσ i j).trans (edgePath hσ j k)).Homotopic (edgePath hσ i k) := by
    rw [hseg, hseg, hseg, ← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map σc
  rw [edgeHolonomy, edgeHolonomy, edgeHolonomy, FundamentalGroup.Concat.mk_mul_mk]
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath (Quotient.sound ?_))
  refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_
  refine Path.Homotopic.hcomp (Path.Homotopic.refl _) ?_
  refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_
  have h1 : ((p (σ (tetraVertex j))).symm.trans ((p (σ (tetraVertex j))).trans
      ((edgePath hσ j k).trans (p (σ (tetraVertex k))).symm))).Homotopic
        ((edgePath hσ j k).trans (p (σ (tetraVertex k))).symm) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans _⟩)
        (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.reflTrans _⟩)
  refine (Path.Homotopic.hcomp (Path.Homotopic.refl _) h1).trans ?_
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
    (Path.Homotopic.hcomp hflat (Path.Homotopic.refl _))

/-- The zero cochain pairs to `0` with every chain. -/
theorem chainPairing_zero (ρ : FundamentalGroup.Concat M x₀ →* G) (p : ∀ x, Path x₀ x)
    (c : ((Fin 3 → ℝ) → M) →₀ ℤ) : chainPairing (0 : (Fin 3 → G) → A) ρ p c = 0 := by
  unfold chainPairing
  simp

/-- The simplex `t ↦ e^{2πi t₀}` of the circle, with all vertices at `1` and paths `p` with
`p 1` constant: its edges `0 → 1`, `1 → 2`, `2 → 3` carry the winding loop `ℓ : s ↦ e^{2πis}`,
its inverse and the constant loop, so the pairing is `m • α(ρ[ℓ], ρ[ℓ]⁻¹, 1)`. -/
theorem chainPairing_circle (α : (Fin 3 → G) → A) (ρ : FundamentalGroup.Concat Circle 1 →* G)
    (p : ∀ x : Circle, Path 1 x) (hp : p 1 = Path.refl 1) (m : ℤ) :
    let ℓ : Path (1 : Circle) 1 :=
      ⟨⟨fun s : unitInterval ↦ Circle.exp (2 * π * s), by fun_prop⟩, by simp, by simp⟩
    chainPairing α ρ p (Finsupp.single (fun t : Fin 3 → ℝ ↦ Circle.exp (2 * π * t 0)) m) =
      m • α ![ρ (FundamentalGroup.Concat.mk ℓ), (ρ (FundamentalGroup.Concat.mk ℓ))⁻¹, 1] := by
  intro ℓ
  have hσ : Continuous fun t : Fin 3 → ℝ ↦ Circle.exp (2 * π * t 0) := by fun_prop
  have key : ∀ (y z : Circle) (hy : y = 1) (hz : z = 1) (e : Path y z),
      FundamentalGroup.Concat.mk ((p y).trans (e.trans (p z).symm)) =
        FundamentalGroup.Concat.mk (e.cast hy.symm hz.symm) := by
    intro y z hy hz e
    subst hy
    subst hz
    rw [hp, Path.refl_symm, Path.cast_rfl_rfl]
    exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath (Quotient.sound
      ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl e)⟩))
  have h01 : edgeHolonomy p hσ 0 1 = FundamentalGroup.Concat.mk ℓ := by
    rw [edgeHolonomy, key _ _ (by simp [tetraVertex]) (by simp [tetraVertex])]
    congr 1
    refine Path.ext (funext fun s ↦ ?_)
    show Circle.exp (2 * π * (((1 - (s : ℝ)) • tetraVertex 0 + (s : ℝ) • tetraVertex 1) 0)) =
      Circle.exp (2 * π * s)
    simp [tetraVertex]
  have h12 : edgeHolonomy p hσ 1 2 = (FundamentalGroup.Concat.mk ℓ)⁻¹ := by
    rw [edgeHolonomy, key _ _ (by simp [tetraVertex]) (by simp [tetraVertex]),
      FundamentalGroup.Concat.inv_mk]
    congr 1
    refine Path.ext (funext fun s ↦ ?_)
    show Circle.exp (2 * π * (((1 - (s : ℝ)) • tetraVertex 1 + (s : ℝ) • tetraVertex 2) 0)) =
      Circle.exp (2 * π * ((unitInterval.symm s : unitInterval) : ℝ))
    simp [tetraVertex]
  have h23 : edgeHolonomy p hσ 2 3 = 1 := by
    rw [edgeHolonomy, key _ _ (by simp [tetraVertex]) (by simp [tetraVertex]),
      FundamentalGroup.Concat.one_eq_mk_refl]
    congr 1
    refine Path.ext (funext fun s ↦ ?_)
    show Circle.exp (2 * π * (((1 - (s : ℝ)) • tetraVertex 2 + (s : ℝ) • tetraVertex 3) 0)) =
      (1 : Circle)
    simp [tetraVertex]
  rw [chainPairing_single α ρ p hσ m, h01, h12, h23, map_inv, map_one]

end DijkgraafWittenChainPairingSanity
