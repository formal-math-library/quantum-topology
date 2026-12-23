/-
Projecting one-chains to one-cycles along paths from a base point.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.UniversalCoefficient

/-!
# The cycles are a summand of the one-chains

In a path-connected space a choice of paths from a base point projects the one-chains onto the
one-cycles.  Hence a one-cochain that vanishes on cycles is a coboundary, and a two-cochain on
`Y` that vanishes on cycles pulls back to a coboundary along every map that sends all one-cycles
to boundaries.

## Main results

* `CassonGordon.exists_cycle_retraction`.
* `CassonGordon.exists_coboundary_eq_of_forall_cycle`.
* `CassonGordon.exists_coboundary_eq_pullback`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- The boundary of the simplex of a path. -/
theorem singularChainBoundary_ofPath {a b : X} (γ : Path a b) :
    singularChainBoundary X 1 (Finsupp.single (SingularSimplex.ofPath γ) 1) =
      Finsupp.single (SingularSimplex.vertexAt b) 1 -
        Finsupp.single (SingularSimplex.vertexAt a) 1 := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath]
  simp [sub_eq_add_neg]

variable [PathConnectedSpace X]

/-- **A projection of the one-chains onto the cycles.**  It moves a chain by paths from a base
point to the vertices of its boundary. -/
theorem exists_cycle_retraction (x₀ : X) :
    ∃ L : singularChain X 0 →ₗ[ℤ] singularChain X 1, ∀ c : singularChain X 1,
      singularChainBoundary X 1 (c - L (singularChainBoundary X 1 c)) = 0 := by
  let L : singularChain X 0 →ₗ[ℤ] singularChain X 1 := Finsupp.linearCombination ℤ fun v =>
    Finsupp.single (SingularSimplex.ofPath (PathConnectedSpace.somePath x₀
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v))) 1
  let ε : singularChain X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => (1 : ℤ)
  have hL : ∀ d : singularChain X 0, singularChainBoundary X 1 (L d) =
      d - Finsupp.single (SingularSimplex.vertexAt x₀) (ε d) := fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, Finsupp.single_add]; abel
    | single v r =>
      rw [show L (Finsupp.single v r) = r • L (Finsupp.single v 1) by
          rw [← map_zsmul, Finsupp.smul_single_one], map_zsmul]
      simp only [L, ε, Finsupp.linearCombination_single, one_smul]
      refine (congrArg (r • ·) (singularChainBoundary_ofPath (PathConnectedSpace.somePath x₀
        (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v : X)))).trans ?_
      rw [smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one, smul_eq_mul, mul_one]
      exact congrArg (fun a => Finsupp.single a r - _)
        (SingularSimplex.vertexAt_toSSetObj₀Equiv v)
  refine ⟨L, fun c => ?_⟩
  have hε : ε (singularChainBoundary X 1 c) = 0 := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single s r =>
      rw [singularChainBoundary_single_succ, Fin.sum_univ_two]
      simp [ε]
  rw [map_sub, hL, hε, Finsupp.single_zero, sub_zero, sub_self]

/-- A one-cochain that vanishes on every cycle is a coboundary. -/
theorem exists_coboundary_eq_of_forall_cycle {A : Type} [AddCommGroup A]
    (φ : singularCochain X A 1)
    (h : ∀ z, singularChainBoundary X 1 z = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    ∃ ψ : singularCochain X A 0, singularCoboundary ℤ X A 0 ψ = φ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨L, hL⟩ := exists_cycle_retraction x₀
  let ψ : singularCochain X A 0 := fun v => Finsupp.linearCombination ℤ φ (L (Finsupp.single v 1))
  refine ⟨ψ, funext fun σ => ?_⟩
  have hψ : Finsupp.linearCombination ℤ ψ =
      (Finsupp.linearCombination ℤ φ).comp L := Finsupp.lhom_ext fun v r => by
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply, ← Finsupp.smul_single_one v r,
      map_smul, map_smul]
  have h0 := h _ (hL (Finsupp.single σ 1))
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at h0
  rw [h0, ← LinearMap.comp_apply, ← hψ, ← linearCombination_singularCoboundary_eq (R := ℤ),
    Finsupp.linearCombination_single, one_smul]

/-- **Pulling back classes of degree two.**  A two-cochain that vanishes on the cycles pulls back
to a coboundary along a map that sends every one-cycle to a boundary. -/
theorem exists_coboundary_eq_pullback {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (η : singularCochain Y ℤ 2)
    (hη : ∀ z, singularChainBoundary Y 2 z = 0 → Finsupp.linearCombination ℤ η z = 0)
    (hf : ∀ c, singularChainBoundary X 1 c = 0 →
      ∃ B, singularChainBoundary Y 2 B = singularChainPush 1 f c) :
    ∃ g : singularCochain X ℤ 1,
      singularCoboundary ℤ X ℤ 1 g = singularCochainMap ℤ ℤ 2 f η := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨L, hL⟩ := exists_cycle_retraction x₀
  choose B hB using fun s => hf _ (hL (Finsupp.single s 1))
  refine ⟨fun s => Finsupp.linearCombination ℤ η (B s), funext fun σ => ?_⟩
  let W : singularChain X 1 →ₗ[ℤ] singularChain Y 2 := Finsupp.linearCombination ℤ B
  have hW : ∀ c, singularChainBoundary Y 2 (W c) =
      singularChainPush 1 f (c - L (singularChainBoundary X 1 c)) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, map_sub, ha, hb]; abel
    | single s r =>
      simp only [W, Finsupp.linearCombination_single, map_zsmul, hB]
      rw [← map_zsmul, smul_sub, ← map_zsmul, ← map_zsmul, Finsupp.smul_single_one]
  have hcomp : ∀ c : singularChain X 1, Finsupp.linearCombination ℤ
      (fun s => Finsupp.linearCombination ℤ η (B s)) c =
        Finsupp.linearCombination ℤ η (W c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single s r => simp only [W, Finsupp.linearCombination_single, map_zsmul]
  have key := hη (W (singularChainBoundary X 2 (Finsupp.single σ 1)) -
    singularChainPush 2 f (Finsupp.single σ 1)) (by
      rw [map_sub, hW, singularChainBoundary_singularChainBoundary_succ, map_zero, sub_zero,
        singularChainBoundary_singularChainPush, sub_self])
  rw [map_sub, sub_eq_zero, ← hcomp, ← linearCombination_singularCoboundary_eq (R := ℤ),
    Finsupp.linearCombination_single, one_smul, ← linearCombination_singularCochainMap_eq (R := ℤ),
    Finsupp.linearCombination_single, one_smul] at key
  exact key

end CassonGordon

end
