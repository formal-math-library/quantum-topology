/-
Sums of series in the extension to holomorphic functions are limits in its natural topology.
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The natural topology of the extension to holomorphic functions

Let `A` be a finitely generated `ℂ`-algebra.  Its points are a closed subset of an affine space, and
the algebra `Ô(A)` of holomorphic functions on them has the topology of uniform convergence on
compact sets.  A finite module over it has the quotient topology of a surjection from a finite power
`Ô(A)ᵐ`, whatever the surjection.

In this topology a series in `Ô(A) ⊗[A] U`, with `U` finite over `A`, converges exactly when it has
a sum in the sense of `Algebra.HolomorphicExtension.SeriesSumsTo`, and to the same element
(`Algebra.HolomorphicExtension.seriesSumsTo_iff_tendsto`): partial sums that converge in the
quotient lift to a convergent sequence, as the quotient map is open.
-/

noncomputable section

open Filter Topology TensorProduct

/-- A convergent sequence lifts along an open surjection to a convergent sequence, if the limit of
the lift has a countable basis of neighbourhoods. -/
theorem IsOpenMap.exists_tendsto_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsOpenMap p) (hs : Function.Surjective p) {z : X} [(𝓝 z).IsCountablyGenerated]
    {S : ℕ → Y} (hS : Tendsto S atTop (𝓝 (p z))) :
    ∃ w : ℕ → X, (∀ n, p (w n) = S n) ∧ Tendsto w atTop (𝓝 z) := by
  classical
  obtain ⟨B, hB⟩ := (𝓝 z).exists_antitone_basis
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => S n ∈ p '' B k) n
  have hw : ∀ n, ∃ w, p w = S n ∧ (S n ∈ p '' B (K n) → w ∈ B (K n)) := fun n => by
    by_cases h : S n ∈ p '' B (K n)
    · obtain ⟨w, hw, e⟩ := h
      exact ⟨w, e, fun _ => hw⟩
    · obtain ⟨w, e⟩ := hs (S n)
      exact ⟨w, e, fun h' => absurd h' h⟩
  choose w hw hwB using hw
  refine ⟨w, hw, hB.toHasBasis.tendsto_right_iff.2 fun k _ => ?_⟩
  filter_upwards [hS.eventually_mem (hp.image_mem_nhds (hB.mem k)), eventually_ge_atTop k]
    with n hn hk
  exact hB.antitone (Nat.le_findGreatest hk hn)
    (hwB n (Nat.findGreatest_spec (P := fun k => S n ∈ p '' B k) hk hn))

namespace Algebra

/-! ### The points -/

variable (A : Type*) [CommRing A] [Algebra ℂ A]

/-- The topology of pointwise convergence on the complex points of `A`. -/
abbrev pointTopology : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  .induced (fun χ a => χ a) inferInstance

attribute [local instance] pointTopology

variable {A}

/-- The values of generators embed the points of `A` as a closed subset of an affine space. -/
theorem isClosedEmbedding_generators {m : ℕ} {p : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A}
    (hp : Function.Surjective p) :
    IsClosedEmbedding fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (p (.X i)) := by
  have hev : ∀ (χ : A →ₐ[ℂ] ℂ) (P : MvPolynomial (Fin m) ℂ),
      MvPolynomial.eval (fun i => χ (p (.X i))) P = χ (p P) := fun χ P => by
    have : (MvPolynomial.aeval fun i => χ (p (.X i))) = χ.comp p :=
      MvPolynomial.algHom_ext fun i => by simp
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun this P
  have hc : Continuous fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (p (.X i)) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_induced_dom
  refine ⟨⟨⟨le_antisymm hc.le_induced ?_⟩, fun χ ψ h => ?_⟩, ?_⟩
  · let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
      .induced (fun χ (i : Fin m) => χ (p (.X i))) inferInstance
    refine Continuous.le_induced (f := fun (χ : A →ₐ[ℂ] ℂ) a => χ a) (continuous_pi fun a => ?_)
    obtain ⟨P, rfl⟩ := hp a
    exact ((MvPolynomial.continuous_eval P).comp continuous_induced_dom).congr fun χ => hev χ P
  · refine AlgHom.ext fun a => ?_
    obtain ⟨P, rfl⟩ := hp a
    rw [← hev, ← hev]
    exact congrArg (fun v => MvPolynomial.eval v P) h
  · have : Set.range (fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (p (.X i))) =
        ⋂ P ∈ RingHom.ker p, {v | MvPolynomial.eval v P = 0} := by
      ext v
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨χ, rfl⟩ P hP
        rw [hev, show p P = 0 from hP, map_zero]
      · refine ⟨AlgHom.liftOfSurjective p hp (MvPolynomial.aeval v) fun P hP => ?_, ?_⟩
        · simpa [MvPolynomial.aeval_eq_eval] using h P hP
        · funext i
          rw [AlgHom.liftOfSurjective_apply, MvPolynomial.aeval_X]
    rw [this]
    exact isClosed_biInter fun P _ => isClosed_eq (MvPolynomial.continuous_eval P) continuous_const

instance instLocallyCompactSpacePoints [FiniteType ℂ A] : LocallyCompactSpace (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m, p, hp⟩ := FiniteType.iff_quotient_mvPolynomial''.1 ‹FiniteType ℂ A›
  exact (isClosedEmbedding_generators hp).locallyCompactSpace

instance instSigmaCompactSpacePoints [FiniteType ℂ A] : SigmaCompactSpace (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m, p, hp⟩ := FiniteType.iff_quotient_mvPolynomial''.1 ‹FiniteType ℂ A›
  exact (isClosedEmbedding_generators hp).sigmaCompactSpace

/-! ### The holomorphic functions -/

namespace holomorphicFunctions

/-- A holomorphic function is continuous. -/
theorem continuous_coe (f : holomorphicFunctions A) : Continuous f.1 := by
  refine continuous_iff_continuousAt.2 fun χ₀ => ?_
  obtain ⟨m, a, W, g, hW, hmem, hg, hfg⟩ := f.2 χ₀
  have ha : Continuous fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i) :=
    continuous_pi fun i => (continuous_apply (a i)).comp continuous_induced_dom
  refine ContinuousAt.congr (f := fun χ => g fun i => χ (a i))
    (ContinuousAt.comp (f := fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i)) (hg _ hmem).continuousAt
      ha.continuousAt) ?_
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with χ hχ
  exact (hfg χ hχ).symm

variable (A) in
/-- The holomorphic functions as continuous functions on the points. -/
def toContinuousMap : holomorphicFunctions A →+* C(A →ₐ[ℂ] ℂ, ℂ) where
  toFun f := ⟨f.1, continuous_coe f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (A) in
/-- The topology of the algebra of holomorphic functions: the compact-open topology, that is,
uniform convergence on compact sets of points. -/
abbrev compactOpen : TopologicalSpace (holomorphicFunctions A) :=
  .induced (toContinuousMap A) inferInstance

attribute [local instance] compactOpen

variable [FiniteType ℂ A]

instance instIsTopologicalRing : IsTopologicalRing (holomorphicFunctions A) where
  toContinuousAdd := continuousAdd_induced (toContinuousMap A)
  toContinuousMul := continuousMul_induced (toContinuousMap A)
  toContinuousNeg := (IsInducing.induced (toContinuousMap A)).continuousNeg fun f => map_neg _ f

instance instFirstCountableTopology : FirstCountableTopology (holomorphicFunctions A) :=
  (IsInducing.induced (toContinuousMap A)).firstCountableTopology

/-- Convergence of holomorphic functions is locally uniform convergence. -/
theorem tendsto_iff {f : ℕ → holomorphicFunctions A} {g : holomorphicFunctions A} :
    Tendsto f atTop (𝓝 g) ↔ TendstoLocallyUniformly (fun n => (f n).1) g.1 atTop := by
  rw [(IsInducing.induced (toContinuousMap A)).tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  rfl

end holomorphicFunctions

/-! ### Finite modules -/

namespace HolomorphicExtension

attribute [local instance] holomorphicFunctions.compactOpen

variable {U : Type*} [Ring U] [Algebra A U] {m : ℕ}

/-- The combinations of elements of `U` with holomorphic coefficients. -/
def combination (u : Fin m → U) :
    (Fin m → holomorphicFunctions A) →ₗ[holomorphicFunctions A] HolomorphicExtension A U :=
  Fintype.linearCombination _ fun j => 1 ⊗ₜ[A] u j

theorem combination_apply (u : Fin m → U) (c : Fin m → holomorphicFunctions A) :
    combination u c = ∑ j, c j ⊗ₜ[A] u j := by
  simp [combination, Fintype.linearCombination_apply, TensorProduct.smul_tmul']

theorem combination_surjective {u : Fin m → U} (hu : Submodule.span A (Set.range u) = ⊤) :
    Function.Surjective (combination (A := A) u) := fun y => by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ h h' =>
    obtain ⟨c, rfl⟩ := h
    obtain ⟨c', rfl⟩ := h'
    exact ⟨c + c', map_add _ _ _⟩
  | tmul f v =>
    obtain ⟨c, rfl⟩ :=
      (Submodule.mem_span_range_iff_exists_fun A).1 (hu ▸ Submodule.mem_top : v ∈ _)
    refine ⟨fun j => c j • f, ?_⟩
    rw [combination_apply, tmul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_tmul _ _ _

/-- **The sum of a series in `Ô(A) ⊗[A] U` is the limit of its partial sums** in the natural
topology of a finite module over the Fréchet algebra `Ô(A)`: the quotient topology of a surjection
`p` from a finite power of `Ô(A)`, for the compact-open topology of `Ô(A)`, which is uniform
convergence on compact sets of points. -/
theorem seriesSumsTo_iff_tendsto [FiniteType ℂ A] [Module.Finite A U]
    {p : (Fin m → holomorphicFunctions A) →ₗ[holomorphicFunctions A] HolomorphicExtension A U}
    (hp : Function.Surjective p) (x : ℕ → HolomorphicExtension A U)
    (y : HolomorphicExtension A U) :
    SeriesSumsTo x y ↔ Tendsto (fun N => ∑ n ∈ Finset.range N, x n) atTop
      (@nhds _ (.coinduced p (@Pi.topologicalSpace _ _ fun _ =>
        .induced (holomorphicFunctions.toContinuousMap A) ContinuousMap.compactOpen)) y) := by
  rw [← ModuleTopology.eq_coinduced_of_surjective hp]
  let _ : TopologicalSpace (HolomorphicExtension A U) := moduleTopology (holomorphicFunctions A) _
  have : IsModuleTopology (holomorphicFunctions A) (HolomorphicExtension A U) := ⟨rfl⟩
  have : ContinuousAdd (HolomorphicExtension A U) :=
    IsModuleTopology.toContinuousAdd (holomorphicFunctions A) _
  constructor
  · rintro ⟨m, u, f, g, hx, hy, hlim⟩
    have h : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 g) := by
      refine tendsto_pi_nhds.2 fun j => holomorphicFunctions.tendsto_iff.2 ?_
      convert hlim j using 2 with N
      funext χ
      simp
    rw [hy, ← combination_apply]
    refine (((IsModuleTopology.continuous_of_linearMap (combination u)).tendsto g).comp h).congr
      fun N => ?_
    rw [Function.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ => (combination_apply u _).trans (hx n).symm
  · intro h
    obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := U)
    have hs := combination_surjective hu
    obtain ⟨z, rfl⟩ := hs y
    obtain ⟨w, hw, hwz⟩ :=
      (IsModuleTopology.isOpenQuotientMap_of_surjective hs).isOpenMap.exists_tendsto_lift hs h
    refine ⟨m, u, fun n => w (n + 1) - w n, z - w 0, fun n => ?_, ?_, fun j => ?_⟩
    · rw [← combination_apply, map_sub, hw, hw, Finset.sum_range_succ, add_sub_cancel_left]
    · rw [← combination_apply, map_sub, hw, Finset.sum_range_zero, sub_zero]
    · convert holomorphicFunctions.tendsto_iff.1 ((tendsto_pi_nhds.1 hwz j).sub_const (w 0 j))
        using 2 with N
      · funext χ
        simpa using congrArg (fun v => (v j).1 χ) (Finset.sum_range_sub w N)
      · rfl

end HolomorphicExtension

end Algebra

end
