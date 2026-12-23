/-
The pieces of the switch square of a moving equation have framings.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchPieces

/-!
# The pieces of a moving equation

Let the linearised operator of a path of operators be a moving equation along frames which rest
early and late, with a term tending exponentially to the moved terms of two ends.  Then the
operator at a parameter where both ends have gaps beside zero has finite kernel and cokernel on the
sections of the orientations.  So the linearised operator has a framing of even level where the
ends are injective, and the complex linear one a complex framing at any ends.

## Main results

* `FarTopology.InstantonClosed.exists_finite_orientation_of_moving`: finiteness.
* `FarTopology.InstantonClosed.exists_isPathFraming_of_moving`,
  `FarTopology.InstantonClosed.exists_isPathComplexFraming_of_moving`: the pieces.
-/

open Set Filter Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open Real (exp)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e f₀ f₁ : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = f₀) (hFr : ∀ t, a ≤ t → F t = f₁)
  {P₀ : PerturbationFamily f₀} {π₀ : P₀.Element} {P₁ : PerturbationFamily f₁} {π₁ : P₁.Element}
  {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {L : ℝ → Pair M → Pair M}
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0))
  (hK : IsZeroOrderPath isConnection_trivial K B) {C κ : ℝ} (hκ : 0 < κ)
  (hm : ∀ t, t ≤ 0 →
    ‖B t - movedTerm e f₀ isConnection_trivial (endTerm P₀ π₀ hα)‖ ≤ C * exp (κ * t))
  (hp : ∀ t, 0 ≤ t →
    ‖B t - movedTerm e f₁ isConnection_trivial (endTerm P₁ π₁ hβ)‖ ≤ C * exp (-κ * t))

include hF hFl hFr h₀ hK hκ hm hp

/-- **Finite kernel and cokernel**, switched or not switched with injective ends. -/
theorem exists_finite_orientation_of_moving {σ : ℝ}
    (hσ : σ = 1 ∨ σ = 0 ∧ Function.Injective (hessianEnd P₀ π₀ hα) ∧
      Function.Injective (hessianEnd P₁ π₁ hβ)) :
    (∀ u ∈ orientationSubmodule e, pathOperator L (fun _ => σ) u ∈ orientationSubmodule e) ∧
      (∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧
        ∀ u ∈ orientationSubmodule e, pathOperator L (fun _ => σ) u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ orientationSubmodule e ∧
        ∀ f ∈ orientationSubmodule e,
          ∃ u ∈ orientationSubmodule e, f - pathOperator L (fun _ => σ) u ∈ V := by
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by rw [hFl t ht, hFl _ le_rfl]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by rw [hFr t ht, hFr _ le_rfl]
  have hI : σ ∈ Icc (0 : ℝ) 1 := by rcases hσ with rfl | ⟨rfl, -⟩ <;> norm_num
  obtain ⟨Bσ, -, hBσ, -, -, hnear⟩ := exists_movingReadTerm hF hl hr hK
    (s := fun _ => σ) (isBddSmooth_const σ) 0 le_rfl
  obtain ⟨Xm, hXm⟩ := exists_movedEnd_extension (e := e) P₀ π₀ hα σ
  obtain ⟨Xp, hXp⟩ := exists_movedEnd_extension (e := e) P₁ π₁ hβ σ
  obtain ⟨C', hm', hp'⟩ := exists_exp_rates_of_le Bσ B (N := a) hκ.le hm hp
    (fun t ht _ => hnear t hI (movedTerm_endTerm_coe P₀ π₀ hα) fun u => by rw [hXm, hFl t ht])
    fun t ht _ => hnear t hI (movedTerm_endTerm_coe P₁ π₁ hβ) fun u => by rw [hXp, hFr t ht]
  obtain ⟨g₀, hg₀, hgap₀⟩ := exists_movingGap_threshold (e := e) P₀ π₀ hα
    (hσ.imp_right fun h => ⟨h.1, h.2.1⟩)
  obtain ⟨g₁, hg₁, hgap₁⟩ := exists_movingGap_threshold (e := e) P₁ π₁ hβ
    (hσ.imp_right fun h => ⟨h.1, h.2.2⟩)
  exact (h₀.deformed fun _ => σ).exists_finite_orientation hF hl hr hBσ hκ hp' hm'
    (hgap₁ g₁ ⟨hg₁, le_rfl⟩ F a (hFr a le_rfl) Xp hXp)
    (hgap₀ g₀ ⟨hg₀, le_rfl⟩ F (-a) (hFl _ le_rfl) Xm hXm)

/-- **The linearised operator has a framing of even level** where the ends are injective. -/
theorem exists_isPathFraming_of_moving (hinjα : Function.Injective (hessianEnd P₀ π₀ hα))
    (hinjβ : Function.Injective (hessianEnd P₁ π₁ hβ)) : ∃ b, IsPathFraming e L b := by
  obtain ⟨hmaps, hker, hcok⟩ := exists_finite_orientation_of_moving hF hFl hFr hα hβ h₀ hK hκ hm hp
    (σ := 0) (Or.inr ⟨rfl, hinjα, hinjβ⟩)
  exact exists_even_isFraming (U0 := orientationSubmodule e)
    (T0 := orientationSubmodule e) (Q0 := evalForms M)
    (⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩)
    (Cylinder.exists_isFraming (h₀.isLinearMap orientationSubmodule_le_smoothPaths) hmaps hker hcok
      (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq)

/-- **The complex linear operator has a complex framing**, at any ends. -/
theorem exists_isPathComplexFraming_of_moving : ∃ c, IsPathComplexFraming e L c := by
  obtain ⟨hmaps, hker, hcok⟩ := exists_finite_orientation_of_moving hF hFl hFr hα hβ h₀ hK hκ hm hp
    (σ := 1) (Or.inl rfl)
  have hU := orientationSubmodule_le_smoothPaths (e := e)
  have hlin : IsLinearMap ℝ fun u : orientationSubmodule e => fun t => pairI ((u : PairPath M) t) :=
    ⟨fun u v => funext fun t => pairI_add _ _, fun c u => funext fun t => pairI_smul c _⟩
  have hJJ : ∀ u ∈ orientationSubmodule e, (fun t => pairI (pairI (u t))) = -u :=
    fun u hu => funext fun t => by
      have h := toPair_smoothField (e := e) (⟨u, hU hu⟩ : smoothPaths M) t
      simp only at h
      simp only [Pi.neg_apply]
      rw [← h, ← toPair_pairIEnd, ← toPair_pairIEnd, pairIEnd_pairIEnd, map_neg]
  exact exists_isComplexFraming
    (JT := fun u t => pairI (u t)) (J := fun u t => pairI (u t))
    ((h₀.deformed fun _ => 1).isLinearMap hU) hmaps hker hcok
    hlin (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu) hJJ
    hlin (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu) hJJ
    (fun u hu => h₀.complex_pairI (hU hu))
    (fun q hq => isLinearMap_evalForms _ hq) (fun u _ hq => eq_zero_of_evalForms hq)
    fun q hq => neg_evalForms_pairI hq

end FarTopology.InstantonClosed

end
