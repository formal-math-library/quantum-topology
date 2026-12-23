/-
The switch theory of paths of frames and gradients at rest outside an interval, from models.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramingSigns
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModelFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory

/-!
# The switch theory of paths at rest

Let the frames rest at the first outside an interval and let the gradients there be that of `π`.
The switch squares along paths with ends then have models in every order and every small weight.
Models give framed squares, glued framings and the two signs, so families of such data have a
switch theory where they are stable and glue uniformly along curves of parameters and paths.

## Main results

* `FarTopology.InstantonClosed.hasMovingSwitchTheory_path_of_models`: the switch theory.
* `FarTopology.InstantonClosed.hasMovingSwitchTheory_coefficient`: moving frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}

/-- **The switch theory of data at rest, from models**, where the squares are stable and glue
uniformly along curves. -/
theorem hasMovingSwitchTheory_path_of_models {F : ℝ → ℝ → OrientedFrame o}
    {G : ℝ → ℝ → Form M → Form M} {η : ℝ → ℝ → P.Element} {η' : ℝ → ℝ → P'.Element} {a : ℝ}
    (ha : 0 ≤ a) (hF : ∀ r a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ r t, a ≤ |t| → F r t = e) (hη : ∀ r j, IsBddSmooth j (η r))
    (hη' : ∀ r j, IsBddSmooth j (η' r)) (hπ : ∀ r t, a < |t| → η r t = π)
    (hπ' : ∀ r t, a < |t| → η' r t = 0)
    (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (η r t) B +
      matForm (cofactorField e' e) (P'.gradient (η' r t) (matForm (e.transition e') B)))
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hstable : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p g,
      g.IsFraming (switchOperator (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) p)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
        (fun z : ℝ × ℝ × ℝ => switchOperator
          (fun t => pathOperatorAt e (F (r z.1)) (G (r z.1)) t (B z.1 t)) z.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g)
    (huniform : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) b →
      IsPathComplexFraming e (fun t => pathOperatorAt e (F (r σ)) (G (r σ)) t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) c ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) b fα
            (switchEarly R) ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) (G (r τ)) t (B τ t)) c fβ
            (switchLate R)) :
    HasMovingSwitchTheory P π P π fun r : ℝ => pathOperatorAt e (F r) (G r) := by
  have hinj : ∀ {α fα}, ∀ h : IsEndFraming P π α fα,
      Function.Injective (hessianEnd P π h.1.1) := fun h =>
    injective_hessianEnd_of_isNondegenerate h.1.1 h.2.1 (hnd _ h.1 h.2.1)
  have hloc : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → IsLocallyFramed e fun t => pathOperatorAt e (F r) (G r) t (A t) :=
    fun r α β A fα fβ hα hβ hA => isLocallyFramed_pathOperatorAt (hF r) ha (hFe r) (hη r)
      (hη' r) (hπ r) (hπ' r) (hG r) hA hα.1.1 hβ.1.1 (hinj hβ)
  have hmod : ∀ r α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
      IsEndPath e α β A → ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ F' a B Xm Xp, IsSwitchModel e n d
        (fun t => pathOperatorAt e (F r) (G r) t (A t)) (endOperator P π α) (endOperator P π β)
        F' a B Xm Xp := fun r α β A fα fβ hα hβ hA n hn => by
    obtain ⟨g, hg, hmg⟩ := exists_isSwitchModel_pathOperatorAt (hF r) ha (hFe r) (hη r) (hη' r)
      (hπ r) (hπ' r) (hG r) hα.1.1 hβ.1.1 (hinj hα) (hinj hβ)
    exact eventually_small_weight hg fun d hd => ⟨F r, max a 1, hmg d hd n hn A hA⟩
  exact hasMovingSwitchTheory_path_of_glued ha hF hFe hη hη' hπ hπ' hG hnd hloc
    (fun r α β A fα fβ hα hβ hA _ _ => exists_isGluedFraming_of_models
      (hloc r α β A fα fβ hα hβ hA) (hmod r α β A fα fβ hα hβ hA) hα.2.2 hβ.2.2)
    (fun r α β A fα fβ hα hβ hA _ _ => eventually_relSign_early_of_models
      (hloc r α β A fα fβ hα hβ hA) (hmod r α β A fα fβ hα hβ hA) hα.2.2)
    (fun r α β A fα fβ hα hβ hA _ _ => eventually_relSign_late_of_models
      (hloc r α β A fα fβ hα hβ hA) (hmod r α β A fα fβ hα hβ hA) hβ.2.2)
    hstable huniform

/-- **The switch theory of frames moving with a parameter and fixed moved coefficients**, where it
is stable and glues uniformly along curves. -/
theorem hasMovingSwitchTheory_coefficient {F : ℝ → ℝ → OrientedFrame o} {R : ℝ}
    {ρ : ℝ → P.Element} (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hstable : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p g,
      g.IsFraming (switchOperator (fun t => pathOperatorAt e (F (r σ))
        (fun u => P.gradient (π + ρ u)) t (B σ t)) p)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
        (fun z : ℝ × ℝ × ℝ => switchOperator
          (fun t => pathOperatorAt e (F (r z.1)) (fun u => P.gradient (π + ρ u)) t (B z.1 t)) z.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g)
    (huniform : ∀ r α β B fα fβ, ContinuousOn r (Icc (0 : ℝ) 1) → IsEndFraming P π α fα →
      IsEndFraming P π β fβ → IsEndCurve e α β B → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c,
      IsPathFraming e (fun t => pathOperatorAt e (F (r σ))
        (fun u => P.gradient (π + ρ u)) t (B σ t)) b →
      IsPathComplexFraming e (fun t => pathOperatorAt e (F (r σ))
        (fun u => P.gradient (π + ρ u)) t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => pathOperatorAt e (F (r τ))
          (fun u => P.gradient (π + ρ u)) t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => pathOperatorAt e (F (r τ))
            (fun u => P.gradient (π + ρ u)) t (B τ t)) c ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ))
            (fun u => P.gradient (π + ρ u)) t (B τ t)) b fα
            (switchEarly R) ∧
          IsGluedFraming e (fun t => pathOperatorAt e (F (r τ))
            (fun u => P.gradient (π + ρ u)) t (B τ t)) c fβ
            (switchLate R)) :
    HasMovingSwitchTheory P π P π
      fun s : ℝ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t) :=
  hasMovingSwitchTheory_path_of_models (P' := P) (G := fun _ t => P.gradient (π + ρ t))
    (η := fun _ t => π + ρ t) (η' := fun _ _ => 0) hR
    (fun s i j => isSmoothFamily_transition_family F hF s i j) hFe
    (fun _ => isBddSmooth_add_of_support π hρ hρ0) (fun _ j => isBddSmooth_const 0 j)
    (fun _ t ht => by rw [hρ0 t ht.le, add_zero]) (fun _ _ _ => rfl)
    (fun _ t B _ => gradient_eq_twoGradient (π + ρ t) B) hnd hstable huniform

end FarTopology.InstantonClosed

end
