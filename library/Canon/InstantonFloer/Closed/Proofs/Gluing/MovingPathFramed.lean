/-
The switch squares of a path of frames and gradients are locally framed.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingLocallyFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchPath

/-!
# Locally framed switch squares of contractions

Let the frames rest at the first outside an interval and let the gradients be those of two
perturbations, there `π` and zero.  Along a path with ends, the late one of injective Hessian, the
terms of the linearisations tend exponentially to those of the ends, so the switch operators are
locally framed.

## Main results

* `FarTopology.InstantonClosed.isLocallyFramed_pathOperatorAt`: the switch squares of such data.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}

/-- **Locally framed switch squares of frames and gradients.**  Along a path with ends, the late
one of injective Hessian, the switch square of data at rest outside an interval is locally
framed. -/
theorem isLocallyFramed_pathOperatorAt {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {η : ℝ → P.Element} {η' : ℝ → P'.Element}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hinj : Function.Injective (hessianEnd P π hβ)) :
    IsLocallyFramed e fun t => pathOperatorAt e F G t (A t) := fun p => by
  obtain ⟨K, B, C, κ, hκ, h₀, hK, hm, hp⟩ :=
    exists_movingTerm_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hA hα hβ
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht => hFe t (by
    rw [abs_of_nonpos (ht.trans (neg_nonpos.2 ha))]; linarith)
  have hr : ∀ t, a ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  obtain ⟨Bs, hBs, hBl⟩ := hK.exists_lifts
  obtain ⟨X, hX⟩ := exists_movedEnd_extension (e := e) P π hα 1
  obtain ⟨μ, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  obtain ⟨g, hg, hgap⟩ := exists_movingGap_threshold (e := e) P π hα (σ := 1) (.inl rfl)
  obtain ⟨hlin, ⟨f, hf⟩, h⟩ := exists_isFraming_movingSwitch (Z := Unit)
    (K := fun _ => K) (B₀ := fun _ => B) (L := fun _ t => pathOperatorAt e F G t (A t)) hF
    (a := a) (fun t ht => by rw [hl t ht, hl _ le_rfl]) (fun t ht => by rw [hr t ht, hr _ le_rfl])
    (fun _ => hK) (fun n hn => by
      obtain ⟨Cn, hCn⟩ := (hBs n hn 0).exists_bound
      refine ⟨fun _ => BoundedContinuousFunction.ofNormedAddCommGroup (Bs n)
        (hBs n hn 0).continuous Cn hCn, continuous_const, fun _ t u =>
          (solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).injective_inclusion_pow n ?_⟩
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hBl n hn, inclusion_pow_embed_self,
        inclusion_pow_embed_self, hK.apply_coe])
    (fun _ s => h₀.deformed s) (movedTerm_endTerm_coe P π hα) (movedTerm_endTerm_coe P π hβ)
    (Xm := X) (fun u => by rw [hX, hl _ le_rfl])
    (fun _ => ⟨κ, hκ, C, hm, hp⟩)
    (isEndGap_movingHessian e e isConnection_trivial (hr a le_rfl) hgp)
    (hgap g ⟨hg, le_rfl⟩ F (-a) (hl _ le_rfl) X hX) ha ((), p)
  obtain ⟨V, hV, hfV⟩ := h f hf
  have hc : Continuous fun q : ℝ × ℝ => ((), q) := by fun_prop
  exact ⟨hlin, f, _, hc.continuousAt.preimage_mem_nhds hV,
    hfV.comp (γ := fun q : ℝ × ℝ => ((), q)) hc.continuousOn fun _ hq => hq⟩

end FarTopology.InstantonClosed

end
