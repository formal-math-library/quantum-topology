/-
The term of a moving equation is that of its operators.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.LinearReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator

/-!
# The term of a moving equation

On constant paths the weak equation reads the operator at one time, and every field is that of a
constant path.  So where two paths of operators agree at a time, along frames which agree near it,
their terms agree there, and what reads an operator in an order is the lift of its term less the
weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.term_eq`: the term at a time.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.apply_embed`: readings are lifts of it.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The constant path of a smooth pair is a smooth path. -/
theorem const_mem_smoothPaths {v : Pair M} (hv : IsSmoothPair v) :
    (fun _ : ℝ => v) ∈ smoothPaths M :=
  ⟨⟨hv.1.comp contMDiff_snd, fun a => (hv.2.2 a).1.comp contMDiff_snd⟩,
    fun _ x => ⟨hv.2.1 x, fun a => (hv.2.2 a).2 x⟩⟩

/-- **The term at a time** depends only on the operator there and the frames near it. -/
theorem IsMovingOperator.term_eq {F F' : ℝ → OrientedFrame o}
    {K K' : ℝ → End ℝ (PairFields e)} {L L' : ℝ → Pair M → Pair M}
    (h : IsMovingOperator e F K (pathOperator L fun _ => 0))
    (h' : IsMovingOperator e F' K' (pathOperator L' fun _ => 0)) {t t' : ℝ}
    (hF : ∀ᶠ s in 𝓝 (0 : ℝ), F (t + s) = F' (t' + s))
    (hL : ∀ v, IsSmoothPair v → L t v = L' t' v) : K t = K' t' := by
  have hFt : F' t' = F t := by simpa using hF.self_of_nhds.symm
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (frameFields e (F t)).surjective v
  have hw := isSmoothPair_toPair w
  set u : smoothPaths M := ⟨_, const_mem_smoothPaths hw⟩
  have hd0 : ∀ s, timeDeriv (u : PairPath M) s = 0 := fun s => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [timeDeriv, u]
  have hpp : ∀ (G : ℝ → OrientedFrame o) s, pathPairFields e G u s =
      frameFields e (G s) (smoothField (G s) u s) := fun G s => rfl
  have hpt : pathPairFields e F u t = frameFields e (F t) w := by
    rw [hpp]
    exact congrArg _ (toPair_injective (toPair_smoothField u t))
  have hpt' : pathPairFields e F' u t' = frameFields e (F t) w := by
    rw [hpp, hFt]
    exact congrArg _ (toPair_injective (toPair_smoothField u t'))
  obtain ⟨z, hz, hd⟩ := h u t
  obtain ⟨z', hz', hd'⟩ := h' u t'
  have hval : toPair z = toPair z' := by
    rw [← hz, ← hz']
    simp only [pathOperator, deformedOperator, hd0]
    simp [show (u : PairPath M) t = toPair w from rfl,
      show (u : PairPath M) t' = toPair w from rfl, hL _ hw]
  have hzz : frameFields e (F' t') z' = frameFields e (F t) z :=
    FrameFields.ext' (funext fun x => by
      rw [frameFields_apply, frameFields_apply]
      refine congrArg₂ (· • ·) (by rw [hFt]) (Subtype.ext ?_)
      rw [← pairVec_toPair, ← pairVec_toPair, hval])
  refine (neg_injective ?_)
  refine add_left_cancel (a := frameFields e (F t) z + frameHessian e (F t)
    (frameFields e (F t) w)) (ext_inner_right ℝ fun φ => ?_)
  have e₁ := hd φ
  rw [hpt, ← add_sub_assoc, sub_eq_add_neg] at e₁
  have e₂ := hd' φ
  rw [hpt', hzz, hFt, ← add_sub_assoc, sub_eq_add_neg] at e₂
  have hf : (fun r => ⟪pathPairFields e F u r, φ⟫) =ᶠ[𝓝 t]
      fun r => ⟪pathPairFields e F' u (r + (t' - t)), φ⟫ := by
    have hsh : Tendsto (fun r => r - t) (𝓝 t) (𝓝 (0 : ℝ)) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    filter_upwards [hsh.eventually hF] with r hr
    rw [add_sub_cancel] at hr
    rw [hpp, hpp, show r + (t' - t) = t' + (r - t) by ring, ← hr]
    rfl
  refine (e₁.unique ?_)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hf
  exact HasDerivAt.comp_add_const (f := fun s => ⟪pathPairFields e F' u s, φ⟫) t (t' - t)
    (by rwa [add_sub_cancel])

variable [T2Space M]

/-- **A reading is the lift of the term less the weight.** -/
theorem IsReadOperator.apply_embed {F : ℝ → OrientedFrame o} {n : ℕ} {d : ℝ}
    {K : ℝ → End ℝ (PairFields e)} {L : ℝ → Pair M → Pair M} {σ : ℝ}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hD : IsMovingOperator e F K (pathOperator L fun _ => 0))
    (h : IsReadOperator e F n d (pathOperator L fun _ => σ) B') (t : ℝ) (u : PairFields e) :
    B' t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (deformedMovingTerm e F K (fun _ => σ) t u) - d • (trivialScale e).embed n u := by
  obtain ⟨a, K₁, B, -, hK, hop, -, hrel⟩ := h
  have hK₁ : K₁ t = deformedMovingTerm e F K (fun _ => σ) t := by
    refine IsMovingOperator.term_eq (F := F) (F' := F) (L := fun s v => -deformedOperator (L s) σ v)
      (L' := fun s v => -deformedOperator (L s) σ v) ?_ ?_ (.of_forall fun _ => rfl) fun _ _ => rfl
    · convert hop using 1
      funext p s
      simp [pathOperator, deformedOperator]
    · convert hD.deformed (fun _ => σ) using 1
      funext p s
      simp [pathOperator, deformedOperator]
  refine (trivialScale e).injective_inclusion_pow n ?_
  rw [hrel, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inclusion_pow_embed_self,
    hK.apply_coe, hK₁, map_sub, map_smul, inclusion_pow_embed_self, inclusion_pow_embed_self]

end FarTopology.InstantonClosed.Cylinder

end
