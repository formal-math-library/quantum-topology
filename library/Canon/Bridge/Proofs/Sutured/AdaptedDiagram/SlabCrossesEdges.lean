/-
The circles of a diagram of a slab cross the edges.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabEdges
import Canon.Lemmas.Sutured.Decomposition.Adapted

/-!
# The edges of a slab and the circles of a diagram

When the field of a diagram is that of a slab on it and the edges are where the surface of the
diagram meets the two sides, the circles cross the edges transversally: the fibre coordinate is
a local equation of an edge, and it is regular along a trace.

## Main results

* `Sutured.DecomposingSurface.IsSlab.crossesEdges`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.DecomposingSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}

/-- A circle on the surface of a diagram, transverse to a side of the slab in the sense of
velocities, crosses the edge on that side transversally. -/
theorem exists_equation_of_side (D : BalancedDiagram γ) {d : ℝ} {E : Set D.Surface}
    (hE : ∀ p, p ∈ E ↔ ∃ x, S.tube (x, d) = D.inclusion p) {k : Circle → D.Surface}
    (hk : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k)
    (hside : ∀ (c₁ : ℝ → M), range c₁ ⊆ D.inclusion '' range k →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 → ∀ x, c₁ 0 = S.tube (x, d) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) ≠ 0 →
      ∀ b : EuclideanSpace ℝ (Fin 2) × ℝ, (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, d) b) =
          (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) → b.2 ≠ 0)
    {s : Circle} (hs : k s ∈ E) :
    ∃ φ : D.Surface → ℝ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ (k s) ∧
      (∀ᶠ p in 𝓝 (k s), p ∈ E ↔ φ p = 0) ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (φ ∘ k) s ≠ 0 := by
  obtain ⟨x, hx⟩ := (hE _).1 hs
  have : Nonempty S.Surface := ⟨x⟩
  obtain ⟨L, hL⟩ := S.exists_leftInverse_tube
  set Φ : M → ℝ := fun m => (L m).2 - d
  have hΦ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ Φ (D.inclusion (k s)) :=
    hx ▸ (contMDiffAt_snd.comp _ (hL _).2.1).sub contMDiffAt_const
  refine ⟨Φ ∘ D.inclusion, hΦ.comp _ (D.contMDiff _), ?_, fun h0 => ?_⟩
  · filter_upwards [(D.contMDiff.continuous.tendsto (k s)).eventually
      (S.isDecomposingTube.2.1.isOpen_range.eventually_mem ⟨(x, d), hx⟩)] with p ⟨r, hr⟩
    rw [hE]
    simp only [Φ, comp_apply, ← hr, (hL r).1, sub_eq_zero]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun h1 => ⟨r.1, by rw [← h1]⟩⟩
    rw [← (hL r).1, ← hy, (hL (y, d)).1]
  · set A : ℝ → D.Surface := fun θ => k (s * Circle.exp θ)
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) A 0 :=
      FloerAnalysis.MOV.mdifferentiableAt_angle hk.contMDiff s 0
    have hA0 : A 0 = k s := by simp [A]
    set c₁ : ℝ → M := D.inclusion ∘ A
    have hι : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (A 0) :=
      (D.contMDiff _).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 := hι.comp 0 hA
    have hc0 : c₁ 0 = S.tube (x, d) := (congrArg D.inclusion hA0).trans hx.symm
    have hvel : (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) A 0 (1 : ℝ)) ≠ 0 := by
      have h1 := (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding
        (c := fun _ : Fin 1 => k) (fun _ => hk)
        fun i j hij => (hij (Subsingleton.elim i j)).elim).velocity_ne_zero 0 s
      rwa [show HeegaardFloer.velocity k s = _ from FloerAnalysis.MOV.velocity_eq_mfderiv hA] at h1
    have hv : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)) ≠ 0 := fun h1 => hvel <| by
      refine D.injective_mfderiv (A 0) ?_
      rw [mfderiv_comp 0 hι hA] at h1
      exact h1.trans (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (A 0)).map_zero.symm
    obtain ⟨b, hb⟩ := (S.isDecomposingTube.2.2.1 (x, d)).2
      (show TangentSpace (𝓡∂ 3) (S.tube (x, d)) from
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c₁ 0 (1 : ℝ)))
    refine hside c₁ (by rintro _ ⟨θ, rfl⟩; exact mem_image_of_mem _ (mem_range_self _)) hd x hc0
      hv b hb ?_
    -- the fibre coordinate of the velocity is the derivative of the equation along the circle
    have hE' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) (S.tube (x, d)) :=
      mdifferentiableAt_snd.comp _ ((hL _).2.1.mdifferentiableAt (by simp))
    have h2 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) (S.tube (x, d))
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, d) b)) =
          (show EuclideanSpace ℝ (Fin 2) × ℝ from b).2 := by
      refine (mfderiv_comp_apply (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (g := Prod.snd) (S.tube (x, d))
        mdifferentiableAt_snd ((hL _).2.1.mdifferentiableAt (by simp)) _).trans ?_
      rw [mfderiv_snd, (hL _).2.2]
      rfl
    rw [← h2, hb]
    have h3 := hasDerivAt_comp_curve (F := fun m => (L m).2) (hc0 ▸ hE') hd
    have h4 : HasDerivAt (fun θ => (L (c₁ θ)).2) 0 0 := by
      have h5 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) ((Φ ∘ D.inclusion) ∘ k)
          (s * Circle.exp 0) := by
        simpa using ((hΦ.comp _ (D.contMDiff _)).comp s
          hk.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
      have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun θ => s * Circle.exp θ) 0 :=
        ((contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := s)).comp contMDiff_circleExp
          ).mdifferentiable (by simp) 0
      have h7 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (((Φ ∘ D.inclusion) ∘ k) ∘ fun θ => s * Circle.exp θ) 0 0 := by
        refine (h5.hasMFDerivAt.comp 0 he.hasMFDerivAt).congr_mfderiv ?_
        have h6 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ((Φ ∘ D.inclusion) ∘ k) (s * Circle.exp 0) = 0 := by
          rw [show s * Circle.exp 0 = s by simp]
          exact h0
        rw [h6]
        rfl
      have h8 : HasFDerivAt (fun θ => (L (c₁ θ)).2 - d) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.1 h7
      simpa using (HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) h8).add_const d
    have key : ∀ m, c₁ 0 = m → ∀ u : EuclideanSpace ℝ (Fin 3),
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) (c₁ 0) u) =
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun m => (L m).2) m u) := by
      rintro m rfl u
      rfl
    exact (key _ hc0 _).symm.trans (h3.unique h4)

/-- The circles of a diagram whose field is that of the slab on it cross the edges
transversally. -/
theorem IsSlab.crossesEdges (hs : S.IsSlab c g w V a h X U Z) (hγ : γ.IsBalanced)
    (D : BalancedDiagram γ)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {C : SurfaceCut D.Surface}
    (hA : ∀ p, p ∈ C.edgeA ↔ ∃ x, S.tube (x, -c) = D.inclusion p)
    (hB : ∀ p, p ∈ C.edgeB ↔ ∃ x, S.tube (x, c) = D.inclusion p) :
    D.CrossesEdges C := by
  rintro k E (⟨⟨i, rfl⟩, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩) s hse
  · refine exists_equation_of_side D hA (D.lower_isSmoothEmbedding i)
      (fun c₁ hc hd x hx hv b hb => ?_) hse
    refine hs.transverse_lower_side hγ D.isGradientLike heq i (hc.trans ?_) hd hx hv hb
    intro q hq
    rw [D.range_lower i] at hq
    obtain ⟨hq', hc'⟩ := hq
    rw [D.range_inclusion] at hq'
    exact ⟨hq'.1, hq'.2, hc'⟩
  · refine exists_equation_of_side D hB (D.upper_isSmoothEmbedding j)
      (fun c₁ hc hd x hx hv b hb => ?_) hse
    refine hs.transverse_upper_side hγ D.isGradientLike heq j (hc.trans ?_) hd hx hv hb
    intro q hq
    rw [D.range_upper j] at hq
    obtain ⟨hq', hc'⟩ := hq
    rw [D.range_inclusion] at hq'
    exact mem_ascendingTrace_neg.2 ⟨hq'.1, hq'.2, hc'⟩

end Sutured.DecomposingSurface
