/-
Vector fields replaced inside local coordinates.
-/
import Canon.EulerStructure.Smooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Vector fields replaced inside local coordinates

A neighbourhood of a simple closed curve in a three-manifold is given by a local diffeomorphism
`V` of `ℝ × ℂ` to the manifold which takes points at different distances from the line `ℝ × {0}`
to different points.  A vector field is replaced on the neighbourhood by a moving family of fields,
written in the coordinates, as soon as the two agree on its boundary.

## Main results

* `SmoothEulerStructure.exists_replace_of_isLocalDiffeomorph`: a field replaced in the
  neighbourhood.
* `SmoothEulerStructure.exists_homologous_of_isLocalDiffeomorph`: a homologous field with given
  coordinates in the neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}
  {G : ∀ x : M, TangentSpace I x} {R : ℝ}

/-- **A field replaced inside local coordinates.**  A moving family `g` of coordinates which is the
same at all coordinates of a point, and which on the boundary is the given field, gives a moving
field. -/
theorem exists_replace_of_isLocalDiffeomorph [IsManifold I ∞ M]
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (hn : ∀ p q, V p = V q → ‖p.2‖ = ‖q.2‖)
    (hK : IsClosed (V '' {p | ‖p.2‖ ≤ R}))
    (hG : Continuous fun x => (⟨x, G x⟩ : TangentBundle I M)) {g : ℝ × ℝ × ℂ → ℝ × ℂ}
    (hg : Continuous g) (hper : ∀ s p q, V p = V q →
      (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) : E) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V q (g (s, q)))
    (hedge : ∀ s p, ‖p.2‖ = R → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) = G (V p)) :
    ∃ F : ℝ → ∀ x : M, TangentSpace I x,
      Continuous (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ s p, ‖p.2‖ ≤ R → F s (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p))) ∧
      ∀ s x, (∀ p, ‖p.2‖ ≤ R → V p ≠ x) → F s x = G x := by
  classical
  let D : ℝ → ℝ × ℂ → E := fun s p => mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p))
  let F : ℝ → ∀ x : M, TangentSpace I x := fun s x =>
    if h : ∃ p, ‖p.2‖ ≤ R ∧ V p = x then D s h.choose else G x
  have hin : ∀ s p, ‖p.2‖ ≤ R → F s (V p) = D s p := fun s p hp => by
    have h : ∃ q, ‖q.2‖ ≤ R ∧ V q = V p := ⟨p, hp, rfl⟩
    exact (dif_pos h).trans (hper s _ _ h.choose_spec.2)
  have hoff : ∀ s x, (∀ p, ‖p.2‖ ≤ R → V p ≠ x) → F s x = G x := fun s x hx =>
    dif_neg fun ⟨p, hp, e⟩ => hx p hp e
  refine ⟨F, ?_, hin, hoff⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  by_cases hx : ∃ p, V p = x
  · obtain ⟨p, rfl⟩ := hx
    -- in the coordinates the new field is continuous
    have hDc : Continuous fun q : ℝ × ℝ × ℂ => (⟨V q.2, D q.1 q.2⟩ : TangentBundle I M) :=
      (hd.contMDiff.continuous_tangentMap (by simp)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
          (f := fun q : ℝ × ℝ × ℂ => (q.2, g q)) (continuous_snd.prodMk hg))
    have hc : Continuous fun q : ℝ × ℝ × ℂ => (⟨V q.2, F q.1 (V q.2)⟩ : TangentBundle I M) := by
      have h1 : Continuous fun q : ℝ × ℝ × ℂ => if ‖q.2.2‖ ≤ R then
          (⟨V q.2, D q.1 q.2⟩ : TangentBundle I M) else ⟨V q.2, G (V q.2)⟩ :=
        hDc.if_le (hG.comp (hd.contMDiff.continuous.comp continuous_snd)) (by fun_prop)
          continuous_const fun q hq => by
            refine congrArg (Bundle.TotalSpace.mk (V q.2)) ?_
            exact hedge q.1 q.2 hq
      refine h1.congr fun q => ?_
      by_cases hq : ‖q.2.2‖ ≤ R
      · rw [if_pos hq, hin q.1 q.2 hq]
      · rw [if_neg hq, hoff q.1 (V q.2) fun p hp e => hq (hn p q.2 e ▸ hp)]
    have hopen : IsOpenMap (Prod.map (id : ℝ → ℝ) V) := IsOpenMap.id.prodMap hd.isOpenMap
    refine Tendsto.mono_left ?_ (hopen.nhds_le (s, p))
    rw [tendsto_map'_iff]
    exact hc.continuousAt
  · -- off the coordinates nothing changes nearby
    refine ContinuousAt.congr (f := fun q : ℝ × M => (⟨q.2, G q.2⟩ : TangentBundle I M))
      (hG.comp continuous_snd).continuousAt ?_
    have h1 : (V '' {p | ‖p.2‖ ≤ R})ᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hx ⟨p, e⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with q hq
    rw [hoff q.1 q.2 fun p hp e => hq ⟨p, hp, e⟩]

/-- Local coordinates lie in the interior. -/
theorem notMem_boundary_of_isLocalDiffeomorph (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V)
    (p : ℝ × ℂ) : V p ∉ I.boundary M := fun h =>
  (I.isInteriorPoint_iff_not_isBoundaryPoint (V p)).1 (((hd p).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint) h

/-- The differential of local coordinates is invertible. -/
theorem isInvertible_mfderiv_of_isLocalDiffeomorph (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V)
    (p : ℝ × ℂ) : (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p).IsInvertible :=
  ⟨(hd p).mfderivToContinuousLinearEquiv (by simp), (hd p).mfderivToContinuousLinearEquiv_coe _⟩

/-- A relative vector field is homologous to the field with the last coordinates of a moving family
inside local coordinates, when the family starts at the field and is fixed on the boundary. -/
theorem exists_homologous_of_isLocalDiffeomorph [IsManifold I ∞ M]
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) (hn : ∀ p q, V p = V q → ‖p.2‖ = ‖q.2‖)
    (hK : IsClosed (V '' {p | ‖p.2‖ ≤ R})) (hG : IsRelativeVectorField I G)
    {g : ℝ × ℝ × ℂ → ℝ × ℂ} (hg : Continuous g) (hper : ∀ s p q, V p = V q →
      (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) : E) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V q (g (s, q)))
    (hedge : ∀ s p, ‖p.2‖ = R → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (s, p)) = G (V p))
    (hzero : ∀ p, ‖p.2‖ ≤ R → mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (0, p)) = G (V p))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖p.2‖ ≤ R → g (s, p) ≠ 0) :
    ∃ G' : ∀ x : M, TangentSpace I x, IsRelativeVectorField I G' ∧ Homologous I G G' ∧
      (∀ p, ‖p.2‖ ≤ R → G' (V p) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V p (g (1, p))) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ R → V p ≠ x) → G' x = G x := by
  obtain ⟨F, hF, hin, hoff⟩ := exists_replace_of_isLocalDiffeomorph hd hn hK hG.1 hg hper hedge
  have hne' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, F s x ≠ 0 := fun s hs x h0 => by
    by_cases hx : ∀ p, ‖p.2‖ ≤ R → V p ≠ x
    · exact hG.2.1 x ((hoff s x hx).symm.trans h0)
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hin s p hp] at h0
      exact hne s hs p hp
        ((isInvertible_mfderiv_of_isLocalDiffeomorph hd p).injective (h0.trans (map_zero _).symm))
  have h0 : ∀ x, F 0 x = G x := fun x => by
    by_cases hx : ∀ p, ‖p.2‖ ≤ R → V p ≠ x
    · exact hoff 0 x hx
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hin 0 p hp, hzero p hp]
  have hbd : ∀ s, ∀ x ∈ I.boundary M, F s x = G x := fun s x hx =>
    hoff s x fun p _ e => notMem_boundary_of_isLocalDiffeomorph hd p (e ▸ hx)
  exact ⟨F 1, ⟨hF.comp (continuous_const.prodMk continuous_id), hne' 1 ⟨zero_le_one, le_rfl⟩,
    fun x hx => hbd 1 x hx ▸ hG.2.2 x hx⟩, fun x => ⟨F, hF.continuousOn,
      fun s hs y _ => ⟨hne' s hs y, fun hy => hbd s y hy ▸ hG.2.2 y hy⟩, fun y _ => ⟨h0 y, rfl⟩⟩,
    fun p hp => hin 1 p hp, fun x hx => hoff 1 x hx⟩

end SmoothEulerStructure
