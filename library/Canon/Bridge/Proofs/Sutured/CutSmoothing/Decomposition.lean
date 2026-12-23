/-
A surface decomposition is recognised from a topological identification with the cut manifold.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Boundary
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Sutured.DecomposingSurface

/-!
# Decompositions from topological identifications

`IsDecomposition` asks for a homeomorphism with the cut manifold that is smooth and orientation
preserving in the interior.  Only the boundary picture and one open set in each component of the
interior matter: a topological identification `F` that agrees there with a smooth orientation
preserving map is corrected without moving the boundary.  So the band and the boundary picture of
a decomposition may be changed by purely topological homeomorphisms of the cut manifold.

## Main results

* `Sutured.DecomposingSurface.isDecomposition_of_eventuallyEq`: the criterion.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- A map that carries positive frames at a point to positive frames preserves the orientation
there. -/
theorem preservesAt_of_isPositiveFrame {f : M' → M} {p : M'}
    (h : ∀ v, IsPositiveFrame o' p v →
      IsPositiveFrame o (f p) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) f p (v k)) :
    o'.PreservesAt o f p := by
  classical
  have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  let b := (o'.toFun p).someBasis (Fintype.card_fin _)
  obtain ⟨b', hb', hb'o⟩ := h (fun k => b (Fin.cast finrank_euclideanSpace_fin.symm k))
    ⟨b, fun i => rfl, Orientation.someBasis_orientation _ _⟩
  let A := b.equiv b' (Equiv.refl _)
  refine ⟨A, fun v => ?_, ?_⟩
  · exact LinearMap.congr_fun (b.ext (f₁ := A.toLinearMap)
      (f₂ := (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p).toLinearMap) fun i => (by
        simpa [A, Module.Basis.equiv_apply] using hb' i)) v
  · have hA : b.map A = b' := Module.Basis.eq_of_apply_eq fun i => by simp [A]
    rw [← hb'o, ← hA, Module.Basis.orientation_map]
    refine (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _).trans ?_
    exact congrArg (_root_.Orientation.map _ A) (Orientation.someBasis_orientation _ _).symm

/-- A map that preserves the orientation at a point carries positive frames there to positive
frames. -/
theorem IsPositiveFrame.map_preservesAt {f : M' → M} {p : M'} (ho : o'.PreservesAt o f p)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o' p v) :
    IsPositiveFrame o (f p) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) f p (v k) := by
  obtain ⟨A, hA, hor⟩ := ho
  obtain ⟨b, hb, hbo⟩ := h
  refine ⟨b.map A, fun i => by rw [Module.Basis.map_apply, hb, hA], ?_⟩
  rw [Module.Basis.orientation_map, hbo, ← hor]
  exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _).symm

variable [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M']
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

namespace DecomposingSurface

/-- **Decompositions from topological identifications.**  A continuous injection `F` of `M'` onto
the cut manifold exhibits the decomposition if it agrees near the interior points of a closed
set `P`, which contains an open set in every component of the interior, with a map that is smooth
and orientation preserving in the interior, and carries the boundary picture of `γ'` to the
prescribed one. -/
theorem isDecomposition_of_eventuallyEq (S : DecomposingSurface γ) {F h : M' → M}
    (hh : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ h ((𝓡∂ 3).interior M'))
    (hpos : ∀ p ∈ (𝓡∂ 3).interior M', ∀ v, IsPositiveFrame o' p v →
      IsPositiveFrame o (h p) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) h p (v k))
    (hF : Continuous F) (hFi : Injective F) (hrange : range F = S.cut)
    {P : Set M'} (hP : IsClosed P)
    (hPh : ∀ p ∈ P, (𝓡∂ 3).IsInteriorPoint p → F =ᶠ[𝓝 p] h)
    (hmeet : ∀ x ∈ (𝓡∂ 3).interior M',
      ∃ y ∈ connectedComponentIn ((𝓡∂ 3).interior M') x, P ∈ 𝓝 y)
    (hband : ∃ d : ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1 → M,
      IsEmbedding d ∧ (∀ z, d (z, ⟨0, by norm_num⟩) = z) ∧
      (∀ a, d a ∈ γ.annuli → (a.1 : M) ∈ γ.annuli) ∧
      range d ⊆ F '' (𝓡∂ 3).boundary M' ∧
      F '' (γ'.annuli ∪ γ'.tori) = ((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d ∧
      F '' γ'.rPlus = closure
        (((γ.rPlus ∩ S.cut) ∪ S.side 1) \ (((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d)) ∧
      F '' γ'.rMinus = closure
        (((γ.rMinus ∩ S.cut) ∪ S.side (-1)) \ (((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d))) :
    S.IsDecomposition γ' := by
  have hint : IsOpen ((𝓡∂ 3).interior M') :=
    (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hloc : ∀ p, (𝓡∂ 3).IsInteriorPoint p → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ h p := by
    intro p hp
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hp ?_ ?_
    · filter_upwards [hint.mem_nhds hp] with y hy
      exact hh.contMDiffAt (hint.mem_nhds hy)
    · obtain ⟨A, hA, -⟩ := preservesAt_of_isPositiveFrame (hpos p hp)
      exact (funext hA : ⇑A = _) ▸ A.bijective
  obtain ⟨T, hTP, hT⟩ := Manifold3.SmoothUniqueness.exists_isLocalDiffeomorphAt_interior
    (I := 𝓡∂ 3) finrank_euclideanSpace_fin hF hFi hP fun p hp hpi =>
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hloc p hpi) (hPh p hp hpi).symm
  have himg : ∀ A ⊆ (𝓡∂ 3).boundary M', (F ∘ T) '' A = F '' A := fun A hA =>
    image_congr fun a ha => congrArg F (hTP (Or.inl (hA ha)))
  have hsub : γ'.rPlus ⊆ (𝓡∂ 3).boundary M' ∧ γ'.rMinus ⊆ (𝓡∂ 3).boundary M' ∧
      γ'.annuli ∪ γ'.tori ⊆ (𝓡∂ 3).boundary M' := by
    rw [γ'.boundary_eq]
    refine ⟨fun a ha => .inl (.inl (.inl ha)), fun a ha => .inl (.inl (.inr ha)),
      union_subset ?_ fun a ha => .inl (.inr ha)⟩
    rw [← γ'.boundary_eq]
    exact iUnion_subset fun i => (image_subset_range _ _).trans (γ'.collar_subset i)
  refine ⟨F ∘ T, ((hF.isClosedEmbedding hFi).isEmbedding).comp T.isEmbedding,
    by rw [range_comp, T.surjective.range_eq, image_univ, hrange],
    fun p hp => (hT p hp).contMDiffAt.contMDiffWithinAt, fun p hp v hv => ?_, ?_⟩
  · obtain ⟨y, hy, hPy⟩ := hmeet p hp
    have hsubc := connectedComponentIn_subset ((𝓡∂ 3).interior M') p
    have hyi : (𝓡∂ 3).IsInteriorPoint y := hsubc hy
    have hev : h =ᶠ[𝓝 y] F ∘ T := by
      filter_upwards [hPy, hPh y (mem_of_mem_nhds hPy) hyi] with q hq hq'
      exact hq'.symm.trans (congrArg F (hTP (Or.inr hq)).symm)
    exact hv.map_preservesAt <|
      ((preservesAt_of_isPositiveFrame (hpos y hyi)).congr_of_eventuallyEq
        hev).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_connectedComponentIn
        (fun q hq => hT q (hsubc hq)) hy (mem_connectedComponentIn hp)
  · obtain ⟨d, hd, hd0, hdA, hdb, hA, hp', hm⟩ := hband
    exact ⟨d, hd, hd0, hdA, by rwa [himg _ subset_rfl], by rwa [himg _ hsub.2.2],
      by rwa [himg _ hsub.1], by rwa [himg _ hsub.2.1]⟩

end DecomposingSurface

end Sutured
