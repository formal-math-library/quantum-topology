/-
Collars and components of the surfaces with a complexity in a closed orientable 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.Surface.DiscType

/-!
# Surfaces in a closed 3-manifold

A subset of a closed orientable 3-manifold that has a complexity `χ₋` is a finite union of compact
connected orientable surfaces.  It is a locally flat closed surface if and only if it has a
two-sided collar.

## Main results

* `Checks.SurfaceDuality.isProperSubmanifold_of_isTwoSidedCollar`: a surface with a collar.
* `Checks.SurfaceDuality.exists_isTwoSidedCollar_of_isProperSubmanifold`: the collar.
* `Checks.SurfaceDuality.exists_closed_pieces`: the components.
-/

open Set Topology Checks.DualSurface

noncomputable section

namespace Checks.SurfaceDuality

variable {X : Type} [TopologicalSpace X] {S : Set X} {k : ℕ}

/-- A surface with a two-sided collar in a closed 3-manifold has no boundary and is locally flat. -/
theorem isProperSubmanifold_of_isTwoSidedCollar (hX : Canon.IsClosedTopologicalManifold 3 X)
    (hk : Surface.HasChiMinus S k) {c : ↥S × ℝ → X} (hc : IsTwoSidedCollar c) :
    TopManifold.IsProperSubmanifold 3 2 S ∧ ∀ s : ↥S, Surface.IsPlanarAt s := by
  have := hX.t2Space
  have := hX.secondCountable
  have hScl : IsClosed S := (isCompact_iff_compactSpace.2 hk.compactSpace).isClosed
  have h2 : Canon.IsTwoSided S := ⟨fun p => c (p.1, p.2), hc.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal), fun s => hc.apply_zero s⟩
  have hS : Canon.IsTopologicalManifoldWithBoundary 2 S := by
    obtain ⟨n, C, g, b, hopen, -, hcover, htype, -⟩ := hk
    refine ⟨inferInstance, inferInstance, fun s => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ s)
    obtain ⟨e, he⟩ := (htype j).isOrientableManifold_other.1.exists_chart ⟨s, hj⟩
    have : Nonempty (C j) := ⟨⟨s, hj⟩⟩
    refine ⟨((hopen j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans e,
      ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe, mem_inter_iff,
      mem_preimage]
    refine ⟨hj, ?_⟩
    rw [show s = ((⟨s, hj⟩ : C j) : ↥S) from rfl, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact he
  have hb := h2.isLocallyBicollared
  refine ⟨Canon.IsProperlyEmbeddedSurface.isProperSubmanifold
    ⟨hScl, hS, hb.image_manifoldBoundary_eq hS, hb⟩, fun s => ?_⟩
  by_contra hs
  have h1 : s ∈ Canon.manifoldBoundary 2 S := hs
  have h3 := (hb.mem_manifoldBoundary_iff hS s).2 h1
  exact h3 (hX.interior_eq_univ ▸ mem_univ _)

/-- A locally flat surface with a complexity in a closed orientable 3-manifold has a two-sided
collar. -/
theorem exists_isTwoSidedCollar_of_isProperSubmanifold (hX : Canon.IsClosedTopologicalManifold 3 X)
    (hXo : Canon.IsOrientableManifold 3 X) (hk : Surface.HasChiMinus S k)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) : ∃ c : ↥S × ℝ → X, IsTwoSidedCollar c := by
  have := hX.t2Space
  have := hX.secondCountable
  obtain ⟨n, C, g, b, hopen, hdisj, hcover, htype, -⟩ := hk
  obtain ⟨c, hc, hc0⟩ := hS.isTwoSided_of_isOrientableManifold hX hXo
    (Canon.isOrientableManifold_of_pieces ⟨inferInstance, inferInstance, hS.exists_surfaceChart⟩
      C hopen hdisj hcover fun j => (htype j).isOrientableManifold_other)
  let z : ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm ⟨0, by simp⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight z).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ : φ 0 = ⟨0, by simp⟩ := by simp [φ, z]
  refine ⟨fun p => c (p.1, φ p.2), hc.comp ((Homeomorph.refl S).prodCongr φ).isOpenEmbedding,
    fun s => ?_⟩
  rw [hφ, hc0]

/-- A surface without boundary that has a complexity is a finite union of open and closed parts that
are closed connected orientable surfaces. -/
theorem exists_closed_pieces (hk : Surface.HasChiMinus S k)
    (hp : ∀ s : ↥S, Surface.IsPlanarAt s) :
    ∃ (n : ℕ) (C : Fin n → Set ↥S) (g : Fin n → ℕ), (∀ j, IsClopen (C j)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = univ ∧
        ∀ j, Surface.IsOfType (Subtype.val '' C j : Set X) (g j) 0 0 := by
  obtain ⟨n, C, g, b, hopen, hdisj, hcover, htype, -⟩ := hk
  refine ⟨n, C, g, fun j => ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_), hopen j⟩,
    hdisj, hcover, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
    filter_upwards [(hopen i).mem_nhds hi] with x hx hxj
    exact (hdisj fun h : i = j => hy (h ▸ hi)).le_bot ⟨hx, hxj⟩
  · have hb : b j = 0 := (htype j).eq_zero_of_forall_isPlanarAt fun y => by
      obtain ⟨e, he⟩ := hp (y : ↥S)
      have : Nonempty (C j) := ⟨y⟩
      exact ⟨((hopen j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        by simpa⟩
    exact (hb ▸ htype j).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (C j))

end Checks.SurfaceDuality
