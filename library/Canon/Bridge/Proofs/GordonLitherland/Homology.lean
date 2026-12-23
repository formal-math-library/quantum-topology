/-
The first homology of a spanning surface.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Knot.SpanningSurface
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The first homology of a spanning surface

The fundamental group of a spanning surface of a link with at least one component is free and
finitely generated, so its abelianisation is free of finite rank; every element of the fundamental
group is carried by a smooth closed curve of the surface.

## Main results

* `Knot.exists_contDiff_representsLoop`: smooth closed curves carry all classes.
* `Knot.Link.IsSpanningSurface.isFreeGroup_fundamentalGroup`
* `Knot.Link.IsSpanningSurface.free_abelianization`,
  `Knot.Link.IsSpanningSurface.finite_abelianization`
* `Knot.Link.IsSpanningSurface.exists_basis_smooth_loops`

-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Every element of the fundamental group of a smooth surface of `ℝ³` with edge is carried by a
smooth closed curve. -/
theorem exists_contDiff_representsLoop {F C : Set E3} (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {x₀ : F} (g : FundamentalGroup F x₀) :
    ∃ a : C(Circle, F), ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) ∧
      FundamentalGroup.RepresentsLoop g a := by
  obtain ⟨cs, hM, hdom, -, -⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
  let _ := cs
  have := hM
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨f, r, H, hf, hfp, -, -, hH, hH0, hH1, hbase⟩ :=
    Canon.Skein.exists_smooth_loop_homotopy (I := 𝓡∂ 2) γ
  have hf0 : f 0 = x₀ := by rw [← hH1 0, hbase]
  let p : Path x₀ x₀ := ⟨⟨fun t => f t, hf.continuous.comp continuous_subtype_val⟩,
    by simpa using hf0, by simpa [hf0] using hfp 0⟩
  have hγp : γ.Homotopic p := ⟨{
    toFun := fun q => H ((q.1 : ℝ), (q.2 : ℝ))
    continuous_toFun := H.continuous.comp (by fun_prop)
    map_zero_left := fun t => by
      show H ((0 : ℝ), (t : ℝ)) = γ t
      rw [hH0]
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [show t = (1 : unitInterval) from Subtype.ext h]; simp
      · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, Path.extend_apply]
    map_one_left := fun t => hH1 _
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · show H ((s : ℝ), (0 : ℝ)) = γ 0
        rw [hbase, γ.source]
      · show H ((s : ℝ), (1 : ℝ)) = γ 1
        rw [γ.target]
        have := hH s 0
        rw [zero_add, hbase] at this
        exact this }⟩
  have hper : Function.Periodic (fun t : ℝ => f (t / (2 * Real.pi))) (2 * Real.pi) := fun t => by
    show f ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [add_div, div_self (by positivity)]
    exact hfp _
  obtain ⟨a, ha⟩ := exists_circleMap_of_periodic (hf.continuous.comp (by fun_prop)) hper
  refine ⟨a, ?_, ?_⟩
  · have he : (fun t : ℝ => (a (Circle.exp t) : E3)) =
        (fun u : ℝ => ((f u : F) : E3)) ∘ fun t => t / (2 * Real.pi) :=
      funext fun t => by rw [ha]; rfl
    rw [he]
    exact (contMDiff_iff_contDiff.1 (hdom.contMDiff.comp hf)).comp (contDiff_id.div_const _)
  · have h := FundamentalGroup.representsLoop_fromPath p a fun t => by
      rw [ha]
      show f (2 * Real.pi * (t : ℝ) / (2 * Real.pi)) = f t
      rw [mul_div_cancel_left₀ _ (by positivity)]
    rwa [← Path.Homotopic.Quotient.eq.2 hγp, hγ] at h

namespace Link.IsSpanningSurface

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- A connected spanning surface is path connected. -/
theorem pathConnectedSpace (h : L.IsSpanningSurface F) (hC : IsConnected F) : PathConnectedSpace F := by
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hC
  exact pathConnectedSpace_of_surface h.2.2.1 h.2.2.2

/-- The fundamental group of a connected spanning surface is free. -/
theorem isFreeGroup_fundamentalGroup (h : L.IsSpanningSurface F) (hC : IsConnected F) (hn : 0 < n) (x₀ : F) :
    IsFreeGroup (FundamentalGroup F x₀) := by
  obtain ⟨cs, hM, -, -, hbd⟩ := exists_chartedSpace_of_isSurfaceAt h.2.2.1 h.2.2.2
  let _ := cs
  have := hM
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.1
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hC
  have hp : L ⟨0, hn⟩ 0 ∈ L.carrier := by exact ⟨_, ⟨_, rfl⟩, _, rfl⟩
  have hy : (⟨_, IsSurfaceWithEdgeAt.mem (h.2.2.2 _ hp) hp⟩ : F) ∉ (𝓡∂ 2).interior F := by
    rw [← ModelWithCorners.compl_boundary, notMem_compl_iff, hbd]
    exact hp
  exact Canon.SurfaceCells.isFreeGroup_of_not_mem_interior (I := 𝓡∂ 2) finrank_euclideanSpace_fin
    hy x₀

/-- The first homology of a connected spanning surface is free. -/
theorem free_abelianization (h : L.IsSpanningSurface F) (hC : IsConnected F) (hn : 0 < n) (x₀ : F) :
    Module.Free ℤ (Additive (Abelianization (FundamentalGroup F x₀))) := by
  have := h.isFreeGroup_fundamentalGroup hC hn x₀
  let e : FreeAbelianGroup (IsFreeGroup.Generators (FundamentalGroup F x₀)) ≃+
      Additive (Abelianization (FundamentalGroup F x₀)) :=
    MulEquiv.toAdditive (IsFreeGroup.toFreeGroup (FundamentalGroup F x₀)).symm.abelianizationCongr
  exact Module.Free.of_equiv
    ((FreeAbelianGroup.equivFinsupp _).symm.trans e).toIntLinearEquiv

/-- The first homology of a connected spanning surface is finitely generated. -/
theorem finite_abelianization (h : L.IsSpanningSurface F) (hC : IsConnected F) (x₀ : F) :
    Module.Finite ℤ (Additive (Abelianization (FundamentalGroup F x₀))) := by
  obtain ⟨cs, -, -, -, -⟩ := exists_chartedSpace_of_isSurfaceAt h.2.2.1 h.2.2.2
  let _ := cs
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.1
  have := h.pathConnectedSpace hC
  have hfg := Canon.fundamentalGroup_fg (x₀ := x₀) (𝓡∂ 2)
  have : Group.FG (Abelianization (FundamentalGroup F x₀)) :=
    Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
  exact Module.Finite.iff_addGroup_fg.2 inferInstance

/-- Smooth closed curves carry a basis of the first homology of a spanning surface. -/
theorem exists_basis_smooth_loops (h : L.IsSpanningSurface F) (hC : IsConnected F) (hn : 0 < n) (x₀ : F) :
    ∃ (r : ℕ) (v : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
      (g : Fin r → FundamentalGroup F x₀) (a : Fin r → C(Circle, F)),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) ∧
      (∀ i, FundamentalGroup.RepresentsLoop (g i) (a i)) ∧
      ∀ i, v i = Additive.ofMul (Abelianization.of (g i)) := by
  have := h.free_abelianization hC hn x₀
  have := h.finite_abelianization hC x₀
  let v := Module.finBasis ℤ (Additive (Abelianization (FundamentalGroup F x₀)))
  choose g hg using fun i => QuotientGroup.mk_surjective (Additive.toMul (v i))
  choose a ha using fun i => exists_contDiff_representsLoop h.2.2.1 h.2.2.2 (g i)
  exact ⟨_, v, g, a, fun i => (ha i).1, fun i => (ha i).2,
    fun i => (congrArg Additive.ofMul (hg i)).symm⟩

end Link.IsSpanningSurface

end Knot
