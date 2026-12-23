/-
The ends of a bordism identified with a cylinder.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.Manifold.HalfLine

/-!
# The ends of a cylinder

A bordism `W` from `M` to `N` which is identified with the cylinder `[0, 1] × N` through a map
`f : M → N` (`CGP.IsCylinderMap`) has its incoming end at the bottom of the cylinder, read
through `f`, and its outgoing end at the top.  So the point `f x` of the outgoing end lies in the
connected component of the point `x` of the incoming end, and a point `y` of the outgoing end
which lies in that component lies in the connected component of `f x` in `N`.

## Main results

* `CGP.IsCylinderMap.apply_inEnd`, `CGP.IsCylinderMap.apply_outEnd`: the two ends in the
  coordinates of the cylinder.
* `CGP.IsCylinderMap.outEnd_mem_connectedComponent`: `f x` at the top is joined to `x` at the
  bottom.
* `CGP.IsCylinderMap.mem_connectedComponent_of_outEnd_mem`: only the points of the component of
  `f x` are.
* `CGP.DecoratedCobordism.IsMappingCylinder.outEnd_mem_connectedComponent` and
  `CGP.DecoratedCobordism.IsMappingCylinder.mem_connectedComponent_of_outEnd_mem`: the same
  for mapping cylinders of decorated surfaces.
-/

open scoped Manifold ContDiff
open BordismB Set

namespace CGP

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : M.carrier → N.carrier}
  {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}

/-- A cylinder map carries the incoming end to the bottom `{0} × N` of the cylinder, through the
map `f`. -/
theorem IsCylinderMap.apply_inEnd (h : IsCylinderMap W f ψ) (x : M.carrier) :
    ((ψ (W.inEnd x)).1 : ℝ) = 0 ∧ (ψ (W.inEnd x)).2 = f x := by
  obtain ⟨-, ε, hε, hin, -⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    rwa [Manifold.halfLineCoord, max_self] at this
  have h1 := hin (Manifold.halfLineMk 0, x) (by rw [h0]; exact hε)
  rw [h0, zero_div] at h1
  exact h1

/-- A cylinder map carries the outgoing end to the top `{1} × N` of the cylinder, by the
identity. -/
theorem IsCylinderMap.apply_outEnd (h : IsCylinderMap W f ψ) (y : N.carrier) :
    ((ψ (W.outEnd y)).1 : ℝ) = 1 ∧ (ψ (W.outEnd y)).2 = y := by
  obtain ⟨-, ε, hε, -, hout⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    rwa [Manifold.halfLineCoord, max_self] at this
  have h1 := hout (Manifold.halfLineMk 0, y) (by rw [h0]; exact hε)
  rw [h0, zero_div, sub_zero] at h1
  exact h1

/-- In a bordism identified with the cylinder over `N` through the map `f`, the point `f x` of
the outgoing end lies in the connected component of the point `x` of the incoming end: the two
are joined by the segment over `f x`. -/
theorem IsCylinderMap.outEnd_mem_connectedComponent (h : IsCylinderMap W f ψ) (x : M.carrier) :
    W.outEnd (f x) ∈ connectedComponent (W.inEnd x) := by
  have hconn : IsPreconnected (ψ.symm '' ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ {f x})) :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ ψ.symm.continuous.continuousOn
  have hin : W.inEnd x ∈ ψ.symm '' ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ {f x}) :=
    ⟨ψ (W.inEnd x), ⟨mem_univ _, (h.apply_inEnd x).2⟩, ψ.symm_apply_apply _⟩
  have hout : W.outEnd (f x) ∈ ψ.symm '' ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ {f x}) :=
    ⟨ψ (W.outEnd (f x)), ⟨mem_univ _, (h.apply_outEnd (f x)).2⟩, ψ.symm_apply_apply _⟩
  exact hconn.subset_connectedComponent hin hout

/-- In a bordism identified with the cylinder over `N` through the map `f`, a point `y` of the
outgoing end which lies in the connected component of the point `x` of the incoming end lies in
the connected component of `f x` in `N`. -/
theorem IsCylinderMap.mem_connectedComponent_of_outEnd_mem (h : IsCylinderMap W f ψ)
    {x : M.carrier} {y : N.carrier} (hy : W.outEnd y ∈ connectedComponent (W.inEnd x)) :
    y ∈ connectedComponent (f x) := by
  have hc : Continuous fun w => (ψ w).2 := continuous_snd.comp ψ.continuous
  have hconn := (isPreconnected_connectedComponent (x := W.inEnd x)).image _ hc.continuousOn
  have h1 : f x ∈ (fun w => (ψ w).2) '' connectedComponent (W.inEnd x) :=
    ⟨_, mem_connectedComponent, (h.apply_inEnd x).2⟩
  have h2 : y ∈ (fun w => (ψ w).2) '' connectedComponent (W.inEnd x) :=
    ⟨_, hy, (h.apply_outEnd y).2⟩
  exact hconn.subset_connectedComponent h1 h2

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {X : DecoratedCobordism S S'}

/-- In a mapping cylinder of `g` the point `g x` of the outgoing end lies in the connected
component of the point `x` of the incoming end. -/
theorem IsMappingCylinder.outEnd_mem_connectedComponent (h : X.IsMappingCylinder g)
    (x : S.surface.carrier) :
    X.toBordismB.outEnd (g x) ∈ connectedComponent (X.toBordismB.inEnd x) := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.outEnd_mem_connectedComponent x

/-- In a mapping cylinder of `g`, a point `y` of the outgoing end which lies in the connected
component of the point `x` of the incoming end lies in the connected component of `g x`. -/
theorem IsMappingCylinder.mem_connectedComponent_of_outEnd_mem (h : X.IsMappingCylinder g)
    {x : S.surface.carrier} {y : S'.surface.carrier}
    (hy : X.toBordismB.outEnd y ∈ connectedComponent (X.toBordismB.inEnd x)) :
    y ∈ connectedComponent (g x) := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact hψ.mem_connectedComponent_of_outEnd_mem hy

end DecoratedCobordism

end CGP
