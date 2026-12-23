/-
The cyclic permutation of three decorated tori, and the components met by a mapping cylinder.
-/
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.TorusSurface
import Canon.Lemmas.CGP.VoidGluing
import Canon.Bordism.SumDiffeomorph
import Canon.Surface.MappingClassGroup

/-!
# The cyclic permutation of three decorated tori

A mapping cylinder of two diffeomorphisms sends every point by both of them into one connected
component of the surface, and so does an isotopy.  The cyclic permutation of three copies of the
decorated torus with the zero class thus differs from its inverse, as a mapping class and for
mapping cylinders.

## Main definitions and results

* `CGP.DecoratedCobordism.IsMappingCylinder.connectedComponent_eq`: two diffeomorphisms with one
  mapping cylinder agree on connected components.
* `Surface.SmoothIsotopicThrough.connectedComponent_eq`: so do two isotopic diffeomorphisms.
* `CGP.torusTriple`, `CGP.torusCycle`: three tori and their cyclic permutation.
* `CGP.connectedComponent_torusCycle_ne`: on connected components the cyclic permutation is not
  its own inverse.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold Set

noncomputable section

/-- Two smoothly isotopic diffeomorphisms send every point into one connected component. -/
theorem Surface.SmoothIsotopicThrough.connectedComponent_eq {E H S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace S] [ChartedSpace H S] {G : Subgroup (S ≃ₜ S)} {f g : S ≃ₜ S}
    (h : Surface.SmoothIsotopicThrough I G f g) (x : S) :
    connectedComponent (f x) = connectedComponent (g x) := by
  obtain ⟨F, -, hF, rfl, rfl⟩ := h
  have hc : Continuous fun t : ℝ => F t x := hF.continuous.comp (Continuous.prodMk_left x)
  exact _root_.connectedComponent_eq ((isPreconnected_range hc).subset_connectedComponent
    ⟨1, rfl⟩ ⟨0, rfl⟩) |>.symm

namespace CGP

variable {r : ℕ}

/-- Two diffeomorphisms with a common mapping cylinder send every point into one connected
component of the target. -/
theorem DecoratedCobordism.IsMappingCylinder.connectedComponent_eq [NeZero r]
    {S S' : DecoratedSurface r}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hf : M.IsMappingCylinder f) (hg : M.IsMappingCylinder g) (x : S.surface.carrier) :
    connectedComponent (g x) = connectedComponent (f x) := by
  obtain ⟨ψ, hψ, -⟩ := hf
  obtain ⟨χ, hχ, -⟩ := hg
  have hψ' : IsCylinderMap M.toBordismB f ψ := hψ
  have hχ' : IsCylinderMap M.toBordismB g χ := hχ
  let p : Icc (0 : ℝ) 1 → S'.surface.carrier := fun t => (χ (ψ.symm (t, f x))).2
  have hc : Continuous p := continuous_snd.comp
    (χ.continuous.comp (ψ.symm.continuous.comp (Continuous.prodMk_left (f x))))
  have h0 : p ⟨0, left_mem_Icc.2 zero_le_one⟩ = g x := by
    show (χ (ψ.symm (_, f x))).2 = g x
    rw [← hψ'.apply_inEnd_eq x, ψ.symm_apply_apply, hχ'.apply_inEnd_eq]
  have h1 : p ⟨1, right_mem_Icc.2 zero_le_one⟩ = f x := by
    show (χ (ψ.symm (_, f x))).2 = f x
    rw [← hψ'.apply_outEnd_eq (f x), ψ.symm_apply_apply, hχ'.apply_outEnd_eq]
  exact _root_.connectedComponent_eq
    ((isPreconnected_range hc).subset_connectedComponent ⟨_, h0⟩ ⟨_, h1⟩)

variable (r)

/-- The disjoint union of three decorated tori with the zero class. -/
abbrev torusTriple : DecoratedSurface r :=
  ((torusSurface r 0).sum (torusSurface r 0)).sum (torusSurface r 0)

/-- The three tori have no marked point. -/
theorem marks_torusTriple : (torusTriple r).marks = ∅ :=
  DecoratedSurface.sum_marks_eq_empty (DecoratedSurface.sum_marks_eq_empty rfl rfl) rfl

/-- The class of the three tori is zero. -/
theorem cohomologyClass_torusTriple : (torusTriple r).cohomologyClass = 0 :=
  DecoratedSurface.sum_cohomologyClass_eq_zero
    (DecoratedSurface.sum_cohomologyClass_eq_zero rfl rfl) rfl

/-- The cyclic permutation of the three tori, the first to the second, the second to the third
and the third to the first. -/
def torusCycle :
    (torusTriple r).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (torusTriple r).surface.carrier :=
  (ClosedOrientedManifold.sumComm (flatTorus.sum flatTorus) flatTorus).trans
    (ClosedOrientedManifold.sumAssoc flatTorus flatTorus flatTorus).symm

/-- The cyclic permutation on the three tori. -/
theorem torusCycle_apply (x : FlatTorus 2) :
    torusCycle r (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr x) ∧
      torusCycle r (Sum.inl (Sum.inr x)) = Sum.inr x ∧
      torusCycle r (Sum.inr x) = Sum.inl (Sum.inl x) :=
  ⟨rfl, rfl, rfl⟩

/-- The cyclic permutation is in the group of diffeomorphisms of the three tori. -/
theorem torusCycle_mem_diffeoGroup : (torusCycle r).toHomeomorph ∈
    Surface.diffeoGroup (torusTriple r).surface.orientation
      (MarkedPoint.pt '' (torusTriple r).marks) := by
  refine ⟨⟨⟨(torusCycle r).contMDiff, (torusCycle r).symm.contMDiff, ?_⟩, ?_⟩, ?_⟩
  · exact Manifold.Orientation.Preserves.diffeomorph_trans
      (ClosedOrientedManifold.preserves_sumComm _ _)
      (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _)
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · change _ '' _ = _
    rw [marks_torusTriple, image_empty, image_empty]

/-- The cyclic permutation carries base points to base points. -/
theorem torusCycle_base_mem_range (i : Fin (torusTriple r).numComponentsB) :
    torusCycle r ((torusTriple r).base i) ∈ range (torusTriple r).base := by
  obtain ⟨h₁, h₂, h₃⟩ := torusCycle_apply r (0 : FlatTorus 2)
  let T := torusSurface r 0
  have b₁ : ∀ i, (torusTriple r).base (Fin.castAdd 1 (Fin.castAdd 1 i)) =
      Sum.inl (Sum.inl (0 : FlatTorus 2)) := fun i =>
    ((T.sum T).sumBase_castAdd T _).trans (congrArg Sum.inl (T.sumBase_castAdd T i))
  have b₂ : ∀ i, (torusTriple r).base (Fin.castAdd 1 (Fin.natAdd 1 i)) =
      Sum.inl (Sum.inr (0 : FlatTorus 2)) := fun i =>
    ((T.sum T).sumBase_castAdd T _).trans (congrArg Sum.inl (T.sumBase_natAdd T i))
  have b₃ : ∀ i, (torusTriple r).base (Fin.natAdd (1 + 1) i) =
      Sum.inr (0 : FlatTorus 2) := fun i => (T.sum T).sumBase_natAdd T i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      exact ⟨_, ((b₂ (0 : Fin 1)).trans h₁.symm).trans (congrArg _ (b₁ i).symm)⟩
    | right i =>
      exact ⟨_, ((b₃ (0 : Fin 1)).trans h₂.symm).trans (congrArg _ (b₂ i).symm)⟩
  | right i =>
    exact ⟨_, ((b₁ (0 : Fin 1)).trans h₃.symm).trans (congrArg _ (b₃ i).symm)⟩

/-- On connected components the cyclic permutation is not its inverse: applied twice to the
first torus it does not come back to it. -/
theorem connectedComponent_torusCycle_ne (x : FlatTorus 2) :
    connectedComponent (torusCycle r (torusCycle r (Sum.inl (Sum.inl x)))) ≠
      connectedComponent (Sum.inl (Sum.inl x) : (torusTriple r).surface.carrier) := by
  have e : torusCycle r (torusCycle r (Sum.inl (Sum.inl x))) = Sum.inr x :=
    (congrArg (torusCycle r) (torusCycle_apply r x).1).trans (torusCycle_apply r x).2.1
  rw [e]
  intro h
  have h' : (Sum.inr x : (torusTriple r).surface.carrier) ∈
      connectedComponent (Sum.inl (Sum.inl x) : (torusTriple r).surface.carrier) :=
    h ▸ mem_connectedComponent
  have hs : connectedComponent (Sum.inl (Sum.inl x) : (torusTriple r).surface.carrier) ⊆
      range Sum.inl :=
    IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := hs h'
  exact Sum.inl_ne_inr hy

end CGP
