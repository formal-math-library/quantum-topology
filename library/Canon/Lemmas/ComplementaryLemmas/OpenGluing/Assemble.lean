/-
Isomorphisms of the pieces of a surface with holes give an isomorphism of the surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.PieceMap

/-!
# Assembling an isomorphism from pieces

A surface with holes is the disjoint union of its pieces.  If the pieces of two surfaces correspond
and corresponding pieces are isomorphic, so are the surfaces, and the boundary circles correspond.

## Main results

* `boundaryParam_notMem_interior`, `mem_interior_surface`: the points of the boundary circles are
  the boundary points of the surface.
* `exists_assembled`: the isomorphism of the surfaces.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']
  [ChartedSpace ℂ X'] {n n' : ℕ}

omit [ChartedSpace ℂ X] in
/-- The points on the edge of a hole are not inside a part without the hole. -/
theorem symm_notMem_interior {χ : OpenPartialHomeomorph X ℂ}
    (h : Metric.closedBall 0 1 ⊆ χ.target) {P : Set X}
    (hP : Disjoint P (χ.symm '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    χ.symm z ∉ interior P := fun h' => by
  have h1 : χ.symm ⁻¹' interior P ∈ 𝓝 z :=
    (χ.continuousAt_symm (h hz)).preimage_mem_nhds (isOpen_interior.mem_nhds h')
  rw [← closure_ball _ one_ne_zero] at hz
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hz _ h1
  exact disjoint_left.1 hP (interior_subset hw) ⟨w, hw', rfl⟩

/-- The points of a boundary circle are not inside. -/
theorem boundaryParam_notMem_interior (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∉ interior c.surface :=
  symm_notMem_interior (c.closedBall_subset i)
    (disjoint_left.2 fun _ (hx : _ ∈ c.surface) => hx i) (inv_mem_closedBall ζ)

/-- The other points of the surface are inside. -/
theorem mem_interior_surface [T2Space X] (c : BoundaryCoordinates X n) {x : X}
    (hx : ∀ i, x ∉ disc c i) : x ∈ interior c.surface := by
  refine mem_interior.2 ⟨⋂ i, (disc c i)ᶜ, fun y hy i hi => ?_,
    isOpen_iInter_of_finite fun i => (isCompact_disc c i).isClosed.isOpen_compl, mem_iInter.2 hx⟩
  exact mem_iInter.1 hy i (image_mono Metric.ball_subset_closedBall hi)

/-- A map that is given on each component by a continuous one is continuous. -/
theorem continuousOn_of_components {Y Z I : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    [TopologicalSpace Z] {P : Set Y} {a : Y → I} {Φ : I → Y → Z}
    (ha : ∀ x, ∀ y ∈ connectedComponent x, a y = a x)
    (hc : ∀ x ∈ P, ContinuousWithinAt (Φ (a x)) (connectedComponent x ∩ P) x) :
    ContinuousOn (fun x => Φ (a x) x) P := fun x hx => by
  have hn : connectedComponent x ∈ 𝓝[P] x :=
    mem_nhdsWithin_of_mem_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  refine ((hc x hx).mono_of_mem_nhdsWithin (inter_mem hn self_mem_nhdsWithin)
    ).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn] with y hy
  rw [ha x y hy]

/-- **An isomorphism of surfaces from isomorphisms of their pieces.** -/
theorem exists_assembled [T2Space X] (c : BoundaryCoordinates X n) (c' : BoundaryCoordinates X' n')
    (hole : ∀ x, ∃ i, c.point i ∈ connectedComponent x)
    (hole' : ∀ x, ∃ i, c'.point i ∈ connectedComponent x) (κ : Fin n → Fin n') (h : Fin n → Prop)
    (Q : Fin n → Fin n' → (Circle ≃ₜ Circle) → Prop)
    (hκ : ∀ i j, c'.point (κ i) ∈ connectedComponent (c'.point (κ j)) ↔
      c.point i ∈ connectedComponent (c.point j))
    (hκ' : ∀ k, ∃ i, c'.point k ∈ connectedComponent (c'.point (κ i)))
    (H : ∀ i, ∃ Φ Ψ, PieceMap (h i) (piece c i) (piece c' (κ i)) Φ Ψ ∧
      ∀ j, c.point j ∈ connectedComponent (c.point i) → ∃ k ψ, Q j k ψ ∧
        ∀ ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam k (ψ ζ)) :
    ∃ (Φ : X → X') (Ψ : X' → X) (s : Fin n ≃ Fin n') (ψ : Fin n → (Circle ≃ₜ Circle)),
      BijOn Φ c.surface c'.surface ∧ InvOn Ψ Φ c.surface c'.surface ∧
      ContinuousOn Φ c.surface ∧ ContinuousOn Ψ c'.surface ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ
        (interior c.surface \ ⋃ i ∈ {i | ¬ h i}, connectedComponent (c.point i)) ∧
      ∀ j, Q j (s j) (ψ j) ∧ ∀ ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam (s j) (ψ j ζ) := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have := ChartedSpace.locallyConnectedSpace ℂ X'
  choose Φ Ψ hΦ hj using H
  choose k ψ hQ hψ using hj
  -- the piece of a point
  have hr : ∀ K : ConnectedComponents X, ∃ i, ConnectedComponents.mk (c.point i) = K := fun K => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨i, hi⟩ := hole x
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2 hi⟩
  choose r hr using hr
  have hq : ∀ K : ConnectedComponents X', ∃ i,
      ConnectedComponents.mk (c'.point (κ (r (ConnectedComponents.mk (c.point i))))) = K :=
    fun K => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨k, hk⟩ := hole' y
      obtain ⟨i, hi⟩ := hκ' k
      refine ⟨i, ?_⟩
      rw [← ConnectedComponents.coe_eq_coe'.2 hk, ConnectedComponents.coe_eq_coe'.2 hi]
      exact ConnectedComponents.coe_eq_coe'.2
        ((hκ _ _).2 (ConnectedComponents.coe_eq_coe'.1 (hr _)))
  choose q hq using hq
  let a : X → Fin n := fun x => r (ConnectedComponents.mk x)
  let a' : X' → Fin n := fun y => a (c.point (q (ConnectedComponents.mk y)))
  have ha : ∀ x, x ∈ connectedComponent (c.point (a x)) := fun x =>
    ConnectedComponents.coe_eq_coe'.1 (hr _).symm
  have ha' : ∀ y, y ∈ connectedComponent (c'.point (κ (a' y))) := fun y =>
    ConnectedComponents.coe_eq_coe'.1 (hq _).symm
  have hac : ∀ x, ∀ y ∈ connectedComponent x, a y = a x := fun x y hy =>
    congrArg r (ConnectedComponents.coe_eq_coe'.2 hy)
  have hac' : ∀ x, ∀ y ∈ connectedComponent x, a' y = a' x := fun x y hy =>
    congrArg (fun K => a (c.point (q K))) (ConnectedComponents.coe_eq_coe'.2 hy)
  have haa : ∀ x, a (c.point (a x)) = a x := fun x => congrArg r (hr _)
  have haF : ∀ x, ∀ y ∈ connectedComponent (c'.point (κ (a x))), a' y = a x := fun x y hy => by
    have h1 := (connectedComponent_eq hy).trans (connectedComponent_eq (ha' y)).symm ▸
      mem_connectedComponent (x := c'.point (κ (a x)))
    have h2 := hac _ _ ((hκ _ _).1 h1)
    rw [haa] at h2
    exact (h2.trans (haa _)).symm
  let F : X → X' := fun x => Φ (a x) x
  let F' : X' → X := fun y => Ψ (a' y) y
  have hF : ∀ x ∈ c.surface, F x ∈ piece c' (κ (a x)) := fun x hx =>
    (hΦ (a x)).bijOn.mapsTo ⟨ha x, hx⟩
  have hF' : ∀ y ∈ c'.surface, F' y ∈ piece c (a' y) := fun y hy =>
    (hΦ (a' y)).bijOn_symm.mapsTo ⟨ha' y, hy⟩
  have hinv : InvOn F' F c.surface c'.surface := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · change Ψ (a' (F x)) (F x) = x
      rw [haF x _ (hF x hx).1]
      exact (hΦ (a x)).invOn.1 ⟨ha x, hx⟩
    · change Φ (a (F' y)) (F' y) = y
      rw [hac _ _ (hF' y hy).1, haa]
      exact (hΦ (a' y)).invOn.2 ⟨ha' y, hy⟩
  have hbij : BijOn F c.surface c'.surface :=
    hinv.bijOn (fun x hx => (hF x hx).2) fun y hy => (hF' y hy).2
  have hcF : ContinuousOn F c.surface := continuousOn_of_components hac fun x hx =>
    connectedComponent_eq (ha x) ▸ (hΦ (a x)).continuousOn x ⟨ha x, hx⟩
  have hcF' : ContinuousOn F' c'.surface := continuousOn_of_components hac' fun y hy =>
    connectedComponent_eq (ha' y) ▸ (hΦ (a' y)).continuousOn_symm y ⟨ha' y, hy⟩
  -- the boundary circles
  let s : Fin n → Fin n' := fun j => k (a (c.point j)) j (ha _)
  let ψ' : Fin n → (Circle ≃ₜ Circle) := fun j => ψ (a (c.point j)) j (ha _)
  have hbd : ∀ j ζ, F (c.boundaryParam j ζ) = c'.boundaryParam (s j) (ψ' j ζ) := fun j ζ => by
    change Φ (a (c.boundaryParam j ζ)) _ = _
    rw [hac _ _ (disc_subset_connectedComponent c j (boundaryParam_mem_disc c j ζ))]
    exact hψ _ j (ha _) ζ
  have hs : Bijective s := by
    constructor
    · intro j j' h
      by_contra hne
      have h1 : F (c.boundaryParam j ((ψ' j).symm 1)) =
          F (c.boundaryParam j' ((ψ' j').symm 1)) := by
        rw [hbd, hbd, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, h]
      have h2 := hbij.injOn (boundaryParam_mem_surface c j _) (boundaryParam_mem_surface c j' _) h1
      exact disjoint_left.1 (c.pairwise_disjoint hne) (boundaryParam_mem_disc c j _)
        (h2 ▸ boundaryParam_mem_disc c j' _)
    · intro l
      obtain ⟨x, hx, hxl⟩ := hbij.surjOn (boundaryParam_mem_surface c' l 1)
      obtain ⟨j, hj⟩ : ∃ j, x ∈ disc c j := by
        by_contra! h
        exact boundaryParam_notMem_interior c' l 1
          (hxl ▸ mapsTo_interior_of_bijOn hbij hcF (mem_interior_surface c h))
      obtain ⟨ζ, rfl⟩ := exists_boundaryParam_eq c j hj hx
      refine ⟨j, ?_⟩
      by_contra hne
      rw [hbd] at hxl
      exact disjoint_left.1 (c'.pairwise_disjoint hne) (boundaryParam_mem_disc c' _ _)
        (hxl ▸ boundaryParam_mem_disc c' l 1)
  refine ⟨F, F', Equiv.ofBijective s hs, ψ', hbij, hinv, hcF, hcF', ?_,
    fun j => ⟨hQ _ j (ha _), hbd j⟩⟩
  rintro x ⟨hx, hxh⟩
  have hi : h (a x) := by
    by_contra hi
    exact hxh (mem_biUnion (x := a x) hi (ha x))
  have hx' : x ∈ interior (piece c (a x)) := by
    rw [piece, interior_inter, isOpen_connectedComponent.interior_eq]
    exact ⟨ha x, hx⟩
  refine ((((hΦ (a x)).mdifferentiableOn hi x hx').mdifferentiableAt
    (isOpen_interior.mem_nhds hx')).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  exact congrArg (fun i => Φ i y) (hac x y hy)

end ComplementaryLemmas.GluingStage
