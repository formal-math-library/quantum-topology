/-
Balls among the pieces of a cut-open exterior.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.CutBalls
import Canon.Lemmas.Manifold3.CutAlongSurface
import Canon.Lemmas.SkeinStructure.Guts.PieceRetraction
import Canon.Lemmas.SkeinStructure.StateSurface.RadialPush
import Canon.Lemmas.TopManifold.InteriorSimplyConnected

/-!
# The balls of a disc system of a cut-open exterior

Let an exterior of a link adapted to a surface be cut along the surface and then along slabs of
proper discs. If the loops of a piece off the surface die off the surface in the sphere, they die
in the cut-open exterior, by the radial push, hence in the piece, by the retraction onto it, and
the piece is a ball.

## Main results

* `SkeinStructure.Guts.exists_cutRetraction`
* `SkeinStructure.Guts.nonempty_homeomorph_closedBall_of_loops`
-/

open Set Topology Metric Manifold3
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The complement of the surface in the sphere retracts onto the cut-open exterior off the
surface, by the radial push. -/
theorem exists_cutRetraction (hE : L.IsExteriorAdaptedTo F E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' F) π) :
    ∃ ret : C(↥Fᶜ, X), ∀ (v : X) (hv : (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F),
      ret ⟨π v, hv⟩ = v := by
  obtain ⟨G, -, hG1, hGE, -, hGFc⟩ := exists_radialPush hE
  obtain ⟨e, he⟩ := Manifold3.IsCutAlongSurface.nonempty_homeomorph_compl hπ
  have hsub : Fᶜ ⊆ L.carrierᶜ := fun v hv hvL => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hvL
    exact hv (StateSurface.mem_of_isExteriorAdaptedTo hE i hi)
  let r : C(↥Fᶜ, ↥(Subtype.val ⁻¹' F : Set E)ᶜ) :=
    ⟨fun v => ⟨⟨G (1, ⟨v, hsub v.2⟩), hG1 _⟩, fun hv => v.2 (hGFc 1 _ hv)⟩, by fun_prop⟩
  refine ⟨⟨fun v => e.symm (r v), by fun_prop⟩, fun v hv => ?_⟩
  have h0 : (r ⟨π v, hv⟩ : E) = π v :=
    Subtype.ext (congrArg Subtype.val (hGE 1 ⟨π v, hsub hv⟩ (π v).2) :)
  have hv' : r ⟨π v, hv⟩ = e ⟨v, hv⟩ := Subtype.ext (h0.trans (he ⟨v, hv⟩).symm)
  show ((e.symm (r ⟨π v, hv⟩) : X)) = v
  rw [hv', e.symm_apply_apply]

/-- A loop of the cut-open exterior off the surface that dies off the surface in the sphere dies
in the cut-open exterior. -/
theorem homotopic_refl_of_image (hE : L.IsExteriorAdaptedTo F E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' F) π) {x : X} (p : Path x x)
    (hp : ∀ t, (π (p t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F)
    (h : ∀ (y : ↥Fᶜ) (q : Path y y),
      (∀ t, (q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = π (p t)) →
        q.Homotopic (Path.refl y)) :
    p.Homotopic (Path.refl x) := by
  obtain ⟨g, hfix⟩ := exists_cutRetraction hE hπ
  have hc : Continuous π := hπ.2.2.1
  have hx : (π x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F := by simpa using hp 0
  let q : Path (⟨π x, hx⟩ : ↥Fᶜ) ⟨π x, hx⟩ :=
    { toFun := fun t => ⟨π (p t), hp t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have h' := ((h _ q fun t => rfl).map g).pathCast (hfix x hx).symm (hfix x hx).symm
  convert h' using 1
  · exact Path.ext (funext fun t => (hfix _ (hp t)).symm)
  · exact Path.ext (funext fun t => (hfix x hx).symm)

/-- **A piece of the cut-open exterior is a ball if the loops in it off the surface die off the
surface in the sphere.** -/
theorem nonempty_homeomorph_closedBall_of_loops (hE : L.IsExteriorAdaptedTo F E) {X : Type}
    [TopologicalSpace X] [ConnectedSpace X] {π : X → E}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' F) π) (hirr : IsIrreducible X)
    (hXb : (TopManifold.boundary 3 X).Nonempty) {m : ℕ}
    {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X} (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hb : ∀ i p, s i p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) {x : X}
    (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})
    (hloop : ∀ (y : ↥Fᶜ) (q : Path y y),
      (∀ t, ∃ v ∈ connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x,
        v ∉ TopManifold.boundary 3 X ∧ (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = q t) →
        q.Homotopic (Path.refl y)) :
    Nonempty (↥(connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨hcpt, hX, -, -, -, hsub, -, -⟩ := id hπ
  have := hX.t2Space
  refine nonempty_homeomorph_closedBall_compl_slabs hX hirr hXb hs hd hb hx ?_
  set Y := {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} with hYdef
  have hY := isTopologicalManifold_compl_slabs hX hs hd
  have := hY.locallyPathConnectedSpace
  have hYc : IsClosed Y := by
    simp only [hYdef, ofPred_forall]
    exact isClosed_iInter fun i =>
      ((hs i).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  set C := connectedComponent (⟨x, hx⟩ : Y) with hC
  set A := connectedComponentIn Y x
  have hA : A = Subtype.val '' C := connectedComponentIn_eq_image (show x ∈ Y from hx)
  have hCo : IsOpen C := isOpen_connectedComponent
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hCm : TopManifold.IsTopologicalManifold 3 C := hY.of_isOpen hCo
  have := hCm.pathConnectedSpace
  let ι : C(C, A) := ⟨fun c => ⟨(c : Y), hA ▸ mem_image_of_mem _ c.2⟩, by fun_prop⟩
  let e : C ≃ₜ A :=
    (IsEmbedding.subtypeVal.homeomorphImage C).trans (Homeomorph.setCongr hA.symm)
  have hAc : IsClosed A :=
    hA ▸ hYc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hrest : IsClosed (Y \ A) := by
    rw [show Y \ A = Subtype.val '' Cᶜ by
      rw [hA]
      ext v
      exact ⟨fun ⟨hv, hvC⟩ => ⟨⟨v, hv⟩, fun h => hvC ⟨_, h, rfl⟩, rfl⟩,
        fun ⟨w, hw, hwv⟩ => ⟨hwv ▸ w.2, fun ⟨w', hw', he⟩ =>
          hw (Subtype.ext (he.trans hwv.symm) ▸ hw')⟩⟩]
    exact hYc.isClosedEmbedding_subtypeVal.isClosedMap _ hCo.isClosed_compl
  have hApc : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.2
    (e.surjective.pathConnectedSpace e.continuous)
  have : SimplyConnectedSpace C := by
    refine TopManifold.simplyConnectedSpace_of_loops_compl_boundary hCm fun c p hp => ?_
    let pA := p.map e.continuous
    have hoffb : ∀ t, (pA t : X) ∉ TopManifold.boundary 3 X := fun t hb' => by
      refine hp t ?_
      rw [TopManifold.boundary_subtype_of_isOpen hCo]
      exact (mem_boundary_compl_slabs_iff hX hs hd _).2 (Or.inl hb')
    have hoff : ∀ t, (π (pA t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ F := fun t hF =>
      hoffb t (hsub hF)
    have hnull : (pA.map continuous_subtype_val).Homotopic (Path.refl _) :=
      homotopic_refl_of_image hE hπ _ hoff fun y q hq =>
        hloop y q fun t => ⟨_, (pA t).2, hoffb t, (hq t).symm⟩
    have h := (homotopic_refl_piece hs hd hApc
      (fun a ha => connectedComponentIn_subset _ _ ha) hAc hrest pA hnull).map
        (⟨e.symm, e.symm.continuous⟩ : C(A, C))
    have h' := h.pathCast (e.symm_apply_apply c).symm (e.symm_apply_apply c).symm
    convert h' using 1
    · exact Path.ext (funext fun t => (e.symm_apply_apply (p t)).symm)
    · exact Path.ext (funext fun t => (e.symm_apply_apply c).symm)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

end SkeinStructure.Guts

end
