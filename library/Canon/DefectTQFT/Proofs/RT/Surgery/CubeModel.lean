/-
Connected closed cobordisms that show column figures, as graphs in one manifold.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.Transport
import Canon.DGGPR.Proofs.Local.ConnectedModel
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# Connected closed cobordisms with column figures in a model

If connected closed cobordisms, whether admissible or not, show figures in the column of one chart
and agree elsewhere, then their graphs are graphs in one closed manifold that show the same figures
in one chart and agree outside its column, with the same surgery invariants.

## Main results

* `DefectTQFT.RT.exists_cubeModel`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function TopologicalSpace DGGPR
  DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- **One model for a connected family of column figures.** -/
theorem exists_cubeModel {θ : 𝟭 C ≅ 𝟭 C} {D : k} {ι : Type w} [Nonempty ι] {Fs : ι → Figure C}
    {P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hP : ∀ a, ∃ ψ : (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (P a).toBordismB B ψ ∧ (P a).weight = n ∧
        (P a).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs a))
    (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier)
    (Tc : ∀ a, InManifold C (P a).toBordismB.orientation) (hTc : ∀ a, (P a).HasClosedGraph (Tc a)) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (T : ι → InManifold C M.orientation) (χ : ℝ × ℝ × ℝ → M.carrier) (U : Set (ℝ × ℝ × ℝ))
      (rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
        Set ((unitSquare → M.carrier) × Arrow C)),
      IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.orientation χ p) ∧
      (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
      (∀ a, (T a).figure = rest ⊔ RibbonGraphB.Figure.image (𝓡 3) χ (Fs a)) ∧
      ∀ a, (P a).weight = n ∧ ∀ z : k, ReshetikhinTuraev.IsGraphInvariant k θ D (T a) 0 z →
        ReshetikhinTuraev.IsGraphInvariant k θ D (Tc a) 0 z := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  choose ψ hψ hn hfig using hP
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hB : ConnectedSpace B.carrier :=
    have := hc a₀
    (ψ a₀).surjective.connectedSpace (ψ a₀).continuous
  have huniv : IsClosed ((⊤ : Opens B.carrier) : Set B.carrier) := isClosed_univ
  obtain ⟨M, hM, f, hf⟩ := B.exists_partModel ⊤ huniv
    (show IsConnected (univ : Set B.carrier) from isConnected_univ)
  let d : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (⊤ : Opens B.carrier) :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 contMDiff_id
      contMDiff_invFun := contMDiff_subtype_val }
  have hd : B.orientation.Preserves (B.orientation.restrictOpens ⊤) d :=
    (B.orientation.restrictOpens_preserves ⊤).diffeomorph_symm (f := d.symm)
  let g : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier := d.trans f
  have hg : B.orientation.Preserves M.orientation g := hd.diffeomorph_trans hf
  have hψo : ∀ a, (P a).toBordismB.orientation.Preserves B.orientation (ψ a) := fun a => (hψ a).1
  let S : ∀ a, InManifold C B.orientation := fun a => (Tc a).mapDiffeomorph (ψ a) (hψo a)
  have hS : ∀ a, (S a).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs a) :=
    fun a => (congrArg (BordismFigure.map (ψ a)) (hTc a)).trans (hfig a)
  refine ⟨M, hM, fun a => (S a).mapDiffeomorph g hg, g ∘ χ, U,
    ((fun z => ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.2.1, z.2.2.2⟩) '' rest.1,
      (fun w => (g ∘ w.1, w.2)) '' rest.2),
    hχ.isOpen, hcU, fun p hp => ?_, fun p hp q hq e => hχ.injOn hp hq (g.injective e),
    fun p hp => ?_, ?_, ?_, fun a => ?_, fun a => ⟨hn a, fun z => ?_⟩⟩
  · exact (g.contMDiff.contMDiffAt).comp_contMDiffWithinAt p (hχ.contMDiffOn p hp)
  · exact (hg (χ p)).comp (hχ.preservesAt p hp) (g.mdifferentiable (by simp) _)
      ((hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    exact hr₁ z hz ⟨p, hp, g.injective e⟩
  · rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    exact hr₂ w hw q ⟨p, hp, g.injective e⟩
  · rw [Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' (S a).figure.1 = _
      rw [hS a]
      exact image_union _ _ _
    · show _ '' (S a).figure.2 = _
      rw [hS a]
      exact image_union _ _ _
  · rw [isGraphInvariant_mapDiffeomorph_iff]
    exact (isGraphInvariant_mapDiffeomorph_iff _ _ (hψo a) z).1

end DefectTQFT.RT

end
