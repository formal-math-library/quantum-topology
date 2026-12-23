/-
Connected closed cube families read in one model over space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.DrawingFigure

/-!
# Connected closed cube families in a model

The members of a connected closed cube family are read in one closed oriented manifold over
space as ribbon graphs that show the expressions in one chart and agree outside its column, and
the values of an extension of the renormalised invariant on them are, up to one power, the values
of these graphs.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.exists_cube_model`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function TopologicalSpace

noncomputable section

universe w v

namespace DGGPR.Spanning

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **One model for a connected family.** The members of a connected closed cube family are
graphs in one closed manifold over space, equal outside a column and showing the expressions in
it, and their values are one power times the renormalised values of the graphs. -/
theorem IsInvariantExtension.exists_cube_model (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {ι : Type w} [Nonempty ι] {X Y : FreeMonoidalCategory (C × Bool)}
    {E : ι → RibbonDiagramB C X Y}
    {P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (h : IsCubeFamily P E) (hP : ∀ a, (P a).IsAdmissible)
    (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (T : ι → InManifold C M.orientation) (χ : ℝ × ℝ × ℝ → M.carrier) (U : Set (ℝ × ℝ × ℝ))
      (rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
        Set ((unitSquare → M.carrier) × Arrow C)) (n : ℤ),
      IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.orientation χ p) ∧
      (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
      (∀ a, (T a).figure = rest ⊔ RibbonGraphB.Figure.image (𝓡 3) χ (columnFigure (E a))) ∧
      ∀ a, (∃ e ∈ (T a).strands, Projective e.2.2.2) ∧
        ∀ (V : C) (z : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) (T a) V z →
          Z (P a) = (D / dm) ^ n * z := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  choose ψ hψ hn hfig using h.member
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
  choose Tc hTc _ hval using fun a => hZ.closed (P a) (hP a) (hc a)
  let S : ∀ a, InManifold C B.orientation := fun a => (Tc a).mapDiffeomorph (ψ a) (hψo a)
  have hS : ∀ a, (S a).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E a)) :=
    fun a => (congrArg (BordismFigure.map (ψ a)) (hTc a)).trans (hfig a)
  refine ⟨M, hM, fun a => (S a).mapDiffeomorph g hg, g ∘ χ, U,
    ((fun z => ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.2.1, z.2.2.2⟩) '' rest.1,
      (fun w => (g ∘ w.1, w.2)) '' rest.2), n,
    h.isOpen, h.column_subset, fun p hp => ?_, fun p hp q hq e => h.injOn hp hq (g.injective e),
    fun p hp => ?_, ?_, ?_, fun a => ?_, fun a => ⟨?_, fun V z hz => ?_⟩⟩
  · exact (g.contMDiff.contMDiffAt).comp_contMDiffWithinAt p (h.contMDiffOn p hp)
  · exact (hg (χ p)).comp (h.preservesAt p hp) (g.mdifferentiable (by simp) _)
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    exact h.rest_ribbons z hz ⟨p, hp, g.injective e⟩
  · rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    exact h.rest_coupons w hw q ⟨p, hp, g.injective e⟩
  · rw [Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' (S a).figure.1 = _
      rw [hS a]
      exact image_union _ _ _
    · show _ '' (S a).figure.2 = _
      rw [hS a]
      exact image_union _ _ _
  · have := hc a
    exact InManifold.exists_strand_mapDiffeomorph g hg
      (InManifold.exists_strand_mapDiffeomorph (ψ a) (hψo a)
        (exists_projective_strand (hP a) (hTc a)))
  · obtain ⟨hN, m, L, Tb, φ, G, κ, x, hpres, hcut⟩ := hz
    have hback := (hψo a).diffeomorph_trans hg
    have e : (S a).mapDiffeomorph g hg = (Tc a).mapDiffeomorph ((ψ a).trans g) hback :=
      InManifold.mapDiffeomorph_mapDiffeomorph_of_eq _ _ _ _ _ _ _ fun _ => rfl
    have e' : ((S a).mapDiffeomorph g hg).mapDiffeomorph ((ψ a).trans g).symm
        hback.diffeomorph_symm = Tc a := by
      have c₁ := (InManifold.carries_mapDiffeomorph (Tc a) ((ψ a).trans g) hback).symm
      have c₂ := InManifold.carries_mapDiffeomorph
        ((Tc a).mapDiffeomorph ((ψ a).trans g) hback) ((ψ a).trans g).symm hback.diffeomorph_symm
      rw [e]
      exact InManifold.ext_figure (Prod.ext (c₂.1.trans c₁.1.symm)
        ((InManifold.carries_iff.1 c₂).2.trans (InManifold.carries_iff.1 c₁).2.symm))
    exact (hn a ▸ hval a V z ⟨hN, m, L, Tb, _, G, κ, x,
      e' ▸ hpres.comp_diffeomorph _ hback.diffeomorph_symm, hcut⟩ : _)

end DGGPR.Spanning

end
