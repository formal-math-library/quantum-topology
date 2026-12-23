/-
The surgery invariant of a part of a closed decorated cobordism.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.ComponentProduct
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue
import Canon.DefectTQFT.Proofs.RT.Surgery.Transport
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed

/-!
# The surgery invariant of a part of a closed decorated cobordism

The graph in a component of a closed decorated cobordism is read in a closed manifold over space,
and its surgery invariant there is the value of the component.

## Main definitions

* `DefectTQFT.RT.IsGraphPartValue`: the values of a part.
* `DefectTQFT.RT.graphPartValue`: a chosen value.

## Main results

* `DefectTQFT.RT.isNaturalValue_graphPartValue`: values follow open embeddings.
* `DefectTQFT.RT.exists_connected_graphPartValue`: a connected closed cobordism.
* `DefectTQFT.RT.graphPartValue_eq_partValue`: admissible components.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.ClosedInvariant RibbonGraphB Set
  TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RT

section Values

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (D : k)

/-- A value of the part `U`: the surgery invariant of its graph, read in a closed connected
manifold over space. -/
def IsGraphPartValue (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (U : Opens X.toBordismB.carrier) (z : k) : Prop :=
  ∃ (N : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace N.carrier)
    (f : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hf : (X.toBordismB.orientation.restrictOpens U).Preserves N.orientation f)
    (T : InManifold C (X.toBordismB.orientation.restrictOpens U)),
    X.IsPartGraph U T ∧ ReshetikhinTuraev.IsGraphInvariant k θ D (T.mapDiffeomorph f hf) 0 z

open scoped Classical in
/-- The chosen value of a part, and one where there is none. -/
def graphPartValue (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) (U : Opens X.toBordismB.carrier) : k :=
  if h : ∃ z, IsGraphPartValue θ D X U z then h.choose else 1

variable {θ D}

/-- An open embedding that carries the graphs onto one another carries the values of a component
to those of its image. -/
theorem isGraphPartValue_iff_of_image {M X : ClosedGraphCobordism C}
    {j : M.toBordismB.carrier → X.toBordismB.carrier}
    (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Function.Injective j)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j)
    {U : Opens M.toBordismB.carrier} (hU : U ∈ components M) {V : Opens X.toBordismB.carrier}
    (hV : (V : Set X.toBordismB.carrier) = j '' U) (z : k) :
    IsGraphPartValue θ D M U z ↔ IsGraphPartValue θ D X V z := by
  obtain ⟨g, hg, hgo⟩ := DecoratedCobordism.exists_diffeomorph_part (U := U) (V := V) hl hinj hor hV
  have hjd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j := hl.contMDiff.mdifferentiable (by simp)
  have hgs := hgo.diffeomorph_symm
  constructor
  · rintro ⟨N, hN, f, hf, T, hT, hz⟩
    refine ⟨N, hN, g.symm.trans f, hgs.diffeomorph_trans hf, T.mapDiffeomorph g hgo,
      hT.mapDiffeomorph hjd hinj hfig hV g hg hgo, ?_⟩
    rwa [InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T g hgo _ _ f hf fun x =>
      congrArg f (g.symm_apply_apply x)]
  · rintro ⟨N, hN, f, hf, T', hT', hz⟩
    have : Nonempty U := hU.2.nonempty.to_subtype
    obtain ⟨T, hT⟩ := M.exists_isPartGraph U hU.1
    obtain rfl := hT'.unique (hT.mapDiffeomorph hjd hinj hfig hV g hg hgo)
    refine ⟨N, hN, g.trans f, hgo.diffeomorph_trans hf, T, hT, ?_⟩
    rwa [InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T g hgo f hf _
      (hgo.diffeomorph_trans hf) fun x => rfl] at hz

/-- Values follow open embeddings that carry the graphs onto one another. -/
theorem isNaturalValue_graphPartValue :
    IsNaturalValue (C := C) (graphPartValue θ D) := by
  intro M X j hl hinj hor hfig U hU V hV
  have h := isGraphPartValue_iff_of_image (θ := θ) (D := D) hl hinj hor hfig hU hV
  have e : IsGraphPartValue θ D X V = IsGraphPartValue θ D M U :=
    funext fun z => propext (h z).symm
  simp only [graphPartValue]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (e ▸ h₁) h₂
  · exact absurd (e ▸ h₂) h₁
  · rfl

/-- A part has at most one value, if the surgery invariant is one of diffeomorphic pairs. -/
theorem IsGraphPartValue.unique
    (hinv : ∀ (N N' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
      [ConnectedSpace N'.carrier] (T : InManifold C N.orientation)
      (T' : InManifold C N'.orientation) (f : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N'.carrier),
      Lyubashenko.IsPairDiffeomorphism f T T' → ∀ z z' : k,
        ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z →
          ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z' → z = z')
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {U : Opens X.toBordismB.carrier} {z z' : k} (h : IsGraphPartValue θ D X U z)
    (h' : IsGraphPartValue θ D X U z') : z = z' := by
  obtain ⟨N, hN, f, hf, T, hT, hz⟩ := h
  obtain ⟨N', hN', f', hf', T', hT', hz'⟩ := h'
  obtain rfl := hT'.unique hT
  refine hinv N N' _ (T'.mapDiffeomorph f' hf') (f.symm.trans f')
    ⟨hf.diffeomorph_symm.diffeomorph_trans hf', ?_⟩ z z' hz hz'
  rw [← InManifold.mapDiffeomorph_mapDiffeomorph_of_eq T' f hf _
    (hf.diffeomorph_symm.diffeomorph_trans hf') f' hf' fun x =>
      congrArg f' (f.symm_apply_apply x)]
  exact InManifold.carries_mapDiffeomorph _ _ _

/-- The values of a connected closed cobordism are the invariants of its graph in it. -/
theorem exists_connected_graphPartValue
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [hc : ConnectedSpace X.toBordismB.carrier] :
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      ∀ z : k, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z ↔ IsGraphPartValue θ D X ⊤ z := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hne : Nonempty X.toBordismB.carrier := hc.toNonempty
  have : Nonempty (⊤ : Opens X.toBordismB.carrier) := hne.map fun x => ⟨x, trivial⟩
  have huniv : IsClosed ((⊤ : Opens X.toBordismB.carrier) : Set X.toBordismB.carrier) :=
    isClosed_univ
  obtain ⟨T, hT⟩ := X.exists_isPartGraph ⊤ huniv
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel ⊤ huniv
    (show IsConnected (univ : Set X.toBordismB.carrier) from isConnected_univ)
  let d : (⊤ : Opens X.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  have hd : (X.toBordismB.orientation.restrictOpens ⊤).Preserves X.toBordismB.orientation d :=
    X.toBordismB.orientation.restrictOpens_preserves ⊤
  refine ⟨T.mapDiffeomorph d hd, hT.trans (BordismFigure.part_univ _), fun z => ?_⟩
  rw [isGraphInvariant_mapDiffeomorph_iff]
  constructor
  · exact fun h => ⟨N, hN, f, hf, T, hT, (isGraphInvariant_mapDiffeomorph_iff T f hf z).2 h⟩
  · rintro ⟨N', _, f', hf', T', hT', hz⟩
    obtain rfl := hT'.unique hT
    exact (isGraphInvariant_mapDiffeomorph_iff T' f' hf' z).1 hz

end Values

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- Existence of the values: every component has one. -/
theorem exists_isGraphPartValue (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {U : Opens X.toBordismB.carrier} (hU : U ∈ components X) :
    ∃ z, IsGraphPartValue θ D X U z := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : Nonempty U := hU.2.nonempty.to_subtype
  obtain ⟨T, hT⟩ := X.exists_isPartGraph U hU.1
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel U hU.1 hU.2
  obtain ⟨z, hz⟩ := exists_isGraphInvariant hθ hD (T.mapDiffeomorph f hf)
  exact ⟨z, N, hN, f, hf, T, hT, hz⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- On an admissible cobordism the value of a component is its renormalised value. -/
theorem graphPartValue_eq_partValue (d : SurgeryData k θ) (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) {U : Opens X.toBordismB.carrier} (hU : U ∈ components X) :
    graphPartValue θ D X U =
      partValue θ d.hF d.Λ d.t D (D / TensorCat.gaussSum k θ (-1)) X U := by
  have hex := exists_isGraphPartValue hθ hD hU
  obtain ⟨N, hN, f, hf, T, hT, hz⟩ := hex.choose_spec
  have hT₀ : T.strands.Nonempty := by
    have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
      DecoratedSurface.isEmpty_surface_empty
    obtain ⟨x, hx⟩ := hU.2.nonempty
    obtain ⟨h, ρ, s, hs, hmem, -⟩ := hX x (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
    obtain ⟨w, hw, -⟩ : pushPoint (X.graph.chart h) (X.graph.diagram.strand ρ s,
        (1 * outward (X.graph.diagram.graph.dir ρ)) • deriv (X.graph.diagram.strand ρ) s,
        (1 : ℝ) • X.graph.diagram.framing ρ s + (0 : ℝ) • deriv (X.graph.diagram.strand ρ) s,
        X.graph.diagram.colouring.ribbon ρ) ∈
          (BordismFigure.map (Subtype.val : U → X.toBordismB.carrier) T.figure).1 := by
      rw [show BordismFigure.map (Subtype.val : U → X.toBordismB.carrier) T.figure = _ from hT]
      exact ⟨(X.graph.mem_figure_fst_iff _).2 ⟨h, _, ⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1,
        one_pos, 0, rfl⟩, X.support_diagram_subset_openCube
          (Or.inl (mem_iUnion.2 ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩)), rfl⟩,
        IsClopen.connectedComponent_subset ⟨hU.1, U.isOpen⟩ hx hmem⟩
    exact ⟨w, hw⟩
  obtain ⟨e, he⟩ := hT₀
  have hval : X.IsPartValue θ d.hF d.Λ d.t D (D / TensorCat.gaussSum k θ (-1)) U hex.choose :=
    ⟨N, hN, f, hf, T, hT, ⟨e, he, d.projective _⟩, _,
      d.isRenormalizedValueAt_of_isGraphInvariant hz (mem_image_of_mem _ he)⟩
  rw [graphPartValue, dif_pos hex, partValue, dif_pos ⟨_, hval⟩]
  refine hval.unique (fun N _ _ _ _ _ _ o T hT N' _ _ _ _ _ _ o' T' f hf V V' z z' hz hz' => ?_)
    (Exists.choose_spec (⟨_, hval⟩ :
      ∃ z, X.IsPartValue θ d.hF d.Λ d.t D (D / TensorCat.gaussSum k θ (-1)) U z))
  exact ((Lyubashenko.renormalized_invariant_proved d.hC d.h1 d.hθ d.hu).2 d.hF d.hm d.hε d.hθF
    d.hΛ d.hΛi d.hdp d.hdm (d.hd ▸ d.hd0) (hD.trans d.hd.symm) d.ht T hT).2 N' o' T' f hf V V'
      z z' hz hz'

end DefectTQFT.RT

end
