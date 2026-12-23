/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.CoreBoxes
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.GluedVector
import Canon.DGGPR.Proofs.StateSpace.UpperBound.SurgeryChain

/-!
# Vectors of boxed graphs in connected fillings

The figure of a coloured graph of thickened pieces in a filling of an extended surface is that of
a ribbon graph.  Equivalences of fillings and surgeries along one tube carry the vectors of such
graphs to multiples of such vectors, so those in one connected filling span all those in any
other connected filling of the surface.

## Main definitions

* `ShortProofs.SurgeryHQFT.boxedVectors`: the vectors of boxed graphs, with boxes in a given set.

## Main results

* `ShortProofs.SurgeryHQFT.mem_boxedVectors_of_surgery`: one surgery.
* `ShortProofs.SurgeryHQFT.boxedVectors_subset_span`: one connected filling suffices.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter HQFT DefectTQFT
open SkeinStructure.GraphBasis FieldTheoryResults.SurgeryHQFT

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

/-- A map with an inverse near a figure carries it back. -/
theorem map_map_eq_self {C : Type u} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [Category.{v} C] (F : BordismFigure C X)
    {f : X → Y} {g : Y → X} {O : Set X} (hO : IsOpen O) (h₁ : ∀ z ∈ F.1, z.1 ∈ O)
    (h₂ : ∀ w ∈ F.2, ∀ q, w.1 q ∈ O) (hgf : ∀ x ∈ O, g (f x) = x)
    (hf : ∀ x ∈ O, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x)
    (hg : ∀ x ∈ O, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (f x)) :
    (F.map f).map g = F := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' F.1) = F.1
    rw [image_image]
    refine (image_congr fun z hz => ?_).trans (image_id F.1)
    have hcomp := mfderiv_comp z.1 (hg _ (h₁ z hz)) (hf _ (h₁ z hz))
    have hid : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (g ∘ f) z.1 =
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (id : X → X) z.1 :=
      EventuallyEq.mfderiv_eq (eventually_of_mem (hO.mem_nhds (h₁ z hz)) hgf)
    rw [mfderiv_id] at hid
    exact figurePoint_ext (hgf _ (h₁ z hz))
      (congrArg (fun L => L z.2.1) (hcomp.symm.trans hid))
      (congrArg (fun L => L z.2.2.1) (hcomp.symm.trans hid)) _
  · change (fun w => _) '' ((fun w => _) '' F.2) = F.2
    rw [image_image]
    refine Eq.trans (image_congr (g := id) fun w hw => ?_) (image_id F.2)
    exact Prod.ext (funext fun q => hgf _ (h₂ w hw q)) rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : BordismB.ExtendedSurface} {B : Set E.surface.carrier}
  {hB : ∀ m : E.surface.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m}
  {V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The orientation of a bordism read as a cobordism over a point. -/
theorem toOrientation_bareOfBordism :
    (bareOfBordism V B hB).orientation.toOrientation = V.orientation :=
  SphereCobordism.toOrientation_ofOrientation _

/-- The outgoing collar of a bordism as an outlet. -/
def bordismOutlet : Outlet (bareOfBordism V B hB) E.surface where
  collar := V.outCollar
  isLocalDiffeomorph := V.isLocalDiffeomorph_outCollar
  injective := V.injective_outCollar
  reverses := by
    rw [toOrientation_bareOfBordism]
    exact V.reverses_outCollar
  boundary_eq := by
    refine V.boundary_eq.trans ?_
    rw [eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier | p.1.1 0 = 0}, image_empty,
      empty_union]
    rfl

/-- A coloured graph of thickened pieces gives a ribbon graph with its figure and points. -/
theorem exists_graph_of_colours {Γ : RibbonGraph (bareOfBordism V B hB).toCobordism}
    (γ : GraphColours Γ C) :
    ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.ofExtended E) V,
      T.figure = γ.figure ∧ T.support = Γ.support := by
  let O : Outlet (bareOfBordism V B hB) E.surface := bordismOutlet
  let d := γ.toDecorated O E.lagrangian E.isLagrangian 0
  obtain ⟨T, hT, hT'⟩ := exists_carried (R := (DecoratedSurface.empty : DecoratedSurface C))
    (R' := DecoratedSurface.ofExtended E) (W' := V) rfl rfl rfl rfl d.graph
    (j := fun p => p) isOpen_univ (subset_univ _) contMDiffOn_id (injOn_id _) fun p _ _ => by
      show (bareOfBordism V B hB).orientation.toOrientation.PreservesAt V.orientation _ p
      rw [toOrientation_bareOfBordism]
      exact V.orientation.preservesAt_id p
  refine ⟨T, hT.trans ((BordismFigure.map_id_eq _).trans (γ.figure_toDecorated O _ _ _)),
    hT'.trans ((image_id' _).trans (γ.support_toDecorated O _ _ _))⟩

/-- The points of a coloured graph are read off its figure. -/
theorem support_eq_of_colours {Γ : RibbonGraph (bareOfBordism V B hB).toCobordism}
    (γ : GraphColours Γ C) :
    Γ.support = Sigma.fst '' γ.figure.1 ∪ ⋃ w ∈ γ.figure.2, range w.1 := by
  obtain ⟨T, hT, hT'⟩ := exists_graph_of_colours γ
  rw [← hT', ← hT]
  exact support_eq_of_figure rfl rfl T

variable {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)

/-- The vectors in a filling of the ribbon graphs with figures of coloured graphs of thickened
pieces whose boxes lie in a set, at all weights. -/
def boxedVectors (B : Set E.surface.carrier)
    (hB : ∀ m : E.surface.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m)
    (V : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface)
    (O : Set V.carrier) : Set (obj (DecoratedSurface.ofExtended E)) :=
  {x | ∃ (Γ : RibbonGraph (bareOfBordism V B hB).toCobordism) (γ : GraphColours Γ C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.ofExtended E) V) (n : ℤ),
    boxSet Γ ⊆ O ∧ T.figure = γ.figure ∧ x = fillingVector map u
      (⟨V, T, n⟩ : DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E))}

variable {map u} {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {V' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}

/-- Equivalent fillings have the same boxed vectors. -/
theorem boxedVectors_subset_of_equiv (hfun : IsGraphFunctor obj map μ u)
    {ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier}
    (hψ : CGP.IsBordismEquiv V V' ψ) :
    boxedVectors map u B hB V' univ ⊆ boxedVectors map u B hB V univ := by
  rintro _ ⟨Γ, γ, T, n, -, hT, rfl⟩
  obtain ⟨Γ₁, γ₁, hγ₁, -, -⟩ := exists_map_boxes (V' := bareOfBordism V B hB) γ
    (j := ψ.symm) isOpen_univ (subset_univ _) ψ.symm.contMDiff.contMDiffOn
    ψ.symm.injective.injOn fun z _ _ => by
      rw [toOrientation_bareOfBordism, toOrientation_bareOfBordism]
      exact hψ.1.diffeomorph_symm z
  obtain ⟨T₁, hT₁, -⟩ := exists_graph_of_colours γ₁
  refine ⟨Γ₁, γ₁, T₁, n, subset_univ _, hT₁, congrArg (fun m => (u.hom ≫ m).hom (1 : k))
    (hfun.map_congr
      (⟨V, T₁, n⟩ : DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E))
      (⟨V', T, n⟩ : DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E))
      ⟨ψ, hψ, ?_, rfl⟩).symm⟩
  show T₁.figure.map ψ = T.figure
  rw [hT₁, hγ₁, hT]
  exact map_map_eq_self γ.figure isOpen_univ (fun _ _ => mem_univ _) (fun _ _ _ => mem_univ _)
    (fun x _ => ψ.apply_symm_apply x) (fun x _ => ψ.symm.mdifferentiable (by simp) x)
    fun x _ => ψ.mdifferentiable (by simp) _

variable [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **One surgery.**  A boxed vector of the surgered filling is a multiple of one of the filling
before the surgery. -/
theorem mem_boxedVectors_of_surgery (hT : IsLocalTheory θ obj map μ u) {G : C}
    (htrade : HasTradeLaw map u G (𝟙_ C)) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    {τ : Circle × ℂ → V.toOther.carrier} {σ : Circle × ℂ → V'.toOther.carrier}
    {f : V.toOther.carrier → V'.toOther.carrier}
    (h : V.toOther.IsSurgeryAlong V'.toOther (fun _ : Fin 1 => τ) (fun _ => σ) f)
    {x : obj (DecoratedSurface.ofExtended E)} (hx : x ∈ boxedVectors map u B hB V' univ) :
    ∃ c : k, ∃ y ∈ boxedVectors map u B hB V univ, x = c • y := by
  obtain ⟨Γ, γ, T, n, -, hTγ, rfl⟩ := hx
  obtain ⟨e, he, T₀, N, r, g, c, hr, h₀, h₁, h₂, hN, hv⟩ :=
    exists_coreCoupon_of_surgery hT htrade ha hloop h T n
  have hτ := isOrientedTube_of_surgery h
  have : Nonempty V.carrier := ⟨V.toOtherPoint.symm (τ (1, 0))⟩
  set ψ := surgeryMap (V := V) (V' := V') f with hψ
  have hoff : ∀ {p}, p ∉ tubeBox τ r → p ∈ (coreSet τ)ᶜ := fun hp hc =>
    hp (coreSet_subset_tubeBox hτ hr.le hc)
  -- the graph on the surgered side, moved
  obtain ⟨Γ₁, γ₁, hγ₁, -, -⟩ := exists_map_boxes (V' := bareOfBordism V' B hB) γ (j := e)
    isOpen_univ (subset_univ _) e.contMDiff.contMDiffOn e.injective.injOn fun z _ _ => by
      rw [toOrientation_bareOfBordism]
      exact he.1 z
  replace hγ₁ : γ₁.figure = T₀.figure.map ψ := by
    rw [hγ₁, ← hTγ]
    exact h₀.symm
  have hσo : IsOpen (coreSet σ)ᶜ := by
    refine (IsCompact.isClosed ((isCompact_range ?_).image
      V'.toOtherDiffeomorph.symm.continuous)).isOpen_compl
    exact (h.gluing.newTube_isOpenEmbedding 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hsupp : Γ₁.support ⊆ (coreSet σ)ᶜ := by
    rw [support_eq_of_colours γ₁, hγ₁]
    rintro p (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | hp)
    · exact (image_surgeryMap h).le (mem_image_of_mem ψ (hoff (h₁ z hz)))
    · obtain ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hp
      exact (image_surgeryMap h).le (mem_image_of_mem ψ (hoff (h₂ w hw q)))
  obtain ⟨Γ₂, γ₂, hγ₂, -, hΓ₂⟩ := exists_narrow γ₁ hσo hsupp
  -- carried back and narrowed off the tube
  have : Nonempty (bareOfBordism V B hB).W := ⟨V.toOtherPoint.symm (τ (1, 0))⟩
  have hOo : IsOpen (coreSet τ)ᶜ := (isClosed_coreSet h).isOpen_compl
  have hspec := fun p (hp : p ∈ (coreSet σ)ᶜ) => invFunOn_spec (ψ := ψ) hOo
    (fun q hq => isLocalDiffeomorphAt_surgeryMap h hq) (injOn_surgeryMap h)
    (fun q hq => preservesAt_surgeryMap h hq) ((image_surgeryMap h).ge hp)
  obtain ⟨Γ₃, γ₃, hγ₃, -, -⟩ := exists_map_boxes (V' := bareOfBordism V B hB) γ₂
    (j := invFunOn ψ (coreSet τ)ᶜ) hσo hΓ₂
    (fun p hp => (hspec p hp).1.contMDiffAt.contMDiffWithinAt)
    ((image_surgeryMap h) ▸ invFunOn_injOn_image ψ (coreSet τ)ᶜ) fun p hp _ => by
      rw [toOrientation_bareOfBordism, toOrientation_bareOfBordism]
      exact (hspec p hp).2
  replace hγ₃ : γ₃.figure = T₀.figure := by
    rw [hγ₃, hγ₂, hγ₁]
    exact map_map_eq_self T₀.figure hOo (fun z hz => hoff (h₁ z hz))
      (fun w hw q => hoff (h₂ w hw q)) (fun p hp => (injOn_surgeryMap h).leftInvOn_invFunOn hp)
      (fun p hp => (isLocalDiffeomorphAt_surgeryMap h hp).mdifferentiableAt (by simp))
      fun p hp => ((hspec _ ((image_surgeryMap h).le (mem_image_of_mem ψ hp))).1.mdifferentiableAt
        (by simp))
  obtain ⟨Γ₄, γ₄, hγ₄, -, hΓ₄⟩ := exists_narrow γ₃ (isCompact_tubeBox hτ r).isClosed.isOpen_compl
    (by
      rw [support_eq_of_colours γ₃, hγ₃]
      rintro p (⟨z, hz, rfl⟩ | hp)
      · exact h₁ z hz
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
        exact h₂ w hw q)
  obtain ⟨Γ₅, γ₅, hγ₅, hΓ₅⟩ := exists_coreBoxes (B := B) (hB := hB) hτ hr g
  obtain ⟨Γ₆, γ₆, hγ₆, -⟩ := exists_union_boxes γ₄ γ₅
    (disjoint_left.2 fun p hp hp' => hΓ₄ hp (hΓ₅ hp'))
  exact ⟨c, _, ⟨Γ₆, γ₆, N, n, subset_univ _, by rw [hN, hγ₆, hγ₅, hγ₄, hγ₃]; rfl, rfl⟩, hv⟩

/-- **One connected filling suffices.**  The boxed vectors of a connected filling of a non-empty
surface lie in the span of those of any other one. -/
theorem boxedVectors_subset_span (hT : IsLocalTheory θ obj map μ u) {G : C}
    (htrade : HasTradeLaw map u G (𝟙_ C)) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    [Nonempty E.surface.carrier] [ConnectedSpace V.carrier] [ConnectedSpace V'.carrier] :
    boxedVectors map u B hB V' univ ⊆
      (Submodule.span k (boxedVectors map u B hB V univ) :
        Set (obj (DecoratedSurface.ofExtended E))) := by
  refine BordismB.induction_surgery (S := E.surface)
    (P := fun W => boxedVectors map u B hB W univ ⊆
      (Submodule.span k (boxedVectors map u B hB V univ) :
        Set (obj (DecoratedSurface.ofExtended E)))) V V' ?_ ?_ Submodule.subset_span
  · exact fun W W' ψ _ _ hψ hW => (boxedVectors_subset_of_equiv hT.functor hψ).trans hW
  · intro W W' τ σ f _ _ hs hW x hx
    have hτ : τ = fun _ => τ 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hσ : σ = fun _ => σ 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hτ, hσ] at hs
    obtain ⟨c, y, hy, rfl⟩ := mem_boxedVectors_of_surgery hT htrade ha hloop hs hx
    exact Submodule.smul_mem _ c (hW hy)

end ShortProofs.SurgeryHQFT

end
