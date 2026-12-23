import Canon.DGGPR.StateSpace
import Canon.DGGPR.StateSpace.BichromeGraph.Sanity
import Canon.DGGPR.StateSpace.BichromeGraph.Witnesses.Tadpole
import Canon.DGGPR.StateSpace.Witnesses.Cut
import Canon.DGGPR.StateSpace.Witnesses.Lines
import Canon.DGGPR.StateSpace.Witnesses.Small
import Canon.DGGPR.StateSpace.Witnesses.Unions
import Canon.DGGPR.StateSpace.Witnesses.Weights
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.DGGPR.BallSpine
import Canon.Lemmas.DGGPR.Bichrome.BlueCylinder
import Canon.Lemmas.DGGPR.Bichrome.BlueOperations
import Canon.Lemmas.DGGPR.Bichrome.Map
import Canon.Lemmas.DGGPR.ConnectedValue
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.FurtherTheory.DGGPR.EmptyGluing
import Canon.Lemmas.FurtherTheory.DGGPR.SphereCobordism
import Canon.Lemmas.Lyubashenko.SphereLine
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.StatementNotions.DGGPR.EmptyStateSpace

/-!
# Tests for the state spaces of the non-semisimple TQFT

* Bichrome cobordisms: the blue ones are the decorated cobordisms, admissible with them and
  determined up to diffeomorphism; coupons on red edges have the structure morphisms.
* Admissibility: connected closed cobordisms are admissible through a blue edge of a projective
  colour and unions when their parts are; the 3-sphere is with a blue circle of a projective colour,
  but not with a red circle alone; mapping cylinders are; in the semisimple case any blue edge will
  do.
* Values of closed cobordisms: `δ^n D⁻¹ F'(G)` for the 3-sphere with a bichrome graph, computed for
  a red cycle through a bichrome coupon; a graph of lines whose only value is `(-1)^(n+1) / 2`;
  diffeomorphic cobordisms have the same values; without projective colours only the cobordisms
  without points have values.
* State spaces: a filling is zero when all its values are; the pairing with the cofillings is not
  degenerate; the empty surface has the ground field; the sphere and the torus have nonzero spaces
  once a graph has a nonzero value, and lines for the rational lines. Without projective colours a
  line for the surfaces without points and zero for the others.
* The functor: it sends composites to composites and identities to identities, exists for small
  categories of colours, and two of them are naturally isomorphic; natural injective maps
  `V(S) ⊗ V(T) → V(S ⊔ T)` by disjoint union; the weight and the Maslov index of a composite count
  by powers of `δ`. For the rational lines the functor has lines for the empty surface, nonzero
  spaces for the sphere and the torus, and a sign in a composite over the torus. Without projective
  colours it is not a constant line.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff TensorProduct

universe w v u

namespace DGGPR.StateSpaceTest

section Blue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface C}

/-- **Decorated cobordisms are blue**: each is a bichrome cobordism without red edges, admissible if
and only if the decorated cobordism is. -/
theorem exists_isBlue [Nontrivial C] (M : DecoratedCobordism S S') :
    ∃ N : BichromeCobordism i S S', N.IsBlue ∧ N.toDecorated = M.blue ∧
      (N.IsAdmissible ↔ M.IsAdmissible) :=
  ⟨_, BichromeCobordism.isBlue_ofBlue i M, rfl, BichromeCobordism.isAdmissible_ofBlue_iff⟩

/-- **Mapping cylinders** exist and are blue. -/
theorem exists_isMappingCylinder [Nontrivial C] (f : SurfaceIso S S') :
    ∃ I : BichromeCobordism i S S', I.IsBlue ∧ I.IsMappingCylinder f.toDiffeomorph := by
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder f
  exact ⟨.ofBlue i M, BichromeCobordism.isBlue_ofBlue i M, hM.blue⟩

/-- Mapping cylinders are admissible: their components meet the incoming boundary. -/
theorem isAdmissible_of_isMappingCylinder {I : BichromeCobordism i S S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hI : I.IsMappingCylinder f) :
    I.IsAdmissible := by
  obtain ⟨ψ, hψ, -, -⟩ := hI
  intro x hx
  have hc : IsPreconnected ((fun t : Icc (0 : ℝ) 1 => ψ.symm (t, (ψ x).2)) '' univ) :=
    isPreconnected_univ.image _ (ψ.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  refine (disjoint_left.1 hx (hc.subset_connectedComponent
    ⟨(ψ x).1, trivial, ψ.symm_apply_apply x⟩ ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, trivial, rfl⟩)
    ⟨f.symm (ψ x).2, ψ.injective ?_⟩).elim
  change ψ (I.toDecorated.toBordismB.inEnd _) = ψ (ψ.symm (⟨0, _⟩, (ψ x).2))
  rw [hψ.apply_inEnd_eq, ψ.apply_symm_apply, f.apply_symm_apply]

/-- A mapping cylinder determines the diffeomorphism up to isotopy: the identity of two copies of a
surface does not exchange them. -/
theorem not_isMappingCylinder_sumComm [Nonempty S.surface.carrier]
    {I : BichromeCobordism i (S.sum S) (S.sum S)} (hI : I.IsMappingCylinder (.refl _ _ _)) :
    ¬ I.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface S.surface) := by
  rintro ⟨ψ', hψ', -⟩
  obtain ⟨ψ, hψ, -⟩ := hI
  obtain ⟨x⟩ := ‹Nonempty S.surface.carrier›
  let c (t : Icc (0 : ℝ) 1) : Bool := Sum.isLeft (ψ' (ψ.symm (t, Sum.inl x))).2
  have hc : Continuous c := continuous_isLeft.comp (continuous_snd.comp (ψ'.continuous.comp
    (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))))
  have h : c ⟨0, left_mem_Icc.2 zero_le_one⟩ = c ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
    (isPreconnected_univ.image c hc.continuousOn).subsingleton
      (mem_image_of_mem c trivial) (mem_image_of_mem c trivial)
  have h0 : c ⟨0, left_mem_Icc.2 zero_le_one⟩ = false :=
    (congrArg (fun m => Sum.isLeft (ψ' m).2) (ψ.symm_apply_eq.2 (hψ.apply_inEnd_eq _).symm)).trans
      (congrArg (fun p => Sum.isLeft p.2) (hψ'.apply_inEnd_eq (.inl x)))
  have h1 : c ⟨1, right_mem_Icc.2 zero_le_one⟩ = true :=
    (congrArg (fun m => Sum.isLeft (ψ' m).2) (ψ.symm_apply_eq.2 (hψ.apply_outEnd_eq _).symm)).trans
      (congrArg (fun p => Sum.isLeft p.2) (hψ'.apply_outEnd_eq (.inl x)))
  exact Bool.false_ne_true (h0.symm.trans (h.trans h1))

/-- Decorated cobordisms are determined by their blue graphs. -/
theorem isDiffeomorphic_of_blue {M M' : DecoratedCobordism S S'}
    (h : M.blue.IsDiffeomorphic M'.blue) : M.IsDiffeomorphic M' := by
  have : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨ψ, hψ, h, hw⟩ := h
  have e : BordismFigure.blue (BordismFigure.map (X := M.toBordismB.carrier)
      (Y := M'.toBordismB.carrier) ψ M.graph.figure) =
      BordismFigure.blue M'.graph.figure :=
    (BordismFigure.map_blue _ _).symm.trans ((congrArg (BordismFigure.map ψ)
      M.graph.figure_blue.symm).trans (h.trans M'.graph.figure_blue))
  refine ⟨ψ, hψ, Prod.ext (image_injective.2 (fun z z' h => ?_) (congrArg Prod.fst e))
    (image_injective.2 (fun w w' h => ?_) (congrArg Prod.snd e)), hw⟩
  · obtain ⟨x, a, b, V⟩ := z
    obtain ⟨x', a', b', V'⟩ := z'
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [blue_injective h]
  · exact congrArg (fun w : _ × Arrow (BichromeColour C) =>
      (w.1, Arrow.mk (w.2.hom.app ⟨𝟙_ C⟩))) h

/-- Every edge of the graph of a cobordism has points, of its colour. -/
theorem exists_mem_figure (M : BichromeCobordism i S S')
    (r : Fin M.toDecorated.graph.diagram.graph.ribbons) :
    ∃ z ∈ M.toDecorated.graph.figure.1,
      z.2.2.2 = M.toDecorated.graph.diagram.colouring.ribbon r := by
  let G := M.toDecorated.graph
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc := G.diagram.strand_mem_openCube r _ hs fun e _ => by cases e <;> norm_num [level]
  exact ⟨_, (G.mem_figure_fst_iff _).2 ⟨⟨_, G.support_subset_nhd
    ⟨.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩), hc⟩⟩, _,
    ⟨r, _, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hc, rfl⟩, rfl⟩

/-- A cobordism is blue when no point of its graph is red, for any drawing of the graph. -/
theorem isBlue_iff (M : BichromeCobordism i S S') :
    M.IsBlue ↔ ∀ z ∈ M.toDecorated.graph.figure.1, z.2.2.2 ≠ BichromeColour.red C := by
  refine ⟨fun h z hz => ?_, fun h r => ?_⟩
  · obtain ⟨-, -, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, -, rfl⟩ :=
      (M.toDecorated.graph.mem_figure_fst_iff z).1 hz
    exact h r
  · obtain ⟨z, hz, hc⟩ := exists_mem_figure M r
    exact hc ▸ h z hz

/-- **Admissible through a blue edge**: a connected cobordism out of a surface without points is
admissible if and only if its graph has a blue edge of a projective colour. -/
theorem isAdmissible_iff_exists_ribbon [IsEmpty S.surface.carrier] (M : BichromeCobordism i S S')
    [ConnectedSpace M.toDecorated.toBordismB.carrier] :
    M.IsAdmissible ↔ ∃ r V, Projective V ∧
      M.toDecorated.graph.diagram.colouring.ribbon r = BichromeColour.blue V := by
  refine ⟨fun h => ?_, fun ⟨r, V, hV, hr⟩ x _ => ?_⟩
  · obtain ⟨z, hz, -, V, hV, hc⟩ := h (Classical.arbitrary _) (by
      rw [range_eq_empty]
      exact disjoint_empty _)
    obtain ⟨_, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, _, rfl⟩ :=
      (M.toDecorated.graph.mem_figure_fst_iff z).1 hz
    exact ⟨r, V, hV, hc⟩
  · obtain ⟨z, hz, hc⟩ := exists_mem_figure M r
    exact ⟨z, hz, PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _, V, hV, hc.trans hr⟩

/-- **Projective colours**: if every object is projective, as in the semisimple case, a component
that misses the incoming boundary needs an edge that is not red, and nothing more. -/
theorem isAdmissible_iff_of_forall_projective [Nontrivial C] (hC : ∀ V : C, Projective V)
    (M : BichromeCobordism i S S') :
    M.IsAdmissible ↔ ∀ x : M.toDecorated.toBordismB.carrier,
      Disjoint (connectedComponent x) (range M.toDecorated.toBordismB.inEnd) →
        ∃ z ∈ M.toDecorated.graph.figure.1, z.1 ∈ connectedComponent x ∧
          z.2.2.2 ≠ BichromeColour.red C := by
  refine forall₂_congr fun x _ => exists_congr fun z => and_congr_right fun hz =>
    and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨V, -, h⟩ h'
    exact red_ne_blue V (h'.symm.trans h)
  · obtain ⟨_, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, _, rfl⟩ :=
      (M.toDecorated.graph.mem_figure_fst_iff z).1 hz
    obtain ⟨V, hV⟩ := (M.isBichrome.ribbon r).resolve_left h
    exact ⟨V, hC V, hV⟩

/-- Diffeomorphic cobordisms are both blue or both not. -/
theorem isBlue_congr {M M' : BichromeCobordism i S S'}
    (h : M.toDecorated.IsDiffeomorphic M'.toDecorated) : M.IsBlue ↔ M'.IsBlue := by
  obtain ⟨ψ, -, h, -⟩ := h
  rw [isBlue_iff, isBlue_iff, ← h]
  exact ⟨fun h => forall_mem_image.2 fun z hz => h z hz, fun h z hz => h _ (mem_image_of_mem _ hz)⟩

/-- **Disjoint unions**: what is glued along a surface without points is admissible if and only if
both parts are. -/
theorem isAdmissible_union_iff {R T : DecoratedSurface C} [IsEmpty S.surface.carrier]
    {M : BichromeCobordism i R S} {N : BichromeCobordism i S T} {X : BichromeCobordism i R T}
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    X.IsAdmissible ↔ M.IsAdmissible ∧ N.IsAdmissible := by
  refine ⟨fun hX => ?_, fun ⟨hM, hN⟩ => hM.of_isGluing hN h⟩
  obtain ⟨j₁, j₂, hg, -, hfig, -⟩ := id h
  have hdisj a b : j₁ a ≠ j₂ b := fun e => isEmptyElim ((hg.eq_iff a b).1 e).choose
  have key {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
      {j : Y → X.toDecorated.toBordismB.carrier} (hc : Continuous j) (hi : Function.Injective j)
      (ho : IsOpenMap j) (w : Y) : connectedComponent (j w) ⊆ j '' connectedComponent w := by
    intro x hx
    have hr : connectedComponent (j w) ⊆ range j := IsClopen.connectedComponent_subset
      ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩ (mem_range_self w)
    obtain ⟨y, rfl⟩ := hr hx
    exact ⟨y, (isPreconnected_connectedComponent.preimage_of_isOpenMap hi ho
      hr).subset_connectedComponent mem_connectedComponent hx, rfl⟩
  have h₁ := key hg.continuous_left hg.injective_left
    (IsLocalDiffeomorph.isLocalHomeomorph fun w => hg.isLocalDiffeomorphAt_left w
      fun ⟨p, _⟩ => isEmptyElim p.2).isOpenMap
  have h₂ := key hg.continuous_right hg.injective_right
    (IsLocalDiffeomorph.isLocalHomeomorph fun w => hg.isLocalDiffeomorphAt_right w
      fun ⟨p, _⟩ => isEmptyElim p.2).isOpenMap
  refine ⟨fun w hw => ?_, fun w _ => ?_⟩
  · obtain ⟨z, hz, hc, V, hV, e⟩ := hX (j₁ w) (disjoint_right.2 fun _ ⟨y, hy⟩ hx => by
      obtain ⟨u, hu, e⟩ := h₁ w hx
      exact disjoint_right.1 hw ⟨y, hg.injective_left (e.trans (hy.symm.trans
        (hg.apply_inEnd y).symm)).symm⟩ hu)
    obtain ⟨u, hu, eu⟩ := h₁ w hc
    rcases hfig.le ⟨hz, fun ⟨y, _⟩ => isEmptyElim y⟩ with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
    · exact ⟨z', hz', hg.injective_left eu ▸ hu, V, hV, e⟩
    · exact (hdisj _ _ eu).elim
  · obtain ⟨z, hz, hc, V, hV, e⟩ := hX (j₂ w) (disjoint_right.2 fun _ ⟨y, hy⟩ hx => by
      obtain ⟨u, -, e⟩ := h₂ w hx
      exact hdisj _ _ (e.trans (hy.symm.trans (hg.apply_inEnd y).symm)).symm)
    obtain ⟨u, hu, eu⟩ := h₂ w hc
    rcases hfig.le ⟨hz, fun ⟨y, _⟩ => isEmptyElim y⟩ with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
    · exact (hdisj _ _ eu.symm).elim
    · exact ⟨z', hz', hg.injective_right eu ▸ hu, V, hV, e⟩

/-- The cobordism without points is a mapping cylinder for the weight `0` only. -/
theorem isMappingCylinder_emptyClass_iff [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier]
    (n : ℤ) (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier) :
    (emptyClass i S S' n).1.IsMappingCylinder f ↔ n = 0 := by
  refine ⟨fun ⟨_, _, _, hw⟩ => hw, ?_⟩
  rintro rfl
  exact DecoratedCobordism.isMappingCylinder_ofIsEmpty S.blue S'.blue f

end Blue

section Sphere

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- The 3-sphere with a closed bichrome graph and the weight `n`. -/
def bichromeSphere (hG : IsBichrome i G) (n : ℤ) :
    BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty where
  toDecorated := ⟨BordismB.sphere 2, { (sphereCobordism G n).graph with
    bottom_end := fun _ ha => ha.elim
    marks_bottom := fun _ ⟨_, hp, _⟩ => hp.elim
    top_end := fun _ ha => ha.elim
    marks_top := fun _ ⟨_, hp, _⟩ => hp.elim }, n⟩
  isBichrome := hG

instance (hG : IsBichrome i G) (n : ℤ) :
    ConnectedSpace (bichromeSphere hG n).toDecorated.toBordismB.carrier :=
  connectedSpace_sphere

/-- The 3-sphere with a closed graph in the colours of bichrome graphs and the weight `n`. -/
def colouredSphere (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
    (n : ℤ) : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C).blue
      DecoratedSurface.empty.blue :=
  ⟨BordismB.sphere 2, { (sphereCobordism G n).graph with
    bottom_end := fun _ ha => ha.elim
    marks_bottom := fun _ ⟨_, hp, _⟩ => hp.elim
    top_end := fun _ ha => ha.elim
    marks_top := fun _ ⟨_, hp, _⟩ => hp.elim }, n⟩

/-- **Coupons on red edges**: the 3-sphere with the barbell of two red arcs and the coupons `f`, `g`
and `h` is a bichrome cobordism when `f` and `h` are the structure morphisms of the coend and of the
end and `g` is one morphism of `C`, and for no other coupons. -/
theorem exists_bichromeCobordism_barbell_iff [Nontrivial C]
    (f : ((red C)ᘁ : BichromeColour C) ⊗ red C ⟶ blue F) (g : blue F ⟶ blue (Fᘁ : C))
    (h : blue (Fᘁ : C) ⟶ red C ⊗ ((red C)ᘁ : BichromeColour C)) (n : ℤ) :
    (∃ M : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty,
      M.toDecorated = colouredSphere (barbell f g h) n) ↔
      (∀ X, f.app ⟨X⟩ = TensorCat.toRightCoendLeg i X) ∧
        (∃ m : F ⟶ (Fᘁ : C), ∀ X, g.app ⟨X⟩ = m) ∧ ∀ X, h.app ⟨X⟩ = endLeg i X := by
  rw [← BichromeTest.isBichrome_barbell_iff]
  refine ⟨?_, fun hG => ⟨bichromeSphere hG n, rfl⟩⟩
  rintro ⟨⟨M, hM⟩, rfl⟩
  exact hM

/-- **A blue circle**: the 3-sphere with a blue circle of the colour `V` is admissible if and only
if `V` is projective. -/
theorem isAdmissible_blueCircle_iff (V : C) (d : Bool) (n : ℤ) :
    ∃ hG : IsBichrome i (Diagram.roundAnnulus (blue V) d),
      (bichromeSphere hG n).IsAdmissible ↔ Projective V := by
  refine ⟨⟨fun _ => .inr ⟨V, rfl⟩, fun b hb => ?_, fun c => c.elim0⟩, ?_⟩
  · obtain ⟨top, a, ha, -⟩ := (Diagram.roundAnnulus (blue V) d).free_end b hb
    cases top <;> exact ha.elim
  · have : Nonempty C := ⟨V⟩
    exact (isAdmissible_iff_exists_ribbon _).trans
      ⟨fun ⟨_, _, hW, h⟩ => blue_injective h ▸ hW, fun h => ⟨(0 : Fin 1), V, h, rfl⟩⟩

/-- **A red circle alone** is a bichrome graph without a blue edge: the 3-sphere with it is not
admissible and not blue. -/
theorem not_isAdmissible_redCircle [Nontrivial C] (d : Bool) (n : ℤ) :
    ∃ hG : IsBichrome i (Diagram.roundAnnulus (red C) d),
      ¬ (bichromeSphere hG n).IsAdmissible ∧ ¬ (bichromeSphere hG n).IsBlue := by
  refine ⟨⟨fun _ => .inl rfl, fun b hb => ?_, fun c => c.elim0⟩, fun h => ?_,
    fun h => h (0 : Fin 1) rfl⟩
  · obtain ⟨top, a, ha, -⟩ := (Diagram.roundAnnulus (red C) d).free_end b hb
    cases top <;> exact ha.elim
  · obtain ⟨z, hz, -, V, -, hV⟩ := h (CGP.SphereUnknot.toHalf (Knot.stereoInv 0)) (by
      rw [range_eq_empty]
      exact disjoint_empty _)
    obtain ⟨h, w, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hc, rfl⟩ :=
      (CobordismGraph.mem_figure_fst_iff _ z).1 hz
    exact red_ne_blue V hV

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- **The 3-sphere** with a bichrome graph `G` and the weight `n` has the value `δ^n D⁻¹ F'(G)`. -/
theorem isClosedValue_bichromeSphere (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C}
    {x : k} (h : IsGraphValueAt k θ hF Λ t G V x) (n : ℤ) :
    IsClosedValue k θ hF Λ t D δ (bichromeSphere h.2.2.1 n) (δ ^ n * (D⁻¹ * x)) := by
  let Φ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have hΦ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation Φ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine .connected (bichromeSphere h.2.2.1 n) connectedSpace_sphere
    ((sphereGraph G).mapDiffeomorph Φ hΦ) ?_ V _ ?_
  · exact (Figure.image_diffeomorph_comp (fun p : ℝ × ℝ × ℝ =>
      Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) Φ G.figure).symm.trans (figure_sphereCobordism G n).symm
  · have := (CGP.isSurgeryPresentation_sphereGraph G fun i : Fin 0 => i.elim0).comp_diffeomorph Φ hΦ
    refine ⟨hN, 0, CGP.emptyLink, CGP.emptyTube, _, G, _, x, this, fun j => j.elim0, h, ?_⟩
    simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

/-- **A value with a red cycle**: the 3-sphere with a red cycle through a bichrome coupon, whose
blue edge ends at a coupon `g` on a strand of the projective colour `V`, has the value
`δ^n D⁻¹ t_V (g ∘ (Λ ⊗ V))`. -/
theorem exists_isClosedValue_redTadpole [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ)
    {V : C} (hV : isProjective C V) (g : F ⊗ V ⟶ V) (n : ℤ) :
    ∃ (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
      (hG : IsBichrome i G), G.figure = (redTadpole i g).figure ∧
        IsClosedValue k θ hF Λ t D δ (bichromeSphere hG n)
          (δ ^ n * (D⁻¹ * t ⟨V, hV⟩ ((λ_ V).inv ≫ (Λ ▷ V) ≫ g))) := by
  obtain ⟨G, hG, -, h⟩ := exists_isGraphValueAt (θ := θ) (hF := hF) k ht hΛ hV g
  exact ⟨G, h.2.2.1, hG, isClosedValue_bichromeSphere hN h n⟩

end Sphere

section Lines

open LatticeConjectures.Skein (mapFigure mapFigure_image mapSpaceFigure)
open Lyubashenko Lyubashenko.LabelledLine

/-- **Example**: in the lines over `ℚ` the 3-sphere with a blue circle is an admissible closed
cobordism. -/
theorem exists_isAdmissible_line (V : Line) (d : Bool) (n : ℤ) :
    ∃ hG : IsBichrome legs (Diagram.roundAnnulus (BichromeColour.blue V) d),
      (bichromeSphere hG n).IsAdmissible :=
  (isAdmissible_blueCircle_iff V d n).imp fun _ h => h.2 (projective V)

/-- **The weight counts**: for the integral `2` in the lines over `ℚ`, `D = -2` and `δ = -1`, some
closed bichrome graph has the value `1` in space and `(-1)^(n+1) / 2`, and no other, in the 3-sphere
with the weight `n`. -/
theorem exists_isClosedValue_line_iff :
    ∃ (G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty)
      (hG : IsBichrome legs G) (V : Line),
      IsGraphValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm G V 1 ∧
        ∀ (n : ℤ) (z : ℚ), IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm
          (-2) (-1) (bichromeSphere hG n) z ↔ z = (-1) ^ (n + 1) / 2 := by
  obtain ⟨G₀, h₀, hx⟩ := exists_isCutValueAt_strand
  let κ : Fin 0 → Fin G₀.graph.ribbons := fun j => j.elim0
  have hκ : ∀ j, G₀.graph.annular (κ j) = true := fun j => j.elim0
  have hG := (isGraphValueAt_iff_isCutValueAt (fun j => j.elim0) hκ (isRedAlong_redAlong G₀ hκ)
    (isBichrome_redAlong legs G₀ hκ) (𝟙_ Line) 1).2 ⟨1, hx⟩
  refine ⟨redAlong G₀ hκ, hG.2.2.1, 𝟙_ Line, hG, fun n z => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨T, V, y, hT, hy, rfl⟩ := (h.eq_or_exists (by norm_num)).2 connectedSpace_sphere
    let Φ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
    have hΦ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation Φ :=
      Manifold.ModelChange.preserves_equiv _ _ _
    have hfig : (redAlong G₀ hκ).figure =
        mapSpaceFigure (Functor.const (Discrete Line)) G₀.figure := by
      refine Prod.ext ((isRedAlong_redAlong G₀ hκ).1.trans (Set.ext fun z => ⟨?_, ?_⟩))
        (isRedAlong_redAlong G₀ hκ).2
      · rintro ⟨W, hW, ⟨⟨j, -⟩, -⟩ | ⟨-, h⟩⟩
        exacts [j.elim0, ⟨_, hW, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h.symm))⟩]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, hw, .inr ⟨fun j => j.elim0, rfl⟩⟩
    have hT' : T.figure = mapFigure (Functor.const (Discrete Line))
        ((sphereGraph G₀).mapDiffeomorph Φ hΦ).figure :=
      hT.trans ((figure_sphereCobordism _ n).trans ((congrArg _ hfig).trans
        ((mapFigure_image _ _ _).symm.trans (congrArg _
          (Figure.image_diffeomorph_comp (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2])
            Φ G₀.figure)))))
    rw [eq_neg_half_of_isRenormalizedValueAt Φ.symm hΦ.diffeomorph_symm ?_
      ((isRenormalizedValueAt_iff hT' V y).1 hy)]
    · show (-1 : ℚ) ^ n * (-1 / 2) = _
      rw [zpow_add₀ (by norm_num)]
      ring
    · exact eq_empty_of_forall_notMem fun w ⟨_, ⟨w₀, hw₀, _⟩, _⟩ => notMem_empty w₀ (h₀ ▸ hw₀)
  · rintro rfl
    convert isClosedValue_bichromeSphere isRenormalizationPair_neg_two hG n using 1
    rw [zpow_add₀ (by norm_num)]
    norm_num
    ring

end Lines

section NoProjective

/-- A cobordism glued from two without points has none. -/
theorem isEmpty_of_isGluing {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {R S T : DecoratedSurface C} {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism R T} (h : M.IsGluing N X)
    [IsEmpty M.toBordismB.carrier] [IsEmpty N.toBordismB.carrier] :
    IsEmpty X.toBordismB.carrier := by
  obtain ⟨j₁, j₂, hg, -⟩ := h
  obtain ⟨-, -, ⟨huniv, -⟩, -⟩ := hg
  rw [range_eq_empty j₁, range_eq_empty j₂, union_empty] at huniv
  exact univ_eq_empty_iff.1 huniv.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {δ : ℂ}

/-- Without projective colours an admissible cobordism out of a surface without points has none. -/
theorem isEmpty_carrier (hP : ∀ P : C, ¬ Projective P) {R S : DecoratedSurface C}
    [IsEmpty R.surface.carrier] (M : BichromeCobordism i R S) (h : M.IsAdmissible) :
    IsEmpty M.toDecorated.toBordismB.carrier := ⟨fun x => by
  obtain ⟨-, -, -, V, hV, -⟩ := h x (by
    rw [range_eq_empty]
    exact disjoint_empty _)
  exact hP V hV⟩

/-- The weight of a class of cobordisms. -/
def weight {S S' : DecoratedSurface C} : AdmissibleClass i S S' → ℤ :=
  Quot.lift (fun M => M.1.toDecorated.weight) fun _ _ ⟨_, _, _, h⟩ => h

/-- The vectors of the classes of cobordisms, counted with their weights. -/
def weightForm (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (δ : ℂ) (S : DecoratedSurface C) :
    (AdmissibleClass i DecoratedSurface.empty S →₀ ℂ) →ₗ[ℂ] EmptyTheory.Space S :=
  Finsupp.linearCombination ℂ fun N _ => δ ^ weight N

theorem weightForm_apply (S : DecoratedSurface C)
    (a : AdmissibleClass i DecoratedSurface.empty S →₀ ℂ) (hS : PLift (IsEmpty S.surface.carrier)) :
    weightForm i δ S a hS = Finsupp.linearCombination ℂ
      (fun N : AdmissibleClass i DecoratedSurface.empty S => δ ^ weight N) a :=
  LinearMap.congr_fun (f := (LinearMap.proj hS).comp (weightForm i δ S))
    (Finsupp.lhom_ext fun N c => by simp [weightForm]) a

theorem surjective_weightForm (S : DecoratedSurface C) :
    Function.Surjective (weightForm i δ S) := fun x => by
  by_cases hS : IsEmpty S.surface.carrier
  · refine ⟨Finsupp.single (Quot.mk _ (emptyClass i _ S 0)) (x ⟨hS⟩), funext fun h => ?_⟩
    rw [weightForm_apply, Finsupp.linearCombination_single]
    exact (congrArg (x ⟨hS⟩ • ·) (zpow_zero δ)).trans (mul_one _)
  · exact ⟨0, funext fun h => absurd h.down hS⟩

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ) (D : ℂ)

/-- Without projective colours the closed cobordisms without points have the values `δ^n` and
no other closed cobordism has a value. -/
theorem isClosedValue_iff (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0)
    (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty) (z : ℂ) :
    IsClosedValue ℂ θ hF Λ t D δ X z ↔
      IsEmpty X.toDecorated.toBordismB.carrier ∧ z = δ ^ X.toDecorated.weight := by
  refine ⟨fun h => ?_, fun ⟨h, hz⟩ => hz ▸ .empty X h⟩
  induction h with
  | empty X h => exact ⟨h, rfl⟩
  | connected X h T hT V z hz =>
    obtain ⟨-, n, L, Tb, φ, G, κ, x, -, -, ⟨-, -, -, -, -, hV, -⟩, -⟩ := hz
    exact absurd hV (hP V)
  | union M N X y z hM hN h ihM ihN =>
    obtain ⟨hMe, rfl⟩ := ihM
    obtain ⟨hNe, rfl⟩ := ihN
    exact ⟨isEmpty_of_isGluing h, by rw [h.weight_eq_add, zpow_add₀ hδ]⟩

/-- Without projective colours a pairing counts the weights. -/
theorem eq_of_isPairing (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) {S : DecoratedSurface C}
    {M' : BichromeCobordism i S DecoratedSurface.empty} (hM' : M'.IsAdmissible)
    {l : AdmissibleClass i DecoratedSurface.empty S → ℂ} (h : IsPairing ℂ θ hF Λ t D δ M' l)
    (N : AdmissibleClass i DecoratedSurface.empty S) :
    l N = δ ^ M'.toDecorated.weight * δ ^ weight N := by
  induction N using Quot.ind with | mk N
  have hN := isEmpty_carrier hP N.1 N.2
  have hS : IsEmpty S.surface.carrier := EmptyTheory.isEmpty_out (S' := S.blue) N.1.toDecorated hN
  have hM := isEmpty_carrier hP M' hM'
  let X := (emptyClass i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty
    (N.1.toDecorated.weight + M'.toDecorated.weight)).1
  have hX := (h N X (StatementNotions.DGGPR.isGluing_of_isEmpty _ _ _ rfl)).resolve_right
    fun h => h.1 _ (.empty X inferInstance)
  rw [((isClosedValue_iff θ hF Λ t D hP hδ _ _).1 hX).2, mul_comm, ← zpow_add₀ hδ]
  rfl

/-- The relations between fillings are those of the weights. -/
theorem ker_weightForm (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) (S : DecoratedSurface C) :
    LinearMap.ker (weightForm i δ S) =
      ⨅ l : {l : AdmissibleClass i DecoratedSurface.empty S → ℂ //
        ∃ M' : BichromeCobordism i S DecoratedSurface.empty,
          M'.IsAdmissible ∧ IsPairing ℂ θ hF Λ t D δ M' l},
        LinearMap.ker (Finsupp.linearCombination ℂ l.1) := by
  refine le_antisymm (le_iInf fun ⟨l, M', hM', hl⟩ a ha => ?_) fun a ha => funext fun hS => ?_
  · have hlc : Finsupp.linearCombination ℂ l a = δ ^ M'.toDecorated.weight *
        Finsupp.linearCombination ℂ (fun N : AdmissibleClass i _ S => δ ^ weight N) a := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun N _ => by
        rw [eq_of_isPairing θ hF Λ t D hP hδ hM' hl N, smul_eq_mul, smul_eq_mul, mul_left_comm]
    rw [LinearMap.mem_ker, hlc]
    by_cases hS : IsEmpty S.surface.carrier
    · rw [← weightForm_apply S a ⟨hS⟩, LinearMap.mem_ker.1 ha]
      exact mul_zero _
    · have : IsEmpty (AdmissibleClass i DecoratedSurface.empty S) := ⟨fun N => by
        induction N using Quot.ind with | mk N
        exact hS (EmptyTheory.isEmpty_out (S' := S.blue) N.1.toDecorated
          (isEmpty_carrier hP N.1 N.2))⟩
      rw [Subsingleton.elim a 0, map_zero, mul_zero]
  · have := hS.down
    refine (weightForm_apply S a hS).trans ((Submodule.mem_iInf _).1 ha
      ⟨fun N => δ ^ weight N, (emptyClass i S _ 0).1, (emptyClass i S _ 0).2, fun N X hX => ?_⟩)
    have := isEmpty_carrier hP N.1 N.2
    have := isEmpty_of_isGluing hX
    have h : weight (Quot.mk _ N) = X.toDecorated.weight :=
      (add_zero _).symm.trans hX.weight_eq_add.symm
    beta_reduce
    rw [h]
    exact .inl (.empty X this)

/-- **The state spaces without projective colours**: a line for a surface without points and zero
for the others. -/
def stateSpaceEquiv (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) (S : DecoratedSurface C) :
    StateSpace ℂ θ hF Λ t D δ S ≃ₗ[ℂ] EmptyTheory.Space S :=
  (Submodule.quotEquivOfEq _ _ (ker_weightForm θ hF Λ t D hP hδ S).symm).trans
    ((weightForm i δ S).quotKerEquivOfSurjective (surjective_weightForm S))

/-- The weight of a filling counts by `δ`. -/
theorem stateSpaceEquiv_single (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) (S : DecoratedSurface C)
    (N : AdmissibleClass i DecoratedSurface.empty S) (hS : PLift (IsEmpty S.surface.carrier)) :
    stateSpaceEquiv θ hF Λ t D hP hδ S (Submodule.Quotient.mk (Finsupp.single N 1)) hS =
      δ ^ weight N :=
  (weightForm_apply S _ hS).trans (by simp)

/-- The map of a cobordism on the spaces without projective colours: weights count by `δ`. -/
def weightMap (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (δ : ℂ) {S T : DecoratedSurface C}
    (M : BichromeCobordism i S T) (_ : M.IsAdmissible) :
    EmptyTheory.Space S →ₗ[ℂ] EmptyTheory.Space T :=
  δ ^ M.toDecorated.weight • EmptyTheory.linMap M.toDecorated

/-- **Example**: without projective colours the functor is a line on the surfaces without points
and zero on the others. -/
theorem isStateSpaceTQFT_weightMap (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) :
    IsStateSpaceTQFT ℂ θ hF Λ t D δ EmptyTheory.Space (weightMap i δ) := by
  refine ⟨stateSpaceEquiv θ hF Λ t D hP hδ, fun S T M hM N X h => funext fun hT => ?_⟩
  have hN := isEmpty_carrier hP N.1 N.2
  have hX := isEmpty_carrier hP X.1 X.2
  have hS := EmptyTheory.isEmpty_out (S' := S.blue) N.1.toDecorated hN
  have hMe : IsEmpty M.toDecorated.toBordismB.carrier := by
    obtain ⟨j₁, j₂, -⟩ := h
    exact ⟨fun w => hX.false (j₂ w)⟩
  rw [stateSpaceEquiv_single]
  have hw : weight (Quot.mk _ X) = weight (Quot.mk _ N) + M.toDecorated.weight := h.weight_eq_add
  rw [hw, zpow_add₀ hδ, mul_comm]
  exact congrArg (δ ^ M.toDecorated.weight * ·)
    ((EmptyTheory.linMap_of_isEmpty _ hMe _ ⟨hS⟩ hT).trans
      (stateSpaceEquiv_single θ hF Λ t D hP hδ S _ ⟨hS⟩))

/-- For `δ = -1` the weights count: the cobordisms without points are not all the identity of the
line. -/
theorem not_isStateSpaceTQFT_linMap (hP : ∀ P : C, ¬ Projective P) :
    ¬ IsStateSpaceTQFT ℂ θ hF Λ t D (-1) EmptyTheory.Space
      fun {S T} (M : BichromeCobordism i S T) _ =>
        EmptyTheory.linMap (S := S.blue) (S' := T.blue) M.toDecorated := by
  rintro ⟨e, he⟩
  let E (n : ℤ) := emptyClass i DecoratedSurface.empty DecoratedSurface.empty n
  have h := he _ _ (E 1).1 (E 1).2 (E 0) (E 1)
    (StatementNotions.DGGPR.isGluing_of_isEmpty _ _ _ rfl)
  rw [show EmptyTheory.linMap (E 1).1.toDecorated (e _ _) = _ from
    funext fun h => EmptyTheory.linMap_of_isEmpty (E 1).1.toDecorated inferInstance _ h h] at h
  have h0 : (-1 : ℂ) ≠ 0 := by norm_num
  have h1 := congrFun (congrArg (stateSpaceEquiv θ hF Λ t D hP h0 _) ((e _).injective h))
    ⟨inferInstance⟩
  rw [stateSpaceEquiv_single, stateSpaceEquiv_single] at h1
  have h2 : ((-1 : ℂ) ^ (0 : ℤ)) = (-1) ^ (1 : ℤ) := h1
  norm_num at h2

/-- The constant line is not the functor: a sphere without points has the state space zero. -/
theorem not_isStateSpaceTQFT_constant (hP : ∀ P : C, ¬ Projective P) (hδ : δ ≠ 0) :
    ¬ IsStateSpaceTQFT ℂ θ hF Λ t D δ (fun _ => ℂ)
      fun (_ : BichromeCobordism i _ _) _ => LinearMap.id := by
  rintro ⟨e, -⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  have h : ∀ v : EmptyTheory.Space (sphereSurface (C := C)), v = 0 := fun v =>
    funext fun h => (h.down.false x).elim
  exact one_ne_zero (α := ℂ) (((e _).symm.trans (stateSpaceEquiv θ hF Λ t D hP hδ _)).injective
    ((h _).trans (h _).symm))

end NoProjective

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {V V' : DecoratedSurface C → Type w} [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
  [∀ S, AddCommGroup (V' S)] [∀ S, Module k (V' S)]
  {map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
    M.IsAdmissible → (V S →ₗ[k] V T)}
  {map' : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
    M.IsAdmissible → (V' S →ₗ[k] V' T)}

/-- Linear maps on a state space agree when they do on the classes of the fillings. -/
theorem hom_ext_stateSpace {W : Type*} [AddCommGroup W] [Module k W] {S : DecoratedSurface C}
    (e : StateSpace k θ hF Λ t D δ S ≃ₗ[k] V S) {f g : V S →ₗ[k] W}
    (h : ∀ N, f (e (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1))) =
      g (e (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1)))) : f = g := by
  have key : f ∘ₗ e.toLinearMap ∘ₗ Submodule.mkQ _ = g ∘ₗ e.toLinearMap ∘ₗ Submodule.mkQ _ :=
    Finsupp.lhom_ext' fun N => LinearMap.ext_ring (by
      induction N using Quot.ind with | mk N
      exact h N)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact LinearMap.congr_fun key a

/-- **Composites** go to composites. -/
theorem map_comp (h : IsStateSpaceTQFT k θ hF Λ t D δ V map) {R S T : DecoratedSurface C}
    {M : BichromeCobordism i R S} {N : BichromeCobordism i S T} {X : BichromeCobordism i R T}
    (hM : M.IsAdmissible) (hN : N.IsAdmissible) (hX : X.IsAdmissible)
    (hg : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    map X hX = map N hN ∘ₗ map M hM := by
  obtain ⟨e, he⟩ := h
  refine hom_ext_stateSpace (e R) fun W => ?_
  obtain ⟨WM, h₁⟩ := W.1.exists_isGluing M
  obtain ⟨Z, h₂⟩ := WM.exists_isGluing N
  have hWM := W.2.of_isGluing hM h₁
  have hZ := hWM.of_isGluing hN h₂
  rw [LinearMap.comp_apply, he _ _ M hM W ⟨WM, hWM⟩ h₁, he _ _ N hN ⟨WM, hWM⟩ ⟨Z, hZ⟩ h₂,
    he _ _ X hX W ⟨Z, hZ⟩ (h₁.assoc hg h₂)]

/-- **Identities** go to identities. -/
theorem map_id (h : IsStateSpaceTQFT k θ hF Λ t D δ V map) {S : DecoratedSurface C}
    {I : BichromeCobordism i S S} (hI : I.IsMappingCylinder (.refl _ _ _))
    (hI' : I.IsAdmissible) : map I hI' = LinearMap.id := by
  obtain ⟨e, he⟩ := h
  refine hom_ext_stateSpace (e S) fun W => ?_
  obtain ⟨X, hX⟩ := W.1.exists_isGluing I
  have hXa := W.2.of_isGluing hI' hX
  rw [he _ _ I hI' W ⟨X, hXa⟩ hX]
  exact congrArg (fun N => e S (Submodule.Quotient.mk (Finsupp.single N 1)))
    (Quot.sound (DecoratedCobordism.gluing_refl hI hX))

/-- **The functor is determined**: two of them are naturally isomorphic, by isomorphisms that keep
the classes of the fillings. -/
theorem exists_natIso (h : IsStateSpaceTQFT k θ hF Λ t D δ V map)
    (h' : IsStateSpaceTQFT k θ hF Λ t D δ V' map') :
    ∃ e : ∀ S, V S ≃ₗ[k] V' S, ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T)
      (hM : M.IsAdmissible) (x : V S), map' M hM (e S x) = e T (map M hM x) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨fun S => (e S).symm.trans (e' S), fun {S T} M hM x => ?_⟩
  refine LinearMap.congr_fun (hom_ext_stateSpace (e S) (f := map' M hM ∘ₗ
    ((e S).symm.trans (e' S)).toLinearMap) (g := ((e T).symm.trans (e' T)).toLinearMap ∘ₗ map M hM)
    fun N => ?_) x
  obtain ⟨X, hX⟩ := N.1.exists_isGluing M
  have hXa := N.2.of_isGluing hM hX
  simp [he _ _ M hM N ⟨X, hXa⟩ hX, he' _ _ M hM N ⟨X, hXa⟩ hX]

/-- The functor exists on all spaces isomorphic to the state spaces. -/
theorem exists_isStateSpaceTQFT (e : ∀ S, StateSpace k θ hF Λ t D δ S ≃ₗ[k] V S) :
    ∃ map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
      M.IsAdmissible → (V S →ₗ[k] V T), IsStateSpaceTQFT k θ hF Λ t D δ V map :=
  ⟨_, isStateSpaceTQFT_map k θ hF Λ t D δ e⟩

end Functor

/-- **Existence**: for a small category of colours the functor exists, whatever the data. -/
theorem exists_theory {C : Type} [SmallCategory C] [MonoidalCategory C] [RigidCategory C] {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k) :
    ∃ (V : DecoratedSurface C → Type w) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module k (V S))
      (map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
        M.IsAdmissible → (V S →ₗ[k] V T)), IsStateSpaceTQFT k θ hF Λ t D δ V map := by
  let V (S : DecoratedSurface C) : Type w := Shrink.{w} (StateSpace k θ hF Λ t D δ S)
  let _ (S) : AddCommGroup (V S) := inferInstanceAs (AddCommGroup (Shrink.{w} (StateSpace ..)))
  let _ (S) : Module k (V S) := inferInstanceAs (Module k (Shrink.{w} (StateSpace ..)))
  exact ⟨V, _, _, exists_isStateSpaceTQFT fun _ => (Shrink.linearEquiv k _).symm⟩

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {S : DecoratedSurface C}

/-- Diffeomorphic closed cobordisms have the same values. -/
theorem isClosedValue_of_isDiffeomorphic
    {X Y : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty} {z : k}
    (h : IsClosedValue k θ hF Λ t D δ X z) (e : X.toDecorated.IsDiffeomorphic Y.toDecorated) :
    IsClosedValue k θ hF Λ t D δ Y z :=
  (values_congr e).le h

/-- **A filling is zero** in the state space if and only if all values of `L'` on its closed
composites are. -/
theorem mk_single_eq_zero_iff
    (N : {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible}) :
    (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1) : StateSpace k θ hF Λ t D δ S) = 0 ↔
      ∀ (M' : BichromeCobordism i S DecoratedSurface.empty)
        (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty), M'.IsAdmissible →
          N.1.toDecorated.IsGluing M'.toDecorated X.toDecorated →
            ∀ z, IsClosedValue k θ hF Λ t D δ X z → z = 0 := by
  simp only [mk_eq_zero_iff, Finsupp.linearCombination_single, one_smul]
  constructor
  · intro h M' X hM' hX z hz
    obtain ⟨l, hl, rfl⟩ := exists_isPairing_eq M' N hX hz
    exact h M' l hM' hl
  · intro h M' l hM' hl
    obtain ⟨X, hX⟩ := N.1.exists_isGluing M'
    exact (hl N X hX).elim (h M' X hM' hX _) And.right

/-- **The universal construction**: when `L` is the renormalised invariant, a combination `∑ a_N N`
of fillings is zero in the state space if and only if `∑ a_N L(M' ∘ N)` is for all `M'`. -/
theorem mk_eq_zero_iff_of_forall_iff
    {L : Filling i (DecoratedSurface.empty : DecoratedSurface C) → k}
    (hL : ∀ X z, IsClosedValue k θ hF Λ t D δ X.1 z ↔ z = L X) (a : Filling i S →₀ k) :
    (Submodule.Quotient.mk (a.mapDomain toClass) : StateSpace k θ hF Λ t D δ S) = 0 ↔
      ∀ (M' : Cofilling i S) (X : Filling i S → Filling i DecoratedSurface.empty),
        (∀ N : Filling i S, N.1.toDecorated.IsGluing M'.1.toDecorated (X N).1.toDecorated) →
          (a.sum fun N c => c * L (X N)) = 0 := by
  have key : ∀ (M' : Cofilling i S) (l), IsPairing k θ hF Λ t D δ M'.1 l →
      ∀ (N : Filling i S) (X : Filling i DecoratedSurface.empty), N.1.toDecorated.IsGluing
        M'.1.toDecorated X.1.toDecorated → l (toClass N) = L X := fun M' l hl N X hX =>
    (hL _ _).1 ((hl N X.1 hX).resolve_right fun h => h.1 _ ((hL X _).2 rfl))
  have hsum : ∀ l : AdmissibleClass i DecoratedSurface.empty S → k, Finsupp.linearCombination k l
      (a.mapDomain toClass) = a.sum fun N c => c * l (toClass N) := fun l => by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    rfl
  rw [mk_eq_zero_iff]
  constructor
  · intro h M' X hX
    have hl := isPairing_pick (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D) (δ := δ) M'.1
    refine Eq.trans (Finsupp.sum_congr fun N _ => ?_) ((hsum _).symm.trans (h M'.1 _ M'.2 hl))
    rw [key M' _ hl N _ (hX N)]
  · intro h M' l hM' hl
    choose X hX using fun N : Filling i S => N.1.exists_isGluing M'
    rw [hsum]
    refine Eq.trans (Finsupp.sum_congr fun N _ => ?_) (h ⟨M', hM'⟩
      (fun N => ⟨X N, N.2.of_isGluing hM' (hX N)⟩) hX)
    rw [key ⟨M', hM'⟩ l hl N ⟨X N, N.2.of_isGluing hM' (hX N)⟩ (hX N)]

variable (hL : IsSingleValued θ hF Λ t D δ)

include hL

/-- **The pairing is not degenerate**: when `L'` has at most one value on every admissible closed
cobordism, `⟨M', N⟩ = L'(M' ∘ N)` is a non-degenerate pairing of a quotient of the cofillings with
the state space. -/
theorem exists_nondegenerate :
    ∃ (K : Submodule k (AdmissibleClass i S DecoratedSurface.empty →₀ k))
      (B : (AdmissibleClass i S DecoratedSurface.empty →₀ k) ⧸ K →ₗ[k]
        StateSpace k θ hF Λ t D δ S →ₗ[k] k), B.Nondegenerate ∧
      ∀ (M' : Cofilling i S) (N : Filling i S)
        (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty) (z : k),
        N.1.toDecorated.IsGluing M'.1.toDecorated X.toDecorated →
          IsClosedValue k θ hF Λ t D δ X z →
            B (Submodule.Quotient.mk (Finsupp.single (toClass M') 1))
              (Submodule.Quotient.mk (Finsupp.single (toClass N) 1)) = z := by
  let l (M' : BichromeCobordism i S DecoratedSurface.empty)
      (N : AdmissibleClass i DecoratedSurface.empty S) : k := pick (pairingValues θ hF Λ t D δ M' N)
  have hl (M') : IsPairing k θ hF Λ t D δ M' (l M') := isPairing_pick M'
  have huniq {M' : BichromeCobordism i S DecoratedSurface.empty} {l'} (hM' : M'.IsAdmissible)
      (h : IsPairing k θ hF Λ t D δ M' l') : l' = l M' := (isPairing_iff_eq_pick hL hM').1 h
  let φ : AdmissibleClass i S DecoratedSurface.empty → StateSpace k θ hF Λ t D δ S →ₗ[k] k :=
    Quot.lift (fun M' => Submodule.liftQ _ (Finsupp.linearCombination k (l M'.1))
      (iInf_le_of_le ⟨l M'.1, M'.1, M'.2, hl M'.1⟩ le_rfl)) fun M' M'' h => by
        congr 2
        refine funext fun N => ?_
        obtain ⟨N, rfl⟩ := Quot.exists_rep N
        obtain ⟨X, hX⟩ := N.1.exists_isGluing M'.1
        obtain ⟨Y, hY⟩ := N.1.exists_isGluing M''.1
        show pick _ = pick _
        rw [pairingValues_mk hX, pairingValues_mk hY, values_congr
          (hX.isDiffeomorphic_congr N.1.toDecorated.isDiffeomorphic_refl h hY)]
  let B₀ := Finsupp.linearCombination k φ
  refine ⟨LinearMap.ker B₀, (LinearMap.ker B₀).liftQ B₀ le_rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b⟩ h
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.ext h)
  · rintro ⟨a⟩ h
    refine (mk_eq_zero_iff a).2 fun M' l' hM' hl' => ?_
    rw [huniq hM' hl']
    refine Eq.trans ?_ (h (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨M', hM'⟩) 1)))
    rw [Submodule.liftQ_apply]
    simp [B₀]
    rfl
  · intro M' N X z hX hz
    refine Eq.trans (b := l M'.1 (Quot.mk _ N)) ?_ ((congrArg pick (pairingValues_mk hX)).trans
      (pick_eq (hL X (N.2.of_isGluing M'.2 hX)) hz))
    rw [Submodule.liftQ_apply]
    simp only [B₀, Finsupp.linearCombination_single, one_smul]
    exact (Submodule.liftQ_apply _ _ _).trans ((Finsupp.linearCombination_single k _ _).trans
      (one_smul k _))

/-- **The state space of the empty surface** is the ground field: a closed cobordism is its value
under `L'`. -/
theorem exists_stateSpace_empty_equiv :
    ∃ e : StateSpace k θ hF Λ t D δ DecoratedSurface.empty ≃ₗ[k] k,
      ∀ N z, IsClosedValue k θ hF Λ t D δ N.1 z →
        e (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1)) = z := by
  let E := emptyClass i DecoratedSurface.empty DecoratedSurface.empty 0
  have hmul : ∀ (M' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty) (N),
      M'.IsAdmissible → pick (pairingValues θ hF Λ t D δ M' (Quot.mk _ N)) =
        pick (values θ hF Λ t D δ M') * pick (values θ hF Λ t D δ N.1) := fun M' N hM' => by
    obtain ⟨X, hX⟩ := N.1.exists_isGluing M'
    rw [pairingValues_mk hX, pick_values_of_isGluing (hL.ne_zero)
      (hL X (N.2.of_isGluing hM' hX)) hX, mul_comm]
  have hE : pick (values θ hF Λ t D δ E.1) = 1 :=
    (pick_eq (hL E.1 E.2) (.empty E.1 inferInstance)).trans (zpow_zero δ)
  obtain ⟨e, he⟩ := exists_equiv_of_isPairing (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D)
    (δ := δ) (Quot.lift (fun N => pick (values θ hF Λ t D δ N.1)) fun _ _ h =>
      congrArg pick (values_congr h))
    (fun M' l hM' hl => ⟨pick (values θ hF Λ t D δ M'), by
      rw [(isPairing_iff_eq_pick hL hM').1 hl]
      exact funext fun N => by
        obtain ⟨N, rfl⟩ := Quot.exists_rep N
        exact hmul M' N hM'⟩)
    ⟨E.1, _, Quot.mk _ E, E.2, isPairing_pick E.1, by rw [hmul E.1 E E.2, hE]; simp⟩
  exact ⟨e, fun N z hz => (he _).trans (pick_eq (hL N.1 N.2) hz)⟩

end Pairing

section Theory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {V : DecoratedSurface C → Type w} [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
  {map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
    M.IsAdmissible → (V S →ₗ[k] V T)}
  (hL : IsSingleValued θ hF Λ t D δ)

include hL

/-- **Disjoint unions**: when `L'` has at most one value on every admissible closed cobordism, there
are natural injective maps `V(S) ⊗ V(T) → V(S ⊔ T)`. -/
theorem exists_natural_monomorphism (h : IsStateSpaceTQFT k θ hF Λ t D δ V map) :
    ∃ μ : ∀ S T : DecoratedSurface C, V S ⊗[k] V T →ₗ[k] V (S.sum T),
      (∀ S T, LinearMap.ker (μ S T) = ⊥) ∧
      ∀ {S T U W : DecoratedSurface C} (M : BichromeCobordism i S T) (N : BichromeCobordism i U W)
        (X : BichromeCobordism i (S.sum U) (T.sum W)) (hM : M.IsAdmissible) (hN : N.IsAdmissible)
        (hX : X.IsAdmissible), M.toDecorated.IsDisjointUnion N.toDecorated
          (cast (by rw [DecoratedSurface.blue_sum, DecoratedSurface.blue_sum]) X.toDecorated) →
        μ T W ∘ₗ TensorProduct.map (map M hM) (map N hN) = map X hX ∘ₗ μ S U := by
  obtain ⟨μ, hμ, -, hnat⟩ := exists_natural_injective hL
  obtain ⟨e, he⟩ := h.exists_eq_map
  refine ⟨fun S T => (e (S.sum T)).toLinearMap ∘ₗ μ S T ∘ₗ
      (TensorProduct.congr (e S).symm (e T).symm).toLinearMap, fun S T => LinearMap.ker_eq_bot.2
    ((e _).injective.comp ((hμ S T).comp (TensorProduct.congr (e S).symm (e T).symm).injective)),
    fun {S T U W} M N X hM hN hX hu => ?_⟩
  rw [BichromeCobordism.cast_eq_relabel] at hu
  have h := hnat hM hN hX hu
  refine TensorProduct.ext' fun x y => ?_
  have := LinearMap.congr_fun h ((e S).symm x ⊗ₜ (e U).symm y)
  simpa [he] using congrArg (e (T.sum W)) this

omit [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)] in
/-- **Disjoint unions of fillings**: when `L'` has at most one value on every admissible closed
cobordism, there is an injective map `V(S) ⊗ V(T) → V(S ⊔ T)` that takes the class of `N` times the
class of `N'` to that of `N ⊔ N'`. -/
theorem exists_monomorphism_union (S T : DecoratedSurface C) :
    ∃ μ : StateSpace k θ hF Λ t D δ S ⊗[k] StateSpace k θ hF Λ t D δ T →ₗ[k]
        StateSpace k θ hF Λ t D δ (S.sum T), LinearMap.ker μ = ⊥ ∧
      ∀ (N : Filling i S) (N' : Filling i T) (P : Filling i (S.sum T))
        (X : BichromeCobordism i (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum T)),
        N.1.toDecorated.IsDisjointUnion N'.1.toDecorated
          (cast (by rw [DecoratedSurface.blue_sum, DecoratedSurface.blue_sum]) X.toDecorated) →
        (emptyClass i _ _ 0).1.toDecorated.IsGluing X.toDecorated P.1.toDecorated →
          μ (Submodule.Quotient.mk (Finsupp.single (toClass N) 1) ⊗ₜ
              Submodule.Quotient.mk (Finsupp.single (toClass N') 1)) =
            Submodule.Quotient.mk (Finsupp.single (toClass P) 1) := by
  obtain ⟨μ, hμ, hc, -⟩ := exists_natural_injective hL
  refine ⟨μ S T, LinearMap.ker_eq_bot.2 (hμ S T), fun N N' P X hX hP => ?_⟩
  rw [BichromeCobordism.cast_eq_relabel] at hX
  exact hc N.2 N'.2 P.2 (hom_eq_beside hX hP)

/-- **The weight** of a cobordism counts by powers of `δ`. -/
theorem map_weight (h : IsStateSpaceTQFT k θ hF Λ t D δ V map) {S T : DecoratedSurface C}
    {M : BichromeCobordism i S T} (hM : M.IsAdmissible) (n : ℤ) :
    map (reweight M n) (isAdmissible_reweight hM n) = δ ^ n • map M hM := by
  obtain ⟨e, he⟩ := h.exists_eq_map
  rw [he, he, map_reweight hL hM n]
  simp [LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The Maslov index**: the cylinders over a surface from `L₁` to `L₂` and from `L₂` to `L₃`
compose to `δ ^ (-μ(L₁, L₂, L₃))` times the cylinder from `L₁` to `L₃`. -/
theorem map_lagrangianCylinder (h : IsStateSpaceTQFT k θ hF Λ t D δ V map)
    (A : BordismB.ClosedOrientedManifold 2) {L₁ L₂ L₃ : Submodule ℝ (CohomologyOne A)}
    (h₁ : A.IsLagrangianB L₁) (h₂ : A.IsLagrangianB L₂) (h₃ : A.IsLagrangianB L₃)
    {β : LinearMap.BilinForm ℝ (CohomologyOne A)}
    (hβ : A.IsCupPairing (p := 1) (q := 1) ℝ β) :
    map (lagrangianCylinder i A h₂ h₃ 0) (isAdmissible_lagrangianCylinder i A h₂ h₃ 0) ∘ₗ
        map (lagrangianCylinder i A h₁ h₂ 0) (isAdmissible_lagrangianCylinder i A h₁ h₂ 0) =
      δ ^ (-β.maslovIndexB L₁ L₂ L₃) •
        map (lagrangianCylinder i A h₁ h₃ 0) (isAdmissible_lagrangianCylinder i A h₁ h₃ 0) := by
  have e {S T : DecoratedSurface C} {M N : BichromeCobordism i S T} (h : M = N) (hM hN) :
      map M hM = map N hN := by
    subst h
    rfl
  rw [← map_weight hL h, ← map_comp h _ _
    (isAdmissible_lagrangianCylinder i A h₁ h₃ (-β.maslovIndexB L₁ L₂ L₃))
    (isGluing_lagrangianCylinder i A h₁ h₂ h₃ hβ)]
  exact e (reweight_lagrangianCylinder i A h₁ h₃ _).symm _ _

end Theory

section Surfaces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- A filling with a nonzero value is not zero. -/
theorem nontrivial_of_isClosedValue {S : DecoratedSurface C}
    {N : BichromeCobordism i DecoratedSurface.empty S}
    {M' : BichromeCobordism i S DecoratedSurface.empty}
    {X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty} {z : k}
    (hN : N.IsAdmissible) (hM' : M'.IsAdmissible)
    (hX : N.toDecorated.IsGluing M'.toDecorated X.toDecorated)
    (hz : IsClosedValue k θ hF Λ t D δ X z) (h0 : z ≠ 0) :
    Nontrivial (StateSpace k θ hF Λ t D δ S) :=
  ⟨_, 0, fun h => h0 ((mk_single_eq_zero_iff ⟨N, hN⟩).1 h M' X hM' hX z hz)⟩

omit [BraidedCategory C] in
theorem inv_mul_ne_zero (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {x : k} (hx : x ≠ 0) :
    δ ^ (0 : ℤ) * (D⁻¹ * x) ≠ 0 := by
  obtain ⟨dp, dm, ⟨-, -, -, -, -, -, hp, hm⟩, hD, -⟩ := hN
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hp hm (by simpa using hD.symm)
  simp [hD0, hx]

/-- **The sphere** has a nonzero state space when some bichrome graph has a nonzero value in
space: the ball with this graph is not zero. -/
theorem nontrivial_stateSpace_sphere [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) (hx : x ≠ 0) :
    Nontrivial (StateSpace k θ hF Λ t D δ (sphereSurface C)) := by
  obtain ⟨W, N, X, hW, hN', hX, hz⟩ := exists_isClosedValue_sphere hN h 0
  exact nontrivial_of_isClosedValue hW hN' hX hz (inv_mul_ne_zero hN hx)

/-- **The torus** has a nonzero state space when some bichrome graph has a nonzero value in space:
the solid torus with this graph is not zero. -/
theorem nontrivial_stateSpace_torus [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) (hx : x ≠ 0)
    {u : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    Nontrivial (StateSpace k θ hF Λ t D δ (DecoratedCobordism.torusLine hu)) := by
  obtain ⟨W, N, X, hW, hN', hX, hz⟩ := exists_isClosedValue_torus hN h hu 0
  exact nontrivial_of_isClosedValue hW hN' hX hz (inv_mul_ne_zero hN hx)

end Surfaces

section LineSpaces

open Lyubashenko Lyubashenko.LabelledLine DecoratedCobordism Manifold.FlatTorus

/-- The constants of the integral `1` are `D = δ = 1` and `D = δ = -1`. -/
theorem isRenormalizationPair_one {δ : ℚ} (hδ : δ ^ 2 = 1) :
    IsRenormalizationPair ℚ (Iso.refl (𝟭 Line)) legs (ofScalar 1 : 𝟙_ Line ⟶ 𝟙_ Line) δ δ :=
  ⟨1, 1, ⟨_, Iso.refl _, isCoendCounit, fun X => hom_ext (by simp), hom_ext (by simp),
    hom_ext (by simp), one_ne_zero, one_ne_zero⟩, by simp [hδ], by simp⟩

theorem exists_isGraphValueAt_one :
    ∃ (G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty),
      IsGraphValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm G (𝟙_ Line) 1 := by
  obtain ⟨G, -, -, h⟩ := exists_isGraphValueAt (θ := Iso.refl (𝟭 Line)) (hF := isDualCoend)
    (Λ := (ofScalar 1 : 𝟙_ Line ⟶ 𝟙_ Line)) ℚ isRightTrace
    ⟨fun h => one_ne_zero (α := ℚ) (congrArg v h), exists_integral _⟩ (projective (𝟙_ Line))
    (ofScalar 1)
  refine ⟨G, ?_⟩
  convert h
  exact ((scalarForm_apply (projective (𝟙_ Line)) _).trans (by simp)).symm

/-- **Example**: for the lines over `ℚ` with the integral `1` and `D = δ = ±1` the state space of
the empty surface is `ℚ`, and those of the sphere and of the torus are not zero. -/
theorem exists_stateSpace_line {δ : ℚ} (hδ : δ ^ 2 = 1) :
    (∃ e : StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm δ δ
        DecoratedSurface.empty ≃ₗ[ℚ] ℚ, ∀ N z, IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend
          (ofScalar 1) scalarForm δ δ N.1 z →
            e (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ N) 1)) = z) ∧
      Nontrivial (StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm δ δ
        (sphereSurface Line)) ∧
      ∀ {u : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0),
        Nontrivial (StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm δ δ
          (torusLine hu)) := by
  have h0 : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ
  obtain ⟨G, hG⟩ := exists_isGraphValueAt_one
  exact ⟨exists_stateSpace_empty_equiv fun X _ y hy z hz => isClosedValue_unique h0 hy hz,
    nontrivial_stateSpace_sphere (isRenormalizationPair_one hδ) hG one_ne_zero,
    nontrivial_stateSpace_torus (isRenormalizationPair_one hδ) hG one_ne_zero⟩

/-- **The trivial theory**: for the lines over `ℚ` with the integral `1` and `D = δ = 1`, once `L'`
is defined on all admissible closed cobordisms, the state spaces of the sphere and of the torus are
one-dimensional. -/
theorem finrank_stateSpace_line
    (hL : ∀ X : BichromeCobordism legs (DecoratedSurface.empty : DecoratedSurface Line)
      DecoratedSurface.empty, X.IsAdmissible → ∃ z, IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend
        (ofScalar 1) scalarForm 1 1 X z) :
    Module.finrank ℚ (StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1
        (sphereSurface Line)) = 1 ∧
      ∀ {u : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0),
        Module.finrank ℚ (StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm 1 1
          (torusLine hu)) = 1 := by
  have hN := isRenormalizationPair_one (δ := 1) (one_pow 2)
  obtain ⟨G, hG⟩ := exists_isGraphValueAt_one
  refine ⟨?_, fun hu => ?_⟩
  · obtain ⟨W, N, X, hW, hN', hX, hz⟩ := exists_isClosedValue_sphere hN hG 0
    obtain ⟨e, -⟩ := exists_equiv_couponProduct hL hW hN' hX hz (inv_mul_ne_zero hN one_ne_zero)
    rw [e.finrank_eq, Module.finrank_self]
  · obtain ⟨W, N, X, hW, hN', hX, hz⟩ := exists_isClosedValue_torus hN hG hu 0
    obtain ⟨e, -⟩ := exists_equiv_couponProduct hL hW hN' hX hz (inv_mul_ne_zero hN one_ne_zero)
    rw [e.finrank_eq, Module.finrank_self]

variable {V : DecoratedSurface Line → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℚ (V S)]
  {map : ∀ {S T : DecoratedSurface Line} (M : BichromeCobordism legs S T),
    M.IsAdmissible → (V S →ₗ[ℚ] V T)}

/-- **The framing anomaly** shows on the torus: for the lines over `ℚ` with the integral `1` and
`D = δ = -1` there are cylinders of weight `0` whose composite is minus such a cylinder, and not
zero. -/
theorem exists_map_comp_eq_neg_line (h : IsStateSpaceTQFT ℚ (Iso.refl (𝟭 Line)) isDualCoend
      (ofScalar 1) scalarForm (-1) (-1) V map) :
    ∃ (A : BordismB.ClosedOrientedManifold 2) (L₁ L₂ L₃ : Submodule ℝ (CohomologyOne A))
      (h₁ : A.IsLagrangianB L₁) (h₂ : A.IsLagrangianB L₂) (h₃ : A.IsLagrangianB L₃),
      map (lagrangianCylinder legs A h₂ h₃ 0) (isAdmissible_lagrangianCylinder legs A h₂ h₃ 0) ∘ₗ
          map (lagrangianCylinder legs A h₁ h₂ 0)
            (isAdmissible_lagrangianCylinder legs A h₁ h₂ 0) =
        -map (lagrangianCylinder legs A h₁ h₃ 0)
          (isAdmissible_lagrangianCylinder legs A h₁ h₃ 0) ∧
      map (lagrangianCylinder legs A h₁ h₃ 0)
          (isAdmissible_lagrangianCylinder legs A h₁ h₃ 0) ≠ 0 := by
  have hl {u : CohomologyOne flatTorus} (hu : u ≠ 0) : flatTorus.IsLagrangianB (ℝ ∙ u) :=
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ, isLagrangian_periodForm_span_singleton hu⟩
  have hL : IsSingleValued (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm (-1 : ℚ) (-1) :=
    fun X _ y hy z hz => isClosedValue_unique (by norm_num) hy hz
  have key {L₁ L₂ L₃ : Submodule ℝ (CohomologyOne flatTorus)} (h₁ : flatTorus.IsLagrangianB L₁)
      (h₂ : flatTorus.IsLagrangianB L₂) (h₃ : flatTorus.IsLagrangianB L₃) {m : ℤ}
      (hm : LinearMap.BilinForm.maslovIndexB (V := CohomologyOne flatTorus) (periodForm ℝ)
        L₁ L₂ L₃ = m) :=
    hm ▸ map_lagrangianCylinder hL h flatTorus h₁ h₂ h₃ (isIntersectionForm_flatTorus_periodForm ℝ)
  refine ⟨flatTorus, _, _, _, hl (windingClassOne_ne_zero ℝ), hl (windingClassTwo_ne_zero ℝ),
    hl CGP.windingClassSum_ne_zero, ?_, fun h0 => ?_⟩
  · exact (key _ _ _ (LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ))).trans
        ((congrArg (· • _) (zpow_one _)).trans (neg_one_smul ℚ _))
  · have h1 := key (hl (windingClassOne_ne_zero ℝ)) (hl CGP.windingClassSum_ne_zero)
      (hl (windingClassOne_ne_zero ℝ))
      (LinearMap.BilinForm.maslovIndex_self_outer _ (periodForm_self ℝ) _ _)
    rw [h0, LinearMap.comp_zero, neg_zero, zpow_zero, one_smul,
      map_id h (isMappingCylinder_lagrangianCylinder legs flatTorus _)] at h1
    obtain ⟨e, -⟩ := h
    have := (exists_stateSpace_line (δ := -1) (by norm_num)).2.2 (windingClassOne_ne_zero ℝ)
    obtain ⟨x, hx⟩ := exists_ne (0 : StateSpace ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1)
      scalarForm (-1) (-1) (torusLine (windingClassOne_ne_zero ℝ)))
    exact hx ((e _).injective ((LinearMap.congr_fun h1 (e _ x)).symm.trans (map_zero _).symm))

/-- **Example**: for the lines over `ℚ` with the integral `1` and `D = δ = -1` the functor exists.
Its space is a line for the empty surface and not zero for the sphere, and over the torus there are
cylinders of weight `0` whose composite is minus such a cylinder, and not zero. -/
theorem exists_theory_line :
    ∃ (V : DecoratedSurface Line → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℚ (V S))
      (map : ∀ {S T : DecoratedSurface Line} (M : BichromeCobordism legs S T),
        M.IsAdmissible → (V S →ₗ[ℚ] V T)),
      IsStateSpaceTQFT ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1) scalarForm (-1) (-1) V map ∧
        Nonempty (V DecoratedSurface.empty ≃ₗ[ℚ] ℚ) ∧ Nontrivial (V (sphereSurface Line)) ∧
        ∃ (A : BordismB.ClosedOrientedManifold 2) (L₁ L₂ L₃ : Submodule ℝ (CohomologyOne A))
          (h₁ : A.IsLagrangianB L₁) (h₂ : A.IsLagrangianB L₂) (h₃ : A.IsLagrangianB L₃),
          map (lagrangianCylinder legs A h₂ h₃ 0)
                (isAdmissible_lagrangianCylinder legs A h₂ h₃ 0) ∘ₗ
              map (lagrangianCylinder legs A h₁ h₂ 0)
                (isAdmissible_lagrangianCylinder legs A h₁ h₂ 0) =
            -map (lagrangianCylinder legs A h₁ h₃ 0)
              (isAdmissible_lagrangianCylinder legs A h₁ h₃ 0) ∧
          map (lagrangianCylinder legs A h₁ h₃ 0)
              (isAdmissible_lagrangianCylinder legs A h₁ h₃ 0) ≠ 0 := by
  obtain ⟨V, _, _, map, h⟩ := exists_theory ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 1)
    scalarForm (-1) (-1)
  obtain ⟨⟨e₀, -⟩, h1, -⟩ := exists_stateSpace_line (δ := -1) (by norm_num)
  refine ⟨V, _, _, map, h, ?_, ?_, exists_map_comp_eq_neg_line h⟩
  · obtain ⟨e, -⟩ := h
    exact ⟨(e _).symm.trans e₀⟩
  · obtain ⟨e, -⟩ := h
    exact (e _).symm.toEquiv.nontrivial

end LineSpaces

end DGGPR.StateSpaceTest

end
