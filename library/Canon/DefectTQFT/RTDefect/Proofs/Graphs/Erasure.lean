/-
Theories do not see the invisible parts of graphs.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ErasedGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ErasedInvariant

/-!
# Erasing invisible parts keeps the maps

In a bordism between surfaces without marked points let a graph be coloured by tagged objects of
a modular category, with a pure figure.  The graph with the tags forgotten and the graph without
the invisible parts have one map in every Reshetikhin–Turaev theory: on connected closed
manifolds they have one invariant, closed manifolds split into their components, and the maps are
found from closed values by gluing fillings and cofillings of visible parts alone.

## Main results

* `FieldTheoryResults.RTDefect.closed_map_eq_of_erase`: closed bordisms.
* `FieldTheoryResults.RTDefect.map_eq_of_erase`: bordisms between surfaces without marked points.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set DefectTQFT DefectTQFT.RT
open FieldTheoryResults.RTDefect.Tagged (forget eraseFigure IsPureFigure)
open LatticeConjectures.Skein (mapFigure mapGraph)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- A moved erased graph is the erasure of the moved graph, and purity moves along. -/
theorem figure_mapDiffeomorph_erase (T : InManifold (Tagged C) o) (hT : IsPureFigure T.figure)
    (T' : InManifold C o) (hT' : T'.figure = eraseFigure T.figure) (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (hf : o.Preserves o' f) :
    IsPureFigure (T.mapDiffeomorph f hf).figure ∧
      (T'.mapDiffeomorph f hf).figure = eraseFigure (T.mapDiffeomorph f hf).figure := by
  obtain ⟨h₁, h₂⟩ := InManifold.carries_iff.1 (InManifold.carries_mapDiffeomorph T f hf)
  obtain ⟨h₁', h₂'⟩ := InManifold.carries_iff.1 (InManifold.carries_mapDiffeomorph T' f hf)
  refine ⟨⟨fun z hz => ?_, fun w hw => ?_⟩, Prod.ext ?_ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h₁.subset hz
    exact hT.1 y hy
  · obtain ⟨y, hy, rfl⟩ := h₂.subset hw
    exact hT.2 y hy
  · refine (h₁'.trans (congrArg _ (congrArg Prod.fst hT'))).trans (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨y, ⟨hy, hv⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨h₁.ge (mem_image_of_mem _ hy), hv⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hv⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := h₁.subset hz
      exact ⟨_, ⟨y, ⟨hy, hv⟩, rfl⟩, rfl⟩
  · refine (h₂'.trans (congrArg _ (congrArg Prod.snd hT'))).trans (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨y, ⟨hy, hv⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨h₂.ge (mem_image_of_mem _ hy), hv⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hv⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := h₂.subset hw
      exact ⟨_, ⟨y, ⟨hy, hv⟩, rfl⟩, rfl⟩

end Carried

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y Z : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
  {i : X → Z} {j : Y → Z} {U : BordismFigure (Tagged C) Z} {P : BordismFigure (Tagged C) X}
  {Q : BordismFigure (Tagged C) Y} {G : BordismFigure C Z} {GP : BordismFigure C X}
  {GQ : BordismFigure C Y}

/-- The image of two united figures without tags. -/
theorem eq_map_sup_of_forget (hU : U = P.map i ⊔ Q.map j) (hG : G = mapFigure forget U)
    (hP : GP = mapFigure forget P) (hQ : GQ = mapFigure forget Q) :
    G = GP.map i ⊔ GQ.map j := by
  subst hU hG hP hQ
  exact Tagged.mapFigure_map_sup forget i j P Q

/-- The erasure of two united figures. -/
theorem eq_map_sup_of_erase (hU : U = P.map i ⊔ Q.map j) (hG : G = eraseFigure U)
    (hP : GP = eraseFigure P) (hQ : GQ = eraseFigure Q) :
    G = GP.map i ⊔ GQ.map j := by
  subst hU hG hP hQ
  exact Tagged.eraseFigure_map_sup i j P Q

end Figures

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- In a closed bordism the graph with the tags forgotten and the erased graph have one map. -/
theorem closed_map_eq_of_erase (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (Tagged C))
      DecoratedSurface.empty) (hX : IsPureFigure X.graph.figure)
    (G G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB)
    (hG : G.figure = mapFigure forget X.graph.figure)
    (hG' : G'.figure = eraseFigure X.graph.figure) :
    Z.map (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
        ⟨X.toBordismB, G, X.weight⟩ =
      Z.map (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
        ⟨X.toBordismB, G', X.weight⟩ := by
  have hZ := Z.isGraphTQFT.1
  revert G G' hX
  induction X using closed_induction with
  | hempty Y hY =>
    intro _ G G' _ _
    refine map_eq_of_figure_eq hZ (Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)) _
    · exact isEmptyElim (α := Y.toBordismB.carrier) z.1
    · exact isEmptyElim (α := Y.toBordismB.carrier) (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  | hconn Y hY =>
    intro hp G G' hG hG'
    have : Nonempty Y.toBordismB.carrier := hY.toNonempty
    obtain ⟨T, hT⟩ := Y.exists_hasClosedGraph
    obtain ⟨T₁, hT₁, -, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      ⟨Y.toBordismB, G, Y.weight⟩ hY
    obtain ⟨T₂, hT₂, -, hval₂⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      ⟨Y.toBordismB, G', Y.weight⟩ hY
    let R := (Tagged.isRecolouring_forget θ).toIsStrictOnObjects
    obtain rfl : T₁ = mapGraph R T := InManifold.ext_figure (Eq.trans hT₁ (hG.trans
      ((congrArg _ hT).symm.trans (LatticeConjectures.Skein.figure_mapGraph R T).symm)))
    have hpT : IsPureFigure T.figure := hT ▸ hp
    have hT₂' : T₂.figure = eraseFigure T.figure := Eq.trans hT₂ (hG'.trans (congrArg _ hT).symm)
    let U : TopologicalSpace.Opens Y.toBordismB.carrier := ⊤
    obtain ⟨N, hN, f₀, hf₀⟩ := BordismB.exists_partModel Y.toBordismB U isClosed_univ
      (connectedSpace_iff_univ.1 hY)
    have : Nonempty U := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    let d : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Y.toBordismB.carrier :=
      IsLocalDiffeomorph.diffeomorphOfBijective (Manifold.isLocalDiffeomorph_subtype_val U)
        ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    have hd : (Y.toBordismB.orientation.restrictOpens U).Preserves Y.toBordismB.orientation d :=
      Y.toBordismB.orientation.restrictOpens_preserves U
    let f := d.symm.trans f₀
    have hf : Y.toBordismB.orientation.Preserves N.orientation f := fun x =>
      (hf₀ (d.symm x)).comp (hd.diffeomorph_symm x) (f₀.mdifferentiable (by simp) _)
        (d.symm.mdifferentiable (by simp) _)
    obtain ⟨hpf, hef⟩ := figure_mapDiffeomorph_erase T hpT T₂ hT₂' f hf
    obtain ⟨z, hz₁, hz₂⟩ := exists_isGraphInvariant_forget_erase hθ hD _ hpf _ hef
    rw [Recolour.mapGraph_mapDiffeomorph, isGraphInvariant_mapDiffeomorph_iff] at hz₁
    rw [isGraphInvariant_mapDiffeomorph_iff] at hz₂
    exact (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1
      ((hval₁ z hz₁).trans (hval₂ z hz₂).symm))
  | hglue P Q Y hg hP hQ =>
    intro hp G G' hG hG'
    obtain ⟨j₁, j₂, hj, hfig, hw⟩ := figure_eq_of_isGluing hg rfl
    replace hp := (Tagged.isPureFigure_map_sup_iff j₁ j₂ _ _).1 (hfig ▸ hp)
    obtain ⟨GP, hGP⟩ := exists_forgetGraph (S := ExtendedSurface.empty)
      (T := ExtendedSurface.empty) P.graph
    obtain ⟨GQ, hGQ⟩ := exists_forgetGraph (S := ExtendedSurface.empty)
      (T := ExtendedSurface.empty) Q.graph
    obtain ⟨GP', hGP'⟩ := exists_eraseGraph (S := ExtendedSurface.empty)
      (T := ExtendedSurface.empty) P.graph hp.1
    obtain ⟨GQ', hGQ'⟩ := exists_eraseGraph (S := ExtendedSurface.empty)
      (T := ExtendedSurface.empty) Q.graph hp.2
    let O : DecoratedSurface C := DecoratedSurface.empty
    let P₁ : DecoratedCobordism O O := ⟨P.toBordismB, GP, P.weight⟩
    let P₂ : DecoratedCobordism O O := ⟨P.toBordismB, GP', P.weight⟩
    let Q₁ : DecoratedCobordism O O := ⟨Q.toBordismB, GQ, Q.weight⟩
    let Q₂ : DecoratedCobordism O O := ⟨Q.toBordismB, GQ', Q.weight⟩
    let Y₁ : DecoratedCobordism O O := ⟨Y.toBordismB, G, Y.weight⟩
    let Y₂ : DecoratedCobordism O O := ⟨Y.toBordismB, G', Y.weight⟩
    have e := hZ.map_comp P₁ Q₁ Y₁ (isGluing_of_figure_eq (M₁ := P₁) (M₂ := Q₁) (X := Y₁)
      rfl rfl rfl (j₁ := j₁) (j₂ := j₂) hj (eq_map_sup_of_forget hfig hG hGP hGQ) hw)
    have e' := hZ.map_comp P₂ Q₂ Y₂ (isGluing_of_figure_eq (M₁ := P₂) (M₂ := Q₂) (X := Y₂)
      rfl rfl rfl (j₁ := j₁) (j₂ := j₂) hj (eq_map_sup_of_erase hfig hG' hGP' hGQ') hw)
    exact e.trans ((congr (congrArg CategoryStruct.comp (hP hp.1 GP GP' hGP hGP'))
      (hQ hp.2 GQ GQ' hGQ hGQ')).trans e'.symm)

/-- **A theory does not see invisible parts.**  In a bordism between surfaces without marked
points the graph with the tags forgotten and the erased graph have one map. -/
theorem map_eq_of_erase (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ D) {S T : BordismB.ExtendedSurface} (W : BordismB S.surface T.surface)
    (n : ℤ)
    (N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C)))
      (S' := DecoratedSurface.ofExtended T) W) (hN : IsPureFigure N.figure)
    (G G' : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
      (S' := DecoratedSurface.ofExtended T) W)
    (hG : G.figure = mapFigure forget N.figure) (hG' : G'.figure = eraseFigure N.figure) :
    Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T) ⟨W, G, n⟩ =
      Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
        ⟨W, G', n⟩ := by
  have hZ := Z.isGraphTQFT.1
  have hU := Z.isGraphTQFT.2.1
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU _) ?_)
  rintro _ ⟨F, rfl⟩
  refine sub_eq_zero.1
    (SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _ fun K => ?_)
  rw [map_sub, sub_eq_zero]
  obtain ⟨NF, hpF, hfF, heF⟩ := exists_visibleGraph (S := ExtendedSurface.empty) (T := S) F.graph
  obtain ⟨NK, hpK, hfK, heK⟩ := exists_visibleGraph (S := T) (T := ExtendedSurface.empty) K.graph
  let F₀ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (Tagged C))
      (DecoratedSurface.ofExtended S) := ⟨F.toBordismB, NF, F.weight⟩
  let M : DecoratedCobordism (DecoratedSurface.ofExtended S : DecoratedSurface (Tagged C))
      (DecoratedSurface.ofExtended T) := ⟨W, N, n⟩
  let K₀ : DecoratedCobordism (DecoratedSurface.ofExtended T : DecoratedSurface (Tagged C))
      DecoratedSurface.empty := ⟨K.toBordismB, NK, K.weight⟩
  obtain ⟨A, hA⟩ := DecoratedCobordism.exists_isGluing F₀ M
  obtain ⟨B, hB⟩ := DecoratedCobordism.exists_isGluing A K₀
  obtain ⟨a₁, a₂, ha, haf, haw⟩ := figure_eq_of_isGluing hA rfl
  obtain ⟨b₁, b₂, hb, hbf, hbw⟩ := figure_eq_of_isGluing hB rfl
  have hpA : IsPureFigure A.graph.figure :=
    haf ▸ (Tagged.isPureFigure_map_sup_iff a₁ a₂ _ _).2 ⟨hpF, hN⟩
  have hpB : IsPureFigure B.graph.figure :=
    hbf ▸ (Tagged.isPureFigure_map_sup_iff b₁ b₂ _ _).2 ⟨hpA, hpK⟩
  obtain ⟨GA, hGA⟩ := exists_forgetGraph (S := ExtendedSurface.empty) (T := T) A.graph
  obtain ⟨GA', hGA'⟩ := exists_eraseGraph (S := ExtendedSurface.empty) (T := T) A.graph hpA
  obtain ⟨GB, hGB⟩ := exists_forgetGraph (S := ExtendedSurface.empty)
    (T := ExtendedSurface.empty) B.graph
  obtain ⟨GB', hGB'⟩ := exists_eraseGraph (S := ExtendedSurface.empty)
    (T := ExtendedSurface.empty) B.graph hpB
  have key := closed_map_eq_of_erase hθ hD Z B hpB GB GB' hGB hGB'
  replace hGB := eq_map_sup_of_forget hbf hGB hGA hfK.symm
  replace hGB' := eq_map_sup_of_erase hbf hGB' hGA' heK.symm
  replace hGA := eq_map_sup_of_forget haf hGA hfF.symm hG
  replace hGA' := eq_map_sup_of_erase haf hGA' heF.symm hG'
  let O : DecoratedSurface C := DecoratedSurface.empty
  let S₁ : DecoratedSurface C := DecoratedSurface.ofExtended S
  let T₁ : DecoratedSurface C := DecoratedSurface.ofExtended T
  let M₁ : DecoratedCobordism S₁ T₁ := ⟨W, G, n⟩
  let M₂ : DecoratedCobordism S₁ T₁ := ⟨W, G', n⟩
  let A₁ : DecoratedCobordism O T₁ := ⟨A.toBordismB, GA, A.weight⟩
  let A₂ : DecoratedCobordism O T₁ := ⟨A.toBordismB, GA', A.weight⟩
  let B₁ : DecoratedCobordism O O := ⟨B.toBordismB, GB, B.weight⟩
  let B₂ : DecoratedCobordism O O := ⟨B.toBordismB, GB', B.weight⟩
  have e₁ : Z.map B₁ = (Z.map F ≫ Z.map M₁) ≫ Z.map K :=
    (hZ.map_comp A₁ K B₁ (isGluing_of_figure_eq (M₁ := A₁) (M₂ := K) (X := B₁) rfl rfl rfl
      (j₁ := b₁) (j₂ := b₂) hb hGB hbw)).trans (congrArg (· ≫ Z.map K)
        (hZ.map_comp F M₁ A₁ (isGluing_of_figure_eq (M₁ := F) (M₂ := M₁) (X := A₁) rfl rfl rfl
          (j₁ := a₁) (j₂ := a₂) ha hGA haw)))
  have e₂ : Z.map B₂ = (Z.map F ≫ Z.map M₂) ≫ Z.map K :=
    (hZ.map_comp A₂ K B₂ (isGluing_of_figure_eq (M₁ := A₂) (M₂ := K) (X := B₂) rfl rfl rfl
      (j₁ := b₁) (j₂ := b₂) hb hGB' hbw)).trans (congrArg (· ≫ Z.map K)
        (hZ.map_comp F M₂ A₂ (isGluing_of_figure_eq (M₁ := F) (M₂ := M₂) (X := A₂) rfl rfl rfl
          (j₁ := a₁) (j₂ := a₂) ha hGA' haw)))
  have h := congrArg (fun φ => (Z.unit.hom ≫ φ).hom (1 : k)) (e₁.symm.trans (key.trans e₂))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

end FieldTheoryResults.RTDefect

end
