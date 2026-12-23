/-
A theory does not see automorphisms of the colours of ribbons.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Gauge.Constant
import Canon.DGGPR.SpineHandlebody

/-!
# Gauge invariance of a theory

Automorphisms of the colours of the ribbons that are trivial at the marked points, applied to the
colours of all coupons, do not change the map of a decorated cobordism: graph and changed graph
are the two images of one graph coloured by triples, and their closures have equal numbers.

## Main results

* `FieldTheoryResults.Orbifold.Gauge.map_fst_eq_map_snd`: the two images have one map.
* `FieldTheoryResults.Orbifold.Gauge.map_recolour_eq`: invariance under automorphisms of the colours.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapFigure mapSpaceFigure mapColouring_arrow)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Gauge

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- Constant triples have the marks of the surface at their first objects. -/
theorem marks_fst (S : DecoratedSurface C) :
    S.marks = mark IsoGraph.fst '' (surface constantTriples S).marks := by
  refine Eq.trans ?_
    (image_image (mark (IsoGraph.fst (F := 𝟭 C))) (mark constantTriples) S.marks).symm
  exact (image_id' _).symm

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- Constant triples have the marks of the surface at their second objects. -/
theorem marks_snd (S : DecoratedSurface C) :
    S.marks = mark IsoGraph.snd '' (surface constantTriples S).marks := by
  refine Eq.trans ?_
    (image_image (mark (IsoGraph.snd (F := 𝟭 C))) (mark constantTriples) S.marks).symm
  exact (image_id' _).symm

variable {S T : DecoratedSurface C} (θ : 𝟭 C ≅ 𝟭 C)

/-- The first image of a cobordism of triples between constant surfaces. -/
abbrev leftImage (M : DecoratedCobordism (surface constantTriples S) (surface constantTriples T)) :
    DecoratedCobordism S T :=
  cobordism (leftStrict θ) M (marks_fst S) (marks_fst T)

/-- The second image of a cobordism of triples between constant surfaces. -/
abbrev rightImage (M : DecoratedCobordism (surface constantTriples S) (surface constantTriples T)) :
    DecoratedCobordism S T :=
  cobordism (rightStrict θ) M (marks_snd S) (marks_snd T)

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- Constant triples are carried back identically by the first projection. -/
theorem mapFigure_fst_constant {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : BordismFigure C X) :
    mapFigure (IsoGraph.fst (F := 𝟭 C)) (mapFigure constantTriples F) = F := by
  simp only [mapFigure, image_image]
  exact Prod.ext (image_id' _) (image_id' _)

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- Constant triples are carried back identically by the second projection. -/
theorem mapFigure_snd_constant {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : BordismFigure C X) :
    mapFigure (IsoGraph.snd (F := 𝟭 C)) (mapFigure constantTriples F) = F := by
  simp only [mapFigure, image_image]
  refine Prod.ext (image_id' _) ((image_congr fun w _ => ?_).trans (image_id' _))
  refine Prod.ext rfl ?_
  refine Arrow.ext rfl rfl ?_
  show IsoGraph.snd.map (X := IsoGraph.of (𝟭 C) w.2.left) (Y := IsoGraph.of (𝟭 C) w.2.right)
    w.2.hom = _
  simp [IsoGraph.of]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Preadditive C] in
/-- Both images of a constantly coloured cobordism are the cobordism. -/
theorem isDiffeomorphic_images (M : DecoratedCobordism S T) :
    (cobordism (leftStrict θ) (cobordism isStrictOnObjects_constantTriples M rfl rfl)
        (marks_fst S) (marks_fst T)).IsDiffeomorphic M ∧
      (cobordism (rightStrict θ) (cobordism isStrictOnObjects_constantTriples M rfl rfl)
        (marks_snd S) (marks_snd T)).IsDiffeomorphic M :=
  ⟨⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
      ((figure_graph _ _).trans ((congrArg (mapFigure IsoGraph.fst)
        (figure_graph isStrictOnObjects_constantTriples M.graph)).trans
        (mapFigure_fst_constant _))), rfl⟩,
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
      ((figure_graph _ _).trans ((congrArg (mapFigure IsoGraph.snd)
        (figure_graph isStrictOnObjects_constantTriples M.graph)).trans
        (mapFigure_snd_constant _))), rfl⟩⟩

variable {θ} [IsAlgClosed k] {D : k}

/-- **The two images have one map.** -/
theorem map_fst_eq_map_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (M : DecoratedCobordism (surface constantTriples S) (surface constantTriples T)) :
    Z.map (leftImage θ M) = Z.map (rightImage θ M) := by
  have hZ := Z.isGraphTQFT.1
  have hU := Z.isGraphTQFT.2.1
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU S) ?_)
  rintro _ ⟨P, rfl⟩
  rw [← sub_eq_zero]
  refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _ fun Q => ?_
  rw [map_sub, sub_eq_zero]
  let hc := isStrictOnObjects_constantTriples (C := C)
  let P' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph (𝟭 C)))
      (surface constantTriples S) := cobordism hc P (marks_empty _) rfl
  let Q' : DecoratedCobordism (surface constantTriples T)
      (DecoratedSurface.empty : DecoratedSurface (IsoGraph (𝟭 C))) :=
    cobordism hc Q rfl (marks_empty _)
  obtain ⟨X₁, hX₁⟩ := DecoratedCobordism.exists_isGluing P' M
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing X₁ Q'
  have hp₁ : DecoratedCobordism.IsDiffeomorphic
      (cobordism (leftStrict θ) P' (marks_empty _) (marks_fst S)) P ∧
      DecoratedCobordism.IsDiffeomorphic
        (cobordism (rightStrict θ) P' (marks_empty _) (marks_snd S)) P :=
    isDiffeomorphic_images θ P
  have hq₁ : DecoratedCobordism.IsDiffeomorphic
      (cobordism (leftStrict θ) Q' (marks_fst T) (marks_empty _)) Q ∧
      DecoratedCobordism.IsDiffeomorphic
        (cobordism (rightStrict θ) Q' (marks_snd T) (marks_empty _)) Q :=
    isDiffeomorphic_images θ Q
  have key : ∀ {O A B O' : ModuleCat.{v} k} {p p' : O ⟶ A} {m : A ⟶ B} {q q' : B ⟶ O'}
      {x₁ : O ⟶ B} {x : O ⟶ O'},
      x = CategoryStruct.comp x₁ q → x₁ = CategoryStruct.comp p m → p = p' → q = q' →
        x = CategoryStruct.comp (CategoryStruct.comp p' m) q' := by
    intros; subst_vars; rfl
  have e₁ : Z.map (cobordism (leftStrict θ) X (marks_empty _) (marks_empty _)) =
      (Z.map P ≫ Z.map (leftImage θ M)) ≫ Z.map Q := by
    exact key (hZ.map_comp _ _ _ (isGluing (leftStrict θ) (hA := marks_empty _) (hB := marks_fst T)
        (hC := marks_empty _) hX))
      (hZ.map_comp _ _ _ (isGluing (leftStrict θ) (hA := marks_empty _) (hB := marks_fst S)
        (hC := marks_fst T) hX₁))
      (hZ.map_congr _ _ hp₁.1) (hZ.map_congr _ _ hq₁.1)
  have e₂ : Z.map (cobordism (rightStrict θ) X (marks_empty _) (marks_empty _)) =
      (Z.map P ≫ Z.map (rightImage θ M)) ≫ Z.map Q := by
    exact key (hZ.map_comp _ _ _ (isGluing (rightStrict θ) (hA := marks_empty _) (hB := marks_snd T)
        (hC := marks_empty _) hX))
      (hZ.map_comp _ _ _ (isGluing (rightStrict θ) (hA := marks_empty _) (hB := marks_snd S)
        (hC := marks_snd T) hX₁))
      (hZ.map_congr _ _ hp₁.2) (hZ.map_congr _ _ hq₁.2)
  have h := closedValue_fst_eq_snd hθ hD Z X
  have h' := (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1 h)
  have h'' := e₁.symm.trans (h'.trans e₂)
  exact congrArg (fun f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty =>
    (Z.unit.hom ≫ f).hom (1 : k)) h''

/-- **Gauge invariance**: coupon colours changed by automorphisms of the colours of the ribbons,
trivial on the ribbons with a free end, give the same map.  The condition says that the old and
the new colour of each coupon are the two images of one morphism of triples. -/
theorem map_recolour_eq (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (M : DecoratedCobordism S T)
    (φ : ∀ r, M.graph.diagram.colouring.ribbon r ≅ M.graph.diagram.colouring.ribbon r)
    (hfree : ∀ b, M.graph.diagram.graph.IsFree b → φ b.1 = Iso.refl _)
    (g : ∀ c, M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true)
    (hg : ∀ c (f : M.graph.diagram.graph.baseColour
          (fun r => (⟨_, _, φ r⟩ : IsoGraph (𝟭 C))) c false ⟶
        M.graph.diagram.graph.baseColour (fun r => (⟨_, _, φ r⟩ : IsoGraph (𝟭 C))) c true),
      Arrow.mk (IsoGraph.fst.map f) = Arrow.mk (M.graph.diagram.colouring.coupon c) →
        Arrow.mk (IsoGraph.snd.map f) = Arrow.mk (g c)) :
    Z.map (M.recolour ⟨M.graph.diagram.colouring.ribbon, g⟩ fun _ _ => rfl) = Z.map M := by
  let K := M.graph.diagram.colouring
  let Γ := M.graph.diagram.graph
  let col : Fin Γ.ribbons → IsoGraph (𝟭 C) := fun r => ⟨_, _, φ r⟩
  let R₁ := leftStrict (C := C) θ
  let f : ∀ c, Γ.baseColour col c false ⟶ Γ.baseColour col c true := fun c =>
    IsoGraph.fst.preimage (eqToHom (R₁.obj_baseColour Γ col c false) ≫ K.coupon c ≫
      eqToHom (R₁.obj_baseColour Γ col c true).symm)
  have hf : ∀ c, Arrow.mk (IsoGraph.fst.map (f c)) = Arrow.mk (K.coupon c) := fun c => by
    refine (congrArg Arrow.mk (Functor.map_preimage _ _)).trans ?_
    exact Assembly.arrow_mk_eqToHom _ _ _
  let N₀ : DecoratedCobordism (surface constantTriples S) (surface constantTriples T) :=
    cobordism isStrictOnObjects_constantTriples M rfl rfl
  let N := N₀.recolour ⟨col, f⟩ fun b hb => by
    show (⟨_, _, φ b.1⟩ : IsoGraph (𝟭 C)) = _
    rw [hfree b hb]
    rfl
  have h₁ : (leftImage θ N).IsDiffeomorphic M := by
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq _).trans ?_, rfl⟩
    change (⨆ h, _) = ⨆ h, _
    refine iSup_congr fun h => congrArg (Figure.image _ _) ?_
    refine congrArg (fun F : Figure C => (({z ∈ F.1 | z.1 ∈ openCube}, F.2) : Figure C)) ?_
    refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨c, rfl⟩
      exact ⟨c, Prod.ext rfl ((mapColouring_arrow R₁ ⟨col, f⟩ c).trans (hf c)).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, Prod.ext rfl ((mapColouring_arrow R₁ ⟨col, f⟩ c).trans (hf c))⟩
  have h₂ : (rightImage θ N).IsDiffeomorphic
      (M.recolour ⟨M.graph.diagram.colouring.ribbon, g⟩ fun _ _ => rfl) := by
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq _).trans ?_, rfl⟩
    change (⨆ h, _) = ⨆ h, _
    refine iSup_congr fun h => congrArg (Figure.image _ _) ?_
    refine congrArg (fun F : Figure C => (({z ∈ F.1 | z.1 ∈ openCube}, F.2) : Figure C)) ?_
    refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨c, rfl⟩
      exact ⟨c, Prod.ext rfl ((mapColouring_arrow (rightStrict θ) ⟨col, f⟩ c).trans (hg c _ (hf c))).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, Prod.ext rfl ((mapColouring_arrow (rightStrict θ) ⟨col, f⟩ c).trans (hg c _ (hf c)))⟩
  exact ((Z.isGraphTQFT.1.map_congr _ _ h₂).symm.trans (map_fst_eq_map_snd hθ hD Z N).symm).trans
    (Z.isGraphTQFT.1.map_congr _ _ h₁)

end FieldTheoryResults.Orbifold.Gauge

end
