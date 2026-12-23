import Canon.Bridge.Proofs.InfinityCat.SectionKan.FreeModules
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FreeModuleArrows
import Canon.Lemmas.InfinityCat.LeftModuleColimit
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Free arrows of left modules

Every object of the underlying infinity-category of a left tensored one has a universal arrow to
a module over a given algebra, and that arrow is free: the free family over the stage gives both
the object over `[1]` and the edges that exhibit the underlying object of the free module as the
tensor product with the algebra (Lurie, *Higher algebra*, Proposition 4.2.4.2 and Corollary
4.2.4.8).

## Main results

* `InfinityCat.SectionKan.isFreeArrow_of_stage`
* `InfinityCat.SectionKan.exists_free_arrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.SectionKan

open LastVertexStage

/-- The component of the cylinder of a natural transformation is its component. -/
theorem component_nerveHomotopyMap {C : Type u} {D : Type u} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (θ : F ⟶ G) (c : C) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm c)) (𝟙 Δ[1]) ≫
      HigherCat.nerveHomotopyMap θ) = (nerve.edgeMk (θ.app c)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (HigherCat.natTransCylinder θ).map (X := ((0 : Fin 2), c)) (Y := ((1 : Fin 2), c))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 c) = 𝟙 _ ≫ θ.app c ≫ 𝟙 _
  simp [HigherCat.natTransCylinder]

/-- Edges with the simplices of a triangle compose in the homotopy category. -/
theorem homMk_comp_of_compStruct {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌} {f : Edge a b}
    {g : Edge b c} {h : Edge a c} (s : Edge.CompStruct f g h) {f' : Edge a' b'} {g' : Edge b' c'}
    {h' : Edge a' c'} (hf : f'.edge = f.edge) (hg : g'.edge = g.edge) (hh : h'.edge = h.edge) :
    HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk g'.toTruncated =
      HomotopyCategory.homMk h'.toTruncated := by
  obtain rfl : a = a' := by rw [← f.src_eq, ← f'.src_eq, hf]
  obtain rfl : b = b' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  obtain rfl : c = c' := by rw [← g.tgt_eq, ← g'.tgt_eq, hg]
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hh
  exact HomotopyCategory.homMk_comp_homMk s.toTruncated

/-- A triangle of a nerve with a degenerate second edge has equal first and long edges. -/
theorem edge_eq_of_compStruct_degenerate {D : Type u} [Category.{0} D] {a b c : (nerve D) _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c} (s : Edge.CompStruct f g h)
    (hg : g.edge = (nerve D).σ 0 b) : h.edge = f.edge := by
  obtain rfl : b = c :=
    ((Edge.id b).tgt_eq.symm.trans (congrArg ((nerve D).δ 0) hg).symm).trans g.tgt_eq
  obtain rfl : g = Edge.id b := Edge.ext hg
  exact congrArg Edge.edge (nerve.homEquiv.injective
    ((nerve.homEquiv_comp s).symm.trans
      ((congrArg (nerve.homEquiv f ≫ ·) (nerve.homEquiv_id b)).trans (Category.comp_id _))))

variable {A M T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **Freeness from the stage.**  If the restriction to the end of a family over the stage is the
member `y` of a family of modules and its edges out of the object over `[1]` at time `0` are
coCartesian, then an arrow to the value at the point followed by the edge to time `1` is free. -/
theorem isFreeArrow_of_stage (hr : IsLeftTensored p r) (α : NDelta.{u} 1 ⟶ A) (hα : α ≫ p = 𝟙 _)
    (L : nerve Cyl.{u} ⟶ M) (hL : L ≫ r = nerveMap (Stage.proj _ _) ≫ α)
    (v : NDelta.{u} 1 ⊗ T ⟶ M) (y : T _⦋0⦌)
    (hv : lift (𝟙 _) (SSet.const y) ≫ v = nerveMap (Stage.top _ _) ≫ L)
    (hπ : IsCoCartesianEdge (r ≫ p) (L.app _ (nerve.edgeMk
      (incl.{u}.map (toPoint.app (atBot (op (DeltaN.addMarked.obj DeltaN.point)))))).edge))
    (hc : IsCoCartesianEdge (r ≫ p) (L.app _ (nerve.edgeMk
      (counit.{u}.app ((Stage.top _ _).obj (op DeltaN.point)))).edge))
    {x x₀ : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (i : Edge x x₀) (hi : IsInvertibleEdge i)
    (u₀ : Edge x₀.1 (v.app _ (atOrdinal T 0 y)))
    (hu₀ : u₀.edge = L.app _ (nerve.edgeMk
      ((Stage.toTop _ _).app (incl.{u}.obj point))).edge)
    (e : Edge x.1 (v.app _ (atOrdinal T 0 y)))
    (he : HomotopyCategory.homMk (i.map (tensoredUnderlying p r).ι).toTruncated ≫
      HomotopyCategory.homMk u₀.toTruncated = HomotopyCategory.homMk e.toTruncated) :
    IsFreeArrow p r v y e := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have hπf : InnerFibration π := hr.isCoCartesianFibration.1
  have := hr.isCoCartesianFibration.quasicategory_nDelta
  let P₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have : InnerFibration π := hπf
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π P₀
  let b₁ : Bot.{u} := atBot (op (DeltaN.addMarked.obj DeltaN.point))
  let E : incl.obj b₁ ⟶ _ := (Stage.toTop _ _).app (incl.obj b₁)
  let P : incl.obj b₁ ⟶ incl.obj point := incl.map (toPoint.app b₁)
  let E₀ : incl.obj point ⟶ _ := (Stage.toTop _ _).app (incl.obj point)
  let gl : b₁.obj.obj ⟶ (op DeltaN.point.{u}) := (Stage.proj _ _).map P
  let gf : b₁.obj.obj ⟶ (op DeltaN.point.{u}) := (DeltaN.skipMarked.app DeltaN.point).op
  let Top : (DeltaN.{u} 1)ᵒᵖ ⥤ Cyl.{u} := Stage.top _ _
  let top : NDelta.{u} 1 ⟶ nerve Cyl.{u} := nerveMap Top
  -- the values of the member along an edge
  have hval : ∀ f : (NDelta.{u} 1) _⦋1⦌,
      v.app _ (f, T.σ 0 y) = L.app _ (top.app _ f) := fun f => by
    rw [← const_app_one y f]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hv _) f
  have hvert : ∀ X : (NDelta.{u} 1) _⦋0⦌, v.app _ (X, y) = L.app _ (top.app _ X) := fun X => by
    rw [show ((X, y) : (NDelta.{u} 1 ⊗ T) _⦋0⦌) = (X, (SSet.const y : _ ⟶ T).app _ X) from
      Prod.ext rfl (const_app_vertex y X).symm]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hv _) X
  have hlast : top.app _ (NDelta.lastVertexEdge.{u} 1).edge =
      (nerve.edgeMk (Top.map gl)).edge := by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg (fun h => (nerve.edgeMk
      (Top.map h)).edge) (Quiver.Hom.unop_inj (funext fun _ =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl)))))
  have hfirst : top.app _ (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge =
      (nerve.edgeMk (Top.map gf)).edge := by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg (fun h => (nerve.edgeMk
      (Top.map h)).edge) (Quiver.Hom.unop_inj (funext fun _ =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))))
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hv₁ : v.app _ (atOrdinal T 1 y) = L.app (op ⦋0⦌) (nerveEquiv.symm
      (Top.obj b₁.obj.obj)) :=
    (hvert _).trans (congrArg (L.app _) (ComposableArrows.ext₀ rfl))
  have hv₀ : v.app _ (atOrdinal T 0 y) = L.app (op ⦋0⦌) (nerveEquiv.symm
      (Top.obj (op DeltaN.point))) :=
    (hvert _).trans (congrArg (L.app _) (ComposableArrows.ext₀ rfl))
  let W : M _⦋0⦌ := L.app (op ⦋0⦌) (nerveEquiv.symm (incl.obj b₁))
  have hx₀ : x₀.1 = L.app (op ⦋0⦌) (nerveEquiv.symm (incl.obj point)) := by
    refine u₀.src_eq.symm.trans ((congrArg (M.δ 1) hu₀).trans ?_)
    exact ((nerve.edgeMk E₀).map L).src_eq
  let ε : Edge W (v.app _ (atOrdinal T 1 y)) := Edge.mk ((nerve.edgeMk E).map L).edge
    ((nerve.edgeMk E).map L).src_eq (((nerve.edgeMk E).map L).tgt_eq.trans hv₁.symm)
  let π₁ : Edge W x₀.1 := Edge.mk ((nerve.edgeMk P).map L).edge
    ((nerve.edgeMk P).map L).src_eq (((nerve.edgeMk P).map L).tgt_eq.trans hx₀.symm)
  let counit₀ : incl.obj b₁ ⟶ Top.obj (op DeltaN.point) :=
    counit.app (Top.obj (op DeltaN.point))
  let c : Edge W (v.app _ (atOrdinal T 0 y)) := Edge.mk ((nerve.edgeMk counit₀).map L).edge
    ((nerve.edgeMk counit₀).map L).src_eq
    (((nerve.edgeMk counit₀).map L).tgt_eq.trans hv₀.symm)
  let d : Edge W (v.app _ (atOrdinal T 0 y)) := Edge.mk
    ((nerve.edgeMk (E ≫ Top.map gl)).map L).edge
    ((nerve.edgeMk (E ≫ Top.map gl)).map L).src_eq
    (((nerve.edgeMk (E ≫ Top.map gl)).map L).tgt_eq.trans hv₀.symm)
  obtain ⟨s₁⟩ := (nerve.nonempty_compStruct_iff E (Top.map gl) _).2 rfl
  obtain ⟨s₂⟩ := (nerve.nonempty_compStruct_iff P E₀ (E ≫ Top.map gl)).2
    ((Stage.toTop _ _).naturality P)
  obtain ⟨s₃⟩ := (nerve.nonempty_compStruct_iff E (Top.map gf) counit₀).2
    (Stage.hom_ext (Category.id_comp _))
  have hl : HomotopyCategory.homMk ε.toTruncated ≫
      HomotopyCategory.homMk (lastValue v y).toTruncated = HomotopyCategory.homMk d.toTruncated :=
    homMk_comp_of_compStruct (s₁.map L) rfl ((hval _).trans (congrArg (L.app _) hlast)) rfl
  have hd : HomotopyCategory.homMk π₁.toTruncated ≫ HomotopyCategory.homMk u₀.toTruncated =
      HomotopyCategory.homMk d.toTruncated :=
    homMk_comp_of_compStruct (s₂.map L) rfl hu₀ rfl
  have hf : HomotopyCategory.homMk ε.toTruncated ≫
      HomotopyCategory.homMk (firstValue v y).toTruncated = HomotopyCategory.homMk c.toTruncated :=
    homMk_comp_of_compStruct (s₃.map L) rfl ((hval _).trans (congrArg (L.app _) hfirst)) rfl
  -- the object over `[1]` projects to the source of the arrow
  obtain ⟨I⟩ := hi.nonempty_invStruct
  let j : Edge x₀.1 x.1 := I.inv.map (tensoredUnderlying p r).ι
  obtain ⟨π₂, hπ₂⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk π₁.toTruncated ≫ HomotopyCategory.homMk j.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff π₁ j π₂).2 hπ₂.symm
  have hji : HomotopyCategory.homMk j.toTruncated ≫
      HomotopyCategory.homMk (i.map (tensoredUnderlying p r).ι).toTruncated = 𝟙 _ :=
    (HomotopyCategory.homMk_comp_homMk
      (I.invHomId.map (tensoredUnderlying p r).ι).toTruncated).trans
      ((congrArg (fun t => HomotopyCategory.homMk (Edge.toTruncated t)) (Edge.map_id _ _)).trans
        (HomotopyCategory.homMk_id _))
  have hproj : ∀ {a b : Cyl.{u}} (f : a ⟶ b), π.app _ (L.app _ (nerve.edgeMk f).edge) =
      (nerve.edgeMk ((Stage.proj _ _).map f)).edge := fun f => by
    refine (congrArg (fun z => p.app _ z) (ConcreteCategory.congr_hom (NatTrans.congr_app hL _)
      (nerve.edgeMk f).edge)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hα _) _).trans ?_
    exact nerveMap_app_mk₁ _ _
  have hj : π.app _ j.edge = (nerve (DeltaN.{u} 1)ᵒᵖ).σ 0 (π.app _ x₀.1) := by
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibre_ι_comp π P₀) (op ⦋1⦌)) I.inv.edge
    have h₀ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibre_ι_comp π P₀) (op ⦋0⦌)) x₀
    refine h₁.trans ?_
    rw [show π.app _ x₀.1 = _ from h₀]
    exact (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (NDelta.{u} 1).map φ.op P₀) (Subsingleton.elim _ _)).trans
      (congrArg ((NDelta.{u} 1).σ 0) (const_app_vertex P₀ x₀).symm)
  refine ⟨W, ε, π₂, c, ?_, ?_, ?_, hc, ?_, hf⟩
  · refine isInvertibleEdge_of_edge_eq
      (f := ((nerve.edgeMk (𝟙 b₁.obj.obj)).map α)) ?_
      ((isInvertibleEdge_edgeMk_of_isIso (f := 𝟙 b₁.obj.obj)).map α)
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hL _)
      (nerve.edgeMk E).edge).trans (congrArg (α.app _) (nerveMap_app_mk₁ _ _))).symm
  · have hjc : IsCoCartesianEdge π j.edge :=
      isCoCartesianEdge_of_isInvertibleEdge hπf j ((isInvertibleEdge_iff_edge _).1
        (IsInvertibleEdge.map (show IsInvertibleEdge I.inv from
          ⟨i, i, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩) _))
    have := IsCoCartesianEdge.long_of_triangle hπf s.simplex (p := π)
      (by rw [s.d₂]; exact hπ) (by rw [s.d₀]; exact hjc)
    rwa [s.d₁] at this
  · refine (edge_eq_of_compStruct_degenerate (s.map π) hj).trans ((hproj P).trans ?_)
    exact congrArg (fun h => (nerve.edgeMk h).edge) (Quiver.Hom.unop_inj (funext fun _ =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl))))
  · exact hl.trans (Eq.symm ((congrArg₂ (· ≫ ·) hπ₂ he.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (HomotopyCategory.homMk π₁.toTruncated ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ HomotopyCategory.homMk u₀.toTruncated) hji).trans
          (Category.id_comp _)))).trans hd))))

/-- **Free arrows of modules.**  Every object has a universal arrow to a module over the algebra,
and it is free. -/
theorem exists_free_arrow (hr : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌)
    (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    ∃ (y : leftModulesOver p r a _⦋0⦌) (e : Edge x ((leftModulesForget p r a).app _ y))
      (e' : Edge x.1 ((MonoidalClosed.uncurry (leftModulesOverIncl p r a)).app _
        (atOrdinal _ 0 y))),
      e'.edge = e.edge.1 ∧ IsUniversalArrow (leftModulesForget p r a) e ∧
        IsFreeArrow p r (MonoidalClosed.uncurry (leftModulesOverIncl p r a)) y e' := by
  have := hr.innerFibration
  let α : NDelta.{u} 1 ⟶ A := (homVertexEquiv (NDelta.{u} 1) A).symm a.1
  let P₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have hαalg : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p α := (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  have hαp : α ≫ p = 𝟙 _ := hαalg.1
  let C : SSet.{u} := fibre r (α.app _ P₀)
  have : Quasicategory C := quasicategory_fibre r _
  let Mod : ((ihom (NDelta.{u} 1)).obj M).Subcomplex := fullSections r α (moduleCondition p r)
  have hMod : Quasicategory (Mod : SSet.{u}) := quasicategory_fullSections r _ _
  have : Quasicategory (leftModulesOver p r a : SSet.{u}) := quasicategory_leftModulesOver r a
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
  obtain ⟨L, Lsec, ρ, hL, hLsec, hρ, hρL, hinit, hk, hbot, hcounit⟩ :=
    exists_free_sections hr α hαalg
  let top : NDelta.{u} 1 ⟶ nerve Cyl.{u} := nerveMap (Stage.top _ _)
  let k : (nerve Cyl.{u}) _⦋0⦌ := nerveEquiv.symm (incl.obj point)
  let St : ((ihom (nerve Cyl.{u})).obj M).Subcomplex :=
    fullSections r (nerveMap (Stage.proj _ _) ≫ α) (freeStageCondition p r)
  have : Quasicategory (St : SSet.{u}) := quasicategory_fullSections r _ _
  obtain ⟨j, rr, S, hj, hrr, hrj, hS₀, hS₁, hSj, hrS, hS⟩ :=
    exists_stageReflection r α (moduleCondition p r) (freeStageCondition p r) (fun _ hs _ => hs)
      (fun s hs _ e he => by
        erw [homVertexEquiv_symm_pre_app, homVertexEquiv_symm_pre_app]
        exact hs e he)
  obtain ⟨ε, ε₀, ε₁, Lε₀, Lε₁, hερ, hLε⟩ := exists_counit_of_section ρ Lsec hρL hinit
  obtain ⟨adj, hadj⟩ := KanExtensions.exists_adjunction_of_section (A := ⟨C, inferInstance⟩)
    (B := ⟨_, hMod⟩) ρ Lsec j rr ε S hρL hrj ε₀ ε₁ hS₀ hS₁
    (by rw [hερ, ι₀_fst_assoc]) (by rw [hερ, ι₁_fst_assoc]) Lε₀ Lε₁
    (KanExtensions.cylinderHom_eq_id_of_eq hερ _ _) hLε hSj hrS
    (ObjectProperty.homMk (Lsec ≫ j)) (ObjectProperty.homMk (rr ≫ ρ)) rfl rfl
  obtain ⟨iso, hisoι, hiso⟩ := exists_iso_leftModulesOver r a
  obtain ⟨j₀, hj₀, hj₀e⟩ := hr.exists_isEquivalence_fibre
    (show p.app _ (α.app _ P₀) = P₀ from congrArg (fun φ => φ.app _ P₀) hαp)
  have hforget : iso.hom ≫ leftModulesForget p r a = (rr ≫ ρ) ≫ j₀ := by
    refine (cancel_mono (tensoredUnderlying p r).ι).1 (hiso.trans ?_)
    erw [Category.assoc, Category.assoc, hj₀, hρ, reassoc_of% hrr, pre_evalVertex]
    rfl
  obtain ⟨-, -, k₀, -, hk₀⟩ := id hj₀e
  obtain ⟨η, η₀, η₁, hη⟩ := hk₀.symm
  let x' : C _⦋0⦌ := k₀.app _ x
  let i : Edge x (j₀.app _ x') := MapEdge.component η η₀ η₁ x
  have hi : IsInvertibleEdge i := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hη x)
  obtain ⟨u₁, hu₁, huniv⟩ := adj.isUnitTransformation.2.2 x'
  let m : (Mod : SSet.{u}) _⦋0⦌ := j.app _ (Lsec.app _ x')
  let y : leftModulesOver p r a _⦋0⦌ := iso.hom.app _ m
  have hfy : ((rr ≫ ρ) ≫ j₀).app _ m = (leftModulesForget p r a).app _ y :=
    (congrArg (fun φ => φ.app _ m) hforget).symm
  let u₂ : Edge (j₀.app _ x') ((leftModulesForget p r a).app _ y) :=
    Edge.mk (j₀.app _ u₁.edge) (u₁.map j₀).src_eq ((u₁.map j₀).tgt_eq.trans hfy)
  have hu₂ : IsUniversalArrow (leftModulesForget p r a) u₂ :=
    IsUniversalArrow.of_isos (D := (Mod : SSet.{u})) (G := (rr ≫ ρ) ≫ j₀) iso (Iso.refl _)
      (hforget.trans (Category.comp_id _).symm)
      (e := u₁.map j₀) (IsUniversalArrow.map_of_isEquivalence (D := (Mod : SSet.{u})) huniv hj₀e) u₂
      rfl
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    ((HomotopyCategory.homMk (V := (truncation 2).obj (tensoredUnderlying p r : SSet.{u}))
      i.toTruncated) ≫ HomotopyCategory.homMk u₂.toTruncated)
  obtain ⟨se⟩ := (TwoCells.nonempty_compStruct_iff i u₂ e).2 he.symm
  let v : NDelta.{u} 1 ⊗ leftModulesOver p r a ⟶ M :=
    MonoidalClosed.uncurry (leftModulesOverIncl p r a)
  have hfv : ((leftModulesForget p r a).app _ y).1 = v.app _ (atOrdinal _ 0 y) := by
    have h : leftModulesForget p r a ≫ (tensoredUnderlying p r).ι =
        lift (SSet.const P₀) (𝟙 _) ≫ v := by
      rw [← comp_evalVertex]
      rfl
    refine (congrArg (fun φ => φ.app _ y) h).trans (congrArg (v.app _) (Prod.ext ?_ rfl))
    exact const_app_vertex P₀ y
  let Lx : nerve Cyl.{u} ⟶ M := lift (𝟙 _) (SSet.const x') ≫ L
  have hLx : (homVertexEquiv (nerve Cyl.{u}) M).symm (St.ι.app _ (Lsec.app _ x')) = Lx :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Lsec ≫ St.ι) x').trans
      (congrArg (lift (𝟙 _) (SSet.const x') ≫ ·) hLsec)
  have hv : lift (𝟙 _) (SSet.const y) ≫ v = top ≫ Lx := by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← hLx]
    refine Eq.trans ?_ (homVertexEquiv_symm_pre_app _ _)
    refine congrArg (homVertexEquiv (NDelta.{u} 1) M).symm ?_
    exact (congrArg (fun φ => φ.app _ m) hisoι).trans
      (congrArg (fun φ => φ.app _ (Lsec.app _ x')) hj)
  have hedge : ∀ f : (nerve Cyl.{u}) _⦋1⦌, Lx.app _ f = L.app _ (f, C.σ 0 x') := fun f =>
    congrArg (fun z => L.app _ (f, z)) (const_app_one x' f)
  have hu₀ : (u₂.map (tensoredUnderlying p r).ι).edge = Lx.app _ (nerve.edgeMk
      ((Stage.toTop _ _).app (incl.{u}.obj point))).edge := by
    change ((tensoredUnderlying p r).ι).app _ (j₀.app _ u₁.edge) = _
    refine (congrArg (fun φ => φ.app _ u₁.edge) hj₀).trans ?_
    rw [hu₁, hadj, ← SSet.yonedaEquiv_comp, ← component_nerveHomotopyMap (Stage.toTop _ _),
      ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    simp only [Category.assoc]
    erw [hρ]
    rw [lift_whiskerRight_assoc, const_comp]
    refine (congrArg (lift _ _ ≫ ·) ((((Category.assoc S St.ι _).symm.trans
      (comp_evalVertex (S ≫ St.ι) k))).trans
        (congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) hS))).trans ?_
    rw [show Lx = lift (𝟙 _) (SSet.const x') ≫ L from rfl, ← hLsec,
      MonoidalClosed.uncurry_natural_left]
    simp only [comp_lift_assoc, comp_const, lift_fst, lift_snd_assoc,
      Category.id_comp, Category.comp_id, lift_whiskerLeft_assoc, const_comp]
    rfl
  let e' : Edge x.1 (v.app _ (atOrdinal _ 0 y)) := Edge.mk e.edge.1
    (e.map (tensoredUnderlying p r).ι).src_eq
    ((e.map (tensoredUnderlying p r).ι).tgt_eq.trans hfv)
  let u₀ : Edge (j₀.app _ x').1 (v.app _ (atOrdinal _ 0 y)) :=
    Edge.mk (u₂.map (tensoredUnderlying p r).ι).edge
      (u₂.map (tensoredUnderlying p r).ι).src_eq
      ((u₂.map (tensoredUnderlying p r).ι).tgt_eq.trans hfv)
  refine ⟨y, e, e', rfl, hu₂.comp_left hi he.symm, ?_⟩
  have hαi : ∀ f, NDelta.IsInertEdge f → IsCoCartesianEdge p (α.app _ f) := fun f hf =>
    hαalg.2 f (isCoCartesianEdge_id _) hf
  refine isFreeArrow_of_stage hr α hαp Lx ?_ v y hv ?_ ?_ i hi u₀ hu₀ e'
    (homMk_comp_of_compStruct (se.map (tensoredUnderlying p r).ι) rfl rfl rfl)
  · rw [Category.assoc, hL, lift_fst_assoc, Category.id_comp]
  · rw [hedge]
    have h := hbot
      (nerve.edgeMk (toPoint.app (atBot (op (DeltaN.addMarked.obj DeltaN.point))))).edge x' (hαi _ (cast (congrArg NDelta.IsInertEdge ?_)
        (isLastVertexEdge_lastVertexEdge.{u} 1).1))
    · exact cast (congrArg (fun z => IsCoCartesianEdge (r ≫ p) (L.app _ (z, C.σ 0 x')))
        (nerveMap_app_mk₁ incl _)) h
    · refine Eq.trans ?_ (nerveMap_app_mk₁ base _).symm
      exact congrArg (fun h => (nerve.edgeMk h).edge) (Quiver.Hom.unop_inj (funext fun _ =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl))))
  · rw [hedge]
    exact hcounit _ x'

end InfinityCat.SectionKan
