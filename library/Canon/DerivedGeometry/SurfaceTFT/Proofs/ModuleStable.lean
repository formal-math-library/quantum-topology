import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ClosedPushPull
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.DerivedGeometry.SurfaceTFT.Proofs.ActedStable
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily

/-!
# Modules over a stable algebra of presentable infinity-categories are stable

A module over a commutative algebra in presentable infinity-categories is a functor on the maps
out of `⟨1⟩`.  The fold of `⟨2⟩` is an action on the category of the module that preserves
colimits in each variable, and the inclusion of `⟨1⟩` shows that the unit acts as the identity.
So if the category of the algebra is stable, so is that of the module.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.moduleDiagram`: a module as a map on the nerve of maps out of `⟨1⟩`.
* `FieldTheoryResults.SurfaceTFT.isStableCategory_moduleCategory`
* `FieldTheoryResults.SurfaceTFT.isStableCategory_moduleCategory_of_classifying`: the case of an algebra
  classifying the quasi-coherent sheaves on a prestack.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  (m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌)

/-- The pointed set below a module is `⟨1⟩`. -/
theorem chain_module : m.1.1.chain = SSet.const (NFin.pt 1) :=
  SSet.yonedaEquiv.injective (((vertex_mem_fibre_iff
      (commutativeModulesOver.proj proj.{w, u} A) _ _).1
    m.2).trans (SSet.yonedaEquiv_const (NFin.pt 1)).symm)

/-- The algebra below a module over `A` is `A`. -/
theorem algebra_module : m.1.1.algebra = SSet.const A :=
  SSet.yonedaEquiv.injective (((vertex_mem_fibre_iff
      (commutativeModules.toAlgebras proj.{w, u}) _ _).1
    m.1.2).trans (SSet.yonedaEquiv_const A).symm)

/-- The maps out of `⟨1⟩` as points of the index of a module. -/
def markedPairs : nerve MarkedPointed.{u + 1} ⟶
    (matchedPairs m.1.1.chain semiInertArrows.source : SSet.{u + 1}) :=
  Subcomplex.lift
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (nerveMap MarkedPointed.toArrows)) (by
      rintro d _ ⟨y, rfl⟩
      exact MarkedPointed.mem_matchedPairs_congr (chain_module m).symm
        (MarkedPointed.mem_matchedPairs_toArrows _ y))

/-- A module as a map on the nerve of the maps out of `⟨1⟩`. -/
def moduleDiagram : nerve MarkedPointed.{u + 1} ⟶ PrLTensor.{w, u} :=
  markedPairs m ≫ m.1.1.map

/-- The diagram of a module lies over the targets. -/
theorem moduleDiagram_proj : moduleDiagram m ≫ proj.{w, u} = MarkedPointed.target := by
  rw [moduleDiagram, Category.assoc, m.1.1.map_proj]
  rfl

/-- The vertex of a marked pointed set. -/
abbrev markedVertex (g : MarkedPointed.{u + 1}) : PrLTensor.{w, u} _⦋0⦌ :=
  (moduleDiagram m).app _ (nerveEquiv.symm g)

/-- The infinity-category at a marked pointed set. -/
abbrev markedValue (g : MarkedPointed.{u + 1}) : SSet.{u} :=
  (CatInfty.obj (toCatInfty.app _ (markedVertex m g))).obj

/-- The edge of a map of marked pointed sets. -/
abbrev markedEdge {g g' : MarkedPointed.{u + 1}} (f : g ⟶ g') :
    Edge (markedVertex m g) (markedVertex m g') :=
  (nerve.edgeMk f).map (moduleDiagram m)

/-- The functor of a map of marked pointed sets. -/
abbrev markedFunctor {g g' : MarkedPointed.{u + 1}} (f : g ⟶ g') :
    markedValue m g ⟶ markedValue m g' :=
  (CatInfty.functor ((markedEdge m f).map toCatInfty)).hom

/-- The functors compose up to natural equivalence. -/
theorem areNaturallyEquivalent_markedFunctor_comp {g g' g'' : MarkedPointed.{u + 1}}
    (f : g ⟶ g') (f' : g' ⟶ g'') :
    AreNaturallyEquivalent (markedFunctor m (f ≫ f')) (markedFunctor m f ≫ markedFunctor m f') :=
  CatTransfer.areNaturallyEquivalent_functor_compStruct
    ((((nerve.nonempty_compStruct_iff f f' (f ≫ f')).2 rfl).some.map (moduleDiagram m)).map
      toCatInfty)

/-- The functor of an identity is the identity. -/
theorem markedFunctor_id (g : MarkedPointed.{u + 1}) :
    markedFunctor m (𝟙 g) = 𝟙 (markedValue m g) := by
  have e : (markedEdge m (𝟙 g)).map toCatInfty = Edge.id _ := Edge.ext (by
    change toCatInfty.app _ ((moduleDiagram m).app _ (nerve.edgeMk (𝟙 g)).edge) = _
    rw [show (nerve.edgeMk (𝟙 g)).edge = (nerve MarkedPointed.{u + 1}).σ 0 (nerveEquiv.symm g)
      from ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm]
    exact (congrArg _ (σ_naturality_apply (moduleDiagram m) 0 _)).trans
      (σ_naturality_apply toCatInfty 0 _))
  change (CatInfty.functor ((markedEdge m (𝟙 g)).map toCatInfty)).hom = _
  rw [e]
  exact CatTransfer.functor_edgeId _

/-- The family at a marked pointed set has its number of points. -/
theorem card_markedVertex (g : MarkedPointed.{u + 1}) :
    (vertexFamily (markedVertex m g)).1 = g.right.card :=
  congrArg (fun φ : nerve MarkedPointed.{u + 1} ⟶ NFin.{u + 1} =>
    (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm g))).card) (moduleDiagram_proj m)

/-- At a null map the diagram of a module has the value of its algebra. -/
theorem markedVertex_of_isNull (g : MarkedPointed.{u + 1}) (hg : FinPtd.IsNull g.hom) :
    markedVertex m g = (algebraSection proj.{w, u} A).app (op ⦋0⦌) (nerveEquiv.symm g.right) := by
  refine (m.1.1.map_null _ _ ?_).trans ?_
  · intro i
    fin_cases i
    exact hg
  · rw [algebra_module m]
    rfl

/-- **A module over an algebra of presentable infinity-categories whose category is stable has a
stable category.** -/
theorem isStableCategory_moduleCategory
    (hA : IsStableCategory (moduleCategory A (regularModule proj.{w, u} A))) :
    IsStableCategory (moduleCategory A m) := by
  let one : MarkedPointed.{u + 1} := Under.mk (𝟙 (FinPtd.of 1))
  let two : MarkedPointed.{u + 1} := Under.mk (Y := FinPtd.of.{u + 1} 2) fun _ => some (0 : Fin 2)
  let n₀ : MarkedPointed.{u + 1} := Under.mk (Y := FinPtd.of.{u + 1} 0) fun _ => none
  let n₁ : MarkedPointed.{u + 1} := Under.mk (Y := FinPtd.of.{u + 1} 1) fun _ => none
  have hext : ∀ {f f' : FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1},
      f (0 : Fin 1) = f' (0 : Fin 1) → f = f' := fun {f f'} h => funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  let r₀ : two ⟶ one := Under.homMk (FinPtd.rho.{u + 1} 2 0) (hext rfl)
  let r₁ : two ⟶ n₁ := Under.homMk (FinPtd.rho.{u + 1} 2 1) (hext rfl)
  let μ : two ⟶ one := Under.homMk (FinPtd.fold.{u + 1} 2) (hext rfl)
  let ι : one ⟶ two := Under.homMk two.hom (Category.id_comp _)
  let k : one ⟶ n₀ := Under.homMk n₀.hom (Category.id_comp _)
  let e : n₀ ⟶ n₁ := Under.homMk (FinPtd.fold.{u + 1} 0) (hext rfl)
  have hι₀ : ι ≫ r₀ = 𝟙 one := Under.UnderMorphism.ext (hext rfl)
  have hιμ : ι ≫ μ = 𝟙 one := Under.UnderMorphism.ext (hext rfl)
  have hι₁ : ι ≫ r₁ = k ≫ e := Under.UnderMorphism.ext (hext rfl)
  -- the categories of the algebra and of the module
  have hone : moduleCategory A m = markedValue m one := by
    refine congrArg (fun v => (CatInfty.obj (toCatInfty.app _ v)).obj)
      (congrArg (m.1.1.map.app _) (Subtype.ext (Prod.ext ?_ ?_)))
    · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    · refine Eq.trans (congrArg (semiInertArrows.diagonal.app _)
        (congrArg SSet.yonedaEquiv (chain_module m))) ?_
      refine ComposableArrows.ext₀ ?_
      rfl
  have hn₁ : moduleCategory A (regularModule proj.{w, u} A) = markedValue m n₁ := by
    refine congrArg (fun v => (CatInfty.obj (toCatInfty.app _ v)).obj)
      (Eq.trans ?_ (markedVertex_of_isNull m n₁ fun _ => rfl).symm)
    refine congrArg ((algebraSection proj.{w, u} A).app _) ?_
    exact ComposableArrows.ext₀ rfl
  rw [hn₁] at hA
  rw [hone]
  have : Quasicategory (markedValue m one) := (CatInfty.obj _).property
  have : Quasicategory (markedValue m n₁) := (CatInfty.obj _).property
  -- the family at the inclusion of `⟨1⟩` in `⟨2⟩`
  have hc : (vertexFamily (markedVertex m two)).1 = 2 := card_markedVertex m two
  let X := (PresentableFamily.toCatFamily (vertexFamily (markedVertex m two))).member
  have hr : ∀ {g : MarkedPointed.{u + 1}} (r : two ⟶ g) (i : Fin 2),
      MarkedPointed.target.app _ (nerve.edgeMk r).edge = (NFin.rho.{u + 1} 2 i).edge →
        ∃ E : X (Fin.cast hc.symm i) ⟶ markedValue m g, InfinityCat.IsEquivalence E ∧
          AreNaturallyEquivalent (markedFunctor m r)
            (piSSetProj (X := X) (Fin.cast hc.symm i) ≫ E) := fun {g} r i hi => by
    refine exists_isEquivalence_of_rho (markedEdge m r) ?_ i
      ((ConcreteCategory.congr_hom (congr_app (moduleDiagram_proj m) _) _).trans hi) _ rfl
    refine m.1.1.map_inert (stdSimplex.obj₀Equiv.symm 0)
      ((markedPairs m).app _ (nerve.edgeMk r).edge)
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
    exact (show NFin.IsInertEdge (MarkedPointed.target.app _ (nerve.edgeMk r).edge) from
      hi ▸ NFin.isInertEdge_rho 2 i)
  obtain ⟨E₀, hE₀, h₀⟩ := hr r₀ 0 (ComposableArrows.ext₁ rfl rfl (by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨E₁, hE₁, h₁⟩ := hr r₁ 1 (ComposableArrows.ext₁ rfl rfl (by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
  -- the action
  have hfold : PreservesColimitsSeparately.{w} (X := X) (markedFunctor m μ) :=
    preservesColimitsSeparately_of_fold (markedEdge m μ)
      ((ConcreteCategory.congr_hom (congr_app (moduleDiagram_proj m) _) _).trans
        (ComposableArrows.ext₁ rfl rfl (by
          change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
          exact ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  obtain ⟨j, j₀, j₁, hP⟩ := exists_pairing_preservesColimitsInEachVariable hc X _ hfold
  obtain ⟨q₀, -, G₀, a₀, b₀⟩ := id hE₀
  obtain ⟨q₁, -, G₁, a₁, b₁⟩ := id hE₁
  have hG₀ : InfinityCat.IsEquivalence G₀ := ⟨inferInstance, q₀, E₀, b₀.symm, a₀.symm⟩
  have hG₁ : InfinityCat.IsEquivalence G₁ := ⟨inferInstance, q₁, E₁, b₁.symm, a₁.symm⟩
  have hT : InfinityCat.IsPresentable.{w} (markedValue m one) := hE₀.isPresentable_iff.1
    ((vertexFamily (markedVertex m two)).2 (Fin.cast hc.symm 0)).isPresentable
  have hA' : InfinityCat.IsPresentable.{w} (markedValue m n₁) := hE₁.isPresentable_iff.1
    ((vertexFamily (markedVertex m two)).2 (Fin.cast hc.symm 1)).isPresentable
  let P := (G₀ ⊗ₘ G₁) ≫ j ≫ markedFunctor m μ
  have hP' : PreservesColimitsInEachVariable.{w} P := by
    simp only [P]
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    exact (hP.whiskerLeft_comp hG₁.preservesSmallColimits).whiskerRight_comp
      hG₀.preservesSmallColimits
  -- the unit
  let v : (markedValue m n₀) _⦋0⦌ := fun i =>
    (Fin.cast ((card_markedVertex m n₀).trans rfl) i).elim0
  have hk : markedFunctor m k = SSet.const v := by
    ext d x
    exact funext fun i => (Fin.cast ((card_markedVertex m n₀).trans rfl) i).elim0
  let s : (markedValue m n₁) _⦋0⦌ := (markedFunctor m e).app _ v
  have c₀ : AreNaturallyEquivalent (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 0))
      G₀ := by
    have x₁ := (h₀.symm.comp_right G₀).comp_left (markedFunctor m ι)
    have x₂ := ((areNaturallyEquivalent_markedFunctor_comp m ι r₀).symm).comp_right G₀
    rw [hι₀, markedFunctor_id, Category.id_comp] at x₂
    have x₃ := a₀.comp_left (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 0))
    simp only [Category.assoc, Category.comp_id] at x₁ x₂ x₃ ⊢
    exact (x₃.trans x₁).trans x₂
  have c₁ : AreNaturallyEquivalent (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 1))
      (SSet.const s ≫ G₁) := by
    have x₁ := (h₁.symm.comp_right G₁).comp_left (markedFunctor m ι)
    have x₂ := ((areNaturallyEquivalent_markedFunctor_comp m ι r₁).symm.trans (hι₁ ▸
      areNaturallyEquivalent_markedFunctor_comp m k e)).comp_right G₁
    rw [hk, SSet.const_comp] at x₂
    have x₃ := a₁.comp_left (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 1))
    simp only [Category.assoc, Category.comp_id] at x₁ x₂ x₃ ⊢
    exact (x₃.trans x₁).trans x₂
  have hj : lift (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 0))
      (markedFunctor m ι ≫ piSSetProj (X := X) (Fin.cast hc.symm 1)) ≫ j = markedFunctor m ι := by
    refine piSSet_hom_ext (X := X) fun l => ?_
    obtain rfl | rfl : l = Fin.cast hc.symm 0 ∨ l = Fin.cast hc.symm 1 := by
      have h2 : l.val < 2 := lt_of_lt_of_eq l.isLt hc
      rcases (show l.val = 0 ∨ l.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · exact (Category.assoc _ j _).trans ((congrArg (_ ≫ ·) j₀).trans (lift_fst _ _))
    · exact (Category.assoc _ j _).trans ((congrArg (_ ≫ ·) j₁).trans (lift_snd _ _))
  have hs : AreNaturallyEquivalent (lift (𝟙 (markedValue m one)) (SSet.const s) ≫ P)
      (𝟙 (markedValue m one)) := by
    have x₁ : AreNaturallyEquivalent (markedFunctor m ι ≫ markedFunctor m μ)
        (lift G₀ (SSet.const s ≫ G₁) ≫ j ≫ markedFunctor m μ) :=
      (congrArg (fun z => AreNaturallyEquivalent z _) ((Category.assoc _ j _).symm.trans
        (congrArg (· ≫ markedFunctor m μ) hj))).mp
          ((c₀.prod_lift c₁).comp_right (j ≫ markedFunctor m μ))
    have x₂ := areNaturallyEquivalent_markedFunctor_comp m ι μ
    rw [hιμ, markedFunctor_id] at x₂
    simp only [P, lift_map_assoc, Category.id_comp]
    exact (x₂.trans x₁).symm
  exact isStableCategory_of_unitalAction hA (hA'.hasColimitsOfShape fun _ => inferInstance)
    (fun _ hK => hT.hasColimitsOfShape hK) hP' hs

/-- **A module over an algebra classifying the quasi-coherent sheaves on a prestack has a stable
category.** -/
theorem isStableCategory_moduleCategory_of_classifying {k : Type u} [CommRing k]
    {S : DerivedGeometry.Prestack k}
    {A₀ : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌}
    {c : catElements (algebraDiagram A₀) ⟶
      (DerivedGeometry.Prestack.QCTensor S : SSet.{u + 1})}
    (hc : IsClassifyingEquivalence (algebraDiagram A₀) (DerivedGeometry.Prestack.qcProj S) c)
    (m : (underlying (commutativeModulesOver.proj proj.{u, u + 1} A₀) : SSet.{u + 2}) _⦋0⦌) :
    IsStableCategory (moduleCategory A₀ m) := by
  obtain ⟨φ, ⟨hX, hY, G, h₁, h₂⟩, -⟩ := exists_isEquivalence_regularComparison hc
  exact isStableCategory_moduleCategory m (isStableCategory_of_isEquivalence (F := G)
    ⟨hY, hX, φ, h₂.symm, h₁.symm⟩
    (DerivedGeometry.Prestack.qc_stable_cocomplete
      (DerivedGeometry.isCoCartesianFamily_simplicialModuleFamilyProj k) S).1)

end FieldTheoryResults.SurfaceTFT

end
