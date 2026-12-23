import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WitnessPaths
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Arrows
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Composites of classes over cells

Over a cell with two segments the isomorphism of a class at the whole is, between fixed
identifications, the horizontal composite of those at the two steps; over a cell with two steps it
is their vertical composite.

## Main definitions

* `HigherFusion.pairIso`: the isomorphism of a class over a cell with one step.
* `HigherFusion.triplesChart`: the composable pairs between the rows of a cell with two steps.

## Main results

* `HigherFusion.ClassChart.exists_iso_of_composite`
* `HigherFusion.exists_comap_pairIso`: the composite along segments.
* `HigherFusion.isPairSpan_faces`
* `HigherFusion.exists_vcomp_pairIso`: the composite along steps.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink BraidedDualizability.Reading
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- A functor of two variables on the images of a morphism, with the ends renamed. -/
theorem exists_iso_of_square {P A B E : Type*} [Category P] [Category A] [Category B] [Category E]
    (F : A × B ⥤ E) {G₀ : P ⥤ A} {G₁ : P ⥤ B} {G₂ : P ⥤ E} (e : G₀.prod' G₁ ⋙ F ≅ G₂) {s t : P}
    {a a' : A} {b b' : B} {c c' : E} (ha : G₀.obj s = a) (ha' : G₀.obj t = a')
    (hb : G₁.obj s = b) (hb' : G₁.obj t = b') (hc : G₂.obj s = c) (hc' : G₂.obj t = c') :
    ∃ (i : F.obj (a, b) ≅ c) (i' : F.obj (a', b') ≅ c'), ∀ f : s ⟶ t,
      eqToHom hc.symm ≫ G₂.map f ≫ eqToHom hc' =
        i.inv ≫ F.map (Prod.mkHom (eqToHom ha.symm ≫ G₀.map f ≫ eqToHom ha')
          (eqToHom hb.symm ≫ G₁.map f ≫ eqToHom hb')) ≫ i'.hom := by
  subst ha ha' hb hb' hc hc'
  refine ⟨e.app s, e.app t, fun f => ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((Iso.inv_comp_eq (e.app s)).2 (e.hom.naturality f)).symm

section Composite

variable {D : Type} [SmallCategory D] {W R : D ⥤ SSet.{0}} {ρ : W ⟶ R} {S : D ⥤ Type}
  {μ μ' : S ⋙ discrete ⟶ W} {h : μ ≫ ρ = μ' ≫ ρ} {k k₀ k₁ k₂ : D} {w : S.obj k}
  {w₀ : S.obj k₀} {w₁ : S.obj k₁} {w₂ : S.obj k₂}

/-- The element of a restricted class is the restricted element. -/
theorem fillerClassesπ_map {u : k ⟶ k₀} (hu : S.map u w = w₀)
    {c : (fillerClasses ρ μ μ' h).obj k} (hc : (fillerClassesπ ρ μ μ' h).app k c = w) :
    (fillerClassesπ ρ μ μ' h).app k₀ ((fillerClasses ρ μ μ' h).map u c) = w₀ :=
  (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality u) c).trans
    ((congrArg (S.map u) hc :).trans hu)

/-- **Where composition is read on charts the isomorphism of the composite is the composite of
the isomorphisms**, between fixed identifications. -/
theorem ClassChart.exists_iso_of_composite {C : ClassChart ρ μ μ' h w}
    {C₀ : ClassChart ρ μ μ' h w₀} {C₁ : ClassChart ρ μ μ' h w₁} {C₂ : ClassChart ρ μ μ' h w₂}
    (u₀ : k ⟶ k₀) (u₁ : k ⟶ k₁) (u₂ : k ⟶ k₂) (e₀ : S.map u₀ w = w₀) (e₁ : S.map u₁ w = w₁)
    (e₂ : S.map u₂ w = w₂) (f₀ : C.space ⟶ C₀.space) (f₁ : C.space ⟶ C₁.space)
    (f₂ : C.space ⟶ C₂.space)
    (h₀ : C.toFillers ≫ (fillers ρ μ).map u₀ = f₀.app (op (zeroIndex 1)) ≫ C₀.toFillers)
    (h₁ : C.toFillers ≫ (fillers ρ μ).map u₁ = f₁.app (op (zeroIndex 1)) ≫ C₁.toFillers)
    (h₂ : C.toFillers ≫ (fillers ρ μ).map u₂ = f₂.app (op (zeroIndex 1)) ≫ C₂.toFillers)
    (hV : IsCompleteNFoldSegal C.space) (hV₀ : IsCompleteNFoldSegal C₀.space)
    (hV₁ : IsCompleteNFoldSegal C₁.space) (hV₂ : IsCompleteNFoldSegal C₂.space)
    (hK : ∀ k, SSet.KanComplex ((fillers ρ μ).obj k))
    (F : hoCat C₀.space × hoCat C₁.space ⥤ hoCat C₂.space)
    (e : (hoCat.map f₀).prod' (hoCat.map f₁) ⋙ F ≅ hoCat.map f₂) :
    ∃ (i : F.obj (hoCat.mk C₀.self, hoCat.mk C₁.self) ≅ hoCat.mk C₂.self)
      (i' : F.obj (hoCat.mk C₀.other, hoCat.mk C₁.other) ≅ hoCat.mk C₂.other),
      ∀ (c : (fillerClasses ρ μ μ' h).obj k) (hc : (fillerClassesπ ρ μ μ' h).app k c = w),
        (C₂.classIso hV₂ _ (fillerClassesπ_map e₂ hc)).hom =
          i.inv ≫ F.map (Prod.mkHom (C₀.classIso hV₀ _ (fillerClassesπ_map e₀ hc)).hom
            (C₁.classIso hV₁ _ (fillerClassesπ_map e₁ hc)).hom) ≫ i'.hom := by
  obtain ⟨i, i', key⟩ := exists_iso_of_square F e (s := hoCat.mk C.self) (t := hoCat.mk C.other)
    (congrArg hoCat.mk (ClassChart.objMap_self e₀ f₀ h₀))
    (congrArg hoCat.mk (ClassChart.objMap_other e₀ f₀ h₀))
    (congrArg hoCat.mk (ClassChart.objMap_self e₁ f₁ h₁))
    (congrArg hoCat.mk (ClassChart.objMap_other e₁ f₁ h₁))
    (congrArg hoCat.mk (ClassChart.objMap_self e₂ f₂ h₂))
    (congrArg hoCat.mk (ClassChart.objMap_other e₂ f₂ h₂))
  refine ⟨i, i', fun c hc => ?_⟩
  rw [ClassChart.classIso_map e₀ f₀ h₀ hV hV₀ (hK _) hc,
    ClassChart.classIso_map e₁ f₁ h₁ hV hV₁ (hK _) hc,
    ClassChart.classIso_map e₂ f₂ h₂ hV hV₂ (hK _) hc]
  exact key _

end Composite

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

section Triples

variable {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (w : S.obj (op (biIndex a 2)))
  (hw : IsOver μ o w) (A T U : N.space.Obj)
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op w) T)
  (hU : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op w) U)

/-- A vertex of three. -/
abbrev cellTripleProj (r : Fin 3) :
    (N.space.curry.obj (op ⦋0⦌) ⊗
        (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌))).obj (op (zeroIndex 1)) ⟶
      (N.space.curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  ![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _] r

/-- The ends of a pair of arrows over a cell with two steps, as rows. -/
abbrev tripleRow (r : Fin 3) :
    (N.space.curry.obj (op ⦋0⦌) ⊗
        (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌))).obj (op (zeroIndex 1)) ⟶
      (arrowFillers μ).obj (op (biIndex a 0)) :=
  cellTripleProj N r ≫ ObjectsSpan.cellsAt μ N _ (hw.map μ (SimplexCategory.const ⦋0⦌ ⦋2⦌ r))

/-- The rows of a pair of arrows over a cell with two steps. -/
theorem tripleRow_fst (r : Fin 3) :
    (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op (zeroIndex 1)) ≫
        tripleRow μ N w hw r =
      ObjectsSpan.cellsAt μ N w hw ≫ (arrowFillers μ).map
        (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ r)).op := by
  fin_cases r <;> exact ObjectsSpan.cellsAt_map μ N w hw _

include hA hT hU in
/-- The ends of a pair of arrows over a cell with two steps are its rows. -/
theorem tripleRow_snd (r : Fin 3) :
    (lift (N.space.objPoint A) (lift (N.space.objPoint T) (N.space.objPoint U))).app
        (op (zeroIndex 1)) ≫ tripleRow μ N w hw r = SSet.const (rowSelf μ w r) := by
  fin_cases r
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hA.2)
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hT.2)
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hU.2)

/-- The rows of a cell with two steps form a union of components. -/
theorem isComponentInclusion_tripleRows :
    IsComponentInclusion (vertexPower.lift (op ⦋2⦌) fun r => tripleRow μ N w hw r) :=
  isComponentInclusion_familyLift (isComponentInclusion_triples _) fun _ =>
    ObjectsSpan.isComponentInclusion_cellsAt μ N _ _

/-- **The composable pairs between the rows of a cell with two steps, as a chart.** -/
def triplesChart :
    ClassChart (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) w :=
  let R := rowsChart μ μ' h w
    (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
    (lift (N.space.objPoint A) (lift (N.space.objPoint T) (N.space.objPoint U)))
    (ObjectsSpan.cellsAt μ N w hw) (fun r : Fin 3 => tripleRow μ N w hw r)
    (tripleRow_fst μ N w hw) (tripleRow_snd μ N w hw A T U hA hT hU)
    (ObjectsSpan.isComponentInclusion_cellsAt μ N w hw) (isComponentInclusion_tripleRows μ N w hw)
    (ObjectsSpan.exists_cellsAt_eq μ N w hw μ rfl)
    (ObjectsSpan.exists_cellsAt_eq μ N w hw μ'
      (comp_rowsMap_eq 0 μ μ' fun k hk => h k (.inl hk)))
  { space := N.space.compSpace A T U
    toFillers := R.toFillers
    incl := R.incl
    self := R.self
    other := R.other
    self_eq := R.self_eq
    other_eq := R.other_eq }

/-- The face of a triples chart at two of the three rows. -/
theorem triplesChart_face (φ : ⦋1⦌ ⟶ ⦋2⦌) {w' : S.obj (op (biIndex a 1))}
    (hw' : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op w = w') (hw₁ : IsOver μ o w')
    {A' T' : N.space.Obj}
    (hA' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w') A')
    (hT' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T')
    (γ : N.space.curry.obj (op ⦋0⦌) ⊗
        (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)) ⟶
      N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌))
    (hγ : ∀ r : Fin 2, γ.app (op (zeroIndex 1)) ≫ ![fst _ _, snd _ _] r =
      cellTripleProj N (φ.toOrderHom r))
    (h₁ : lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ γ =
      N.space.curry.map φ.op ≫ lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₂ : lift (N.space.objPoint A) (lift (N.space.objPoint T) (N.space.objPoint U)) ≫ γ =
      𝟙 _ ≫ lift (N.space.objPoint A') (N.space.objPoint T'))
    (f : N.space.compSpace A T U ⟶ N.space.homSpace A' T')
    (hf : f = hoPullbackFunctor.map (N.space.curry.map φ.op) (𝟙 _) γ h₁ h₂) :
    (triplesChart μ μ' h N w hw A T U hA hT hU).toFillers ≫
        (fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)).map
          (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op =
      f.app (op (zeroIndex 1)) ≫ (pairsChart μ μ' h N w' hw₁ A' T' hA' hT').toFillers := by
  subst hw' hf
  refine rowsAt_naturality μ w _ _ _ _ (tripleRow_fst μ N w hw)
    (tripleRow_snd μ N w hw A T U hA hT hU) (𝟙 ⦋a⦌) φ rfl _ _ _ _ (pairRow_fst μ N _ hw₁)
    (pairRow_snd μ N _ hw₁ A' T' hA' hT') (N.space.curry.map φ.op) γ _ _
    (ObjectsSpan.cellsAt_map μ N w hw φ) ?_
  show ∀ r : Fin 2, _
  intro r
  have e : (arrowFillers μ).map (biHom (K := biIndex a 0) (𝟙 ⦋a⦌) (𝟙 ⦋0⦌)).op = 𝟙 _ :=
    (congrArg (fun t => (arrowFillers μ).map (Quiver.Hom.op t))
      (funext fun i => by fin_cases i <;> rfl :
        biHom (K := biIndex a 0) (𝟙 ⦋a⦌) (𝟙 ⦋0⦌) = 𝟙 _)).trans ((arrowFillers μ).map_id _)
  have hc : ∀ (u u' : S.obj (op (biIndex a 0))) (hu : IsOver μ o u) (hu' : IsOver μ o u'),
      u = u' → ObjectsSpan.cellsAt μ N u hu = ObjectsSpan.cellsAt μ N u' hu' := by
    rintro u _ hu hu' rfl
    rfl
  refine Eq.trans ?_ ((congrArg (tripleRow μ N w hw (φ.toOrderHom r) ≫ ·) e).trans
    (Category.comp_id _)).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hγ r)).trans
    (congrArg (cellTripleProj N (φ.toOrderHom r) ≫ ·) (hc _ _ _ _ ?_)))
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun t => S.map (Quiver.Hom.op t) w) (funext fun i => by fin_cases i <;> rfl)

end Triples


section Pairs

variable {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (w : S.obj (op (biIndex a 1)))
  (hw : IsOver μ o w) (A T : N.space.Obj)
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

/-- The value of the first map at a cell with one step, as an arrow between its rows. -/
def pairSelf : (N.space.homSpace A T).Obj :=
  (pairsChart μ μ' h N w hw A T hA hT).self

/-- The value of the second map at a cell with one step, as an arrow between its rows. -/
def pairOther : (N.space.homSpace A T).Obj :=
  (pairsChart μ μ' h N w hw A T hA hT).other

variable (hN : IsCompleteNFoldSegal N.space)

include hN in
/-- The arrows between the rows form a complete space. -/
theorem isCompleteNFoldSegal_pairsChart :
    IsCompleteNFoldSegal (pairsChart μ μ' h N w hw A T hA hT).space :=
  isCompleteNFoldSegal_homSpace hN A T

/-- **The isomorphism of a class over a cell with one step.** -/
def pairIso (c : (cellClasses μ μ' h).obj (op (biIndex a 1)))
    (hc : (cellClassesπ μ μ' h).app _ c = w) :
    hoCat.mk (pairSelf μ μ' h N w hw A T hA hT) ≅ hoCat.mk (pairOther μ μ' h N w hw A T hA hT) :=
  (pairsChart μ μ' h N w hw A T hA hT).classIso
    (isCompleteNFoldSegal_pairsChart μ μ' h N w hw A T hA hT hN) c hc

/-- A class over a cell with one step is determined by its isomorphism. -/
theorem pairIso_injective {c c' : (cellClasses μ μ' h).obj (op (biIndex a 1))}
    {hc : (cellClassesπ μ μ' h).app _ c = w} {hc' : (cellClassesπ μ μ' h).app _ c' = w}
    (e : pairIso μ μ' h N w hw A T hA hT hN c hc = pairIso μ μ' h N w hw A T hA hT hN c' hc') :
    c = c' :=
  ClassChart.classIso_injective _ _ e

/-- Every isomorphism between the values is that of a class. -/
theorem exists_pairIso_eq (hX : ∀ k, SSet.KanComplex (X.obj k))
    (i : hoCat.mk (pairSelf μ μ' h N w hw A T hA hT) ≅
      hoCat.mk (pairOther μ μ' h N w hw A T hA hT)) :
    ∃ c hc, pairIso μ μ' h N w hw A T hA hT hN c hc = i :=
  ClassChart.exists_classIso_eq _ _ (kanComplex_rowFillers μ hX _) i

end Pairs

section Restriction

variable {a a₀ a₁ a₂ : ℕ} {o : Fin (a + 1) → X.Obj} {o₀ : Fin (a₀ + 1) → X.Obj}
  {o₁ : Fin (a₁ + 1) → X.Obj} {o₂ : Fin (a₂ + 1) → X.Obj} {N : ObjectsSpan X o}
  {N₀ : ObjectsSpan X o₀} {N₁ : ObjectsSpan X o₁} {N₂ : ObjectsSpan X o₂}
  {θ₀ : ⦋a₀⦌ ⟶ ⦋a⦌} {θ₁ : ⦋a₁⦌ ⟶ ⦋a⦌} {θ₂ : ⦋a₂⦌ ⟶ ⦋a⦌}
  (F₀ : ObjectsSpan.Map N N₀ θ₀) (F₁ : ObjectsSpan.Map N N₁ θ₁) (F₂ : ObjectsSpan.Map N N₂ θ₂)

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 1000000 in
/-- **The composite of classes.** Where a composition is read on witnesses over the objects, the
isomorphism at the face of composites is, between fixed identifications, the composite of those at
the other two faces. -/
theorem exists_comap_pairIso (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hN : IsCompleteNFoldSegal N.space) (hN₀ : IsCompleteNFoldSegal N₀.space)
    (hN₁ : IsCompleteNFoldSegal N₁.space) (hN₂ : IsCompleteNFoldSegal N₂.space)
    (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) (p q : N.space.Obj)
    (hp : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) p)
    (hq : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) q)
    {w₀ : S.obj (op (biIndex a₀ 1))} {w₁ : S.obj (op (biIndex a₁ 1))}
    {w₂ : S.obj (op (biIndex a₂ 1))}
    (e₀ : S.map (biHom (K := biIndex a 1) θ₀ (𝟙 ⦋1⦌)).op w = w₀)
    (e₁ : S.map (biHom (K := biIndex a 1) θ₁ (𝟙 ⦋1⦌)).op w = w₁)
    (e₂ : S.map (biHom (K := biIndex a 1) θ₂ (𝟙 ⦋1⦌)).op w = w₂)
    (h₀ : IsOver μ o₀ w₀) (h₁ : IsOver μ o₁ w₁) (h₂ : IsOver μ o₂ w₂)
    {A A' : N₀.space.Obj} {B B' : N₁.space.Obj} {E E' : N₂.space.Obj}
    (eA : objMap F₀.spaceMap p = A) (eA' : objMap F₀.spaceMap q = A')
    (eB : objMap F₁.spaceMap p = B) (eB' : objMap F₁.spaceMap q = B')
    (eE : objMap F₂.spaceMap p = E) (eE' : objMap F₂.spaceMap q = E')
    (hA : IsRow μ N₀ (S.map (biHom (K := biIndex a₀ 1) (𝟙 ⦋a₀⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀) A)
    (hA' : IsRow μ N₀ (S.map (biHom (K := biIndex a₀ 1) (𝟙 ⦋a₀⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀) A')
    (hB : IsRow μ N₁ (S.map (biHom (K := biIndex a₁ 1) (𝟙 ⦋a₁⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₁) B)
    (hB' : IsRow μ N₁ (S.map (biHom (K := biIndex a₁ 1) (𝟙 ⦋a₁⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁) B')
    (hE : IsRow μ N₂ (S.map (biHom (K := biIndex a₂ 1) (𝟙 ⦋a₂⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₂) E)
    (hE' : IsRow μ N₂ (S.map (biHom (K := biIndex a₂ 1) (𝟙 ⦋a₂⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₂) E')
    (Φ : hoCat (N₀.space.homSpace A A') × hoCat (N₁.space.homSpace B B') ⥤
      hoCat (N₂.space.homSpace E E'))
    (e : (hoCat.map (homSpaceMapOfEq F₀.spaceMap eA eA')).prod'
      (hoCat.map (homSpaceMapOfEq F₁.spaceMap eB eB')) ⋙ Φ ≅
        hoCat.map (homSpaceMapOfEq F₂.spaceMap eE eE')) :
    ∃ (i : Φ.obj (hoCat.mk (pairSelf μ μ' h N₀ w₀ h₀ A A' hA hA'),
          hoCat.mk (pairSelf μ μ' h N₁ w₁ h₁ B B' hB hB')) ≅
        hoCat.mk (pairSelf μ μ' h N₂ w₂ h₂ E E' hE hE'))
      (i' : Φ.obj (hoCat.mk (pairOther μ μ' h N₀ w₀ h₀ A A' hA hA'),
          hoCat.mk (pairOther μ μ' h N₁ w₁ h₁ B B' hB hB')) ≅
        hoCat.mk (pairOther μ μ' h N₂ w₂ h₂ E E' hE hE')),
      ∀ (c : (cellClasses μ μ' h).obj (op (biIndex a 1)))
        (_ : (cellClassesπ μ μ' h).app _ c = w)
        (c₀ : (cellClasses μ μ' h).obj (op (biIndex a₀ 1)))
        (c₁ : (cellClasses μ μ' h).obj (op (biIndex a₁ 1)))
        (c₂ : (cellClasses μ μ' h).obj (op (biIndex a₂ 1)))
        (_ : (cellClasses μ μ' h).map (biHom (K := biIndex a 1) θ₀ (𝟙 ⦋1⦌)).op c = c₀)
        (_ : (cellClasses μ μ' h).map (biHom (K := biIndex a 1) θ₁ (𝟙 ⦋1⦌)).op c = c₁)
        (_ : (cellClasses μ μ' h).map (biHom (K := biIndex a 1) θ₂ (𝟙 ⦋1⦌)).op c = c₂)
        (hc₀ : (cellClassesπ μ μ' h).app _ c₀ = w₀) (hc₁ : (cellClassesπ μ μ' h).app _ c₁ = w₁)
        (hc₂ : (cellClassesπ μ μ' h).app _ c₂ = w₂),
        (pairIso μ μ' h N₂ w₂ h₂ E E' hE hE' hN₂ c₂ hc₂).hom =
          i.inv ≫ Φ.map (Prod.mkHom
            (pairIso μ μ' h N₀ w₀ h₀ A A' hA hA' hN₀ c₀ hc₀).hom
            (pairIso μ μ' h N₁ w₁ h₁ B B' hB hB' hN₁ c₁ hc₁).hom) ≫ i'.hom := by
  refine (ClassChart.exists_iso_of_composite
    (C := pairsChart μ μ' h N w hw p q hp hq) (C₀ := pairsChart μ μ' h N₀ w₀ h₀ A A' hA hA')
    (C₁ := pairsChart μ μ' h N₁ w₁ h₁ B B' hB hB') (C₂ := pairsChart μ μ' h N₂ w₂ h₂ E E' hE hE')
    _ _ _ e₀ e₁ e₂
    (homSpaceMapOfEq F₀.spaceMap eA eA') (homSpaceMapOfEq F₁.spaceMap eB eB')
    (homSpaceMapOfEq F₂.spaceMap eE eE')
    (pairsChart_comap μ μ' h N w hw p q hp hq F₀ e₀ h₀ hA hA' eA eA')
    (pairsChart_comap μ μ' h N w hw p q hp hq F₁ e₁ h₁ hB hB' eB eB')
    (pairsChart_comap μ μ' h N w hw p q hp hq F₂ e₂ h₂ hE hE' eE eE')
    (isCompleteNFoldSegal_pairsChart μ μ' h N w hw p q hp hq hN)
    (isCompleteNFoldSegal_pairsChart μ μ' h N₀ w₀ h₀ A A' hA hA' hN₀)
    (isCompleteNFoldSegal_pairsChart μ μ' h N₁ w₁ h₁ B B' hB hB' hN₁)
    (isCompleteNFoldSegal_pairsChart μ μ' h N₂ w₂ h₂ E E' hE hE' hN₂)
    (kanComplex_rowFillers μ hX) Φ e).imp
    fun i H => H.imp fun i' key c hc c₀ c₁ c₂ d₀ d₁ d₂ _ _ _ => ?_
  subst d₀ d₁ d₂
  exact key c hc

end Restriction

section Faces

variable {μ} {x y z : X.Obj}

/-- The objects of the faces of a cell with two segments. -/
theorem IsOver.faces {b : ℕ} {w : S.obj (op (biIndex 2 b))} (hw : IsOver μ ![x, y, z] w) :
    IsOver μ ![x, y]
        (S.map (biHom (K := biIndex 2 b) (SimplexCategory.δ 2) (𝟙 ⦋b⦌)).op w) ∧
      IsOver μ ![y, z]
        (S.map (biHom (K := biIndex 2 b) (SimplexCategory.δ 0) (𝟙 ⦋b⦌)).op w) ∧
      IsOver μ ![x, z]
        (S.map (biHom (K := biIndex 2 b) (SimplexCategory.δ 1) (𝟙 ⦋b⦌)).op w) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (congrArg (fun o => IsOver μ o _) ?_).mp (hw.comap μ _) <;>
    exact funext fun v : Fin 2 => by fin_cases v <;> rfl

end Faces

section Vertical

variable {a : ℕ} {o : Fin (a + 1) → X.Obj} {N : ObjectsSpan X o}

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 1000000 in
/-- **The vertical composite of classes.** Over a cell with two steps the isomorphism at the whole
is, between fixed identifications, the composite of those at the two steps, composition being
read on witnesses. -/
theorem exists_vcomp_pairIso (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hN : IsCompleteNFoldSegal N.space) (w : S.obj (op (biIndex a 2))) (hw : IsOver μ o w)
    {w₀ w₁ w₂ : S.obj (op (biIndex a 1))}
    (e₀ : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 2)).op w = w₀)
    (e₁ : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 0)).op w = w₁)
    (e₂ : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 1)).op w = w₂)
    (h₀ : IsOver μ o w₀) (h₁ : IsOver μ o w₁) (h₂ : IsOver μ o w₂) {A T U : N.space.Obj}
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀) T)
    (hT₁ : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₁) T)
    (hU : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁) U)
    (hA₂ : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₂) A)
    (hU₂ : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₂) U)
    (Φ : hoCat (N.space.homSpace A T) × hoCat (N.space.homSpace T U) ⥤
      hoCat (N.space.homSpace A U))
    (e : (hoCat.map (N.space.compFirst A T U)).prod' (hoCat.map (N.space.compSecond A T U)) ⋙ Φ ≅
      hoCat.map (N.space.compComposite A T U)) :
    ∃ (i : Φ.obj (hoCat.mk (pairSelf μ μ' h N w₀ h₀ A T hA hT),
          hoCat.mk (pairSelf μ μ' h N w₁ h₁ T U hT₁ hU)) ≅
        hoCat.mk (pairSelf μ μ' h N w₂ h₂ A U hA₂ hU₂))
      (i' : Φ.obj (hoCat.mk (pairOther μ μ' h N w₀ h₀ A T hA hT),
          hoCat.mk (pairOther μ μ' h N w₁ h₁ T U hT₁ hU)) ≅
        hoCat.mk (pairOther μ μ' h N w₂ h₂ A U hA₂ hU₂)),
      ∀ (c : (cellClasses μ μ' h).obj (op (biIndex a 2)))
        (_ : (cellClassesπ μ μ' h).app _ c = w)
        (c₀ c₁ c₂ : (cellClasses μ μ' h).obj (op (biIndex a 1)))
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 2)).op c = c₀)
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 0)).op c = c₁)
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 1)).op c = c₂)
        (hc₀ : (cellClassesπ μ μ' h).app _ c₀ = w₀) (hc₁ : (cellClassesπ μ μ' h).app _ c₁ = w₁)
        (hc₂ : (cellClassesπ μ μ' h).app _ c₂ = w₂),
        (pairIso μ μ' h N w₂ h₂ A U hA₂ hU₂ hN c₂ hc₂).hom =
          i.inv ≫ Φ.map (Prod.mkHom
            (pairIso μ μ' h N w₀ h₀ A T hA hT hN c₀ hc₀).hom
            (pairIso μ μ' h N w₁ h₁ T U hT₁ hU hN c₁ hc₁).hom) ≫ i'.hom := by
  have hr : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (w' : S.obj (op (biIndex a 1))) (r : Fin 2),
      S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op w = w' →
        S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w' =
          S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
            (SimplexCategory.const ⦋0⦌ ⦋2⦌ (φ.toOrderHom r))).op w := by
    rintro φ _ r rfl
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun t => S.map (Quiver.Hom.op t) w) (funext fun i => by fin_cases i <;> rfl)
  have hA' := (hr _ _ 0 e₀) ▸ hA
  have hT' := (hr _ _ 1 e₀) ▸ hT
  have hU' := (hr _ _ 1 e₁) ▸ hU
  refine (ClassChart.exists_iso_of_composite
    (C := triplesChart μ μ' h N w hw A T U hA' hT' hU')
    (C₀ := pairsChart μ μ' h N w₀ h₀ A T hA hT) (C₁ := pairsChart μ μ' h N w₁ h₁ T U hT₁ hU)
    (C₂ := pairsChart μ μ' h N w₂ h₂ A U hA₂ hU₂) _ _ _ e₀ e₁ e₂
    (N.space.compFirst A T U) (N.space.compSecond A T U) (N.space.compComposite A T U)
    (triplesChart_face μ μ' h N w hw A T U hA' hT' hU' (SimplexCategory.δ 2) e₀ h₀ hA hT
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ _ rfl)
    (triplesChart_face μ μ' h N w hw A T U hA' hT' hU' (SimplexCategory.δ 0) e₁ h₁ hT₁ hU
      (snd _ _) (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ _ rfl)
    (triplesChart_face μ μ' h N w hw A T U hA' hT' hU' (SimplexCategory.δ 1) e₂ h₂ hA₂ hU₂
      (lift (fst _ _) (snd _ _ ≫ snd _ _)) (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ _ rfl)
    (isCompleteNFoldSegal_apex (isPairSpan_comp hN A T U))
    (isCompleteNFoldSegal_pairsChart μ μ' h N w₀ h₀ A T hA hT hN)
    (isCompleteNFoldSegal_pairsChart μ μ' h N w₁ h₁ T U hT₁ hU hN)
    (isCompleteNFoldSegal_pairsChart μ μ' h N w₂ h₂ A U hA₂ hU₂ hN)
    (kanComplex_rowFillers μ hX) Φ e).imp
    fun i H => H.imp fun i' key c hc c₀ c₁ c₂ d₀ d₁ d₂ _ _ _ => ?_
  subst d₀ d₁ d₂
  exact key c hc

end Vertical

variable {x y z : X.Obj}

/-- The two short faces of three objects are a pair span. -/
theorem isPairSpan_faces (hX : IsCompleteNFoldSegal X) :
    IsPairSpan (compFirstMap x y z).spaceMap (compSecondMap x y z).spaceMap :=
  isPairSpan_comp hX x y z

end HigherFusion
