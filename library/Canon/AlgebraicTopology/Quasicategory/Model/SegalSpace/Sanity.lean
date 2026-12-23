import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Canon.Lemmas.HigherCat.SetWeightedLimit
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Lattice

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra
open MorphismProperty

namespace CategoryTheory.SimplicialObject.SegalSpaceSanity

/-- The constant simplicial proposition at `c`. -/
abbrev constProp (c : Prop) : SimplicialObject Prop := (Functor.const _).obj c

/-- The map `const False ⟶ const True`. -/
abbrev pFT : constProp False ⟶ constProp True := (Functor.const _).map (homOfLE False.elim)

/-- A map of propositions with a converse is an isomorphism. -/
theorem isIso_prop {a b : Prop} (f : a ⟶ b) (h : b → a) : IsIso f :=
  ⟨⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Every weighted limit of the constant simplicial proposition `True` holds. -/
theorem weightedLim_constTrue (W : SimplexCategoryᵒᵖ ⥤ Type) :
    W.weightedLimObjObj (constProp True) :=
  leOfHom ((W.isLimitWeightedLimCone (constProp True)).lift (Z := True)
    (fun _ _ ↦ homOfLE fun _ ↦ trivial) (fun _ _ _ _ ↦ Subsingleton.elim _ _)) trivial

/-- A weighted limit of `const False` by a nonempty weight is false. -/
theorem not_weightedLim_constFalse {W : SimplexCategoryᵒᵖ ⥤ Type} {j : SimplexCategoryᵒᵖ}
    (x : W.obj j) : ¬ W.weightedLimObjObj (constProp False) :=
  fun h ↦ leOfHom (W.weightedLimObjObjπ (constProp False) x) h

/-- `∂Δ[0]` has no simplices. -/
theorem isEmpty_boundaryZero (j : SimplexCategoryᵒᵖ) :
    IsEmpty ((SSet.boundary.{0} 0 : SSet.{0}).obj j) :=
  ⟨fun x ↦ by
    have h := x.2
    simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.bot_eq_empty,
      Set.mem_empty_iff_false] at h⟩

/-- The matching object `M_0 X = {∂Δ[0], X}` is terminal: it holds for every `X`. -/
theorem weightedLim_boundaryZero (X : SimplicialObject Prop) :
    (SSet.boundary.{0} 0 : SSet.{0}).weightedLimObjObj X :=
  leOfHom (((SSet.boundary.{0} 0 : SSet.{0}).isLimitWeightedLimCone X).lift (Z := True)
    (fun _ x ↦ by
      have h := x.2
      simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.bot_eq_empty,
        Set.mem_empty_iff_false] at h)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)) trivial

/-- `const True` is local for the isomorphisms and any family of weight maps; fails if
`IsWeightedLocal` asked more than the weighted-limit maps (e.g. a map of `X` itself).
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isWeightedLocal_constTrue (S : MorphismProperty (SimplexCategoryᵒᵖ ⥤ Type)) :
    (constProp True).IsWeightedLocal (isomorphisms Prop) S :=
  fun _ _ _ _ ↦ ⟨inferInstance, inferInstance, isIso_prop _ fun _ ↦ weightedLim_constTrue _⟩

/-- `const False` is not Reedy fibrant for `F = isomorphisms`: `X_0 = False ⟶ M_0 X = True`.
Catches a definition starting at `m = 1`, or asking some rather than every boundary map.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem not_isReedyFibrant_constFalse :
    ¬ (constProp False).IsReedyFibrantFor (isomorphisms Prop) := by
  intro h
  obtain ⟨_, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 0)
  have : IsIso (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι (constProp False)) := hi
  exact not_weightedLim_constFalse (SSet.stdSimplex.obj₀Equiv.symm 0)
    (leOfHom (inv (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι (constProp False)))
      (weightedLim_boundaryZero _))

/-- `const True` is Reedy fibrant for `F = isomorphisms`; fails if the condition were
unsatisfiable (e.g. asked of `∂Δ[m] ↪ Δ[m]` in the wrong direction).
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isReedyFibrant_constTrue : (constProp True).IsReedyFibrantFor (isomorphisms Prop) :=
  isWeightedLocal_constTrue _

/-- A weighted limit of a constant diagram at a terminal object is terminal. -/
noncomputable def isTerminalWeightedLimConst {ℳ : Type*} [Category ℳ] {T : ℳ}
    (hT : IsTerminal T) (W : SimplexCategoryᵒᵖ ⥤ Type)
    [HasWeightedLimit W ((Functor.const SimplexCategoryᵒᵖ).obj T)] :
    IsTerminal (W.weightedLimObjObj ((Functor.const SimplexCategoryᵒᵖ).obj T)) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ (W.isLimitWeightedLimCone _).lift (fun _ _ ↦ hT.from Z)
      (fun _ _ _ _ ↦ hT.hom_ext _ _))
    (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext (fun _ ↦ hT.hom_ext _ _))

/-- The terminal bisimplicial set. -/
noncomputable abbrev constTerminal : SimplicialObject SSet.{0} :=
  (Functor.const _).obj (⊤_ SSet.{0})

/-- The terminal bisimplicial set is local for `K.rlp` and any family of weight maps
(every map of its weighted limits is an isomorphism). -/
theorem isWeightedLocal_constTerminal (K : MorphismProperty SSet.{0})
    (S : MorphismProperty (SimplexCategoryᵒᵖ ⥤ Type)) :
    constTerminal.IsWeightedLocal K.rlp S := fun _ B i _ ↦
  ⟨inferInstance, inferInstance, fun _ _ _ _ ↦ by
    have hT : IsTerminal (⊤_ SSet.{0}) := terminalIsTerminal
    have := isIso_of_isTerminal (isTerminalWeightedLimConst hT B)
      (isTerminalWeightedLimConst hT _) (Functor.weightedLimFlipObjMap i _)
    infer_instance⟩

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- The constant bisimplicial set at `∅`. -/
abbrev constEmpty : SimplicialObject SSet.{0} := (Functor.const _).obj emptySSet

/-- A weighted limit of `constEmpty` by a weight with a simplex is empty. -/
theorem isEmpty_weightedLim_constEmpty {W : SimplexCategoryᵒᵖ ⥤ Type} {j : SimplexCategoryᵒᵖ}
    (x : W.obj j) [HasWeightedLimit W constEmpty] (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((W.weightedLimObjObj constEmpty).obj k) :=
  ⟨fun s ↦ PEmpty.elim ((W.weightedLimObjObjπ constEmpty x).app k s)⟩

/-- A map out of an empty simplicial set is a Kan fibration (every horn has a simplex). -/
theorem rlp_J_of_isEmpty {E B : SSet.{0}} (f : E ⟶ B) (h : ∀ k, IsEmpty (E.obj k)) :
    SSet.modelCategoryQuillen.J.rlp f := by
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t _} _ ↦ ?_⟩
  have hne : (if k = 0 then 1 else 0 : Fin (n + 2)) ≠ k := by
    split_ifs with h0
    · subst h0
      exact Fin.zero_lt_one.ne'
    · exact Ne.symm h0
  exact (h _).elim (t.app _ (SSet.horn.face k _ hne))

/-- The terminal bisimplicial set is Reedy fibrant (all its matching maps are isomorphisms);
fails if Reedy fibrancy were unsatisfiable or asked more than the matching maps.
Catalogue: ht-def-reedy-fibrant-simplicial-space. -/
theorem isReedyFibrantSpace_terminal : constTerminal.IsReedyFibrantSpace :=
  isWeightedLocal_constTerminal _ _

/-- The constant bisimplicial set at `∅` is Reedy fibrant: every `{Δ[m], ∅} = ∅ ⟶ M_m` is a Kan
fibration. Catches trivial fibrations in place of Kan fibrations (`∅ ⟶ M_0 = *` is not one).
Catalogue: ht-def-reedy-fibrant-simplicial-space. -/
theorem isReedyFibrantSpace_constEmpty : constEmpty.IsReedyFibrantSpace := by
  rintro _ _ _ ⟨m⟩
  exact ⟨inferInstance, inferInstance, rlp_J_of_isEmpty _
    (isEmpty_weightedLim_constEmpty (SSet.stdSimplex.obj₀Equiv.symm 0))⟩

/-- Reedy fibrancy for the trivial fibrations implies Reedy fibrancy
(Kan fibrations); fails if the class were not implied by trivial fibrations.
Catalogue: ht-def-reedy-fibrant-simplicial-space. -/
theorem isReedyFibrantSpace_of_trivialFibrations (X : SimplicialObject SSet.{0})
    (h : X.IsReedyFibrantFor SSet.trivialFibrations) : X.IsReedyFibrantSpace := fun _ _ i hi ↦ by
  obtain ⟨a, b, c⟩ := h i hi
  exact ⟨a, b, antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ c⟩

/-- `Λ[2, 1] ↪ Δ[2]` is an inner horn inclusion; catches boundary inclusions or outer
horns in place of inner horns.
Catalogue: ht-def-segal-object-4. -/
theorem innerHornInclusions_two_one : SSet.innerHornInclusions (SSet.horn.{0} 2 1).ι :=
  SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide)

/-- `const False` is not a Segal object (it is not Reedy fibrant); catches Reedy
fibrancy dropped from the Segal condition.
Catalogue: ht-def-segal-object-4. -/
theorem not_isSegalObject_constFalse :
    ¬ (constProp False).IsSegalObjectFor (isomorphisms Prop) (isomorphisms Prop) :=
  fun h ↦ not_isReedyFibrant_constFalse h.1

/-- `const True` is a Segal object; fails if the Segal condition were unsatisfiable.
Catalogue: ht-def-segal-object-4. -/
theorem isSegalObject_constTrue :
    (constProp True).IsSegalObjectFor (isomorphisms Prop) (isomorphisms Prop) :=
  ⟨isReedyFibrant_constTrue, isWeightedLocal_constTrue _⟩

/-- `const False` is not a Rezk object; catches a Rezk object not required to be
Segal (Reedy fibrant).
Catalogue: ht-def-rezk-object. -/
theorem not_isRezkObject_constFalse :
    ¬ (constProp False).IsRezkObjectFor (isomorphisms Prop) (isomorphisms Prop) :=
  fun h ↦ not_isReedyFibrant_constFalse h.1.1

/-- `const True` is a Rezk object; fails if the completeness condition were
unsatisfiable.
Catalogue: ht-def-rezk-object. -/
theorem isRezkObject_constTrue :
    (constProp True).IsRezkObjectFor (isomorphisms Prop) (isomorphisms Prop) :=
  ⟨isSegalObject_constTrue, isWeightedLocal_constTrue _⟩

/-- `const False ⟶ const True` is not a Rezk isofibration for `F = isomorphisms`, `T = ⊤`:
its `m = 0` relative matching map `False ⟶ True ×_True True` is not invertible. Catches the
relative matching maps asked in `T` rather than `F`.
Catalogue: ht-def-rezk-isofibration. -/
theorem not_isRezkIsofibration_pFT : ¬ IsRezkIsofibration (isomorphisms Prop) ⊤ pFT := by
  rintro ⟨h, -, -⟩
  obtain ⟨_, _, _, _, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 0)
  have : IsIso (Functor.leibnizWeightedLimMap (SSet.boundary.{0} 0).ι pFT) := hi
  refine not_weightedLim_constFalse (SSet.stdSimplex.obj₀Equiv.symm 0)
    (leOfHom (inv (Functor.leibnizWeightedLimMap (SSet.boundary.{0} 0).ι pFT)) ?_)
  exact leOfHom (pullback.lift (W := True) (homOfLE fun _ ↦ weightedLim_constTrue _)
    (homOfLE fun _ ↦ weightedLim_boundaryZero _) (Subsingleton.elim _ _)) trivial

/-- The identity of `const True` is a Rezk isofibration for
`F = T = isomorphisms`; fails if the Leibniz conditions were unsatisfiable.
Catalogue: ht-def-rezk-isofibration. -/
theorem isRezkIsofibration_id_constTrue :
    IsRezkIsofibration (isomorphisms Prop) (isomorphisms Prop) (𝟙 (constProp True)) := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fun _ _ _ _ ↦ ⟨inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isIso_prop _ fun _ ↦ weightedLim_constTrue _⟩

/-- `const False ⟶ const True` is not a Rezk weak equivalence for `F = T = ⊤` although it
is levelwise in `T`: `Fun(const True, const False)` has no vertex, `Fun(const False, const False)`
has one. Catches levelwise weak equivalences in place of local ones.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem not_isRezkWeakEquivalence_pFT :
    ¬ IsRezkWeakEquivalence (⊤ : MorphismProperty Prop) ⊤ pFT := by
  intro h
  have hloc (S : MorphismProperty (SimplexCategoryᵒᵖ ⥤ Type)) :
      (constProp False).IsWeightedLocal (⊤ : MorphismProperty Prop) S :=
    fun _ _ _ _ ↦ ⟨inferInstance, inferInstance, trivial⟩
  obtain ⟨g, -⟩ := h (constProp False) ⟨⟨hloc _, hloc _⟩, hloc _⟩
  exact leOfHom (Functor.HomObj.app (g.app (op ⦋0⦌)
    ⟨fun _ _ ↦ 𝟙 _, fun _ _ ↦ Subsingleton.elim _ _⟩) (op ⦋0⦌) (𝟙 _)) trivial

/-- With `T = ⊥` there are no Rezk objects, so every map is a Rezk weak equivalence;
catches a levelwise notion and a Rezk object without the completeness condition.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem isRezkWeakEquivalence_bot :
    IsRezkWeakEquivalence (⊤ : MorphismProperty Prop) ⊥ pFT := by
  intro X hX
  obtain ⟨_, _, h⟩ := hX.2 _ (MorphismProperty.ofHoms.mk ())
  exact (h : False).elim

/-- In a Cisinski model category the trivial fibrations are the maps with the
right lifting property against all monomorphisms; catches `cofibrations ⊆ monos` only.
Catalogue: ht-def-cisinski-model-structure. -/
theorem trivialFibrations_eq_rlp_monomorphisms (C : Type u) [Category.{u} C] [ModelCategory C]
    [ModelCategory.IsCisinski C] : trivialFibrations C = (monomorphisms C).rlp := by
  rw [← ModelCategory.IsCisinski.cofibrations_eq, cofibrations_rlp]

/-- In a Cisinski model category the monomorphisms are the maps with the
left lifting property against all trivial fibrations; catches `cofibrations ⊆ monos` only.
Catalogue: ht-def-cisinski-model-structure. -/
theorem monomorphisms_eq_llp_trivialFibrations (C : Type u) [Category.{u} C] [ModelCategory C]
    [ModelCategory.IsCisinski C] : (trivialFibrations C).llp = monomorphisms C := by
  rw [trivialFibrations_llp, ModelCategory.IsCisinski.cofibrations_eq]

section IsoModel

/-- The weak equivalences of `isoModelCategory`, the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of `isoModelCategory`, all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of `isoModelCategory`, all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The model structure on `Type` whose weak equivalences are the isomorphisms and whose
fibrations and cofibrations are all maps. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

/-- The model structure on `Type` with the isomorphisms as weak equivalences and every map a
fibration and a cofibration is not Cisinski: `Bool ⟶ Unit` is a cofibration and not a
monomorphism. Fails if `IsCisinski` did not constrain the cofibrations.
Catalogue: ht-def-cisinski-model-structure. -/
theorem not_isCisinski_isoModelCategory :
    ¬ @ModelCategory.IsCisinski Type _ isoModelCategory := by
  intro h
  have hmono : monomorphisms Type (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit.{1}) := by
    rw [← h.cofibrations_eq]
    trivial
  exact absurd ((mono_iff_injective _).1 hmono (a₁ := true) (a₂ := false) rfl) (by decide)

end IsoModel

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with faces `0 → 1` and `0 → 0` has
no filler. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{0}) := by
  intro h
  rw [SSet.KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = SSet.stdSimplex.δ 1 ≫ 𝟙
          Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : SSet.horn.IsCompatible f := by
    refine (SSet.horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

open SSet.modelCategoryQuillen in
/-- If the `m = 0` matching map `{Δ[0], K} ⟶ {∂Δ[0], K}` of the constant bisimplicial
set at `K` is a Kan fibration, then `K` is a Kan complex. -/
theorem kanComplex_of_rlp_boundaryZero (K : SSet.{0})
    [HasWeightedLimit (SSet.boundary.{0} 0 : SSet.{0})
      ((Functor.const SimplexCategoryᵒᵖ).obj K)]
    [HasWeightedLimit (Δ[0] : SSet.{0}) ((Functor.const SimplexCategoryᵒᵖ).obj K)]
    (h : SSet.modelCategoryQuillen.J.rlp (Functor.weightedLimFlipObjMap
      (SSet.boundary.{0} 0).ι ((Functor.const SimplexCategoryᵒᵖ).obj K))) :
    SSet.KanComplex K := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have := h i hi
  refine ⟨fun {t b} _ ↦ ?_⟩
  let t' : A ⟶ (Δ[0] : SSet.{0}).weightedLimObjObj ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
    ((Δ[0] : SSet.{0}).isLimitWeightedLimCone _).lift (fun _ _ ↦ t)
      (fun _ _ _ _ ↦ Category.comp_id _)
  let b' : B ⟶ (SSet.boundary.{0} 0 : SSet.{0}).weightedLimObjObj
      ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
    ((SSet.boundary.{0} 0 : SSet.{0}).isLimitWeightedLimCone _).lift
      (fun _ x ↦ (isEmpty_boundaryZero _).elim x) (fun _ _ x _ ↦ (isEmpty_boundaryZero _).elim x)
  have sq' : CommSq t' i (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι _) b' :=
    ⟨Functor.weightedLimObjObj.hom_ext fun x ↦ (isEmpty_boundaryZero _).elim x⟩
  exact ⟨⟨{ l := sq'.lift ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ _
                (SSet.stdSimplex.obj₀Equiv.symm 0)
            fac_left := by
              rw [← Category.assoc, sq'.fac_left]
              exact Functor.isLimitWeightedLimCone_fac _ _ _ _ _
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- The shape `Θ_1 = Δ` (boundaries, inner horns, the vertex of `𝕀`). -/
def deltaShape : SSet.ThetaShape :=
  SSet.deltaShape

/-- `Θ_1`-spaces are the complete Segal spaces (Rezk objects for Kan–Quillen `sSet`);
catches a dropped completeness condition (`IsSpace` or `IsRezkObjectFor`) and swapped classes in
`IsSegalObjectFor`.
Catalogue: ht-def-space-rezk. -/
theorem deltaShape_isSpace_iff (X : SimplicialObject SSet.{0}) :
    deltaShape.IsSpace X ↔ X.IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp SSet.trivialFibrations :=
  ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩⟩

/-- With no boundary, Segal or completeness maps every simplicial presheaf is a `Θ`-space;
fails if `IsSpace` imposed a condition beyond its three families.
Catalogue: ht-def-space-rezk. -/
theorem isSpace_of_bot (Θ : Type) [SmallCategory Θ] (X : Θᵒᵖ ⥤ SSet.{0}) :
    (SSet.ThetaShape.mk Θ ⊥ ⊥ ⊥).IsSpace X :=
  ⟨fun _ _ _ h ↦ (h : False).elim, fun _ _ _ h ↦ (h : False).elim,
    fun _ _ _ h ↦ (h : False).elim⟩

/-- The object `[0]` of `Θ_0 = 𝟙`, as an object of `Θ_0ᵒᵖ`. -/
abbrev thetaZeroObj : (Discrete PUnit.{1})ᵒᵖ := op ⟨⟨⟩⟩

/-- The empty weight on `Θ_0`. -/
abbrev thetaZeroEmptyWeight : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj PEmpty.{1}

/-- The representable weight at the object of `Θ_0`. -/
abbrev thetaZeroWeight : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := coyoneda.obj (op thetaZeroObj)

open SSet.modelCategoryQuillen in
/-- The `Θ_0` boundary map `{pt, X} ⟶ {∅, X}` is a Kan fibration iff `X([0])` is a Kan
complex. -/
theorem rlp_pointBoundary_iff (X : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0})
    [HasWeightedLimit thetaZeroEmptyWeight X] [HasWeightedLimit thetaZeroWeight X] :
    J.rlp (Functor.weightedLimFlipObjMap SSet.pointBoundary X) ↔
      SSet.KanComplex (X.obj thetaZeroObj) := by
  have hE : IsTerminal (thetaZeroEmptyWeight.weightedLimObjObj X) :=
    IsTerminal.ofUniqueHom
      (fun _ ↦ (thetaZeroEmptyWeight.isLimitWeightedLimCone X).lift (fun _ x ↦ x.elim)
        (fun _ _ x ↦ x.elim))
      (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext (fun x ↦ x.elim))
  let e₁ : thetaZeroWeight.weightedLimObjObj X ≅ X.obj thetaZeroObj :=
    (thetaZeroWeight.isLimitWeightedLimCone X).conePointUniqueUpToIso
      (WeightedCone.isLimitCoyoneda X thetaZeroObj)
  have : (HomotopicalAlgebra.fibrations SSet.{0}).RespectsIso := by
    rw [fibrations_eq]; infer_instance
  unfold SSet.KanComplex
  rw [HomotopicalAlgebra.isFibrant_iff_of_isTerminal
    (e₁.inv ≫ Functor.weightedLimFlipObjMap SSet.pointBoundary X) hE,
    HomotopicalAlgebra.fibration_iff, fibrations_eq]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).symm

/-- `Θ_0`-spaces are the Kan complexes (Riehl–Verity p. 544: a `Θ_0`-space is just a Kan
complex); catches a point shape without its boundary inclusion.
Catalogue: ht-def-space-rezk. -/
theorem pointShape_isSpace_iff (F : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}) :
    SSet.pointShape.IsSpace F ↔ SSet.KanComplex (F.obj (op ⟨⟨⟩⟩)) := by
  constructor
  · rintro ⟨h, -, -⟩
    obtain ⟨_, _, hP⟩ := h SSet.pointBoundary (MorphismProperty.ofHoms.mk ())
    exact (rlp_pointBoundary_iff F).1 hP
  · intro hK
    refine ⟨?_, fun _ _ _ hi ↦ hi.elim, fun _ _ _ hi ↦ hi.elim⟩
    rintro _ _ _ ⟨⟩
    exact ⟨inferInstance, inferInstance, (rlp_pointBoundary_iff F).2 hK⟩

/-- The constant presheaf on `Θ_0` at the non-Kan `Δ[1]` is not a `Θ_0`-space; fails for a
point shape with empty families, where every presheaf is a space.
Catalogue: ht-def-space-rezk. -/
theorem not_pointShape_isSpace_const_stdSimplex_one :
    ¬ SSet.pointShape.IsSpace
      ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (Δ[1] : SSet.{0})) :=
  fun ⟨h, _, _⟩ ↦ by
    obtain ⟨_, _, hP⟩ := h SSet.pointBoundary (MorphismProperty.ofHoms.mk ())
    exact not_kanComplex_stdSimplex_one ((rlp_pointBoundary_iff _).1 hP)

/-- The constant bisimplicial set at the non-Kan `Δ[1]` is not a `Θ_1`-space; fails for a
`Θ_1` shape without its boundary inclusions.
Catalogue: ht-def-space-rezk. -/
theorem not_deltaShape_isSpace_const_stdSimplex_one :
    ¬ SSet.deltaShape.IsSpace
      ((Functor.const _).obj (Δ[1] : SSet.{0}) : SimplicialObject SSet.{0}) :=
  fun ⟨h, _, _⟩ ↦ by
    obtain ⟨_, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 0)
    exact not_kanComplex_stdSimplex_one (kanComplex_of_rlp_boundaryZero _ hi)

/-- The counit `π₁^* ι₀^* X ⟶ X` at `([m], [n])` is `X(1, ! : [n] ⟶ [0])`;
catches `π₂ ⊣ ι₀′` (the second factor) in place of `π₁ ⊣ ι₀`.
Catalogue: ht-con-1-0-adjunction-between-simplicial-and-bisimplicial-sets. -/
theorem bisimplicialAdjunction_counit (X : (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u)
    (m n : SimplexCategory) : (SimplexCategory.bisimplicialAdjunction.counit.app X).app
      (op (m, n)) = X.map (op ((𝟙 m, SimplexCategory.isTerminalZero.from n) : (m, n) ⟶ (m, ⦋0⦌))) :=
  rfl

/-- The unit `K ⟶ ι₀^* π₁^* K` is the identity; fails if `ι₀ π₁ ≠ 𝟭`.
Catalogue: ht-con-1-0-adjunction-between-simplicial-and-bisimplicial-sets. -/
theorem bisimplicialAdjunction_unit (K : SimplexCategoryᵒᵖ ⥤ Type u) (m : SimplexCategoryᵒᵖ) :
    (SimplexCategory.bisimplicialAdjunction.unit.app K).app m = 𝟙 (K.obj m) := by
  rw [← K.map_id]
  rfl

/-- `nerve(A)_{m,n} = Hom(Δ[m] × 𝕀[n], A)`; catches the factors swapped
(`Hom(𝕀[m] × Δ[n], A)`).
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem rezkNerve_obj_obj (A : SSet.{0}) (m n : ℕ) :
    ((SSet.rezkNerve.obj A).obj (op ⦋m⦌)).obj (op ⦋n⦌) =
      ((Δ[m] : SSet.{0}) ⊗ SSet.rezkCodiscreteSimplex.obj ⦋n⦌ ⟶ A) :=
  rfl

/-- `𝕀[1]` has an edge `1 ⟶ 0`: it is a groupoid, not `Δ[1]`; catches the
nerve of the poset `[n]` in place of the codiscrete groupoid.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem codiscreteSimplex_one_inverse_edge :
    ∃ σ : (SSet.rezkCodiscreteSimplex.obj ⦋1⦌) _⦋1⦌, σ.obj 0 = ⟨1⟩ ∧ σ.obj 1 = ⟨0⟩ :=
  ⟨ComposableArrows.mk₁ (X₀ := (⟨1⟩ : Codiscrete (Fin 2))) (X₁ := ⟨0⟩) (), rfl, rfl⟩

/-- `𝕀[0]` is a point: each set of simplices has at most one element; catches a functor not
sending `[0]` to the one-object groupoid.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem rezkCodiscreteSimplex_zero_subsingleton (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((SSet.rezkCodiscreteSimplex.obj ⦋0⦌).obj k) := by
  constructor
  intro x y
  change ComposableArrows (Codiscrete (Fin 1)) k.unop.len at x y
  have hobj : ∀ i, x.obj i = y.obj i := fun i ↦ by
    cases h₁ : x.obj i; cases h₂ : y.obj i; congr 1; exact Subsingleton.elim _ _
  exact CategoryTheory.Functor.ext hobj (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- `row₀ X` at `[m]` is the vertex set `(X_m)_0`; catches the space `X_0` of objects in place
of the row of vertices.
Catalogue: ht-con-row0-functor-on-bisimplicial-sets-underlying-quasi-category. -/
theorem row0_obj_obj (X : SimplicialObject SSet.{u}) (m : ℕ) :
    (row0.obj X).obj (op ⦋m⦌) = (X.obj (op ⦋m⦌)).obj (op ⦋0⦌) :=
  rfl

/-- `row₀` preserves limits, in particular products; catches a `row₀` that is not computed
pointwise from evaluations.
Catalogue: ht-con-row0-functor-on-bisimplicial-sets-underlying-quasi-category. -/
theorem row0_preservesLimits :
    PreservesLimits (row0 : SimplicialObject SSet.{u} ⥤ SSet.{u}) := by
  unfold row0
  infer_instance

/-- For the bisimplicial set constant at `Δ[1]`, the `1`-simplices of `row₀` are in bijection
with `Fin 2`: they are the two vertices of `Δ[1]`. Catches the space `X_0` of objects in place
of the row of vertices, and the row at inner degree `1`: either gives the three `1`-simplices
of `Δ[1]`.
Catalogue: ht-con-row0-functor-on-bisimplicial-sets-underlying-quasi-category. -/
theorem row0_const_stdSimplex_one_equiv_fin_two :
    Nonempty ((row0.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{0}))).obj
      (op ⦋1⦌) ≃ Fin 2) :=
  ⟨SSet.stdSimplex.obj₀Equiv (n := 1)⟩

/-- `row₀` of the Rezk nerve of `A` is `A` again, levelwise up to bijection:
`Hom(Δ[m] × 𝕀[0], A) ≃ Hom(Δ[m], A) ≃ A_m`, as `𝕀[0]` is a point. Catches the space `X_0` of
objects in place of the row of vertices, which gives `Hom(𝕀[m], A)`.
Catalogue: ht-con-row0-functor-on-bisimplicial-sets-underlying-quasi-category. -/
theorem row0_rezkNerve_equiv (A : SSet.{0}) (m : ℕ) :
    Nonempty ((row0.obj (SSet.rezkNerve.obj A)).obj (op ⦋m⦌) ≃ A.obj (op ⦋m⦌)) := by
  have hI : ∀ {Y : SSet.{0}} (f g : Y ⟶ SSet.rezkCodiscreteSimplex.obj ⦋0⦌), f = g :=
    fun f g ↦ SSet.hom_ext fun k ↦ by
      ext y
      exact (rezkCodiscreteSimplex_zero_subsingleton k).elim _ _
  let t : (Δ[m] : SSet.{0}) ⟶ SSet.rezkCodiscreteSimplex.obj ⦋0⦌ :=
    SSet.const (ComposableArrows.mk₀ (⟨0⟩ : Codiscrete (Fin 1)))
  rw [row0_obj_obj, rezkNerve_obj_obj]
  exact ⟨Equiv.trans
    { toFun := fun f ↦ CartesianMonoidalCategory.lift (𝟙 _) t ≫ f
      invFun := fun g ↦ CartesianMonoidalCategory.fst _ _ ≫ g
      left_inv := fun f ↦ by
        dsimp only
        rw [← Category.assoc]
        conv_rhs => rw [← Category.id_comp f]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
        exact hI _ _
      right_inv := fun g ↦ by simp }
    SSet.yonedaEquiv⟩

section DiscreteNerve

/-! ### Discrete simplicial spaces

The discrete bisimplicial set of a simplicial set `K` has the constant simplicial set at `K_m`
as its `m`-th column. For the Kan fibrations and the trivial fibrations of simplicial sets it is
always Reedy fibrant, and it is a Segal object exactly when the inner horns of `K` have unique
fillers, which is the case of the nerve of a category. -/

open SSet.DiscreteBisimplicial

/-- The discrete bisimplicial set of any simplicial set is Reedy fibrant for the Kan
fibrations: all its matching maps are maps of constant simplicial sets. -/
theorem isReedyFibrantSpace_discreteSimplicial (K : SSet.{0}) :
    (discreteSimplicial K).IsReedyFibrantSpace :=
  fun _ _ i _ ↦ ⟨inferInstance, inferInstance, rlp_J_weightedLimFlipObjMap K i⟩

/-- For the Kan fibrations and the trivial fibrations, the discrete bisimplicial set of `K` is a
Segal object exactly when every inner horn `Λ[n, k] ⟶ K`, with `0 < k < n`, extends to exactly
one `n`-simplex of `K`. Unique fillers of boundaries, of outer horns or of the horns of one
dimension only would be different conditions on `K`. -/
theorem isSegalObject_discreteSimplicial_iff (K : SSet.{0}) :
    (discreteSimplicial K).IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp
        SSet.trivialFibrations ↔
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        Function.Bijective fun φ : (Δ[n + 2] : SSet.{0}) ⟶ K ↦ Λ[n + 2, k].ι ≫ φ := by
  constructor
  · intro h n k h0 hn
    obtain ⟨_, _, hT⟩ := h.2 _ (SSet.innerHornInclusions.intro k h0 hn)
    exact (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).1 hT
  · intro h
    refine ⟨isReedyFibrantSpace_discreteSimplicial K, ?_⟩
    rintro _ _ _ ⟨k, h0, hn⟩
    exact ⟨inferInstance, inferInstance,
      (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).2 (h _ k h0 hn)⟩

/-- The discrete bisimplicial set of the nerve of a category is a Segal object for the Kan
fibrations and the trivial fibrations of simplicial sets: a chain of composable arrows and a
composite for each of its inner faces come from exactly one longer chain. -/
theorem isSegalObject_discreteSimplicial_nerve (C : Type) [SmallCategory C] :
    (discreteSimplicial (nerve C)).IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp
      SSet.trivialFibrations :=
  (isSegalObject_discreteSimplicial_iff _).2 fun _ _ h0 hn ↦
    bijective_innerHorn_comp_nerve C h0 hn

/-- The discrete bisimplicial set of the inner horn `Λ[2, 1]` is Reedy fibrant but is not a
Segal object: the two composable edges of the horn have no composite in it, so the Segal map
from its `2`-simplices to its pairs of composable edges is not surjective. -/
theorem not_isSegalObject_discreteSimplicial_horn_two_one :
    (discreteSimplicial (Λ[2, 1] : SSet.{0})).IsReedyFibrantSpace ∧
      ¬ (discreteSimplicial (Λ[2, 1] : SSet.{0})).IsSegalObjectFor
        SSet.modelCategoryQuillen.J.rlp SSet.trivialFibrations :=
  ⟨isReedyFibrantSpace_discreteSimplicial _, fun h ↦ not_surjective_horn_two_one_comp
    ((isSegalObject_discreteSimplicial_iff _).1 h 0 1 (by decide) (by decide)).2⟩

/-- `const False` is not a Segal object when `F` is the isomorphisms and `T` is all maps: its
matching map `False ⟶ True` at `m = 0` is asked to lie in `F`, not in `T`. -/
theorem not_isSegalObject_constFalse_top :
    ¬ (constProp False).IsSegalObjectFor (isomorphisms Prop) ⊤ :=
  fun h ↦ not_isReedyFibrant_constFalse h.1

/-- For the Kan fibrations and the trivial fibrations, the discrete bisimplicial set of `K` is a
Rezk object exactly when it is a Segal object and every vertex of `K` is the source of exactly
one map from the coherent isomorphism to `K`. -/
theorem isRezkObject_discreteSimplicial_iff (K : SSet.{0}) :
    (discreteSimplicial K).IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp
        SSet.trivialFibrations ↔
      (discreteSimplicial K).IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp
          SSet.trivialFibrations ∧
        Function.Bijective fun φ : SSet.coherentIso.{0} ⟶ K ↦
          SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫ φ := by
  constructor
  · intro h
    obtain ⟨_, _, hT⟩ := h.2 _ (MorphismProperty.ofHoms.mk ())
    exact ⟨h.1, (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).1 hT⟩
  · rintro ⟨h, hb⟩
    refine ⟨h, ?_⟩
    rintro _ _ _ ⟨⟨⟩⟩
    exact ⟨inferInstance, inferInstance,
      (rlp_monomorphisms_weightedLimFlipObjMap_iff K _).2 hb⟩

/-- The discrete bisimplicial set of the coherent isomorphism, the nerve of the category with
two isomorphic objects, is a Segal object that is not a Rezk object: its identity and its
constant map at the source vertex are two maps from the coherent isomorphism with the same
source vertex. -/
theorem not_isRezkObject_discreteSimplicial_coherentIso :
    (discreteSimplicial SSet.coherentIso.{0}).IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp
        SSet.trivialFibrations ∧
      ¬ (discreteSimplicial SSet.coherentIso.{0}).IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp
        SSet.trivialFibrations :=
  ⟨isSegalObject_discreteSimplicial_nerve _, fun h ↦ not_injective_coherentIso_vertex_comp
    ((isRezkObject_discreteSimplicial_iff _).1 h).2.1⟩

/-- The discrete bisimplicial set of the nerve of a partial order is a Rezk object for the Kan
fibrations and the trivial fibrations of simplicial sets: it is a Segal object, and a partial
order has no isomorphisms but its identities, so its vertices are its maps from the coherent
isomorphism. -/
theorem isRezkObject_discreteSimplicial_nerve (P : Type) [PartialOrder P] :
    (discreteSimplicial (nerve P)).IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp
      SSet.trivialFibrations :=
  (isRezkObject_discreteSimplicial_iff _).2
    ⟨isSegalObject_discreteSimplicial_nerve P, bijective_coherentIso_vertex_comp_nerve P⟩

end DiscreteNerve

section SourceForm

/-! ### The Segal maps on `X_n`

The limit of a simplicial object `X` weighted by `Δ[n]` is `X_n`, so the Segal condition is a
condition on the maps `X_n ⟶ {Λ[n, k], X}` given by the simplicial operators of `X`. -/

universe v

open SSet.DiscreteBisimplicial

variable {ℳ : Type u} [Category.{v} ℳ]

/-- For a class `T` closed under isomorphisms, a Segal object is a Reedy fibrant simplicial
object `X` such that for all `n ≥ 2` and `0 < k < n` the limit of `X` weighted by the inner horn
`Λ[n, k]` exists and the map to it from `X_n`, given by the simplicial operators of `X` at the
simplices of the horn, lies in `T`. -/
theorem isSegalObject_iff_stdSimplexRestriction (F T : MorphismProperty ℳ) [T.RespectsIso]
    (X : SimplicialObject ℳ) :
    X.IsSegalObjectFor F T ↔ X.IsReedyFibrantFor F ∧
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        ∃ (_ : HasWeightedLimit (Λ[n + 2, k] : SSet.{0}) X),
          T (stdSimplexRestriction X Λ[n + 2, k].ι) := by
  refine and_congr Iff.rfl ⟨fun h n k h0 hn ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h _ (SSet.innerHornInclusions.intro k h0 hn)
    exact ⟨a, (weightedLimFlipObjMap_stdSimplex_iff X T _).1 c⟩
  · intro A B i hi
    cases hi with
    | @intro n k h0 hn =>
      obtain ⟨a, c⟩ := h n k h0 hn
      have b := hasWeightedLimit_stdSimplex X (n + 2)
      exact ⟨a, b, (weightedLimFlipObjMap_stdSimplex_iff X T _).2 c⟩

/-- The source's notion: for the fibrations and the trivial fibrations of a model category, a
Segal object is a Reedy fibrant simplicial object `X` whose maps `X_n ⟶ {Λ[n, k], X}`, for
`n ≥ 2` and `0 < k < n`, exist and are at once fibrations and weak equivalences. -/
theorem isSegalObject_fibrations_trivialFibrations_iff [ModelCategory ℳ]
    (X : SimplicialObject ℳ) :
    X.IsSegalObject ↔ X.IsReedyFibrant ∧
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        ∃ (_ : HasWeightedLimit (Λ[n + 2, k] : SSet.{0}) X),
          Fibration (stdSimplexRestriction X Λ[n + 2, k].ι) ∧
            WeakEquivalence (stdSimplexRestriction X Λ[n + 2, k].ι) := by
  refine (isSegalObject_iff_stdSimplexRestriction (fibrations ℳ) (trivialFibrations ℳ) X).trans ?_
  refine and_congr Iff.rfl (forall₄_congr fun n k h0 hn ↦ exists_congr fun _ ↦ ?_)
  exact mem_trivialFibrations_iff _

/-- For a class `F` closed under isomorphisms, a simplicial object `X` is Reedy fibrant exactly
when for every `m ≥ 0` its `m`-th matching object, the limit of `X` weighted by `∂Δ[m]`, exists
and the matching map to it from `X_m`, given by the simplicial operators of `X` at the simplices
of the boundary, lies in `F`. -/
theorem isReedyFibrant_iff_stdSimplexRestriction (F : MorphismProperty ℳ) [F.RespectsIso]
    (X : SimplicialObject ℳ) :
    X.IsReedyFibrantFor F ↔ ∀ m : ℕ, ∃ (_ : HasWeightedLimit (∂Δ[m] : SSet.{0}) X),
      F (stdSimplexRestriction X (SSet.boundary.{0} m).ι) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} m)
    exact ⟨a, (weightedLimFlipObjMap_stdSimplex_iff X F _).1 c⟩
  · intro A B i hi
    cases hi with
    | mk m =>
      obtain ⟨a, c⟩ := h m
      have b := hasWeightedLimit_stdSimplex X m
      exact ⟨a, b, (weightedLimFlipObjMap_stdSimplex_iff X F _).2 c⟩

/-- The source's notion: for the fibrations of a model category, a simplicial object `X` is
Reedy fibrant exactly when all its matching maps `X_m ⟶ M_m X` exist and are fibrations. -/
theorem isReedyFibrant_fibrations_iff [ModelCategory ℳ] (X : SimplicialObject ℳ) :
    X.IsReedyFibrant ↔ ∀ m : ℕ,
      ∃ (_ : HasWeightedLimit (∂Δ[m] : SSet.{0}) X),
        Fibration (stdSimplexRestriction X (SSet.boundary.{0} m).ι) := by
  refine (isReedyFibrant_iff_stdSimplexRestriction (fibrations ℳ) X).trans ?_
  exact forall_congr' fun m ↦ exists_congr fun _ ↦ (fibration_iff _).symm

/-- For a class `T` closed under isomorphisms, a Rezk object is a Segal object `X` such that
the limit of `X` weighted by the coherent isomorphism `𝕀` exists and its projection
`{𝕀, X} ⟶ X_0` at the source vertex of `𝕀` lies in `T`. -/
theorem isRezkObject_iff_weightedLimObjObjπ (F T : MorphismProperty ℳ) [T.RespectsIso]
    (X : SimplicialObject ℳ) :
    X.IsRezkObjectFor F T ↔ X.IsSegalObjectFor F T ∧
      ∃ (_ : HasWeightedLimit SSet.coherentIso.{0} X),
        T (SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₀) := by
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h _ (MorphismProperty.ofHoms.mk ())
    exact ⟨b, (weightedLimFlipObjMap_yonedaEquiv_symm_iff X T _).1 c⟩
  · intro A B i hi
    cases hi with
    | mk _ =>
      obtain ⟨b, c⟩ := h
      have a := hasWeightedLimit_stdSimplex X 0
      exact ⟨a, b, (weightedLimFlipObjMap_yonedaEquiv_symm_iff X T _).2 c⟩

/-- The source's notion: for the fibrations and the trivial fibrations of a model category, a
Rezk object is a Segal object `X` whose map `{𝕀, X} ⟶ X_0`, the projection at the source vertex
of the coherent isomorphism, exists and is at once a fibration and a weak equivalence. -/
theorem isRezkObject_fibrations_trivialFibrations_iff [ModelCategory ℳ]
    (X : SimplicialObject ℳ) :
    X.IsRezkObject ↔ X.IsSegalObject ∧
        ∃ (_ : HasWeightedLimit SSet.coherentIso.{0} X),
          Fibration (SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₀) ∧
            WeakEquivalence (SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₀) := by
  refine (isRezkObject_iff_weightedLimObjObjπ (fibrations ℳ) (trivialFibrations ℳ) X).trans ?_
  exact and_congr Iff.rfl (exists_congr fun _ ↦ mem_trivialFibrations_iff _)

/-- The automorphism of the coherent isomorphism `𝕀` that exchanges its two vertices: the nerve
of the endofunctor of the walking isomorphism given by the inverse isomorphism. -/
def coherentIsoSwap : SSet.coherentIso.{0} ⟶ SSet.coherentIso.{0} :=
  nerveMap (WalkingIso.fromIso WalkingIso.iso.{0}.symm)

/-- The condition on the map `{𝕀, X} ⟶ X_0` does not depend on the inclusion `Δ[0] ⟶ 𝕀` used:
for a class `T` closed under isomorphisms, the projection at the target vertex of `𝕀` lies in
`T` exactly when the projection at the source vertex does, because the two differ by the
automorphism of `{𝕀, X}` induced by the swap of `𝕀`. -/
theorem weightedLimObjObjπ_coherentIso_x₁_iff (T : MorphismProperty ℳ) [T.RespectsIso]
    (X : SimplicialObject ℳ) [HasWeightedLimit SSet.coherentIso.{0} X] :
    T (SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₁) ↔
      T (SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₀) := by
  have hx : coherentIsoSwap.app (op ⦋0⦌) SSet.coherentIso.x₀ = SSet.coherentIso.x₁ :=
    nerveMap_app_mk₀ _ _
  have hSS : WalkingIso.fromIso WalkingIso.iso.{0}.symm ⋙
      WalkingIso.fromIso WalkingIso.iso.{0}.symm = 𝟭 _ :=
    Functor.ext (fun x ↦ by induction x <;> rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hs : coherentIsoSwap ≫ coherentIsoSwap = 𝟙 _ := by
    ext n x : 4
    exact congrArg (fun S ↦ (x : ComposableArrows WalkingIso.{0} n.unop.len) ⋙ S) hSS
  have h : Functor.weightedLimFlipObjMap coherentIsoSwap X ≫
      SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₀ =
      SSet.coherentIso.{0}.weightedLimObjObjπ X SSet.coherentIso.x₁ := by
    rw [Functor.weightedLimObjObjMap_π, hx]
  have hiso : IsIso (Functor.weightedLimFlipObjMap coherentIsoSwap X) :=
    ⟨Functor.weightedLimFlipObjMap coherentIsoSwap X, by
      rw [Functor.weightedLimFlipObjMap_comp, hs, Functor.weightedLimFlipObjMap_id], by
      rw [Functor.weightedLimFlipObjMap_comp, hs, Functor.weightedLimFlipObjMap_id]⟩
  rw [← h, T.cancel_left_of_respectsIso]

/-- Either inclusion `Δ[0] ⟶ 𝕀` gives the same notion of Rezk object: for a class `T` closed
under isomorphisms, a Rezk object is a Segal object `X` that is local for the inclusion of the
target vertex `x₁` of `𝕀`, where the definition takes the source vertex `x₀`. -/
theorem isRezkObject_iff_isWeightedLocal_x₁ (F T : MorphismProperty ℳ) [T.RespectsIso]
    (X : SimplicialObject ℳ) :
    X.IsRezkObjectFor F T ↔ X.IsSegalObjectFor F T ∧
      Functor.IsWeightedLocal T
        (.ofHoms fun _ : Unit ↦ SSet.yonedaEquiv.symm SSet.coherentIso.x₁.{0}) X := by
  rw [isRezkObject_iff_weightedLimObjObjπ]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · intro A B i hi
    cases hi with
    | mk _ =>
      obtain ⟨b, c⟩ := h
      have a := hasWeightedLimit_stdSimplex X 0
      exact ⟨a, b, (weightedLimFlipObjMap_yonedaEquiv_symm_iff X T _).2
        ((weightedLimObjObjπ_coherentIso_x₁_iff T X).2 c)⟩
  · obtain ⟨a, b, c⟩ := h _ (MorphismProperty.ofHoms.mk ())
    exact ⟨b, (weightedLimObjObjπ_coherentIso_x₁_iff T X).1
      ((weightedLimFlipObjMap_yonedaEquiv_symm_iff X T _).1 c)⟩

end SourceForm

section InModelCategories

/-! ### The notions in model categories -/

/-- Either inclusion of a vertex in the walking isomorphism gives the same Rezk objects: being a
Rezk object is being a Segal object local for the inclusion of the target vertex. -/
theorem isRezkObject_iff_target_vertex {ℳ : Type u} [Category.{0} ℳ] [ModelCategory ℳ]
    (X : SimplicialObject ℳ) :
    X.IsRezkObject ↔ X.IsSegalObject ∧ Functor.IsWeightedLocal (trivialFibrations ℳ)
      (.ofHoms fun _ : Unit ↦ SSet.yonedaEquiv.symm SSet.coherentIso.x₁.{0}) X :=
  isRezkObject_iff_isWeightedLocal_x₁ (fibrations ℳ) (trivialFibrations ℳ) X

section Propositions

attribute [local instance] SSet.SetValued.isoFib

/-- When the fibrations are the isomorphisms, the constant proposition `False` is not Reedy
fibrant, so neither a Segal nor a Rezk object: its matching map at `0` is `False ⟶ True`. -/
theorem not_reedy_constFalse_isoFib :
    ¬ (constProp False).IsReedyFibrant ∧ ¬ (constProp False).IsSegalObject ∧
      ¬ (constProp False).IsRezkObject :=
  ⟨not_isReedyFibrant_constFalse, fun h ↦ not_isReedyFibrant_constFalse h.1,
    fun h ↦ not_isReedyFibrant_constFalse h.1.1⟩

/-- When the fibrations are the isomorphisms, the constant proposition `True` is a Rezk
object. -/
theorem isRezkObject_constTrue_isoFib : (constProp True).IsRezkObject := by
  have hT : ∀ {a b : Prop} (f : a ⟶ b), IsIso f → trivialFibrations Prop f :=
    fun f hf ↦ ⟨hf, trivial⟩
  exact ⟨⟨isReedyFibrant_constTrue,
      fun _ _ _ _ ↦ ⟨inferInstance, inferInstance,
        hT _ (isIso_prop _ fun _ ↦ weightedLim_constTrue _)⟩⟩,
    fun _ _ _ _ ↦ ⟨inferInstance, inferInstance,
      hT _ (isIso_prop _ fun _ ↦ weightedLim_constTrue _)⟩⟩

end Propositions

section SetsSurjections

attribute [local instance] SSet.SetValued.surjFib

open SSet.SetValued

/-- With the surjections as fibrations of sets, the indiscrete simplicial set on two vertices is
a Rezk object: boundaries and inner horns in it have fillers, and every vertex is the source of
an isomorphism. -/
theorem isRezkObject_indiscrete_surjFib :
    SimplicialObject.IsRezkObject (ℳ := Type) (indiscrete Bool) := by
  have key : ∀ {A B : SSet.{0}} (i : A ⟶ B),
      Function.Surjective (fun φ : B ⟶ indiscrete Bool ↦ i ≫ φ) →
        ∃ (_ : HasWeightedLimit A (indiscrete Bool)) (_ : HasWeightedLimit B (indiscrete Bool)),
          epimorphisms Type (Functor.weightedLimFlipObjMap i (indiscrete Bool)) := fun i h ↦
    ⟨hasWeightedLimit _, hasWeightedLimit _,
      (weightedLimFlipObjMap_iff _ _ i).2 ((epi_iff_surjective _).2 h)⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ _ _ ⟨m⟩
    exact key _ (surjective_subcomplex_comp_indiscrete Bool _)
  · rintro _ _ _ ⟨k, h0, hn⟩
    obtain ⟨a, b, c⟩ := key _ (surjective_subcomplex_comp_indiscrete Bool (Λ[_, k]))
    exact ⟨a, b, c, trivial⟩
  · rintro _ _ _ ⟨⟨⟩⟩
    obtain ⟨a, b, c⟩ := key _ (surjective_coherentIso_comp_indiscrete Bool)
    exact ⟨a, b, c, trivial⟩

/-- With the surjections as fibrations of sets, the constant simplicial set on two points is not
Reedy fibrant: its matching map at `0` is surjective, but no edge joins the two vertices, so the
one at `1` is not. -/
theorem not_isReedyFibrant_constBool_surjFib :
    ¬ SimplicialObject.IsReedyFibrant (ℳ := Type)
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool) := by
  intro h
  obtain ⟨_, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 1)
  exact not_surjective_boundary_one_comp_const
    ((epi_iff_surjective _).1 ((weightedLimFlipObjMap_iff _ (epimorphisms Type) _).1 hi))

end SetsSurjections

section SetsBijections

attribute [local instance] SSet.SetValued.isoWeq

open SSet.SetValued SSet.DiscreteBisimplicial

/-- With the bijections as weak equivalences and all maps as fibrations of sets, every
simplicial set is Reedy fibrant. -/
theorem isReedyFibrant_isoWeq (K : SSet.{0}) : SimplicialObject.IsReedyFibrant (ℳ := Type) K :=
  fun _ _ _ _ ↦ ⟨hasWeightedLimit _, hasWeightedLimit _, trivial⟩

/-- With the bijections as weak equivalences of sets, a simplicial set is a Segal object exactly
when each of its inner horns has one and only one filler. -/
theorem isSegalObject_isoWeq_iff (K : SSet.{0}) :
    SimplicialObject.IsSegalObject (ℳ := Type) K ↔
      ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
        Function.Bijective fun φ : (Δ[n + 2] : SSet.{0}) ⟶ K ↦ Λ[n + 2, k].ι ≫ φ := by
  constructor
  · intro h n k h0 hn
    obtain ⟨_, _, hT⟩ := h.2 _ (SSet.innerHornInclusions.intro k h0 hn)
    exact (isIso_iff_bijective _).1
      ((weightedLimFlipObjMap_iff _ (isomorphisms Type) _).1 hT.2)
  · intro h
    refine ⟨isReedyFibrant_isoWeq K, ?_⟩
    rintro _ _ _ ⟨k, h0, hn⟩
    exact ⟨hasWeightedLimit _, hasWeightedLimit _, trivial,
      (weightedLimFlipObjMap_iff _ (isomorphisms Type) _).2
        ((isIso_iff_bijective _).2 (h _ k h0 hn))⟩

/-- With the bijections as weak equivalences of sets, the nerve of a category is a Segal
object. -/
theorem isSegalObject_nerve_isoWeq (C : Type) [SmallCategory C] :
    SimplicialObject.IsSegalObject (ℳ := Type) (nerve C) :=
  (isSegalObject_isoWeq_iff _).2 fun _ _ h0 hn ↦ bijective_innerHorn_comp_nerve C h0 hn

/-- With the bijections as weak equivalences of sets, the inner horn `Λ[2, 1]` is Reedy fibrant
and is not a Segal object: its two composable edges have no composite. -/
theorem not_isSegalObject_horn_isoWeq :
    SimplicialObject.IsReedyFibrant (ℳ := Type) (Λ[2, 1] : SSet.{0}) ∧
      ¬ SimplicialObject.IsSegalObject (ℳ := Type) (Λ[2, 1] : SSet.{0}) :=
  ⟨isReedyFibrant_isoWeq _, fun h ↦ not_surjective_horn_two_one_comp
    ((isSegalObject_isoWeq_iff _).1 h 0 1 (by decide) (by decide)).2⟩

/-- With the bijections as weak equivalences of sets, the nerve of a partial order is a Rezk
object: a partial order has no isomorphisms but the identities. -/
theorem isRezkObject_nerve_isoWeq (P : Type) [PartialOrder P] :
    SimplicialObject.IsRezkObject (ℳ := Type) (nerve P) := by
  refine ⟨isSegalObject_nerve_isoWeq P, ?_⟩
  rintro _ _ _ ⟨⟨⟩⟩
  exact ⟨hasWeightedLimit _, hasWeightedLimit _, trivial,
    (weightedLimFlipObjMap_iff _ (isomorphisms Type) _).2
      ((isIso_iff_bijective _).2 (bijective_coherentIso_vertex_comp_nerve P))⟩

/-- With the bijections as weak equivalences of sets, the inner horn `Λ[2, 1]` has no isomorphism
but identities and is still no Rezk object, as it is no Segal object. -/
theorem not_isRezkObject_horn_isoWeq :
    Function.Bijective (fun φ : SSet.coherentIso.{0} ⟶ (Λ[2, 1] : SSet.{0}) ↦
        SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫ φ) ∧
      ¬ SimplicialObject.IsRezkObject (ℳ := Type) (Λ[2, 1] : SSet.{0}) :=
  ⟨bijective_coherentIso_vertex_comp_horn, fun h ↦ not_isSegalObject_horn_isoWeq.2 h.1⟩

/-- With the bijections as weak equivalences of sets, the nerve of the walking isomorphism is a
Segal object that is not a Rezk object. -/
theorem not_isRezkObject_coherentIso_isoWeq :
    SimplicialObject.IsSegalObject (ℳ := Type) SSet.coherentIso.{0} ∧
      ¬ SimplicialObject.IsRezkObject (ℳ := Type) SSet.coherentIso.{0} := by
  refine ⟨isSegalObject_nerve_isoWeq _, fun h ↦ not_injective_coherentIso_vertex_comp ?_⟩
  obtain ⟨_, _, hT⟩ := h.2 _ (MorphismProperty.ofHoms.mk ())
  exact ((isIso_iff_bijective _).1
    ((weightedLimFlipObjMap_iff _ (isomorphisms Type) _).1 hT.2)).1

end SetsBijections

section KanQuillen

open SSet.DiscreteBisimplicial

/-- In any model structure on simplicial sets with the Kan fibrations as fibrations and the maps
lifting against monomorphisms as trivial fibrations, the notions are the ones above for these
two classes. So the discrete bisimplicial set of a nerve is a Segal object, that of `Λ[2, 1]`
is Reedy fibrant and not Segal, and that of the walking isomorphism is Segal and not Rezk. -/
theorem model_structure_simplicialSets [ModelCategory SSet.{0}]
    (hF : fibrations SSet.{0} = SSet.modelCategoryQuillen.J.rlp)
    (hT : trivialFibrations SSet.{0} = SSet.trivialFibrations) :
    (∀ (C : Type) [SmallCategory C], (discreteSimplicial (nerve C)).IsSegalObject) ∧
      ((discreteSimplicial (Λ[2, 1] : SSet.{0})).IsReedyFibrant ∧
        ¬ (discreteSimplicial (Λ[2, 1] : SSet.{0})).IsSegalObject) ∧
      ((discreteSimplicial SSet.coherentIso.{0}).IsSegalObject ∧
        ¬ (discreteSimplicial SSet.coherentIso.{0}).IsRezkObject) := by
  simp only [SimplicialObject.IsRezkObject, SimplicialObject.IsSegalObject,
    SimplicialObject.IsReedyFibrant, hF, hT]
  exact ⟨fun C _ ↦ isSegalObject_discreteSimplicial_nerve C,
    not_isSegalObject_discreteSimplicial_horn_two_one,
    not_isRezkObject_discreteSimplicial_coherentIso⟩

end KanQuillen

end InModelCategories

end CategoryTheory.SimplicialObject.SegalSpaceSanity
