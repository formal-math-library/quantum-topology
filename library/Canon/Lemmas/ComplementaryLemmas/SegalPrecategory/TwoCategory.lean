import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.ActionCategory

/-!
# Segal 2-categories given by simplicial monoids

* `isSegalNCategory_twoPrecategory`: a map of simplicial monoids gives a Segal `2`-category if the
  restrictions of families to boundaries are isofibrations and the restrictions to inner horns are
  fully faithful and surjective on objects.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.DiscreteBisimplicial SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

universe v u in
/-- Classes of maps defined by a right lifting property are closed under isomorphisms. -/
theorem respectsIso_rlp {𝒜 : Type u} [Category.{v} 𝒜] (T : MorphismProperty 𝒜) :
    T.rlp.RespectsIso :=
  inferInstance

/-- The fibrations of Segal precategories. -/
def fibrations : MorphismProperty Precategory := (segalNModel 1).fib

/-- The trivial fibrations of Segal precategories. -/
def trivialFibrations : MorphismProperty Precategory := (segalNModel 1).trivFib

instance : fibrations.RespectsIso := respectsIso_rlp _

instance : trivialFibrations.RespectsIso := respectsIso_rlp _

/-- A levelwise discrete Segal precategory with one simplex in each degree is a point. -/
def isTerminalOfUnique (K : SSet.{0}) [∀ m, Unique (K.obj m)] :
    IsTerminal (levelwiseDiscrete.obj K) :=
  IsTerminal.ofUniqueHom
    (fun B ↦ ObjectProperty.homMk
      { app m := { app l := TypeCat.ofHom fun _ ↦ (default : K.obj m)
                   naturality _ _ _ := by ext; exact Subsingleton.elim (α := K.obj _) _ _ }
        naturality _ _ _ := SSet.hom_ext fun _ ↦ by
          ext
          exact Subsingleton.elim (α := K.obj _) _ _ })
    fun _ _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ by
      ext
      exact Subsingleton.elim (α := K.obj _) _ _))

/-- The point is terminal. -/
def isTerminalPoint : IsTerminal point :=
  have (m : SimplexCategoryᵒᵖ) : Unique (((Functor.const SimplexCategoryᵒᵖ).obj PUnit).obj m) :=
    inferInstanceAs (Unique PUnit)
  isTerminalOfUnique ((Functor.const SimplexCategoryᵒᵖ).obj PUnit)

/-- The nerve of the action category of a homomorphism of trivial monoids has one simplex in each
degree. -/
abbrev uniqueNerveAction {M Z : Type} [AddCommMonoid M] [AddCommMonoid Z] [Subsingleton M]
    [Subsingleton Z] (δ : M →+ Z) (m : SimplexCategoryᵒᵖ) :
    Unique ((nerve (ActionCat δ)).obj m) where
  default := (Functor.const _).obj ⟨0⟩
  uniq _ := ActionCat.functor_ext (fun _ ↦ Subsingleton.elim _ _) fun _ ↦ Subsingleton.elim _ _

variable {C C' : SimplicialObject AddCommMonCat.{0}} (δ : C ⟶ C')

/-- The Segal `2`-precategory given by a map of simplicial monoids that are trivial in degree
`0`. -/
def twoPrecategory [Subsingleton (C.obj (op ⦋0⦌))] [Subsingleton (C'.obj (op ⦋0⦌))] :
    (segalNModel 2).obj :=
  ⟨actionSpace δ, PUnit, by
    have := uniqueNerveAction (δ.app (op ⦋0⦌)).hom
    exact ⟨(isTerminalOfUnique (nerve (ActionCat (δ.app (op ⦋0⦌)).hom))).uniqueUpToIso
      isTerminalPoint⟩⟩

/-- A map of simplicial monoids that are trivial in degree `0` gives a Segal `2`-category if the
restrictions of families to boundaries are isofibrations and the restrictions to inner horns are
fully faithful and surjective on objects. -/
theorem isSegalNCategory_twoPrecategory [Subsingleton (C.obj (op ⦋0⦌))]
    [Subsingleton (C'.obj (op ⦋0⦌))]
    (hb : ∀ n : ℕ, (restrictFunctor δ (boundary.{0} n).ι).IsIsofibration)
    (hh : ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
      (restrictFunctor δ (horn.{0} (n + 2) k).ι).Full ∧
      (restrictFunctor δ (horn.{0} (n + 2) k).ι).Faithful ∧
      Function.Surjective (restrictFunctor δ (horn.{0} (n + 2) k).ι).obj) :
    IsSegalNCategory 2 (twoPrecategory δ) := by
  have hW (W : SSet.{0}) : HasWeightedLimit W (actionSpace δ) :=
    (isLimitActionCone δ W).hasWeightedLimit
  refine ⟨⟨(twoPrecategory δ).property, ?_, ?_⟩, fun m ↦ ?_⟩
  · rintro _ _ _ ⟨n⟩
    exact ⟨hW _, hW _, (weightedLimFlipObjMap_actionSpace_iff δ _ fibrations).2
      (fib_levelwiseDiscrete _ (hb n))⟩
  · rintro _ _ _ ⟨k, h0, hn⟩
    obtain ⟨h1, h2, h3⟩ := hh _ k h0 hn
    exact ⟨hW _, hW _, (weightedLimFlipObjMap_actionSpace_iff δ _ trivialFibrations).2
      (trivFib_levelwiseDiscrete _ h3)⟩
  · exact (isSegalNCategory_levelwiseDiscrete_iff _).2 fun _ _ h0 hn ↦
      bijective_innerHorn_comp_nerve _ h0 hn

end ComplementaryLemmas.SegalPrecategory
