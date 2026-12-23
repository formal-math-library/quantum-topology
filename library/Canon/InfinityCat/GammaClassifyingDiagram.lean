import Canon.HigherCat.AlgGamma
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.CoCartesianSections

/-!
# The `Γ`-object of simplicial spaces of a fibration over pointed finite sets

A symmetric monoidal infinity-category is given by a coCartesian fibration over `N(Fin_*)` or by
a functor from Segal's category `Γ` to complete Segal spaces.  To pass from the first form to
the second, the value at `⟨m⟩` is taken to be the classifying diagram of the coCartesian sections
over the pointed maps out of `⟨m⟩`: such a section is determined by its value at the identity,
and precomposition makes them strictly functorial in `⟨m⟩`.

## Main definitions

* `InfinityCat.classifyingSegalSpace`: the classifying diagram as a functor.
* `InfinityCat.gammaSections q`: the strict diagram of the coCartesian sections of `q`.
* `InfinityCat.gammaClassifyingDiagram q`: the `Γ`-object in simplicial spaces of `q`.
* `InfinityCat.gammaClassifyingDiagram.toUnderlying q`: its comparison at `⟨1⟩` with the
  classifying diagram of the infinity-category underlying `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- The map to `N(Fin_*)` that sends a pointed map out of `⟨m⟩` to its target. -/
def gammaUnderForget (m : HigherCat.SegalGamma) : gammaUnder.{u}.obj (op m) ⟶ NFin.{u} :=
  nerveMap (Under.forget (FinPtd.ofGamma.{u}.obj m))

/-- Precomposition with a pointed map keeps the targets. -/
theorem gammaUnder_map_forget {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    gammaUnder.{u}.map f.op ≫ gammaUnderForget m = gammaUnderForget m' :=
  rfl

/-- The targets, with the point as parameter. -/
abbrev gammaUnderTarget (m : HigherCat.SegalGamma) :
    gammaUnder.{u}.obj (op m) ⊗ 𝟙_ SSet.{u} ⟶ NFin.{u} :=
  fst _ _ ≫ gammaUnderForget m

/-- Precomposition with a pointed map keeps the targets with parameters. -/
theorem whiskerRight_gammaUnderTarget {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    gammaUnder.{u}.map f.op ▷ 𝟙_ SSet.{u} ≫ gammaUnderTarget m = gammaUnderTarget m' := by
  rw [gammaUnderTarget, whiskerRight_fst_assoc, gammaUnder_map_forget]

variable (q : C ⟶ NFin.{u})

/-- The map that precomposition with a pointed map induces on coCartesian sections. -/
noncomputable def gammaSectionsMap {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    (coCartesianSections q (gammaUnderTarget m) : SSet.{u}) ⟶
      coCartesianSections q (gammaUnderTarget m') :=
  coCartesianSectionsRestrict q (gammaUnderTarget m) (gammaUnder.{u}.map f.op) ≫
    Subcomplex.homOfLE (le_of_eq (by rw [whiskerRight_gammaUnderTarget]))

/-- The map on sections is precomposition. -/
theorem gammaSectionsMap_ι {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    gammaSectionsMap q f ≫ (coCartesianSections q (gammaUnderTarget m')).ι =
      (coCartesianSections q (gammaUnderTarget m)).ι ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app C ▷ 𝟙_ SSet.{u} :=
  rfl

/-- The diagram, strictly functorial on Segal's category, of the coCartesian sections of
`q : C ⟶ N(Fin_*)` over the pointed maps out of `⟨m⟩`. -/
noncomputable def gammaSections : HigherCat.SegalGamma ⥤ SSet.{u} where
  obj m := coCartesianSections q (gammaUnderTarget m)
  map f := gammaSectionsMap q f
  map_id m := by
    rw [← cancel_mono (coCartesianSections q (gammaUnderTarget m)).ι, gammaSectionsMap_ι,
      op_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app,
      id_whiskerRight, Category.comp_id, Category.id_comp]
  map_comp {m m' m''} f g := by
    rw [← cancel_mono (coCartesianSections q (gammaUnderTarget m'')).ι, Category.assoc,
      gammaSectionsMap_ι, gammaSectionsMap_ι, reassoc_of% (gammaSectionsMap_ι q f),
      op_comp, CategoryTheory.Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app,
      comp_whiskerRight]

/-- The classifying diagram as a functor to simplicial spaces indexed by one direction: the
complete Segal space of an infinity-category, functorial in it.

See more: lurie-classification-tft-cobordism-hypothesis p.27
See more: rezk-model-homotopy-theory p.8
Convention: it is the existing classifying diagram, re-indexed by the multi-indices of length one; defined for every simplicial set. -/
noncomputable def classifyingSegalSpace :
    SSet.{u} ⥤ HigherCat.NUpleSimplicialSpace.{u} 1 where
  obj X := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ classifyingDiagram X
  map φ := Functor.whiskerLeft _ (classifyingDiagramMap φ)
  map_id X := by
    refine NatTrans.ext (funext fun K => ?_)
    exact (congrArg coreMap (CategoryTheory.Functor.map_id _ _)).trans (coreMap_id _)
  map_comp φ ψ := by
    refine NatTrans.ext (funext fun K => ?_)
    exact (congrArg coreMap (CategoryTheory.Functor.map_comp _ _ _)).trans (coreMap_comp _ _)

/-- The `Γ`-object in simplicial spaces of a map `q : C ⟶ N(Fin_*)`: its value at `⟨m⟩` is the
classifying diagram of the infinity-category of coCartesian sections of `q` over the pointed
maps out of `⟨m⟩`, and a pointed map acts by precomposition.  For a symmetric monoidal
infinity-category `q` it is the same symmetric monoidal infinity-category, presented by a
functor on Segal's category with values in complete Segal spaces.

See more: lurie-ha p.169
See more: lurie-classification-tft-cobordism-hypothesis p.27
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the strict functor of Γ given by the fibration is read as coCartesian sections over the slices, equivalent to the fibres; defined for every map to N(Fin_*), the source's case being a symmetric monoidal infinity-category. -/
noncomputable def gammaClassifyingDiagram :
    HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} 1 :=
  gammaSections q ⋙ classifyingSegalSpace

/-- The identity of `⟨1⟩`, as a pointed map out of `⟨1⟩`. -/
abbrev gammaUnderId : (gammaUnder.{u}.obj (op ((1 : ℕ) : HigherCat.SegalGamma))) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj ((1 : ℕ) : HigherCat.SegalGamma))))

/-- The value of a section at the identity of `⟨1⟩` lies over `⟨1⟩`. -/
theorem eval_gammaUnderId_comp :
    coCartesianSectionsEval q (gammaUnderTarget ((1 : ℕ) : HigherCat.SegalGamma)) gammaUnderId ≫
      q = SSet.const (NFin.pt.{u} 1) := by
  rw [coCartesianSectionsEval_comp, gammaUnderTarget, ← Category.assoc, lift_fst, SSet.const_comp]
  rfl

/-- The evaluation of sections over the pointed maps out of `⟨1⟩` at its identity, into the
underlying infinity-category. -/
noncomputable def gammaSections.toUnderlying :
    (gammaSections q).obj ((1 : ℕ) : HigherCat.SegalGamma) ⟶ (underlying q : SSet.{u}) :=
  Subcomplex.lift
    (coCartesianSectionsEval q (gammaUnderTarget ((1 : ℕ) : HigherCat.SegalGamma)) gammaUnderId)
    (range_le_fibre q _ _ (eval_gammaUnderId_comp q))

/-- The comparison map of the value at `⟨1⟩` of the `Γ`-object of `q` with the classifying
diagram of the infinity-category underlying `q`: evaluation of sections at the identity.

See more: lurie-htt p.234
Convention: the source's evaluation of coCartesian sections at a vertex, passed to classifying diagrams; an equivalence for coCartesian fibrations, which is not part of the definition. -/
noncomputable def gammaClassifyingDiagram.toUnderlying :
    (gammaClassifyingDiagram q).obj ((1 : ℕ) : HigherCat.SegalGamma) ⟶
      classifyingSegalSpace.obj (underlying q : SSet.{u}) :=
  classifyingSegalSpace.map (gammaSections.toUnderlying q)

end InfinityCat
