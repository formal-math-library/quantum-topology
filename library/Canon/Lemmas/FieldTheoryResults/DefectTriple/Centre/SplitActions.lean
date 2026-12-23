/-
Actions restricted to families with one point, or one cube, in each member.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictedActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian

/-!
# Actions on an algebra as maps on split families

An action on `B` is determined by what it does on split families of colours of left modules and
on a part `E₁` of `E` towards which every object splits.  So restriction is an equivalence from
the actions on `B` to the inert-preserving maps on these that are `B` at the module colour
(Lurie, *Higher algebra*, 2.2.4.9).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsInertPreserving`, `FieldTheoryResults.DefectTriple.splitActions`.
* `FieldTheoryResults.DefectTriple.exists_splitActions_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (E₁ : E.Subcomplex)

/-- The inclusion of the split families and the part `E₁`. -/
abbrev splitPartInclusion :
    nerve SplitFamily.{u} ⊗ (E₁ : SSet.{u}) ⟶ nerve ModuleFamily.{u} ⊗ E :=
  nerveMap splitInclusion.{u} ⊗ₘ E₁.ι

/-- The part `E₁` at the module colour. -/
abbrev moduleColourInclusion :
    (E₁ : SSet.{u}) ⟶ nerve SplitFamily.{u} ⊗ (E₁ : SSet.{u}) :=
  partColour (E₁ : SSet.{u}) (nerveEquiv.symm moduleColour.{u})

/-- A map on split families and `E₁` preserves inert edges when it sends pairs of edges that are
coCartesian among all families to coCartesian edges. -/
def IsInertPreserving (g : nerve SplitFamily.{u} ⊗ (E₁ : SSet.{u}) ⟶ V) : Prop :=
  ∀ (e : (nerve SplitFamily.{u}) _⦋1⦌) (e' : (E₁ : SSet.{u}) _⦋1⦌),
    IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e) →
      IsCoCartesianEdge p e'.1 → IsCoCartesianEdge q (g.app _ (e, e'))

/-- The inert-preserving maps on split families and `E₁` over the smash product that are `B` at
the module colour. -/
abbrev splitActions (B : E ⟶ V) :
    ((ihom (nerve SplitFamily.{u} ⊗ (E₁ : SSet.{u}))).obj V).Subcomplex :=
  relativeSections q (splitPartInclusion E₁ ≫ smashProj moduleEnvelope p)
    (IsInertPreserving p q E₁) (moduleColourInclusion E₁) (E₁.ι ≫ B)

/-- The counit of splitting on the split families. -/
def splitCounitOn : splitInclusion.{u} ⋙ split ⟶ 𝟭 SplitFamily.{u} where
  app X := ObjectProperty.homMk (splitCounit.app X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (splitCounit.naturality f.hom)

/-- Splitting the module colour into its points does nothing. -/
theorem mk₁_splitCounit_module :
    ComposableArrows.mk₁ (splitCounit.app ModuleFamily.module.{u}) =
      ComposableArrows.mk₁ (𝟙 ModuleFamily.module) := by
  have key : ∀ (ι : Fin 1 → Fin 1)
      (f : (⟨1, leftModuleOperad.Pair.mk 1 Set.univ, ι⟩ : ModuleFamily.{u}) ⟶
        ModuleFamily.module),
      f.1.1.map = (some : Fin 1 → _) → f.1.1.fibre = (fun i : Fin 1 => [i]) →
      f.1.2 = (some : Fin 1 → _) →
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 ModuleFamily.module.{u}) :=
    fun ι f h₁ h₂ h₃ => by
      obtain rfl : ι = fun _ => 0 := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
      exact congrArg ComposableArrows.mk₁ (ModuleFamily.hom_ext h₁ h₂ h₃)
  exact key _ _ rfl rfl (funext fun (_ : Fin 1) =>
    congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The homotopy that puts the points back into their members is constant at the module colour. -/
theorem lift_const_splitHomotopy :
    lift (SSet.const (nerveEquiv.symm ModuleFamily.module.{u})) (𝟙 Δ[1]) ≫
        nerveHomotopy splitCounit = SSet.const (nerveEquiv.symm ModuleFamily.module.{u}) := by
  refine SSet.yonedaEquiv.injective ((nerveHomotopy_component splitCounit _).trans
    (mk₁_splitCounit_module.trans (Eq.symm ?_)))
  exact (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
    (nerve ModuleFamily.{u}).map g.op (nerveEquiv.symm ModuleFamily.module.{u}))
      (Subsingleton.elim _ (SimplexCategory.σ 0))).trans (nerve.σ₀_mk₀_eq ModuleFamily.module.{u})

/-- The components of this homotopy are coCartesian. -/
theorem isCoCartesianEdge_splitHomotopy (x : (nerve ModuleFamily.{u}) _⦋0⦌) :
    IsCoCartesianEdge moduleEnvelope
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveHomotopy splitCounit)) :=
  (congrArg (IsCoCartesianEdge _) (nerveHomotopy_component splitCounit x)).mpr
    (isCoCartesianEdge_splitCounit _)

/-- Splitting keeps coCartesian edges. -/
theorem isCoCartesianEdge_nerveMap_split {e : (nerve ModuleFamily.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge moduleEnvelope e) :
    IsCoCartesianEdge moduleEnvelope ((nerveMap (split ⋙ splitInclusion)).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge _) (nerveMap_app_mk₁ (split ⋙ splitInclusion) f)).mpr
    (isCoCartesianEdge_split_map f he)

/-- **Transport.**  If every object of `E` splits towards `E₁`, restriction to split families and
`E₁` is an equivalence of the actions on an algebra and the inert-preserving maps that are the
algebra at the module colour. -/
theorem exists_splitActions_isEquivalence (hq : IsCoCartesianFibration q)
    (B : (FunTensor p q : SSet.{u}) _⦋0⦌) (σE : E ⟶ (E₁ : SSet.{u})) (H : E ⊗ Δ[1] ⟶ E)
    (H₁ : (E₁ : SSet.{u}) ⊗ Δ[1] ⟶ E₁) (hH₁ : H₁ ≫ E₁.ι = E₁.ι ▷ Δ[1] ≫ H)
    (hσ : ι₀ ≫ H = σE ≫ E₁.ι) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (σE.app _ e).1) :
    ∃ i : (algebraActions p q B : SSet.{u}) ⟶
        (splitActions p q E₁ ((homVertexEquiv E V).symm B.1) : SSet.{u}),
      i ≫ (splitActions p q E₁ ((homVertexEquiv E V).symm B.1)).ι =
          (algebraActions p q B).ι ≫ (MonoidalClosed.pre (splitPartInclusion E₁)).app V ∧
        IsEquivalence i := by
  have : Mono (nerveMap splitInclusion.{u}) := mono_nerveMap_ι _
  exact exists_restrictedActions_isEquivalence p q (nerveMap splitInclusion.{u})
    (nerveEquiv.symm moduleColour) E₁.ι hq B (nerveMap split) (nerveHomotopy splitCounit)
    (nerveHomotopy splitCounitOn) (nerveHomotopy_comp_nerveMap _ _ fun _ => rfl)
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) isCoCartesianEdge_splitHomotopy
    (fun _ => isCoCartesianEdge_nerveMap_split) (ComposableArrows.ext₀ rfl)
    lift_const_splitHomotopy σE H H₁ hH₁ hσ hH hHc hσc

end FieldTheoryResults.DefectTriple

end
