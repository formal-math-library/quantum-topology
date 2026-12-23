import Canon.AlgebraicTopology.KTheory.SymmetricMonoidal
import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion.Widening.CanonicalStructure
import Canon.InfinityCat.ClassifyingFibration.Sanity
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique

/-!
# Tests for unstraightenings of symmetric monoidal ∞-categories

The elements of the values of a symmetric monoidal ∞-category `T` are an unstraightening of `T`.
The total space of any unstraightening is an ∞-category, its fibres are the values of `T`, pointed
maps act on them as on `T`, and any two unstraightenings of `T` are equivalent over `N(Fin∗)`.
-/

namespace ComplementaryLemmas.Unstraightening

open CategoryTheory Opposite Simplicial SSet InfinityCat ClassifyingFibrationSanity

universe w

variable {T : SymmMonQCat.{w}}

/-- A real example, for every `T`: the elements of the values of `T` are an unstraightening. -/
noncomputable def elements (T : SymmMonQCat.{w}) : T.Unstraightening where
  total := catElements (symmMonDiagram T)
  proj := catElements.proj _
  comparison := 𝟙 _
  isClassifyingEquivalence := isClassifyingEquivalence_id _

/-- The discrete symmetric monoidal ∞-category of the group with two elements has an
unstraightening. -/
theorem nonempty_unstraightening_nerveZ2 :
    Nonempty CanonicalStructureWidening.nerveZ2SymmMonQCat.Unstraightening :=
  ⟨elements _⟩

/-- The projection is an inner fibration. -/
theorem innerFibration_proj (U : T.Unstraightening) : InnerFibration U.proj :=
  U.isClassifyingEquivalence.1.1

/-- The total space is an ∞-category: its arrows compose. -/
theorem quasicategory_total (U : T.Unstraightening) : U.total.Quasicategory :=
  have := innerFibration_proj U
  quasicategory_of_innerFibration U.proj

/-- The fibre over `⟨n⟩` is equivalent to `T⟨n⟩`, and a pointed map `α : ⟨m⟩ ⟶ ⟨n⟩` acts on the
fibres as on the values of `T`: from each `x` in `T⟨m⟩` there is a coCartesian edge over `α` to its
image in `T⟨n⟩`. -/
theorem exists_values (U : T.Unstraightening) :
    ∃ φ : ∀ n : FinBasedSet.Skel, T.obj.obj n ⟶ (fibre U.proj (finSkelVertex n) : SSet.{w}),
      (∀ n, IsEquivalence (φ n)) ∧ ∀ {m n : FinBasedSet.Skel} (α : m ⟶ n) (x : (T.obj.obj m) _⦋0⦌),
        ∃ e : U.total _⦋1⦌, IsCoCartesianEdge U.proj e ∧
          U.proj.app _ e = ComposableArrows.mk₁ (AsSmall.up.map α) ∧
          U.total.δ 1 e = ((φ m).app _ x).1 ∧
          U.total.δ 0 e = ((φ n).app _ ((T.obj.map α).app _ x)).1 := by
  obtain ⟨hU, hc⟩ := U.isClassifyingEquivalence
  have := hU.1
  have := (isCoCartesianFibration_proj (symmMonDiagram T)).1
  refine ⟨fun n => elements.fibreInclusion CatObj.forget (symmMonDiagram T) (finSkelVertex n) ≫
    fibreMap U.comparison hc.1 (finSkelVertex n), fun n =>
      (isEquivalence_fibreInclusion (symmMonDiagram T) (finSkelVertex n)).comp
        (hc.isEquivalence_fibreMap _), fun {m n} α x => ?_⟩
  obtain ⟨z, hz, hzc, h₁, h₀⟩ := exists_coCartesianEdge_transport (symmMonDiagram T)
    (ComposableArrows.mk₁ (AsSmall.up.map α) : (nerve (AsSmall.{w} FinBasedSet.Skel)) _⦋1⦌) x
  refine ⟨U.comparison.app _ z, hc.isCoCartesianEdge_app (isCoCartesianFibration_proj _) hzc,
    ?_, ?_, ?_⟩
  · rw [← hz, ← hc.1]
    rfl
  · rw [← SSet.δ_naturality_apply, h₁]
    rfl
  · rw [← SSet.δ_naturality_apply, h₀]
    rfl

/-- Two unstraightenings of `T` are equivalent over `N(Fin∗)`. -/
theorem exists_isEquivalenceOver (U U' : T.Unstraightening) :
    ∃ e : U.total ⟶ U'.total, IsEquivalenceOver U.proj U'.proj e := by
  obtain ⟨g, hg, -⟩ := U.isClassifyingEquivalence.2.exists_inverse (isCoCartesianFibration_proj _)
  exact ⟨g ≫ U'.comparison, hg.comp U'.isClassifyingEquivalence.2 U.isClassifyingEquivalence.1⟩

end ComplementaryLemmas.Unstraightening
