import Canon.AlgebraicTopology.Spectrum.Excisive
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.PushoutCube
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.Universal
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits
import Canon.Lemmas.SSet.SpacesNerve.KanPart

/-!
# Pushouts of pointed finite spaces

The colimit of a finite diagram of finite spaces is finite, and a pushout of points is a point.  So
the pointed finite spaces are closed under pushouts in the arrows of the quasicategory of spaces.

## Main results

* `ComplementaryLemmas.isHomTerminal_of_isColimitCocone`: pushouts of terminal objects.
* `ComplementaryLemmas.mem_pointedFiniteArrows_of_isColimitCocone`: pushouts of pointed finite spaces.
* `ComplementaryLemmas.hasColimitsOfShape_pointedFiniteSpaces`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

namespace ComplementaryLemmas

/-- A pushout of terminal objects is terminal. -/
theorem isHomTerminal_of_isColimitCocone {X : SSet.{u}} [Quasicategory X]
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hh : IsColimitCocone h x)
    (ht : ∀ k, IsHomTerminal X ((ι₀ ≫ h).app _ k)) : IsHomTerminal X x := by
  simp only [← isStronglyFinal_iff_isHomTerminal] at ht ⊢
  obtain ⟨z, hzs, rfl, hpo⟩ := exists_pushoutSquare
    ((isColimitCocone_whiskerRight_iff squareSpanIsoHorn h x hh.1).2 hh)
  rw [ι₀_comp_assoc] at hzs
  have hz (v : (squareSpan : SSet.{u}) _⦋0⦌) : IsStronglyFinal (z.app _ v.1) :=
    (congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ X ↦ φ.app _ v) hzs).symm ▸ ht _
  have h₀₁ : IsStronglyFinal (z.app _ (unitSquareVertex 0 1)) := hz spanLowerVertex
  have h₀₀ : IsStronglyFinal (z.app _ (unitSquareVertex 0 0)) :=
    hz ⟨_, Or.inl fun l ↦ by rw [Subsingleton.elim (α := Fin 1) l 0]; rfl⟩
  have h₁₀ : IsStronglyFinal (z.app _ (unitSquareVertex 1 0)) :=
    hz ⟨_, Or.inr fun l ↦ by rw [Subsingleton.elim (α := Fin 1) l 0]; rfl⟩
  obtain ⟨I⟩ := (h₀₀.isInvertibleEdge h₁₀ ((unitSquareEdge 0 0 1 0).map z)).nonempty_invStruct
  have hI := isIso_homMk_bottom z hpo (isIso_homMk_of_invStruct I)
  obtain ⟨J⟩ := nonempty_invStruct_of_isIso_homMk _ hI
  exact h₀₁.of_edge_from (isInvertibleEdge_of_invStruct J)

/-- The quasicategory of spaces has pushouts. -/
theorem hasColimitsOfShape_spaces :
    HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (spaces.{u} : SSet.{u + 1}) :=
  (SatakeTheory.IndCompletion.hasColimitsOfShape_spaces fun _ ↦ inferInstance).of_iso
    SpacesNerve.iso

/-- A pushout of finite spaces is a finite space. -/
theorem isFiniteSpace_of_isColimitCocone {h : (Λ[2, 0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}}
    {x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hh : IsColimitCocone h x)
    (hf : ∀ k, IsFiniteSpace ((ι₀ ≫ h).app _ k)) : IsFiniteSpace x := by
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq h x rfl hh.1
  exact .colimit _ c hf (IsColimitCocone.sset (hc.symm ▸ hh))

/-- The arrows of spaces that are pointed finite spaces. -/
abbrev pointedFiniteArrows : Set (((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})) _⦋0⦌) :=
  {f | IsHomTerminal _ ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
    IsFiniteSpace ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))}

/-- A pushout of pointed finite spaces, among the arrows of spaces, is a pointed finite space. -/
theorem mem_pointedFiniteArrows_of_isColimitCocone
    {h : (Λ[2, 0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})}
    {x : ((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})) _⦋0⦌} (hh : IsColimitCocone h x)
    (hk : ∀ k, (ι₀ ≫ h).app _ k ∈ pointedFiniteArrows) : x ∈ pointedFiniteArrows.{u} := by
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  have he (i : Fin 2) := hh.evalAt (fun _ ↦ by
    obtain ⟨c, y, hc, hy⟩ := hasColimitsOfShape_spaces.{u} _
    exact ⟨c, y, hc, hy⟩) (stdSimplex.obj₀Equiv.symm i)
  simp only [Set.mem_ofPred_eq, ← evalAt_app_eq_homOfVertex_app] at hk ⊢
  exact ⟨isHomTerminal_of_isColimitCocone (he 0) fun k ↦ (hk k).1,
    isFiniteSpace_of_isColimitCocone (he 1) fun k ↦ (hk k).2⟩

/-- **Pointed finite spaces have pushouts.** -/
theorem hasColimitsOfShape_pointedFiniteSpaces :
    HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (pointedFiniteSpaces.{u} : SSet.{u + 1}) :=
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors hasColimitsOfShape_spaces)
    fun _ _ => mem_pointedFiniteArrows_of_isColimitCocone

end ComplementaryLemmas
