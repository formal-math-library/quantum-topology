import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Mukai.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.ClassicalLanglands.Semistable.PointLine
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine
import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.FurtherNotions.AssociatedBundle.Tensor
import Canon.Lemmas.FurtherNotions.IntegralCurve.Tensor
import Canon.Lemmas.StatementNotions.RankOne
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The degree of a principal bundle on a curve

A character of an affine group gives a line bundle for each torsor of the group. The line bundle of
a product of characters is the tensor product of their line bundles. So the degrees of these line
bundles on a curve are a linear form on the characters, the degree of the torsor.

## Main results

* `ComplementaryLemmas.TorsorDegree.existsUnique_degree`: the degree of a torsor on a curve.
* `ComplementaryLemmas.TorsorDegree.exists_hasLineDegree_line`: each integer is the degree of a torsor of
  the multiplicative group.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace ComplementaryLemmas.TorsorDegree

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The line on which the group acts through a character. -/
abbrev characterLine (χ : GroupLike k H) : FDComod k H :=
  FDComod.characterObj χ.val χ.isGroupLikeElem_val

section Line

variable {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The line bundle of a torsor and a character of its group. -/
abbrev line (χ : GroupLike k H) : Y.left.Modules :=
  P.associatedBundle (characterLine χ)

/-- The line bundle of a character has rank one. -/
theorem isLocallyFreeOfRank_line (χ : GroupLike k H) :
    Scheme.Modules.IsLocallyFreeOfRank 1 (line P χ) :=
  (Module.finrank_self k : Module.finrank k (characterLine χ) = 1) ▸
    P.isTorsorAction.isLocallyFreeOfRank_associatedBundle (characterLine χ)

/-- The line bundle of a character is invertible. -/
theorem isInvertible_line (χ : GroupLike k H) : (line P χ).IsInvertible :=
  StatementNotions.isInvertible_of_rank_one (isLocallyFreeOfRank_line P χ)

/-- The line bundle of a product of characters is the tensor product of their line bundles. -/
theorem nonempty_line_mul (χ χ' : GroupLike k H) :
    Nonempty (Scheme.Modules.tensorObj (line P χ) (line P χ') ≅ line P (χ * χ')) := by
  let i := @asIso _ _ _ _ _ (FurtherNotions.AssociatedBundle.isIso_tensorComparison P.isTorsorAction
    (characterLine χ) (characterLine χ'))
  exact ⟨i ≪≫ (associatedBundleFunctor Y.hom P.proj.left P.schemeAct P.schemeAct_proj).mapIso
    (FDComod.characterObjMul χ.isGroupLikeElem_val χ'.isGroupLikeElem_val)⟩

/-- A line bundle on a scheme with one point is trivial. -/
theorem nonempty_iso_unit_of_subsingleton {X : Scheme.{u}} [Subsingleton X] [Nonempty X]
    {L : X.Modules} (hL : L.IsInvertible) :
    Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, e, he⟩ := hL.exists_isGenerator x
  obtain rfl : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hU
  exact Scheme.Modules.nonempty_iso_unit_of_forall_isGenerator e fun x =>
    ⟨⊤, trivial, he.res le_rfl⟩

variable {P} in
/-- The line bundles of a torsor with a section are trivial. -/
theorem nonempty_line_iso_unit
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) (χ : GroupLike k H) :
    Nonempty (line P χ ≅ SheafOfModules.unit Y.left.ringCatSheaf) := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  let E := 𝟙_ (Over (Spec (CommRingCat.of k)))
  have h := isBaseChange_section P s
  rw [hs] at h
  let m : SchemeTorsor.MapOver (𝟙 Y) (SchemeTorsor.trivial G Y) P := ⟨_, h.isPullback, h.act⟩
  have h' := isBaseChange_trivial (G := G) (toUnit Y)
  let m' : SchemeTorsor.MapOver (toUnit Y) (SchemeTorsor.trivial G Y) (SchemeTorsor.trivial G E) :=
    ⟨lift (fst Y G ≫ toUnit Y) (snd Y G), h'.isPullback, h'.act⟩
  let a := @asIso _ _ _ _ _ (LanglandsSpectral.isIso_pullbackComparison m (characterLine χ))
  let a' := @asIso _ _ _ _ _ (LanglandsSpectral.isIso_pullbackComparison m' (characterLine χ))
  have : Subsingleton E.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty E.left := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨i⟩ := nonempty_iso_unit_of_subsingleton
    (isInvertible_line (SchemeTorsor.trivial G E) χ)
  exact ⟨((Scheme.Modules.pullbackId _).app _).symm ≪≫ a ≪≫ a'.symm ≪≫
    (Scheme.Modules.pullback (toUnit Y).left).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso _⟩

end Line

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The degree of a torsor on a curve**: the degrees of its line bundles are a linear form on the
characters. -/
theorem existsUnique_degree
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X) :
    ∃! d : Additive (GroupLike k H) →+ ℤ,
      ∀ χ, (line P χ).HasLineDegree X.hom (d (.ofMul χ)) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose d hd using fun χ => SatakeTheory.MainEquivalence.exists_hasLineDegree X.hom
    (isLocallyFreeOfRank_line P χ)
  refine ⟨AddMonoidHom.mk' (fun χ => d χ.toMul) fun χ χ' => ?_, hd, fun d' hd' =>
    AddMonoidHom.ext fun χ => Scheme.Modules.HasLineDegree.eq (isInvertible_line P χ.toMul)
      (hd' χ.toMul) (hd χ.toMul)⟩
  obtain ⟨i⟩ := nonempty_line_mul P χ.toMul χ'.toMul
  exact Scheme.Modules.HasLineDegree.eq (isInvertible_line P _) (hd _)
    (((hd χ.toMul).tensorObj (hd χ'.toMul)).of_iso i)

/-- The coordinate of the multiplicative group as a character. -/
def coordinate (k : Type u) [Field k] : GroupLike k (LaurentPolynomial k) :=
  ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.isGroupLikeElem_single_one _⟩

variable (X) in
/-- Each integer is the degree of a torsor of the multiplicative group. -/
theorem exists_hasLineDegree_line (n : ℤ) : ∃ P : SchemeTorsor (multiplicativeGroup k) X,
    (line P (coordinate k)).HasLineDegree X.hom n := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral_of_connected X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (X := X.left) Set.univ_nonempty
  obtain ⟨L, hL, hd, -⟩ := CurveBridge.exists_line_degree X.hom ⟨y, hy⟩ n
  obtain ⟨P, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso
    (StatementNotions.isInvertible_of_rank_one hL)
  obtain ⟨j⟩ := Scheme.Modules.exists_det_one_iso L
  exact ⟨P, hd.of_iso (j ≪≫ i.symm)⟩

end ComplementaryLemmas.TorsorDegree

end
