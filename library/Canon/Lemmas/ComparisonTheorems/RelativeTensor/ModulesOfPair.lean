import Canon.Lemmas.ComparisonTheorems.RelativeTensor.DeltaExtension
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.InertRows
import Canon.Lemmas.FurtherNotions.LineAlgebras.InvertedInclusions

/-!
# The algebra and the two modules of a pair on an interval

A locally constant symmetric monoidal functor on the disc-like open subsets of `[-1, 1]` inverts the
morphisms of rows that only enlarge the intervals.  As the cellular objects are the localization of
the rows at these morphisms, which is a hypothesis here, the functor yields an algebra over the
cellular objects: an algebra with a right and a left module, unique up to natural equivalence.

## Main results

* `ComparisonTheorems.IntervalModules.exists_isModulesOf`
* `ComparisonTheorems.IntervalModules.IsModulesOf.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial Set
open InfinityCat FurtherNotions FurtherNotions.GluedExcision FactorizationHomology
open ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- The inclusion of a part in another one for the same step is an isotopy equivalence. -/
theorem IntervalRow.IsPart.isIsotopyEquivalence {i j : Fin 3} {U U' : Set ℝ}
    (h : IntervalRow.IsPart i j U) (h' : IntervalRow.IsPart i j U') (hU : U ⊆ U') :
    IntervalOp.IsIsotopyEquivalence (Icc (-1) 1) U U' := by
  rw [IntervalRow.IsPart] at h h'
  split_ifs at h h'
  · subst h h'
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp, by simp⟩
  · refine ⟨1, fun _ => U, fun _ => U', fun _ => ⟨h.1, h'.1, hU, fun x hx hx' => ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const _).symm,
      (iUnion_const _).symm⟩
    rcases hx' with hx' | hx'
    · obtain rfl : x = -1 := hx'.unique (isLeast_Icc (by norm_num))
      exact h.2.1.2 (h'.2.1.1 hx)
    · obtain rfl : x = 1 := hx'.unique (isGreatest_Icc (by norm_num))
      exact h.2.2.2 (h'.2.2.1 hx)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- An algebra on `[-1, 1]` inverts the morphisms of rows that only enlarge the intervals. -/
theorem isInvertibleEdge_famMap (hT : IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {e : (nerve IntervalRow.{u}) _⦋1⦌} (he : nerveEdges IntervalRow.keepsCells e) :
    V.IsInvertibleEdge ((IntervalRow.famMap ≫ T).app _ e) := by
  obtain ⟨⟨⟨X, U⟩, hr⟩, ⟨⟨X', U'⟩, hs⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, hf⟩ : IntervalRow.keepsCells f := he
  obtain rfl : X = X' := op_injective h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 X := Quiver.Hom.op_inj hf
  have hU : ∀ c, U c ⊆ U' c := fun c => hfU c c (DeltaN.cutCell_id _ c)
  let I : Fin 1 → SimplexCategory := X.obj.left.shape
  let A : Fin (DeltaN.numCells I) → {U : Set ℝ // IntervalOp.IsDiscLike (Icc (-1) 1) U} :=
    fun i => ⟨U ((DeltaN.cellEquiv I).symm i),
      IntervalRow.isDiscLike_part (⟨⟨X, U⟩, hr⟩ : IntervalRow.{u}) _⟩
  let A' : Fin (DeltaN.numCells I) → {U : Set ℝ // IntervalOp.IsDiscLike (Icc (-1) 1) U} :=
    fun i => ⟨U' ((DeltaN.cellEquiv I).symm i),
      IntervalRow.isDiscLike_part (⟨⟨X, U'⟩, hs⟩ : IntervalRow.{u}) _⟩
  have hA : IntervalOp.Fam.IsAdmissible (IntervalOp.Fam.of.{u} A) (IntervalOp.Fam.of A') some :=
    ⟨fun i i' j hi hi' hne => absurd ((Option.some.inj hi).trans (Option.some.inj hi').symm) hne,
      fun i j hi => Option.some.inj hi ▸ hU _⟩
  refine (congrArg (fun e => V.IsInvertibleEdge (T.app _ e)) ?_).mp
    (LineAlgebras.isInvertibleEdge_homMk_some hT
      (fun i => (hr.1 _).isIsotopyEquivalence (hs.1 _) (hU _)) hA)
  exact ComposableArrows.ext₁ rfl rfl ((IntervalOp.Fam.hom_ext
    ((DeltaN.cut 1).map_id (op X.obj.left)).symm).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Every inert morphism of cellular objects comes from a morphism of rows that keeps intervals. -/
theorem exists_isCoCartesianEdge_famMap {e : (nerve ModuleShape.{u + 1}) _⦋1⦌}
    (he : NDelta.IsInertEdge ((NDelta.cellOverProj DeltaN.two).app _ e)) :
    ∃ d, (nerveMap IntervalRow.toCells.{u}).app _ d = e ∧
      IsCoCartesianEdge (IntervalOp.{u} (Icc (-1) 1)).2 (IntervalRow.famMap.app _ d) := by
  obtain ⟨⟨X⟩, ⟨Y⟩, ⟨f⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨r, rfl⟩ := IntervalRow.exists_cells_eq X
  obtain ⟨s, g, h, hg⟩ := r.exists_isCoCartesianEdge_toFam f he
  refine ⟨ComposableArrows.mk₁ g, (nerveMap_app_mk₁ _ _).trans h, ?_⟩
  refine Eq.subst (motive := IsCoCartesianEdge (IntervalOp.{u} (Icc (-1) 1)).2) ?_ hg
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (hL : IsLocalizationAt (nerveEdges IntervalRow.keepsCells)
  (nerveMap IntervalRow.toCells.{u}))

include hL

/-- **Existence of the triple of the algebra and the modules.**  If the algebra `E` over `AssocRL`
gives the locally constant functor `T` on the disc-like open subsets of `[-1, 1]`, then there is an
algebra over the cellular objects that is the same algebra with its right and its left module. -/
theorem exists_isModulesOf [hq : IsSymmetricMonoidal q] {E : assocRL.{u + 1}.1 ⟶ V}
    (hE : IsAlgebraOf (Icc (-1) 1) q E T) : ∃ B, IsModulesOf q T E B := by
  obtain ⟨hE, hT, hT', hET⟩ := hE
  have hF : (IntervalRow.famMap ≫ T) ≫ q =
      nerveMap IntervalRow.toCells ≫ NDelta.cellOverProj DeltaN.two ≫ NDelta.cut 1 :=
    congrArg (IntervalRow.famMap ≫ ·) hT.1
  obtain ⟨B, hB, h⟩ := RelativeTensor.exists_isDeltaAlg_extension hL hq.isCoCartesianFibration
    (IsPullback.of_hasPullback q (NDelta.cut 1)) hF
    (fun e he => isInvertibleEdge_famMap ⟨hq, hT, hT'⟩ he) fun e _ he => by
      obtain ⟨d, hd, hd'⟩ := exists_isCoCartesianEdge_famMap he
      exact ⟨d, hd, hT.2 _ hd'⟩
  exact ⟨B, hq, hT, hT', hE, hET, hB, h⟩

/-- **Uniqueness of the triple of the algebra and the modules.** -/
theorem IsModulesOf.areNaturallyEquivalentOver {E E' : assocRL.{u + 1}.1 ⟶ V}
    {B B' : nerve ModuleShape.{u + 1} ⟶ associativeMonoidalTotal q} (h : IsModulesOf q T E B)
    (h' : IsModulesOf q T E' B') : AreNaturallyEquivalentOver (associativeMonoidal q) B B' := by
  obtain ⟨hq, -, -, -, -, hB, h⟩ := h
  obtain ⟨-, -, -, -, -, hB', h'⟩ := h'
  exact RelativeTensor.areNaturallyEquivalentOver_of_extensions hL hq.isCoCartesianFibration
    (IsPullback.of_hasPullback q (NDelta.cut 1)) (hB.1.trans hB'.1.symm) h h'

end ComparisonTheorems.IntervalModules
