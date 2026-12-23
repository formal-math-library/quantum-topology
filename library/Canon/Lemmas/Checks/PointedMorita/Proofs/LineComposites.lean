/-
Constructible factorization algebras with two marked points are composites of bimodules.
-/
import Canon.Lemmas.Checks.PointedMorita.LineBimodules
import Canon.Lemmas.Checks.PointedMorita.Models.RowLocalization
import Canon.Lemmas.Checks.PointedMorita.Proofs.CompositeTriangles
import Canon.Lemmas.Checks.PointedMorita.Proofs.CutCofinal
import Canon.Lemmas.Checks.PointedMorita.Proofs.PointedComposites
import Canon.Lemmas.Checks.PointedMorita.Proofs.WideIntervals
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# Composites of bimodules are factorization algebras with two marked points

Let `A` be a factorization algebra on the line that is constructible for the marked points `0` and
`1`.  Its values on the rows of intervals are a composite algebra over the objects over `[2]`: the
values on the three sides of the marked points are algebras, the values at intervals around one
marked point are bimodules, and the value at an interval around both marked points is their relative
tensor product.

## Main results

* `FactorizationHomology.LineRow.exists_isComposite`
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite
open Checks.OperadicExtension (longMorphism barCells)

namespace FactorizationHomology.LineRow

variable {a b : ℝ} {x : ℕ → ℝ}

/-- The family of the whole interval. -/
theorem toFam_wholeRow (ha : a < 0) (hb : 1 < b) :
    toFam.obj (wholeRow ha hb) = OpenFam.single.obj ⟨Set.Ioo a b, isOpen_Ioo⟩ :=
  congrArg (OpenFam.mk 1) (funext fun i => Opens.ext (by
    change Set.Ioo (![a, b] _) (![a, b] _) = Set.Ioo a b
    generalize (DeltaN.cellEquiv _).symm i 0 = c
    change Fin 1 at c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rfl))

/-- A transformation to a constant functor followed by an equality of its values. -/
theorem nerveHomotopy_comp_eqToHom {I J : Type} [Category.{0} I] [Category.{0} J] {F : I ⥤ J}
    {X Y : J} (α : F ⟶ (Functor.const I).obj X) (e : X = Y) :
    nerveHomotopy (α ≫ (Functor.const I).map (eqToHom e)) = nerveHomotopy α := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]

/-- A morphism followed by an equality of families forgets no further member. -/
theorem comp_eqToHom_ne_none {X : Type} [TopologicalSpace X] {U V W : OpenFam X} {f : U ⟶ V}
    (e : V = W) {i} (h : f.1 i ≠ none) :
    (f ≫ eqToHom e).1 i ≠ none := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

/-- The union of the intervals between the cuts, then the whole interval, is the cocone of rows. -/
theorem cutUnion_comp (h : IsCut a b x) :
    cutUnion h ≫ cutTop ⟨Set.Ioo a b, isOpen_Ioo⟩ x ≫
      (Functor.const _).map (eqToHom (toFam_wholeRow h.neg h.one_lt).symm) =
        (toFam.mapCocone (cutCocone h)).ι :=
  NatTrans.ext (funext fun K => hom_ext_of_card (DeltaN.numCells_corolla.{0} 1)
    (fun _ => comp_eqToHom_ne_none (f := (cutUnion h).app K ≫ (cutTop _ x).app K) _
      (Option.some_ne_none _)) fun i =>
        DeltaN.cut_map_ne_none_of_isActive (f := ((cutCocone h).ι.app K).1.left)
          (fun _ => ⟨rfl, rfl⟩) i)

/-- The intervals between the cuts, their union and the whole interval. -/
noncomputable def cutPrism (h : IsCut a b x) : nerve CutSetᵒᵖ ⊗ Δ[2] ⟶ nerve (OpenFam ℝ) :=
  nervePrism (cutUnion h) (cutTop ⟨Set.Ioo a b, isOpen_Ioo⟩ x ≫
    (Functor.const _).map (eqToHom (toFam_wholeRow h.neg h.one_lt).symm))

/-- The long side of `cutPrism` is the cocone of rows over the whole interval. -/
theorem δ_one_cutPrism (h : IsCut a b x) : nerve CutSetᵒᵖ ◁ stdSimplex.δ 1 ≫ cutPrism h =
    nerveCocone (cutCocone h) ≫ nerveMap toFam := by
  rw [cutPrism, δ_one_nervePrism, cutUnion_comp, nerveCocone_comp_nerveMap]
  rfl

/-- The last side of `cutPrism` is the inclusion of the union in the whole interval. -/
theorem δ_zero_cutPrism (h : IsCut a b x) : nerve CutSetᵒᵖ ◁ stdSimplex.δ 0 ≫ cutPrism h =
    nerveHomotopy (cutTop ⟨Set.Ioo a b, isOpen_Ioo⟩ x) := by
  rw [cutPrism, δ_zero_nervePrism, nerveHomotopy_comp_eqToHom]

variable {C : SymmetricMonoidalInfinityCategory.{0}} {A : nerve (OpenFam ℝ) ⟶ C.total}

/-- **The value at two marked points is a relative tensor product.**  If a map `M` has, on all rows
of intervals, the values of a factorization algebra that is constructible for the marked points `0`
and `1`, then its value at `(0, 2)` is the colimit of its values at the subdivisions of `[2]`. -/
theorem exists_isColimitCocone_longMorphism {D : SSet.{0}} {p : D ⟶ NDelta.{0} 1}
    {t : D ⟶ C.total} (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A)
    (ht : IsCutPullback C.proj p t) {M : NDelta.over.{0} DeltaN.two ⟶ D}
    (hM : M ≫ p = NDelta.overProj DeltaN.two)
    (hE : AreNaturallyEquivalentOver C.proj (nerveMap toOver ≫ M ≫ t) (nerveMap toFam ≫ A)) :
    ∃ k y, ComparisonTheorems.CompositeAlgebra.FactorsThrough p
      (nerveCocone (DeltaN.ActCell.cocone longMorphism) ≫ M) k ∧ IsColimitCocone k y := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨x, hx⟩ := exists_isCut
  have h := hx (-1) 2 (by norm_num) (by norm_num)
  obtain ⟨k, c, hk, -, hc⟩ := exists_isColimitCocone_cutTop ⟨Set.Ioo (-1) 2, isOpen_Ioo⟩ hA
    h.strictMono.injective
  refine Checks.PointedMorita.exists_isColimitCocone_longMorphism hq ht hM CutSet.isCofinal_count
    (W := cutPrism h ≫ A) (h := k) (x := c) ?_ (fun K => ?_) ?_ hc
  · have e := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveCocone (cutCocone h))
      (CatTransfer.areNaturallyEquivalentOver_symm hq hE)
    rw [← Category.assoc, ← δ_one_cutPrism, ← Category.assoc (nerveCocone _),
      nerveCocone_cutCocone] at e
    exact e
  · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective K
    have e : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm K))
        (𝟙 Δ[1]) ≫ nerve CutSetᵒᵖ ◁ stdSimplex.δ 2 ≫ cutPrism h ≫ A) =
          A.app (op ⦋1⦌) (ComposableArrows.mk₁ ((cutUnion h).app K)) := by
      rw [← Category.assoc (nerve _ ◁ _), cutPrism, δ_two_nervePrism]
      exact (component_comp _ _ _).trans (congrArg (A.app _) (component_nerveHomotopy _ K))
    rw [e]
    exact isCoCartesianEdge_cutUnion ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ h K.unop
  · rw [← Category.assoc, δ_zero_cutPrism, hk]

/-- **Constructible factorization algebras with two marked points are composites of pointed
bimodules**: with good relative tensor products of the pointed objects, a factorization algebra on
the line that is constructible for the marked points `0` and `1` is pointed by the inclusions of the
empty set, and has, on all rows of intervals, the values of a composite algebra of pointed objects
over the objects over `[2]`. So its value at the intervals around both points is the relative tensor
product of its values around the points over its value between them. -/
theorem exists_isComposite (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A)
    {V : SSet.{0}} {q : V ⟶ NFin.{0}} {U : V ⟶ C.total} (h : IsPointedObjects C.proj q U)
    {D : SSet.{0}} {p : D ⟶ NDelta.{0} 1} {t : D ⟶ V} (ht : IsCutPullback q p t)
    (hp : HasGoodRelativeTensorProducts p) :
    ∃ (M : NDelta.over.{0} DeltaN.two ⟶ D) (A' : nerve (OpenFam ℝ) ⟶ V),
      DeltaAlg.IsComposite p DeltaN.two M ∧ IsOperadMap (OpenFam.proj ℝ) q A' ∧ A' ≫ U = A ∧
        AreNaturallyEquivalentOver q (nerveMap toOver ≫ M ≫ t) (nerveMap toFam ≫ A') := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  obtain ⟨A', hA', rfl, -⟩ := h.exists_isOperadMap_lift C.isSymmetricMonoidal hA.2.1
  obtain ⟨M, hM, hE⟩ := Checks.PointedMorita.exists_isDeltaAlg_of_lineRow
    (isLocalizationAt_toOver 2) h.1 ht hA'.1 (fun e he => by
      obtain ⟨r, s, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      obtain ⟨h₁, h₂⟩ := he
      refine h.isInvertibleEdge_of_app C.isSymmetricMonoidal ?_
      have h₃ := (isInvertibleEdge_toFam_pair hA f (congrArg unop h₁).symm
        ((congrArg Quiver.Hom.unop h₂).trans (eqToHom_unop _))).nonempty_invStruct
      rwa [← nerveMap_app_mk₁] at h₃) fun e he =>
        exists_isCoCartesianEdge_toFam (C := ⟨V, q, h.1⟩) hA' he
  refine ⟨M, A', Checks.PointedMorita.isComposite_two hp hM ?_, hA', rfl, hE⟩
  have sq : IsCutPullback C.proj _ _ :=
    IsPullback.of_hasPullback (C := SSet.{0}) (Z := NFin.{0}) _ (NDelta.cut 1)
  obtain ⟨N, hN, hN'⟩ : ∃ N, N ≫ _ = (M ≫ t) ≫ U ∧ N ≫ _ = NDelta.overProj.{0} DeltaN.two :=
    ⟨sq.lift ((M ≫ t) ≫ U) (NDelta.overProj DeltaN.two) (by
      rw [Category.assoc, h.2.1.1, Category.assoc, ht.w, reassoc_of% hM.1]), sq.lift_fst _ _ _,
        sq.lift_snd _ _ _⟩
  refine h.exists_isColimitCocone_of_forget hq sq ht hN' hM.1
    (by rw [hN, Category.assoc]; exact .refl _ _) (exists_isColimitCocone_longMorphism hA sq hN' ?_)
  rw [hN]
  simpa only [Category.assoc] using
    hE.comp_of_comm (q := C.proj) U (𝟙 _) (h.2.1.1.trans (Category.comp_id _).symm)

end FactorizationHomology.LineRow
