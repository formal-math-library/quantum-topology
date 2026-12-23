import Canon.Lemmas.Checks.PointedMorita.Proofs.LineComposites
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelInvertible

/-!
# Factorization algebras with two parallel marked hyperplanes are composite algebras

Let `F` be a factorization algebra on `ℝⁿ` that is constructible for the hyperplanes on which the
first coordinate is zero or one.  Its value at a box around both hyperplanes is the colimit over the
cuts of the box along slabs between them, so it is the relative tensor product of the bimodules at
the hyperplanes over the algebra between them.  So `F` has, on the grids of boxes, the values of a
composite algebra.

## Main results

* `FactorizationHomology.exists_isColimitCocone_parallel`: the values are relative tensor products.
* `FactorizationHomology.exists_isComposite_parallel`: the composite algebra of pointed objects.
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits
open Checks.PointedMorita Topology

noncomputable section

namespace FactorizationHomology

open LineRow

variable {k : ℕ} {lo hi : Fin (k + 1) → ℝ} {y z : ℕ → ℝ}

/-- A family with one member. -/
theorem OpenFam.eq_single {X : Type} [TopologicalSpace X] {V : OpenFam X} (hV : V.card = 1)
    {U : Opens X} (h : ∀ i, V.mem i = U) : V = OpenFam.single.obj U := by
  obtain ⟨n, f⟩ := V
  obtain rfl : n = 1 := hV
  exact congrArg (OpenFam.mk 1) (funext h)

/-- The family of the whole box. -/
theorem toFam_wholeGrid (h : IsParallelCut lo hi y z) :
    Grid.toFam.obj (wholeGrid h) = OpenFam.single.obj (openBox lo hi) :=
  OpenFam.eq_single (DeltaN.numCells_corolla.{0} (k + 1)) fun _ => rfl

/-- The union of the boxes between the cuts, then the whole box, is the cocone of grids. -/
theorem cutGridUnion_comp (h : IsParallelCut lo hi y z) :
    cutGridUnion h ≫ sliceTop (openBox lo hi) (slab k y z) ≫
      (Functor.const _).map (eqToHom (toFam_wholeGrid h).symm) =
        (Grid.toFam.mapCocone (cutGridCocone h)).ι :=
  NatTrans.ext (funext fun K => hom_ext_of_card (DeltaN.numCells_corolla.{0} (k + 1))
    (fun _ => comp_eqToHom_ne_none (f := (cutGridUnion h).app K ≫ (sliceTop _ _).app K) _
      (Option.some_ne_none _)) fun i =>
        DeltaN.cut_map_ne_none_of_isActive (f := ((cutGridCocone h).ι.app K).1.left)
          ((cutCells k).obj K.unop).2.1 i)

/-- The boxes between the cuts, their union and the whole box. -/
def cutGridPrism (h : IsParallelCut lo hi y z) :
    nerve CutSetᵒᵖ ⊗ Δ[2] ⟶ nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) :=
  nervePrism (cutGridUnion h) (sliceTop (openBox lo hi) (slab k y z) ≫
    (Functor.const _).map (eqToHom (toFam_wholeGrid h).symm))

/-- The long side of `cutGridPrism` is the cocone of grids over the whole box. -/
theorem δ_one_cutGridPrism (h : IsParallelCut lo hi y z) :
    nerve CutSetᵒᵖ ◁ stdSimplex.δ 1 ≫ cutGridPrism h =
      nerveCocone (cutGridCocone h) ≫ nerveMap Grid.toFam := by
  rw [cutGridPrism, δ_one_nervePrism, cutGridUnion_comp, nerveCocone_comp_nerveMap]
  rfl

/-- The last side of `cutGridPrism` is the inclusion of the union in the whole box. -/
theorem δ_zero_cutGridPrism (h : IsParallelCut lo hi y z) :
    nerve CutSetᵒᵖ ◁ stdSimplex.δ 0 ≫ cutGridPrism h =
      nerveHomotopy (sliceTop (openBox lo hi) (slab k y z)) := by
  rw [cutGridPrism, δ_zero_nervePrism, nerveHomotopy_comp_eqToHom]

/-- There are slabs between the two marked hyperplanes. -/
theorem exists_isParallelCut (k : ℕ) : ∃ y z : ℕ → ℝ, ∀ lo hi : Fin (k + 1) → ℝ,
    (∀ d, -1 < lo d) → lo 0 < 0 → 1 < hi 0 → hi 0 < 2 → (∀ d, lo d < hi d) →
      (∀ d : Fin k, hi d.succ < 1) → IsParallelCut lo hi y z := by
  obtain ⟨x, hx⟩ := exists_isCut
  refine ⟨fun i => x (2 * i), fun i => x (2 * i + 1), fun lo hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  have h := hx _ _ h₂ h₃
  exact
    { left := ⟨h₂, h₃, fun i j hij => h.strictMono (by omega), fun _ => h.pos _,
        fun _ => h.lt_one _⟩
      right := ⟨h₂, h₃, fun i j hij => h.strictMono (by omega), fun _ => h.pos _,
        fun _ => h.lt_one _⟩
      lt := fun i => h.strictMono (by omega)
      gap := fun i j hij => h.strictMono (by omega)
      lo_gt := h₁
      hi_lt := h₄
      lo_lt_hi := h₅
      hi_succ_lt := h₆ }

variable {C : SymmetricMonoidalInfinityCategory.{0}}
  {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ C.total}

/-- **The value at a box around both hyperplanes is a relative tensor product.** -/
theorem exists_isColimitCocone_parallel {D : SSet.{0}} {p : D ⟶ NDelta.{0} (k + 1)}
    {t : D ⟶ C.total} (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    (ht : IsCutPullback C.proj p t) {M : NDelta.over.{0} (chainIndex 2 (k + 1)) ⟶ D}
    (hM : M ≫ p = NDelta.overProj _)
    (hE : AreNaturallyEquivalentOver C.proj
      (nerveMap (Grid.toOver : ParallelGrid k ⥤ _) ≫ M ≫ t) (nerveMap Grid.toFam ≫ F)) :
    ∃ k' x, ComparisonTheorems.CompositeAlgebra.FactorsThrough p
      (nerveCocone (DeltaN.ActCell.cocone (longChain k)) ≫ M) k' ∧ IsColimitCocone k' x := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨y, z, hyz⟩ := exists_isParallelCut k
  have h : IsParallelCut (k := k) (fun _ => -1 / 2) (Fin.cons (3 / 2) fun _ => 1 / 2) y z := by
    refine hyz _ _ (fun _ => by norm_num) (by norm_num) ?_ ?_ (fun d => ?_) fun d => ?_
    · change (1 : ℝ) < 3 / 2
      norm_num
    · change (3 / 2 : ℝ) < 2
      norm_num
    · induction d using Fin.cases with
      | zero =>
        change (-1 / 2 : ℝ) < 3 / 2
        norm_num
      | succ d =>
        change (-1 / 2 : ℝ) < 1 / 2
        norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  obtain ⟨k', c, hk, -, hc⟩ := exists_isColimitCocone_sliceTop (openBox _ _) hF
    (pairwise_disjoint_slab h)
  refine exists_isColimitCocone_longChain hq ht hM CutSet.isCofinal_count
    (W := cutGridPrism h ≫ F) (h := k') (x := c) ?_ (fun K => ?_) ?_ hc
  · have e := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveCocone (cutGridCocone h))
      (CatTransfer.areNaturallyEquivalentOver_symm hq hE)
    rw [← Category.assoc, ← δ_one_cutGridPrism, ← Category.assoc (nerveCocone _),
      nerveCocone_cutGridCocone] at e
    exact e
  · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective K
    have e : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm K))
        (𝟙 Δ[1]) ≫ nerve CutSetᵒᵖ ◁ stdSimplex.δ 2 ≫ cutGridPrism h ≫ F) =
          F.app (op ⦋1⦌) (ComposableArrows.mk₁ ((cutGridUnion h).app K)) := by
      rw [← Category.assoc (nerve _ ◁ _), cutGridPrism, δ_two_nervePrism]
      exact (component_comp _ _ _).trans (congrArg (F.app _) (component_nerveHomotopy _ K))
    rw [e]
    exact isCoCartesianEdge_cutGridUnion ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1⟩ h K.unop
  · rw [← Category.assoc, δ_zero_cutGridPrism, hk]

/-- **Factorization algebras with two parallel marked hyperplanes are composites of pointed
bimodules**: with good relative tensor products of the pointed objects, a factorization algebra on
Euclidean space that is constructible for the marked hyperplanes on which the first coordinate is
zero or one is pointed by the inclusions of the empty set, and has, on all grids of boxes, the
values of a composite algebra of pointed objects. -/
theorem exists_isComposite_parallel
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    {V : SSet.{0}} {q : V ⟶ NFin.{0}} {U : V ⟶ C.total} (h : IsPointedObjects C.proj q U)
    {D : SSet.{0}} {p : D ⟶ NDelta.{0} (k + 1)} {t : D ⟶ V} (ht : IsCutPullback q p t)
    (hp : IsDeltaMonoidal (k + 1) p)
    (hg : ∀ (i : Fin (k + 1)) (E : SSet.{0}) (r : E ⟶ NDelta.{0} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r) :
    ∃ (M : NDelta.over.{0} (chainIndex 2 (k + 1)) ⟶ D)
      (F' : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ V),
      DeltaAlg.IsComposite p (chainIndex 2 (k + 1)) M ∧ IsOperadMap (OpenFam.proj _) q F' ∧
        F' ≫ U = F ∧ AreNaturallyEquivalentOver q
          (nerveMap (Grid.toOver : ParallelGrid k ⥤ _) ≫ M ≫ t) (nerveMap Grid.toFam ≫ F') := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  obtain ⟨F', hF', rfl, -⟩ := h.exists_isOperadMap_lift C.isSymmetricMonoidal hF.2.1
  have hm : (∀ d, Monotone (parallelLower k d)) ∧ ∀ d, Monotone (parallelUpper k d) := by
    constructor <;> intro d <;> refine Fin.cases ?_ (fun d => ?_) d <;> intro i j hij <;>
    have hn : Fin.val i ≤ Fin.val j := hij <;>
    have hr : ((Fin.val i : ℕ) : ℝ) ≤ ((Fin.val j : ℕ) : ℝ) := Nat.cast_le.2 hn <;>
    first
    | exact sub_le_sub_right hr _
    | exact hr
    | exact add_le_add hr le_rfl
    | exact add_le_add le_rfl hr
    | exact le_rfl
    | (obtain ⟨i, hi⟩ := i
       obtain ⟨j, hj⟩ := j
       have hi' : i < 1 := hi
       have hj' : j < 1 := hj
       obtain rfl : i = j := by omega
       exact le_rfl)
    | (simp only [parallelLower, parallelUpper]
       linarith)
    | (simp [parallelLower, parallelUpper] <;> (first | linarith | omega | exact hij))
    | (obtain ⟨i, hi⟩ := i
       obtain ⟨j, hj⟩ := j
       have hi' : i < 2 := hi
       have hj' : j < 2 := hj
       have hn' : i ≤ j := hn
       clear hr hij hn
       have hi₂ : i = 0 ∨ i = 1 := by omega
       have hj₂ : j = 0 ∨ j = 1 := by omega
       rcases hi₂ with rfl | rfl <;> rcases hj₂ with rfl | rfl <;>
         (first | omega | (exact le_rfl) | norm_num [parallelLower, parallelUpper]))
    | (obtain ⟨i, hi⟩ := i
       obtain ⟨j, hj⟩ := j
       have hi' : i < 3 := hi
       have hj' : j < 3 := hj
       have hn' : i ≤ j := hn
       clear hr hij hn
       have hi₂ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
       have hj₂ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
       rcases hi₂ with rfl | rfl | rfl <;> rcases hj₂ with rfl | rfl | rfl <;>
         (first | omega | (exact le_rfl) | norm_num [parallelLower, parallelUpper]))
  obtain ⟨M, hM, hE⟩ := Grid.exists_isDeltaAlg (parallelLower_lt_parallelUpper k) hm.1 hm.2
    h.1.isCoCartesianFibration ht hF'
    fun g g' f hf => h.isInvertibleEdge_of_app C.isSymmetricMonoidal
      (ParallelGrid.isInvertibleEdge_toFam hF f hf).nonempty_invStruct
  refine ⟨M, F', isComposite_chain h.1.isCoCartesianFibration ht hp hg hM ?_, hF', rfl, hE⟩
  have sq : IsCutPullback C.proj _ _ :=
    IsPullback.of_hasPullback (C := SSet.{0}) (Z := NFin.{0}) _ (NDelta.cut (k + 1))
  obtain ⟨N, hN, hN'⟩ : ∃ N, N ≫ _ = (M ≫ t) ≫ U ∧
      N ≫ _ = NDelta.overProj.{0} (chainIndex 2 (k + 1)) :=
    ⟨sq.lift ((M ≫ t) ≫ U) (NDelta.overProj _) (by
      rw [Category.assoc, h.2.1.1, Category.assoc, ht.w, reassoc_of% hM.1]), sq.lift_fst _ _ _,
        sq.lift_snd _ _ _⟩
  refine h.exists_isColimitCocone_of_forget hq sq ht hN' hM.1
    (by rw [hN, Category.assoc]; exact .refl _ _) (exists_isColimitCocone_parallel hF sq hN' ?_)
  rw [hN]
  simpa only [Category.assoc] using
    hE.comp_of_comm (q := C.proj) U (𝟙 _) (h.2.1.1.trans (Category.comp_id _).symm)

end FactorizationHomology
