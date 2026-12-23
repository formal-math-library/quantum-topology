/-
The restriction to the line of the algebra on [-1, 1] that an algebra over AssocRL gives.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.AssocRL.InertFamilies
import Canon.Lemmas.FactorizationHomology.IntervalRestriction
import Canon.Lemmas.FurtherNotions.LineAlgebras.Components

/-!
# The restriction of an algebra on `[-1, 1]` to the line

An increasing bijection of the line onto `(-1, 1)` keeps the colours and the order of the open
intervals.  So if an algebra over `AssocRL` gives a locally constant algebra on `[-1, 1]`, it gives
the restriction of the latter to the line.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.reparamIntervals`
* `ComparisonTheorems.IntervalAlgebra.IsAlgebraOf.reparam_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL

/-- On the line all intervals have the colour of the algebra. -/
theorem colour_univ (I : Set ℝ) : IntervalFam.colour univ I = .M := by
  have hl : ¬ ∃ x ∈ I, IsLeast (univ : Set ℝ) x := fun ⟨x, _, hx⟩ =>
    (hx.2 (mem_univ (x - 1))).not_gt (sub_one_lt x)
  have hr : ¬ ∃ x ∈ I, IsGreatest (univ : Set ℝ) x := fun ⟨x, _, hx⟩ =>
    (hx.2 (mem_univ (x + 1))).not_gt (lt_add_one x)
  exact (if_neg hl).trans (if_neg hr)

variable (φ : ℝ ≃o Ioo (-1 : ℝ) 1)

/-- So have the intervals inside `(-1, 1)`. -/
theorem colour_image (I : Set ℝ) :
    IntervalFam.colour (Icc (-1) 1) ((fun x => (φ x : ℝ)) '' I) = .M := by
  refine (if_neg ?_).trans (if_neg ?_)
  · rintro ⟨_, ⟨x, -, rfl⟩, hx⟩
    exact (hx.2 (left_mem_Icc.2 (by norm_num))).not_gt (φ x).2.1
  · rintro ⟨_, ⟨x, -, rfl⟩, hx⟩
    exact (hx.2 (right_mem_Icc.2 (by norm_num))).not_gt (φ x).2.2

/-- The families of open intervals of the line, moved into `(-1, 1)`. -/
def reparamIntervals : IntervalFam.{u} univ ⥤ IntervalFam.{u} (Icc (-1) 1) where
  obj X := .of fun i => ⟨_, (X.down.2 i).2.image_orderIso φ⟩
  map {X Y} f := ⟨recolour (funext fun i => (colour_image φ _).trans (colour_univ _).symm)
    (funext fun i => (colour_image φ _).trans (colour_univ _).symm) f.1,
    fun i j hij => image_mono (f.2.1 i j hij), fun j => (f.2.2 j).imp fun h => by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact φ.strictMono (h x hx y hy)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The operator of a family of intervals of the line is also that of its image in `(-1, 1)`. -/
theorem reparamIntervals_comp_toOperators :
    reparamIntervals.{u} φ ⋙ IntervalFam.toOperators (Icc (-1) 1) =
      IntervalFam.toOperators univ := by
  have h (X : IntervalFam.{u} univ) : (fun i => IntervalFam.colour (Icc (-1) 1)
      ((fun x => (φ x : ℝ)) '' X.mem i)) = fun i => IntervalFam.colour univ (X.mem i) :=
    funext fun i => (colour_image φ _).trans (colour_univ _).symm
  exact Functor.hext (fun X => congrArg Operators.of (h X)) fun X Y f => hom_heq (h X) (h Y) rfl rfl

/-- Moving the intervals into `(-1, 1)` keeps their colours and their order. -/
theorem nerveMap_reparamIntervals_toOperators :
    nerveMap (reparamIntervals.{u} φ) ≫ nerveMap (IntervalFam.toOperators (Icc (-1) 1)) =
      nerveMap (IntervalFam.toOperators univ) :=
  congrArg nerveMap (reparamIntervals_comp_toOperators φ)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- Read on the line, a symmetric monoidal functor is one. -/
theorem isSymMonFunctor_reparam_comp (hT : IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 q T) :
    IsSymMonFunctor (IntervalOp univ).2 q (reparam φ ≫ T) := by
  refine ⟨(Category.assoc _ _ _).trans ((congrArg (reparam φ ≫ ·) hT.1).trans rfl), fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine hT.2 _ ((congrArg (IsCoCartesianEdge (IntervalOp.proj (Icc (-1 : ℝ) 1)))
    (nerveMap_app_mk₁ (reparamFunctor φ) f)).mpr (Fam.isCoCartesianEdge_of_mem_eq _ fun j => ?_))
  have h : Y.mem j = Fam.pushMem X f.down.1 j :=
    subset_antisymm (FurtherNotions.LineAlgebras.subset_pushMem_of_isCoCartesianEdge he j)
      (iUnion₂_subset fun i hi => f.down.2.2 i j hi)
  exact (congrArg (fun W : Set ℝ => (fun x : ℝ => (φ x : ℝ)) '' W) h).trans (image_iUnion₂ _ _)

/-- Read on the line, a locally constant functor is one. -/
theorem isLocallyConstant_reparam_comp (hT : IsLocallyConstant (Icc (-1 : ℝ) 1) T) :
    IsLocallyConstant univ (reparam φ ≫ T) := fun U U' h => by
  refine isInvertibleEdge_of_edge_eq ?_ (hT _ _ (h.map_orderIso φ))
  exact (congrArg (T.app _) (nerveMap_app_mk₁ (reparamFunctor φ)
    (Fam.homMk (X := Fam.single h.isDiscLike_left) (Y := Fam.single h.isDiscLike_right) some
      (Fam.isAdmissible_some_single _ _ h.subset)))).symm

variable [IsSymmetricMonoidal q] {S : assocRL.{u + 1}.1 ⟶ V}

/-- **The restriction to the line** of the algebra on `[-1, 1]` that `S` gives is the algebra on the
line that `S` gives. -/
theorem IsAlgebraOf.reparam_comp (h : IsAlgebraOf (Icc (-1) 1) q S T) :
    IsAlgebraOf univ q S (reparam φ ≫ T) := by
  refine ⟨h.1, isSymMonFunctor_reparam_comp φ h.2.1, isLocallyConstant_reparam_comp φ h.2.2.1, ?_⟩
  exact (congrArg (fun F => AreNaturallyEquivalentOver q (F ≫ S) (IntervalFam.discs univ ≫
    reparam φ ≫ T)) (nerveMap_reparamIntervals_toOperators φ)).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (reparamIntervals φ)) h.2.2.2)

end ComparisonTheorems.IntervalAlgebra

end
