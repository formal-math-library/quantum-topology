import Canon.CategoryTheory.Presentable.DGCategory.Rigid.CoMonoidal
import Canon.InfinityCat.LeftModuleObject.Sanity
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap

/-!
# Tests for co-monoidal DG categories

The base `R` is a co-monoidal DG category over itself, with equivalences as comultiplication and
counit, and it is a comodule over itself.
-/

namespace ComplementaryLemmas.CoMonoidalTests

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

section General

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {A : NDelta.{u} 1 ⟶ C}

/-- A section with coCartesian edges, the trivial algebra, is a coalgebra. -/
theorem isCoalgebraObject_of_isCoCartesianEdge (hA : A ≫ p = 𝟙 _)
    (h : ∀ e, IsCoCartesianEdge p (A.app _ e)) :
    IsCoalgebraObject p (twistedDiagonal _ ≫ snd _ _ ≫ A) where
  comp_proj := by rw [Category.assoc, Category.assoc, hA, Category.comp_id]
  isCoCartesianEdge _ _ := h _

/-- The trivial algebra is a comodule over itself. -/
theorem exists_isLeftComodule_of_isCoCartesianEdge [IsDeltaMonoidal 1 p] (hA : A ≫ p = 𝟙 _)
    (h : ∀ e, IsCoCartesianEdge p (A.app _ e)) :
    ∃ N, IsLeftComodule p (selfTensored.toOperad p) N ∧
      N ≫ selfTensored.toOperad p = twistedDiagonal _ ≫ snd _ _ ≫ A := by
  obtain ⟨M, hM, hs, -⟩ := LeftModuleObjectSanity.exists_regular_module
    (A := A) (p := p) ⟨hA.trans rfl, fun _ _ _ => h _⟩
  have e : (twistedDiagonal _ ≫ snd _ _ ≫ M) ≫ selfTensored.toOperad p =
      twistedDiagonal _ ≫ snd _ _ ≫ A := by
    rw [Category.assoc, Category.assoc, hM.comp_toOperad]
  refine ⟨_, ⟨e ▸ isCoalgebraObject_of_isCoCartesianEdge hA h, fun a _ => ?_⟩, e⟩
  refine selfTensored.isCoCartesianEdge_toBase IsDeltaMonoidal.isCoCartesianFibration ?_
  exact (congrArg (IsCoCartesianEdge p) (congrArg (fun φ : NDelta.{u} 1 ⟶ C => φ.app _
    ((twistedDiagonal _ ≫ snd _ _).app _ a)) hs)).mpr (h _)

end General

variable (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌)
  [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj R)]

/-- There is a section of `R-mod` with coCartesian edges.  It consists of the powers of `R`. -/
theorem exists_section : ∃ A : NDelta.{u + 1} 1 ⟶ _, A ≫ linearCategories.{w} R = 𝟙 _ ∧
    ∀ e, IsCoCartesianEdge (linearCategories R) (A.app _ e) := by
  obtain ⟨O, hO, hOc⟩ := exists_isTrivial (commutativeModulesOver.proj PrLTensor.proj R)
  let A := pullback.lift (f := commutativeModulesOver.proj PrLTensor.proj R) (g := NDelta.cut 1)
    (NDelta.cut 1 ≫ O) (𝟙 _) (by rw [Category.assoc, hO]; simp)
  refine ⟨A, pullback.lift_snd _ _ _, fun e => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  exact (congrArg (IsCoCartesianEdge _) (congrArg (fun φ : NDelta.{u + 1} 1 ⟶ _ => φ.app _ e)
    (pullback.lift_fst _ _ _ : A ≫ _ = _))).mpr (hOc _)

/-- Example: the base `R` is a co-monoidal DG category over itself, with equivalences as structure maps,
and it is a comodule over itself. -/
theorem exists_coMonoidalDGCatCont : ∃ K : CoMonoidalDGCatCont.{w} R,
    (∀ e, IsCoCartesianEdge (linearCategories R) (K.1.app _ e)) ∧ Nonempty K.Comodule := by
  have := isDeltaMonoidal_associativeMonoidal (commutativeModulesOver.proj PrLTensor.proj R)
  obtain ⟨A, hA, h⟩ := exists_section R
  obtain ⟨N, hN, hN'⟩ := exists_isLeftComodule_of_isCoCartesianEdge hA h
  exact ⟨⟨_, isCoalgebraObject_of_isCoCartesianEdge hA h⟩, fun _ => h _, ⟨N, hN, hN'⟩⟩

end ComplementaryLemmas.CoMonoidalTests
