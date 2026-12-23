import Canon.Lemmas.Checks.PointedMorita.HalfSpaces
import Canon.Lemmas.Checks.PointedMorita.PointedAlgebras
import Canon.Lemmas.Checks.PointedMorita.Proofs.OpenRestriction
import Canon.Lemmas.Checks.Proofs.PointedMorita.AlgebraOfFactorization
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.FactorizationHomology.BoxOperad.Readings

/-!
# The objects of the pointed Morita category are factorization algebras

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` is built from
algebras with `n` compatible multiplications and their iterated bimodules.  For `n ≥ 1`, and if `S`
has small sifted colimits, its objects are the locally constant factorization algebras on `ℝⁿ`:
every such factorization algebra gives an object, and every object is given by one.  For the second
half one takes the factorization algebra on the standard cube, as a subset of `ℝⁿ`.

## Main results

* `FactorizationHomology.IsLocallyConstantFactorizationAlgebra.image`
* `HigherCat.PointedPresentation.exists_factorizationAlgebra`
* `HigherCat.IsPointedMoritaGamma.exists_factorizationAlgebras`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits TopologicalSpace Topology
open InfinityCat HigherCat FactorizationHomology Checks.PointedMorita NUpleSimplicialSpace
open ComparisonTheorems.TCPresentation

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The restriction of a locally constant factorization algebra along an open embedding is locally
constant. -/
theorem IsLocallyConstantFactorizationAlgebra.image {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y}
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    [Fact (T2Space Y ∧ SecondCountableTopology Y ∧ Nonempty (ChartedSpace (Fin n → ℝ) Y))]
    {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam Y) ⟶ C.total}
    (hA : IsLocallyConstantFactorizationAlgebra n C A) (he : IsOpenEmbedding e) :
    IsLocallyConstantFactorizationAlgebra n C (nerveMap (OpenFam.image he) ≫ A) := by
  refine ⟨hA.1.image he, fun U W hUW ⟨φ⟩ ⟨ψ⟩ => ?_⟩
  exact (congrArg (fun d => IsInvertibleEdge (SSet.Edge.mk' (A.app _ d)))
    (InfinityCat.nerveMap_app_mk₁ (OpenFam.image he) _)).mpr
      (hA.2 ⟨e '' U, he.isOpenMap _ U.isOpen⟩ ⟨e '' W, he.isOpenMap _ W.isOpen⟩ (Set.image_mono hUW)
        ⟨(he.isEmbedding.homeomorphImage U).symm.trans φ⟩
        ⟨(he.isEmbedding.homeomorphImage W).symm.trans ψ⟩)

/-- A locally constant factorization algebra on `ℝⁿ` is constructible for the flag without proper
subspaces. -/
theorem IsLocallyConstantFactorizationAlgebra.isFlagConstructible
    {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsLocallyConstantFactorizationAlgebra n C F) : IsFlagConstructible 0 C F := by
  have key {U : Opens (ULift.{u} (Fin n → ℝ))} (hU : IsOpenBox U) :
      Nonempty (U ≃ₜ (Fin n → ℝ)) := by
    obtain ⟨lo, hi, h, hU⟩ := hU
    obtain rfl : U = (RnBox.ofEnds lo hi h).openSet := Opens.ext (hU.trans (Set.ext fun x => by
      rw [SetLike.mem_coe, RnBox.mem_openSet, RnBox.mem_set, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
      exact Set.mem_univ_pi))
    exact RnBox.nonempty_openSet_homeomorph _
  exact ⟨hF.1, fun U W h hU hW _ => hF.2 U W h (key hU) (key hW)⟩

/-- The flag grid without boxes. -/
def emptyFlagGrid (n : ℕ) : CubeFlagGrid.{u} n 0 where
  base := ⟨op (DeltaN.of (zeroIndex n)), Quotient.mk _ (𝟙 _)⟩
  lo _ l := l.elim0
  hi _ l := l.elim0
  lo_lt_hi _ l := l.elim0
  hi_lt_lo _ l := l.elim0
  fits := ⟨𝟙 _, rfl, fun _ _ l => l.elim0⟩

/-- The flag grid without boxes is initial. -/
def emptyFlagGridInitial (n : ℕ) : IsInitial (emptyFlagGrid.{u} n) :=
  IsInitial.ofUniqueHom
    (fun g => ⟨⟨(deltaNInitial n).to g.base.1, by
      obtain ⟨f, hf⟩ := Quotient.exists_rep g.base.2
      exact (congrArg (Quotient.mk _) (DeltaN.hom_zero_ext _ f)).trans hf⟩, fun _ l => l.elim0⟩)
    fun g f => Subtype.ext (Subtype.ext ((deltaNInitial n).hom_ext _ _))

/-- The functor that shrinks `ℝⁿ` to the standard cube. -/
def CubeFlagGrid.toCube (n : ℕ) : CubeFlagGrid.{u} n 0 ⥤ CubeGrid.{u} n where
  obj g := ⟨⟨Over.mk (Y := g.base.1.unop) fun d => SimplexCategory.const _ _ 0,
      fun d l => shrink (g.lo d l), fun d l => shrink (g.hi d l)⟩,
    fun d l => ⟨neg_one_lt_shrink _, shrink_lt_one _, neg_one_lt_shrink _, shrink_lt_one _,
      strictMono_shrink (g.lo_lt_hi d l)⟩,
    fun d l l' h => strictMono_shrink (g.hi_lt_lo d l l' h)⟩
  map f := ⟨Over.homMk f.1.1.unop (DeltaN.hom_zero_ext _ _), fun d l l' h =>
    ⟨strictMono_shrink.monotone (f.2 d l l' h).1, strictMono_shrink.monotone (f.2 d l l' h).2⟩⟩

/-- The standard cube is the image of an open embedding of `ℝⁿ`. -/
theorem isOpenEmbedding_shrink (n : ℕ) :
    IsOpenEmbedding (coordinateMap.{u} fun _ : Fin n => shrink) :=
  isOpenEmbedding_coordinateMap (fun _ => strictMono_shrink) fun _ => continuous_shrink

/-- The boxes in the standard cube are the images of the boxes. -/
theorem CubeFlagGrid.toCube_comp_toOpenFam (n : ℕ) :
    toCube.{u} n ⋙ gridTuple n ⋙ BoxTuple.toOpenFam n =
      FlagGrid.toFam ⋙ OpenFam.image (isOpenEmbedding_shrink n) := by
  have : (OpenFam.index (ULift.{u} (Fin n → ℝ))).Faithful := ⟨fun h => Subtype.ext h⟩
  refine functor_eq_of_comp_eq (OpenFam.index _) (fun g => ?_) rfl
  refine congrArg (OpenFam.mk _) (funext fun i => Opens.ext ?_)
  refine Eq.trans ?_ (coordinateMap_image_box (fun _ => strictMono_shrink)
    (fun _ => continuous_shrink) _ _).symm
  have h (g : CubeGrid.{u} n) (i) :
      (Set.univ.pi fun d => Set.Ioo (g.cellLo i d) (g.cellHi i d)) = (gridBox g i).set :=
    (Set.ext fun y => Set.mem_univ_pi).trans (set_gridBox g i).symm
  exact congrArg (fun s => (ULift.down ⁻¹' s : Set (ULift.{u} (Fin n → ℝ)))) (h _ i).symm

end FactorizationHomology

namespace HigherCat

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)}

/-- Every object of the pointed Morita category is a locally constant factorization algebra on
`ℝⁿ`. -/
theorem PointedPresentation.exists_factorizationAlgebra (P : PointedPresentation S n B) (hn : 0 < n)
    (hP : P.HasSiftedColimits) (b : (B.obj (1 : ℕ)).Obj) :
    ∃ F, IsLocallyConstantFactorizationAlgebra n P.values F ∧ P.IsCell 0 F b := by
  have h := P.isPointedMoritaRows
  have hq := P.values.isSymmetricMonoidal
  have ht := IsPullback.of_hasPullback P.values.proj (NDelta.cut.{u + 1} n)
  obtain ⟨a, A, hb, hA, e₀⟩ := P.exists_isDeltaAlg ht b
  obtain ⟨F, hF, e⟩ := exists_factorizationAlgebra_of_isDeltaAlg hn hP.isGood ht hA
  have hF₁ := hF.image (isOpenEmbedding_shrink n)
  obtain ⟨F', hF', e₁, -⟩ := (h.1 _).exists_isOperadMap_lift hq hF₁.1.1
  let M := nerveMap (CategoryOfElements.π (globularMaps.{u + 1} (zeroIndex n))) ≫ a
  refine ⟨_, hF₁, M, F', hb, hF', e₁,
    (h.1 _).areNaturallyEquivalentOver_of_forget hq (emptyFlagGridInitial n) ?_ ?_⟩
  · have e₂ : a ≫ P.pointedProj.app (op (zeroIndex m)) = NDelta.cut n := by
      rw [← (h.1 (op (zeroIndex m))).2.1.1, ← Category.assoc, e₀, Category.assoc, ht.w,
        ← Category.assoc, hA.1, Category.id_comp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ _) (NDelta.pt fun _ => ⦋0⦌)).trans
      (cut_app_pt_zero hn)
  · have key := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (CubeFlagGrid.toCube n)) e
    have e₂ : nerveMap (CubeFlagGrid.toCube n) ≫ gridOpens n =
        nerveMap FlagGrid.toFam ≫ nerveMap (OpenFam.image (isOpenEmbedding_shrink n)) :=
      congrArg nerveMap (CubeFlagGrid.toCube_comp_toOpenFam n)
    rw [← Category.assoc (nerveMap (CubeFlagGrid.toCube n)) (gridOpens n), e₂, Category.assoc, ← e₁,
      ← e₀] at key
    exact key

/-- **For `n ≥ 1` the objects of the pointed Morita category of `S` are the locally constant
factorization algebras on `ℝⁿ`**, if `S` has small sifted colimits. -/
theorem IsPointedMoritaGamma.exists_factorizationAlgebras (h : IsPointedMoritaGamma S n B)
    (hn : 0 < n) (hS : h.presentation.HasSiftedColimits) :
    (∀ F, IsLocallyConstantFactorizationAlgebra n h.presentation.values F →
      ∃ b, h.presentation.IsCell 0 F b) ∧
      ∀ b : (B.obj (1 : ℕ)).Obj, ∃ F,
        IsLocallyConstantFactorizationAlgebra n h.presentation.values F ∧
          h.presentation.IsCell 0 F b :=
  ⟨fun _ hF => h.presentation.exists_isCell n.zero_le hF.isFlagConstructible,
    h.presentation.exists_factorizationAlgebra hn hS⟩

end HigherCat
