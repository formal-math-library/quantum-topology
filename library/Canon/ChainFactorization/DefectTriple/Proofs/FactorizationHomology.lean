/-
Factorization homology as a functor of the algebra, computed by the cubes inside manifolds.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.CubeSymMon
import Canon.ChainFactorization.DefectTriple
import Canon.ChainFactorization.DefectTriple.Proofs.ChiralFamily
import Canon.ChainFactorization.DefectTriple.Proofs.Good
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.ChainFactorization.CubeHomology
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AdjunctionFromCounit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Restrictions
import Canon.ChainFactorization.DefectTriple.Proofs.TransformationCurrying

/-!
# Existence of factorization homology

For a good target topological chiral homology, extended to a functor of the algebra, is left
adjoint to restriction to the unions of cubes: its restriction is equivalent to the identity, and
the comparison with a symmetric monoidal functor on framed manifolds is inverted by restriction
and at the functors that are themselves chiral homology.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isFactorizationHomology_isPointwiseChiralHomology`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology FactorizationHomology.CubeCollage
open ChainFactorization (IsFactorizationHomology IsRestrictionAlong)

noncomputable section

namespace FieldTheoryResults.DefectTriple

universe u

/-- A map with a parameter taken at a parameter is a member. -/
theorem atVertex_whiskerLeft_comp {X L M V : SSet.{u}} (r : L ⟶ M) (G : X ⊗ M ⟶ V) (l : L _⦋0⦌) :
    atVertex l ≫ X ◁ r ≫ G = atVertex (r.app _ l) ≫ G := by
  rw [← Category.assoc]
  refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp [SSet.const_comp]

/-- The inclusion of the unions of cubes in the framed manifolds is symmetric monoidal. -/
theorem isSymMonFunctor_cubeFamilies_ι (n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj.{u} n) (FrOp.proj.{u} n) (cubeFamilies n).ι := by
  have hin : InnerFibration (FrOp.proj.{u} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) (FrOp.proj.{u} n)
  have := FrOp.isSymMonFunctor_cubeFamilies_of_isExact (F := 𝟙 _) hin (Category.id_comp _)
    fun X Y f hf ↦ FrOp.isCoCartesianEdge_of_isExact hf
  rwa [Category.comp_id] at this

variable {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- **Factorization homology exists for a good target**, and its value at each algebra is
topological chiral homology; restricted to the unions of cubes it is equivalent to the identity. -/
theorem exists_isFactorizationHomology_isPointwiseChiralHomology_of_isGood
    (hq : InfinityCat.IsSymmetricMonoidal q) (hS : (symmetricMonoidal hq).IsGood) :
    ∃ G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) q : SSet.{1}),
      IsFactorizationHomology q G ∧ IsPointwiseChiralHomology q G ∧
        ∀ res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
            (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}),
          IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) q (cubeFamilies n).ι res →
            AreNaturallyEquivalent (𝟙 _) (G ≫ res) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  let A : SSet.{1} := FunTensor (cubeFamilies.proj.{1} n) q
  let D : SSet.{1} := FunTensor (FrOp.proj.{1} n) q
  have hA : Quasicategory A := inferInstance
  have hD : Quasicategory D := inferInstance
  let j := (cubeFamilies.{1} n).ι
  let evA := MonoidalClosed.uncurry (FunTensor (cubeFamilies.proj.{1} n) q).ι
  let evD := MonoidalClosed.uncurry (FunTensor (FrOp.proj.{1} n) q).ι
  have hevA : evA ≫ q = fst _ A ≫ cubeFamilies.proj n := uncurry_funTensor_ι_comp _ q
  have hevD : evD ≫ q = fst _ D ≫ FrOp.proj n := uncurry_funTensor_ι_comp _ q
  have hmA : ∀ a, IsSymMonFunctor (cubeFamilies.proj n) q (atVertex a ≫ evA) := fun a ↦
    (congrArg (IsSymMonFunctor (cubeFamilies.proj n) q)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ a)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 a.2.2)
  obtain ⟨res, hres⟩ := exists_isRestrictionAlong (isSymMonFunctor_cubeFamilies_ι n) q
  have hevres : _ ◁ res ≫ evA = j ▷ D ≫ evD := by
    rw [← MonoidalClosed.uncurry_natural_left, hres, MonoidalClosed.uncurry_pre_app]
  -- the functor
  obtain ⟨GA, hGA, αA, memA, -⟩ := exists_chiralFamily hq hS evA hevA hmA
  let G : A ⟶ D := Subcomplex.lift (MonoidalClosed.curry GA)
    (range_curry_le_funTensor GA hGA fun a ↦ (memA a).1)
  have hGι : MonoidalClosed.uncurry (G ≫ (FunTensor (FrOp.proj.{1} n) q).ι) = GA := by
    rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  have hGval : ∀ a, (homVertexEquiv _ _).symm (G.app _ a).1 = atVertex a ≫ GA := fun a ↦
    (homVertexEquiv_symm_eq_atVertex_comp G a).trans (by rw [hGι])
  -- the unit is invertible
  have hGres : MonoidalClosed.uncurry ((G ≫ res) ≫ (FunTensor (cubeFamilies.proj.{1} n) q).ι) =
      j ▷ A ≫ GA := by
    rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app, hGι]
  obtain ⟨Ha, Ha₀, Ha₁, Hab, Hai⟩ := αA.symm_of_nerve.exists_invertibleTransformation
  obtain ⟨a, a₀, a₁, ae⟩ := exists_transformation_of_family (f := 𝟙 A) (g := G ≫ res)
    (p := cubeFamilies.proj.{1} n) (q := q) Ha (by rw [Ha₀, Category.id_comp])
    (by rw [Ha₁, hGres]) (Hab.trans (congrArg (_ ≫ ·) hevA))
  have hai : IsInvertibleTransformation a := by
    refine isInvertibleTransformation_of_tracks a (ψ := 𝟙 _)
      (by rw [ae, id_whiskerRight, Category.id_comp]) fun z ↦ ?_
    exact (isInvertibleTransformation_iff_edges _).1 Hai z
  refine ⟨G, RefinedNotions.isFactorizationHomology_iff.2 ⟨res, hA, hD, hres, ?_⟩, fun x ↦ ?_,
    fun res' hres' ↦ ?_⟩
  rotate_left
  · obtain ⟨-, ⟨F₁, hF₁, hch⟩, -⟩ := memA x
    rw [hGval]
    exact ⟨F₁, hF₁, hch, (congrArg (AreNaturallyEquivalentOver q _)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        (FunTensor (cubeFamilies.proj.{1} n) q).ι x)).mpr
          (αA.precomp_of_quasicategory (atVertex x))⟩
  · obtain rfl : res' = res := (cancel_mono _).1 (hres'.trans hres.symm)
    exact ⟨a, a₀, a₁, hai⟩
  -- the counit through the universal family with the parameter in functors on manifolds
  let P := FrOp.{1} n ◁ res ≫ GA
  have hP : P ≫ q = fst _ D ≫ FrOp.proj n := by
    rw [Category.assoc, hGA, whiskerLeft_fst_assoc]
  have hjP : AreNaturallyEquivalentOver q (j ▷ D ≫ P) (j ▷ D ≫ evD) := by
    rw [← hevres, ← whisker_exchange_assoc]
    exact αA.precomp_of_quasicategory _
  obtain ⟨GD, hGD, -, -, univ⟩ := exists_chiralFamily hq hS (j ▷ D ≫ evD)
    (by rw [Category.assoc, hevD, whiskerRight_fst_assoc]) (fun d ↦ by
      rw [← hevres, atVertex_whiskerLeft_comp]
      exact hmA _)
  obtain ⟨L₁, L₁₀, L₁₁, L₁b, L₁i⟩ := univ P hP hjP
  obtain ⟨E, E₀, E₁, Eb, Ei⟩ := univ evD hevD (AreNaturallyEquivalentOver.refl_of_quasicategory q _)
  have hL : AreNaturallyEquivalentOver q GD P :=
    InfinityCat.areNaturallyEquivalentOver_of_transformation L₁ L₁₀ L₁₁
      (L₁b.trans (congrArg (_ ≫ ·) hGD.symm))
      ((isInvertibleTransformation_iff_edges _).2 fun z ↦ L₁i z.1 z.2 (Or.inr (by
        rw [atVertex_whiskerLeft_comp]
        exact (memA _).2.2)))
  obtain ⟨L₂, L₂₀, L₂₁, L₂b, L₂i⟩ := hL.symm_of_nerve.exists_invertibleTransformation
  obtain ⟨Hc, Hc₀, Hc₁, Hcb, Hci⟩ := exists_composite_transformation (π := q) L₂ E L₂₀
    (L₂₁.trans E₀.symm) L₂b (Eb.trans (congrArg (_ ≫ ·) hP.symm))
  have hci : ∀ x d, (x ∈ (cubeFamilies.{1} n).obj _ ∨ IsExtendedFromCubes q (atVertex d ≫ evD)) →
      IsEquivalenceEdge_o (Edge.mk' (track Hc ((x, d) : (FrOp.{1} n ⊗ D) _⦋0⦌))) := fun x d h ↦
    Hci _ ((isInvertibleTransformation_iff_edges _).1 L₂i _) (Ei x d h)
  obtain ⟨c, c₀, c₁, ce⟩ := exists_transformation_of_family (f := res ≫ G) (g := 𝟙 D)
    (p := FrOp.proj.{1} n) (q := q) Hc
    (by rw [Hc₀, Category.assoc, MonoidalClosed.uncurry_natural_left, hGι])
    (by rw [Hc₁, E₁, Category.id_comp]) (Hcb.trans (congrArg (_ ≫ ·) hP))
  refine nonempty_adjunction_of_counit (C := ⟨A, hA⟩) (D := ⟨D, hD⟩) (ObjectProperty.homMk G)
    (ObjectProperty.homMk res) a₀ a₁ hai c₀ c₁ ?_ ?_
  · show IsInvertibleTransformation (G ▷ Δ[1] ≫ c)
    refine isInvertibleTransformation_of_tracks _ (H := Hc) (ψ := FrOp.{1} n ◁ G) ?_ fun z ↦ ?_
    · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← associator_naturality_middle_assoc,
        ce]
    · refine hci z.1 (G.app _ z.2) (Or.inr ?_)
      refine (congrArg (IsExtendedFromCubes q) ?_).mpr (memA z.2).2.2
      rw [← hGval]
      exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm
  · show IsInvertibleTransformation (c ≫ res)
    refine isInvertibleTransformation_of_tracks _ (H := Hc) (ψ := j ▷ D) ?_ fun z ↦ ?_
    · rw [Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
        ← associator_naturality_left_assoc, ce]
    · exact hci z.1.1 z.2 (Or.inl z.1.2)

/-- **Factorization homology exists for a ⊗-presentable target**, and its value at each algebra
is topological chiral homology. -/
theorem exists_isFactorizationHomology_isPointwiseChiralHomology (n : ℕ)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    ∃ G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}),
      IsFactorizationHomology C.proj G ∧ IsPointwiseChiralHomology C.proj G :=
  (exists_isFactorizationHomology_isPointwiseChiralHomology_of_isGood C.isSymmetricMonoidal
    (isGood_straighten C.isSymmetricMonoidal hC.2.2.1.1 hC.2.2.2)).imp fun _ h ↦ ⟨h.1, h.2.1⟩

end FieldTheoryResults.DefectTriple
