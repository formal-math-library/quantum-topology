import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ConstantAlgebra
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.CircleHalves
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.Replacement
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyEnds

/-!
# The folding of the circles of sheaves on a stack

Let `P` be a product over `S` of two copies of a perfect stack `X`, with diagonal `δ`.  The algebra
of the sheaves on `X` has families of sheaves on copies of `X` at the cells of the circles made from
doubles.  Putting mirrored cells together gives the families on the tuples `(X, P, …, P, X)`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main definitions and results

* `FurtherNotions.TraceBar.overDiagonal`: the stack `X` over `P`.
* `FurtherNotions.TraceBar.fold`: the map from copies of `X` to the tuples `(X, P, …, P, X)`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples IntegralTransform.Surface FurtherTheory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k] {S : Prestack k} {X P : PerfectOver S}

/-- The stack `X` over `P`, by a map. -/
abbrev overDiagonal (δ : X ⟶ P) : PerfectOver P.obj.left :=
  ⟨Over.mk δ.hom.left, X.property⟩

variable {δ : X ⟶ P} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X)

include h₁ in
/-- The map of `X` over `P` to `X` is the identity of stacks. -/
theorem toBase_overDiagonal_left : (toBase (overDiagonal δ) ≫ φ₁).hom.left = 𝟙 X.obj.left :=
  congrArg (fun f : X ⟶ X => f.hom.left) h₁

include h₁ h₂ in
/-- Both projections give the same map. -/
theorem toBase_overDiagonal_comp : toBase (overDiagonal δ) ≫ φ₁ = toBase (overDiagonal δ) ≫ φ₂ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((toBase_overDiagonal_left h₁).trans (toBase_overDiagonal_left h₂).symm))

include h₁ in
/-- It is an isomorphism. -/
theorem isIso_toBase_overDiagonal : IsIso (toBase (overDiagonal δ) ≫ φ₁) := by
  have : IsIso ((isPerfectOver S).ι.map (toBase (overDiagonal δ) ≫ φ₁)) := by
    have : IsIso ((Over.forget S).map ((isPerfectOver S).ι.map (toBase (overDiagonal δ) ≫ φ₁))) :=
      (congrArg IsIso (toBase_overDiagonal_left h₁)).mpr (inferInstanceAs (IsIso (𝟙 X.obj.left)))
    exact isIso_of_reflects_iso _ (Over.forget S)
  exact isIso_of_reflects_iso _ (isPerfectOver S).ι

/-- The positions of the circles made from doubles. -/
abbrev circles : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u} :=
  DeltaN.doubleCircle ⋙ AssociativeCut.forgetOrders

variable (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left} (φA : R ⟶ A) (φB : R ⟶ B)

/-- The folding of the circles puts mirrored positions together. -/
abbrev foldPositions : circles.{u + 2} ⟶ tuples hP φA φB ⋙ toFinPtd :=
  DeltaN.circleFolding

/-- The halves of the circles. -/
abbrev side (a : (DeltaN.{u} 1)ᵒᵖ) (i : Fin (circles.obj a).card) : Bool :=
  DeltaN.half (a.unop.shape 0).len i

/-- Positions that are not at an end come from the same half. -/
theorem isEnd_or_side_eq {a b : (DeltaN.{u + 2} 1)ᵒᵖ} (f : a ⟶ b) {i i' j}
    (h : circles.map f i = some i') (h' : (foldPositions hP φA φB).app b i' = some j) :
    IsEnd hP φA φB b j ∨ side a i = side b i' := by
  obtain rfl : HigherCat.cutIndex (DeltaN.doubleMap (f.unop 0)).toOrderHom i = i' :=
    Option.some.inj h
  obtain rfl : DeltaN.barNum b.unop (DeltaN.foldCell (b.unop.shape 0).len _) = j :=
    Option.some.inj h'
  by_cases h₀ : (HigherCat.cutIndex (DeltaN.doubleMap (f.unop 0)).toOrderHom i : ℕ) = 0
  · exact .inl (.inl (congrArg (DeltaN.barNum b.unop) (DeltaN.foldCell_eq_zero_iff.2 h₀)))
  by_cases h₁ : (HigherCat.cutIndex (DeltaN.doubleMap (f.unop 0)).toOrderHom i : ℕ) =
      (b.unop.shape 0).len + 1
  · exact .inl (.inr (congrArg (DeltaN.barNum b.unop) (DeltaN.foldCell_eq_last_iff.2 h₁)))
  · exact .inr (DeltaN.half_cutIndex (f.unop 0) i h₀ h₁)

/-- Just one position is put at each end. -/
theorem exists_unique_position_isEnd {a : (DeltaN.{u + 2} 1)ᵒᵖ} {j} (h : IsEnd hP φA φB a j) :
    ∃ i, (foldPositions hP φA φB).app a i = some j ∧
      ∀ i', (foldPositions hP φA φB).app a i' = some j → i' = i := by
  have hc : ∀ m, m < 2 * (a.unop.shape 0).len + 2 → m < (circles.obj a).card := fun _ h => h
  obtain rfl | rfl := h
  · refine ⟨⟨0, Nat.succ_pos _⟩, congrArg (some ∘ DeltaN.barNum a.unop)
      (DeltaN.foldCell_eq_zero_iff.2 rfl), fun i' h => Fin.ext ?_⟩
    exact DeltaN.foldCell_eq_zero_iff.1 ((DeltaN.barNum a.unop).injective (Option.some.inj h))
  · refine ⟨⟨(a.unop.shape 0).len + 1, hc _ (by omega)⟩, congrArg (some ∘ DeltaN.barNum a.unop)
      (DeltaN.foldCell_eq_last_iff.2 rfl), fun i' h => Fin.ext ?_⟩
    exact DeltaN.foldCell_eq_last_iff.1 ((DeltaN.barNum a.unop).injective (Option.some.inj h))

/-- Two positions, one of each half, are put at every other position. -/
theorem exists_positions {a : (DeltaN.{u + 2} 1)ᵒᵖ} {j} (h : ¬ IsEnd hP φA φB a j) :
    ∃ i₁ i₂, (foldPositions hP φA φB).app a i₁ = some j ∧
      (foldPositions hP φA φB).app a i₂ = some j ∧ side a i₁ = true ∧ side a i₂ = false ∧
        ∀ i', (foldPositions hP φA φB).app a i' = some j → i' = i₁ ∨ i' = i₂ := by
  obtain ⟨z, rfl⟩ := (DeltaN.barNum a.unop).surjective j
  have h₀ : (z : ℕ) ≠ 0 := fun e => h (.inl (congrArg (DeltaN.barNum a.unop) (Fin.ext e)))
  have h₁ : (z : ℕ) ≠ (a.unop.shape 0).len + 1 := fun e =>
    h (.inr (congrArg (DeltaN.barNum a.unop) (Fin.ext e)))
  have hz := z.2
  have hc : ∀ m, m < 2 * (a.unop.shape 0).len + 2 → m < (circles.obj a).card := fun _ h => h
  refine ⟨⟨z, hc _ (by omega)⟩, ⟨2 * (a.unop.shape 0).len + 2 - z, hc _ (by omega)⟩,
    congrArg (some ∘ DeltaN.barNum a.unop) (DeltaN.foldCell_eq_iff.2 (.inl rfl)),
    congrArg (some ∘ DeltaN.barNum a.unop) (DeltaN.foldCell_eq_iff.2 (.inr ⟨rfl, h₀⟩)),
    decide_eq_true ?_, decide_eq_false ?_, fun i' h => ?_⟩
  · change (z : ℕ) ≤ _
    omega
  · change ¬ 2 * (a.unop.shape 0).len + 2 - (z : ℕ) ≤ _
    omega
  · exact (DeltaN.foldCell_eq_iff.1 ((DeltaN.barNum a.unop).injective (Option.some.inj h))).imp
      Fin.ext fun h => Fin.ext h.1

/-- The map from the copies of `X` at the circles to the tuples `(X, P, …, P, X)`. -/
def fold : circles.{u + 2} ⋙ everywhere X ⟶
    tuples hP (𝟙 (overDiagonal δ)) (𝟙 (overDiagonal δ)) :=
  ofWords hP _ _ φ₁ φ₂ (toBase_overDiagonal_comp h₁ h₂) (toBase_overDiagonal_comp h₁ h₂)
    (foldPositions hP _ _) side (isEnd_or_side_eq hP _ _)

/-- **It consists of products.** -/
theorem isProductMap_fold (hprod : IsProductOver φ₁.hom φ₂.hom) (a : (DeltaN.{u + 2} 1)ᵒᵖ) :
    IsProductMap ((fold h₁ h₂ hP).app a) :=
  isProductMap_ofWords hP _ _ (toBase_overDiagonal_comp h₁ h₂) (toBase_overDiagonal_comp h₁ h₂)
    (isEnd_or_side_eq hP _ _) (isIso_toBase_overDiagonal h₁) (isIso_toBase_overDiagonal h₁) hprod a
    (fun _ => exists_unique_position_isEnd hP _ _) fun _ => exists_positions hP _ _

variable (hS : IsPerfectQC S) (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

/-- The values of the algebra of `X` at the circles are the copies of `X` there. -/
theorem doubleCircleMap_underlyingAssociative :
    doubleCircleMap.{u + 2} ≫
        underlyingAssociative (baseProj hS Φ hΦ hpure) (constantAlgebra hS Φ hΦ hpure X) =
      chains (circles.{u + 2} ⋙ everywhere X) ≫ tupleModules hS Φ hΦ hpure :=
  congrArg (doubleCircleMap.{u + 2} ≫ AssociativeCut.forgetMap ≫ ·)
    (algebraSection_algebraOfOperadMap (isOperadMap_chains_everywhere hS Φ hΦ hpure X))

include h₁ h₂ hΦ₀ hΦF in
/-- **The folding of the values at the circles to the bar construction**, for ends `A` and `B` that
are equivalent to `X` over `P`. -/
theorem exists_folding (hprod : IsProductOver φ₁.hom φ₂.hom) {φA φB} (a : overDiagonal δ ⟶ A)
    (b : overDiagonal δ ⟶ B) (c : overDiagonal δ ⟶ R) (ha : c ≫ φA = a) (hb : c ≫ φB = b)
    (ha' : equivalencesOverBase P a) (hb' : equivalencesOverBase P b) :
    ∃ k : nerve (DeltaN.{u + 2} 1)ᵒᵖ ⊗ Δ[1] ⟶
        (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
          SSet.{u + 2}),
      k ≫ baseProj hS Φ hΦ hpure = nerveHomotopy DeltaN.circleFolding ∧
      ι₀ ≫ k = doubleCircleMap ≫
        underlyingAssociative (baseProj hS Φ hΦ hpure) (constantAlgebra hS Φ hΦ hpure X) ∧
      ι₁ ≫ k = nerveMap (Join.inclLeft _ _) ≫ cone hS Φ hΦ hpure hP φA φB ∧
      ∀ x : (NDelta.{u + 2} 1) _⦋0⦌, IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) := by
  have hq := isSymmetricMonoidal_baseProj hS Φ hΦ hpure hasTransports_prLTensor.{u}
  have := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 2} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 2}))
  have hfold : ∀ x : (nerve (DeltaN.{u + 2} 1)ᵒᵖ) _⦋0⦌, IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
        homotopy hS Φ hΦ hpure (fold h₁ h₂ hP))) := fun x => by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    rw [homotopy_component]
    exact isCoCartesianEdge_tupleModules_of_products hS Φ hΦ hpure hasTransports_prLTensor.{u}
      (sendsProductsToCoCartesian hS Φ hΦ hpure hΦ₀ hΦF) _ (isProductMap_fold h₁ h₂ hP hprod a)
  obtain ⟨k, hk, hk₀, hk₁, hkc⟩ := exists_coCartesianHomotopy_of_areNaturallyEquivalentOver
    hq.isCoCartesianFibration _ hfold (CatTransfer.areNaturallyEquivalentOver_symm
      hq.isCoCartesianFibration (areNaturallyEquivalentOver_tuples hP a b c
        (ha.trans (Category.id_comp a).symm) (hb.trans (Category.id_comp b).symm) hS Φ hΦ hpure hΦ₀
        hΦF ha' hb'))
  exact ⟨k, hk.trans (homotopy_proj hS Φ hΦ hpure _), hk₀.trans
    ((ι₀_homotopy hS Φ hΦ hpure _).trans
      (doubleCircleMap_underlyingAssociative hS Φ hΦ hpure).symm), hk₁, hkc⟩

end FurtherNotions.TraceBar

end
