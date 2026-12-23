/-
The strings of 1-morphisms between the objects of an (n+1)-category.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.TensorPullback
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictPart
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.VertexFibre
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.NCategory

/-!
# The strings between the objects of an (n+1)-category form an n-category

A string between objects is a simplex of the part with a discrete space of objects. Strings of
length one are the arrows between two families of objects, and longer ones are homotopy fibre
products of shorter ones over the objects.

## Main results

* `FurtherProofs.CatC.isNCategory_of_isHomotopyPullback`: levelwise homotopy pull-backs of
  n-categories are n-categories.
* `FurtherProofs.CatC.isCompleteNFoldSegal_strictRow`
* `FurtherProofs.CatC.isNCategory_strictRow`
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open HigherFusion.Condensation (isTruncatedMap_id_iff_isNCategory isTruncatedMap_id_of_levelwise)

universe u

noncomputable section

namespace FurtherProofs.CatC

variable {n : ℕ}

section HomotopyPullback

/-- The homotopy fibre product of homotopically discrete spaces is homotopically discrete. -/
theorem isHomotopicallyDiscrete_hoPullback {A B Z : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex Z] (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsHomotopicallyDiscrete A) (hB : IsHomotopicallyDiscrete B)
    (hZ : IsHomotopicallyDiscrete Z) : IsHomotopicallyDiscrete (hoPullback f g) := by
  have kD (S : Type u) : SSet.KanComplex (discrete.obj S) := discrete_kanComplex S
  have e {K L : SSet.{u}} (h : K ⟶ L) : h ≫ discreteHomEquiv.symm id =
      discreteHomEquiv.symm id ≫ discrete.map (↾(SSet.mapπ₀ h)) :=
    discrete_hom_ext fun x => Eq.trans (discreteHomEquiv_symm_app id (h.app _ x))
      (congrArg (SSet.mapπ₀ h) (discreteHomEquiv_symm_app id x)).symm
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hA hB hZ (e f) (e g)
  obtain ⟨w, hw⟩ := (exists_isWeakEquivalence_hoPullback_lift_discrete_iff _ _ _ _).2
    (IsPullback.of_hasPullback (↾(SSet.mapπ₀ f)) (↾(SSet.mapπ₀ g)))
  exact (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hM).2
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hw).1
      (isWeakEquivalence_toComponents_discrete _))

/-- A levelwise homotopy pull-back of n-categories is an n-category. -/
theorem isNCategory_of_isHomotopyPullback {P A B Z : NUpleSimplicialSpace.{u} n}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : ∀ K, IsHomotopyPullback (a.app K) (b.app K) (f.app K) (g.app K))
    (hP : IsCompleteNFoldSegal P) (hA : IsNCategory A) (hB : IsNCategory B)
    (hZ : IsNCategory Z) : IsNCategory P := by
  induction n with
  | zero =>
    have := hA.1.2.1 (zeroIndex 0)
    have := hB.1.2.1 (zeroIndex 0)
    have := hZ.1.2.1 (zeroIndex 0)
    exact ⟨hP, (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (h _).isWeakEquivalence_lift).2 (isHomotopicallyDiscrete_hoPullback _ _ hA.2 hB.2 hZ.2)⟩
  | succ n ih =>
    refine ⟨hP, fun x y => ?_⟩
    have hz (x : P.Obj) : objMap g (objMap b x) = objMap f (objMap a x) :=
      (congrArg (fun t => t.app (op ⦋0⦌) x) (h (op (zeroIndex (n + 1)))).w).symm
    refine ih (a := homSpaceMap a x y) (b := homSpaceMap b x y)
      (f := homSpaceMap f _ _) (g := homSpaceMapOfEq g (hz x) (hz y)) (fun k => ?_)
      (isCompleteNFoldSegal_homSpace hP x y) (hA.2 _ _) (hB.2 _ _) (hZ.2 _ _)
    have := hP.2.1
    have := hA.1.2.1
    have := hB.1.2.1
    have := hZ.1.2.1
    have kT (K : SSet.{u}) [SSet.KanComplex K] : SSet.KanComplex (K ⊗ K) := kanComplex_tensor K K
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
    have h₀ : IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) (𝟙 Δ[0]) (𝟙 Δ[0]) :=
      .of_isWeakEquivalence_lift rfl (isWeakEquivalence_hoPullback_lift_id (𝟙 Δ[0]))
    dsimp only [homSpaceMap, homSpaceMapOfEq, hoPullbackFunctor.map]
    exact IsHomotopyPullback.hoPullback_map (h (op ((consFunctor n).obj (⦋1⦌, k.unop)))) h₀
      (Bridge.isHomotopyPullback_tensorHom (h (op ((consFunctor n).obj (⦋0⦌, k.unop)))))
      _ _ _ _ _ _ _ _

end HomotopyPullback

/-- The powers of the levels of a complete fold Segal space by the vertices of a simplex form
one. -/
theorem isCompleteNFoldSegal_comp_vertexPower {Z : NUpleSimplicialSpace.{u} n}
    (hZ : IsCompleteNFoldSegal Z) (a : SimplexCategoryᵒᵖ) :
    IsCompleteNFoldSegal (Z ⋙ vertexPower.obj a) :=
  ⟨isNFoldSegal_comp_vertexPower hZ.1 (fun k => hZ.2.1 k.unop) a,
    fun k => @kanComplex_vertexPower a _ (hZ.2.1 k),
    fun i k => isCompleteSegalSpace_comp_vertexPower_obj (hZ.2.2 i k) a⟩

variable {X : NUpleSimplicialSpace.{u} (n + 1)} (hf : HasVertexFibrations X)

include hf

/-- The strings of a given length between the objects of a complete fold Segal space form one. -/
theorem isCompleteNFoldSegal_strictRow (hX : IsCompleteNFoldSegal X) (b : SimplexCategoryᵒᵖ) :
    IsCompleteNFoldSegal ((strictPart.obj X).curry.obj b) := by
  obtain ⟨κ, hκ⟩ := exists_strictPart_toHoPullback hf
  have hX' (b : SimplexCategoryᵒᵖ) : IsCompleteNFoldSegal (X.curry.obj b) :=
    ⟨hX.1.curry_obj b.unop, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj b.unop⟩
  have := discrete_kanComplex X.Obj
  have hQ := RelativeLoops.isCompleteNFoldSegal_hoPullbackFunctor
    ((curryMap (verticesMap X)).app b) ((curryMap (familiesMap X)).app b) (hX' b)
    (isCompleteNFoldSegal_comp_vertexPower (hX' _) b)
    (isCompleteNFoldSegal_comp_vertexPower (isCompleteNFoldSegal_const_of_kanComplex n _) b)
  exact (isCompleteNFoldSegal_iff_of_levelwise ((curryMap κ).app b)
    (fun _ => kanComplex_strictPart hf _) (fun k => hQ.2.1 k.unop) fun _ => hκ _).2 hQ

/-- The edges between the objects of an (n+1)-category form an n-category. -/
theorem isNCategory_strictEdges (hX : IsNCategory X) :
    IsNCategory ((strictPart.obj X).curry.obj (op ⦋1⦌)) := by
  obtain ⟨ψ, h⟩ := exists_marks X
  let D := (vertexPower.obj (op ⦋1⦌)).obj (discrete.obj X.Obj)
  let σ (v : Fin 2) : D ⟶ X.obj (op (zeroIndex (n + 1))) :=
    vertexPower.π (op ⦋1⦌) (discrete.obj X.Obj) v ≫ discreteVertexMap id
  have := discrete_kanComplex X.Obj
  have : SSet.KanComplex D := kanComplex_vertexPower _ _
  have hD : IsHomotopicallyDiscrete D := isWeakEquivalence_toComponents_discrete (Fin 2 → X.Obj)
  have sq (k) : IsPullback (((curryMap (strictPartι.app X)).app (op ⦋1⦌)).app k)
      (((curryMap ψ).app (op ⦋1⦌)).app k)
      ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      ((lift (RelativeLoops.family (σ 0)) (RelativeLoops.family (σ 1))).app k) := by
    refine (isPullback_strictPart h (op ((consFunctor n).obj (⦋1⦌, k.unop)))).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (TangleGeneral.Values.pairIso _).symm ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (lift_vertices_app k).symm.trans (Category.id_comp _).symm
    · exact Eq.trans rfl (Category.id_comp _).symm
  have w : (curryMap (strictPartι.app X)).app (op ⦋1⦌) ≫ _ = (curryMap ψ).app (op ⦋1⦌) ≫ _ :=
    NatTrans.ext (funext fun k => (sq k).w)
  have hc := isCompleteNFoldSegal_strictRow hf hX.1 (op ⦋1⦌)
  have hQ := RelativeLoops.isCompleteNFoldSegal_arrowsOver hX.1 (σ 0) (σ 1)
  refine (isTruncatedMap_id_iff_isNCategory hc).1
    (isTruncatedMap_id_of_levelwise (hoPullbackFunctor.lift w)
      (fun k => hc.2.1 k.unop) (fun k => hQ.2.1 k.unop) (fun k => ?_)
      ((isTruncatedMap_id_iff_isNCategory hQ).2
        (RelativeLoops.isNCategory_arrowsOver hX hD (σ 0) (σ 1))))
  have := fibration_edgeEnds hf k
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (sq k)

/-- The strings of a given length between the objects of an (n+1)-category form an n-category. -/
theorem isNCategory_strictRow (hX : IsNCategory X) (b : SimplexCategoryᵒᵖ) :
    IsNCategory ((strictPart.obj X).curry.obj b) := by
  let R := (strictPart.obj X).curry
  have hc := isCompleteNFoldSegal_strictRow hf hX.1
  have h₁ := isNCategory_strictEdges hf hX
  have h₀ : IsNCategory (R.obj (op ⦋0⦌)) := by
    have h := (((isTruncatedMap_id_iff_isNCategory (hc _)).2 h₁).postcomp
      (R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).precomp
        (R.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    rw [Category.id_comp, ← Functor.map_comp, ← op_comp, e, op_id, R.map_id] at h
    exact (isTruncatedMap_id_iff_isNCategory (hc _)).1 h
  obtain ⟨b⟩ := b
  induction b using SimplexCategory.rec with | _ m => ?_
  induction m with
  | zero => exact h₀
  | succ m ih =>
    exact isNCategory_of_isHomotopyPullback
      (a := R.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      (b := R.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      (f := R.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (g := R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (fun k =>
        ((isNFoldSegal_strictPart hf hX.1.1).isSegalSpace_curry_comp_evaluation k).2 m 1)
      (hc _) ih h₁ h₀

end FurtherProofs.CatC
