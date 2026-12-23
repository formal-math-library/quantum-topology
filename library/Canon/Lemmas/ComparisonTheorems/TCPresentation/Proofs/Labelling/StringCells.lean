/-
The diagrams of the values of strings of level diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.CellDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ChainPlaces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringFamily
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Cells

/-!
# The diagrams of the values of strings

The value, at the identity of `⟨1⟩`, of the point of a chain of icons of normal strings of level
diagrams is the diagram of this chain at the places of chains.

## Main results

* `ComparisonTheorems.TCPresentation.pointValue_eq_family`: the value of a point from its family.
* `ComparisonTheorems.TCPresentation.cellDiagram_eq_stringDiagramOver`: the diagram of the values.
-/

universe u w

open CategoryTheory Simplicial MonoidalCategory Opposite Canon
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section Total

variable {O D L P : SSet.{u}}

/-- The map of three variables of a constant family. -/
theorem totalMap_const (z : ((ihom D).obj ((ihom O).obj P)) _⦋0⦌) :
    totalMap (SSet.const z : L ⟶ _) =
      fst _ _ ≫ MonoidalClosed.uncurry ((homVertexEquiv D _).symm z) := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv D _).surjective z
  rw [Equiv.symm_apply_apply, totalMap, StrongArrows.const_homVertexEquiv,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

end Total

open StrongArrows (family)

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K : Fin (n + 1 + m) → SimplexCategory}

/-- The value of a point as the value of its family at the identity of `⟨1⟩`. -/
theorem pointValue_eq_family (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    pointValue y = lift (snd _ _) (lift (SSet.const (gammaIdentity (1 : ℕ))) (fst _ _)) ≫
      MonoidalClosed.uncurry (family (StrongArrows.chainMap y)) := by
  let g := StrongArrows.chainMap y
  have h : levelValue (L := Δ[0]) (SSet.const y) = fst _ _ ≫
      (MonoidalClosed.uncurry g ≫ fst _ _) ≫ evalAt (gammaIdentity (1 : ℕ)) _ := by
    refine (congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _) (totalMap_const
      (P := rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)) y)).trans ?_
    rfl
  let t := MonoidalClosed.uncurry g ≫ fst _ _
  have h' : t ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) =
      lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ _ ◁ t :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [pointValue, h, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    HigherCat.Bridge.evalAt, ← Category.assoc, h', Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, Category.comp_id, family, MonoidalClosed.uncurry_curry,
    ← Category.assoc]
  exact congrArg (· ≫ MonoidalClosed.uncurry t) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))

section Strings

open Points

variable {k : Type w} [Field k] {K : Fin (1 + 1 + 1) → SimplexCategory}
  {V : Fin ((K 1).len + 1) → LevelData k 1 (Fin ((K 0).len + 1))}
  {X : Fin ((K 2).len + 1) ⥤ LevelString V} {hX : ∀ i, IsNormal (X.obj i)}
  {y : (((rowsAmbient (rows (RexOp.{w} k)) 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌}

/-- The places of chains of families of algebras. -/
abbrev placeChain (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) (b : SimplexCategory) :
    NDelta.over.{u} I ⊗ SSet.stdSimplex.{u}.obj b ⟶
      nerve (Fin (b.len + 1) × Place.{u} A.card (I 0).len) :=
  lift (snd _ _) (lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 A)))) (fst _ _)) ≫ placeMap A I b

/-- The places of chains at equal indices. -/
theorem placeChain_heq (A : FinPtd.{u}) {I I' : Fin 1 → SimplexCategory} (b : SimplexCategory)
    (h : I = I') : (NDelta.overFunctor.{u} 1).map (eqToHom h) ▷ _ ≫ placeChain A I' b ≍
      placeChain A I b := by
  subst h
  refine heq_of_eq ?_
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  exact Category.id_comp _

/-- The first entry of a multi-index is the multi-index of the algebras. -/
theorem firstIndex_hom (K : Fin (1 + 1 + 1) → SimplexCategory) (h : (fun _ => K 0) =
    (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K)) : (firstIndex K).hom = eqToHom h := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (eqToHom_pi_apply h 0).symm

/-- The places of the diagrams of the values of points. -/
theorem cellIncl_comp_placeChain : (cellIncl.{u} K).hom ≫ placeChain (FinPtd.ofGamma.obj (1 : ℕ))
    ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K)) (K 1) =
      placeProd (K 1).len (chainPlaces (K 0).len) := by
  have h : (fun _ => K 0) = (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) :=
    funext fun i => congrArg K (by fin_cases i; rfl)
  refine Eq.trans ?_ (eq_of_heq (placeChain_heq (FinPtd.ofGamma.obj (1 : ℕ)) (K 1) h))
  refine congrArg (· ≫ _) ?_
  refine (MonoidalCategory.tensorHom_id _ _).trans ?_
  exact congrArg (fun f => (NDelta.overFunctor.{u} 1).map f ▷ _) (firstIndex_hom K h)

/-- The diagram of the point of a chain of icons of normal strings. -/
theorem cellDiagram_eq_stringDiagramOver (h : family (StrongArrows.chainMap y) =
    stringFamily (b := K 1) (I := (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K))
      (l := (dropFunctor (1 + 1) 1).obj K) X hX) :
    cellDiagram y = stringDiagramOver (chainPlaces (K 0).len) X hX := by
  rw [cellDiagram, Equiv.symm_apply_eq, homEquiv_comap]
  refine (congrArg ((cellIncl K).hom ≫ ·) ((pointValue_eq_family y).trans
    (congrArg (fun F => _ ≫ F) ((congrArg MonoidalClosed.uncurry h).trans
      (MonoidalClosed.uncurry_curry _))))).trans ?_
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ _) cellIncl_comp_placeChain)

end Strings

end ComparisonTheorems.TCPresentation
