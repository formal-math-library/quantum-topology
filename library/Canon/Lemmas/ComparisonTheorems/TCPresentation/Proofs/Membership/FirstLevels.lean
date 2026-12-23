/-
Points of the Γ-object of composite algebras whose algebras are those of level diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.NormalStrings
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentAlgebras
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringMembership

/-!
# Points whose algebras are those of level diagrams

The first algebra of the point of a string of level diagrams is the algebra of the first of these
diagrams.  Let a natural family of maps from the anchored strings to the `Γ`-object of composite
algebras have this property.  Then the algebras that are equivalent to the one of a point of the
space of strings are given by the collages that write its level diagram.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.firstAlgebra_comp_firstNerve`: the first algebra of a string.
* `ComparisonTheorems.TCPresentation.WritesLevels`: natural families of maps that write level diagrams.
* `ComparisonTheorems.TCPresentation.isEquivalentToAlgebra_iff_of_reading`: the algebras that are
  equivalent to the one of a point.
-/

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge
open Published2.DuskinNerve
open BraidedDualizability.BrTensModel.Small (UTrans)
open CartesianMonoidalCategory (lift)

namespace ComparisonTheorems.TCPresentation

open Points StrongArrows

/-- The first algebra of a chain of maps is a value of its family. -/
theorem firstAlgebra_eq_family {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {K : Fin (n + 1 + m) → SimplexCategory}
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    firstAlgebra x = lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
      family (StrongArrows.chainMap x) ≫
        evalVertex _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := by
  rw [family_evalVertex]
  rfl

/-- A composite with a retraction at its end. -/
theorem comp_comp_comp_eq {C : Type*} [Category C] {S T D E F G : C} {a : S ⟶ T} {b : T ⟶ D}
    {d : D ⟶ E} {e : E ⟶ F} {f : F ⟶ G} {g : G ⟶ E} {p : S ⟶ D} (h : a ≫ b = p)
    (h' : (e ≫ f) ≫ g = 𝟙 E) : (a ≫ (b ≫ d ≫ e) ≫ f) ≫ g = p ≫ d := by
  simp only [Category.assoc] at h' ⊢
  rw [h', Category.comp_id, ← h, Category.assoc]

variable {k : Type w} [Field k] {K : Fin (1 + 1 + 1) → SimplexCategory}

variable (k) in
/-- The Duskin nerve as the first algebras of constant chains. -/
theorem firstRow_comp_firstNerve (l : Fin 1 → SimplexCategory) :
    (firstRow (RexOp.{w} k) ≫ (rows (RexOp.{w} k)).map (HigherCat.toZero l).op) ≫
      firstNerve _ _ = 𝟙 _ :=
  rfl

/-- The first algebra of the point of a string of level diagrams is the algebra of its first level
diagram. -/
theorem firstAlgebra_comp_firstNerve
    {x : (((rowsAmbient (rows (RexOp.{w} k)) 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {V : Fin (((takeFunctor (1 + 1) 1).obj K (Fin.last 1)).len + 1) →
      Canon.LevelData k 1 (Fin (((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) 0).len + 1))}
    {X : Fin (((dropFunctor (1 + 1) 1).obj K 0).len + 1) ⥤ Canon.LevelString V}
    {hX : ∀ i, IsNormal (X.obj i)} (h : family (StrongArrows.chainMap x) = stringFamily X hX) :
    firstAlgebra x ≫ firstNerve _ _ =
      (levelDiagram (colourPlaces (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) _) (V 0)).as.toHom := by
  rw [firstAlgebra_eq_family, h, stringFamily_evalVertex]
  exact (comp_comp_comp_eq (lift_const_comp_places (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) _)
    (firstRow_comp_firstNerve k _)).trans (levelDiagram_toHom _ (V 0))

/-- The algebra of a level diagram depends on the multi-index through its entry alone. -/
theorem exists_levelDiagram_eq (I : Fin 1 → SimplexCategory) :
    ∃ g : I ≅ fun _ => ⦋(I 0).len⦌, ∀ L : Canon.LevelData k 1 (Fin ((I 0).len + 1)),
      (levelDiagram (colourPlaces (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) I) L).as.toHom =
        (NDelta.overFunctor 1).map g.hom ≫ (levelDiagram (chainPlaces (I 0).len) L).as.toHom := by
  obtain ⟨n, rfl⟩ : ∃ n, I = fun _ => n := ⟨I 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  exact ⟨Iso.refl _, fun L => (overFunctor_map_comp (Iso.refl _) _).symm⟩

/-- The level diagram at the first vertex of a point of the space of strings. -/
def firstLevel {γ : Canon.SegalGamma} {K : Canon.MultiSimplex 3}
    (x : ((normalMorita k).stringSpace.anchored.obj (γ, op K)) _⦋0⦌) :
    (Canon.moritaCondition k).Obj γ.card (Fin ((K 0).len + 1)) :=
  ((show ComposableArrows (Core (ComposableArrows
    ((normalMorita k).obj (γ, op (K 0), op (K 1))) (K 2).len)) 0 from x.1).obj 0).of.obj 0 |>.1.1 0

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
  {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)}

variable (ι U) in
/-- A natural family of maps from the anchored strings to the `Γ`-object of composite algebras
*writes level diagrams* if the first algebras of the images of points are the algebras of their
first level diagrams. -/
def WritesLevels : Prop :=
  ∀ (K : Fin (1 + 1 + 1) → SimplexCategory)
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌),
    firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _
        ((U.app (Canon.SegalGamma.mk 1, op K)).app _ x)) ≫ firstNerve _ _ =
      (levelDiagram (colourPlaces (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) _) (firstLevel x).1).as.toHom

/-- Let the level diagram of a point write an algebra of strings.  The points whose algebra is
equivalent to this one form the component of the image of the given point. -/
theorem isEquivalentToAlgebra_iff_of_reading (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hU : WritesLevels ι U) (hj : K 1 = ⦋0⦌) (hl : K 2 = ⦋0⦌)
    {x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌}
    {E : Type u} [Bicategory.{w, w + 1} E] [∀ a b : E, Preadditive (a ⟶ b)]
    [∀ a b : E, Linear k (a ⟶ b)] {a : Fin ((K 0).len + 1) → E} {ha : HasRightExactComposition k a}
    (ρ : PointReading ((firstLevel x).1.collage (Canon.fullColour 1))
      (HasRightExactComposition.strings (I := fun _ => ⦋(K 0).len⦌) ha))
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    IsEquivalentToAlgebra ι y (HasRightExactComposition.algebra (I := fun _ => ⦋(K 0).len⦌) ha) ↔
      SSet.π₀.mk y = SSet.π₀.mk ((U.app (Canon.SegalGamma.mk 1, op K)).app _ x) := by
  obtain ⟨g, hg⟩ := exists_levelDiagram_eq (k := k)
    ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K))
  exact isEquivalentToAlgebra_strings_iff hι hj (funext fun i => by fin_cases i; exact hl) g
    (levelReading (firstLevel x).1) ρ ((hU K x).trans (hg _))

end ComparisonTheorems.TCPresentation
