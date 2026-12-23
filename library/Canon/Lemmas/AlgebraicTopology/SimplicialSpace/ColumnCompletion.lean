/-
Maps from a diagram of contractible groupoids to complete Segal spaces.
-/
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.Lemmas.AlgebraicTopology.FirstVertexPath
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.InvertiblePart
import Canon.Lemmas.CategoryTheory.LocalizationEndofunctor
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Maps from diagrams of groupoids to diagrams of complete Segal spaces

Let the columns of a diagram `E` of simplicial spaces have invertible edges only, and let a first
vertex be adjoined to all their simplices.  Then `E` has the same maps to diagrams of complete Segal
spaces in the homotopy category as the diagram `P` of these first vertices.  For such a map has its
image in the invertible part, which is weakly equivalent to a diagram that is constant in the
simplicial direction.  An n-fold simplicial space is such a diagram in its last direction.

## Main definitions

* `CategoryTheory.SimplicialDiagram.decalage`: the simplices of one dimension more, whose first
  vertex is kept by all maps.

## Main statements

* `CategoryTheory.SimplicialDiagram.bijective_comp`: the statement about diagrams.
* `CategoryTheory.NFoldSimplicialObject.bijective_comp_of_column`: for n-fold simplicial spaces.
-/

universe v w v' w' u

open Opposite Simplicial DeltaGeneratedQuillen

namespace CategoryTheory

/-- If precomposition with `f` is a bijection on the maps to an object, so it is on those to an
isomorphic object. -/
theorem SimplicialDiagram.bijective_comp_of_iso {C : Type w} [Category.{v} C] {X Y Z Z' : C}
    (f : X ⟶ Y) (i : Z ≅ Z') (h : Function.Bijective fun g : Y ⟶ Z => f ≫ g) :
    Function.Bijective fun g : Y ⟶ Z' => f ≫ g := by
  refine ⟨fun g g' hg => (cancel_mono i.inv).1 (h.1 ?_), fun g => ?_⟩
  · simpa using congrArg (· ≫ i.inv) hg
  · obtain ⟨g', hg'⟩ := h.2 (g ≫ i.inv)
    exact ⟨g' ≫ i.hom, by simpa using congrArg (· ≫ i.hom) hg'⟩

namespace SimplicialDiagram

variable {A : Type w} [Category.{v} A]

/-- Adjoining a first vertex in the simplicial direction. -/
def shift : A × SimplexCategoryᵒᵖ ⥤ A × SimplexCategoryᵒᵖ :=
  (𝟭 A).prod SimplexCategory.consVertex.op

/-- Forgetting the new vertex. -/
def shiftFace : shift ⟶ 𝟭 (A × SimplexCategoryᵒᵖ) where
  app k := Prod.mkHom (𝟙 k.1) (SimplexCategory.consVertexIncl.app k.2.unop).op
  naturality _ _ θ := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (congrArg Quiver.Hom.op (SimplexCategory.consVertexIncl.naturality θ.2.unop).symm)

/-- The new vertex. -/
def shiftVertex : shift ⟶ toZero (A := A) where
  app k := Prod.mkHom (𝟙 k.1) (SimplexCategory.consVertexPoint.app k.2.unop).op
  naturality _ _ θ := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (congrArg Quiver.Hom.op (SimplexCategory.consVertexPoint.naturality θ.2.unop).symm)

/-- The décalage of a diagram: its simplices of one dimension more, whose first vertex is kept by
all maps. -/
abbrev decalage : SimplicialDiagram.{v, w, u} A ⥤ SimplicialDiagram.{v, w, u} A :=
  (Functor.whiskeringLeft _ _ _).obj shift

/-- The map from the décalage that forgets the first vertex. -/
def decalageFace : decalage ⟶ 𝟭 (SimplicialDiagram.{v, w, u} A) :=
  (Functor.whiskeringLeft _ _ _).map shiftFace

/-- The map from the décalage to the spaces of objects, the first vertex. -/
def decalageVertex : decalage ⟶ objects (A := A) :=
  (Functor.whiskeringLeft _ _ DeltaGenerated.{u}).map shiftVertex

/-- If all edges of the columns are invertible, the diagram is equal to its invertible part. -/
theorem weakEquivalences_invertiblePartι_app {E : SimplicialDiagram.{v, w, u} A}
    (hE : ∀ a (f : (column E a) _⦋1⦌), (column E a).IsInvertible f) :
    weakEquivalences A (invertiblePartι.app E) := by
  intro k
  have h : ∀ x : E.obj k, x ∈ invertibleLevel E k := fun x α => hE _ _
  exact isPiBijective_comp (f := DeltaGeneratedSpace.counitMap (invertibleLevel E k))
    DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (bijective_of_deformation
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨fun x => ⟨x, h x⟩, by fun_prop⟩ (fun _ => rfl) .fst
        (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl)

variable {H : Type w'} [Category.{v'} H] (L : SimplicialDiagram.{v, w, u} A ⥤ H)
  [L.IsLocalization (weakEquivalences A)] {E P : SimplicialDiagram.{v, w, u} A}
  (s : E ⟶ decalage.obj E) (hs : s ≫ decalageFace.app E = 𝟙 E) (p : E ⟶ P)
  (t : P ⟶ objects.obj E) (ht : s ≫ decalageVertex.app E = p ≫ t)

include hs ht

/-- Maps in the homotopy category from a diagram with first vertices `P` to one that is constant in
the simplicial direction factor through `P`. -/
theorem exists_comp_eq_of_objects {K : SimplicialDiagram.{v, w, u} A}
    (g : L.obj E ⟶ L.obj (objects.obj K)) : ∃ g', L.map p ≫ g' = g := by
  have h₁ : weakEquivalences.{v, w, u} A ≤ (weakEquivalences A).inverseImage decalage :=
    fun _ _ _ hf k => hf _
  have h₂ : weakEquivalences.{v, w, u} A ≤ (weakEquivalences A).inverseImage objects :=
    fun _ _ _ hf k => hf _
  have e₁ := MorphismProperty.mapLocalization_comp_map h₁ decalageFace g
  have e₂ := MorphismProperty.mapLocalization_naturality h₁ h₂ decalageVertex g
  have e : decalageFace.app (objects.obj K) =
      decalageVertex.app (objects.obj K) ≫ degeneracies.app (objects.obj K) :=
    NatTrans.ext (funext fun k => (K.map_comp (𝟙 (k.1, op ⦋0⦌)) (𝟙 _)).symm.trans
      (congrArg K.map (Category.comp_id _)) |>.symm)
  refine ⟨L.map t ≫ MorphismProperty.mapLocalization _ L _ h₂ g ≫
    L.map (degeneracies.app (objects.obj K)), ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, ← ht, Functor.map_comp, Category.assoc,
    ← Category.assoc (L.map (decalageVertex.app E)), ← e₂, Category.assoc, ← Functor.map_comp, ← e]
  erw [e₁]
  rw [← Category.assoc, ← Functor.map_comp, hs, Functor.map_id, Category.id_comp]

/-- **Maps from diagrams of groupoids to diagrams of complete Segal spaces.** Let all edges of the
columns of `E` be invertible, and let a first vertex in `P` be adjoined to the simplices of `E`.
Then maps in the homotopy category from `E` to a diagram of complete Segal spaces are those
from `P`. -/
theorem bijective_comp (hp : (t ≫ degeneracies.app E) ≫ p = 𝟙 P)
    (hE : ∀ a (f : (column E a) _⦋1⦌), (column E a).IsInvertible f)
    {X : SimplicialDiagram.{v, w, u} A} (hX : ∀ a, (column X a).IsCompleteSegalSpace) :
    Function.Bijective fun g : L.obj P ⟶ L.obj X => L.map p ≫ g := by
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · have := congrArg (fun f => L.map (t ≫ degeneracies.app E) ≫ f) h
    simpa only [← Category.assoc, ← Functor.map_comp, hp, Functor.map_id, Category.id_comp]
      using this
  have h₁ : IsIso (L.map (invertiblePartι.app E)) := Localization.inverts L (weakEquivalences A) _
    (weakEquivalences_invertiblePartι_app hE)
  have h₂ : IsIso (L.map (degeneracies.app (invertiblePart.obj X))) :=
    Localization.inverts L (weakEquivalences A) _ (weakEquivalences_degeneracies hX)
  have e := MorphismProperty.mapLocalization_comp_map weakEquivalences_le_invertiblePart
    invertiblePartι f
  obtain ⟨g, hg⟩ := exists_comp_eq_of_objects L s hs p t ht (K := invertiblePart.obj X)
    (inv (L.map (invertiblePartι.app E)) ≫ MorphismProperty.mapLocalization _ L _
      weakEquivalences_le_invertiblePart f ≫ inv (L.map (degeneracies.app (invertiblePart.obj X))))
  refine ⟨g ≫ L.map (degeneracies.app (invertiblePart.obj X)) ≫ L.map (invertiblePartι.app X), ?_⟩
  dsimp only
  rw [← Category.assoc, hg]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [IsIso.inv_comp_eq]
  exact e

end SimplicialDiagram

namespace NFoldSimplicialObject

open SimplicialDiagram

/-- The entries of a multi-index that is given by its last entry and the others. -/
def joinEntry (n : ℕ) : ∀ _ : Fin (n + 1),
    (Fin n → SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  Fin.lastCases (Prod.snd _ _) fun i => Prod.fst _ _ ⋙ Pi.eval _ i

theorem joinEntry_last (n : ℕ) : joinEntry n (Fin.last n) = Prod.snd _ _ :=
  Fin.lastCases_last

theorem joinEntry_castSucc {n : ℕ} (i : Fin n) :
    joinEntry n i.castSucc = Prod.fst _ _ ⋙ Pi.eval _ i :=
  Fin.lastCases_castSucc i

/-- A multi-index split into its last entry and the others. -/
def lastDirection (n : ℕ) :
    (Fin (n + 1) → SimplexCategoryᵒᵖ) ≌ (Fin n → SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ :=
  .mk ((Functor.pi' fun i : Fin n => Pi.eval _ i.castSucc).prod' (Pi.eval _ (Fin.last n)))
    (Functor.pi' (joinEntry n))
    (eqToIso (congrArg Functor.pi' (funext (Fin.lastCases (by rw [joinEntry_last]; rfl) fun i => by
      rw [joinEntry_castSucc]; rfl)) :
        Functor.pi' (Pi.eval fun _ : Fin (n + 1) => SimplexCategoryᵒᵖ) = Functor.pi' fun j =>
          (Functor.pi' fun i : Fin n => Pi.eval _ i.castSucc).prod' (Pi.eval _ (Fin.last n)) ⋙
            joinEntry n j))
    (eqToIso (congrArg₂ Functor.prod' (congrArg Functor.pi' (funext joinEntry_castSucc))
      (joinEntry_last n) :
        (Functor.pi' fun i : Fin n => joinEntry n i.castSucc).prod' (joinEntry n (Fin.last n)) =
          (Functor.pi' fun i : Fin n => Prod.fst _ _ ⋙ Pi.eval _ i).prod' (Prod.snd _ _)))

/-- The columns of an (∞,n+1)-category in its last direction are complete Segal spaces. -/
theorem isCompleteSegalSpace_column {n : ℕ}
    {X : NFoldSimplicialObject (n + 1) DeltaGenerated.{u}} (hX : IsCompleteSegalSpace X)
    (a : Fin n → SimplexCategoryᵒᵖ) :
    (column ((lastDirection n).inverse ⋙ X) a).IsCompleteSegalSpace := by
  have h : ∀ (C : (SimplexCategoryᵒᵖ ⥤ (Fin (n + 1) → SimplexCategoryᵒᵖ)) → Prop)
      (F : Fin (n + 1) → SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ), C (Functor.pi' F) →
        F (Fin.last n) = 𝟭 _ → (∀ i : Fin n, F i.castSucc = (Functor.const _).obj (a i)) →
          C (Functor.pi' fun j => Prod.sectR a _ ⋙ joinEntry n j) := fun C F hC h h' => by
    refine (congrArg (fun F => C (Functor.pi' F)) (funext (Fin.lastCases ?_ fun i => ?_))).mp hC
    · rw [joinEntry_last, h]
      rfl
    · rw [joinEntry_castSucc, h']
      rfl
  refine ⟨h (fun F => SimplicialObject.IsSegalSpace (F ⋙ X ⋙ _)) _ (hX.1.1 (Fin.last n)
    (Fin.snoc a (op ⦋0⦌) : Fin (n + 1) → SimplexCategoryᵒᵖ)) ?_ ?_,
      h (fun F => SimplicialObject.IsComplete (F ⋙ X ⋙ _)) _ (hX.2 (Fin.last n)
        (Fin.snoc a (op ⦋0⦌) : Fin (n + 1) → SimplexCategoryᵒᵖ)) ?_ ?_⟩
  all_goals simp [Fin.castSucc_ne_last, Fin.castSucc_lt_last]

/-- **Maps from n-fold simplicial spaces of groupoids to (∞,n)-categories.** Let `E` and `P` be
`(n + 1)`-fold simplicial spaces, read as diagrams with the last direction as the simplicial one.
If all edges of the columns of `E` are invertible and a first vertex in `P` is adjoined to the
simplices of `E`, maps in the homotopy category from `E` to an (∞,n+1)-category are those
from `P`. -/
theorem bijective_comp_of_column {n : ℕ}
    {E P : SimplicialDiagram.{0, 0, u} (Fin n → SimplexCategoryᵒᵖ)}
    (s : E ⟶ decalage.obj E) (hs : s ≫ decalageFace.app E = 𝟙 E) (p : E ⟶ P)
    (t : P ⟶ objects.obj E) (ht : s ≫ decalageVertex.app E = p ≫ t)
    (hp : (t ≫ degeneracies.app E) ≫ p = 𝟙 P)
    (hE : ∀ a (f : (column E a) _⦋1⦌), (column E a).IsInvertible f)
    {X : NFoldSimplicialObject (n + 1) DeltaGenerated.{u}} (hX : IsCompleteSegalSpace X) :
    Function.Bijective fun g : (levelwiseWeakEquivalences (n + 1)).Q.obj
        ((lastDirection n).functor ⋙ P) ⟶ (levelwiseWeakEquivalences (n + 1)).Q.obj X =>
      (levelwiseWeakEquivalences (n + 1)).Q.map
        (Functor.whiskerLeft (lastDirection n).functor p) ≫ g := by
  let W := levelwiseWeakEquivalences.{u} (n + 1)
  let F : NFoldSimplicialObject (n + 1) DeltaGenerated.{u} ≌ SimplicialDiagram _ :=
    (lastDirection n).congrLeft
  have hL : (F.inverse ⋙ W.Q).IsLocalization (weakEquivalences _) :=
    .of_equivalence_source W.Q W _ _ F
      (fun _ _ f hf => MorphismProperty.le_isoClosure _ _ fun k => hf _)
      (fun _ _ f hf => Localization.inverts W.Q W _ fun k => hf _)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.unitIso.symm _ ≪≫
        Functor.leftUnitor _)
  exact SimplicialDiagram.bijective_comp_of_iso _ (W.Q.mapIso (F.unitIso.symm.app X))
    (bijective_comp (F.inverse ⋙ W.Q) s hs p t ht hp hE (isCompleteSegalSpace_column hX))

end NFoldSimplicialObject

end CategoryTheory
