import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerComplete
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.HigherFusion.Condensation.Proofs.Locality.SplitTransport
import Canon.HigherFusion.Condensation.Proofs.Locality.VertexConstant
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.FirstDirection

/-!
# Lines of exponentials constant over the vertices

Of an injectively fibrant complete (n+1)-fold Segal space the exponential by a diagram constant in
the first index, made constant over the vertices, is at each first index an n-uple Segal space
with complete lines, is a Segal space along the first index and has at first index zero the
levels of the space. It need not be complete along the first index.

## Main results

* `HigherFusion.Condensation.isCompleteSegalSpace_direction_vertexConstant`
* `HigherFusion.Condensation.isNUpleSegalSpace_vertexConstant`
* `HigherFusion.Condensation.isSegalSpace_firstLine_vertexConstant`
* `HigherFusion.Condensation.isWeakEquivalence_map_vertexConstant_zero`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open HigherCat (consFunctor consAt sectL_comp_consFunctor)
open Canon Canon.MultiSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The diagram over the split index of an (n+1)-uple simplicial space. -/
abbrev split (Z : MultiSimplicialSpace.{u} (n + 1)) : SplitIndex n ⥤ SSet.{u} :=
  (splitEquivalence n).functor ⋙ Z

/-- A value at a first index of the split diagram is the slice. -/
noncomputable def sectRSplitIso (Z : MultiSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    Z.slice.obj (op a) ≅ Prod.sectR (op a) _ ⋙ split Z :=
  (HigherCat.sliceIso Z).app (op a)

/-- The values at first indices of a space with complete lines have complete lines. -/
theorem isCompleteSegalSpace_direction_split {Z : MultiSimplicialSpace.{u} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) {j : Fin n}
    (h : ∀ k, (Z.direction j.succ k).IsCompleteSegalSpace) (a : SimplexCategory)
    (k : MultiSimplex n) :
    SimplicialSpace.IsCompleteSegalSpace
      (MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ split Z) j k) := by
  let e : (Z.slice.obj (op a)).direction j k ≅
      MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ split Z) j k :=
    Functor.isoWhiskerLeft (directionFunctor j k).op (sectRSplitIso Z a)
  have hs : ((Z.slice.obj (op a)).direction j k).IsCompleteSegalSpace :=
    (h ((MultiSimplex.consFunctor a).obj k)).of_levelwise (F := (sliceDirectionIso Z a j k).inv)
      (fun x => IsWeakEquivalence.of_isIso ((sliceDirectionIso Z a j k).inv.app x))
      fun _ => hZ.kanComplex_obj _
  exact hs.of_levelwise (F := e.hom) (fun x => IsWeakEquivalence.of_isIso (e.hom.app x))
    fun _ => hZ.kanComplex_obj _

/-- The lines along the first index of the split diagram are Segal spaces. -/
theorem isSegalSpace_firstLine_split {Z : MultiSimplicialSpace.{u} (n + 1)}
    (hK : ∀ k, SSet.KanComplex (Z.obj k))
    (h : ∀ k, (Z.direction 0 k).IsSegalSpace) (l : MultiSimplex n) :
    SimplicialSpace.IsSegalSpace (Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ split Z) := by
  let L := Prod.sectL SimplexCategory l ⋙ consFunctor n
  have e : L = directionFunctor (0 : Fin (n + 1)) ((consAt n ⦋0⦌).obj l) :=
    sectL_comp_consFunctor l ⦋0⦌
  let e' : L.op ⋙ Z ≅ Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ split Z :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have hs : SimplicialSpace.IsSegalSpace (L.op ⋙ Z) := by
    rw [e]
    exact h _
  exact hs.of_levelwise (F := e'.hom) (fun x => IsWeakEquivalence.of_isIso (e'.hom.app x))
    fun _ => hK _

section Powers

variable (G : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- Along an inner line the powers over the vertices have complete lines when the diagram does. -/
theorem isCompleteSegalSpace_direction_vertexPower (hG : IsInjectivelyFibrant G) {j : Fin n}
    (k : MultiSimplex n) (h : (MultiSimplicialSpace.direction G j k).IsCompleteSegalSpace)
    (a : SimplexCategory) :
    SimplicialSpace.IsCompleteSegalSpace
      (MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ (vertexPower n).obj G) j k) := by
  let S : SimplicialSpace.{u} :=
    MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ (vertexPower n).obj G) j k
  let F : Fin (a.len + 1) → SimplicialSpace.{u} := fun _ => MultiSimplicialSpace.direction G j k
  let inv : ∏ᶜ F ⟶ S :=
    { app := fun b =>
        { app := fun q => ↾fun x i => ((Pi.π F i).app b).app q x
          naturality := fun q q' θ => by
            ext x
            refine funext fun i => ?_
            exact NatTrans.naturality_apply ((Pi.π F i).app b) θ x }
      naturality := fun b b' f => by
        ext q x
        refine funext fun i => ?_
        exact congrArg (fun t => t.app q x) ((Pi.π F i).naturality f) }
  let π (i : Fin (a.len + 1)) : S ⟶ F i :=
    { app := fun b =>
        { app := fun q => ↾fun f => f i
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have hinv : ∀ i, inv ≫ π i = Pi.π F i := fun i => rfl
  let e : ∏ᶜ F ≅ S :=
    { hom := inv
      inv := Pi.lift π
      hom_inv_id := Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Pi.lift_π, hinv, Category.id_comp]
      inv_hom_id := by
        ext b q f
        refine funext fun i => ?_
        exact congrArg (fun t : S ⟶ F i => (t.app b).app q f) (Pi.lift_π π i) }
  exact (isCompleteSegalSpace_pi (F := F) (fun _ => isDiscretelyFibrant_direction hG j k)
      fun _ => h).2.of_levelwise (F := e.hom)
    (fun b => IsWeakEquivalence.of_isIso (e.app b).hom)
    fun _ => (hG.of_adjunction (vertexPowerAdjunction n)).kanComplex_obj _

/-- Along the first index the powers over the vertices are Segal spaces. -/
theorem isSegalSpace_firstLine_vertexPower (hG : IsInjectivelyFibrant G) (l : MultiSimplex n) :
    SimplicialSpace.IsSegalSpace
      (Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ (vertexPower n).obj G) := by
  let S : SimplicialSpace.{u} := Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ (vertexPower n).obj G
  refine SimplicialSpace.isSegalSpace_of_isIso_vertices (S := S)
    ((hG.of_adjunction (vertexPowerAdjunction n)).kanComplex_obj _) fun a => ?_
  let K : Fin (a.len + 1) → SSet.{u} := fun _ => S.obj (op ⦋0⦌)
  let inv : ∏ᶜ K ⟶ S.obj (op a) :=
    { app := fun q => ↾fun x i => (Pi.π K i).app q x (0 : Fin 1)
      naturality := fun q q' θ => by
        ext x
        refine funext fun i => ?_
        exact congrArg (fun t => t (0 : Fin 1)) (NatTrans.naturality_apply (Pi.π K i) θ x) }
  have h : ∀ i, inv ≫ S.map (SimplexCategory.const ⦋0⦌ a i).op = Pi.π K i := fun i => by
    ext q x
    refine funext fun t => ?_
    obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (G.map (𝟙 (op l))).app q ((Pi.π K i).app q x (0 : Fin 1)) = _
    rw [G.map_id]
    rfl
  refine ⟨inv, ?_, Pi.hom_ext _ _ fun i => ?_⟩
  · ext q x
    refine funext fun i => ?_
    refine (congrArg (fun t => t.app q x (0 : Fin 1)) (Pi.lift_π (f := K)
      (fun j => S.map (SimplexCategory.const ⦋0⦌ a j).op) i)).trans ?_
    change (G.map (𝟙 (op l))).app q (x i) = x i
    rw [G.map_id]
    rfl
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    exact h i

end Powers

section Vertex

/-- At the vertex the unit of the powers over the vertices is an isomorphism. -/
instance isIso_vertexPower_unit (X : SplitIndex n ⥤ SSet.{u}) :
    IsIso ((vertexRestriction n).map ((vertexPowerAdjunction n).unit.app X)) := by
  let G := (vertexRestriction n).obj X
  have : IsIso ((vertexPowerAdjunction n).counit.app G) := by
    have : ∀ k, IsIso (((vertexPowerAdjunction n).counit.app G).app k) := fun k => by
      have : ∀ q, IsIso ((((vertexPowerAdjunction n).counit.app G).app k).app q) := fun q =>
        (isIso_iff_bijective _).2 ⟨fun f g h => funext fun i => by
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact h, fun x => ⟨fun _ => x, rfl⟩⟩
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h := (vertexPowerAdjunction n).left_triangle_components X
  have : IsIso ((vertexRestriction n).map ((vertexPowerAdjunction n).unit.app X) ≫
      (vertexPowerAdjunction n).counit.app G) := by rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ ((vertexPowerAdjunction n).counit.app G)

variable (A : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (D : SplitIndex n ⥤ SSet.{u})

/-- At the vertex the exponential constant over the vertices has the levels of the diagram. -/
noncomputable def vertexConstantVertexIso :
    (vertexRestriction n).obj (vertexConstant A D) ≅ (vertexRestriction n).obj D :=
  have := ((IsPullback.of_hasPullback
      ((vertexPowerAdjunction n).unit.app (diagramExp ((constFirst n).obj A) D))
      ((vertexPower n).map ((vertexRestriction n).map
        (constantMaps ((constFirst n).obj A) D)))).map
          (vertexRestriction n)).flip.isIso_fst_of_isIso
  asIso ((vertexRestriction n).map (pullback.snd _ _ : vertexConstant A D ⟶ _)) ≪≫
    (asIso ((vertexRestriction n).map ((vertexPowerAdjunction n).unit.app D))).symm

end Vertex

variable {Z : MultiSimplicialSpace.{u} (n + 1)} (A : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The exponential by a diagram constant in the first index, as one over the usual index. -/
theorem exists_diagramExp_split (hZ : IsInjectivelyFibrant Z)
    (hZc : Z.IsCompleteNFoldSegalSpace) :
    ∃ Y : MultiSimplicialSpace.{u} (n + 1), IsInjectivelyFibrant Y ∧
      (∀ i k, (Y.direction i k).IsCompleteSegalSpace) ∧
      Nonempty (split Y ≅ diagramExp ((constFirst n).obj A) (split Z)) := by
  let E := splitEquivalence n
  let W : MultiSimplicialSpace.{u} (n + 1) := E.inverse ⋙ (constFirst n).obj A
  have e : Z ≅ E.inverse ⋙ split Z := (Functor.leftUnitor Z).symm ≪≫
    Functor.isoWhiskerRight E.counitIso.symm Z ≪≫ Functor.associator _ _ _
  have hD : IsInjectivelyFibrant (E.inverse ⋙ split Z) := hZ.of_diagramIso e
  have hl : ∀ i k,
      (MultiSimplicialSpace.direction (E.inverse ⋙ split Z) i k).IsCompleteSegalSpace :=
    fun i k => (hZc.isCompleteSegalSpace_direction hZ i k).of_levelwise
      (F := Functor.whiskerLeft (directionFunctor i k).op e.hom)
      (fun _ => IsWeakEquivalence.of_isIso (e.hom.app _)) fun _ => hD.kanComplex_obj _
  refine ⟨diagramExp W (E.inverse ⋙ split Z), isInjectivelyFibrant_diagramExp _ hD,
    fun i k => isCompleteSegalSpace_direction_exponential hD (hl i) W k, ?_⟩
  obtain ⟨c⟩ := nonempty_inverse_diagramExp_iso E ((constFirst n).obj A) (split Z)
  exact ⟨Functor.isoWhiskerLeft E.functor c.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight E.unitIso.symm _ ≪≫ Functor.leftUnitor _⟩

variable (hZ : IsInjectivelyFibrant Z) (hZc : Z.IsCompleteNFoldSegalSpace)

include hZ in
/-- The diagrams the exponential constant over the vertices is built from are fibrant. -/
theorem isInjectivelyFibrant_split_parts :
    IsInjectivelyFibrant (split Z) ∧
      IsInjectivelyFibrant ((vertexRestriction n).obj (split Z)) ∧
      IsInjectivelyFibrant (diagramExp ((constFirst n).obj A) (split Z)) ∧
      IsInjectivelyFibrant
        ((vertexRestriction n).obj (diagramExp ((constFirst n).obj A) (split Z))) :=
  have h := hZ.comp_equivalence (splitEquivalence n)
  ⟨h, h.of_adjunction (constFirstAdjunction n), isInjectivelyFibrant_diagramExp _ h,
    (isInjectivelyFibrant_diagramExp _ h).of_adjunction (constFirstAdjunction n)⟩

include hZ hZc

/-- **Inner lines.** At every first index the lines are complete Segal spaces. -/
theorem isCompleteSegalSpace_direction_vertexConstant (a : SimplexCategory) (j : Fin n)
    (k : MultiSimplex n) :
    SimplicialSpace.IsCompleteSegalSpace
      (MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ vertexConstant A (split Z)) j k) := by
  obtain ⟨hD, hD₀, hX, hX₀⟩ := isInjectivelyFibrant_split_parts A hZ
  obtain ⟨Y, hY, hYl, ⟨e⟩⟩ := exists_diagramExp_split A hZ hZc
  have hl : ∀ b, SimplicialSpace.IsCompleteSegalSpace (MultiSimplicialSpace.direction
      (Prod.sectR (op b) _ ⋙ diagramExp ((constFirst n).obj A) (split Z)) j k) := fun b =>
    (isCompleteSegalSpace_direction_split hY (hYl j.succ) b k).of_levelwise
      (F := Functor.whiskerLeft ((directionFunctor j k).op ⋙ Prod.sectR (op b) _) e.hom)
      (fun _ => IsWeakEquivalence.of_isIso (e.hom.app _)) fun _ => hX.kanComplex_obj _
  have hl' := fun b => isCompleteSegalSpace_direction_split hZ
    (hZc.isCompleteSegalSpace_direction hZ j.succ) b k
  have sq := (IsPullback.of_hasPullback
    ((vertexPowerAdjunction n).unit.app (diagramExp ((constFirst n).obj A) (split Z)))
    ((vertexPower n).map ((vertexRestriction n).map
      (constantMaps ((constFirst n).obj A) (split Z))))).map
      ((Functor.whiskeringLeft _ _ _).obj (Prod.sectR (op a) _))
  exact isCompleteSegalSpace_direction_of_isPullback sq
    (isInjectiveFibration_sectR (isInjectiveFibration_vertexPower_unit hX) (op a))
    ((hD₀.of_adjunction (vertexPowerAdjunction n)).sectR _)
    ((hX₀.of_adjunction (vertexPowerAdjunction n)).sectR _) (hl a)
    (isCompleteSegalSpace_direction_vertexPower _ hD₀ k (hl' ⦋0⦌) a)
    (isCompleteSegalSpace_direction_vertexPower _ hX₀ k (hl ⦋0⦌) a)

/-- **Segal slices.** At every first index the exponential constant over the vertices is an
n-uple Segal space. -/
theorem isNUpleSegalSpace_vertexConstant (a : SimplexCategory) :
    MultiSimplicialSpace.IsNUpleSegalSpace
      (Prod.sectR (op a) _ ⋙ vertexConstant A (split Z)) :=
  ⟨((isInjectivelyFibrant_vertexConstant A (hZ.comp_equivalence _)).sectR _).kanComplex_obj,
    fun j k => (isCompleteSegalSpace_direction_vertexConstant A hZ hZc a j k).toIsSegalSpace⟩

/-- **First lines.** Along the first index the exponential constant over the vertices is a Segal
space. -/
theorem isSegalSpace_firstLine_vertexConstant (l : MultiSimplex n) :
    SimplicialSpace.IsSegalSpace
      (Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ vertexConstant A (split Z)) := by
  obtain ⟨hD, hD₀, hX, hX₀⟩ := isInjectivelyFibrant_split_parts A hZ
  obtain ⟨Y, hY, hYl, ⟨e⟩⟩ := exists_diagramExp_split A hZ hZc
  have h₁ : SimplicialSpace.IsSegalSpace
      (Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ diagramExp ((constFirst n).obj A) (split Z)) :=
    (isSegalSpace_firstLine_split hY.kanComplex_obj (fun k => (hYl 0 k).toIsSegalSpace)
      l).of_levelwise (F := Functor.whiskerLeft (Prod.sectL SimplexCategoryᵒᵖ (op l)) e.hom)
      (fun _ => IsWeakEquivalence.of_isIso (e.hom.app _)) fun _ => hX.kanComplex_obj _
  exact SimplicialSpace.IsSegalSpace.of_isPullback_fibration
    ((IsPullback.of_hasPullback
      ((vertexPowerAdjunction n).unit.app (diagramExp ((constFirst n).obj A) (split Z)))
      ((vertexPower n).map ((vertexRestriction n).map
        (constantMaps ((constFirst n).obj A) (split Z))))).map
        ((Functor.whiskeringLeft _ _ _).obj (Prod.sectL SimplexCategoryᵒᵖ (op l))))
    (fun _ => (isInjectiveFibration_vertexPower_unit hX).fibration_app _) h₁
    (isSegalSpace_firstLine_vertexPower _ hD₀ l) (isSegalSpace_firstLine_vertexPower _ hX₀ l)

omit hZ in
/-- **First index zero.** The degeneracies out of the objects are weak equivalences. -/
theorem isWeakEquivalence_map_vertexConstant_zero (l : MultiSimplex n) :
    IsWeakEquivalence
      ((vertexConstant A (split Z)).map ((atVertex n).map (MultiSimplex.toZero l).op)) := by
  let e := vertexConstantVertexIso A (split Z)
  let φ := (MultiSimplex.toZero l).op
  have hd : IsWeakEquivalence (((vertexRestriction n).obj (split Z)).map φ) := by
    let c := (consFunctor n).map ((𝟙 ⦋0⦌, MultiSimplex.toZero l) :
      (⦋0⦌, l) ⟶ (⦋0⦌, MultiSimplex.zero n))
    change IsWeakEquivalence (Z.map c.op)
    exact isWeakEquivalence_map_of_zero hZc.toIsNFoldSegalSpace (i := 0) c rfl rfl
      fun i hi => by obtain rfl := le_antisymm hi (Fin.zero_le i); exact ⟨rfl, rfl⟩
  change IsWeakEquivalence (((vertexRestriction n).obj (vertexConstant A (split Z))).map φ)
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (e.hom.app (op l))),
    e.hom.naturality φ]
  exact (IsWeakEquivalence.of_isIso (e.hom.app _)).comp hd

end HigherFusion.Condensation
