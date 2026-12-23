import Canon.Lemmas.Checks.FunctorSpace.CellPushout
import Canon.Lemmas.Checks.FunctorSpace.Directions
import Canon.Lemmas.Checks.FunctorSpace.PowerComplete
import Canon.Lemmas.Checks.FunctorSpace.SourceGluing
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Coherent transformations out of walking cells

If coherent transformations out of the products of `F` with the simplices of a single direction form
a complete Segal space for every `F` and every direction, then coherent transformations out of the
products of `F` with the walking cells form a complete n-fold Segal space for every `F`.

The proof is by induction on the number of directions: a walking cell is glued from the products of
a simplex, and of its vertices, with a walking cell of the other directions.

## Main results

* `Checks.FunctorSpace.isCompleteNFoldSegal_coherentHom`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion HigherCat.NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}}

section Sources

variable {n : ℕ} (P : D ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ) (F : D ⥤ SSet.{u})
  (p : D ⥤ SimplexCategoryᵒᵖ)

/-- Over a fixed first entry the pairs are the walking cells of the other entries. -/
def frontPairsIso (a : SimplexCategory) : frontIndex a ⋙ pairSources P F p ≅
    walkingCells (P ⋙ dropFirstIndex.op) ⋙ tensorLeft (F ⊗ (simplexMaps p).obj a) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨x, ⟨g⟩⟩, c⟩
    exact Prod.ext (Prod.ext rfl (ULift.ext _ _ (Category.id_comp (X := op a) g))) rfl

/-- Over a fixed first entry the vertices do not change. -/
def frontVerticesIso (a : SimplexCategory) : frontIndex a ⋙ vertexSources (n := n) F ≅
    (Functor.const _).obj (F ⊗ (simplexMaps ((Functor.const D).obj (op ⦋0⦌))).obj a) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x, ⟨g⟩⟩
    exact Prod.ext rfl (ULift.ext _ _ (Category.id_comp (X := op a) g))

/-- The exchange of the last two factors of a product. -/
def exchange (A B C : D ⥤ SSet.{u}) : (A ⊗ B) ⊗ C ≅ (A ⊗ C) ⊗ B where
  hom := lift (fst _ _ ▷ _) (fst _ _ ≫ snd _ _)
  inv := lift (fst _ _ ▷ _) (fst _ _ ≫ snd _ _)

/-- The multi-indices with a variable first entry. -/
abbrev alongFirst (k : Fin n → SimplexCategory) :
    SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory k ⋙ consFunctor n

/-- Over fixed later entries the pairs are the simplices of the first direction. -/
def alongPairsIso (k : Fin n → SimplexCategory) : alongFirst k ⋙ pairSources P F p ≅
    simplexMaps p ⋙ tensorLeft (F ⊗ (walkingCells (P ⋙ dropFirstIndex.op)).obj k) :=
  NatIso.ofComponents (fun _ => exchange _ _ _) fun f => by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨x, ⟨g⟩⟩, ⟨⟨c⟩⟩⟩
    exact Prod.ext (Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _) (Category.comp_id c)))) rfl

/-- The slices in the first direction have a variable first entry. -/
theorem sliceFunctor_zero (k : Fin (n + 1) → SimplexCategory) :
    sliceFunctor 0 k = alongFirst (Fin.tail k) :=
  Functor.pi_ext _ _ (Fin.cases rfl fun i => (if_neg (Fin.succ_ne_zero i) :
    (if i.succ = 0 then 𝟭 SimplexCategory else (Functor.const _).obj (k i.succ)) = _))

/-- Powers by the vertices of the simplices form a Segal space. -/
theorem isSegalSpace_directionSpace_const (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsSegalSpace (directionSpace ((Functor.const D).obj (op ⦋0⦌)) F G) := by
  have hN := hasFibrantRestrictions_directionSpace (p := (Functor.const D).obj (op ⦋0⦌)) (F := F) hG
  refine isSegalSpace_of_rlp hN (fun d => hN.kanComplex d) fun {n} p => ?_
  have : IsIso ((splitShape.{u} p ∅).ι.app (op ⦋0⦌)) := by
    refine (isIso_iff_bijective _).2 ⟨fun _ _ => Subtype.ext, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
    have h (t) : x.down.unop.toOrderHom t = x.down.unop.toOrderHom 0 :=
      congrArg _ (Subsingleton.elim (α := Fin 1) t 0)
    exact (le_total (x.down.unop.toOrderHom 0) p).imp (fun h' t => (h t).trans_le h')
      fun h' => Or.inl fun t => h'.trans_eq (h t).symm
  have : IsIso (Functor.whiskerLeft ((Functor.const D).obj (op ⦋0⦌))
      (Functor.whiskerRight (splitShape.{u} p ∅).ι discrete)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d =>
      inferInstanceAs (IsIso (discrete.map ((splitShape.{u} p ∅).ι.app (op ⦋0⦌))))
  have : IsIso (directionRes ((Functor.const D).obj (op ⦋0⦌)) F G (splitShape.{u} p ∅).ι) :=
    isIso_precomp _ _
  have e := res_comp_shapeDirectionIso (p := (Functor.const D).obj (op ⦋0⦌)) (F := F) (G := G)
    (splitShape.{u} p ∅).ι
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  exact MorphismProperty.of_isIso _ _

/-- Over the zero multi-index of the other entries the pairs are the cells. -/
instance isIso_pairCells :
    IsIso (Functor.whiskerLeft (alongFirst (zeroIndex n)) (pairCells P F)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun a => (isPushout_cells P F _).isIso_inl_of_isIso ?_
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
    (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨(x, ⟨Quot.mk _ (toZero _)⟩), rfl⟩⟩
  rintro ⟨x, ⟨⟨c⟩⟩⟩ ⟨y, ⟨⟨e⟩⟩⟩ h
  exact Prod.ext h (ULift.ext _ _ (congrArg (Quot.mk _)
    (funext fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)))

/-- Over the zero first entry the vertices are the cells. -/
instance isIso_vertexCells : IsIso (Functor.whiskerLeft (frontIndex ⦋0⦌) (vertexCells P F)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => (isPushout_cells P F _).isIso_inr_of_isIso ?_
  have : IsIso (Functor.whiskerRight (toPoint P) (corepresented.{u} (op ⦋0⦌))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ _ => ULift.ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)),
        fun _ => ⟨⟨𝟙 _⟩, ULift.ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩⟩
  exact inferInstanceAs (IsIso ((F ◁ Functor.whiskerRight (Functor.whiskerRight (toPoint P)
    (corepresented.{u} (op ⦋0⦌))) discrete) ▷ _))

end Sources

/-- **Coherent transformations out of walking cells** form a complete n-fold Segal space when those
out of the simplices of every single direction form complete Segal spaces. -/
theorem isCompleteNFoldSegal_coherentHom {n : ℕ} (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ)
    (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ (i : Fin n) (F : D ⥤ SSet.{u}), IsCompleteSegalSpace
      (directionSpace (P ⋙ (Pi.eval (fun _ : Fin n => SimplexCategory) i).op) F G))
    (F : D ⥤ SSet.{u}) : IsCompleteNFoldSegal (coherentHom P F G) := by
  induction n generalizing F with
  | zero =>
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex hG, fun i => i.elim0⟩
  | succ n ih =>
    have hP (F : D ⥤ SSet.{u}) := ih (P ⋙ dropFirstIndex.op) (fun i => h i.succ) F
    have hA (a : SimplexCategory) : IsCompleteNFoldSegal (atFirstIndex (coherentHom P F G) a) := by
      let Φ : (Fin n → SimplexCategory) ⥤ _ := frontIndex a
      refine isCompleteNFoldSegal_of_isPushout hG (α := Φ.whiskerLeft (constantPairs P F))
        (π := Φ.whiskerLeft (fst (vertexSources F) _)) (β := Φ.whiskerLeft (pairCells P F))
        (γ := Φ.whiskerLeft (vertexCells P F)) (fun _ => isPushout_cells P F _)
        (fun _ => mono_constantPairs P F _) ?_ ?_ ?_
      · exact (hP _).of_iso (Functor.isoWhiskerRight (NatIso.op (frontPairsIso P F _ a)) _)
      · exact (hP _).of_iso (Functor.isoWhiskerRight (NatIso.op (frontPairsIso P F _ a)) _)
      · have : SSet.KanComplex ((transformations G).obj
            (op (F ⊗ (simplexMaps ((Functor.const D).obj (op ⦋0⦌))).obj a))) :=
          HigherCat.coherentNat.kanComplex_of_kanComplex hG
        exact (isCompleteNFoldSegal_const_of_kanComplex n _).of_iso
          ((Functor.constComp _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (Functor.const.opObjOp _ ≪≫ NatIso.op (frontVerticesIso F a)) (transformations G))
    refine (isCompleteNFoldSegal_succ_iff_atFirstIndex _).2 ⟨(isNFoldSegal_succ_iff _).2
      ⟨fun k => ?_, fun a => (hA a).1, fun k => ?_⟩, hA, ?_⟩
    · change IsSegalSpace ((sliceFunctor 0 k).op ⋙ coherentHom P F G)
      rw [sliceFunctor_zero]
      let Φ := alongFirst (Fin.tail k)
      refine isSegalSpace_of_isPushout hG (α := Φ.whiskerLeft (constantPairs P F))
        (π := Φ.whiskerLeft (fst (vertexSources F) _)) (β := Φ.whiskerLeft (pairCells P F))
        (γ := Φ.whiskerLeft (vertexCells P F)) (fun _ => isPushout_cells P F _)
        (fun _ => mono_constantPairs P F _) ?_ ?_ ?_
      · exact (h 0 _).1.of_iso (Functor.isoWhiskerRight (NatIso.op (alongPairsIso P F _ _)) _)
      · exact (isSegalSpace_directionSpace_const _ hG).of_iso
          (Functor.isoWhiskerRight (NatIso.op (alongPairsIso P F _ _)) _)
      · exact isSegalSpace_directionSpace_const F hG
    · have := (NatIso.isIso_map_iff ((frontVerticesIso F ⦋0⦌).symm ≪≫
        asIso (Functor.whiskerLeft (frontIndex ⦋0⦌) (vertexCells P F))) (toZero k)).1
          (inferInstanceAs (IsIso (𝟙 _)))
      exact isWeakEquivalence_of_isIso ((transformations G).map (Quiver.Hom.op
        ((frontIndex ⦋0⦌ ⋙ walkingCells P ⋙ tensorLeft F).map (toZero k))))
    · change IsCompleteSegalSpace ((sliceFunctor 0 _).op ⋙ coherentHom P F G)
      rw [sliceFunctor_zero]
      exact (h 0 _).of_iso (Functor.isoWhiskerRight (NatIso.op
        ((asIso (Functor.whiskerLeft (alongFirst (zeroIndex n)) (pairCells P F))).symm ≪≫
          alongPairsIso P F _ _)) (transformations G))

end Checks.FunctorSpace
