/-
Detection of the loop of one turn and whiskering by invertible 1-morphisms.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ArrowClass
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CellDetection
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer
import Canon.FusionFieldTheory.Proofs.RotationSphere.InvertibleInduction

/-!
# Detection of the turn under whiskering

Whiskering by an invertible 1-morphism of the cells of a complete space does not change whether two
cells detect the loop of one turn, by induction over invertible 1-morphisms: the property passes
to composites and inverses and is invariant at the ends of paths.

## Main definitions

* `FusionFieldTheory.RotationSphere.PreservesDetection`: whiskering by a 1-morphism keeps and
  reflects detection.

## Main results

* `FusionFieldTheory.RotationSphere.preservesDetection_map_iff`: invariance along equivalences.
* `FusionFieldTheory.RotationSphere.preservesDetection_of_isInvertible`: invertible 1-morphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
  CobordismGeneral.Algebras FusionFieldTheory.Dualizable
open SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}

/-- Cells which correspond under invertible cells detect the turn together. -/
theorem cellsDetectTurn_iff_of_comm (hW : IsCompleteSegalSpace (W _⦋1⦌))
    {f f' f'' g g' g'' : a ⟶ b} {φ : f ⟶ f'} {ψ : f' ⟶ f''} {φ' : g ⟶ g'} {ψ' : g' ⟶ g''}
    (α : f ≅ g) (β : f' ≅ g') (γ : f'' ≅ g'') (h₁ : φ ≫ β.hom = α.hom ≫ φ')
    (h₂ : ψ ≫ γ.hom = β.hom ≫ ψ') : CellsDetectTurn φ ψ ↔ CellsDetectTurn φ' ψ' := by
  obtain rfl : φ' = α.inv ≫ φ ≫ β.hom := by rw [h₁, Iso.inv_hom_id_assoc]
  obtain rfl : ψ' = β.inv ≫ ψ ≫ γ.hom := by rw [h₂, Iso.inv_hom_id_assoc]
  refine ⟨fun hd => hd.conj hW α β γ, fun hd => ?_⟩
  have := hd.conj hW α.symm β.symm γ.symm
  simpa using this

/-- Whiskering by the 1-morphism keeps and reflects detection of the turn, on both sides. -/
structure PreservesDetection (i : a ⟶ b) : Prop where
  left {c : MarkedBicat h} {f f' f'' : b ⟶ c} (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (i ◁ φ) (i ◁ ψ) ↔ CellsDetectTurn φ ψ
  right {c : MarkedBicat h} {f f' f'' : c ⟶ a} (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (φ ▷ i) (ψ ▷ i) ↔ CellsDetectTurn φ ψ

variable (hW : IsCompleteSegalSpace (W _⦋1⦌))
include hW

/-- Isomorphic 1-morphisms preserve detection together. -/
theorem PreservesDetection.of_iso {i j : a ⟶ b} (hi : PreservesDetection i) (e : i ≅ j) :
    PreservesDetection j where
  left φ ψ := (cellsDetectTurn_iff_of_comm hW (Bicategory.whiskerRightIso e _)
    (Bicategory.whiskerRightIso e _) (Bicategory.whiskerRightIso e _)
    (Bicategory.whisker_exchange e.hom φ) (Bicategory.whisker_exchange e.hom ψ)).symm.trans
      (hi.left φ ψ)
  right φ ψ := (cellsDetectTurn_iff_of_comm hW (Bicategory.whiskerLeftIso _ e)
    (Bicategory.whiskerLeftIso _ e) (Bicategory.whiskerLeftIso _ e)
    (Bicategory.whisker_exchange φ e.hom).symm
    (Bicategory.whisker_exchange ψ e.hom).symm).symm.trans (hi.right φ ψ)

/-- Identities preserve detection. -/
theorem preservesDetection_id (a : MarkedBicat h) : PreservesDetection (𝟙 a) where
  left φ ψ := cellsDetectTurn_iff_of_comm hW (λ_ _) (λ_ _) (λ_ _)
    (Bicategory.leftUnitor_naturality φ) (Bicategory.leftUnitor_naturality ψ)
  right φ ψ := cellsDetectTurn_iff_of_comm hW (ρ_ _) (ρ_ _) (ρ_ _)
    (Bicategory.rightUnitor_naturality φ) (Bicategory.rightUnitor_naturality ψ)

/-- Composites of 1-morphisms which preserve detection do. -/
theorem PreservesDetection.comp {i : a ⟶ b} {j : b ⟶ c} (hi : PreservesDetection i)
    (hj : PreservesDetection j) : PreservesDetection (i ≫ j) where
  left φ ψ := (cellsDetectTurn_iff_of_comm hW (α_ _ _ _) (α_ _ _ _) (α_ _ _ _)
    (Bicategory.associator_naturality_right i j φ)
    (Bicategory.associator_naturality_right i j ψ)).trans ((hi.left _ _).trans (hj.left φ ψ))
  right φ ψ := (cellsDetectTurn_iff_of_comm hW (α_ _ _ _) (α_ _ _ _) (α_ _ _ _)
    (Bicategory.associator_naturality_left φ i j)
    (Bicategory.associator_naturality_left ψ i j)).symm.trans ((hj.right _ _).trans (hi.right φ ψ))

/-- An inverse of a 1-morphism which preserves detection does. -/
theorem PreservesDetection.of_inverse {i : a ⟶ b} {j : b ⟶ a} (hi : PreservesDetection i)
    (u : i ≫ j ≅ 𝟙 a) (v : j ≫ i ≅ 𝟙 b) : PreservesDetection j where
  left φ ψ := by
    have hu := (preservesDetection_id hW a).of_iso hW u.symm
    refine (hi.left (j ◁ φ) (j ◁ ψ)).symm.trans (Iff.trans ?_ (hu.left φ ψ))
    exact (cellsDetectTurn_iff_of_comm hW (α_ _ _ _) (α_ _ _ _) (α_ _ _ _)
      (Bicategory.associator_naturality_right i j φ)
      (Bicategory.associator_naturality_right i j ψ)).symm
  right φ ψ := by
    have hv := (preservesDetection_id hW b).of_iso hW v.symm
    refine (hi.right (φ ▷ j) (ψ ▷ j)).symm.trans (Iff.trans ?_ (hv.right φ ψ))
    exact cellsDetectTurn_iff_of_comm hW (α_ _ _ _) (α_ _ _ _) (α_ _ _ _)
      (Bicategory.associator_naturality_left φ j i) (Bicategory.associator_naturality_left ψ j i)

end Marked

section Map

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h')

/-- **Preservation of detection is invariant** along a map of marked spaces which is onto the
marks, an equivalence on the edges between marks and keeps and reflects detection. -/
theorem preservesDetection_map_iff
    (hW' : IsCompleteSegalSpace (W' _⦋1⦌))
    (hdet : ∀ {a b : MarkedBicat h} {f f' f'' : a ⟶ b} (φ : f ⟶ f') (ψ : f' ⟶ f''),
      CellsDetectTurn ((F.homFunctor a b).map φ) ((F.homFunctor a b).map ψ) ↔
        CellsDetectTurn φ ψ)
    (heq : ∀ a b : MarkedBicat h, (F.homFunctor a b).IsEquivalence)
    (hsurj : Function.Surjective F.obj) {a b : MarkedBicat h} (i : a ⟶ b) :
    PreservesDetection (F.mapHom i) ↔ PreservesDetection i := by
  have hl : ∀ {c : MarkedBicat h} {f f' f'' : b ⟶ c} (φ : f ⟶ f') (ψ : f' ⟶ f''),
      CellsDetectTurn (i ◁ φ) (i ◁ ψ) ↔
        CellsDetectTurn (F.mapHom i ◁ (F.homFunctor b c).map φ)
          (F.mapHom i ◁ (F.homFunctor b c).map ψ) := fun {c} {f f' f''} φ ψ =>
    (hdet (i ◁ φ) (i ◁ ψ)).symm.trans
      (cellsDetectTurn_iff_of_comm hW' (F.mapCompIso i f) (F.mapCompIso i f') (F.mapCompIso i f'')
        ((Iso.eq_comp_inv (F.mapCompIso i f')).1
          ((F.pseudofunctor.map₂_whisker_left i φ).trans (Category.assoc _ _ _).symm))
        ((Iso.eq_comp_inv (F.mapCompIso i f'')).1
          ((F.pseudofunctor.map₂_whisker_left i ψ).trans (Category.assoc _ _ _).symm)))
  have hr : ∀ {c : MarkedBicat h} {f f' f'' : c ⟶ a} (φ : f ⟶ f') (ψ : f' ⟶ f''),
      CellsDetectTurn (φ ▷ i) (ψ ▷ i) ↔
        CellsDetectTurn ((F.homFunctor c a).map φ ▷ F.mapHom i)
          ((F.homFunctor c a).map ψ ▷ F.mapHom i) := fun {c} {f f' f''} φ ψ =>
    (hdet (φ ▷ i) (ψ ▷ i)).symm.trans
      (cellsDetectTurn_iff_of_comm hW' (F.mapCompIso f i) (F.mapCompIso f' i) (F.mapCompIso f'' i)
        ((Iso.eq_comp_inv (F.mapCompIso f' i)).1
          ((F.pseudofunctor.map₂_whisker_right φ i).trans (Category.assoc _ _ _).symm))
        ((Iso.eq_comp_inv (F.mapCompIso f'' i)).1
          ((F.pseudofunctor.map₂_whisker_right ψ i).trans (Category.assoc _ _ _).symm)))
  refine ⟨fun hi => ⟨fun φ ψ => (hl φ ψ).trans ((hi.left _ _).trans (hdet φ ψ)),
    fun φ ψ => (hr φ ψ).trans ((hi.right _ _).trans (hdet φ ψ))⟩, fun hi => ⟨?_, ?_⟩⟩
  · intro c' g g' g'' φ' ψ'
    obtain ⟨c, rfl⟩ := hsurj c'
    let G := F.homFunctor b c
    have := heq b c
    let e := G.objObjPreimageIso g
    let e' := G.objObjPreimageIso g'
    let e'' := G.objObjPreimageIso g''
    obtain ⟨φ, hφ⟩ := G.map_surjective (e.hom ≫ φ' ≫ e'.inv)
    obtain ⟨ψ, hψ⟩ := G.map_surjective (e'.hom ≫ ψ' ≫ e''.inv)
    have h₁ : G.map φ ≫ e'.hom = e.hom ≫ φ' := by simp [hφ]
    have h₂ : G.map ψ ≫ e''.hom = e'.hom ≫ ψ' := by simp [hψ]
    refine (cellsDetectTurn_iff_of_comm hW' (Bicategory.whiskerLeftIso (F.mapHom i) e)
      (Bicategory.whiskerLeftIso _ e') (Bicategory.whiskerLeftIso _ e'') ?_ ?_).symm.trans
        ((hl φ ψ).symm.trans ((hi.left φ ψ).trans ((hdet φ ψ).symm.trans
          (cellsDetectTurn_iff_of_comm hW' e e' e'' h₁ h₂))))
    · exact (Bicategory.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg _ h₁).trans (Bicategory.whiskerLeft_comp _ _ _))
    · exact (Bicategory.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg _ h₂).trans (Bicategory.whiskerLeft_comp _ _ _))
  · intro c' g g' g'' φ' ψ'
    obtain ⟨c, rfl⟩ := hsurj c'
    let G := F.homFunctor c a
    have := heq c a
    let e := G.objObjPreimageIso g
    let e' := G.objObjPreimageIso g'
    let e'' := G.objObjPreimageIso g''
    obtain ⟨φ, hφ⟩ := G.map_surjective (e.hom ≫ φ' ≫ e'.inv)
    obtain ⟨ψ, hψ⟩ := G.map_surjective (e'.hom ≫ ψ' ≫ e''.inv)
    have h₁ : G.map φ ≫ e'.hom = e.hom ≫ φ' := by simp [hφ]
    have h₂ : G.map ψ ≫ e''.hom = e'.hom ≫ ψ' := by simp [hψ]
    refine (cellsDetectTurn_iff_of_comm hW' (Bicategory.whiskerRightIso e (F.mapHom i))
      (Bicategory.whiskerRightIso e' _) (Bicategory.whiskerRightIso e'' _) ?_ ?_).symm.trans
        ((hr φ ψ).symm.trans ((hi.right φ ψ).trans ((hdet φ ψ).symm.trans
          (cellsDetectTurn_iff_of_comm hW' e e' e'' h₁ h₂))))
    · exact (Bicategory.comp_whiskerRight _ _ _).symm.trans
        ((congrArg (Bicategory.whiskerRight · (F.mapHom i)) h₁).trans
          (Bicategory.comp_whiskerRight _ _ _))
    · exact (Bicategory.comp_whiskerRight _ _ _).symm.trans
        ((congrArg (Bicategory.whiskerRight · (F.mapHom i)) h₂).trans
          (Bicategory.comp_whiskerRight _ _ _))

end Map

section Cells

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- Preservation of detection is invariant at the ends of paths. -/
theorem preservesDetection_pathEnd_iff (k : Fin 2)
    {a b : MarkedBicat (isMarked_cells (isCompleteNFoldSegal_pathUple hX))} (i : a ⟶ b) :
    PreservesDetection ((pathEnd hX k).mapHom i) ↔ PreservesDetection i :=
  preservesDetection_map_iff (pathEnd hX k)
    (isCompleteSegalSpace_pinned_cells hX)
    (fun φ ψ => cellsDetectTurn_map_iff (isCompleteNFoldSegal_pathUple hX) hX _
      (fun _ => isWeakEquivalence_pathSpace_ev _ k) _ _ _ _ φ ψ)
    (isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _
      (fun _ _ => isWeakEquivalence_pathSpace_ev _ k))
    (fun b => ⟨⟨mapPoint (cellsMap 1 (pathUple.const X)) b.mark⟩,
      congrArg MarkedBicat.mk (mapPoint_pathEnd_const k b.mark)⟩) i

/-- **Whiskering by an invertible 1-morphism keeps and reflects detection of the turn.** -/
theorem preservesDetection_of_isInvertible {a b : MarkedBicat (isMarked_cells hX)} {i : a ⟶ b}
    (hi : IsInvertible i) : PreservesDetection i :=
  have hW := isCompleteSegalSpace_pinned_cells hX
  invertible_induction hX (motive := fun i => PreservesDetection i)
    (fun hi e => hi.of_iso hW e) (preservesDetection_id hW) (fun hi hj => hi.comp hW hj)
    (fun hi u v => hi.of_inverse hW u v)
    (fun e h => (preservesDetection_pathEnd_iff hX 1 e).2
      ((preservesDetection_pathEnd_iff hX 0 e).1 h)) hi

end Cells

end FusionFieldTheory.RotationSphere
