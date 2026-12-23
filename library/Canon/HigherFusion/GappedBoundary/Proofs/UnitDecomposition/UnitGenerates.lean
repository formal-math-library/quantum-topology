/-
The identity of a unit generates its endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionInPart
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.Components
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitTransfer

/-!
# The identity of a unit generates

Where endomorphisms of an object split into copies of the identity and compositions with the
2-morphisms between them keep coproducts, 2-morphisms out of them are determined by their
restrictions along the 2-morphisms out of the identity. By transposition the same holds for
2-morphisms into an arrow with a right adjoint out of its composites with them. Both hold at a
unit of the part.

* `HigherFusion.eq_of_forall_id_comp`: the first for classes.
* `HigherFusion.FusEmbedding.eq_of_forall_unit_whiskerRight`: the second in the part.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X}

/-- The identity generates the endomorphisms split into copies of it. -/
theorem eq_of_forall_id_comp {u : X.Obj}
    (hS : ∀ w : (X.homSpace u u).Obj, ∃ κ : Type, Nonempty
      (ArrowSplitting (isCompleteNFoldSegal_homSpace hX u u) (X.idHom u) w κ))
    (hadj : ∀ {w b : (X.homSpace u u).Obj} (x : hoCat ((X.homSpace u u).homSpace w b)),
      (compRight (isCompleteNFoldSegal_homSpace hX u u) w x).IsLeftAdjoint)
    {A B : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u}
    {s t : A ⟶ B} (h : ∀ q : 𝟙 _ ⟶ A, q ≫ s = q ≫ t) : s = t := by
  obtain ⟨w, ⟨i⟩⟩ := exists_arrowHom_iso hX A
  obtain ⟨b, ⟨j⟩⟩ := exists_arrowHom_iso hX B
  obtain ⟨o⟩ : Nonempty (𝟙 (markedObj (n := n + 1) hX u) ≅
      (arrowHom hX u u).obj (hoCat.mk (X.idHom u))) :=
    (nonempty_iso_id_markedHom_idHom (n := n + 1) hX u).map Iso.symm
  obtain ⟨κ, ⟨T⟩⟩ := hS w
  let F := arrowHom hX u u
  let φ : hoCat.mk w ⟶ hoCat.mk b := F.preimage (i.inv ≫ s ≫ j.hom)
  let ψ : hoCat.mk w ⟶ hoCat.mk b := F.preimage (i.inv ≫ t ≫ j.hom)
  have key : φ = ψ := by
    refine T.homMk_eq_of_components (φ := φ) (ψ := ψ) (fun x => hadj x) fun k => ?_
    let c : hoCat.mk (X.idHom u) ⟶ hoCat.mk w := hoCat.homMk (T.s k).as
    refine F.map_injective ?_
    let q : 𝟙 (markedObj (n := n + 1) hX u) ⟶ A := o.hom ≫ F.map c ≫ i.inv
    have hk := h q
    simp only [q] at hk
    simp only [Category.assoc, cancel_epi] at hk
    replace hk := congrArg (fun e => e ≫ j.hom) hk
    simp only [Category.assoc] at hk
    change F.map (c ≫ φ) = F.map (c ≫ ψ)
    simp only [φ, ψ, Functor.map_comp, Functor.map_preimage]
    exact hk
  have e := congrArg F.map key
  simp only [φ, ψ, Functor.map_preimage, cancel_epi, cancel_mono] at e
  exact e

end HigherFusion

namespace CategoryTheory.Bicategory

/-- Where the identity generates the endomorphisms of the source of `w`, it generates the
2-morphisms into `w` from its composites with endomorphisms. -/
theorem Adjunction.eq_of_forall_whiskerRight {B : Type*} [Bicategory B] {a b : B} {w : a ⟶ b}
    {w' : b ⟶ a} (adj : Bicategory.Adjunction w w')
    (hgen : ∀ {A A' : a ⟶ a} {s t : A ⟶ A'}, (∀ q : 𝟙 a ⟶ A, q ≫ s = q ≫ t) → s = t)
    {A : a ⟶ a} {s t : A ≫ w ⟶ w} (h : ∀ q : 𝟙 a ⟶ A, q ▷ w ≫ s = q ▷ w ≫ t) : s = t := by
  refine adj.homEquiv₂.injective (hgen fun q => ?_)
  have hn : ∀ s : A ≫ w ⟶ w, q ≫ adj.homEquiv₂ s = adj.homEquiv₂ (q ▷ w ≫ s) := fun s => by
    rw [homEquiv₂_apply, homEquiv₂_apply, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  rw [hn, hn, h q]

end CategoryTheory.Bicategory

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The identity of a unit generates** the 2-morphisms into an arrow out of the composites with
it. -/
theorem eq_of_forall_unit_whiskerRight {u z : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {w : markedObj (n := 0 + 1) (E.part_complete.2 (1 : ℕ)) u ⟶
      markedObj (n := 0 + 1) (E.part_complete.2 (1 : ℕ)) z}
    {A : markedObj (n := 0 + 1) (E.part_complete.2 (1 : ℕ)) u ⟶
      markedObj (n := 0 + 1) (E.part_complete.2 (1 : ℕ)) u}
    {s t : A ≫ w ⟶ w} (h : ∀ q : 𝟙 _ ⟶ A, q ▷ w ≫ s = q ▷ w ≫ t) : s = t := by
  obtain ⟨-, w', ⟨adj⟩⟩ := adjoints_of_admitsAdjointCells (n := 0 + 1) (E.part_complete.2 (1 : ℕ))
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2) w
  refine adj.eq_of_forall_whiskerRight (fun {A A' s t} => eq_of_forall_id_comp (n := 0)
    (fun v => ?_) (fun {v b} x => ?_)) h
  · obtain ⟨S⟩ := E.nonempty_unitSplitting hu v
    obtain ⟨T, -⟩ := S.exists_arrowSplitting
    exact ⟨_, ⟨T⟩⟩
  · have hU := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u
    obtain ⟨⟨l, ⟨al⟩⟩, r, ⟨ar⟩⟩ := adjoints_of_admitsAdjointCells hU
      (admitsAdjointCells_homSpace E.isPart.2.1.2 u u) ((markedHom hU v b).obj x)
    exact (adjoints_compRight hU x al ar).1

end HigherFusion.FusEmbedding

end
