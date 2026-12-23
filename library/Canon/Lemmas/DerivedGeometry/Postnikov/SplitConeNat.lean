import Canon.Lemmas.DerivedGeometry.Postnikov.Diagrams
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFunctorial

/-!
# Maps of squares of split extensions

A map of algebras and a semilinear map of modules give a map of the squares of their split
extensions, bijective on homology at every level when both maps are bijective.

## Main definitions and results

* `DerivedGeometry.splitConeNat`: the map of squares.
* `DerivedGeometry.isHomologyBijective_splitConeNat`: bijective maps give bijections on homology.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T'] {N N' : Type u} [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
  [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N'] [Module T' N']
  [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N'] (φ : T →ₐ[k] T')
  (ψ : N →+ N') (hψ : ∀ t n, ψ (t • n) = φ t • ψ n)

/-- The map of squares of split extensions along a map of algebras and modules. -/
def splitConeNat (j : ℤ) : coneFunctor (splitSquareZero k T N j).squareCone ⟶
    coneFunctor (splitSquareZero k T' N' j).squareCone :=
  coneNat
    { app := fun
        | WalkingCospan.left => splitCoverNat φ ψ hψ j
        | WalkingCospan.right => quotientNat _ _ _ (map_mem_shiftIdeal φ ψ hψ j)
        | WalkingCospan.one => splitBaseNat φ ψ hψ j
      naturality := fun x y g => by
        cases g with
        | id => simp
        | term i =>
          cases i
          · exact toBase_baseNat _ _ _
          · exact bottom_baseNat _ _ _ }
    (shiftNat φ ψ hψ j) fun i => by
      match i with
      | WalkingCospan.left => exact incl_coverNat _ (map_mem_shiftIdeal φ ψ hψ j)
      | WalkingCospan.right => exact commQuotientMap_quotientNat _ _ _ (map_mem_shiftIdeal φ ψ hψ j)
      | WalkingCospan.one =>
        exact (Category.assoc _ _ _).trans ((congrArg ((splitSquareZero k T N j).incl ≫ ·)
          (toBase_baseNat _ (map_mem_shiftIdeal φ ψ hψ j) (map_mem_shiftIdeal φ ψ hψ j))).trans
            (incl_coverNat_assoc _ (map_mem_shiftIdeal φ ψ hψ j) _))

variable (hφb : Function.Bijective φ) (hψb : Function.Bijective ψ)

include hφb hψb in
/-- Bijective maps give bijections of split extensions. -/
theorem bijective_shiftNat (j : ℤ) : Function.Bijective (shiftNat φ ψ hψ j).hom.toAlgHom := by
  refine ⟨fun x y h => TrivSqZeroExt.ext (hφb.1 ?_) (hψb.1 ?_), fun y => ?_⟩
  · exact (fst_extensionMap φ ψ hψ x).symm.trans
      ((congrArg TrivSqZeroExt.fst h).trans (fst_extensionMap φ ψ hψ y))
  · exact (snd_extensionMap φ ψ hψ x).symm.trans
      ((congrArg TrivSqZeroExt.snd h).trans (snd_extensionMap φ ψ hψ y))
  · obtain ⟨t, ht⟩ := hφb.2 (TrivSqZeroExt.fst (y : TrivSqZeroExt T' N'))
    obtain ⟨n, hn⟩ := hψb.2 (TrivSqZeroExt.snd (y : TrivSqZeroExt T' N'))
    exact ⟨(inl t + inr n : TrivSqZeroExt T N),
      TrivSqZeroExt.ext ((fst_extensionMap φ ψ hψ _).trans (by simp [ht]))
        ((snd_extensionMap φ ψ hψ _).trans (by simp [hn]))⟩

include hφb hψb in
/-- Bijective maps give bijections on homology at every level. -/
theorem isHomologyBijective_splitConeNat (j : ℤ) (l : WithInitial WalkingCospan) :
    IsHomologyBijective ((splitConeNat φ ψ hψ j).app l) := by
  have hb := bijective_shiftNat φ ψ hψ hφb hψb
  have hs : ∀ i : ℤ, IsHomologyBijective (shiftNat φ ψ hψ i) := fun i =>
    isHomologyBijective_of_surjective _ (hb i).2 fun a ha _ => ⟨0, map_zero _, by
      rw [(hb i).1 (ha.trans (map_zero _).symm), map_zero]⟩
  have hq : IsHomologyBijective (quotientNat (splitSquareZero k T N j).isDGIdeal_ann
      (splitSquareZero k T' N' j).isDGIdeal_ann (shiftNat φ ψ hψ j)
      (map_mem_shiftIdeal φ ψ hψ j)) := by
    refine isHomologyBijective_of_surjective _ (fun z => ?_) fun a ha _ => ⟨0, map_zero _, ?_⟩
    · obtain ⟨y, rfl⟩ := commQuotientMap_surjective (h := (splitSquareZero k T' N' j).isDGIdeal_ann) z
      obtain ⟨x, rfl⟩ := (hb j).2 y
      exact ⟨(commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann).hom.toAlgHom x,
        desc_commQuotientMap _ _ _⟩
    · obtain ⟨x, rfl⟩ := commQuotientMap_surjective (h := (splitSquareZero k T N j).isDGIdeal_ann) a
      have hx := mem_shiftIdeal.1 (commQuotientMap_eq_zero_iff.1 ((apply_eq_of_eq
        (commQuotientMap_quotientNat (splitSquareZero k T N j).isDGIdeal_ann _ _
          (map_mem_shiftIdeal φ ψ hψ j)) x).symm.trans ha))
      rw [map_zero]
      refine (commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 (hφb.1 ?_))).symm
      exact (fst_extensionMap φ ψ hψ x).symm.trans (hx.trans (map_zero φ).symm)
  match l with
  | WithInitial.star => exact hs j
  | WithInitial.of WalkingCospan.right => exact hq
  | WithInitial.of WalkingCospan.left =>
    have hu : ∀ (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
        [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower k A M],
        IsHomologyBijective (splitSquareZero k A M j).toQuot := fun A M _ _ _ _ _ _ _ _ =>
      isHomologyBijective_of_surjective _ (splitSquareZero k A M j).toQuot_surjective
        fun _ ha hda => SquareZeroIdeals.exists_toQuot_primitive' _ ha hda
    refine IsHomologyBijective.of_trans (hu T' N') ?_
    exact (congrArg IsHomologyBijective (SquareZeroIdeals.coverNat_toQuot _ _)).mpr
      ((hu T N).trans hq)
  | WithInitial.of WalkingCospan.one =>
    have hm : ∀ (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
        [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower k A M],
        IsHomologyBijective (splitBaseMap k A M j) := fun A M _ _ _ _ _ _ _ _ =>
      isHomologyBijective_of_surjective _ (splitBaseMap_bijective k A M j).2 fun a ha _ =>
        ⟨0, map_zero _, by
          rw [(splitBaseMap_bijective k A M j).1 (ha.trans (map_zero _).symm), map_zero]⟩
    refine IsHomologyBijective.of_trans (hm T' N') ?_
    show IsHomologyBijective (splitBaseNat φ ψ hψ j ≫ splitBaseMap k T' N' j)
    rw [splitBaseNat_splitBaseMap]
    exact (hm T N).trans (hs (j + 1))

end DerivedGeometry

end
