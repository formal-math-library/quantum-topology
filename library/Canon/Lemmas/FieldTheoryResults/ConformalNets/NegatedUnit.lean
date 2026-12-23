/-
Negated morphisms of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedMorphism
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# Negated morphisms of sectors

Multiplication by `-1` is an automorphism of the identity functor of sectors over identities of
defects. The negative of a unitor of a nonzero sector is no unitor.

## Main definitions

* `FieldTheoryResults.ConformalNets.negation`: multiplication by `-1`.

## Main results

* `FieldTheoryResults.ConformalNets.not_isTopUnitMap_negHom`: a negated unitor of a nonzero sector is none.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Multiplication by `-1`** as an automorphism of the identity functor of sectors. -/
def negation : 𝟭 SectorObj ≅ 𝟭 SectorObj :=
  NatIso.ofComponents
    (fun H =>
      { hom := negHom (𝟙 H)
        inv := negHom (𝟙 H)
        hom_inv_id := by
          exact (comp_negHom _ (𝟙 H)).trans ((congrArg negHom
            (Category.comp_id (negHom (𝟙 H)))).trans (negHom_negHom _))
        inv_hom_id := by
          exact (comp_negHom _ (𝟙 H)).trans ((congrArg negHom
            (Category.comp_id (negHom (𝟙 H)))).trans (negHom_negHom _)) })
    fun f => by
      show f ≫ negHom (𝟙 _) = negHom (𝟙 _) ≫ f
      rw [comp_negHom, negHom_comp, Category.comp_id, Category.id_comp]

/-- A morphism negated is that followed by the negation. -/
theorem comp_negation {H K : SectorObj} (f : H ⟶ K) : f ≫ negation.hom.app K = negHom f :=
  (comp_negHom f (𝟙 K)).trans (congrArg negHom (Category.comp_id f))

/-- A vertical identity of the identity defect of the trivial net is nonzero. -/
theorem nontrivial_vacuum (O : Operations) :
    Nontrivial (O.vacuum (Defect.identity FiniteNet.trivial)).sector.space := by
  obtain ⟨v, hv⟩ := exists_unit_trivial (O.standard (Defect.identity FiniteNet.trivial))
  refine ⟨O.vacuumIso _ v, 0, fun h => ?_⟩
  have h2 := (O.vacuumIso (Defect.identity FiniteNet.trivial)).norm_map v
  rw [h, norm_zero, hv] at h2
  exact zero_ne_one h2

/-- **A negated unitor of a nonzero sector is no unitor.** -/
theorem not_isTopUnitMap_negHom (O : Operations) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) [Nontrivial H.sector.space]
    {e : (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩}
    (he : O.IsTopUnit H e) : ¬IsTopUnitMap O H (negHom e.hom) := fun h => by
  have hn : O.IsTopUnit H (e ≪≫ negation.app _) := by
    unfold Operations.IsTopUnit
    rw [show (e ≪≫ negation.app _).hom = negHom e.hom from comp_negation e.hom]
    exact h
  have hT : -SectorHom.toCLM e.hom = SectorHom.toCLM e.hom :=
    (congrArg SectorHom.toCLM (comp_negation e.hom)).symm.trans
      (congrArg (fun i => SectorHom.toCLM i.hom) (hn.unique he))
  obtain ⟨v, hv⟩ := exists_ne (0 : H.sector.space)
  refine hv ?_
  have hinv : SectorHom.toCLM e.hom (SectorHom.toCLM e.inv v) = v :=
    DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v
  have h0 := DFunLike.congr_fun hT (SectorHom.toCLM e.inv v)
  rw [neg_apply, hinv] at h0
  exact (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).mp
    ((two_smul ℂ v).trans (neg_eq_iff_add_eq_zero.mp h0))

end FieldTheoryResults.ConformalNets

end
