import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceHorns
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift

/-!
# Diagrams of equivalences along weak equivalences

Colimits of diagrams all whose edges are equivalences restrict along weak equivalences of their
indices: both diagrams extend to one on a Kan complex in which the two indices are final.

See more: Lurie, *Higher topos theory*, Corollary 4.1.2.6.

## Main results

* `SSet.IsColimitCylinder.precomp_of_isWeakEquivalence`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace SSet

/-- A Kan complex is a right fibration over the point. -/
theorem isRightFibration_toPt_of_kanComplex (Q : SSet.{u}) [KanComplex Q] :
    IsRightFibration_o (toPt_o Q) := fun _ _ _ ↦ ⟨fun {f _} _ ↦ by
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling f
  exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩

/-- A colimit cylinder of a diagram of equivalences restricts to one along a weak equivalence. -/
theorem IsColimitCylinder.precomp_of_isWeakEquivalence {A B : SSet.{0}} {f : A ⟶ B}
    (hf : Canon.IsWeakEquivalence f) {X : SSet.{u}} [Quasicategory X]
    {k : uliftFunctor.{u, 0}.obj B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : IsColimitCylinder k z)
    (hd : ∀ e, IsEquivalenceEdge_o (Edge.mk' ((ι₀ ≫ k).app (op ⦋1⦌) e))) :
    IsColimitCylinder (uliftFunctor.{u, 0}.map f ▷ Δ[1] ≫ k) z := by
  let U := uliftFunctor.{u, 0}
  have : KanComplex (X.core : SSet.{u}) := kanComplex_core hasEquivalenceHornFillers
  have hcore : Subcomplex.range (ι₀ ≫ k) ≤ X.core := by
    rintro m _ ⟨x, rfl⟩ g
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((ι₀ ≫ k).app _ ((U.obj B).map g.op x)))
      (NatTrans.naturality_apply (ι₀ ≫ k) g.op x) (hd _)
  -- a Kan complex in which `B` is final
  obtain ⟨Z, i, qZ, -, hi, hqZ, -⟩ := exists_rightAnodyne_comp_isRightFibration (toPt_o B)
  rw [stdSimplex.isTerminalObj₀.hom_ext qZ (toPt_o Z)] at hqZ
  have : KanComplex Z := kanComplex_of_isRightFibration hqZ
  have hi' := rightAnodyne_uliftFunctor_map.{u} hi
  have : Mono (U.map i) := rightAnodyne_le_monomorphisms _ hi'
  obtain ⟨F, hF⟩ := exists_extension hi' (isRightFibration_toPt_of_kanComplex (X.core : SSet.{u}))
    (Subcomplex.lift (ι₀ ≫ k) hcore)
  obtain ⟨H, hH, -⟩ := hk.exists_homotopy
  have hk₁ : ι₁ ≫ k = const z := by rw [← hH]; exact H.h₁
  obtain ⟨kZ, -, kZ₁, kZi⟩ := exists_cylinder_extension_rightAnodyne (U.map i) hi' (F ≫ X.core.ι)
    (k' := k) (by rw [reassoc_of% hF]; rfl) hk₁
  have hcolZ : IsColimitCylinder kZ z :=
    (IsColimitCylinder.precomp_iff_rightAnodyne kZ₁ (U.map i) hi').1 (by rwa [kZi])
  -- in it `A` is final too
  obtain ⟨V, a, q, -, ha, hq, haq⟩ := exists_rightAnodyne_comp_isRightFibration (f ≫ i)
  have hqV : IsRightFibration_o (toPt_o V) := by
    rw [← stdSimplex.isTerminalObj₀.hom_ext (q ≫ toPt_o Z) (toPt_o V)]
    exact hq.comp hqZ
  have : KanComplex V := kanComplex_of_isRightFibration hqV
  have hw : Canon.IsWeakEquivalence q :=
    (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
      (anodyneExtensions_of_rightAnodyne ha))).1 (by
        rw [haq]
        exact hf.comp (Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne hi)))
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre
      (isWeakEquivalence_vertexFibre_of_weakEquivalence hq hw))
  have ha' := rightAnodyne_uliftFunctor_map.{u} ha
  have ht' := rightAnodyne_uliftFunctor_map.{u} ht
  have : Mono (U.map a) := rightAnodyne_le_monomorphisms _ ha'
  have : Mono (U.map t) := rightAnodyne_le_monomorphisms _ ht'
  have hq₁ : ι₁ ≫ U.map q ▷ Δ[1] ≫ kZ = const z := by rw [ι₁_comp_assoc, kZ₁, comp_const]
  have hcolV : IsColimitCylinder (U.map q ▷ Δ[1] ≫ kZ) z :=
    (IsColimitCylinder.precomp_iff_rightAnodyne hq₁ (U.map t) ht').1 (by
      rwa [← comp_whiskerRight_assoc, ← U.map_comp, htq, U.map_id, id_whiskerRight,
        Category.id_comp])
  have := (IsColimitCylinder.precomp_iff_rightAnodyne hq₁ (U.map a) ha').2 hcolV
  rwa [← comp_whiskerRight_assoc, ← U.map_comp, haq, U.map_comp, comp_whiskerRight_assoc,
    kZi] at this

end SSet
