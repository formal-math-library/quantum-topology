/-
Factorization homology at a marked point is determined by its coefficients.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Uniqueness

/-!
# Factorization homology at a marked point is unique

Factorization homology of marked surfaces is described by a balanced braided category, the algebra
of discs, and a braided module category, the value at a marked disc.  The functor from marked discs
has more data than these.  For a closed surface with one marked point they do not matter: its
category, with the functor that inserts objects at the point, is the relative tensor product over
the category of the annulus, which is unique.

## Main results

* `FactorizationHomology.IsMarkedFactorizationHomologyOf.exists_equivalence`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat

namespace FactorizationHomology

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

/-- Every chart has a plane beside the puncture at its centre. -/
theorem Surface.exists_isPlaneBesidePuncture {S : Surface.{w} false}
    (e : Surface.plane.{w} false ⟶ S) :
    ∃ (S' : Surface.{w} false) (j : S' ⟶ S) (c : Surface.plane.{w} false ⟶ S'),
      IsPlaneBesidePuncture e j c := by
  let U : TopologicalSpace.Opens S :=
    ⟨{Hom.toContinuousMap e (ModelDisk.ofPlane 0)}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hr : Set.range ((Surface.forget false).map (S.ofRestrict U)) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ := Subtype.range_coe
  obtain ⟨c, hc⟩ := exists_comp_eq_of_range_subset (S.ofRestrict U) (punctureMap ≫ e)
    (range_comp_subset hr punctureMap punctureMap_ne_zero)
  exact ⟨S.restrict U, S.ofRestrict U, c, hr, hc⟩

/-- **The coefficients determine factorization homology at a marked point.**  Let `A` be a braided
tensor category in `Pr_c` over a field, abelian and rigid, with a twist, and `(𝕄, E)` a braided
module category over `A`.  Any two factorization homologies of marked surfaces with these
coefficients have, at a closed connected surface with one marked point, equivalent categories, and
the equivalence respects the functors that insert the objects of `𝕄` at the point.  It does not
matter which automorphisms `φ`, `φ'` of the identity of `𝕄` turn the marked disc. -/
theorem IsMarkedFactorizationHomologyOf.exists_equivalence {k : Type w} [Field k]
    {A : Pr.{w, w, w+1} k} [IsLocallyFinitelyPresentable.{w} A.carrier]
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)]
    (habelian : Nonempty (Abelian A.carrier))
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {𝕄 : Pr.{w, w, w+1} k}
    [MonoidalRightAction A.carrier 𝕄.carrier] [Pr.IsRightModuleCategory k A 𝕄]
    {E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier} {φ φ' : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier}
    {𝔾 𝔾' : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} (h : IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ)
    (h' : IsMarkedFactorizationHomologyOf 𝔾' A θ 𝕄 E φ') {S : Surface.{w + 1} false}
    [CompactSpace S] [ConnectedSpace S] [BoundarylessManifold S.corners S]
    {e : Surface.plane.{w + 1} false ⟶ S} {D D' : Pr.{w, w, w+1} k} {i : 𝕄.carrier ⥤ D.carrier}
    {i' : 𝕄.carrier ⥤ D'.carrier} (hi : IsPointPushforward 𝔾 e 𝕄 D i)
    (hi' : IsPointPushforward 𝔾' e 𝕄 D' i') :
    ∃ Φ : D.carrier ≌ D'.carrier, IsCocontinuousLinear k Φ.functor ∧
      Nonempty (i ⋙ Φ.functor ≅ i') := by
  obtain ⟨S', j, c, hc⟩ := Surface.exists_isPlaneBesidePuncture e
  obtain ⟨⟨𝔽, M, _, O, Γ, -, -, hM, hO, hΓ, -⟩, ⟨F⟩, H⟩ :=
    nonempty_end_linearEquiv_reduction_proved A habelian hrigid θ h.2.1.2.1 S e S' j c hc
  obtain ⟨_, _, -, -, H⟩ := H F 𝔽 M O Γ hM hO hΓ
  obtain ⟨-, -, H, -⟩ := H 𝕄 E
  obtain ⟨T, hT, ⟨t⟩⟩ := H φ 𝔾 D i h hi
  obtain ⟨T', hT', ⟨t'⟩⟩ := H φ' 𝔾' D' i' h' hi'
  obtain ⟨Φ, hΦ, ⟨f⟩⟩ := hT.exists_equivalence hT'
  exact ⟨Φ, hΦ, ⟨Functor.isoWhiskerRight t.symm Φ.functor ≪≫ f.app O ≪≫ t'⟩⟩

end FactorizationHomology
