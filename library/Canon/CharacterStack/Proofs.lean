/-
Quasi-coherent sheaves on the character stack of a punctured surface and factorization homology:
the proof.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProduct
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.Value.CharacterStackHomology
import Canon.Bridge.Proofs.FactorizationHomology.Value.QCohUniversal
import Canon.CharacterStack.Statements

/-!
# The character stack of a punctured surface: proof

The proof of `CharacterStack.nonempty_equivalence_qcoh_surfaceHomology`. The colimit over the
unions of discs of a surface is computed directly and compared with the value of the extension
along the slices of the reading of an algebra.
-/

universe w

open CategoryTheory FactorizationHomology PrTensor

namespace CharacterStack

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

/-- **Sheaves on the character stack of a punctured surface compute its factorization homology**
(Ben-Zvi, Brochier and Jordan, Theorem 7.1).

Route: the source identifies the sheaves on the stack with the modules over the functions on
`G^(2g+n-1)` in `Rep G` and compares with its Theorem 5.14; here the identification is
`FactorizationHomology.Bridge.Stack.nonempty_qcoh_equivalence_of_isPunctured` with
`Canon.EquivariantModule.equivalenceQCoh`, for the functions on the homomorphisms from the
fundamental group to `G`. Departures: that this group is free is not used, nor is Theorem 5.14,
with its gluing pattern and excision. The colimit of the representations of powers over the unions
of discs of the surface is computed directly as
`Canon.EquivariantModule.isBicolimit_freeMonodromy`, through
`FactorizationHomology.Bridge.exists_isBicolimit_repDisc`. For any algebra on `Rep G` with trivial
twist, the readings of its triangles are the associator, the unitors and the symmetry in the
coordinate of one plane (`FactorizationHomology.Bridge.nonempty_planesCells_readFunctor`), so such
a bicolimit is universal for the functor that the algebra gives on discs
(`FactorizationHomology.Bridge.exists_universal_of_planesCells`), and the extension by universal
values has the colimit property over every slice
(`FactorizationHomology.Bridge.isColimitCocone_toUnderlying_surface`). That such an algebra exists
is `FactorizationHomology.Bridge.exists_isDiskAlgebraOf_comod`, and that `Rep G` is locally
presentable is `FactorizationHomology.Bridge.isLocallyPresentable_comod`. Reductivity and
characteristic zero are not used. -/
theorem nonempty_equivalence_qcoh_surfaceHomology_proved (k : Type w) [Field k] [CharZero k]
    (H : Type w) [CommRing H] [HopfAlgebra k H]
    (_hG : AlgebraicGroup.IsReductive (AffineGroup.points k H))
    (S : Surface.{w + 1} false) (hS : S.IsPunctured) :
    ∃ _ : IsLocallyPresentable.{w} (Comod.{w, w, w} k H),
      (∃ 𝔸, IsDiskAlgebra false false (PrOp.proj k) 𝔸 ∧
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _)) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k,
        IsDiskAlgebra false false (PrOp.proj k) 𝔸 →
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _) →
        ∃ (F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (InfinityCat.underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w+1} k),
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F ∧
            (F.app _ (Mfld2Op.vertex S)).1 = PrOp.pt C ∧
            Nonempty ((CharacterStack k H S).QCoh ≌ C.carrier) := by
  open FactorizationHomology.Bridge in
  refine exists_surfaceHomology_qcoh k H S hS (@exists_isDiskAlgebraOf_comod k _ H _ _)
    (fun _ hA pick hpick M hM =>
      isColimitCocone_toUnderlying_surface (isStrictId_diskReading hA) pick hpick M hM)
    (@fun hlp A hA hAof _ _ D hobj hmap σ hσ => ?_)
  have e₁ := planesReadObj_one hAof
  let u : (readFunctor (diskData A)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤
      Comod.{w, w, w} k H := singleCoords e₁
  have : u.IsEquivalence := isEquivalence_singleCoords e₁
  exact exists_universal_of_planesCells hAof e₁ u ⟨eqToIso (singleCoords_eq_oneEval e₁)⟩
    (nonempty_planesCells_readFunctor hAof e₁) (Shrink.homeomorph S) hσ

end CharacterStack
