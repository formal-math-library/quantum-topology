import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.RegularUnits
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.HorizontalTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Triangles

/-!
# Adjunctions of central algebras from pairings

A pairing of translated central algebras by an equivalence gives an adjunction in every
sub-4-category of `BrTens` that holds the centred bimodules on the category of the first algebra.

* `BraidedDualizability.hcompBack`: horizontal composites of `Canon.CenteredBimodule`s as
  horizontal composites of `PrTensor.CenteredBimod`s.
* `BraidedDualizability.exists_centralAdjunction`: the adjunction of a pairing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

open Canon.Bridge.PrTensorCells

universe u

variable {k : Type u} [Field k]

/-- A horizontal composite of `Canon.CenteredBimodule`s over the translations of composites of
`PrTensor.CentralAlg`s gives one of the translated `PrTensor.CenteredBimod`s. -/
noncomputable def hcompBack {A B E : PrTensor.BrTensCat k} {C₁ D₁ : PrTensor.CentralAlg A B}
    {C₂ D₂ : PrTensor.CentralAlg B E} {CC DD : PrTensor.CentralAlg A E}
    {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC} {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD}
    {γ : Canon.CentralAlgebraComposition (alg C₁) (alg C₂) (alg CC)}
    {δ : Canon.CentralAlgebraComposition (alg D₁) (alg D₂) (alg DD)}
    (hC : algComposition cC = γ) (hD : algComposition cD = δ)
    {M : Canon.CenteredBimodule (alg C₁) (alg D₁)} {N : Canon.CenteredBimodule (alg C₂) (alg D₂)}
    {Z : Canon.CenteredBimodule (alg CC) (alg DD)} (h : Canon.HorizontalComposition γ δ M N Z) :
    PrTensor.CenteredBimod.HComposite (centeredBack M) (centeredBack N) cC cD (centeredBack Z) :=
  hcompositeBack (cast (by rw [hC, hD, centered_centeredBack, centered_centeredBack]) h)

variable {S : PrTensor.SubBrTens k} {X Y : S.Obj}

/-- A pairing of `F` with `G` by an equivalence makes `G` right adjoint to `F` in `S`. -/
theorem exists_centralAdjunction (F : S.One X Y) (G : S.One Y X)
    (h : Canon.CentralAlgebra.MopPairing (alg F.1) (alg G.1)) [h.functor.IsEquivalence]
    (hF : ∀ {X' Y' : S.Obj} {C D : S.One X' Y'} (M : PrTensor.CenteredBimod C.1 D.1),
      (bimod M.toBimodCatB).toPresentableLinearCategory =
        (alg F.1).toPresentableLinearCategory → S.two M) :
    Nonempty (CentralAdjunction S F G) := by
  obtain ⟨P, hP, ⟨cP⟩⟩ := Closure.exists_one_composite S F.1 G.1 F.2 G.2
  obtain ⟨Q, hQ, ⟨cQ⟩⟩ := Closure.exists_one_composite S G.1 F.1 G.2 F.2
  obtain ⟨T, hT₁, ⟨cT⟩⟩ := Closure.exists_one_composite S P F.1 hP F.2
  obtain ⟨R, hR₁, ⟨cR⟩⟩ := Closure.exists_one_composite S Q G.1 hQ G.2
  obtain ⟨γT', γR', U, V, UC, CV, DU, VD, hT, hR, hU, hV, ⟨nU⟩, ⟨nV⟩, hC, ⟨mU⟩, ⟨mV⟩, hD⟩ :=
    exists_triangles h (algComposition cP) (algComposition cQ) (algComposition cT)
      (algComposition cR)
  let eX := regularIso X.1
  let eY := regularIso Y.1
  let regX : S.One X X := ⟨PrTensor.CentralAlg.regular X.1, S.one_regular X.2⟩
  let regY : S.One Y Y := ⟨PrTensor.CentralAlg.regular Y.1, S.one_regular Y.2⟩
  let GF : S.One X X := ⟨P, hP⟩
  let FG : S.One Y Y := ⟨Q, hQ⟩
  let U' := eX.source U
  let V' := eY.target V
  have hU2 : S.two (centeredBack (C := regX.1) (D := P) U') := hF (C := regX) (D := GF) _ hU
  have hV2 : S.two (centeredBack (C := Q) (D := regY.1) V') := hF (C := FG) (D := regY) _ hV
  let lF := compositeBack (C := regX.1) (D := F.1) (T := F.1)
    (eX.compositionFst (Canon.CentralAlgebraComposition.leftUnit (alg F.1)))
  let rF := compositeBack (C := F.1) (D := regY.1) (T := F.1)
    (eY.compositionSnd (Canon.CentralAlgebraComposition.rightUnit (alg F.1)))
  let lG := compositeBack (C := regY.1) (D := G.1) (T := G.1)
    (eY.compositionFst (Canon.CentralAlgebraComposition.leftUnit (alg G.1)))
  let rG := compositeBack (C := G.1) (D := regX.1) (T := G.1)
    (eX.compositionSnd (Canon.CentralAlgebraComposition.rightUnit (alg G.1)))
  let cT' := compositeBack γT'
  let cR' := compositeBack γR'
  rw [← algComposition_compositeBack γT'] at hT
  rw [← algComposition_compositeBack γR'] at hR
  have pU := hcompBack (cC := lF) (cD := cT) (algComposition_compositeBack _) rfl
    (eX.horizontalSourceFst nU)
  have pV := hcompBack (cC := cT') (cD := rF) (algComposition_compositeBack _)
    (algComposition_compositeBack _) (eY.horizontalTargetSnd nV)
  have qU := hcompBack (cC := rG) (cD := cR') (algComposition_compositeBack _)
    (algComposition_compositeBack _) (eX.horizontalSourceSnd mU)
  have qV := hcompBack (cC := cR) (cD := lG) rfl (algComposition_compositeBack _)
    (eY.horizontalTargetFst mV)
  have hC' := nonempty_centeredComposite_centeredBack hC
  have hD' := nonempty_centeredComposite_centeredBack hD
  simp only [centeredBack_identityBimodule] at pU pV qU qV hC' hD'
  refine ⟨{
    GF := GF
    compGF := cP
    FG := FG
    compFG := cQ
    unit := ⟨_, hU2⟩
    counit := ⟨_, hV2⟩
    left_zigzag := ?_
    right_zigzag := ?_ }⟩
  · exact ⟨⟨T, hT₁⟩, cT, cT', lF, rF,
      ⟨_, S.two_hcomposite pU hU2 (S.two_regular F.2)⟩,
      ⟨_, S.two_hcomposite pV (S.two_regular F.2) hV2⟩, ⟨_, S.two_regular F.2⟩,
      isAssociatedComposite_of_areAssociated _ _ _ _ hT,
      isLeftUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      isRightUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      ⟨pU⟩, ⟨pV⟩, hC', ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular F.2),
        S.three_id (S.two_regular F.2)⟩⟩
  · exact ⟨⟨R, hR₁⟩, cR', cR, rG, lG,
      ⟨_, S.two_hcomposite qU (S.two_regular G.2) hU2⟩,
      ⟨_, S.two_hcomposite qV hV2 (S.two_regular G.2)⟩, ⟨_, S.two_regular G.2⟩,
      isAssociatedComposite_of_areAssociated _ _ _ _ hR,
      isRightUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      isLeftUnitComposite_of_algComposition _ (algComposition_compositeBack _),
      ⟨qU⟩, ⟨qV⟩, hD', ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular G.2),
        S.three_id (S.two_regular G.2)⟩⟩

end BraidedDualizability
