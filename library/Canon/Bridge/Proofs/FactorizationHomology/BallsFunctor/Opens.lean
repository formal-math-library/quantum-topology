import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.OpenPiece
import Canon.FactorizationHomology.FramedOperad

/-!
# Tuples of open subsets as families of pieces

For an injective linear map `L` of `E` into some `ℝ^r × ℝ^n`, a tuple of open subsets of a framed
submanifold of `E` goes to the family of their framed manifolds and a map of tuples to the
inclusions.

## Main definitions

* `Canon.OpenTuple.pieceHom`, with `index_pieceHom`; `Canon.OpenTuple.piecesFunctor`.
-/

universe w

open CategoryTheory
open FactorizationHomology (FrFam Piece Emb1)

noncomputable section

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

namespace OpenTuple

variable {U V W : OpenTuple M.carrier}

/-- The family of the framed manifolds of the members of a tuple of open subsets, in any
universe. -/
abbrev piecesFamily (U : OpenTuple M.carrier) : FrFam.{w} n :=
  FrFam.of fun j : Fin U.index.card ↦ (Sum.inr (M.openPiece L hL (U.member j)) : Piece n)

/-- The slot of a member under a map of tuples. -/
def pieceSlot (φ : U ⟶ V) (i : Fin U.index.card) :
    FrFam.Slot ((piecesFamily.{w} L hL U).piece i) (piecesFamily.{w} L hL V) :=
  if h : φ.1.toFun i = none then Sum.inl PUnit.unit else
    Sum.inr ⟨(φ.1.toFun i).get (Option.isSome_iff_ne_none.2 h),
      M.openPieceIncl L hL (φ.2.1 i _ (Option.some_get _).symm)⟩

theorem pieceSlot_of_none (φ : U ⟶ V) {i : Fin U.index.card} (h : φ.1.toFun i = none) :
    pieceSlot.{w} L hL φ i = Sum.inl PUnit.unit :=
  dif_pos h

theorem pieceSlot_of_some (φ : U ⟶ V) {i : Fin U.index.card} {j : Fin V.index.card}
    (h : φ.1.toFun i = some j) :
    pieceSlot.{w} L hL φ i = Sum.inr ⟨j, M.openPieceIncl L hL (φ.2.1 i j h)⟩ := by
  rw [pieceSlot, dif_neg (by rw [h]; exact Option.some_ne_none _)]
  have key : ∀ k (hk : φ.1.toFun i = some k), k = j →
      (Sum.inr ⟨k, M.openPieceIncl L hL (φ.2.1 i k hk)⟩ :
        FrFam.Slot ((piecesFamily.{w} L hL U).piece i) (piecesFamily.{w} L hL V)) =
      Sum.inr ⟨j, M.openPieceIncl L hL (φ.2.1 i j h)⟩ := by
    rintro k hk rfl
    rfl
  exact key _ (Option.some_get _).symm (Option.get_of_eq_some _ h)

theorem index_pieceSlot (φ : U ⟶ V) (i : Fin U.index.card) :
    (pieceSlot.{w} L hL φ i).index = φ.1.toFun i := by
  rcases h : φ.1.toFun i with - | j
  · rw [pieceSlot_of_none.{w} L hL φ h]
    rfl
  · rw [pieceSlot_of_some.{w} L hL φ h]
    rfl

/-- The inclusions of a map of tuples as a morphism of families. -/
def pieceHom (φ : U ⟶ V) : piecesFamily.{w} L hL U ⟶ piecesFamily.{w} L hL V :=
  ⟨pieceSlot.{w} L hL φ, fun i i' j e e' hne h h' ↦ by
    have hi : φ.1.toFun i = some j := by rw [← index_pieceSlot.{w} L hL φ i, h]; rfl
    have hi' : φ.1.toFun i' = some j := by rw [← index_pieceSlot.{w} L hL φ i', h']; rfl
    rw [pieceSlot_of_some.{w} L hL φ hi] at h
    rw [pieceSlot_of_some.{w} L hL φ hi'] at h'
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := (M.openPieceHomeomorph L hL (U.member i)).surjective p
    obtain ⟨b, rfl⟩ := (M.openPieceHomeomorph L hL (U.member i')).surjective q
    have hab : (b : M.carrier) = a := Subtype.ext (hL
      (FactorizationHomology.toInf_injective r n (congrArg Subtype.val hq)))
    exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (φ.2.2 i i' j hne hi hi'))
      a.2 (hab ▸ b.2)⟩

theorem index_pieceHom (φ : U ⟶ V) :
    FrFam.Hom.index (pieceHom.{w} L hL φ) = φ.1.toFun :=
  funext (index_pieceSlot.{w} L hL φ)

theorem pieceHom_id (U : OpenTuple M.carrier) :
    pieceHom.{w} L hL (𝟙 U) = 𝟙 (piecesFamily.{w} L hL U) :=
  Subtype.ext (funext fun i ↦ (pieceSlot_of_some.{w} L hL (𝟙 U) (j := i) rfl).trans
    (congrArg (fun e ↦ (Sum.inr ⟨i, e⟩ :
        FrFam.Slot ((piecesFamily.{w} L hL U).piece i) (piecesFamily.{w} L hL U)))
      (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) rfl)))

theorem pieceHom_comp (φ : U ⟶ V) (ψ : V ⟶ W) :
    pieceHom.{w} L hL (φ ≫ ψ) = pieceHom.{w} L hL φ ≫ pieceHom.{w} L hL ψ := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [FrFam.comp_val]
  change pieceSlot.{w} L hL (φ ≫ ψ) i =
    FrFam.Slot.comp (pieceSlot.{w} L hL ψ) (pieceSlot.{w} L hL φ i)
  rcases hi : φ.1.toFun i with - | j
  · rw [pieceSlot_of_none.{w} L hL φ hi]
    refine pieceSlot_of_none.{w} L hL _ ?_
    show (φ.1.toFun i).bind ψ.1.toFun = none
    rw [hi]
    rfl
  have hc : (φ ≫ ψ).1.toFun i = ψ.1.toFun j := by
    show (φ.1.toFun i).bind ψ.1.toFun = _
    rw [hi]
    rfl
  rcases hj : ψ.1.toFun j with - | c
  · rw [pieceSlot_of_some.{w} L hL φ hi]
    exact (pieceSlot_of_none.{w} L hL _ (hc.trans hj)).trans (FrFam.Slot.comp_inr_inl
      (Y := piecesFamily.{w} L hL V) (Z := piecesFamily.{w} L hL W) _ j _
      (pieceSlot_of_none.{w} L hL ψ hj)).symm
  · rw [pieceSlot_of_some.{w} L hL φ hi]
    refine (pieceSlot_of_some.{w} L hL _ (hc.trans hj)).trans (Eq.trans ?_ (FrFam.Slot.comp_inr_inr
      (Y := piecesFamily.{w} L hL V) (Z := piecesFamily.{w} L hL W) _ j _
      (pieceSlot_of_some.{w} L hL ψ hj)).symm)
    exact congrArg (fun e ↦ (Sum.inr ⟨c, e⟩ :
        FrFam.Slot ((piecesFamily.{w} L hL U).piece i) (piecesFamily.{w} L hL W)))
      (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ (one_mul _).symm))

variable (M) in
/-- Tuples of open subsets as families of pieces, with the inclusions as morphisms. -/
def piecesFunctor : OpenTuple M.carrier ⥤ FrFam.{w} n where
  obj U := piecesFamily.{w} L hL U
  map φ := pieceHom.{w} L hL φ
  map_id U := pieceHom_id.{w} L hL U
  map_comp φ ψ := pieceHom_comp.{w} L hL φ ψ

end OpenTuple

end Canon
