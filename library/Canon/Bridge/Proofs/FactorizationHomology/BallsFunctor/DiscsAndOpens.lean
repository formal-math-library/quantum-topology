import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.DiscEmbedding
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.LittleDiscs
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Opens
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens

/-!
# Discs and open subsets as families of pieces

For a framed submanifold `M` of `E` and an injective linear map `L` of `E` into some `ℝ^r × ℝ^n`,
a tuple of discs goes to a family of balls and a tuple of open subsets to the family of their
framed manifolds.  This is a strict simplicial functor that extends the one on little discs.

## Main definitions and results

* `Canon.DiscsInOpens.pieceHom`: the morphisms of families.
* `Canon.DiscsAndOpens.toFrFam`, `Canon.DiscsAndOpens.toFrOp` and `toFrOp_comp_proj`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
open FactorizationHomology (FrFam Piece Emb1)

noncomputable section

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

namespace DiscsInOpens

variable {X Y : SegalGamma} {U V : OpenTuple M.carrier} {l : ℕ}

/-- The disc with a given target at a parameter, as a framed disc in the open subset. -/
def framedDisc (d : DiscsInOpens M X U l) {i : Fin X.card} {j : Fin U.index.card}
    (h : d.map.toFun i = some j) (s : TopologicalSimplex l) : FramedDisc M (U.member j) :=
  d.toContinuous.framedDisc i j h s

/-- The discs at a parameter as a morphism of families. -/
def pieceHom (d : DiscsInOpens M X U l) (s : TopologicalSimplex l) :
    SegalGamma.balls n X ⟶ U.pieces L hL :=
  d.toContinuous.homAt L hL s

theorem pieceHom_of_none (d : DiscsInOpens M X U l) (s : TopologicalSimplex l) {i : Fin X.card}
    (h : d.map.toFun i = none) : (d.pieceHom L hL s).1 i = Sum.inl PUnit.unit :=
  d.toContinuous.homAt_eq_inl L hL i s h

theorem pieceHom_of_some (d : DiscsInOpens M X U l) (s : TopologicalSimplex l) {i : Fin X.card}
    {j : Fin U.index.card} (h : d.map.toFun i = some j) :
    (d.pieceHom L hL s).1 i = Sum.inr ⟨j, (d.framedDisc h s).toEmb1 L hL⟩ :=
  d.toContinuous.homAt_eq_inr L hL i s j h

/-- Composition with affine maps of balls. -/
theorem pieceHom_precomp (d : DiscsInOpens M Y U l) (f : RectilinearFamily n X Y l)
    (s : TopologicalSimplex l) :
    (d.precomp f).pieceHom L hL s = f.toBalls s ≫ d.pieceHom L hL s := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [FrFam.comp_val]
  change ((d.precomp f).pieceHom L hL s).1 i =
    FrFam.Slot.comp (d.pieceHom L hL s).1 ((f.toBalls s).1 i)
  rcases hi : f.map.toFun i with - | j
  · rw [f.toBalls_of_none s hi, FrFam.Slot.comp_inl]
    refine pieceHom_of_none L hL _ s ?_
    show (f.map.toFun i).bind d.map.toFun = none
    rw [hi]
    rfl
  have hm : (d.precomp f).map.toFun i = d.map.toFun j := by
    show (f.map.toFun i).bind d.map.toFun = _
    rw [hi]
    rfl
  rcases hj : d.map.toFun j with - | c
  · rw [f.toBalls_of_some s hi]
    exact ((d.precomp f).pieceHom_of_none L hL s (hm.trans hj)).trans (FrFam.Slot.comp_inr_inl
      (Y := SegalGamma.balls n Y) (Z := U.pieces L hL) _ j _
      (d.pieceHom_of_none L hL s hj)).symm
  · rw [f.toBalls_of_some s hi]
    refine ((d.precomp f).pieceHom_of_some L hL s (hm.trans hj)).trans (Eq.trans ?_
      (FrFam.Slot.comp_inr_inr (Y := SegalGamma.balls n Y) (Z := U.pieces L hL) _ j _
        (d.pieceHom_of_some L hL s hj)).symm)
    refine congrArg (fun e ↦ (Sum.inr ⟨c, e⟩ :
      FrFam.Slot (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n)
        (U.pieces L hL))) (FramedDisc.toEmb1_comp_ballAffine _ L hL _ _ ?_ ?_).symm
    · intro x
      refine Subtype.ext ?_
      simp only [framedDisc, toContinuous, ContinuousDiscs.framedDisc, ContinuousDisc.ofFamily,
        ContinuousMap.coe_mk, precomp, hi, Option.get_some, FramedEmbeddingFamily.precomp]
      rfl
    · intro x t
      simp only [framedDisc, toContinuous, ContinuousDiscs.framedDisc, ContinuousDisc.ofFamily,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, precomp, hi, Option.get_some,
        FramedEmbeddingFamily.precomp]
      rfl

/-- Composition with inclusions of open subsets. -/
theorem pieceHom_postcomp (d : DiscsInOpens M X U l) (φ : U ⟶ V) (s : TopologicalSimplex l) :
    (d.postcomp φ).pieceHom L hL s = d.pieceHom L hL s ≫ OpenTuple.pieceHom L hL φ := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [FrFam.comp_val]
  change ((d.postcomp φ).pieceHom L hL s).1 i =
    FrFam.Slot.comp (OpenTuple.pieceSlot L hL φ) ((d.pieceHom L hL s).1 i)
  rcases hi : d.map.toFun i with - | j
  · rw [d.pieceHom_of_none L hL s hi]
    refine pieceHom_of_none L hL _ s ?_
    show (d.map.toFun i).bind φ.1.toFun = none
    rw [hi]
    rfl
  have hm : (d.postcomp φ).map.toFun i = φ.1.toFun j := by
    show (d.map.toFun i).bind φ.1.toFun = _
    rw [hi]
    rfl
  rcases hj : φ.1.toFun j with - | c
  · rw [d.pieceHom_of_some L hL s hi]
    exact ((d.postcomp φ).pieceHom_of_none L hL s (hm.trans hj)).trans (FrFam.Slot.comp_inr_inl
      (Y := U.pieces L hL) (Z := V.pieces L hL) _ j _
      (OpenTuple.pieceSlot_of_none L hL φ hj)).symm
  · rw [d.pieceHom_of_some L hL s hi]
    refine ((d.postcomp φ).pieceHom_of_some L hL s (hm.trans hj)).trans (Eq.trans ?_
      (FrFam.Slot.comp_inr_inr (Y := U.pieces L hL) (Z := V.pieces L hL) _ j _
        (OpenTuple.pieceSlot_of_some L hL φ hj)).symm)
    exact congrArg (fun e ↦ (Sum.inr ⟨c, e⟩ :
      FrFam.Slot (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n)
        (V.pieces L hL)))
      (FramedDisc.openPieceIncl_comp_toEmb1 (d.framedDisc hi s) L hL (φ.2.1 j c hj)
        ((d.postcomp φ).framedDisc (hm.trans hj) s) (fun _ ↦ rfl) fun _ ↦ rfl).symm

end DiscsInOpens

namespace DiscsAndOpens

/-- The pieces of an object of discs and open subsets. -/
def piece (z : SegalGamma ⊕ OpenTuple M.carrier) : Fin (index z).card → Piece n :=
  match z with
  | .inl _ => fun _ ↦ Sum.inr (FactorizationHomology.FramedManifold.ball n)
  | .inr U => fun j ↦ Sum.inr (M.openPiece L hL (U.member j))

/-- The morphism of families at a parameter of a simplex of maps. -/
def pieceHom {x y : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ} (f : DiscsAndOpensHom M x y l)
    (s : TopologicalSimplex l) :
    FrFam.of.{0} (piece L hL x) ⟶ FrFam.of.{0} (piece L hL y) :=
  match x, y, f with
  | _, _, .discs f => f.toBalls s
  | _, _, .embedding d => d.pieceHom L hL s
  | _, _, .opens φ => OpenTuple.pieceHom L hL φ

theorem continuous_pieceHom {x y : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ}
    (f : DiscsAndOpensHom M x y l) : Continuous (pieceHom L hL f) := by
  cases f with
  | discs f => exact f.continuous_toBalls
  | embedding d => exact d.toContinuous.continuous_homAt L hL
  | opens φ => exact continuous_const

theorem pieceHom_comap {x y : SegalGamma ⊕ OpenTuple M.carrier} {l l' : ℕ}
    (f : DiscsAndOpensHom M x y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (s : TopologicalSimplex l') : pieceHom L hL (f.comap u) s = pieceHom L hL f (u s) := by
  cases f <;> rfl

theorem pieceHom_id (x : SegalGamma ⊕ OpenTuple M.carrier) {l : ℕ} (s : TopologicalSimplex l) :
    pieceHom L hL (DiscsAndOpensHom.id M x l) s = 𝟙 (FrFam.of.{0} (piece L hL x)) := by
  rcases x with X | U
  · exact RectilinearFamily.toBalls_id X s
  · exact OpenTuple.pieceHom_id L hL U

theorem pieceHom_comp {x y z : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ}
    (f : DiscsAndOpensHom M x y l) (g : DiscsAndOpensHom M y z l) (s : TopologicalSimplex l) :
    pieceHom L hL (f.comp g) s = pieceHom L hL f s ≫ pieceHom L hL g s := by
  cases f with
  | discs f =>
    cases g with
    | discs g => exact f.toBalls_comp g s
    | embedding d => exact d.pieceHom_precomp L hL f s
  | embedding d =>
    cases g with
    | opens φ => exact d.pieceHom_postcomp L hL φ s
  | opens φ =>
    cases g with
    | opens ψ => exact OpenTuple.pieceHom_comp L hL φ ψ

theorem index_pieceHom {x y : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ}
    (f : DiscsAndOpensHom M x y l) (s : TopologicalSimplex l) :
    FrFam.Hom.index (pieceHom L hL f s) = (indexMap f).toFun := by
  cases f with
  | discs f => exact f.index_toBalls s
  | embedding d => exact d.toContinuous.index_homAt L hL s
  | opens φ => exact OpenTuple.index_pieceHom L hL φ

/-- The continuous family of morphisms of a simplex of maps. -/
def frFamMap {x y : DiscsAndOpens M} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{0}] y).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)),
      FrFam.of.{0} (piece L hL x.obj) ⟶ FrFam.of.{0} (piece L hL y.obj)) :=
  ⟨pieceHom L hL f, continuous_pieceHom L hL f⟩

variable (M) in
/-- Discs and open subsets as families of pieces, a strict simplicial functor. -/
def toFrFam : EnrichedFunctor SSet.{0} (DiscsAndOpens M) (FrFam.{0} n) :=
  FrFam.pointwiseFunctor (fun x : DiscsAndOpens M ↦ FrFam.of (piece L hL x.obj))
    (frFamMap L hL) (fun _ f t ↦ pieceHom_comap L hL f _ t)
    (fun x _ t ↦ pieceHom_id L hL x.obj t) (fun f g t ↦ pieceHom_comp L hL f g t)

variable (M) in
/-- Discs and open subsets in the operad of framed manifolds. -/
def toFrOp : nerve M ⟶ FactorizationHomology.FrOp.{0} n :=
  FactorizationHomology.FrOp.nerveMapOf (toFrFam M L hL)

theorem toFrOp_comp_proj :
    toFrOp M L hL ≫ FactorizationHomology.FrOp.proj n =
      (toGamma M).toNerve ≫ CategoryTheory.nerveMap InfinityCat.FinPtd.ofSegal.{0} :=
  FactorizationHomology.FrOp.nerveMapOf_comp_proj (toGamma M) (fun x ↦ piece L hL x.obj)
    (frFamMap L hL) (fun _ f t ↦ pieceHom_comap L hL f _ t)
    (fun x _ t ↦ pieceHom_id L hL x.obj t) (fun f g t ↦ pieceHom_comp L hL f g t)
    fun f t ↦ index_pieceHom L hL f t

end DiscsAndOpens

end Canon
