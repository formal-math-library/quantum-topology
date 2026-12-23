/-
The closed-up 3-manifold of a vertical composite of bordisms.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.Bordism.TwoVGlueAssoc
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Stack

/-!
# Closed-up 3-manifolds of vertical composites

Let `x` and `y` be representatives from `f` to `g` and from `g` to `h`, and let `Z` be a vertical
gluing of their bordisms whose sides are glued by `stackLeft`, `stackRight`.  The
closed-up 3-manifold of `x` is a gluing of a manifold `Rx` and the reversed bounding manifold of
`g`, that of `y` is one of the bounding manifold of `g` and a manifold `Ry`, and `Rx` and `Ry`
glued along the closed-up surface of `g` are a closed-up 3-manifold of `Z`, in which the
cylinders over the bounding surfaces of the ends are stacked.

## Main results

* `BordismB.CSig.IsStackedPiece`: a piece lies in two manifolds at the same points.
* `BordismB.CSig.exists_stacked_of_isVGluing`: the closed-up 3-manifold of a given gluing.
-/

open scoped Manifold ContDiff
open Set Function BordismPresentation

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open TwoBordism (stackLeft stackRight isGluing_stack isVerticalGluing_stack)

/-- The points `a p` of `U` and `b p` of `V` are, for every `p`, the images of one point of `R`
under `n` and `r`: the piece lies in the common part `R` of `U` and `V`. -/
def IsStackedPiece {P R U V : Type*} (n : R → U) (r : R → V) (a : P → U) (b : P → V) : Prop :=
  ∀ p, ∃ q, n q = a p ∧ r q = b p

variable {A B : Obj} {f g h : Hom A B}

/-- **The closed-up 3-manifold of a vertical composite, for a given gluing.** -/
theorem exists_stacked_of_isVGluing (x : TwoHom f g) (y : TwoHom g h)
    {Z : TwoBordism f.bordism h.bordism} {j₁ : x.bordism.carrier → Z.carrier}
    {j₂ : y.bordism.carrier → Z.carrier}
    (hZ : TwoBordism.IsVerticalGluing x.bordism y.bordism Z j₁ j₂)
    (gZ : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft
      stackRight x.bordism.forget y.bordism.forget
      Z.forget j₁ j₂) :
    ∃ (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
      (iS : f.bounding.carrier → C.carrier)
      (iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier)
      (iX : Z.carrier → C.carrier)
      (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier)
      (iT : h.bounding.carrier → C.carrier)
      (Rx : TwoBordism (emptyBordism (empty 1) (empty 1)) g.closed)
      (Ry : TwoBordism g.closed (emptyBordism (empty 1) (empty 1)))
      (nx : Rx.carrier → x.closed.carrier) (ny : Ry.carrier → y.closed.carrier)
      (rx : Rx.carrier → C.carrier) (ry : Ry.carrier → C.carrier),
      IsClosedUpBordism Z C iS iIn iX iOut iT ∧
      TwoBordism.IsVerticalGluing Rx (timeReverse g.bounding) x.closed nx x.inclTarget ∧
      TwoBordism.IsVerticalGluing g.bounding Ry y.closed y.inclSource ny ∧
      TwoBordism.IsVerticalGluing Rx Ry C rx ry ∧
      IsStackedPiece nx rx x.inclSource iS ∧
      IsStackedPiece nx rx x.inclBordism (iX ∘ j₁) ∧
      IsStackedPiece nx rx x.inclIn (iIn ∘ Prod.map stackLeft id) ∧
      IsStackedPiece nx rx x.inclOut (iOut ∘ Prod.map stackLeft id) ∧
      IsStackedPiece ny ry y.inclTarget iT ∧
      IsStackedPiece ny ry y.inclBordism (iX ∘ j₂) ∧
      IsStackedPiece ny ry y.inclIn (iIn ∘ Prod.map stackRight id) ∧
      IsStackedPiece ny ry y.inclOut (iOut ∘ Prod.map stackRight id) := by
  have hem : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  -- the witnesses of the closed-up manifolds of `x` and of `y`
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, p₁, p₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hcI, hcS, hdI, hdS⟩, hR, hn, eS, eI, eX, eO⟩ := x.isClosedUp
  obtain ⟨H, H', P', Q', R', a₁', a₂', b₁', b₂', c', d', p₁', p₂', k₁', k₂', l₁', l₂', n', hP',
    hQ', ⟨hcI', hcS', hdI', hdS'⟩, hR', hn', eS', eI', eX', eO'⟩ := y.isClosedUp
  -- one bordism between the two copies of the bounding surface and the surface of `g`
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hP.2.1.exists_collarDiffeo hP'.1 (CollarDiffeo.refl A.bounding)
    (CollarDiffeo.refl g.bordism)
  have hψd : ∀ q, d q = c' (ψ q) := by
    intro q
    rcases hP.2.1.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hψ₁]
      exact (congrFun hdI w).trans (congrFun hcI' w).symm
    · rw [hψ₂]
      exact (congrFun hdS w).trans (congrFun hcS' w).symm
  let P₀ : TwoBordism G H :=
    P.relabelTarget ψ.toDiffeomorph ψ.preserves ψ.inCollar ψ.outCollar
  have hP₀ : TwoBordism.IsHorizontalGluing (TwoBordism.cylinder A.bounding) x.bordism P₀
      a₁ a₂ a₁' a₂' p₁ p₂ := by
    obtain ⟨hA, hB, hs, hi, ho, hsrc, ε, hε, htgt⟩ := hP
    refine ⟨hA, hP'.1, hs, hi, ho, hsrc, ε, hε, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩
    · show _ = P.targetCollar (t, ψ.toDiffeomorph.symm (a₁' p))
      rw [show a₁' p = ψ.toDiffeomorph (b₁ p) from (hψ₁ p).symm, Diffeomorph.symm_apply_apply]
      exact (htgt t ht).1 p
    · show _ = P.targetCollar (t, ψ.toDiffeomorph.symm (a₂' p))
      rw [show a₂' p = ψ.toDiffeomorph (b₂ p) from (hψ₂ p).symm, Diffeomorph.symm_apply_apply]
      exact (htgt t ht).2 p
  have hQ₀ : TwoBordism.IsHorizontalGluing P₀ (TwoBordism.cylinder B.bounding.reverse) Q
      c f.inclOut c' g.inclOut k₁ k₂ := by
    obtain ⟨hA, hB, hs, hi, ho, hsrc, ε, hε, htgt⟩ := hQ
    refine ⟨hA, hQ'.1, hs, hi, ho, hsrc, ε, hε, fun t ht => ⟨fun q => ?_, (htgt t ht).2⟩⟩
    show k₁ (P.targetCollar (t, ψ.toDiffeomorph.symm q)) = _
    rw [(htgt t ht).1, hψd]
    exact congrArg (fun w => Q.targetCollar (t, c' w)) (ψ.toDiffeomorph.apply_symm_apply q)
  -- the stacked rows
  obtain ⟨Pz, zP₁, zP₂, hPz, gPz⟩ :=
    TwoBordism.exists_isVerticalGluing_isVGluing (isGluing_stack (empty 1))
      (isGluing_stack B.manifold) P₀ P'
  obtain ⟨e, e', he₁, he₂, he₁', he₂', hHP⟩ :=
    (isVerticalGluing_stack A.bounding).1.exists_isHorizontalGluing hP₀ hP' hZ hPz
      (isVerticalGluing_stack A.bounding).2 gZ gPz
  obtain ⟨Qz, zQ₁, zQ₂, hQz, gQz⟩ :=
    TwoBordism.exists_isVerticalGluing_isVGluing (isGluing_stack (empty 1))
      (isGluing_stack (empty 1)) Q Q'
  obtain ⟨u, u', hu₁, hu₂, hu₁', hu₂', hHQ⟩ :=
    hPz.exists_isHorizontalGluing hQ₀ hQ' (isVerticalGluing_stack B.bounding.reverse).1 hQz gPz
      (isVerticalGluing_stack B.bounding.reverse).2 gQz
  -- the bounding manifold of the source under the stacked rows
  obtain ⟨Rz, r₁, r₂, hRz⟩ := TwoBordism.exists_isVerticalGluing R Q'
  obtain ⟨dR, hdR₁, hdR₂, hRz'⟩ := hR.exists_assoc hQz hRz
    (hR.isVGluing_of_isEmpty stackLeft stackRight)
    (hQz.isVGluing_of_isEmpty stackLeft stackRight) (hRz.isVGluing_of_isEmpty stackLeft stackRight)
  -- the closed manifolds
  obtain ⟨C, nz, iT, hC⟩ := TwoBordism.exists_isVerticalGluing Rz (timeReverse h.bounding)
  obtain ⟨Ry, m₁, m₂, hRy⟩ := TwoBordism.exists_isVerticalGluing Q' (timeReverse h.bounding)
  obtain ⟨dC, hdC₁, hdC₂, hCxy⟩ := hRz.exists_assoc hRy hC
    (hRz.isVGluing_of_isEmpty stackLeft stackRight)
    (hRy.isVGluing_of_isEmpty stackLeft stackRight) (hC.isVGluing_of_isEmpty stackLeft stackRight)
  have hx : TwoBordism.IsVerticalGluing R (timeReverse g.bounding) x.closed n x.inclTarget :=
    ⟨hn, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      id, id, 1, one_pos, fun _ _ z => isEmptyElim z, fun _ _ z => isEmptyElim z⟩
  have hy : TwoBordism.IsVerticalGluing R' (timeReverse h.bounding) y.closed n' y.inclTarget :=
    ⟨hn', ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      id, id, 1, one_pos, fun _ _ z => isEmptyElim z, fun _ _ z => isEmptyElim z⟩
  obtain ⟨dy, hdy₁, hdy₂, hgy⟩ := hR'.exists_assoc hRy hy
    (hR'.isVGluing_of_isEmpty stackLeft stackRight)
    (hRy.isVGluing_of_isEmpty stackLeft stackRight) (hy.isVGluing_of_isEmpty stackLeft stackRight)
  refine ⟨C, nz ∘ r₁ ∘ l₁, nz ∘ dR ∘ u ∘ e, nz ∘ dR ∘ u ∘ e', nz ∘ dR ∘ u', iT, R, Ry, n, dy,
    nz ∘ r₁, dC,
    ⟨G, H', Pz, Qz, Rz, a₁, a₂, b₁', b₂', c, d', e, e', u, u', r₁ ∘ l₁, dR, nz, hHP, hHQ,
      ⟨hcI, hcS, hdI', hdS'⟩, hRz', hC.1, rfl, rfl, rfl, rfl⟩,
    hx, eS' ▸ hgy, hCxy, fun p => ⟨l₁ p, (congrFun eS p).symm, rfl⟩,
    fun p => ⟨l₂ (k₁ (p₂ p)), (congrFun eX p).symm, ?_⟩,
    fun p => ⟨l₂ (k₁ (p₁ p)), (congrFun eI p).symm, ?_⟩,
    fun p => ⟨l₂ (k₂ p), (congrFun eO p).symm, ?_⟩,
    fun p => ⟨m₂ p, hdy₂ p, hdC₂ p⟩,
    fun p => ⟨m₁ (k₁' (p₂' p)), (hdy₁ _).trans (congrFun eX' p).symm, ?_⟩,
    fun p => ⟨m₁ (k₁' (p₁' p)), (hdy₁ _).trans (congrFun eI' p).symm, ?_⟩,
    fun p => ⟨m₁ (k₂' p), (hdy₁ _).trans (congrFun eO' p).symm, ?_⟩⟩
  · exact (congrArg nz ((congrArg dR ((congrArg u (he₁' p)).trans (hu₁ _))).trans (hdR₁ _))).symm
  · exact (congrArg nz ((congrArg dR ((congrArg u (he₁ p)).trans (hu₁ _))).trans (hdR₁ _))).symm
  · exact (congrArg nz ((congrArg dR (hu₁' p)).trans (hdR₁ _))).symm
  · exact (hdC₁ _).trans
      (congrArg nz ((congrArg dR ((congrArg u (he₂' p)).trans (hu₂ _))).trans (hdR₂ _))).symm
  · exact (hdC₁ _).trans
      (congrArg nz ((congrArg dR ((congrArg u (he₂ p)).trans (hu₂ _))).trans (hdR₂ _))).symm
  · exact (hdC₁ _).trans (congrArg nz ((congrArg dR (hu₂' p)).trans (hdR₂ _))).symm

end BordismB.CSig

end
