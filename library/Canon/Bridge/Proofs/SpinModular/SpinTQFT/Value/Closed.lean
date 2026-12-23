/-
The values of closed spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Existence
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Naturality
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.PieceMatching
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Structure

/-!
# The spin theta of closed spin linked bordisms

A closed spin linked bordism has the product of the spin values of its connected pieces, each with
the link it carries in the colour `X` and the class of the spin structure on it, times the power
of `κ` of its weight.  There is exactly one such number, and equivalent bordisms have the same.

## Main definitions

* `Canon.SpinLinkedBordism.IsSpinThetaValue`

## Main results

* `Canon.SpinLinkedBordism.existsUnique_isSpinThetaValue`
* `Canon.SpinLinkedBordism.IsSpinThetaValue.of_isEquivalent`
-/

noncomputable section

open Set Function Module Polynomial
open scoped Manifold ContDiff

namespace Canon

open _root_.Canon.SpinModular (IsSpinRoot IsStructureClass IsTwistedClass IsSpinPairValue OffClass)

namespace SpinLinkedBordism

variable {S T : BordismB.ExtendedSpinSurface} {W : SpinLinkedBordism S T}

/-- The tangent spaces of a bordism have dimension three. -/
theorem finrank_collarModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
  simp

/-- The embedding of a piece keeps the orientations. -/
theorem preserves_piece (D : W.toLinkedBordism.ClosedPieces) (i : Fin D.n) :
    (_root_.Manifold.Orientation.ofOther (D.piece i).orientation).Preserves
      W.bordism.orientationB (D.map i) :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (D.isEmbedding i).2.2.2

/-- A piece carries exactly one class of the spin structure. -/
theorem existsUnique_pieceClass (D : W.toLinkedBordism.ClosedPieces) (i : Fin D.n) :
    ∃! s : OffClass (D.piece i).orientation (D.link i).image,
      IsStructureClass W.spin (D.map i) s :=
  SpinModular.existsUnique_isStructureClass (V := W.toLinkedBordism.linkFree) (preserves_piece D i)
    ((D.isEmbedding i).2.2.1.contMDiff.of_le (by simp)) finrank_collarModel
    (fun _ hx hm => hx (D.map_mem_image_iff.1 hm)) _

/-- The class of a piece has the value one on turns and is twisted on the link. -/
theorem pieceClass_properties (D : W.toLinkedBordism.ClosedPieces) (i : Fin D.n)
    {s : OffClass (D.piece i).orientation (D.link i).image}
    (hs : IsStructureClass W.spin (D.map i) s) :
    _root_.SpinModular.HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s :=
  ⟨hs.hasTurnValue (preserves_piece D i) ((D.isEmbedding i).2.2.1.contMDiff.of_le (by simp))
      finrank_collarModel fun x hx => show D.map i x ∈ W.toLinkedBordism.linkFree from
        fun hm => hx (D.map_mem_image_iff.1 hm),
    hs.isTwistedClass (preserves_piece D i) (D.isEmbedding i).2.2.1 (D.isEmbedding i).2.1
      finrank_collarModel (fun _ => D.map_mem_image_iff.not) fun x hx =>
        W.twisted _ (D.map_mem_image_iff.2 hx)⟩

/-- The number `z` is a value of the spin theta of level `2 r` on the closed spin linked
bordism `W`: the power of `κ` of the weight times spin values of its connected pieces with their
links in the colour `X` and with the classes of the spin structure. -/
def IsSpinThetaValue (r : ℕ) (a : ℂˣ)
    (W : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty) (z : ℂ) :
    Prop :=
  ∃ (D : W.toLinkedBordism.ClosedPieces) (v : Fin D.n → ℂ),
    (∀ i, ∃ s : OffClass (D.piece i).orientation (D.link i).image,
      IsStructureClass W.spin (D.map i) s ∧
      IsSpinPairValue r a (D.piece i).orientation (D.link i) (fun _ => X) (fun _ => 1) s (v i)) ∧
      z = LinkDiagram.bhmvKappa (2 * r) a ^ W.weight * ∏ i, v i

variable {r : ℕ} {a : ℂˣ}
  {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty}

/-- Every closed spin linked bordism has a value. -/
theorem exists_isSpinThetaValue (r : ℕ) (a : ℂˣ)
    (Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty) :
    ∃ z, Z.IsSpinThetaValue r a z := by
  obtain ⟨D⟩ := Z.toLinkedBordism.nonempty_closedPieces
  choose s hs using fun i => (existsUnique_pieceClass D i).exists
  choose v hv using fun i => SpinModular.exists_isSpinPairValue r a (D.link i) (fun _ => X)
    (pieceClass_properties D i (hs i)).1 (pieceClass_properties D i (hs i)).2
  exact ⟨_, D, v, fun i => ⟨s i, hs i, hv i⟩, rfl⟩

/-- A value is computed on any cover by pieces. -/
theorem IsSpinThetaValue.exists_values (ha : IsSpinRoot r a) {z : ℂ}
    (hz : Z.IsSpinThetaValue r a z) (E : Z.toLinkedBordism.ClosedPieces) :
    ∃ w : Fin E.n → ℂ,
      (∀ i, ∃ t : OffClass (E.piece i).orientation (E.link i).image,
        IsStructureClass Z.spin (E.map i) t ∧
        IsSpinPairValue r a (E.piece i).orientation (E.link i) (fun _ => X) (fun _ => 1) t (w i)) ∧
      z = LinkDiagram.bhmvKappa (2 * r) a ^ Z.weight * ∏ i, w i := by
  obtain ⟨D, v, hv, rfl⟩ := hz
  obtain ⟨e, he⟩ := D.exists_matching E
  refine ⟨fun i => v (e.symm i), fun i => ?_, by rw [e.symm.prod_comp]⟩
  obtain ⟨k, rfl⟩ := e.surjective i
  simp only [e.symm_apply_apply]
  obtain ⟨φ, hφ, hT, hK⟩ := he k
  obtain ⟨s, hs, hval⟩ := hv k
  obtain ⟨t, ht, -⟩ := existsUnique_pieceClass E (e k)
  refine ⟨t, ht, hval.of_diffeomorph ha hφ hK (pieceClass_properties E _ ht).1
    (pieceClass_properties E _ ht).2 fun γ γ' hγ => ?_⟩
  obtain ⟨C, hC⟩ := SpinModular.exists_carriedFrames (o' := Z.bordism.orientationB)
    (V := Z.toLinkedBordism.linkFree) (preserves_piece D k)
    ((D.isEmbedding k).2.2.1.contMDiff.of_le (by simp)) finrank_collarModel
    fun _ hx hm => hx (D.map_mem_image_iff.1 hm)
  rw [hs γ (C.comp γ) fun u => hC _, ht γ' (C.comp γ) fun u i j hij => ?_]
  refine (hC (γ u) i j hij).trans ((hT _).trans (congrArg _ ?_))
  exact congrArg (fun p : PositiveFrames _ 3 => p.1 j) (hγ u)

/-- **A closed spin linked bordism has exactly one value.** -/
theorem existsUnique_isSpinThetaValue (ha : IsSpinRoot r a)
    (Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty) :
    ∃! z, Z.IsSpinThetaValue r a z := by
  obtain ⟨z, D, v, hv, hz⟩ := exists_isSpinThetaValue r a Z
  refine ⟨z, ⟨D, v, hv, hz⟩, fun z' hz' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hz'.exists_values ha D
  subst hz
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨s, hs, hsv⟩ := hv i
  obtain ⟨t, ht, htw⟩ := hw i
  obtain rfl := (existsUnique_pieceClass D i).unique ht hs
  exact IsSpinPairValue.unique ha (e := fun _ => 1) (fun _ => SpinModular.hasParity_X) htw hsv

/-- A map that pulls back the spin structure, relative to any frames, moves the class of a piece. -/
theorem isStructureClass_comp {S' T' : BordismB.ExtendedSpinSurface} {Z : SpinLinkedBordism S T}
    {Z' : SpinLinkedBordism S' T'} {φ : Z.bordism.carrier → Z'.bordism.carrier}
    (hd : ContMDiff (collarModel 2) (collarModel 2) 1 φ)
    (hφ : Z.bordism.orientationB.Preserves Z'.bordism.orientationB φ)
    (hK : ∀ x ∈ Z.toLinkedBordism.linkFree, φ x ∈ Z'.toLinkedBordism.linkFree)
    {B : Set (_root_.Manifold.OrientedFrameBundle Z.toLinkedBordism.freeOrientation)}
    (hq : Z.spin.IsPullback (_root_.Manifold.opensMap φ hK) Z'.spin B)
    (D : Z.toLinkedBordism.ClosedPieces) (i : Fin D.n)
    {s : OffClass (D.piece i).orientation (D.link i).image}
    (hs : IsStructureClass Z.spin (D.map i) s) :
    IsStructureClass Z'.spin (φ ∘ D.map i) s := by
  intro γ δ' hδ'
  have hpres : Z.toLinkedBordism.freeOrientation.Preserves Z'.toLinkedBordism.freeOrientation
      (_root_.Manifold.opensMap φ hK) :=
    _root_.Manifold.Orientation.Preserves.opensMap hd hK fun x _ => hφ x
  obtain ⟨C, hC⟩ := SpinModular.exists_carriedFrames (o' := Z.bordism.orientationB)
    (V := Z.toLinkedBordism.linkFree) (preserves_piece D i)
    ((D.isEmbedding i).2.2.1.contMDiff.of_le (by simp)) finrank_collarModel
    fun _ hx hm => hx (D.map_mem_image_iff.1 hm)
  obtain ⟨k, -, hk⟩ := (_root_.Manifold.RigidSpinStructure.isPullback_iff hpres
    (_root_.Manifold.contMDiff_opensMap hd hK)).1 hq
  let P := _root_.Manifold.OrientedFrameBundle.push hpres
    (_root_.Manifold.contMDiff_opensMap hd hK)
  have hP : ∀ z, P (C (γ z)) = δ' z := fun z => by
    refine SpinModular.IsCarriedFrame.eq (f := φ ∘ D.map i) (e := (γ z).1) finrank_collarModel
      (fun j l hjl => ?_) (hδ' z)
    refine Eq.trans ?_ (tangentMap_comp_at _ (hd.mdifferentiable one_ne_zero _)
      ((D.isEmbedding i).2.2.1.mdifferentiable (by simp) _)).symm
    refine Eq.trans ?_ (congrArg (tangentMap (collarModel 2) (collarModel 2) φ)
      (hC (γ z) j l hjl))
    exact congrArg (fun b : _root_.Manifold.OrientedFrameBundle Z'.bordism.orientationB => b.1.2 j)
      (_root_.Manifold.OrientedFrameBundle.push_val_push_opensMap hd hK hφ (C (γ z)))
  rw [hs γ (C.comp γ) fun u => hC _]
  refine congrArg (fun u : ℤˣ => signEquiv (Additive.ofMul u)) ?_
  have e := congrArg (fun τ : PathTransport _ ℤˣ =>
    τ.toFun (FundamentalGroup.circleLoop (C.comp γ))) hk
  simp only [_root_.Manifold.RigidSpinStructure.transport_toFun, PathTransport.gauge_toFun] at e
  rw [e, mul_comm (k _)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  exact Z'.spin.transport.toFun_congr _ _ fun t => hP _

/-- **Equivalent bordisms have the same values.** -/
theorem IsSpinThetaValue.of_isEquivalent {z : ℂ} (hz : Z.IsSpinThetaValue r a z)
    {Z' : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty}
    (h : Z.IsEquivalent Z') : Z'.IsSpinThetaValue r a z := by
  obtain ⟨D, v, hv, rfl⟩ := hz
  obtain ⟨hw, φ, hK, hφ, -, -, hl, hq⟩ := h
  refine ⟨D.pushforward φ ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ) hl, v,
    fun i => ?_, hw ▸ rfl⟩
  obtain ⟨s, hs, hsv⟩ := hv i
  exact ⟨s, isStructureClass_comp (φ.contMDiff.of_le (by simp)) hφ hK hq D i hs, hsv⟩

end SpinLinkedBordism

end Canon

end
