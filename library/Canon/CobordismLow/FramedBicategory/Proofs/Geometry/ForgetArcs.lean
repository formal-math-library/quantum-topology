import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory
import Canon.Lemmas.CobordismLow.Arcs
import Canon.Other.Proofs.TQFT.Extended.GraphCell

/-!
# Oriented bordisms under arcs

A framed map preserves orientations, so a bijection of framed points is a sign-preserving
bijection of the signed points and a relabelling of framed bordisms one of the oriented bordisms.
The oriented bordism under the arcs over a bijection is marked with that bijection as its map of
ends, so it is isomorphic to the oriented arcs over the same bijection.

## Main definitions

* `CobordismLow.FramedPoints.Bijection.oriented e`: the sign-preserving bijection.

## Main results

* `CobordismLow.FramedBordism.Underlies.nonempty_iso_arcs`: the comparison with the oriented arcs.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A framed map preserves orientations. -/
theorem FramedSurface.IsFramedMap.isSignedMap {f : SurfaceSpace → SurfaceSpace}
    {S T : FramedSurface} (h : IsFramedMap f S T) :
    Canon.SignedSubmanifold.IsSignedMap f S.orientation T.orientation := by
  refine ⟨h.mapsTo, h.contDiffOn, ?_⟩
  rintro p v a ⟨hp, A, hA, rfl, rfl⟩
  refine ⟨h.mapsTo hp, A, hA, ?_, rfl⟩
  have he : fderivWithin ℝ f S.carrier p ∘ S.frame p = T.frame (f p) :=
    funext (h.fderivWithin_frame hp)
  rw [← he]
  exact Canon.map_frameComb (fderivWithin ℝ f S.carrier p).toLinearMap A (S.frame p)

/-- A map is signed if its product with the line is signed. -/
theorem isSignedMap_of_cylinder {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}
    {M : Canon.SignedSubmanifold ε d V} {N : Canon.SignedSubmanifold ε d V'} {f : V → V'}
    (h : Canon.SignedSubmanifold.IsSignedMap (Prod.map (id : ℝ → ℝ) f) M.cylinder N.cylinder) :
    Canon.SignedSubmanifold.IsSignedMap f M N := by
  have hmaps : MapsTo f M.carrier N.carrier := fun q hq ↦
    (h.1 (show ((0 : ℝ), q) ∈ M.cylinder.carrier from ⟨trivial, hq⟩)).2
  have hd : ContDiffOn ℝ ∞ f M.carrier :=
    contDiff_snd.comp_contDiffOn (h.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q (hq : q ∈ M.carrier) ↦ (⟨trivial, hq⟩ : ((0 : ℝ), q) ∈ M.cylinder.carrier))
  refine ⟨hmaps, hd, fun q v a hv ↦ ?_⟩
  have hq := (M.isTangentFrame hv).1
  have hf := ((hd q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hF : HasFDerivWithinAt (Prod.map (id : ℝ → ℝ) f)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderivWithin ℝ f M.carrier q))
      (univ ×ˢ M.carrier) ((0 : ℝ), q) :=
    (hasFDerivAt_id (0 : ℝ)).hasFDerivWithinAt.prodMap ((0 : ℝ), q)
      (hf.mono (Set.snd_image_prod_subset _ _))
  have he : fderivWithin ℝ (Prod.map (id : ℝ → ℝ) f) M.cylinder.carrier ((0 : ℝ), q) ∘
      Canon.cylinderFrame v = Canon.cylinderFrame (fderivWithin ℝ f M.carrier q ∘ v) := by
    funext i
    refine (Canon.HasFDerivWithinAt.fderivWithin_apply hF
      (((M.isTangentFrame hv).cylinder (0 : ℝ)).2.2 i)).trans ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Canon.cylinderFrame]
  have hc := h.2.2 _ _ _ (M.hasSign_cylinderFrame hv 0)
  rw [he] at hc
  refine (hasSign_cylinder_iff N).2 ⟨⟨hmaps hq, ?_, fun i ↦
    Canon.HasFDerivWithinAt.mapsTo_span_tangentConeAt hf hmaps ((M.isTangentFrame hv).2.2 i)⟩, hc⟩
  exact ((N.cylinder.isTangentFrame hc).2.1.comp Fin.succ (Fin.succ_injective _)).of_comp
    (LinearMap.inr ℝ ℝ V')

namespace FramedPoints.Bijection

variable {X Y : FramedPoints}

/-- A bijection of framed points is a signed map of the signed points. -/
theorem isSignedMap_toFun (e : X.Bijection Y) : Canon.SignedSubmanifold.IsSignedMap e.toFun
    X.orientedPoints.toSubmanifold Y.orientedPoints.toSubmanifold := by
  have h := e.isFramedMap.isSignedMap
  rw [X.orientation_sheet, Y.orientation_sheet] at h
  exact isSignedMap_of_cylinder (isSignedMap_of_cylinder h)

/-- The sign-preserving bijection of a bijection of framed points. -/
def oriented (e : X.Bijection Y) : X.orientedPoints.DiffeoRep Y.orientedPoints where
  toFun := e.toFun
  invFun := e.symm.toFun
  isSignedMap_toFun := e.isSignedMap_toFun
  isSignedMap_invFun := e.symm.isSignedMap_toFun
  left_inv _ hu := e.symm_toFun_toFun hu
  right_inv _ hv := e.toFun_symm_toFun hv

end FramedPoints.Bijection

namespace FramedBordism

variable {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M : FramedBordism X Y} {N : FramedBordism X' Y'}

/-- A relabelling of framed bordisms is one of the oriented bordisms. -/
theorem Relabelling.exists_oriented (r : Relabelling e e' M N) :
    ∃ φ : M.oriented.Relabelling N.oriented, φ.source = e.oriented ∧ φ.target = e'.oriented := by
  have h : ∀ {A A' B B' : FramedPoints} {K : FramedBordism A B} {L : FramedBordism A' B'}
      {p : ℝ × Ambient → Ambient}, IsFramedMap (overPlane fun q ↦ p q.2) K.toSurface L.toSurface →
      Canon.SignedSubmanifold.IsSignedMap (fun q ↦ (q.1, p q)) K.oriented.toSubmanifold
        L.oriented.toSubmanifold := fun {A A' B B' K L p} hK ↦ by
    refine isSignedMap_of_cylinder ?_
    rw [K.cylinder_oriented, L.cylinder_oriented]
    exact hK.isSignedMap
  have mem : ∀ {A B : FramedPoints} {K : FramedBordism A B} {q : ℝ × Ambient},
      q ∈ K.oriented.toSubmanifold.carrier → (((0 : ℝ), q) : SurfaceSpace) ∈ K.toSurface.carrier :=
    fun hq ↦ hq
  obtain ⟨δ, hδ, hc⟩ := r.exists_collar
  exact ⟨⟨((fun q ↦ (q.1, r.pos q), fun q ↦ (q.1, r.posInv q)), e.oriented, e'.oriented),
    h r.isFramedMap, h r.isFramedMap_inv, fun q hq ↦ congrArg Prod.snd (r.left_inv (mem hq)),
    fun q hq ↦ congrArg Prod.snd (r.right_inv (mem hq)), fun _ _ ↦ rfl, r.length_eq, δ, hδ,
    fun q hq ↦ ⟨fun hl ↦ Prod.ext rfl ((hc _ (mem hq)).1 hl),
      fun hl ↦ Prod.ext rfl ((hc _ (mem hq)).2 hl)⟩⟩, rfl, rfl⟩

/-- The oriented bordism of a cylinder is the cylinder on the signed points. -/
theorem oriented_cylinder (X : FramedPoints) (L : ℝ) (hL : 0 ≤ L) :
    (cylinder X L hL).oriented = Canon.MooreBordism.idOfLength X.orientedPoints L hL :=
  (((Underlies.id X.orientation_sheet.symm).withLength hL hL).eq).symm

/-- The oriented bordism under the arcs over a bijection is isomorphic to the oriented arcs over
the same bijection. -/
theorem Underlies.nonempty_iso_arcs {A' B' : Canon.BordismPoints ℤˣ} {f : X.Bijection X'}
    {A : A' ⟶ B'} (hA : Underlies (arcs f) A) (g : A'.DiffeoRep B')
    (hg : EqOn g.toFun f.toFun X.carrier) :
    Nonempty (A ≅ Canon.MooreBordism.arcs g) := by
  obtain rfl := X.eq_orientedPoints hA.source
  obtain rfl := X'.eq_orientedPoints hA.target
  obtain rfl := hA.eq
  obtain ⟨φ, hs, ht⟩ := (Relabelling.arcs f).exists_oriented
  have hM := congrArg Canon.MooreBordism.toSubmanifold
    (oriented_cylinder X (1 : ℝ) zero_le_one)
  let μ : Canon.MooreBordism.Marking (arcs f).oriented :=
    { toRelabelling := φ.reshape
        (M₁ := Canon.MooreBordism.idOfLength X.orientedPoints (arcs f).oriented.length
          (arcs f).oriented.length_nonneg) (N₁ := (arcs f).oriented)
        hM.symm rfl rfl (le_of_eq φ.length_eq)
      source_eq := fun u hu ↦ by
        change φ.source.toFun u = u
        rw [hs]
        exact FramedPoints.Bijection.toFun_refl u }
  let := Canon.MooreBordism.markingArcs g
  refine ⟨Canon.TwoCell.graphIso (K := ((arcs f).oriented : X.orientedPoints ⟶ X'.orientedPoints))
    (K' := Canon.MooreBordism.arcs g) fun u hu ↦ ?_⟩
  change φ.target.toFun u = g.toFun u
  rw [ht]
  exact (hg hu).symm

end FramedBordism

end CobordismLow
