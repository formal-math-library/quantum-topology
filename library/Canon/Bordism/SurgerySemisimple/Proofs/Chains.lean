/-
Surgery semisimple theories and successions of surgeries on circles.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryPieces
import Canon.Bordism.SurgerySemisimple.Proofs.Descent
import Canon.Lemmas.Bordism.StableInvariance.BendIn
import Canon.Lemmas.Bordism.StableInvariance.SphereDisc

/-!
# Surgeries on circles do not lose information

For a surgery semisimple theory the value on a bordism is a linear function of that on a puncture
of any surgery of it on a circle, the same function for all bordisms.  So connected bordisms with
equally many surgeries ending in equivalent ones have the same value.

## Main results

* `BordismB.TQFT.map_eq_of_isSurgeries`: the invariance.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB.TQFT

variable {k : Type u} [Field k] {N : ClosedOrientedManifold 3}

/-- A surgery semisimple theory with the same value on all punctures of surgeries of `W` and of
`W'` on circles has the same value on `W` and on `W'`. -/
theorem map_eq_of_isCircleSurgery (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSurgerySemisimple)
    {W W₁ W' W₁' : BordismB (ClosedOrientedManifold.empty 3) N} (hs :
        HandleCalculus.IsCircleSurgery W W₁)
    (hs' : HandleCalculus.IsCircleSurgery W' W₁')
    (H : ∀ i i' (V V' : BordismB (ClosedOrientedManifold.sphere 3) N),
      W₁.IsPuncture i V → W₁'.IsPuncture i' V' →
        Z.map (Hom.mk V : ClosedOrientedManifold.sphere 3 ⟶ N) =
          Z.map (Hom.mk V' : ClosedOrientedManifold.sphere 3 ⟶ N)) :
    Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) =
      Z.map (Hom.mk W' : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) := by
  obtain ⟨Φ, hΦs, hΦo, hΦr⟩ := Manifold.exists_sphereDiscBall
  obtain ⟨T, ι, P, ι', Wc, V, c, hT, hP, hTW, hV, hPV⟩ :=
    hs.exists_surgeryPieces Φ hΦs hΦo hΦr
  obtain ⟨T', η, P', η', Wc', V', c', hT', hP', hTW', hV', hPV'⟩ :=
    hs'.exists_surgeryPieces Φ hΦs hΦo hΦr
  have eT : Hom.mk T' = Hom.mk T := Quotient.sound
    (hT'.1.equiv hT.1 (hT'.2.1.trans hT.2.1.symm)
      (fun x : (ClosedOrientedManifold.empty 3).carrier => isEmptyElim x)
      fun y => (hT'.2.2 y).trans (hT.2.2 y).symm)
  have eP : Hom.mk P' = Hom.mk P := Quotient.sound
    (hP'.1.equiv hP.1 (hP'.2.2.2.1.trans hP.2.2.2.1.symm)
      (fun z => (hP'.2.2.2.2.1 z).trans (hP.2.2.2.2.1 z).symm)
      fun y => (hP'.2.2.2.2.2 y).trans (hP.2.2.2.2.2 y).symm)
  rw [eT] at hTW'
  rw [eP] at hPV'
  let t : 𝟙_ (ClosedOrientedManifold 3) ⟶ SphereCircle.manifold := Hom.mk T
  let p : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold := Hom.mk P
  let f : SphereCircle.manifold ⟶ N := Hom.mk Wc
  let f' : SphereCircle.manifold ⟶ N := Hom.mk Wc'
  have eW : (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) = t ≫ f := hTW.symm
  have eW' : (Hom.mk W' : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) = t ≫ f' := hTW'.symm
  have eV : Z.map (p ≫ f) = Z.map (p ≫ f') :=
    (congrArg Z.map hPV).trans ((H c c' V V' hV hV').trans (congrArg Z.map hPV').symm)
  rw [Z.toFunctor.map_comp, Z.toFunctor.map_comp] at eV
  rw [eW, eW', Z.toFunctor.map_comp, Z.toFunctor.map_comp]
  have := Z.isIso_ε
  rw [← cancel_epi (ε Z.toFunctor), ← Category.assoc, ← Category.assoc]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  obtain ⟨x, hx⟩ :=
    hZ SphereCircle.manifold SphereCircle.prod T ι P ι' Φ SphereCircle.preserves_prod hT hP
  refine (congrArg (Z.map f).hom hx.symm).trans (Eq.trans ?_ (congrArg (Z.map f').hom hx))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eV) x

/-- **Surgeries on circles do not lose information**: a surgery semisimple theory has the same
value on two connected bordisms out of the empty manifold which become equivalent after equally
many surgeries on circles. -/
theorem map_eq_of_isSurgeries (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSurgerySemisimple) :
    ∀ {r : ℕ} {N : ClosedOrientedManifold 3}
      {W W' V V' : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace W.carrier]
      [ConnectedSpace W'.carrier],
      HandleCalculus.IsSurgeries r W V → HandleCalculus.IsSurgeries r W' V' → V.Equiv V' →
        Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) =
          Z.map (Hom.mk W' : 𝟙_ (ClosedOrientedManifold 3) ⟶ N)
  | 0, _, W, W', V, V', _, _, h, h', he =>
    congrArg Z.map (Quotient.sound ((Equiv.trans h he).trans (Equiv.symm h')) :
      (Hom.mk W : Hom _ _) = Hom.mk W')
  | r + 1, N, W, W', V, V', _, _, ⟨W₁, h₁, hV⟩, ⟨W₁', h₁', hV'⟩, he => by
    refine map_eq_of_isCircleSurgery Z hZ h₁ h₁' fun i i' P P' hP hP' => ?_
    have := h₁.connectedSpace
    have := h₁'.connectedSpace
    obtain ⟨l, Q, hQ, hPQ⟩ := hV.exists_puncture hP
    obtain ⟨l', Q', hQ', hPQ'⟩ := hV'.exists_puncture hP'
    have := hV'.connectedSpace
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix he
    have := hP.connectedSpace (by norm_num)
    have := hP'.connectedSpace (by norm_num)
    have : ConnectedSpace P.bendIn.carrier := inferInstanceAs (ConnectedSpace P.carrier)
    have : ConnectedSpace P'.bendIn.carrier := inferInstanceAs (ConnectedSpace P'.carrier)
    exact map_mk_eq_of_bendIn Z (map_eq_of_isSurgeries Z hZ hPQ.bendIn hPQ'.bendIn
      ((hQ.map φ hφ hout).equiv hQ').bendIn)

end BordismB.TQFT
