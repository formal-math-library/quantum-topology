/-
Connected-sum semisimple four-dimensional field theories are invariants of stable diffeomorphism.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryPieces
import Canon.Bordism.SurgerySemisimple
import Canon.Lemmas.Bordism.StableInvariance.BendIn
import Canon.Lemmas.Bordism.StableInvariance.SphereDisc

/-!
# Stable diffeomorphism invariance of connected-sum semisimple theories

* `BordismB.IsStabilisation.exists_puncture`: stabilisations descend to punctures.
* `BordismB.TQFT.map_eq_of_isSphereProductSum`: a semisimple theory separates two bordisms no
  better than it separates the punctures of their sums with `S² × S²`.
* `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_of_isConnectedSumSemisimple`: the invariance.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

variable {N : ClosedOrientedManifold 3}

/-- A stabilisation of a connected bordism is connected, and its puncture is a stabilisation of
the puncture. -/
theorem IsStabilisation.exists_puncture :
    ∀ {n : ℕ} {U V : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace U.carrier]
      {i : EuclideanSpace ℝ (Fin 4) → U.carrier}
      {P : BordismB (ClosedOrientedManifold.sphere 3) N},
      IsStabilisation n U V → U.IsPuncture i P →
        ConnectedSpace V.carrier ∧
          ∃ (k : EuclideanSpace ℝ (Fin 4) → V.carrier)
            (Q : BordismB (ClosedOrientedManifold.sphere 3) N),
            V.IsPuncture k Q ∧ IsStabilisation n P Q
  | 0, U, V, _, i, P, h, hP => by
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix (show U.Equiv V from h)
    exact ⟨φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous, φ ∘ i, P,
      hP.map φ hφ hout, Equiv.refl P⟩
  | n + 1, U, V, _, i, P, ⟨X, hX, hs⟩, hP => by
    obtain ⟨hXc, l, R, hR, hPR⟩ := IsStabilisation.exists_puncture hX hP
    have hVc := hs.connectedSpace
    obtain ⟨Φ, hΦs, hΦo, hΦr⟩ := Manifold.exists_sphereDiscBall
    obtain ⟨-, -, -, -, -, Q, c, -, -, -, hQ, -⟩ := hs.exists_surgeryPieces Φ hΦs hΦo hΦr
    obtain ⟨S, ψ, hψ, hi⟩ := hs
    exact ⟨hVc, c, Q, hQ, R, hPR, S, ψ, hψ, hi.puncture hR hQ⟩

namespace TQFT

variable {k : Type u} [Field k]

/-- If a semisimple theory has the same value on all punctures of `W # (S² × S²)` and of
`W' # (S² × S²)`, it has the same value on `W` and on `W'`. -/
theorem map_eq_of_isSphereProductSum (Z : TQFT 3 (ModuleCat.{u} k))
    (hZ : Z.IsConnectedSumSemisimple) {W W₁ W' W₁' : BordismB (ClosedOrientedManifold.empty 3) N}
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] (hs : IsSphereProductSum W W₁)
    (hs' : IsSphereProductSum W' W₁')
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
  refine LinearMap.eqOn_span ?_
    (hZ SphereCircle.manifold SphereCircle.prod T ι P ι' Φ SphereCircle.preserves_prod hT hP)
  rintro _ ⟨X, rfl⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eV)
    ((ε Z.toFunctor ≫ Z.map X).hom (1 : k))

/-- Stable diffeomorphism invariance for bordisms out of the empty manifold. -/
theorem map_eq_of_isStabilisation (Z : TQFT 3 (ModuleCat.{u} k))
    (hZ : Z.IsConnectedSumSemisimple) :
    ∀ {n : ℕ} {N : ClosedOrientedManifold 3}
      {W W' V V' : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace W.carrier]
      [ConnectedSpace W'.carrier],
      IsStabilisation n W V → IsStabilisation n W' V' → V.Equiv V' →
        Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ N) =
          Z.map (Hom.mk W' : 𝟙_ (ClosedOrientedManifold 3) ⟶ N)
  | 0, _, W, W', V, V', _, _, h, h', he =>
    congrArg Z.map (Quotient.sound ((Equiv.trans h he).trans (Equiv.symm h')) :
      (Hom.mk W : Hom _ _) = Hom.mk W')
  | n + 1, N, W, W', V, V', _, _, h, h', he => by
    obtain ⟨W₁, h₁, hV⟩ := h.succ_head
    obtain ⟨W₁', h₁', hV'⟩ := h'.succ_head
    refine map_eq_of_isSphereProductSum Z hZ h₁ h₁' fun i i' P P' hP hP' => ?_
    have := h₁.connectedSpace
    have := h₁'.connectedSpace
    obtain ⟨-, l, Q, hQ, hPQ⟩ := hV.exists_puncture hP
    obtain ⟨hVc', l', Q', hQ', hPQ'⟩ := hV'.exists_puncture hP'
    obtain ⟨φ, hφ, -, hout⟩ := exists_boundary_fix he
    have := hP.connectedSpace (by norm_num)
    have := hP'.connectedSpace (by norm_num)
    have : ConnectedSpace P.bendIn.carrier := inferInstanceAs (ConnectedSpace P.carrier)
    have : ConnectedSpace P'.bendIn.carrier := inferInstanceAs (ConnectedSpace P'.carrier)
    exact map_mk_eq_of_bendIn Z (map_eq_of_isStabilisation Z hZ hPQ.bendIn hPQ'.bendIn
      ((hQ.map φ hφ hout).equiv hQ').bendIn)

/-- A connected-sum semisimple theory has the same value on stably diffeomorphic connected
bordisms.

Route: the argument of Reutter, without the pairing of state spaces. Bending the source reduces
to bordisms out of the empty manifold (`BordismB.TQFT.map_mk_eq_of_bendIn`). The sum of `W` with
`S² × S²` is the result of a surgery on a null-homotopic circle: `W` is `D³ × S¹` followed by
some bordism, and `W # (S² × S²)` with a ball removed is `S² × D²` with a ball removed followed by
the same bordism (`BordismB.IsSphereProductSum.exists_surgeryPieces`). Semisimplicity then
expresses the value on `W` by that on the punctured sum
(`BordismB.TQFT.map_eq_of_isSphereProductSum`), and an induction on the number of summands, in
which sums descend to punctures (`BordismB.IsInteriorSum.puncture`) and punctures do not depend
on the ball (`BordismB.IsPuncture.equiv`), gives the theorem. -/
theorem map_eq_of_isStablyDiffeomorphic_of_isConnectedSumSemisimple {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsConnectedSumSemisimple)
    {A B : ClosedOrientedManifold 3} (W W' : BordismB A B) [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] (h : W.IsStablyDiffeomorphic W') :
    Z.map (Hom.mk W : A ⟶ B) = Z.map (Hom.mk W' : A ⟶ B) := by
  obtain ⟨n, V, V', hV, hV', he⟩ := h
  have : ConnectedSpace W.bendIn.carrier := inferInstanceAs (ConnectedSpace W.carrier)
  have : ConnectedSpace W'.bendIn.carrier := inferInstanceAs (ConnectedSpace W'.carrier)
  exact map_mk_eq_of_bendIn Z (map_eq_of_isStabilisation Z hZ hV.bendIn hV'.bendIn he.bendIn)

end TQFT

end BordismB
