import Canon.BraidRep.Homological.Bigelow.Statements
import Canon.Lemmas.Braid.Homological.Conf.PlatBall
import Canon.Lemmas.Braid.Homological.Conf.PlatTorus
import Canon.Lemmas.Braid.Homological.Conf.WordFormula

/-!
# Proof of Bigelow's homological formula for the Jones polynomial

The rescaling of chords carries the pairing with `S̃` to that with the segments between standard
punctures, whose class is an alternating sum of classes of rays, and the torus to that of the
lemniscates; the lifts of the half twists act on the functionals of the rays by the exchange rules.

## Main results

* `BraidRep.Homological.bigelow_jones_proved`: the theorem.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace Braid

noncomputable section

namespace Braid.PlatDisc

variable {n : ℕ} (D : PlatDisc n)

/-- The braid of a word is the class of the transported product of standard half twists. -/
theorem wordBraid_eq_mk (w : List (Fin (2 * n - 1) × Bool)) :
    D.wordBraid w = QuotientGroup.mk (D.transport
      (w.map fun x =>
        if x.2 then halfTwist (2 * n) x.1 else (halfTwist (2 * n) x.1)⁻¹).prod) := by
  induction w with
  | nil => simp [wordBraid]
  | cons x w ih =>
    rw [wordBraid, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul]
    rw [wordBraid] at ih
    rw [ih, QuotientGroup.mk_mul]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b <;> simp [generator]

/-- The images of the boundary points lie on the circle. -/
theorem norm_toStandardTuple (i : Fin n) : ‖Config.point D.toStandardTuple i‖ = 1 :=
  Complex.norm_chordMap_eq_one D.knots_spec.1 D.knots_spec.2.1 D.knots_spec.2.2.1 (D.norm_bdry i)

/-- The braid of a word acts, seen among the standard punctures, by the lift of the product of
the half twists. -/
theorem toStandardCover_braidAction (c : D.BaseLift) (w : List (Fin (2 * n - 1) × Bool))
    {F : C(LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)),
      LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)))}
    (hFp : ∀ x, LogCover.proj (F x) = Config.mapFun
      (w.map fun x => if x.2 then halfTwist (2 * n) x.1 else (halfTwist (2 * n) x.1)⁻¹).prod
        (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    (hF0 : F D.standardBase = D.standardBase) (y : D.Homology) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom
        ((D.braidAction c (D.wordBraid w)).val y) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ F) n).hom
        ((HomologicalComplex.homologyMap
          (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom y) := by
  have hcomm : ((D.toStandardCover c : C(_, _)).comp (D.lift c (D.transport
      (w.map fun x => if x.2 then halfTwist (2 * n) x.1 else (halfTwist (2 * n) x.1)⁻¹).prod) :
        C(D.Cover, D.Cover))) = F.comp (D.toStandardCover c : C(_, _)) :=
    ContinuousMap.ext fun x => D.toStandardCover_lift c _ F.continuous hFp hFd hF0 x
  have hact := congrArg (fun f => (HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom y)
    hcomm
  simp only [singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    at hact
  rw [D.wordBraid_eq_mk]
  exact hact

end Braid.PlatDisc

namespace BraidRep.Homological

open LaurentPolynomial in
/-- **Bigelow's homological definition of the Jones polynomial**: the theorem `bigelow_jones`.

Route: the published proof (Bigelow, Sections 3 to 5) shows that the right side does not change
under Birman's moves of plat closures, satisfies the skein relation and is one on the unknot. Here
the pairing of a fixed diagram is computed against the Kauffman bracket. Two results of the source
are used.

* Relations between fork diagrams. Cutting an edge at a puncture:
  `Braid.Config.localClass_edgeSlots`, which writes the class of the segments as the alternating sum
  of the classes of vertical rays below one puncture of each pair. Exchange and motion of handles,
  at `t = -q⁻¹`: `Braid.Config.exchangeRules_rayFunctional`, the action of a half twist on the
  functionals of the rays.
* Computation of the pairing at the points where edges and figure eights meet:
  `Braid.Config.rayFunctional_torus`, the values of the rays on the torus, after the rescaling of
  chords that carries `S̃` and `T̃` to equally spaced punctures (`Braid.PlatDisc.toStandardCover`,
  `Braid.PlatDisc.exists_standardEights_torusClass_eq`,
  `Braid.PlatDisc.substitute_standardBallPairing_toStandardCover`).

Departure: the fork-spoon relation, Birman's theorem, the invariance under his moves and the skein
relation are not used. In their place, functionals with these exchange rules and values give the
vertex model of the Kauffman bracket of the plat closure (`LinkPoly.mul_jones_eq_T_mul_altSum`). -/
theorem bigelow_jones_proved (n : ℕ) (hn : 1 ≤ n) (D : PlatDisc n) (c : D.BaseLift)
    (β : DiscBraidGroup D.marked) (w : List (Fin (2 * n - 1) × Bool)) (hw : D.wordBraid w = β)
    (o : (platClosure n w).Orientation) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (isUnit_T 2).unit
        (LinkPoly.jones (platClosure n w) o) =
      C (((-1 : ℤˣ) ^ (platClosure n w).writhe o : ℤˣ) : ℤ) *
        T (3 * (platClosure n w).writhe o -
          ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ))) *
        PlatDisc.substitute
          (D.standardBallPairing c ((D.braidAction c β).val (D.torusClass c))) := by
  obtain ⟨F, hF, hFp, hFd, hF0⟩ := Config.exists_lift
    (w.map fun x => if x.2 then halfTwist (2 * n) x.1 else (halfTwist (2 * n) x.1)⁻¹).prod
    (x₀ := D.standardBase)
    (Config.mapFun_of_norm_eq_one _ D.toStandardTuple D.norm_toStandardTuple)
  obtain ⟨T', hT, h0, h1, htorus⟩ := D.exists_standardEights_torusClass_eq c
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← hw, D.substitute_standardBallPairing_toStandardCover c,
    D.toStandardCover_braidAction c w (F := ⟨F, hF⟩) hFp hFd hF0, htorus]
  exact Config.mul_jones_eq_specialise_pairing hn (PlatDisc.orientationFunctional (m + 1))
    D.norm_toStandardTuple rfl _
    (fun J hJ => (Config.rayFunctional_torus (ε := PlatDisc.orientationFunctional (m + 1))
      (PlatDisc.exists_orientationFunctional (m + 1)).choose_spec _ T' hT h0 h1 J hJ).trans
      (by rw [IsUnit.unit_spec]))
    w o ⟨F, hF⟩ hFp hFd hF0

end BraidRep.Homological
