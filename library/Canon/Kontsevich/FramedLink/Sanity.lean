import Canon.Kontsevich.FramedLink
import Canon.Kontsevich.Framed.Sanity
import Canon.Kontsevich.Normalized.Sanity
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Invariant
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# Tests for the Kontsevich integral `Ẑ(L)` of a framed link

* The Morse link on which `Ẑ(L)` is read does not matter: every Morse link `D` isotopic to the
  link underlying `L` gives the same series, the final framed Kontsevich integral of `D` with the
  framing numbers of `L`, and the formula `Ẑ(L) = Z(D) # (ν ^ s_1 ⊗ ⋯ ⊗ ν ^ s_k)` holds for each
  of them, with the components taken in any order. A framed link that is a Morse link is such a
  `D` itself.
* `Ẑ` is an invariant: framed links whose underlying links are isotopic, component by component,
  and whose framing numbers agree have the same `Ẑ`.
* The unknot with framing zero has `Ẑ = ν` in all its positions: as the circle of the horizontal
  plane, which is not a Morse knot, as the hump `U` with two maxima, and as the round unknot with
  one maximum, while the framed integrals of the last two differ. The term of degree two is `1/24`
  times the difference of the two chord diagrams with two chords; `Ẑ` of the unknot is not the
  unit series.
* The framing: the term of degree one of `Ẑ` of a framed knot is `w / 2` times the diagram with
  one chord, so that `Ẑ` determines the framing number; raising the framing of a component by
  one multiplies `Ẑ` by `exp (Θ / 2)` along the circle of that component.
* Forgetting the diagrams with an isolated chord turns `Ẑ` of a framed link into the final
  Kontsevich integral of the link, whatever the framing; the class of `Ẑ(L)` modulo the framing
  independence relation is the Kontsevich invariant of the link.
* The modified integral `Ž(L)` of Le, Murakami and Ohtsuki is `Ẑ(L)` with one more `ν` joined to
  every component.
* The link without components has `Ẑ = 1`, the diagram without chords. For the Hopf link of two
  round circles the term of degree one of `Ẑ` is minus the chord joining the two circles plus
  `w i / 2` times the chord on the `i`-th circle.
-/

noncomputable section

namespace Kontsevich

namespace FramedLinkSanity

open scoped Manifold

open ChordDiagram FramedSanity

variable {k : ℕ}

section links

variable (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)

/-- The Morse link on which `Ẑ(L)` is read does not matter: for every Morse link `D` isotopic to
the link underlying `L`, the series `Ẑ(L)` is the final framed Kontsevich integral of `D` with
the framing numbers of `L`. -/
theorem framedLinkIntegral_eq_finalFramedIntegral
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.toLink.IsotopicB D)
    (hD : D.IsMorse) : framedLinkIntegral L = finalFramedIntegral D L.framing :=
  finalFramedIntegral_eq_of_isotopic_of_isMorse (framedLinkIntegral.morsePosition L).2.2 hD
    ((framedLinkIntegral.morsePosition L).2.1.symm.trans h) L.framing

/-- For a framed link that is a Morse link, `Ẑ(L)` is the final framed Kontsevich integral of the
link itself with its framing numbers. -/
theorem framedLinkIntegral_of_isMorse (hL : L.toLink.IsMorse) :
    framedLinkIntegral L = finalFramedIntegral L.toLink L.framing :=
  framedLinkIntegral_eq_finalFramedIntegral L (Knot.Link.IsotopicB.refl _) hL

/-- The formula `Ẑ(L) = Z(D) # (ν ^ s_1 ⊗ ⋯ ⊗ ν ^ s_k)`, for every Morse link `D` isotopic to the
link underlying `L`: the power `ν ^ s_i` of the inverse `ν` of the framed integral of the hump is
joined to the `i`-th circle of the framed integral of `D` with the framing numbers of `L`, for
every component `i`, and the components may be taken in any order. -/
theorem foldr_connectedSum_eq_framedLinkIntegral
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.toLink.IsotopicB D)
    (hD : D.IsMorse) {l : List (Fin k)} (hl : l.Perm (List.finRange k)) :
    l.foldr
        (fun i x => Space.Completed.connectedSum i
          (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima D i) x)
        (framedIntegral D L.framing)
      = framedLinkIntegral L := by
  rw [framedLinkIntegral_eq_finalFramedIntegral L h hD]
  exact foldr_connectedSum_eq_finalFramedIntegral D L.framing hl

/-- `Ẑ` is an invariant of framed oriented links: two framed links whose underlying links are
isotopic, component by component, and whose framing numbers agree have the same `Ẑ`. -/
theorem framedLinkIntegral_eq_of_isotopic
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (h : L.toLink.IsotopicB L'.toLink) (hw : L.framing = L'.framing) :
    framedLinkIntegral L = framedLinkIntegral L' := by
  rw [framedLinkIntegral_eq_finalFramedIntegral L
    (h.trans (framedLinkIntegral.morsePosition L').2.1) (framedLinkIntegral.morsePosition L').2.2,
    hw]
  rfl

/-- The modified integral `Ž(L) = Ẑ(L) # (ν ⊗ ⋯ ⊗ ν)` of Le, Murakami and Ohtsuki is `Ẑ(L)` with
the element `ν` joined once more to every component. -/
theorem modifiedIntegral_eq :
    LMO.modifiedIntegral L
      = (List.finRange k).foldr
          (fun i x => Space.Completed.connectedSum i (Ring.inverse (framedIntegral hump 0)) x)
          (framedLinkIntegral L) := rfl

/-- Property. Forgetting the diagrams with an isolated chord turns `Ẑ` of a framed link into the
final Kontsevich integral of the link, whatever the framing. -/
theorem toReduced_framedLinkIntegral :
    Space.Completed.toReduced ℂ k (framedLinkIntegral L) = finalIntegral L.toLink := by
  rw [LinkInvariance.finalIntegral_eq_of_isotopic (framedLinkIntegral.morsePosition L).2.1]
  exact toReduced_finalFramedIntegral _ (framedLinkIntegral.morsePosition L).2.2 L.framing

/-- Property. The class of `Ẑ(L)` modulo the framing independence relation is the Kontsevich
invariant of the link underlying `L`, whatever the framing. -/
theorem isClassOf_framedLinkIntegral :
    invariant.IsClassOf (framedLinkIntegral L) (invariant L.toLink) :=
  isClassOf_invariant (framedLinkIntegral.morsePosition L).2.1
    (framedLinkIntegral.morsePosition L).2.2 L.framing

/-- Property (the framing formula). Raising the framing of the `i`-th component by one multiplies
`Ẑ` by `exp (Θ / 2)` along the `i`-th circle. -/
theorem framedLinkIntegral_update (i : Fin k) :
    framedLinkIntegral ⟨L.toLink, Function.update L.framing i (L.framing i + 1)⟩
      = Space.Completed.connectedSum i (framedIntegral.expTheta (1 / 2))
          (framedLinkIntegral L) :=
  finalFramedIntegral_update (framedLinkIntegral.morsePosition L).1 L.framing i

/-- Example. Every framed link in `ℝ³` has a diagram of the source's kind: a Morse link `D`
isotopic to the link underlying it, on which `Ẑ` is given by the formula of the source with the
framing numbers of the framed link. -/
theorem exists_isMorse_framedLinkIntegral :
    ∃ D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      L.toLink.IsotopicB D ∧ D.IsMorse ∧
        framedLinkIntegral L =
          (List.finRange k).foldr
            (fun i x => Space.Completed.connectedSum i
              (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima D i) x)
            (framedIntegral D L.framing) := by
  obtain ⟨D, hiso, hD⟩ := L.toLink.exists_isotopic_isMorse
  exact ⟨D, hiso, hD, framedLinkIntegral_eq_finalFramedIntegral L hiso hD⟩

end links

/-- The exponent `s_i` in the formula is the number of points of the `i`-th component at which
the height has a local maximum, and the number of critical points of a component of a Morse link
is twice that number. -/
theorem numMaxima_eq_ncard_isLocalMax
    (D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hD : D.IsMorse) (i : Fin k) :
    numCritical D i = 2 * {p | ∃ t, D i t = p ∧ IsLocalMax (D.height i) t}.ncard ∧
      finalIntegral.numMaxima D i = {p | ∃ t, D i t = p ∧ IsLocalMax (D.height i) t}.ncard := by
  have h := IntegralSanity.numCritical_eq_two_mul_ncard_isLocalMax D hD i
  refine ⟨h, ?_⟩
  unfold finalIntegral.numMaxima
  rw [h, Nat.mul_div_cancel_left _ two_pos]

/-- Value. The link without components has `Ẑ = 1`: the term of degree zero is the diagram
without chords, and the other terms vanish. -/
theorem framedLinkIntegral_empty (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    (framedLinkIntegral L 0 : Space ℂ 0)
        = Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty)
      ∧ ∀ d, d ≠ 0 → (framedLinkIntegral L d : Space ℂ 0) = 0 :=
  (finalFramedIntegral_empty (framedLinkIntegral.morsePosition L).1 L.framing).2

section knots

variable (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- For a framed knot and a Morse knot `D` isotopic to it, `Ẑ(L)` times the power of the framed
integral `Z(U)` of the hump whose exponent is the number of points of `D` at which the height has
a local maximum is the framed integral of `D` with the framing number of `L`. -/
theorem framedLinkIntegral_mul_pow {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.toLink.IsotopicB D) (hD : D.IsMorse) :
    framedLinkIntegral L
        * framedIntegral hump 0 ^ {p | ∃ t, D 0 t = p ∧ IsLocalMax (D.height 0) t}.ncard
      = framedIntegral D L.framing := by
  rw [framedLinkIntegral_eq_finalFramedIntegral L h hD]
  exact finalFramedIntegral_mul_pow_of_isMorse D hD L.framing

/-- Value. `Ẑ` of a framed knot begins with the diagram without chords. -/
theorem framedLinkIntegral_apply_zero : (framedLinkIntegral L 0 : Space ℂ 1) = 1 :=
  finalFramedIntegral_knot_apply_zero _ L.framing

/-- Value. The term of degree one of `Ẑ` of a knot with framing number `w` is `w / 2` times the
diagram `Θ` with one chord. -/
theorem framedLinkIntegral_apply_one :
    (framedLinkIntegral L 1 : Space ℂ 1)
      = ((L.framing 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) :=
  finalFramedIntegral_knot_apply_one _ L.framing

/-- Property. `Ẑ` of a framed knot determines its framing number: two framings of one knot with
the same `Ẑ` are equal. -/
theorem framing_eq_of_framedLinkIntegral_eq (w : Fin 1 → ℤ)
    (h : framedLinkIntegral L = framedLinkIntegral ⟨L.toLink, w⟩) : L.framing = w :=
  finalFramedIntegral_knot_injective (framedLinkIntegral.morsePosition L).1 h

end knots

/-- Non-example. The hump with framing one and the hump with framing zero have different `Ẑ`:
the framing is not forgotten. -/
theorem framedLinkIntegral_hump_one_ne :
    framedLinkIntegral
        (⟨hump, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ≠
      framedLinkIntegral
        (⟨hump, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) = fun _ => 0 :=
    framing_eq_of_framedLinkIntegral_eq ⟨hump, fun _ => 1⟩ _ h
  exact one_ne_zero (congrFun h1 0)

/-- Value. The unknot with framing zero drawn as the hump `U`, which has two maxima, has
`Ẑ(U) = ν`, the inverse of its framed integral. -/
theorem framedLinkIntegral_hump :
    framedLinkIntegral
        (⟨hump, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) =
      Ring.inverse (framedIntegral hump 0) := by
  rw [framedLinkIntegral_of_isMorse _ Invariance.isMorse_hump]
  exact finalFramedIntegral_hump

/-- Value, on a knot that is not a Morse knot. The circle of the horizontal plane is not a Morse
knot: every point of it is critical for the height. With framing zero it has `Ẑ = ν` as well,
read on the hump, a Morse knot isotopic to it. -/
theorem framedLinkIntegral_unknot :
    ¬ Knot.unknot.IsMorse ∧ Knot.unknot.IsotopicB hump ∧ hump.IsMorse ∧
      framedLinkIntegral
          (⟨Knot.unknot, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) =
        Ring.inverse (framedIntegral hump 0) := by
  refine ⟨IntegralSanity.numCritical_unknot.2, IntegralSanity.unknot_isotopic_hump,
    IntegralSanity.isMorse_hump, ?_⟩
  rw [framedLinkIntegral_eq_finalFramedIntegral _ IntegralSanity.unknot_isotopic_hump
    IntegralSanity.isMorse_hump]
  exact finalFramedIntegral_hump

/-- An instance of the invariance of `Ẑ`: the hump and the round unknot are isotopic Morse knots,
with two maxima and with one; with framing zero their framed integrals are different, and their
integrals `Ẑ` are the same. -/
theorem framedLinkIntegral_hump_eq_roundUnknot :
    hump.IsotopicB roundUnknot ∧ finalIntegral.numMaxima hump 0 = 2 ∧
      finalIntegral.numMaxima roundUnknot 0 = 1 ∧
      framedIntegral hump 0 ≠ framedIntegral roundUnknot 0 ∧
      framedLinkIntegral
          (⟨hump, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) =
        framedLinkIntegral
          (⟨roundUnknot, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨finalFramedIntegral_hump_eq_roundUnknot.2.2.1, numMaxima_hump, numMaxima_roundUnknot,
    finalFramedIntegral_hump_eq_roundUnknot.2.2.2.1, ?_⟩
  rw [framedLinkIntegral_of_isMorse _ Invariance.isMorse_hump,
    framedLinkIntegral_of_isMorse _ isMorse_roundUnknot]
  exact finalFramedIntegral_hump_eq_roundUnknot.2.2.2.2

/-- Value. The term of degree two of `Ẑ` of the unknot with framing zero is `1/24` times the
difference of the diagram `Θ²` of two chords side by side and the diagram of two crossing
chords. -/
theorem framedLinkIntegral_hump_apply_two :
    (framedLinkIntegral
        (⟨hump, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) 2 : Space ℂ 1)
      = (1 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
          - Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) := by
  rw [framedLinkIntegral_of_isMorse _ Invariance.isMorse_hump]
  exact finalFramedIntegral_hump_apply_two

/-- Value, for a link with two components. The term of degree one of `Ẑ` of the Hopf link of two
round circles with framing numbers `w` is minus the chord joining the two circles, plus `w i / 2`
times the chord with both ends on the `i`-th circle, for `i = 0, 1`. -/
theorem framedLinkIntegral_roundHopf_apply_one (w : Fin 2 → ℤ) :
    (framedLinkIntegral
        (⟨roundHopf, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) 1 : Space ℂ 2)
      = -Space.of ℂ (OnCircles.mk ![[0], [0]] (by decide))
        + ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0], []] (by decide))
        + ((w 1 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[], [0, 0]] (by decide)) := by
  rw [framedLinkIntegral_of_isMorse _ NormalizedSanity.isMorse_roundHopf]
  exact finalFramedIntegral_roundHopf_apply_one w

/-- Non-example. `Ẑ` of the unknot with framing zero is not the unit series: the integral of the
hump is not the unit. -/
theorem framedLinkIntegral_hump_ne_one :
    framedLinkIntegral
        (⟨hump, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ≠ 1 := by
  rw [framedLinkIntegral_hump]
  intro h
  have h1 : framedIntegral hump 0 * Ring.inverse (framedIntegral hump 0) = 1 :=
    Ring.mul_inverse_cancel _ FramedSanity.isUnit_framedIntegral_hump
  rw [h, mul_one] at h1
  exact Kontsevich.framedIntegral_hump_pow_ne_one one_ne_zero (by rw [pow_one, h1])

end FramedLinkSanity

end Kontsevich

end
