/-
The Kauffman polynomial of framed links and the function of link diagrams it comes from.
-/
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Lemmas.Skein.Kauffman.TrivialUnionRelation
import Canon.Knot.KauffmanPolynomial

/-!
# The Kauffman polynomial of framed links, read off diagrams

The two-variable Kauffman polynomial is introduced through a function `Λ` of unoriented link
diagrams, invariant under the second and third Reidemeister moves; the polynomial of an oriented
link with diagram `D` is `a ^ (-w(D)) * Λ(D)`.  Here the Kauffman polynomial of framed links of
`ℝ³`, `Skein.IsKauffmanPolynomial`, is compared with both.

* `Checks.KauffmanPolynomial.isKauffmanPolynomial_iff`: a function of framed links is the Kauffman
  polynomial exactly when its value on every nonempty link is `a ^ (f - s) * Λ(P)`, for every code
  `P` of the link, where `f` is the total framing and `s` the self-writhe of `P`.
* `Checks.KauffmanPolynomial.apply_bandLink_eq`: on a link with the framing of the plane of its
  diagram the value is `Λ` of the diagram.
* `Checks.KauffmanPolynomial.kauffmanPolynomial_eq_mul`: the polynomial of an oriented link is the
  value on any framing of it, corrected by a power of `a`.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent Skein LaurentPolynomial

noncomputable section

namespace Checks.KauffmanPolynomial

variable {R : Type*} [CommRing R] {a x : Rˣ} {Λ : PD → R}
  {F : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → R}

/-- **The Kauffman polynomial of framed links in terms of diagrams.**  Let `Λ` be Kauffman's
invariant of regular isotopy of link diagrams.  A function `F` of the framed links of `ℝ³` is the
Kauffman polynomial exactly when `F(L) = a ^ (f - s(P)) * Λ(P)` for every nonempty framed link `L`
and every code `P` of the link of its cores, where `f` is the total framing of `L` and `s(P)` the
sum of the signs of the crossings of a component of `P` with itself. -/
theorem isKauffmanPolynomial_iff (hΛ : IsKauffmanLambda a (x : R) Λ) :
    IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ↔
      ∀ (L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (n : ℕ)
        (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (P : PD) (o : P.Orientation),
        (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b → n ≠ 0 →
        P.IsDiagramOf o (Knot.FramedLink.ofBands b hb).toLink →
        F L = ((a ^ (L.framing - selfWrithe P) : Rˣ) : R) * Λ P := by
  have hK := KauffmanSphere.isKauffmanPolynomial_kauffman hΛ
  refine ⟨fun hF L n b hb P o hL hn hP => ?_, fun h => ?_⟩
  · have hL0 : L ≠ ∅ := fun h0 => hn
      ((bandSet_eq_empty_iff b).1 (hL.symm.trans ((FramedLink.eq_empty_iff L).1 h0)))
    rw [hF.eq_of_ne_empty_euclidean hK hL0, FramedLink.kauffman_eq hΛ hb hL hn hP]
  · have hval : ∀ L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        L ≠ ∅ → F L = FramedLink.kauffman a Λ L := fun L hL0 => by
      obtain ⟨P, n, b, hb, o, hL, hP⟩ := L.exists_coreCode
      have hn : n ≠ 0 := fun hn => hL0
        ((FramedLink.eq_empty_iff L).2 (hL.trans ((bandSet_eq_empty_iff b).2 hn)))
      rw [h L n b hb P o hL hn hP, FramedLink.kauffman_eq hΛ hb hL hn hP]
    refine ⟨fun L L' hiso => ?_, fun T hT => ?_, fun L L' htw => ?_, fun Lp Lm L0 Li hq => ?_⟩
    · by_cases hL0 : L = ∅
      · rw [hL0, (hiso.eq_empty_iff).1 hL0]
      · rw [hval L hL0, hval L' fun h0 => hL0 (hiso.eq_empty_iff.2 h0), hK.1 L L' hiso]
    · rw [hval T (FramedLink.ne_empty_of_coe_nonempty (isTrivialUnion_empty_iff.2 hT).nonempty),
        hK.2.1 T hT]
    · rw [hval L (FramedLink.ne_empty_of_coe_nonempty htw.coe_nonempty.1),
        hval L' (FramedLink.ne_empty_of_coe_nonempty htw.coe_nonempty.2), hK.2.2.1 L L' htw]
    · obtain ⟨hp, hm, h0, hi⟩ := hq.coe_nonempty
      rw [hval Lp (FramedLink.ne_empty_of_coe_nonempty hp),
        hval Lm (FramedLink.ne_empty_of_coe_nonempty hm),
        hval L0 (FramedLink.ne_empty_of_coe_nonempty h0),
        hval Li (FramedLink.ne_empty_of_coe_nonempty hi), hK.2.2.2 Lp Lm L0 Li hq]

/-- **On the framing of the plane the Kauffman polynomial is `Λ` of the diagram.**  Let a plane
diagram `D` with code `P` be the vertical projection of a link of `ℝ³` with at least one
component, and let `K` be this link with a horizontal field perpendicular to it.  Then the
Kauffman polynomial of the link framed by the bands along `K` is `Λ(P)`. -/
theorem apply_bandLink_eq (hF : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F)
    (hΛ : IsKauffmanLambda a (x : R) Λ) {n : ℕ}
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    {P : PD} {o : P.Orientation} (hP : P.Presents o D) {w : ℝ} (hwpos : 0 < w)
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) :
    F (K.bandLink w hw) = Λ P := by
  have h0 : K.bandLink w hw ≠ ∅ := fun h => hn
    ((bandSet_eq_empty_iff (K.bandOfWidth w)).1 ((FramedLink.eq_empty_iff _).1 h))
  rw [hF.eq_of_ne_empty_euclidean (KauffmanSphere.isKauffmanPolynomial_kauffman hΛ) h0,
    K.kauffman_bandLink_of_horizontal hΛ hn hD hK hP hw hwpos]

/-- **The polynomial of an oriented link.**  The Kauffman polynomial `a ^ (-w(D)) * Λ(D)` of an
oriented link of `ℝ³` with at least one component is `a ^ (-(f + 2 l))` times the value of the
Kauffman polynomial of framed links on any framing `K` of the link, where `f` is the total framing
of `K` and `l` the total linking number of the link. -/
theorem kauffmanPolynomial_eq_mul {z : (ℤ[T;T⁻¹][T;T⁻¹])ˣ} (hz : (z : ℤ[T;T⁻¹][T;T⁻¹]) = T 1)
    {G : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →
      ℤ[T;T⁻¹][T;T⁻¹]}
    (hG : IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) kauffmanA z G) {n : ℕ}
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≠ 0) {w : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) :
    K.toLink.kauffmanPolynomial =
      ((kauffmanA ^ (-((K.bandLink w hw).framing + 2 * K.toLink.totalLinkingNumber)) :
        (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * G (K.bandLink w hw) := by
  have hP := (PD.exists_isDiagramOf_link K.toLink).choose_spec.choose_spec
  have hΛ : IsKauffmanLambda kauffmanA (z : ℤ[T;T⁻¹][T;T⁻¹])
      exists_isKauffmanLambda_kauffmanA.choose := by
    rw [hz]
    exact exists_isKauffmanLambda_kauffmanA.choose_spec
  have h0 : K.bandLink w hw ≠ ∅ := fun h => hn
    ((bandSet_eq_empty_iff (K.bandOfWidth w)).1 ((FramedLink.eq_empty_iff _).1 h))
  rw [hG.eq_of_ne_empty_euclidean (KauffmanSphere.isKauffmanPolynomial_kauffman hΛ) h0,
    K.kauffman_bandLink hΛ hn hw hP, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    Knot.Link.kauffmanPolynomial, if_neg hn, hP.writhe_eq_selfWrithe_add]
  congr 3
  ring

end Checks.KauffmanPolynomial
