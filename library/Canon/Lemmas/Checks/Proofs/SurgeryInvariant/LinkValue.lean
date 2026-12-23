/-
The invariant of Reshetikhin and Turaev of a framed link through the coloured Jones polynomial.
-/
import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.ColouredJones

/-!
# The invariant `τ_ζ` of a framed link through the coloured Jones polynomial

The values `WRT.IsLinkValue` of a framed link in the 3-sphere are computed on its diagrams with the
Kauffman bracket.  Here they are compared with formula (11.2) of habiro-unified-wrt, p. 37, in which
the coloured Jones polynomial of the framed link itself stands.

## Main results

* `Checks.SurgeryInvariant.isLinkValue_iff`: the value is `I_ζ(L) / (I_ζ(U₊)^σ₊ I_ζ(U₋)^σ₋)`.
-/

noncomputable section

open LaurentPolynomial Metric
open scoped Manifold

namespace Checks.SurgeryInvariant

/-- **The invariant `τ_ζ(L) = I_ζ(L) / (I_ζ(U₊)^σ₊ I_ζ(U₋)^σ₋)`** of a framed link, formula (11.2)
of habiro-unified-wrt, p. 37.  Let the framed link `L` of the 3-sphere come from the framed link `K`
of space, and let `U` and `U'` be unknots of space with framing `1` and `-1`.  For `ζ^{1/4} = a` the
sum `I` is the value at `a` of the coloured Jones polynomial with `Ω_r = ∑_{i<r-1} [i+1] V_i` on
every component, `V_i` being the basis of the representation ring of `U_h(sl₂)`.  The exponents are
the numbers of positive and of negative eigenvalues of the linking matrix of `L`. -/
theorem isLinkValue_iff {S : Subring ℤ[T;T⁻¹]} {R : Type*} [Ring R] [Algebra S R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing S V) {q : ℕ → S}
    (hq : ∀ i, (q i : ℤ[T;T⁻¹]) = QuantumGroup.qInt ColoredJones.v ((i + 1 : ℕ) : ℤ)) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink.IsotopicB K.toLink.toSphere)
    (hf : ∀ i, (K.component i).IsSelfLinkingNumber (L.framing i))
    {U U' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hU : U.toLink.IsotopicB (Knot.unlink 1))
    (h : (U.component 0).IsSelfLinkingNumber 1) (hU' : U'.toLink.IsotopicB (Knot.unlink 1))
    (h' : (U'.component 0).IsSelfLinkingNumber (-1)) {r : ℕ} (hr : 2 ≤ r) (a : ℂˣ) {t : ℂ} :
    let I {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) : ℂ :=
      eval₂ (Int.castRingHom ℂ) a⁻¹
        (ColoredJones.multilinearExtension hV K fun _ => ∑ i ∈ Finset.range (r - 1), q i • V i)
    WRT.IsLinkValue r (-a) L t ↔ t =
      I K / (I U ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        I U' ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  intro I
  have hs : WRT.IsLinkSum r (-a) L (I K) := (isLinkSum_iff hV hq hL hf hr a).2 rfl
  let X (W : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (p : ℤ) :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨W.toLink.toSphere, fun _ => p⟩
  have hX {W : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {p : ℤ}
      (hp : (W.component 0).IsSelfLinkingNumber p) : WRT.IsLinkSum r (-a) (X W p) (I W) :=
    (isLinkSum_iff hV hq (L := X W p) (K := W) (.refl _)
      (fun i => Subsingleton.elim 0 i ▸ hp) hr a).2 rfl
  have key {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
      (hP : P.IsFramedDiagramOfSphere o f L) :=
    diagramInvariant_eq hP (U := X U 1) (U' := X U' (-1)) hU.toSphere rfl hU'.toSphere rfl hs (hX h)
      (hX h')
  constructor
  · rintro (⟨rfl, -⟩ | ⟨-, P, o, f, hP, rfl⟩)
    · omega
    · exact key hP
  · rintro rfl
    obtain ⟨P, o, f, hP⟩ := WRT.exists_isFramedDiagramOfSphere L
    exact Or.inr ⟨hr, P, o, f, hP, (key hP).symm⟩

end Checks.SurgeryInvariant
