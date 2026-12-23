/-
Transverse links and closed braids: proofs.
-/
import Canon.Knot.Transverse.Statements
import Canon.Lemmas.Knot.Transverse.AxisSlide
import Canon.Lemmas.Knot.Transverse.ClosedBraidSums
import Canon.Lemmas.Knot.Transverse.ContactFraming
import Canon.Lemmas.Knot.Transverse.InscribedPolygon
import Canon.Lemmas.Knot.Transverse.IsotopyPolygons
import Canon.Lemmas.Knot.Transverse.MarkovConverse
import Canon.Lemmas.Knot.Transverse.PushoffLink
import Canon.Lemmas.Knot.Transverse.Staircase
import Canon.Lemmas.Knot.Transverse.Verticals
import Canon.Lemmas.PLMarkov.Transverse.Events
import Canon.Lemmas.PLMarkov.Transverse.Stabilisation

/-!
# Transverse links and closed braids: proofs

Bennequin's theorem: a transverse link is replaced by a polygonal transverse link, and the edges
running clockwise about the axis are removed one move at a time, without leaving the transverse
isotopy class of the nearby links.

The transverse Markov theorem: the braids of positively Markov equivalent closed braids are
joined by transverse isotopies; conversely, polygons along a transverse isotopy have negative
edges, and replacing these by transverse sawteeth gives braided polygons whose braids change
along the isotopy by conjugations and positive stabilisations and destabilisations only.

The self-linking number of a transverse closed braid: with respect to the vertical field of the
blackboard framing the section `∂x + y ∂z` of the contact planes turns backwards once for each
turn about the axis, and both the vertical linking sum and the number of turns are constant along
a deformation through closed braids, so both are read off the closed braid of a word.
-/

open Real Filter Set
open scoped Manifold Topology

noncomputable section

namespace Knot.Link

/-- Bennequin's theorem: every transverse link is transversely isotopic to a transverse closed
braid about the `z`-axis.

Route: the cited page quotes Bennequin without proof.  He wrinkles the arcs that run clockwise
about the axis, where other arcs lie between them and the axis, and pushes them across it.
Departure: this is done for a polygon.  Inscribe a transverse polygon whose nearby links are
transversely isotopic to the link (`Knot.Link.IsTransverse.exists_polygon`); make its clockwise
edges flat by staircases (`Knot.IsTransPath.exists_flat`), free them from crossings with the
segments to the axis by short vertical edges (`Knot.IsTransPath.exists_clear`) and slide them
across the axis (`Knot.IsTransPath.exists_counterclockwise`); a polygon with counterclockwise
edges has a closed braid nearby (`Knot.IsTransPath.exists_closedBraid`). -/
theorem exists_transverselyIsotopic_isClosedBraidAboutAxis_proved {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hL : L.IsTransverse) :
    ∃ X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      X.IsTransverse ∧ X.IsClosedBraidAboutAxis ∧ L.TransverselyIsotopic X := by
  obtain ⟨B₀, γ₀, μ₀, C₀, q₀, h₀, hinj₀, hne₀, hL₀⟩ := hL.exists_polygon
  obtain ⟨B₁, γ₁, μ₁, C₁, q₁, h₁, hinj₁, hne₁, hflat, hL₁⟩ := h₀.exists_flat hinj₀ hne₀ hL₀
  obtain ⟨B₂, γ₂, μ₂, C₂, q₂, hγ₂, h₂, hinj₂, hne₂, hclear, hL₂⟩ :=
    h₁.exists_clear hinj₁ hne₁ hflat hL₁
  obtain ⟨B₃, γ₃, μ₃, C₃, q₃, h₃, hinj₃, hpos, hL₃⟩ :=
    h₂.exists_counterclockwise hγ₂ hinj₂ hne₂ hclear hL₂
  exact h₃.exists_closedBraid hinj₃ hpos hL₃

/-- The contact form on a velocity, in coordinates. -/
theorem standardContactForm_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm p v = v 2 + p 0 * v 1 - p 1 * v 0 := by
  simp [standardContactForm]

/-- The self-linking number of a transverse closed braid of a braid on `n` strands with exponent
sum `w` is `w - n`.

Route: the cited page gives the formula without proof. Departure: Bennequin's usual proof counts the
singular points of the characteristic foliation on the Seifert surface of the closed braid; no
surface is used here, but the definition of the self-linking number by a push-off along `∂x + y ∂z`.
The vertical field and this section differ by minus one turn for each turn about the axis
(`Knot.Link.exists_pos_sum_linkingIntegral_contactField_eq`); both sums are constant through closed
braids (`Braid.eventually_sum_linkingIntegral_vertical_eq_of_family`,
`Braid.integral_angVel_eq_of_family`) and are computed on the closed braid of a word
(`Braid.IsClosedBraidFrom.eventually_sum_linkingIntegral_vertical`,
`Braid.IsClosedBraidFrom.sum_minimalPeriod`); the push-off link is
`Knot.Link.exists_pos_forall_pushoff_link`. -/
theorem isTransverseSelfLinkingNumber_exponentSum_sub_proved {m n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (β : Braid.BraidGroup n) (hL : L.IsTransverse) (hβ : L.RepresentsBraid β) :
    L.IsTransverseSelfLinkingNumber
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - n) := by
  obtain ⟨w, C, σ, F, hw, ⟨f, hC⟩, hF, hF0, hF1, hB⟩ := hβ
  have hB' : ∀ u, Braid.IsBraided (F u) := hB
  have hα : ∀ i t, 0 < deriv (L i) t 2 + L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 :=
    fun i t => by rw [← standardContactForm_apply]; exact hL i t
  have hF0a : ∀ i, F 0 i = L (σ i) := fun i => by rw [hF0]; rfl
  have hθ : ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0 := fun i t => by
    simpa [hF0a] using hB' 0 (σ.symm i) t
  let N : Fin m → ℤ := fun i => Function.minimalPeriod (Braid.strandPerm w) (f (σ.symm i))
  have hN : ∀ i, ∫ t in (0 : ℝ)..2 * π,
      AngularForm.angVel (fun s => L i s 0) (fun s => L i s 1) t = N i * (2 * π) := fun i => by
    have h := Braid.integral_angVel_eq_of_family hF hB' (σ.symm i) 0 1
    rw [hF1, hC.integral_angVel, hF0a, σ.apply_symm_apply] at h
    simpa [N] using h
  have hsum : (∑ i, N i) = n := by
    have h : (∑ i, N i) = ∑ c, (Function.minimalPeriod (Braid.strandPerm w) (f c) : ℤ) :=
      Equiv.sum_comp σ.symm fun c => (Function.minimalPeriod (Braid.strandPerm w) (f c) : ℤ)
    rw [h, ← Nat.cast_sum, hC.sum_minimalPeriod]
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_sum_linkingIntegral_contactField_eq hθ hα hN
  obtain ⟨ε₂, hε₂, h2⟩ := L.exists_pos_forall_pushoff_link
    (v := fun i t => !₂[1, 0, L i t 1]) (contDiff_periodic_contactField L)
    (contactField_ne_smul_deriv hα)
  obtain ⟨ε₃, hε₃, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((Braid.eventually_sum_linkingIntegral_vertical_eq_of_family hF hB').and
      hC.eventually_sum_linkingIntegral_vertical)
  refine ⟨hL, min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hle => ?_⟩
  obtain ⟨e1, e2⟩ := h3 ⟨hε, hle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨P, hP, hlk⟩ := h2 ε hε (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨P, hP, ?_⟩
  have e3 := h1 ε hε (hle.trans (min_le_left _ _))
  have e4 : (∑ i, ∑ j, linkingIntegral (L i) fun t => L j t + ε • EuclideanSpace.single 2 1) =
      ∑ i, ∑ j, linkingIntegral (F 0 i) fun t => F 0 j t + ε • EuclideanSpace.single 2 1 := by
    simp only [hF0a]
    exact ((Equiv.sum_comp σ _).symm).trans
      (Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ _).symm)
  rw [e4, e1, hF1, e2, hw, hsum] at e3
  simp only [← hlk, ← Finset.mul_sum] at e3
  have h4 : (4 * π) * ((∑ i, ∑ j,
      (P.linkingNumber (Fin.castAdd m i) (Fin.natAdd m j) : ℝ))) =
      (4 * π) * (((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) : ℤ) : ℝ) - n) := by
    rw [e3]
    push_cast
    ring
  have h5 := mul_left_cancel₀ (by positivity : (4 * π : ℝ) ≠ 0) h4
  exact_mod_cast h5

/-- The transverse Markov theorem: transverse closed braids are transversely isotopic if and only
if their braids are related by conjugations, positive stabilisations and positive
destabilisations.

Route: positively Markov equivalent braids have transversely isotopic closed braids by squashing
towards the plane (`Knot.Link.transverselyIsotopic_of_positiveMarkovEquiv`).  For the converse
Orevkov and Shevchishin wrinkle a smooth isotopy until it is monotone (Lemmas 2 to 6) and read off
positive Markov moves where it meets the axis (Lemma 1).  Departure: none of these lemmas is
used.  Fine inscribed polygons along the isotopy (`Knot.Link.exists_isotopy_polygons`) form a
family with short edges, along which the class of the braided polygons obtained by transverse
sawteeth is constant (`PolyLink.tSameClass_of_contFamily`) for the relation of positive Markov
equivalence of the braids (`Braid.posBraidsEquiv_tMarkovRel`); the two end polygons are their
own resolutions and carry the two braids. -/
theorem transverselyIsotopic_iff_positiveMarkovEquiv_proved {n m k k' : ℕ}
    (β : Braid.BraidGroup n) (β' : Braid.BraidGroup m)
    (X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k')
    (hX : X.IsTransverse) (hX' : X'.IsTransverse) (hβ : X.RepresentsBraid β)
    (hβ' : X'.RepresentsBraid β') :
    (∃ h : k = k', (h ▸ X).TransverselyIsotopic X') ↔
      Braid.PositiveMarkovEquiv ⟨n, β⟩ ⟨m, β'⟩ := by
  refine ⟨fun ⟨hk, hiso⟩ => ?_, transverselyIsotopic_of_positiveMarkovEquiv hX hX' hβ hβ'⟩
  subst hk
  obtain ⟨σ, F, hF, hF0, hF1, hT⟩ := hiso
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- without components there are no strands
    obtain ⟨w, C, -, -, rfl, ⟨f, hC⟩, -⟩ := hβ
    obtain ⟨w', C', -, -, rfl, ⟨f', hC'⟩, -⟩ := hβ'
    obtain rfl : n = 0 := by
      by_contra h
      obtain ⟨c, -, -⟩ := hC.1 ⟨0, Nat.pos_of_ne_zero h⟩
      exact c.elim0
    obtain rfl : m = 0 := by
      by_contra h
      obtain ⟨c, -, -⟩ := hC'.1 ⟨0, Nat.pos_of_ne_zero h⟩
      exact c.elim0
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    obtain rfl : w' = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    exact Relation.EqvGen.refl _
  have h₀ : (F 0).RepresentsBraid β := by
    obtain ⟨w, C, σ', G, hw, hC, hG, hG0, hG1, hB⟩ := hβ
    refine ⟨w, C, σ⁻¹ * σ', G, hw, hC, hG, ?_, hG1, hB⟩
    rw [hG0, hF0, reindex_reindex, mul_inv_cancel_left]
  have h₁ : (F 1).RepresentsBraid β' := hF1 ▸ hβ'
  have hax : ∀ {r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {γ : Braid.BraidGroup r},
      L.RepresentsBraid γ → L.IsClosedBraidAboutAxis := fun {r L γ} h i t => by
    obtain ⟨w, C, σ', G, -, -, -, hG0, -, hB⟩ := h
    have hG0i : G 0 (σ'.symm i) = L i := by
      rw [hG0]
      exact congrArg L (σ'.apply_symm_apply i)
    simpa only [hG0i] using hB 0 (σ'.symm i) t
  obtain ⟨Q, hQc, hQ, hend⟩ := exists_isotopy_polygons F hF hT (hax h₀) (hax h₁)
  obtain ⟨hQ0, hb0⟩ := hend 0 (Or.inl rfl)
  obtain ⟨hQ1, hb1⟩ := hend 1 (Or.inr rfl)
  obtain ⟨R, R', hR, hR', hE⟩ := PolyLink.tSameClass_of_contFamily Braid.posBraidsEquiv_tMarkovRel
    hQc hQ (fun e he => (hQ0.positive e he).ne') fun e he => (hQ1.positive e he).ne'
  obtain rfl := hQ0.positive.eq_of_tResolves hR
  obtain rfl := hQ1.positive.eq_of_tResolves hR'
  obtain ⟨x, hx⟩ := Braid.exists_lBraids hk hQ0.embedded hQ0.positive
  obtain ⟨y, hy⟩ := Braid.exists_lBraids hk hQ1.embedded hQ1.positive
  exact Relation.EqvGen.trans _ _ _ (hb0 β _ h₀ hx.braids)
    (Relation.EqvGen.trans _ _ _ (hE.2.2 _ _ hx.braids hy.braids)
      (Relation.EqvGen.symm _ _ (hb1 β' _ h₁ hy.braids)))

end Knot.Link

end
