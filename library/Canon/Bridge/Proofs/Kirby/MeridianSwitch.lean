/-
A crossing switched over a zero-framed meridian, read on links of period `2π`.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.MoveTranslation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Switch

/-!
# Switching a crossing of a plane diagram over a meridian

The switch of a crossing over a zero-framed meridian of framed links of period one is read on
integer-framed links of period `2π`, their plane diagrams and their Kirby equivalence in the
sphere.

## Main results

* `Kirby.equivalent_of_isKirbyEquivalent`
* `Kirby.exists_switch_over_meridian`
-/

noncomputable section

open scoped Manifold
open Real Set Function Metric

namespace Canon.Link

/-- Meridians only depend on the curves of a link. -/
theorem IsMeridian.congr {M₁ M₂ : Canon.Link} {i : Fin M₁.numComponents} {c : ℝ → _}
    (h : M₁.IsMeridian i c) (e : Fin M₁.numComponents ≃ Fin M₂.numComponents)
    (hc : ∀ k, M₂.curve (e k) = M₁.curve k) : M₂.IsMeridian (e i) c := by
  obtain ⟨η, hη, hr⟩ := h
  refine ⟨η, ⟨hη.smooth, hη.immersed, hη.injOn, by simpa only [hc] using hη.crosses,
    fun z hz hz0 hm => hη.avoids z hz hz0 ?_⟩, hr⟩
  obtain ⟨k, x, hx⟩ := mem_iUnion.1 hm
  obtain ⟨k, rfl⟩ := e.surjective k
  exact mem_iUnion.2 ⟨k, x, hc k ▸ hx⟩

end Canon.Link

namespace Kirby

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Kirby equivalent framed links of period one give equivalent integer-framed links of the
sphere, whatever the numberings of their components. -/
theorem equivalent_of_isKirbyEquivalent {F G : Canon.SpatialFramedLink}
    (h : F.IsKirbyEquivalent G) {m n : ℕ} (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) :
    Equivalent (Knot.IntFramedLink.ofPeriodOne F a).toSphere
      (Knot.IntFramedLink.ofPeriodOne G b).toSphere := by
  refine eqvGen_toSphere (x := ⟨m, _⟩) (y := ⟨n, _⟩) (?_ : Relation.EqvGen _ _ _)
  induction h generalizing m n with
  | rel x y h =>
    rcases h with h | h
    · exact .rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented h a b))
    · exact h.eqvGen_isMove a b
  | refl x =>
    exact .rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented
      (Canon.SpatialFramedLink.isIsotopic_refl x).isIsotopicUnoriented a b))
  | symm x y _ ih => exact .symm _ _ (ih b a)
  | trans x y z _ _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ a (Equiv.refl _)) (ih₂ (Equiv.refl _) b)

/-- At a crossing of the diagram of a link the branch `b` passes to the other side of the branch
`a` over a zero-framed meridian of `a`: every other height at a crossing is kept, and only the
framing number of `a` may change, when `a = b`. -/
theorem exists_switch_over_meridian {n : ℕ} {L : Knot.Link (𝓡 3) E n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L) {a b : Fin n} {s t : ℝ}
    (hst : D a s = D b t) (hne : ¬ Diagram.SameParam a b s t) (g : Fin n → ℤ) :
    ∃ (L' : Knot.Link (𝓡 3) E n) (D' : Diagram.PlaneDiagram n),
      D'.IsProjectionOf L' ∧ (∀ i u, D' i u = D i u) ∧
      (∀ i u, L' i u 0 = L i u 0 ∧ L' i u 1 = L i u 1) ∧
      (∀ i u, D i u ∈ D.crossings → ¬ Diagram.SameParam i b u t → L' i u 2 = L i u 2) ∧
      (L' b t 2 - L a s 2) * (L b t 2 - L a s 2) < 0 ∧
      ∀ {m : ℕ} (K : Knot.IntFramedLink (𝓡 3) E m) (e : Option (Fin n) ≃ Fin m),
        (∀ k, range (K.toLink (e (some k))) = range (L k) ∧ K.framing (e (some k)) = g k) →
        L.toPeriodOne.IsMeridian a (fun u => K.toLink (e none) (2 * π * u)) →
        K.framing (e none) = 0 →
        ∃ (g' : Fin n → ℤ) (m' : ℕ) (K' : Knot.IntFramedLink (𝓡 3) E m')
          (e' : Option (Fin n) ≃ Fin m'),
          (∀ k, k ≠ b → g' k = g k) ∧ (b ≠ a → g' b = g b) ∧
          (∀ k, range (K'.toLink (e' (some k))) = range (L' k) ∧
            K'.framing (e' (some k)) = g' k) ∧
          L'.toPeriodOne.IsMeridian a (fun u => K'.toLink (e' none) (2 * π * u)) ∧
          K'.framing (e' none) = 0 ∧ Equivalent K.toSphere K'.toSphere := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set M := L.toPeriodOne with hM
  have hgen : M.IsGeneric := hD.isGeneric_toPeriodOne
  have hval : ∀ (i : Fin n) (u : ℝ), L i (2 * π * (u / (2 * π))) = L i u := fun i u => by
    rw [mul_div_cancel₀ u hp.ne']
  have hne' : ¬ Canon.SameParam (a, s / (2 * π)) (b, t / (2 * π)) := by
    rintro ⟨hab, k, hk⟩
    exact hne ⟨hab, -k, by field_simp at hk; push_cast; linear_combination -hk⟩
  have hs : M.shadow a (s / (2 * π)) = M.shadow b (t / (2 * π)) :=
    (Diagram.shadow_eq_shadow_iff hD).2 (by
      rwa [mul_div_cancel₀ s hp.ne', mul_div_cancel₀ t hp.ne'])
  obtain ⟨f, hf, hper, hsep, hkeep, hswap, hkirby⟩ :=
    Canon.SpatialFramedLink.exists_switch hgen hne' hs g
  set M' := M.withHeight hgen f hf hper hsep
  let L' : Knot.Link (𝓡 3) E n := Knot.Link.ofPeriodOne M' (Equiv.refl (Fin n))
  have hM' : L'.toPeriodOne = M' := Knot.Link.toPeriodOne_ofPeriodOne M'
  have hL' : ∀ i u, L' i u =
      !₂[L i u 0, L i u 1, f i (u / (2 * π))] := fun i u => by
    show !₂[L i (2 * π * ((2 * π)⁻¹ * u)) 0, L i (2 * π * ((2 * π)⁻¹ * u)) 1,
      f i ((2 * π)⁻¹ * u)] = _
    rw [mul_inv_cancel_left₀ hp.ne', inv_mul_eq_div]
  have hxy : ∀ i u, L' i u 0 = L i u 0 ∧ L' i u 1 = L i u 1 := fun i u => by
    simp [hL']
  have hz : ∀ i u, L' i u 2 = f i (u / (2 * π)) := fun i u => by
    simp [hL']
  have hgen' : L'.toPeriodOne.IsGeneric := by
    rw [hM']
    exact Canon.Link.isGeneric_withHeight ..
  obtain ⟨D', hD'⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hgen'
  refine ⟨L', D', hD', fun i u => ?_, hxy, fun i u hu hib => ?_, ?_, fun {m} K e hK hmer hK0 => ?_⟩
  · rw [hD'.1, hD.1]
    simp [Diagram.vertProj, (hxy i u).1, (hxy i u).2]
  · rw [hz, hkeep i (u / (2 * π))]
    · show L i (2 * π * (u / (2 * π))) 2 = _
      rw [hval]
    · exact (Diagram.isDoublePoint_toPeriodOne_iff hD i _).2
        (by rwa [mul_div_cancel₀ u hp.ne'])
    · rintro ⟨rfl, k, hk⟩
      exact hib ⟨rfl, k, by field_simp at hk; linear_combination hk⟩
  · rw [hz]
    simpa [M, hval] using hswap
  · obtain ⟨F, e₀, hF⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne K
    have hcurve : ∀ j u, F.curve (e₀ j) u = K.toLink j (2 * π * u) := fun j u => by
      rw [← hF]
      show _ = F.curve (e₀ j) ((2 * π)⁻¹ * (2 * π * u))
      rw [inv_mul_cancel_left₀ hp.ne']
    have hsurj : Function.Surjective fun u : ℝ => 2 * π * u := fun y =>
      ⟨y / (2 * π), mul_div_cancel₀ y hp.ne'⟩
    have hnum : ∀ j, F.framingNumber (e₀ j) = K.framing j := fun j => by
      rw [← hF, Knot.IntFramedLink.ofPeriodOne_framing]
    have hF' : F.IsRinged L.toPeriodOne a g 0 := by
      refine ⟨e.trans e₀, fun k => ⟨?_, (hnum _).trans (hK k).2⟩, ?_, (hnum _).trans hK0⟩
      · have h1 : range (F.curve (e₀ (e (some k)))) = range (K.toLink (e (some k))) :=
          (congrArg range (funext (hcurve (e (some k))))).trans
            (hsurj.range_comp (K.toLink (e (some k))))
        exact h1.trans ((hK k).1.trans (hsurj.range_comp (L k)).symm)
      · exact (congrArg (L.toPeriodOne.IsMeridian a) (funext (hcurve (e none)))).mpr hmer
    obtain ⟨g', F', hoff, hb, hring, heq⟩ := hkirby F hF'
    obtain ⟨e₁, he₁, hmer', h0⟩ := hring
    refine ⟨g', _, Knot.IntFramedLink.ofPeriodOne F' (Equiv.refl _), e₁, hoff, hb,
      fun k => ⟨?_, (he₁ k).2⟩, ?_, h0, ?_⟩
    · have hsurj' : Function.Surjective fun u : ℝ => (2 * π)⁻¹ * u := fun y =>
        ⟨2 * π * y, inv_mul_cancel_left₀ hp.ne' y⟩
      exact (hsurj'.range_comp (F'.curve (e₁ (some k)))).trans
        ((he₁ k).1.trans (hsurj'.range_comp (M'.curve k)).symm)
    · have := hmer'.congr (M₂ := L'.toPeriodOne) (Equiv.refl (Fin n)) fun k => funext fun u =>
        congrArg (M'.curve k) (inv_mul_cancel_left₀ hp.ne' u)
      exact (congrArg (L'.toPeriodOne.IsMeridian (Equiv.refl (Fin n) a)) (funext fun u =>
        congrArg (F'.curve (e₁ none)) (inv_mul_cancel_left₀ hp.ne' u))).mpr this
    · rw [← hF]
      exact equivalent_of_isKirbyEquivalent heq e₀ (Equiv.refl _)

end Kirby

end
