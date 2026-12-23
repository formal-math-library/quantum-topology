/-
A crossing change in front of a zero-framed meridian is a Kirby equivalence: proof.
-/
import Canon.Bridge.Proofs.Kirby.FibreMeridian
import Canon.Kirby.CrossingSwitch.Statements

/-!
# Proof of the crossing change across a zero-framed meridian

The switch on links of period one gives some framed link of the new kind; it is isotopic to the
one whose meridian is a fibre circle of a tube.
-/

noncomputable section

open scoped Manifold
open Real Set Function

namespace Kirby

/-- A crossing switches across a zero-framed meridian within the Kirby class.

Route: the strand `b` is slid over the meridian of `a` in a chart at the crossing
(`exists_switch_over_meridian`); meridians of the same component are isotopic in the complement
of the link (`isotopicB_of_ringed`), so the meridian may be taken to be a fibre circle of a tube
(`Knot.Link.exists_isMeridianCircle_snoc`); moves are read in the sphere through stereographic
projection. -/
theorem exists_crossingSwitch_equivalent_proved {n : ℕ}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
    (hD : D.IsProjectionOf M) {a b : Fin n} {s u : ℝ} (hsu : D a s = D b u)
    (hne : ¬(a = b ∧ ∃ k : ℤ, s - u = k * (2 * Real.pi))) (g : Fin n → ℤ) :
    ∃ (M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D' : Diagram.PlaneDiagram n),
      D'.IsProjectionOf M' ∧ (∀ k t, D' k t = D k t) ∧
      (∀ k t, D k t ∈ D.crossings → D k t ≠ D a s → M' k t 2 = M k t 2) ∧
      (M' b u 2 - M' a s 2) * (M b u 2 - M a s 2) < 0 ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1),
        (∀ (k : Fin n) (t : ℝ), L.toLink k.castSucc t = M k t) →
        M.IsMeridianCircle a (Set.range (L.toLink (Fin.last n))) →
        (∀ k : Fin n, L.framing k.castSucc = g k) → L.framing (Fin.last n) = 0 →
        ∃ (g' : Fin n → ℤ) (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
          (∀ k, ¬(k = a ∧ a = b) → g' k = g k) ∧
          (∀ (k : Fin n) (t : ℝ), L'.toLink k.castSucc t = M' k t) ∧
          M'.IsMeridianCircle a (Set.range (L'.toLink (Fin.last n))) ∧
          (∀ k : Fin n, L'.framing k.castSucc = g' k) ∧ L'.framing (Fin.last n) = 0 ∧
          Equivalent L.toSphere L'.toSphere := by
  obtain ⟨M', D', hD', hshadow, -, hkeep, hswap, hK⟩ :=
    exists_switch_over_meridian hD hsu hne g
  have ha : M' a s 2 = M a s 2 := hkeep a s ⟨a, b, s, u, rfl, hsu.symm, hne⟩ hne
  refine ⟨M', D', hD', hshadow, fun k t hk hka => hkeep k t hk fun hkb => hka ?_, by rwa [ha],
    fun L hL hmer hg hL0 => ?_⟩
  · rw [hsu]
    exact D.apply_eq_of_sameParam hkb
  let e : Option (Fin n) ≃ Fin (n + 1) := finSuccEquivLast.symm
  have he : ∀ k, e (some k) = k.castSucc := finSuccEquivLast_symm_some
  have he0 : e none = Fin.last n := finSuccEquivLast_symm_none
  obtain ⟨g', m', K', e', hoff, hb, hK', hmer', hK0', heq⟩ := hK L e
    (fun k => ⟨by rw [he, funext (hL k)], by rw [he, hg]⟩)
    (by rw [he0]; exact hmer.isMeridian) (by rw [he0, hL0])
  obtain ⟨N, hN, hNmer⟩ := M'.exists_isMeridianCircle_snoc a
  let L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) :=
    ⟨N, Fin.snoc (α := fun _ => ℤ) g' 0⟩
  have hiso : K'.IsotopicB L' := isotopicB_of_ringed e' e hK' hmer' hK0'
    (fun k => ⟨by rw [he, funext (hN k)], by rw [he]; simp [L']⟩)
    (by rw [he0]; exact hNmer.isMeridian) (by rw [he0]; simp [L'])
  refine ⟨g', L', fun k hk => ?_, hN, hNmer, fun k => by simp [L'], by simp [L'],
    .trans _ _ _ heq (.rel _ _ (.inl (Knot.IntFramedLink.isotopicB_toSphere.2 hiso)))⟩
  by_cases hkb : k = b
  · exact hkb ▸ hb fun hba => hk ⟨hkb.trans hba, hba.symm⟩
  · exact hoff k hkb

end Kirby

end
