/-
The Euler characteristic of a set that is a product near a level.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue

/-!
# Cutting a set along a level

A subset of `Y × ℝ` that is a product near some level is cut there into the part below and the part
above, which meet in the slice.  Its Euler characteristic is the sum of those of the two parts minus
that of the slice.  This applies to a stack of two surfaces, to single components of it, and to
surfaces that are vertical near the bottom or the top.

## Main results

* `ComparisonTheorems.WehrliEmbedded.eulerCharacteristic_cut`
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {Y : Type} [TopologicalSpace Y] {X : Set (Y × ℝ)} {Γ : Set Y}

/-- The part of a subset of `Y × ℝ` up to a level is a deformation retract of the part below a
higher level, if the set is a product between the two levels. -/
theorem nonempty_homotopyEquiv_below {c d : ℝ}
    (hX : ∀ z t, c ≤ t → t < d → ((z, t) ∈ X ↔ z ∈ Γ)) (hcd : c < d) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(X ∩ {p | p.2 < d}) ↥(X ∩ {p | p.2 ≤ c})) := by
  have key : ∀ p ∈ X ∩ {p | p.2 < d}, ∀ s : unitInterval,
      (p.1, (1 - (s : ℝ)) * min p.2 c + s * p.2) ∈ X ∩ {p | p.2 < d} := by
    rintro ⟨z, t⟩ ⟨hp, ht⟩ s
    have ht : t < d := ht
    rcases le_total t c with h | h
    · have e : (1 - (s : ℝ)) * min t c + s * t = t := by rw [min_eq_left h]; ring
      show (z, (1 - (s : ℝ)) * min t c + s * t) ∈ _
      rw [e]
      exact ⟨hp, ht⟩
    · have e : (1 - (s : ℝ)) * min t c + s * t = c + s * (t - c) := by rw [min_eq_right h]; ring
      have h1 : c ≤ c + s * (t - c) := by nlinarith [s.2.1]
      have h2 : c + s * (t - c) ≤ t := by nlinarith [s.2.2]
      show (z, (1 - (s : ℝ)) * min t c + s * t) ∈ _
      rw [e]
      exact ⟨(hX z _ h1 (h2.trans_lt ht)).2 ((hX z t h ht).1 hp), h2.trans_lt ht⟩
  have k0 : ∀ p ∈ X ∩ {p | p.2 < d}, (p.1, min p.2 c) ∈ X ∩ {p | p.2 ≤ c} := fun p hp =>
    ⟨by simpa using (key p hp 0).1, min_le_right p.2 c⟩
  have k1 : ∀ p ∈ X ∩ {p | p.2 ≤ c}, p ∈ X ∩ {p | p.2 < d} := fun p hp =>
    ⟨hp.1, lt_of_le_of_lt hp.2 hcd⟩
  let f : C(↥(X ∩ {p | p.2 < d}), ↥(X ∩ {p | p.2 ≤ c})) :=
    ⟨fun p => ⟨_, k0 p p.2⟩, by fun_prop⟩
  let g : C(↥(X ∩ {p | p.2 ≤ c}), ↥(X ∩ {p | p.2 < d})) := ⟨fun p => ⟨p, k1 p p.2⟩, by fun_prop⟩
  refine ⟨⟨f, g, ⟨⟨⟨fun x => ⟨_, key _ x.2.2 x.1⟩, by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩, ?_⟩⟩
  · exact Subtype.ext (Prod.ext rfl (by simp [f, g]))
  · exact Subtype.ext (Prod.ext rfl (by simp))
  · have : f.comp g = ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (min_eq_left p.2.2))
    rw [this]

/-- The part of a subset of `Y × ℝ` from a level on is a deformation retract of the part above a
lower level, if the set is a product between the two levels. -/
theorem nonempty_homotopyEquiv_above {c d : ℝ}
    (hX : ∀ z t, d < t → t ≤ c → ((z, t) ∈ X ↔ z ∈ Γ)) (hdc : d < c) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(X ∩ {p | d < p.2}) ↥(X ∩ {p | c ≤ p.2})) := by
  let r : Y × ℝ ≃ₜ Y × ℝ := (Homeomorph.refl Y).prodCongr (Homeomorph.neg ℝ)
  have hr : ∀ p, r p = (p.1, -p.2) := fun p => rfl
  obtain ⟨e⟩ := nonempty_homotopyEquiv_below (X := r ⁻¹' X) (Γ := Γ) (c := -c) (d := -d)
    (fun z t h h' => hX z (-t) (by linarith) (by linarith)) (by linarith)
  have e1 : ↥(X ∩ {p | d < p.2}) ≃ₜ ↥(r ⁻¹' X ∩ {p | p.2 < -d}) := r.sets (by
    ext p
    simp [hr])
  have e2 : ↥(X ∩ {p | c ≤ p.2}) ≃ₜ ↥(r ⁻¹' X ∩ {p | p.2 ≤ -c}) := r.sets (by
    ext p
    simp [hr])
  exact ⟨(e1.toHomotopyEquiv.trans e).trans e2.symm.toHomotopyEquiv⟩

/-- **The cut formula for the Euler characteristic.**  A subset `X` of `Y × ℝ` that is near the
level `c` the product of the slice `Γ` with an interval, and whose parts up to the level `c` and
from the level `c` on have homology of finite type, as has the slice, has homology of finite type,
and `χ(X) = χ(X up to c) + χ(X from c on) - χ(Γ)`. -/
theorem eulerCharacteristic_cut {c δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ z t, c - δ < t → t < c + δ → ((z, t) ∈ X ↔ z ∈ Γ)) {N₁ N₂ N₃ : ℕ}
    (h₁ : IsHomologyFinite ↥(X ∩ {p | p.2 ≤ c}) N₁) (h₂ : IsHomologyFinite ↥(X ∩ {p | c ≤ p.2}) N₂)
    (h₃ : IsHomologyFinite Γ N₃) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X =
      eulerCharacteristic ↥(X ∩ {p | p.2 ≤ c}) + eulerCharacteristic ↥(X ∩ {p | c ≤ p.2}) -
        eulerCharacteristic Γ := by
  obtain ⟨e1⟩ := nonempty_homotopyEquiv_below (X := X) (Γ := Γ) (c := c) (d := c + δ)
    (fun z t h h' => hX z t (by linarith) h') (by linarith)
  obtain ⟨e2⟩ := nonempty_homotopyEquiv_above (X := X) (Γ := Γ) (c := c) (d := c - δ)
    (fun z t h h' => hX z t h (by linarith)) (by linarith)
  have e3 : ↥(X ∩ {p | p.2 < c + δ} ∩ {p | c - δ < p.2}) ≃ₜ Γ × Ioo (c - δ) (c + δ) :=
    (Homeomorph.setCongr (by
      ext ⟨z, t⟩
      exact ⟨fun h => ⟨(hX z t h.2 h.1.2).1 h.1.1, h.2, h.1.2⟩,
        fun h => ⟨⟨(hX z t h.2.1 h.2.2).2 h.1, h.2.2⟩, h.2.1⟩⟩)).trans (Homeomorph.Set.prod _ _)
  have := (convex_Ioo (c - δ) (c + δ)).contractibleSpace (nonempty_Ioo.2 (by linarith))
  obtain ⟨f3, χ3⟩ := h₃.prod_of_contractibleSpace (Y := Ioo (c - δ) (c + δ))
  have key := FurtherNotions.isHomologyFinite_of_isOpen (K := X) (N := N₁ + N₂ + N₃)
    (O := {p | p.2 < c + δ}) (W := {p | c - δ < p.2})
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    (fun q _ => (lt_or_ge q.2 (c + δ)).imp_right fun h => by
      show c - δ < q.2
      linarith)
    ((h₁.of_homotopyEquiv e1).mono (by omega)) ((h₂.of_homotopyEquiv e2).mono (by omega))
    ((f3.of_homeomorph e3.symm).mono (by omega))
  refine ⟨⟨_, key.1⟩, ?_⟩
  rw [key.2, eulerCharacteristic_eq_of_homotopyEquiv e1, eulerCharacteristic_eq_of_homotopyEquiv e2,
    eulerCharacteristic_eq_of_homeomorph e3, χ3]

end ComparisonTheorems.WehrliEmbedded
