/-
Isotopy of generalized framed links of a punctured surface is an equivalence relation.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Checks.Skein.BandIsotopy

/-!
# Isotopy of generalized framed links is an equivalence relation

The generalized framed links of a punctured surface consist of framed knots and of framed arcs
between punctures.  They are considered up to isotopy through generalized framed links
(`Skein.RogerYang.Link.IsotopicB`), and `Skein.RogerYang.LinkClass` is the quotient by the
equivalence relation which isotopy generates.  Isotopy is itself an equivalence relation, so two
links have the same class exactly when one isotopy joins them.

## Main results

* `Checks.RogerYangIsotopy.isotopicB_equivalence`: isotopy of generalized framed links is an
  equivalence relation.
* `Checks.RogerYangIsotopy.isotopicB_iff`: an isotopy can be made to begin with any given
  presentation of the first link.
* `Checks.RogerYangIsotopy.mk_eq_mk_iff`: two links have the same class exactly when they are
  isotopic.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.RogerYangIsotopy

open Skein RogerYang BandIsotopy

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n n' m m' : ℕ}

/-- A parametrised link is a system of bands whose ends lie over the punctures. -/
theorem isEndedSystem {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) :
    IsEndedSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.fst ⁻¹' V) c a :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- A change of parameters of the rectangle which runs upwards along the ends. -/
def IsUpward (Ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (Ψ (t, s)).2) (Icc (-1) 1)

/-- A change of parameters maps the points of an end to points of one end. -/
theorem apply_end {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectChange Ψ) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    (Ψ (t, 0)).1 ∈ ({0, 1} : Set ℝ) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      Ψ (t, s) = ((Ψ (t, 0)).1, (Ψ (t, s)).2) ∧ (Ψ (t, s)).2 ∈ Icc (-1 : ℝ) 1 := by
  have h0 : ((t, 0) : ℝ × ℝ) ∈ bandRect := end_mem_bandRect ht (by simp)
  refine ⟨(hΨ.end_iff _ h0).2 ht, fun s hs => ?_⟩
  have hs' : ((t, s) : ℝ × ℝ) ∈ bandRect := end_mem_bandRect ht hs
  exact ⟨Prod.ext (hΨ.end_fst hs' h0 rfl ht) rfl, (hΨ.bijOn.mapsTo hs').2⟩

/-- The parametrised generalized framed links form a stable class of presentations. -/
theorem isStable (V : Set Sbar) :
    IsStable (𝓡 2) (Prod.fst ⁻¹' V) (fun c a => IsLinkParam V c a) IsUpward where
  isEndedSystem := isEndedSystem
  clampedBand h _ hl := by
    have h' := (isEndedSystem h).clampedBand hl
    exact ⟨h'.1, h'.2, h'.3, h'.4, h'.5, h'.6, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h'.7⟩
  transition {_ _ _ _ _ a _ a'} h h' j j' Ψ hΨ hΨa t ht s₁ hs₁ s₂ hs₂ hlt := by
    obtain ⟨ht', he⟩ := apply_end hΨ ht
    have hlt' := h.2.2.2.2.2.2.2.1 j t ht hs₁ hs₂ hlt
    simp only at hlt'
    rw [← hΨa _ (end_mem_bandRect ht hs₁), ← hΨa _ (end_mem_bandRect ht hs₂), (he s₁ hs₁).1,
      (he s₂ hs₂).1] at hlt'
    exact ((h'.2.2.2.2.2.2.2.1 j' _ ht').lt_iff_lt (he s₁ hs₁).2 (he s₂ hs₂).2).1 hlt'
  comp {_ _ _ _ c a} h π ρ Φ Ψ hπ hρ hΦ hΨ hQ := by
    have h' := (isEndedSystem h).comp hπ hρ hΦ hΨ
    refine ⟨h'.1, h'.2, h'.3, h'.4, h'.5, h'.6, fun j t ht s hs => ?_, fun j t ht => ?_, h'.7⟩
    · obtain ⟨ht', he⟩ := apply_end (hΨ j) ht
      show (a (ρ j) (Ψ j (t, s))).1 = (a (ρ j) (Ψ j (t, 0))).1
      rw [(he s hs).1, (he 0 (by simp)).1]
      exact (h.2.2.2.2.2.2.1 (ρ j) _ ht' _ (he s hs).2).trans
        (h.2.2.2.2.2.2.1 (ρ j) _ ht' _ (he 0 (by simp)).2).symm
    · obtain ⟨ht', he⟩ := apply_end (hΨ j) ht
      intro s₁ hs₁ s₂ hs₂ hlt
      show (a (ρ j) (Ψ j (t, s₁))).2 < (a (ρ j) (Ψ j (t, s₂))).2
      rw [(he s₁ hs₁).1, (he s₂ hs₂).1]
      exact h.2.2.2.2.2.2.2.1 (ρ j) _ ht' (he s₁ hs₁).2 (he s₂ hs₂).2 (hQ j t ht hs₁ hs₂ hlt)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **Isotopy of generalized framed links is an equivalence relation.** -/
theorem isotopicB_equivalence : Equivalence (Link.IsotopicB (V := V)) where
  refl L := by
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    have := BandJoined.refl (isStable V) h
    rw [← hL] at this
    exact this
  symm h := BandJoined.symm h
  trans h h' := (isStable V).trans h h'

/-- **Isotopies of maps.**  In the source a link is a map, defined on strips and annuli, and an
isotopy is a family of such maps with given first and last member.  The library records the points
of a link only.  Two links are isotopic exactly when every map which presents the first is joined
by a family of such maps to one which presents the second. -/
theorem isotopicB_iff {L L' : Link V} :
    L.IsotopicB L' ↔ ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c a → L.1 = bandSystemSet c a →
      ∃ (C : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (A : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
        IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) C A ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (C u) (A u)) ∧
        C 0 = c ∧ A 0 = a ∧ L'.1 = bandSystemSet (C 1) (A 1) := by
  refine ⟨fun h n m c a hca hL => (isStable V).exists_from hca ?_, fun h => ?_⟩
  · rw [← hL]
    exact h
  · obtain ⟨n, m, c, a, hca, hL⟩ := L.2
    obtain ⟨C, A, hCA, hP, h1, h2, hL'⟩ := h n m c a hca hL
    exact ⟨n, m, C, A, hCA, hP, by rw [h1, h2, hL], hL'⟩

/-- **The isotopy classes.**  Two generalized framed links have the same class exactly when one
isotopy joins them. -/
theorem mk_eq_mk_iff {L L' : Link V} : LinkClass.mk L = LinkClass.mk L' ↔ L.IsotopicB L' :=
  Quot.eq.trans isotopicB_equivalence.eqvGen_iff

end Checks.RogerYangIsotopy
