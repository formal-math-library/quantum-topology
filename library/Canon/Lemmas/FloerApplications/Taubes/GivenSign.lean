/-
Signs of currents through framings that are positive on translation.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# Signs of currents through framings that are positive on translation

The sign of a current compares the coherent orientation of the normal operator with the direction
of translation.  The same signs come from a framing that is positive on translation: followed by the
framings of the negative ends, it is carried with the sign of the current to a complex framing
followed by those of the positive ends.  For signs are bilinear: where the coherent orientation is
the opposite one, its equation is reversed.

## Main definitions

* `FarFloer.Taubes.EndLabels.CarriesWithSign d neg pos b c σ`: the framing `b` with the negative
  ends is carried to `c` with the positive ends, with the sign `σ`.

## Main results

* `FarFloer.Taubes.isCoherentOrientation_iff`, `FarFloer.Taubes.isGivenSign_iff`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ι : Type*} {u : ι → Parametrisation M} (d : OrientationData α J) (lab : EndLabels u)

/-- The labels are those of the ends, `neg` lists the negative ends and `pos` the positive ones,
each in the order of the data. -/
def EndLabels.IsOrderedLabelling (neg pos : List (Σ k, (u k).Domain)) : Prop :=
  lab.IsLabelling d ∧ lab.IsListing d (-1) neg ∧ lab.IsListing d 1 pos

/-- The border `b` followed by the framings of the ends in `L`, in their order, carried `shift`
later in time. -/
def EndLabels.withEnds (b : Border (SectionAlong u) (FormAlong u))
    (L : List (Σ k, (u k).Domain)) (shift : ℝ) : Border (SectionAlong u) (FormAlong u) :=
  L.foldl (fun b e => b.append (lab.endBorder d e shift)) b

variable (α J u) in
/-- Every equation of the border is positive on the translation of the curves. -/
def IsPositiveOnTranslation (b : Border (SectionAlong u) (FormAlong u)) : Prop :=
  ∀ i, 0 < b.Q (translationField α J u) i

variable (α J u) in
/-- The border has no unknown and one equation, positive on translation, and frames the normal
operator. -/
def IsTranslationBorder (b : Border (SectionAlong u) (FormAlong u)) : Prop :=
  b.m = 0 ∧ b.n = 1 ∧
    b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u) ∧
    IsPositiveOnTranslation α J u b

/-- For all large `T` the border `b`, followed by the framings of the negative ends at time `-T`, is
carried with the sign `σ` to `c`, followed by those of the positive ends at time `T`. -/
def EndLabels.CarriesWithSign (neg pos : List (Σ k, (u k).Domain))
    (b c : Border (SectionAlong u) (FormAlong u)) (σ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀,
    TransportSign (fun r => normalOperator α J u (lab.switchFunction T r))
      (normalSections α J u) (normalTargets α J u) (normalForms u)
      (lab.withEnds d b neg (-T)) (lab.withEnds d c pos T) σ

variable {d lab}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The admitted forms on sections are closed under change of sign. -/
theorem neg_mem_normalForms {q : SectionAlong u → ℝ} (hq : q ∈ normalForms u) :
    (fun η => -q η) ∈ normalForms u := by
  obtain ⟨k, z, hz, w, rfl⟩ := hq
  exact ⟨k, z, hz, -w, rfl⟩

/-- Reversing an equation of a border followed by ends. -/
theorem exists_withEnds_negRow (b : Border (SectionAlong u) (FormAlong u)) (i : Fin b.n)
    (L : List (Σ k, (u k).Domain)) (T : ℝ) :
    ∃ k, lab.withEnds d (b.negRow i) L T = (lab.withEnds d b L T).negRow k := by
  induction L generalizing b with
  | nil => exact ⟨i, rfl⟩
  | cons e L ih =>
    obtain ⟨k, hk⟩ := Border.negRow_append b (lab.endBorder d e T) i
    simp only [EndLabels.withEnds, List.foldl_cons] at ih ⊢
    rw [hk]
    exact ih _ k

/-- Reversing an equation of the first border reverses the sign. -/
theorem EndLabels.CarriesWithSign.negRow {neg pos : List (Σ k, (u k).Domain)}
    {b c : Border (SectionAlong u) (FormAlong u)} {σ : ℤ} (h : lab.CarriesWithSign d neg pos b c σ)
    (i : Fin b.n) : lab.CarriesWithSign d neg pos (b.negRow i) c (-σ) := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨k, hk⟩ := exists_withEnds_negRow (d := d) (lab := lab) b i neg (-T)
  obtain ⟨-, F, hF⟩ := (h T hT).1 0 ⟨le_rfl, zero_le_one⟩
  rw [hk]
  exact (h T hT).negRow_left (fun _ => neg_mem_normalForms) (hF ▸ F.zero_mem)
    (fun a ha a' ha' => by rw [← hF] at ha ha' ⊢; exact F.sub_mem ha ha') k

/-- **Coherent orientations** through labels and lists. -/
theorem isCoherentOrientation_iff {b : Border (SectionAlong u) (FormAlong u)} :
    IsCoherentOrientation d u b ↔
      (∀ k, (u k).IsCurve α J) ∧
      (∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) ∧
      Even b.m ∧ b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
        (normalForms u) ∧
      ∃ (lab : EndLabels u) (neg pos : List (Σ k, (u k).Domain))
        (c : Border (SectionAlong u) (FormAlong u)),
        lab.IsOrderedLabelling d neg pos ∧ IsComplexNormalFraming α J u c ∧
          lab.CarriesWithSign d neg pos b c 1 := by
  constructor
  · rintro ⟨h1, h2, h3, lab, neg, pos, c, h4, h5, h6, h7, h8⟩
    exact ⟨fun k => (h1 k).1, fun k => (h1 k).2, h2, h3, lab, neg, pos, c, ⟨h4, h5, h6⟩, h7,
      eventually_atTop.1 h8⟩
  · rintro ⟨h1, h1', h2, h3, lab, neg, pos, c, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨fun k => ⟨h1 k, h1' k⟩, h2, h3, lab, neg, pos, c, h4, h5, h6, h7, eventually_atTop.2 h8⟩

/-- **The signs that choices give**, through framings that are positive on translation. -/
theorem isGivenSign_iff {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {σ : ℤ} :
    IsGivenSign d p m 𝒞 σ ↔ IsUnit σ ∧ ∃ u : ↥𝒞.support → Parametrisation M,
      Parametrises α J p m 𝒞 u ∧
      (∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) ∧
      ∃ (lab : EndLabels u) (neg pos : List (Σ k, (u k).Domain))
        (b c : Border (SectionAlong u) (FormAlong u)),
        lab.IsOrderedLabelling d neg pos ∧
          IsTranslationBorder α J u b ∧ IsComplexNormalFraming α J u c ∧
          lab.CarriesWithSign d neg pos b c σ := by
  have hneg {u : ↥𝒞.support → Parametrisation M} {b : Border (SectionAlong u) (FormAlong u)}
      (i : Fin b.n) (hn : b.n = 1) (η : SectionAlong u) (j) : (b.negRow i).Q η j = -b.Q η i := by
    have : Subsingleton (Fin b.n) := hn ▸ inferInstance
    change Fin b.n at j
    obtain rfl := Subsingleton.elim i j
    exact Function.update_self ..
  constructor
  · rintro ⟨hσ, u, b, hu, hb, hm, hn, hQ⟩
    obtain ⟨-, hi, -, hf, lab, neg, pos, c, hl, hc, hg⟩ := isCoherentOrientation_iff.1 hb
    refine ⟨hσ, u, hu, hi, lab, neg, pos, ?_⟩
    rcases Int.isUnit_iff.1 hσ with rfl | rfl
    · exact ⟨b, c, hl, ⟨hm, hn, hf, fun i => by simpa using hQ i⟩, hc, hg⟩
    · let i : Fin b.n := ⟨0, hn ▸ zero_lt_one⟩
      refine ⟨b.negRow i, c, hl, ⟨hm, hn, hf.negRow (fun _ => neg_mem_normalForms) i, fun j => ?_⟩,
        hc, hg.negRow i⟩
      rw [hneg i hn]
      simpa using hQ i
  · rintro ⟨hσ, u, hu, hi, lab, neg, pos, b, c, hl, ⟨hm, hn, hf, hQ⟩, hc, hg⟩
    refine ⟨hσ, u, ?_⟩
    rcases Int.isUnit_iff.1 hσ with rfl | rfl
    · exact ⟨b, hu, isCoherentOrientation_iff.2 ⟨hu.isCurve, hi, ⟨0, hm⟩, hf, lab, neg, pos, c, hl,
        hc, hg⟩, hm, hn, fun i => by simpa using hQ i⟩
    · let i : Fin b.n := ⟨0, hn ▸ zero_lt_one⟩
      refine ⟨b.negRow i, hu, isCoherentOrientation_iff.2 ⟨hu.isCurve, hi, ⟨0, hm⟩,
        hf.negRow (fun _ => neg_mem_normalForms) i, lab, neg, pos, c, hl, hc, ?_⟩, hm, hn,
        fun j => ?_⟩
      · simpa using hg.negRow i
      · rw [hneg i hn]
        simpa using hQ i

end FarFloer.Taubes
