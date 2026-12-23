import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointNarrow

/-!
# Parts allowed at a step

At a step of a filtration the allowed parts of a bordism are those whose points satisfy a condition
and which are either plain, all their points satisfying a second one, or have one of the given
forms.  This is a property of parts as soon as the conditions are open and the forms are one.

## Main definitions

* `CobordismLow.Tower.siteParts P P₀ F`: the allowed parts.

## Main results

* `CobordismLow.Tower.IsPartProperty.siteParts`, `IsPartProperty.or`: they are properties of parts.
* `CobordismLow.Tower.exists_siteParts_nhds`: allowed neighbourhoods from forms.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord)

variable {n : ℕ} {D : FieldType n}

/-- All points in a set satisfy a condition. -/
def pointParts (P : PointProperty D) : PartProperty D :=
  fun _ _ _ σ W ↦ ∀ p : σ.family.total, p.1 ∈ W → P σ p

/-- The parts allowed at a step: all points satisfy `P`, and all satisfy `P₀` or the part has a
form `F`. -/
def siteParts (P P₀ : PointProperty D) (F : PartProperty D) : PartProperty D :=
  fun _ _ _ σ W ↦ pointParts P σ W ∧ (pointParts P₀ σ W ∨ F σ W)

/-- An open condition at points gives a property of parts. -/
theorem IsPointProperty.isPartProperty {P : PointProperty D} (hP : IsPointProperty P) :
    IsPartProperty (pointParts P) where
  piece hτ W h q hq :=
    (hP.congr (isAlikeAt_of_isPiece hτ q)).2 (h _ hq)
  window := by
    intro m m' k k' a σ x c ρ hw W _ h K _ hK
    obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP.isOpen σ)
    refine ⟨V, hV, fun z hz ↦ ?_, fun p hp ↦ (Set.ext_iff.1 hVP p).1 hp⟩
    obtain ⟨rfl, hzW, hzρ⟩ := hK z hz
    have hmem : (⟨z, ((hw.mem_iff _).1 hzρ).2⟩ : σ.family.total) ∈ {p | P σ p} :=
      (hP.congr (hw.isAlikeAt ⟨_, hzρ⟩)).1 (h ⟨_, hzρ⟩ hzW)
    rw [← hVP] at hmem
    exact hmem

/-- Either of two properties of parts is one. -/
theorem IsPartProperty.or {G G' : PartProperty D} (hG : IsPartProperty G)
    (hG' : IsPartProperty G') : IsPartProperty (fun _ _ _ σ W ↦ G σ W ∨ G' σ W) where
  piece hτ W h := h.imp (hG.piece hτ W) (hG'.piece hτ W)
  window hw W hW h K hK hKW := by
    rcases h with h | h
    · obtain ⟨W', hW', hKW', h'⟩ := hG.window hw W hW h K hK hKW
      exact ⟨W', hW', hKW', Or.inl h'⟩
    · obtain ⟨W', hW', hKW', h'⟩ := hG'.window hw W hW h K hK hKW
      exact ⟨W', hW', hKW', Or.inr h'⟩

variable {P P₀ : PointProperty D} {F : PartProperty D}
  (hP : IsPointProperty P) (hP₀ : IsPointProperty P₀) (hF : IsPartProperty F)
  (hFmono : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (W W' : Set (Point n a.len)),
      IsOpen W' → W' ⊆ W → F σ W → F σ W')

include hP hP₀ hF hFmono in
/-- The parts allowed at a step form a property of parts. -/
theorem IsPartProperty.siteParts : IsPartProperty (siteParts P P₀ F) where
  piece hτ W h :=
    ⟨hP.isPartProperty.piece hτ W h.1, (hP₀.isPartProperty.or hF).piece hτ W h.2⟩
  window hw W hW h K hK hKW := by
    obtain ⟨W₁, hW₁, hK₁, h₁⟩ := hP.isPartProperty.window hw W hW h.1 K hK hKW
    obtain ⟨W₂, hW₂, hK₂, h₂⟩ := (hP₀.isPartProperty.or hF).window hw W hW h.2 K hK hKW
    refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, subset_inter hK₁ hK₂, fun p hp ↦ h₁ p hp.1, ?_⟩
    rcases h₂ with h₂ | h₂
    · exact Or.inl fun p hp ↦ h₂ p hp.2
    · exact Or.inr (hFmono _ _ _ (hW₁.inter hW₂) inter_subset_right h₂)

include hP₀ in
/-- When each point of a member at one parameter which is not plain has a neighbourhood with a
form, each of its points has an allowed neighbourhood. -/
theorem exists_siteParts_nhds {m : ℕ} {k : Fin n → ℕ}
    (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) (hy : ∀ p, P y p) (e : Bordism.Ambient n)
    (he : (e, stdSimplex.vertex 0) ∈ y.family.total)
    (hform : ¬ P₀ y ⟨_, he⟩ →
      ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ F y W) :
    ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ siteParts P P₀ F y W := by
  by_cases h₀ : P₀ y ⟨_, he⟩
  · obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP₀.isOpen y)
    refine ⟨V, hV, ?_, fun p _ ↦ hy p, Or.inl fun p hp ↦ (Set.ext_iff.1 hVP p).1 hp⟩
    have : (⟨_, he⟩ : y.family.total) ∈ {p | P₀ y p} := h₀
    rw [← hVP] at this
    exact this
  · obtain ⟨W, hW, heW, hFW⟩ := hform h₀
    exact ⟨W, hW, heW, fun p _ ↦ hy p, Or.inr hFW⟩

end CobordismLow.Tower
