import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict

/-!
# Restriction of framed families

A framed family is pulled back along a continuous map of parameters and cut to a finer grid.  Each
member of the result is a relatively open piece of a member of the family, so cutting creates no
compact piece.

## Main definitions

* `CobordismLow.DimensionOne.restrictFramed`: the restricted framed family.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
  (σ : StructuredFamily (framingStructure 1) m k b)
  (c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
  (J : IntervalGrid k' a.len) (h : J.Refines σ.family.intervals c)

/-- The points of a restricted family are those over the box above points of the family. -/
theorem mem_total_restrict {p : Point 1 a.len} :
    p ∈ (σ.family.restrict c J h).total ↔
      timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.family.total := by
  simp only [BordismFamily.total, mem_iUnion]
  exact ⟨fun ⟨β, hb, hp⟩ ↦ ⟨hb, β, hp⟩, fun ⟨hb, β, hp⟩ ↦ ⟨β, hb, hp⟩⟩

/-- A framed family pulled back along a map of parameters and cut to a finer grid. -/
noncomputable def restrictFramed : StructuredFamily (framingStructure 1) m k' a :=
  have hmem : ∀ p ∈ (σ.family.restrict c J h).total, (p.1, c p.2) ∈ σ.family.total :=
    fun _ hp ↦ ((mem_total_restrict σ c J h).1 hp).2
  let φ : Framing σ.family.total := σ.str
  let ψ : Framing (σ.family.restrict c J h).total :=
    { vec := fun p ↦ φ.vec ⟨_, hmem p.1 p.2⟩
      continuous_vec := φ.continuous_vec.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          (c.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
      linearIndependent := fun _ ↦ φ.linearIndependent _
      span_eq := fun p ↦ by
        refine (φ.span_eq ⟨_, hmem p.1 p.2⟩).trans (verticalTangent_eq_of_eventually ?_).symm
        exact (((J.isOpen_box.preimage continuous_timeParam).eventually_mem
          ((mem_total_restrict σ c J h).1 p.2).1).mono fun q hq ↦
            (mem_total_restrict σ c J h).trans (and_iff_right hq)) }
  ⟨σ.family.restrict c J h, ψ⟩

/-- A member of a restricted family is the part over the box of a member of the family. -/
theorem memberAt_restrictFramed (s : Canon.TopologicalSimplex a.len) :
    memberAt (restrictFramed σ c J h).family s =
      {e | (e.2, s) ∈ J.box} ∩ memberAt σ.family (c s) :=
  Set.ext fun _ ↦ mem_total_restrict σ c J h

/-- A restricted family pulled back along a map of simplices is a restricted family. -/
theorem reindex_restrictFramed {a' : SimplexCategory} (f : a' ⟶ a)
    (h' : (J.reindex (fun _ ↦ OrderHom.id) f).Refines σ.family.intervals
      (c.comp (Canon.TopologicalSimplex.map f))) :
    (restrictFramed σ c J h).reindex some (fun _ ↦ OrderHom.id) f =
      restrictFramed σ (c.comp (Canon.TopologicalSimplex.map f))
        (J.reindex (fun _ ↦ OrderHom.id) f) h' := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    ⟨?_, fun hp ↦ ⟨hp.1, β, rfl, ?_, hp.2⟩⟩)) fun p hp hp' ↦ rfl
  · rintro ⟨hbox, β', hβ, -, hp⟩
    obtain rfl : β' = β := Option.some_injective _ hβ
    exact ⟨hbox, hp⟩
  · exact J.mapsTo_box_reindex (fun _ ↦ OrderHom.id) f (x := timeParam p) hp.1

/-- Restricting a family pulled back along a map of simplices restricts the family. -/
theorem restrictFramed_reindex {b' : SimplexCategory}
    (τ : StructuredFamily (framingStructure 1) m k b') (f : b ⟶ b')
    (h : J.Refines (τ.family.intervals.reindex (fun _ ↦ OrderHom.id) f) c)
    (h' : J.Refines τ.family.intervals ((Canon.TopologicalSimplex.map f).comp c)) :
    restrictFramed (τ.reindex some (fun _ ↦ OrderHom.id) f) c J h =
      restrictFramed τ ((Canon.TopologicalSimplex.map f).comp c) J h' := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    ⟨?_, fun hp ↦ ⟨hp.1, h.mapsTo_box (q := timeParam p) hp.1, β, rfl, hp.2⟩⟩))
    fun p hp hp' ↦ rfl
  rintro ⟨hbox, -, β', hβ, hp⟩
  obtain rfl : β' = β := Option.some_injective _ hβ
  exact ⟨hbox, hp⟩

/-- Restricting creates no compact piece. -/
theorem HasNoCompactPiece.restrictFramed {σ : StructuredFamily (framingStructure 1) m k b}
    (hσ : HasNoCompactPiece σ.family)
    {c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)}
    {J : IntervalGrid k' a.len} (h : J.Refines σ.family.intervals c) :
    HasNoCompactPiece (DimensionOne.restrictFramed σ c J h).family := fun s U hU hc ↦ by
  rw [memberAt_restrictFramed, ← inter_assoc] at hc ⊢
  exact hσ _ _ (hU.inter (J.isOpen_box.preimage (continuous_snd.prodMk continuous_const))) hc

end CobordismLow.DimensionOne
