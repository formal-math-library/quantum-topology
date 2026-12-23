import Canon.Geometry.Manifold.Bordism.OpenClosed.IntervalColours
import Canon.Lemmas.Bordism.IntervalParametrisation

/-!
# The colour pair of an interval of the black boundary is unique

An interval of the black boundary of a coloured open-closed cobordism is assigned at most one
colour pair: two orientation preserving diffeomorphisms from `[0, 1]` onto the interval have
the same end points.

* `OpenClosedCobordism.AssignsColourPair.subset_face`: an interval that is assigned a colour
  pair lies in the black boundary.
* `OpenClosedCobordism.AssignsColourPair.unique`: the colour pair of an interval is unique.
-/

open Set

namespace OpenClosedCobordism

universe u v

variable {S : Type v}

/-- An interval that is assigned a colour pair lies in the black boundary. -/
theorem AssignsColourPair.subset_face {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b : S} (h : C.AssignsColourPair I a b) : I ⊆ C.faces.face 0 := by
  obtain ⟨⟨x, rfl⟩, -⟩ := h
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- An interval of the black boundary is assigned at most one colour pair. -/
theorem AssignsColourPair.unique {C : OpenClosedCobordism.{u} S} {I : Set C.carrier}
    {a b a' b' : S} (h : C.AssignsColourPair I a b) (h' : C.AssignsColourPair I a' b') :
    a = a' ∧ b = b' := by
  have hI := h.subset_face
  obtain ⟨-, φ, ψ, hφ, hφI, hψ, hψφ, ho, h₁, h₀, rfl, rfl⟩ := h
  obtain ⟨-, φ', ψ', hφ', hφ'I, hψ', hψ'φ', ho', h₁', h₀', rfl, rfl⟩ := h'
  obtain ⟨e0, e1⟩ :=
    endpoints_eq_of_parametrisations hI hφ hφI hψ hψφ ho hφ' hφ'I hψ' hψ'φ' ho'
  have k1 : (⟨φ 1, h₁⟩ : C.faces.face 1) = ⟨φ' 1, h₁'⟩ := Subtype.ext e1.symm
  have k0 : (⟨φ 0, h₀⟩ : C.faces.face 1) = ⟨φ' 0, h₀'⟩ := Subtype.ext e0.symm
  exact ⟨by rw [k1], by rw [k0]⟩

end OpenClosedCobordism
