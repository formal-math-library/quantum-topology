import Canon.DefectTQFT.Orbifold.Theory

/-!
# Decorations are unique

The complexes and the maps of the ends of a decoration are prescribed, and an object is its
complex, a bordism its complex and the two maps of its ends.  So labels have at most one
decoration.

## Main results

* The instance `Subsingleton A.Decoration` for labels `A`.
-/

namespace DefectTQFT

universe u

variable {m : ℕ} {D : DefectData.{u} (m + 1)}

/-- Labels have at most one decoration. -/
instance OrbifoldLabels.Decoration.instSubsingleton (A : OrbifoldLabels D) :
    Subsingleton A.Decoration := by
  have hobj : ∀ {M N : DefectObj D}, M.complex = N.complex → M = N := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  have hbord : ∀ {M N : DefectObj D} {B B' : DefectBordism M N}, B.complex = B'.complex →
      B.inMap = B'.inMap → B.outMap = B'.outMap → B = B' := by
    intro M N B B' hc hi ho
    cases B
    cases B'
    cases hc
    cases hi
    cases ho
    rfl
  refine ⟨fun ⟨o, ho, b, hc, hi, hw⟩ ⟨o', ho', b', hc', hi', hw'⟩ => ?_⟩
  have eo : @o = @o' := by
    funext X τ
    exact hobj ((ho τ).trans (ho' τ).symm)
  subst eo
  have eb : @b = @b' := by
    funext X Y W τ₁ τ₂ t
    exact hbord ((hc t).trans (hc' t).symm) ((hi t).trans (hi' t).symm)
      ((hw t).trans (hw' t).symm)
  subst eb
  rfl

end DefectTQFT
