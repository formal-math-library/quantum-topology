/-
Traces on the image of the restriction map of character schemes.
-/
import Canon.CharacterVariety.SchemeRestriction
import Canon.Lemmas.CharacterVariety.CharRingRestriction
import Canon.Lemmas.CharacterVariety.CharRingTraces

/-!
# Traces on the image of the restriction map of character schemes

The restriction map of `SL₂(ℂ)`-character schemes along a homomorphism `i : P →* G` pulls the
trace of an element `γ` of `P` back to the trace of `i γ`.  So the trace of `γ` pulls back to
the constant `2` when `i γ` is trivial, and it does not when some representation of `G` gives
`i γ` another trace.

* `CharacterVariety.algHomOfHom_characterScheme_map_apply_tr`: the pull-back of a trace.
* `CharacterVariety.algHomOfHom_characterScheme_map_apply_tr_of_eq_one`: the trace of an
  element with trivial image pulls back to `2`.
* `CharacterVariety.algHomOfHom_characterScheme_map_apply_tr_ne_two`: a representation
  with another trace at `i γ` shows that the trace of `γ` does not pull back to `2`.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory Matrix

variable {P G : Type} [Group P] [Group G]

/-- The homomorphism of coordinate rings of the restriction map carries the trace of `γ` to the
trace of `i γ`. -/
theorem algHomOfHom_characterScheme_map_apply_tr (i : P →* G) (γ : P) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G) (B := CharRing ℂ P)
        (characterScheme.map i) (CharRing.tr ℂ P γ) = CharRing.tr ℂ G (i γ) := by
  rw [characterScheme.map, SpecOver.algHomOfHom_homOfAlgHom]
  exact CharRing.map_tr ℂ i γ

/-- If the image of `γ` is trivial, the trace of `γ` pulls back to `2` under the restriction
map. -/
theorem algHomOfHom_characterScheme_map_apply_tr_of_eq_one (i : P →* G) {γ : P}
    (hγ : i γ = 1) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G) (B := CharRing ℂ P)
        (characterScheme.map i) (CharRing.tr ℂ P γ) = 2 := by
  rw [algHomOfHom_characterScheme_map_apply_tr, hγ, CharRing.tr_one]

/-- If some representation `ρ` of `G` has `tr ρ(i γ) ≠ 2`, then the trace of `γ` does not pull
back to `2` under the restriction map. -/
theorem algHomOfHom_characterScheme_map_apply_tr_ne_two (i : P →* G) {γ : P}
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (hρ : (ρ (i γ)).1.trace ≠ 2) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G) (B := CharRing ℂ P)
        (characterScheme.map i) (CharRing.tr ℂ P γ) ≠ 2 := by
  rw [algHomOfHom_characterScheme_map_apply_tr]
  intro h0
  have h2 := congrArg (fun t : CharRing ℂ G =>
    ((RepRing.liftHom ρ).comp (CharRing ℂ G).val) t) h0
  simp only [map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  have h3 : RepRing.liftHom ρ (CharRing.tr ℂ G (i γ) : RepRing ℂ G) = (ρ (i γ)).1.trace :=
    RepRing.liftHom_trace_univMatrix ρ (i γ)
  rw [h3] at h2
  exact hρ h2

end CharacterVariety
