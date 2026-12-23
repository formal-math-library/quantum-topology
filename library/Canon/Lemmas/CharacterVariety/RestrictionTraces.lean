/-
Traces on the image of the restriction morphism of character varieties.
-/
import Canon.CharacterVariety.VarietyRestriction
import Canon.Lemmas.CharacterVariety.CharRingRestriction
import Canon.Lemmas.CharacterVariety.CharRingTraces

/-!
# Traces on the image of the restriction morphism

The restriction morphism of `SL₂(ℂ)`-character varieties along a homomorphism `i : P →* G`
pulls the trace of an element `γ` of `P` back to the trace of `i γ`.  So the trace of `γ` is
the constant `2` on the image when `i γ` is trivial, and it is not when some representation of
`G` gives `i γ` another trace.

* `CharacterVariety.algHomOfHom_reducedCharacterVariety_map_mk_tr`: the pull-back of a trace.
* `CharacterVariety.algHomOfHom_reducedCharacterVariety_map_mk_tr_of_eq_one`: the trace of an
  element with trivial image is `2` on the image.
* `CharacterVariety.algHomOfHom_reducedCharacterVariety_map_mk_tr_ne_two`: a representation
  with another trace at `i γ` shows that the trace of `γ` is not `2` on the image.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory Matrix

variable {P G : Type} [Group P] [Group G]

/-- The homomorphism of coordinate rings of the restriction morphism carries the class of the
trace of `γ` to the class of the trace of `i γ`. -/
theorem algHomOfHom_reducedCharacterVariety_map_mk_tr (i : P →* G) (γ : P) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) =
      Ideal.Quotient.mk _ (CharRing.tr ℂ G (i γ)) := by
  rw [reducedCharacterVariety.map, SpecOver.algHomOfHom_homOfAlgHom]
  exact congrArg (Ideal.Quotient.mk (nilradical (CharRing ℂ G))) (CharRing.map_tr ℂ i γ)

/-- If the image of `γ` is trivial, the trace of `γ` is `2` on the image of the restriction
morphism. -/
theorem algHomOfHom_reducedCharacterVariety_map_mk_tr_of_eq_one (i : P →* G) {γ : P}
    (hγ : i γ = 1) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) = 2 := by
  rw [algHomOfHom_reducedCharacterVariety_map_mk_tr, hγ, CharRing.tr_one]
  rfl

/-- If some representation `ρ` of `G` has `tr ρ(i γ) ≠ 2`, then the trace of `γ` is not `2` on
the image of the restriction morphism. -/
theorem algHomOfHom_reducedCharacterVariety_map_mk_tr_ne_two (i : P →* G) {γ : P}
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (hρ : (ρ (i γ)).1.trace ≠ 2) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) ≠ 2 := by
  rw [algHomOfHom_reducedCharacterVariety_map_mk_tr]
  intro h0
  have h1 : Ideal.Quotient.mk (nilradical (CharRing ℂ G)) (CharRing.tr ℂ G (i γ) - 2) = 0 := by
    rw [map_sub, h0]
    exact sub_self _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at h1
  have h2 := (h1.map ((RepRing.liftHom ρ).comp (CharRing ℂ G).val)).eq_zero
  simp only [map_sub, map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  have h3 : RepRing.liftHom ρ (CharRing.tr ℂ G (i γ) : RepRing ℂ G) = (ρ (i γ)).1.trace :=
    RepRing.liftHom_trace_univMatrix ρ (i γ)
  rw [h3, sub_eq_zero] at h2
  exact hρ h2

end CharacterVariety
