import Canon.AlgebraicGeometry.CharacterVariety.Tangent.Widening.ExampleIntGLOne

noncomputable section

namespace Matrix.GeneralLinearGroup.TangentExampleSchemeSmoothLocusIntGLOne

open TangentExampleIntGLOne

/-- The class of the scheme smooth representation `ℤ → GL₁(ℂ)`, `1 ↦ 2`, lies in the scheme
smooth locus of the character variety `X_{GL₁}(ℤ)`.
See more: Sikora, Character varieties, §1, Theorem 7, p. 4.
Catalogue: qt-def-x-g-s-m-equivalence-classes-of-scheme-smooth-representations. -/
theorem mk_rhoTwo_mem_schemeSmoothCharacterLocus :
    characterVariety.ofRep rhoTwo ∈
      schemeSmoothCharacterLocus (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
  ⟨rhoTwo, isSchemeSmoothRep_int_gl1 rhoTwo, rfl⟩

/-- The classes in `X_{GL₁}(ℤ)` of `1 ↦ 2` and of the trivial representation differ: the invariant
function `ρ ↦ ρ(1)₀₀ - 1` vanishes at the trivial one and not at `1 ↦ 2`.
See more: Sikora, Character varieties, §1, Theorem 7, p. 4.
Catalogue: qt-def-x-g-s-m-equivalence-classes-of-scheme-smooth-representations. -/
theorem mk_rhoTwo_ne_mk_one :
    characterVariety.ofRep rhoTwo ≠
      characterVariety.ofRep (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) := by
  have hcomm : ∀ a b : GL (Fin 1) ℂ, a * b = b * a := fun a b => Units.ext (by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm])
  have hf : repCoord (n := Fin 1) (k := ℂ) (G := (⊤ : Subgroup (GL (Fin 1) ℂ)))
      (Multiplicative.ofAdd (1 : ℤ)) 0 0 ∈
        characterRing (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) := by
    refine ⟨Algebra.subset_adjoin ⟨(Multiplicative.ofAdd (1 : ℤ), 0, 0), rfl⟩, fun g ρ => ?_⟩
    simp only [repCoord, repConj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hcomm (g : GL (Fin 1) ℂ), mul_inv_cancel_right]
  have hmem : ∀ ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)),
      (⟨_, hf⟩ - 1 : characterRing (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ))) ∈
        (characterVariety.ofRep ρ).asIdeal ↔
          ((ρ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 - 1
            = 0 :=
    fun _ => Iff.rfl
  intro h
  have h1 := (hmem 1).2 (by simp)
  rw [← h, hmem] at h1
  norm_num [rhoTwo, unitGL_apply] at h1

/-- The representation `ℤ → GL₁(ℂ)`, `1 ↦ 2`, is not the trivial one.
See more: Sikora, Character varieties, §1, Theorem 7, p. 4.
Catalogue: qt-def-x-g-s-m-equivalence-classes-of-scheme-smooth-representations. -/
theorem rhoTwo_ne_one :
    rhoTwo ≠ (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) :=
  fun h => mk_rhoTwo_ne_mk_one (congrArg characterVariety.ofRep h)

/-- A non-trivial point of the scheme smooth locus of `X_{GL₁}(ℤ)`: a scheme smooth
representation `ρ ≠ 1` of `ℤ` in `GL₁(ℂ)` whose class lies in `schemeSmoothCharacterLocus` and
differs from the class of the trivial representation.
See more: Sikora, Character varieties, §1, Theorem 7, p. 4.
Catalogue: qt-def-x-g-s-m-equivalence-classes-of-scheme-smooth-representations. -/
theorem exists_mk_mem_schemeSmoothCharacterLocus_ne_mk_one :
    ∃ ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)),
      ρ ≠ 1 ∧ IsSchemeSmoothRep ρ ∧
        characterVariety.ofRep ρ ∈
          schemeSmoothCharacterLocus (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) ∧
        characterVariety.ofRep ρ ≠ characterVariety.ofRep 1 :=
  ⟨rhoTwo, rhoTwo_ne_one, isSchemeSmoothRep_int_gl1 rhoTwo,
    mk_rhoTwo_mem_schemeSmoothCharacterLocus, mk_rhoTwo_ne_mk_one⟩

end Matrix.GeneralLinearGroup.TangentExampleSchemeSmoothLocusIntGLOne
