/-
The vertical identity expansions of two defects are unique and natural.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ExpansionSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists

/-!
# The vertical identity expansions are natural isomorphisms

## Main result

* `FieldTheoryResults.ConformalNets.exists_isVacuumExpansion_iff`
-/

open CategoryTheory ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **The vertical identity expansions are natural isomorphisms.**  Every two composable defects `D`
and `E` have exactly one pair of expansions, the right one from `H₀(D) ⊠ E` and the left one from
`D ⊠ H₀(E)` to `H₀(D ⊛ E)`, whatever `1 ⊠ 1` isomorphism is taken.  Both are isomorphisms of sectors
and natural in the two defects. -/
theorem exists_isVacuumExpansion_iff (O : Operations) :
    ∃ (f : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
        O.whiskerRightObj (O.vacuumFunctor.obj X) Y e ≅ O.vacuumFunctor.obj (O.compObj X Y e))
      (g : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
        O.whiskerLeftObj X (O.vacuumFunctor.obj Y) e ≅ O.vacuumFunctor.obj (O.compObj X Y e)),
      (∀ (Ω : VacuumFusion O) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) f' g',
        IsVacuumExpansion O Ω D E f' g' ↔
          f' = (f ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom ∧ g' = (g ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom) ∧
      ∀ {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (a : X ⟶ X')
        (b : Y ⟶ Y') (w : a.tgt ≫ eqToHom e' = eqToHom e ≫ b.src),
        (∀ w', O.whiskerRightMap e e' (O.vacuumFunctor.map a) b w' ≫ (f X' Y' e').hom =
          (f X Y e).hom ≫ O.vacuumFunctor.map (O.compMap e e' a b w)) ∧
        ∀ w', O.whiskerLeftMap e e' a (O.vacuumFunctor.map b) w' ≫ (g X' Y' e').hom =
          (g X Y e).hom ≫ O.vacuumFunctor.map (O.compMap e e' a b w) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  obtain ⟨Ω₀, h₀⟩ := exists_vacuumFusion K
  refine ⟨fun X Y => K.expandRight, fun X Y => K.expandLeft, fun Ω A B C D E f' g' => ?_,
    fun e e' a b w => ⟨K.expandRight_natural e e' a b w, K.expandLeft_natural e e' a b w⟩⟩
  have h : Ω.hom D E = Ω₀.hom D E := (Ω₀.isPositiveUnitary_iff D E _).1 (Ω.isPositiveUnitary D E)
  obtain ⟨hf, hg⟩ := K.isVacuumExpansion (h.trans (h₀ D E))
  rw [hf, hg]
  exact .rfl

end FieldTheoryResults.ConformalNets

end
