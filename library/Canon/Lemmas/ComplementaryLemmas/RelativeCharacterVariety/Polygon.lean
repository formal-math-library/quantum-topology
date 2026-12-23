/-
The relative character variety of a simply connected surface.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Coboundary
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.DiscreteModel

/-!
# The relative character variety of a polygon

A point of the relative character variety of a simply connected surface is given by the matrices of
the paths from one arc to each of the others.
-/

noncomputable section

open Set CategoryTheory
open scoped MatrixGroups

namespace ComplementaryLemmas.RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {k : Type*} [Field k]

open Classical in
/-- The paths from the midpoint of one arc to those of the others. On a simply connected surface
they generate the groupoid. -/
def starGenerators [SimplyConnectedSpace F] (a : S.Edge)
    (γ : ∀ b, Path (S.basepoint a) (S.basepoint b)) : S.GroupoidGenerators where
  ι := {b // b ≠ a}
  src _ := a
  tgt b := b
  path b := γ b
  eq_top P hP h := by
    have hg : ∀ b : S.FundamentalGroupoid,
        ∃ g : (show S.FundamentalGroupoid from a) ⟶ b, g ∈ P.arrows _ _ := fun b => by
      by_cases hb : b = a
      · subst hb
        exact ⟨_, hP.id_mem _⟩
      · exact ⟨_, h ⟨b, hb⟩⟩
    refine eq_top_iff.2 ((Subgroupoid.le_iff _ _).2 fun {b c} f _ => ?_)
    obtain ⟨g, hg₁⟩ := hg b
    obtain ⟨g', hg₂⟩ := hg c
    have hf : f = Groupoid.inv g ≫ g' :=
      InducedCategory.hom_ext (Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _)
    exact hf ▸ P.mul (P.inv hg₁) hg₂

/-- The relative character variety of a simply connected surface with `n` arcs is `SL₂^(n - 1)`. -/
theorem bijective_generatorMatrices_star [SimplyConnectedSpace F] (a : S.Edge)
    (γ : ∀ b, Path (S.basepoint a) (S.basepoint b)) :
    Function.Bijective (generatorMatrices (starGenerators a γ) :
      S.GaugeQuotient k → {b // b ≠ a} → SL(2, k)) := by
  have hS : ∀ v, ∃ b, Joined (S.basepoint b) v := fun v => ⟨a, PathConnectedSpace.joined _ _⟩
  have hs : ∀ b c : S.FundamentalGroupoid, Subsingleton (b ⟶ c) := fun b c =>
    ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _)⟩
  constructor
  · intro x y h
    obtain ⟨φ, rfl⟩ := exists_eq_characterClass hS x
    obtain ⟨φ', rfl⟩ := exists_eq_characterClass hS y
    have hγ : ∀ b : S.FundamentalGroupoid, groupValue (baseRepresentation φ)
        (ArcMarkedSurface.pathClass (S := S) (a := a) (b := b) (γ b)) =
          groupValue (baseRepresentation φ')
            (ArcMarkedSurface.pathClass (S := S) (a := a) (b := b) (γ b)) := fun b => by
      by_cases hb : b = a
      · subst hb
        rw [(hs b b).elim (ArcMarkedSurface.pathClass (γ b)) (𝟙 b), groupValue_id, groupValue_id]
      · exact congrFun h ⟨b, hb⟩
    refine characterClass_eq hS fun {b c} f => ?_
    have hf : ∀ ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k), groupValue ρ f *
        groupValue ρ (ArcMarkedSurface.pathClass (S := S) (a := a) (b := b) (γ b)) =
          groupValue ρ (ArcMarkedSurface.pathClass (S := S) (a := a) (b := c) (γ c)) := fun ρ => by
      rw [← groupValue_comp]
      exact congrArg _ ((hs _ _).elim _ _)
    exact mul_right_cancel ((hf _).trans ((hγ c).trans ((hf _).symm.trans
      (congrArg (_ * ·) (hγ b).symm))))
  · intro A
    classical
    let g : S.Edge → SL(2, k) := fun b => if h : b = a then 1 else A ⟨b, h⟩
    obtain ⟨x, hx⟩ := exists_generatorMatrices_eq hS (coboundary (C := S.FundamentalGroupoid) g)
    refine ⟨x, funext fun b : {b // b ≠ a} => (hx _ _).trans ?_⟩
    change g b * (g a)⁻¹ = A b
    simp only [g, dif_pos, dif_neg b.2, inv_one, mul_one]

end ComplementaryLemmas.RelativeCharacter
