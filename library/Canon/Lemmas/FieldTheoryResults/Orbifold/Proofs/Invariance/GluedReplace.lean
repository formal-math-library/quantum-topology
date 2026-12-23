/-
Replacing a copy of a model ball in a system with one colour of faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Replace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# Replacements in systems with one colour

A ball with two systems, with one colour of faces, changes a system with that colour that
contains a copy of the first into one that contains a copy of the second in its place, with the
same free faces and with maps in the ratio of the two drawings.

## Main results

* `FieldTheoryResults.Orbifold.exists_replace_constData`: the new system and its maps.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.ModelBall
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {l m : ℕ}

/-- **A replacement in a system with one colour of faces.** -/
theorem exists_replace_constData (Z : RTTheory k θ D₀) (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) (M : ModelBall C Bool l) [ContractibleSpace M.space]
    {X : C} {g : ∀ i, Fin (M.system i).card → (X ⊗ X ⟶ X ⊗ X)}
    (hdata : ∀ i, M.data i = constData X (g i)) {r₀ r₁ : k}
    (hrel : r₁ • (M.drawing true).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top =
      r₀ • (M.drawing false).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (embed : C(M.space, V.carrier))
    (inner₀ : Fin (M.system false).card ↪ Fin T.card) (outside₀ : Fin m ↪ Fin T.card)
    (range_outside : range outside₀ = (range inner₀)ᶜ)
    (cell_inner : ∀ t y, T.cell (inner₀ t) y = embed ((M.system false).cell t y))
    (positive_inner : ∀ t, T.positive (inner₀ t) = (M.system false).positive t)
    (hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → embed x = embed y → x = y)
    (hoff : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      ∀ o y, T.cell (outside₀ o) y ≠ embed x)
    (hB : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      embed x ∉ (𝓡∂ (2 + 1)).boundary V.carrier) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (inner : Fin (M.system true).card ↪ Fin T'.card) (outside : Fin m ↪ Fin T'.card),
      range outside = (range inner)ᶜ ∧
      (∀ t y, T'.cell (inner t) y = embed ((M.system true).cell t y)) ∧
      (∀ t, T'.positive (inner t) = (M.system true).positive t) ∧
      (∀ o, T'.cell (outside o) = T.cell (outside₀ o)) ∧
      (∀ o, T'.positive (outside o) = T.positive (outside₀ o)) ∧ T'.IsOriented V.orientation ∧
      ∀ (f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)) (f' : Fin T'.card → (X ⊗ X ⟶ X ⊗ X)),
        (∀ t, f (inner₀ t) = g false t) → (∀ t, f' (inner t) = g true t) →
        (∀ o, f' (outside o) = f (outside₀ o)) →
          (HasSmoothEnds (constData (T := T') X f') ↔ HasSmoothEnds (constData (T := T) X f)) ∧
          (HasSmoothEnds (constData (T := T) X f) → ∀ n, ∃ a a' : Z.obj S ⟶ Z.obj S',
            (constData (T := T) X f).IsGraphMap Z.map n a ∧
            (constData (T := T') X f').IsGraphMap Z.map n a' ∧ r₁ • a' = r₀ • a) := by
  classical
  obtain ⟨T', inner, outside, hr, hci, hpi, hco, hpo⟩ := M.exists_replace T embed false true
    inner₀ outside₀ range_outside cell_inner positive_inner hint hoff hB
  have hor : T'.IsOriented V.orientation := M.isOriented_of_replace hT embed range_outside hr
    cell_inner hci positive_inner hpi hco hpo
  refine ⟨T', inner, outside, hr, hci, hpi, hco, hpo, hor, fun f f' hf hf' hff' => ?_⟩
  let system : Bool → TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)
    | false => T
    | true => T'
  let ins : ∀ i, Fin (M.system i).card ↪ Fin (system i).card
    | false => inner₀
    | true => inner
  let outs : ∀ i, Fin m ↪ Fin (system i).card
    | false => outside₀
    | true => outside
  have hrs : ∀ i, range (outs i) = (range (ins i))ᶜ
    | false => range_outside
    | true => hr
  have hcs : ∀ i t y, (system i).cell (ins i t) y = embed ((M.system i).cell t y)
    | false => cell_inner
    | true => hci
  have hcos : ∀ i i' x, (system i).cell (outs i x) = (system i').cell (outs i' x) := by
    rintro (_ | _) (_ | _) x <;> first | rfl | exact (hco x).symm | exact hco x
  let P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m :=
    Placement.ofCells M system embed ins outs hrs hcs hcos false
      (fun x hx y _ e => hint x y hx e) hB
      (fun | false => positive_inner | true => hpi)
      (by rintro (_ | _) (_ | _) x <;> first | rfl | exact (hpo x).symm | exact hpo x)
      (fun | false => constData (T := T) X f | true => constData (T := T') X f')
      (by rintro (_ | _) t j <;> rw [hdata] <;> rfl)
      (by
        rintro (_ | _) t <;> rw [hdata]
        · exact congrArg Arrow.mk (hf t)
        · exact congrArg Arrow.mk (hf' t))
      (by rintro (_ | _) (_ | _) x j <;> rfl)
      (by
        rintro (_ | _) (_ | _) x
        · rfl
        · exact congrArg Arrow.mk (hff' x).symm
        · exact congrArg Arrow.mk (hff' x)
        · rfl)
  refine ⟨⟨fun hd => HasSmoothEnds.of_placement P (i := true) hd false,
    fun hd => HasSmoothEnds.of_placement P (i := false) hd true⟩, fun hd n => ?_⟩
  obtain ⟨a, ha, hsum⟩ := exists_isGraphMap_relation Z hθ hD (fun i => bif i then r₁ else -r₀)
    (by rw [Fintype.sum_bool]; simp [hrel]) P
    (fun | false => hT | true => hor) (i₀ := false) hd n
  refine ⟨a false, a true, ha false, ha true, ?_⟩
  rw [Fintype.sum_bool] at hsum
  simpa [add_neg_eq_zero] using hsum

end FieldTheoryResults.Orbifold

end
