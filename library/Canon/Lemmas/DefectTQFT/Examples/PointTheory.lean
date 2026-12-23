import Canon.Lemmas.DefectTQFT.Examples.PointDatum
import Canon.Lemmas.DefectTQFT.Examples.PointSign
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Orbifold data for two theories of points on lines

The trivial theory has an orbifold datum with the first label on lines.  The theory of signs of
the number of points with the second label has one with the first label on all strata, and none
with the first label on lines and both labels on points.

## Main definitions

* `DefectTQFT.PointModel.trivialTheory`: the theory with every value the field.
* `DefectTQFT.PointModel.datum`: its orbifold datum.
* `DefectTQFT.PointModel.signDatum`: the orbifold datum of the theory of signs.
-/

noncomputable section

namespace DefectTQFT.PointModel

open CategoryTheory MonoidalCategory StratifiedComplex Finset

variable (k : Type) [Field k]

/-- The theory that sends every manifold to the field and every bordism to the identity. -/
def trivialTheory : DefectObj pointData ⥤ ModuleCat.{0} k :=
  (Functor.const (DefectObj pointData)).obj (𝟙_ (ModuleCat.{0} k))

instance monoidal_trivialTheory : (trivialTheory k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} k))
      μIso_hom_natural_left := fun _ _ => by simp [trivialTheory]
      μIso_hom_natural_right := fun _ _ => by simp [trivialTheory]
      associativity := fun _ _ _ => by simp [trivialTheory, unitors_equal]
      left_unitality := fun _ => by simp [trivialTheory]
      right_unitality := fun _ => by simp [trivialTheory, unitors_equal] }

instance braided_trivialTheory : (trivialTheory k).Braided where
  braided X Y := by
    simp [trivialTheory, Functor.LaxMonoidal.μ, ← unitors_equal]

/-- The first label on lines and the two labels of points are an orbifold datum for the trivial
theory. -/
def datum (h : (𝟙_ (DefectObj pointData)).complex.vertices = ∅) :
    OrbifoldDatum (trivialTheory k) where
  toOrbifoldLabels := lineTuple true
  isModelledAt ε v hv := isModelledAt_sphere ε hv
  map_move S hne huniv ε := by
    obtain ⟨h₁, h₂⟩ := endsAt_moves S hne huniv ε
    obtain ⟨B, hB, hBo⟩ := exists_bordism_seam h₁ _ h
    obtain ⟨B', hB', hBo'⟩ := exists_bordism_seam h₂ _ h
    exact ⟨_, B, B', rfl, hB, fun v _ => congrFun hBo v, hB', fun v _ => congrFun hBo' v, rfl⟩

section Sides

local instance decEqPointLabel : ∀ i, DecidableEq (pointLabels i) := fun _ => instDecidableEqBool

/-- Of the two sides of the move that replaces the edge `01` by the other two edges the first has
no point with the second label and the other has one, the middle of `12`. -/
theorem secondPoints_sides :
    secondPoints ((lineTuple true).ballComplex {2} 1) = ∅ ∧
      secondPoints ((lineTuple true).ballComplex {2}ᶜ (-1)) = {6} := by
  have h : ∀ (S : Finset (Fin 3)) (ε : ℤˣ) (T : Finset ℕ), (∀ v ∈ T, v < 8) →
      (∀ v < 8, dualValue true 0 (SideFace S) (boundarySign ε) {v} =
        some (⟨0, false⟩ : Σ i, pointLabels i) ↔ v ∈ T) →
      secondPoints ((lineTuple true).ballComplex S ε) = T := by
    intro S ε T hT hv
    ext v
    rw [ballComplex_eq, mem_secondPoints]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h8 : v < 8 := lt_of_mem_vertices
        (show (((lineTuple true).dualComplex 0 _ _).label {v}).isSome = true by rw [h]; rfl)
      exact (hv v h8).1 ((label_dualComplex (F := SideFace S) (fun _ => Iff.rfl) _).symm.trans h)
    · exact (label_dualComplex (F := SideFace S) (fun _ => Iff.rfl) _).trans
        ((hv v (hT v h)).2 h)
  refine ⟨h _ _ _ (by simp) ?_, h _ _ _ (by simp) ?_⟩ <;> decide +kernel

/-- Bordisms on the two sides of the move at the edge `01` have different signs. -/
theorem signTheory_map_sides_ne [NeZero (2 : k)] {M E : DefectObj pointData}
    {B B' : DefectBordism M E} (hB : B.complex = (lineTuple true).ballComplex {2} 1)
    (hB' : B'.complex = (lineTuple true).ballComplex {2}ᶜ (-1)) :
    (signTheory k).map B.toHom ≠ (signTheory k).map B'.toHom := by
  intro h
  rw [signTheory_map, signTheory_map, signOf_toHom, signOf_toHom, hB, hB',
    secondPoints_sides.1, secondPoints_sides.2] at h
  replace h : ((-1 : k) ^ (∅ : Finset ℕ).card • 𝟙 (𝟙_ (ModuleCat.{0} k))) =
      (-1 : k) ^ ({6} : Finset ℕ).card • 𝟙 (𝟙_ (ModuleCat.{0} k)) := h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} k) ⟶ 𝟙_ (ModuleCat.{0} k) => f.hom (1 : k)) h
  simp at h1
  exact two_ne_zero (α := k) (by linear_combination h1)

/-- The two sides of a move, with both labels on points, have different values. -/
theorem exists_map_ne_signTheory [NeZero (2 : k)]
    (h : (𝟙_ (DefectObj pointData)).complex.vertices = ∅) :
    ∃ (E : DefectObj pointData) (B B' : DefectBordism (𝟙_ (DefectObj pointData)) E),
      (signTheory k).map B.toHom ≠ (signTheory k).map B'.toHom := by
  obtain ⟨h₁, h₂⟩ := endsAt_moves {2} (singleton_nonempty 2) (by decide) 1
  obtain ⟨B, hB, -⟩ := exists_bordism_seam (q := false) h₁ _ h
  obtain ⟨B', hB', -⟩ := exists_bordism_seam (q := false) h₂ _ h
  exact ⟨_, B, B', signTheory_map_sides_ne k hB hB'⟩

/-- The labels with the first label on lines are no orbifold datum for the sign theory. -/
theorem not_datum_signTheory [NeZero (2 : k)] (A : OrbifoldDatum (signTheory k)) :
    A.toOrbifoldLabels ≠ lineTuple true := by
  intro hA
  obtain ⟨E, B, B', -, hB, -, hB', -, h⟩ := A.map_move {2} (singleton_nonempty 2) (by decide) 1
  rw [hA] at hB hB'
  exact signTheory_map_sides_ne k hB hB' h

/-- With the first label on all strata no dual has a point with the second label. -/
theorem secondPoints_firstLabel (S : Finset (Fin 3)) (ε : ℤˣ) :
    secondPoints ((lineTuple true true).ballComplex S ε) = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  rw [ballComplex_eq, mem_secondPoints,
    label_dualComplex_secondAs (F := SideFace S) (fun _ => Iff.rfl)] at hv
  obtain ⟨⟨i, z⟩, -, hz⟩ := Option.map_eq_some_iff.1 hv
  fin_cases i
  · cases z <;> exact absurd (eq_of_heq (Sigma.mk.inj hz).2) Bool.noConfusion
  · exact absurd (congrArg Fin.val (Sigma.mk.inj hz).1) one_ne_zero

/-- The first label on all strata is an orbifold datum for the theory of signs. -/
def signDatum (h : (𝟙_ (DefectObj pointData)).complex.vertices = ∅) :
    OrbifoldDatum (signTheory k) where
  toOrbifoldLabels := lineTuple true true
  isModelledAt ε v hv := isModelledAt_sphere ε hv
  map_move S hne huniv ε := by
    obtain ⟨h₁, h₂⟩ := endsAt_moves S hne huniv ε
    obtain ⟨B, hB, hBo⟩ := exists_bordism_seam (q := true) h₁ _ h
    obtain ⟨B', hB', hBo'⟩ := exists_bordism_seam (q := true) h₂ _ h
    refine ⟨_, B, B', rfl, hB, fun v _ => congrFun hBo v, hB', fun v _ => congrFun hBo' v, ?_⟩
    rw [signTheory_map, signTheory_map, signOf_toHom, signOf_toHom, hB, hB',
      secondPoints_firstLabel, secondPoints_firstLabel]

end Sides

end DefectTQFT.PointModel
