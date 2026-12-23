import Canon.Lemmas.Anyon.MeasurementOnly.BraidSimulation

/-!
# Pairwise measurements are measurements along curves

Every measurement of the charge of two strands seen in a frame of crossings is the measurement
along the curve that a braid makes of a standard one, so a protocol of pairwise measurements is a
protocol of curve measurements.

* `Anyon.exists_pairCurve_of_pairwise`: the curve of a pairwise measurement.
* `Anyon.exists_carries_curveProj`: protocols of pairwise measurements as protocols of curves.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open TensorCat.Measurement (strands Frame Pairwise Carried Carries)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C]

/-- A measurement of the charge of two strands in a frame is the standard measurement of two
neighbours carried along by a braid. -/
theorem exists_acts_of_pairwise {L : List C} {q : SimpleClass C → (strands L ⟶ strands L)}
    (hq : Pairwise (fun a b z => chargeProj z (a ⊗ b)) L q) :
    ∀ {N : ℕ} (hL : L.length = N), ∃ (g : Braid.BraidGroup N) (j : Fin (N - 1)) (m : List C)
      (hm : m.length = N) (F : strands m ⟶ strands L), Frame m L F ∧
        Acts g ⟨m, hm⟩ ⟨L, hL⟩ (ofStrands F) ∧
        ∀ z, ofStrands (q z) = ofStrands (dagger F) ≫ adjacentProj z j.val m ≫ ofStrands F := by
  induction hq with
  | head a b l =>
    intro N hL
    refine ⟨1, ⟨0, by simp at hL; omega⟩, a :: b :: l, hL, 𝟙 _, Frame.id _, ?_, fun z => ?_⟩
    · rw [ofStrands_id]
      exact Acts.one _
    · rw [dagger_id, ofStrands_id, Category.id_comp, Category.comp_id]
      exact atFirst_eqToHom (chargeProj z (a ⊗ b)) (chargeTensor_eq_strands l)
  | @cons a l q _ ih =>
    intro N hL
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hL; omega⟩
    obtain ⟨g, j, m, hm, F, hF, hA, hq'⟩ := ih (N := N) (by simpa using hL)
    refine ⟨Braid.BraidGroup.shiftHom 1 (by omega) g, ⟨j.val + 1, by omega⟩, a :: m,
      by simpa using hm, a ◁ F, hF.cons a, ?_, fun z => ?_⟩
    · intro u φ
      refine (hA.cons a u φ).trans ?_
      refine congrArg (fun f => (⟨⟨a :: l, hL⟩, φ ≫ f⟩ : LineHom u (N + 1))) ?_
      simp [ofStrands, whiskerLeft_eqToHom, chargeTensor]
    · have h := congrArg (fun f => a ◁ f) (hq' z)
      simp only [MonoidalCategory.whiskerLeft_comp] at h
      rw [IsUnitaryFusion.dagger_whiskerLeft]
      simpa [ofStrands, whiskerLeft_eqToHom, chargeTensor, adjacentProj] using h
  | @frame l m' q f hf _ ih =>
    intro N hL
    obtain ⟨g, hl, hg⟩ := exists_acts_of_frame hf.dagger hL
    have hg' := Acts.inv_frame hf.dagger
      (show Acts g ⟨m', hL⟩ ⟨l, hl⟩ (ofStrands (dagger f)) from hg)
    rw [dagger_dagger] at hg'
    obtain ⟨g', j, m, hm, F, hF, hA, hq'⟩ := ih hl
    refine ⟨g⁻¹ * g', j, m, hm, F ≫ f, hF.comp hf, ?_, fun z => ?_⟩
    · rw [ofStrands_comp]
      exact hA.mul hg'
    · simp only [dagger_comp, ofStrands_comp, hq' z, Category.assoc]

/-- The measurement of the charge of two strands in a frame is the measurement along a curve. -/
theorem exists_pairCurve_of_pairwise {N : ℕ} (x : Fin N → C)
    {q : SimpleClass C → (strands (List.ofFn x) ⟶ strands (List.ofFn x))}
    (hq : Pairwise (fun a b z => chargeProj z (a ⊗ b)) (List.ofFn x) q) :
    ∃ γ : PairCurve N, ∀ z, curveProj z γ x = ofStrands (q z) := by
  obtain ⟨g, j, m, hm, F, hF, hA, hq'⟩ := exists_acts_of_pairwise hq List.length_ofFn
  obtain rfl : m = List.ofFn fun i => x (Braid.BraidGroup.toPerm N g i) := by
    refine List.ext_getElem (by simp [hm]) fun k h₁ h₂ => ?_
    have h := getElem?_lineAction (chargeTensor m) g ⟨⟨m, hm⟩, 𝟙 _⟩ ⟨k, by omega⟩
    rw [show lineAction (chargeTensor m) N g ⟨⟨m, hm⟩, 𝟙 _⟩ = _ from hA _ (𝟙 _)] at h
    simp only [List.getElem_ofFn]
    simpa [h₁] using h.symm
  refine ⟨(g, j), fun z => ?_⟩
  have hA' := Acts.inv_frame (l := ⟨_, hm⟩) (m := ⟨List.ofFn x, List.length_ofFn⟩) hF hA
  obtain ⟨_, h₁⟩ := Acts.braidMor (N := N) (g := g)
    (x := fun i => x (Braid.BraidGroup.toPerm N g i)) (y := x) (f := ofStrands F) hA
  obtain ⟨_, h₂⟩ := Acts.braidMor (N := N) (g := g⁻¹) (x := x)
    (y := fun i => x (Braid.BraidGroup.toPerm N g i)) (f := ofStrands (dagger F)) hA'
  rw [hq' z]
  simp only [curveProj, h₁, h₂]

/-- A protocol of pairwise measurements of strands carrying `E` to `F` gives a protocol of
measurements along curves on the same charges. -/
theorem exists_carries_curveProj [Fintype (SimpleClass C)] {L : List C} {N : ℕ} (x : Fin N → C)
    (hL : L = List.ofFn x) {X : C} {E F : X ⟶ strands L}
    (h : Carried (fun a b z => chargeProj z (a ⊗ b)) L E F) :
    ∃ next : List (SimpleClass C) → Option (PairCurve N),
      Carries (fun γ z => curveProj z γ x) next
        (E ≫ eqToHom ((chargeTensor_eq_strands L).symm.trans (congrArg chargeTensor hL)))
        (F ≫ eqToHom ((chargeTensor_eq_strands L).symm.trans (congrArg chargeTensor hL))) := by
  subst hL
  obtain ⟨next, h⟩ := h
  choose φ hφ using fun q : {q : SimpleClass C →
      (strands (List.ofFn x) ⟶ strands (List.ofFn x)) //
        Pairwise (fun a b z => chargeProj z (a ⊗ b)) (List.ofFn x) q} =>
    exists_pairCurve_of_pairwise x q.2
  refine ⟨_, h.map φ (eqToHom (chargeTensor_eq_strands _).symm)
    (by rw [DaggerCategory.dagger_eqToHom, eqToHom_trans, eqToHom_refl]) fun q z => ?_⟩
  rw [hφ]
  simp [ofStrands]

end Anyon
