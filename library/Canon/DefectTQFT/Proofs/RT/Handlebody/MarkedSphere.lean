/-
The space of a sphere with two marks of dual simple colours is at most a line.
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Sphere
import Canon.Lemmas.Semisimple.Fusion

/-!
# The space of a marked sphere

In a theory of Reshetikhin–Turaev type the space of a marked sphere has at most the dimension of
the invariants of its row.  For two marks of simple colours dual to each other it is at most a
line, and so is the space of a disjoint union of two such spheres.

## Main results

* `DefectTQFT.RT.finrank_obj_sphere_le`.
* `DefectTQFT.RT.finrank_invariants_pair_eq_one`.
* `DefectTQFT.RT.finrank_obj_sum`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning DGGPR.Universal

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The space of a marked sphere is no bigger than the invariants of its row.** -/
theorem finrank_obj_sphere_le [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
    (hθ : TensorCat.IsModular k θ) {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ D) (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    (hb : betti S = 0) (l : List (C × Bool)) (hl : HasMarksList S l) (hne : l ≠ []) :
    Module.finrank k (Z.obj S) ≤ Module.finrank k (𝟙_ C ⟶ rowObj l) := by
  obtain ⟨d⟩ := nonempty_surgeryData (k := k) hθ
  obtain ⟨Z₀, hZ₀, obj, map, μ, u, hRT, -, hrank⟩ := exists_isGraphTQFT_rank hθ d hD
  obtain ⟨Φ, -⟩ := exists_monoidalIso hθ hD ⟨obj, map, μ, u, hRT⟩ Z
  obtain ⟨n, g, hg, hn⟩ := exists_spansBeside_sphere d hD hZ₀ S hb l hl hne
  exact (Φ S).toLinearEquiv.finrank_eq.symm.trans_le ((hrank S n g hg).trans hn)

/-- The invariants of two marks with dual simple colours are a line. -/
theorem finrank_invariants_pair_eq_one [TensorCat.IsLocallyFinite k C] {i i' : C} [Simple i]
    (e : i ≅ (i'ᘁ : C)) : Module.finrank k (𝟙_ C ⟶ rowObj [(i, false), (i', false)]) = 1 := by
  have r : rowObj [(i, false), (i', false)] ≅ i ⊗ (iᘁ : C) :=
    eqToIso (show rowObj [(i, false), (i', false)] = (iᘁ : C) ⊗ (i'ᘁ : C) by
      simp [rowObj, endColour, RibbonGraphB.tensorList]) ≪≫
      whiskerLeftIso _ e.symm ≪≫ β_ _ _
  have : Module.Finite k (i ⟶ i) := TensorCat.IsLocallyFinite.finite_hom _ _
  have := TensorCat.IsLocallyFinite.hasKernels k C
  rw [(Linear.homCongr k (Iso.refl (𝟙_ C)) r).finrank_eq, Semisimple.finrank_unit_hom_tensor]
  exact finrank_endomorphism_simple_eq_one k i

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The dimension of the space of a disjoint union is the product of the dimensions. -/
theorem finrank_obj_sum {D : k} (Z : RTTheory k θ D) (S T : DecoratedSurface C) :
    Module.finrank k (Z.obj (S.sum T)) =
      Module.finrank k (Z.obj S) * Module.finrank k (Z.obj T) :=
  (Z.μ S T).toLinearEquiv.finrank_eq.symm.trans Module.finrank_tensorProduct

end DefectTQFT.RT

end
