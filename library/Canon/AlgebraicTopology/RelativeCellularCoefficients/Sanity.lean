import Canon.AlgebraicTopology.RelativeCellularCoefficients
import Canon.Lemmas.CWComplex.HemiIcosahedron
import Canon.Lemmas.CWComplex.RelativeCoefficientsCircle
import Canon.Lemmas.Homology.TensorCoefficients
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the homology of a CW pair with coefficients
-/

namespace Topology.CWComplex.Subcomplex

universe u

open CategoryTheory Limits MonoidalCategory Set Topology Topology.RelCWComplex

section General

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
  [CWComplex C] (A : Subcomplex C)

/-- The term in degree `q` of the complex with coefficients in `π` is `C_q(X, A) ⊗ π`. -/
theorem relativeCellularChainComplexWithCoefficients_obj_X (π : ModuleCat.{u} R) (q : ℕ) :
    ((relativeCellularChainComplexWithCoefficients R A).obj π).X q =
      (relativeCellularChainComplex R A).X q ⊗ π :=
  rfl

/-- The differential of the complex with coefficients in `π` is `∂ ⊗ id`. -/
theorem relativeCellularChainComplexWithCoefficients_obj_d (π : ModuleCat.{u} R) (i j : ℕ) :
    ((relativeCellularChainComplexWithCoefficients R A).obj π).d i j =
      (relativeCellularChainComplex R A).d i j ▷ π :=
  rfl

/-- The chain map induced by a linear map `f` of coefficient modules is `id ⊗ f` in every
degree. -/
theorem relativeCellularChainComplexWithCoefficients_map_f {π ρ : ModuleCat.{u} R} (f : π ⟶ ρ)
    (q : ℕ) :
    ((relativeCellularChainComplexWithCoefficients R A).map f).f q =
      (relativeCellularChainComplex R A).X q ◁ f :=
  rfl

/-- With coefficients in the ring `R` itself the homology with coefficients is the homology of
the relative cellular chain complex `C_*(X, A)`. -/
theorem nonempty_relativeCellularHomologyWithCoefficients_obj_unit_iso (q : ℕ) :
    Nonempty ((relativeCellularHomologyWithCoefficients R A q).obj (ModuleCat.of R R) ≅
      (relativeCellularChainComplex R A).homology q) :=
  ⟨(HomologicalComplex.homologyFunctor _ _ q).mapIso
    (HomologicalComplex.tensorRightUnitIso (relativeCellularChainComplex R A))⟩

/-- The homology of a CW complex modulo itself vanishes, in every degree and with every
coefficient module. -/
theorem isZero_relativeCellularHomologyWithCoefficients_top (C : Set X) [CWComplex C] (q : ℕ)
    (π : ModuleCat.{u} R) :
    IsZero ((relativeCellularHomologyWithCoefficients R (skeletonLT C ⊤) q).obj π) :=
  HomologicalComplex.isZero_homology_tensorRight _ π q
    (isZero_relativeCellularChainComplex_X_top R C q)

end General

section Circle

attribute [local instance] UnitAddCircle.cwComplex

variable (R : Type) [CommRing R]

/-- The reduced homology of the circle with coefficients, in degree `1`: for the circle modulo
its vertex, `H_1(S¹, v; π) ≅ π`, by isomorphisms under which the map induced by a linear map
`f : π ⟶ ρ` is `f` itself. -/
theorem nonempty_relativeCellularHomologyWithCoefficients_circle_vertex_iso :
    Nonempty (relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 1) 1 ≅ 𝟭 (ModuleCat.{0} R)) := by
  obtain ⟨e⟩ := UnitAddCircle.nonempty_relativeCellularChainComplex_X_vertex_iso R
  obtain ⟨φ, hφ⟩ := HomologicalComplex.exists_homology_tensorRight_iso
    (relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)) 1 e
    (UnitAddCircle.relativeCellularChainComplex_d_eq_zero_circle R _ _ _)
    (UnitAddCircle.relativeCellularChainComplex_d_eq_zero_circle R _ _ _)
  exact ⟨NatIso.ofComponents φ fun f => hφ _ _ f⟩

/-- The reduced homology of the circle with coefficients, in the other degrees: for the circle
modulo its vertex, `H_q(S¹, v; π) = 0` for `q ≠ 1`. -/
theorem isZero_relativeCellularHomologyWithCoefficients_circle_vertex (q : ℕ) (hq : q ≠ 1)
    (π : ModuleCat.{0} R) :
    IsZero ((relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 1) q).obj π) :=
  HomologicalComplex.isZero_homology_tensorRight _ π q
    (UnitAddCircle.isZero_relativeCellularChainComplex_X_vertex R q hq)

/-- The homology of the circle with coefficients, in degrees `0` and `1`: modulo the empty
subcomplex, `H_q(S¹; π) ≅ π` for `q = 0, 1`, by isomorphisms under which the map induced by a
linear map `f : π ⟶ ρ` is `f` itself. -/
theorem nonempty_relativeCellularHomologyWithCoefficients_circle_iso (q : ℕ) (hq : q < 2) :
    Nonempty (relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 0) q ≅ 𝟭 (ModuleCat.{0} R)) := by
  obtain ⟨e⟩ := UnitAddCircle.nonempty_relativeCellularChainComplex_X_empty_iso R q hq
  obtain ⟨φ, hφ⟩ := HomologicalComplex.exists_homology_tensorRight_iso
    (relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 0)) q e
    (UnitAddCircle.relativeCellularChainComplex_d_eq_zero_circle R _ _ _)
    (UnitAddCircle.relativeCellularChainComplex_d_eq_zero_circle R _ _ _)
  exact ⟨NatIso.ofComponents φ fun f => hφ _ _ f⟩

/-- The homology of the circle with coefficients vanishes in degrees `2` and above. -/
theorem isZero_relativeCellularHomologyWithCoefficients_circle (q : ℕ) (π : ModuleCat.{0} R) :
    IsZero ((relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 0) (q + 2)).obj π) :=
  HomologicalComplex.isZero_homology_tensorRight _ π (q + 2)
    (UnitAddCircle.isZero_relativeCellularChainComplex_X_add_two R _ q)

/-- For the circle modulo its vertex, the map induced on `H_1` by a linear map `f` of coefficient
modules is zero exactly when `f` is zero. -/
theorem relativeCellularHomologyWithCoefficients_circle_vertex_map_eq_zero_iff
    {π ρ : ModuleCat.{0} R} (f : π ⟶ ρ) :
    (relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 1) 1).map f = 0 ↔ f = 0 := by
  obtain ⟨η⟩ := nonempty_relativeCellularHomologyWithCoefficients_circle_vertex_iso R
  have hnat := η.hom.naturality f
  rw [Functor.id_map] at hnat
  constructor
  · intro h
    rw [h, zero_comp] at hnat
    exact (cancel_epi (η.hom.app π)).1 (hnat.symm.trans comp_zero.symm)
  · intro h
    subst h
    rw [comp_zero] at hnat
    exact (cancel_mono (η.hom.app ρ)).1 (hnat.trans zero_comp.symm)

/-- For the circle modulo its vertex, the map induced on `H_1` by a linear map `f` of coefficient
modules is an isomorphism exactly when `f` is one. -/
theorem relativeCellularHomologyWithCoefficients_circle_vertex_isIso_map_iff
    {π ρ : ModuleCat.{0} R} (f : π ⟶ ρ) :
    IsIso ((relativeCellularHomologyWithCoefficients R
      (skeletonLT (univ : Set UnitAddCircle) 1) 1).map f) ↔ IsIso f := by
  obtain ⟨η⟩ := nonempty_relativeCellularHomologyWithCoefficients_circle_vertex_iso R
  exact NatIso.isIso_map_iff η f

end Circle

section Values

attribute [local instance] UnitAddCircle.cwComplex

/-- Multiplication by `2` on the coefficient group `ℤ` induces on `H_1(S¹, v; ℤ)` a map which is
neither zero nor an isomorphism. -/
theorem relativeCellularHomologyWithCoefficients_circle_vertex_map_two :
    (relativeCellularHomologyWithCoefficients ℤ (skeletonLT (univ : Set UnitAddCircle) 1) 1).map
        (ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≠ 0 ∧
      ¬ IsIso ((relativeCellularHomologyWithCoefficients ℤ
        (skeletonLT (univ : Set UnitAddCircle) 1) 1).map
          (ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ))) := by
  constructor
  · rw [Ne, relativeCellularHomologyWithCoefficients_circle_vertex_map_eq_zero_iff]
    intro h
    have := congrArg (fun f => f.hom (1 : ℤ)) h
    simp at this
  · rw [relativeCellularHomologyWithCoefficients_circle_vertex_isIso_map_iff]
    intro h
    have hs := ((ModuleCat.epi_iff_surjective _).1 (inferInstance :
      Epi (ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)))) 1
    obtain ⟨x, hx⟩ := hs
    simp at hx
    omega

/-- With coefficients in `ℤ / 2` the group `H_1(S¹, v; ℤ / 2)` has two elements. -/
theorem card_relativeCellularHomologyWithCoefficients_circle_vertex_zmod_two :
    Nat.card ((relativeCellularHomologyWithCoefficients ℤ
      (skeletonLT (univ : Set UnitAddCircle) 1) 1).obj (ModuleCat.of ℤ (ZMod 2))) = 2 := by
  obtain ⟨η⟩ := nonempty_relativeCellularHomologyWithCoefficients_circle_vertex_iso ℤ
  rw [Nat.card_congr (η.app (ModuleCat.of ℤ (ZMod 2))).toLinearEquiv.toEquiv]
  exact Nat.card_zmod 2

end Values

section ProjectivePlane

attribute [local instance] HemiIcosahedron.cwComplex

/-- The real projective plane, in its triangulation with six vertices, fifteen edges and ten
triangles, with integer coefficients: `H_2(ℝP²; ℤ) = 0`, because the differential from the
triangles to the edges is injective. -/
theorem isZero_relativeCellularHomologyWithCoefficients_projectivePlane_int :
    IsZero ((relativeCellularHomologyWithCoefficients ℤ
      (skeletonLT (univ : Set HemiIcosahedron.Space) 0) 2).obj (ModuleCat.of ℤ ℤ)) := by
  obtain ⟨e⟩ := nonempty_relativeCellularHomologyWithCoefficients_obj_unit_iso ℤ
    (skeletonLT (univ : Set HemiIcosahedron.Space) 0) 2
  exact HemiIcosahedron.isZero_homology_relativeCellularChainComplex_two.of_iso e

/-- The real projective plane with coefficients in `ℤ / 2`: `H_2(ℝP²; ℤ / 2) ≠ 0`.  The sum of
the ten triangles has boundary twice a chain, so it becomes a cycle once the chains are tensored
with `ℤ / 2`, although it is not one over `ℤ`. -/
theorem not_isZero_relativeCellularHomologyWithCoefficients_projectivePlane_zmod_two :
    ¬ IsZero ((relativeCellularHomologyWithCoefficients ℤ
      (skeletonLT (univ : Set HemiIcosahedron.Space) 0) 2).obj (ModuleCat.of ℤ (ZMod 2))) :=
  HemiIcosahedron.not_isZero_homology_tensorRight_relativeCellularChainComplex_two

/-- The homology with coefficients is not the homology tensored with the coefficients: for the
real projective plane, `H_2(ℝP²; ℤ / 2)` is not isomorphic to `H_2(ℝP²) ⊗ ℤ / 2`, which is
zero. -/
theorem not_nonempty_relativeCellularHomologyWithCoefficients_iso_tensor :
    ¬ Nonempty ((relativeCellularHomologyWithCoefficients ℤ
        (skeletonLT (univ : Set HemiIcosahedron.Space) 0) 2).obj (ModuleCat.of ℤ (ZMod 2)) ≅
      relativeCellularHomology ℤ (skeletonLT (univ : Set HemiIcosahedron.Space) 0) 2 ⊗
        ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨e⟩
  exact not_isZero_relativeCellularHomologyWithCoefficients_projectivePlane_zmod_two
    (((tensorRight (ModuleCat.of ℤ (ZMod 2))).map_isZero
      HemiIcosahedron.isZero_homology_relativeCellularChainComplex_two).of_iso e)

/-- The homology of the real projective plane vanishes in degrees `3` and above, with every
coefficient module. -/
theorem isZero_relativeCellularHomologyWithCoefficients_projectivePlane (q : ℕ)
    (π : ModuleCat.{0} ℤ) :
    IsZero ((relativeCellularHomologyWithCoefficients ℤ
      (skeletonLT (univ : Set HemiIcosahedron.Space) 0) (q + 3)).obj π) :=
  HomologicalComplex.isZero_homology_tensorRight _ π (q + 3)
    (isZero_relativeCellularChainComplex_X ℤ _ (q + 3) fun i =>
      ((HemiIcosahedron.isEmpty_cell_add_three q).false i).elim)

end ProjectivePlane

end Topology.CWComplex.Subcomplex
