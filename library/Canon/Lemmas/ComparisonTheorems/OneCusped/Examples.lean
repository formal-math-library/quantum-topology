/-
Spaces whose boundary as a 3-manifold is a single torus.
-/
import Canon.Lemmas.BorderedFloer.DoubledBoundaryTorus
import Canon.Lemmas.BorderedFloer.MoebiusCircle

/-!
# Spaces bounded by one torus

The boundary is a torus for each of these five spaces, and each of the last four lacks just one
property of the first, the solid torus: without its core circle it is not compact, with a
three-sphere beside it it is not connected, the three-sphere with a torus attached is not
Hausdorff, and the Möbius band times the circle is not orientable.

## Main results

* `ComparisonTheorems.OneCusped.boundary_solidTorus`, `ComparisonTheorems.OneCusped.boundary_punctured`,
  `ComparisonTheorems.OneCusped.boundary_sum_sphere`, `ComparisonTheorems.OneCusped.boundary_doubled`,
  `ComparisonTheorems.OneCusped.boundary_moebiusCircle`: the boundary is homeomorphic to the torus.
-/

noncomputable section

open Set Topology BorderedFloer BorderedFloer.SolidTorus

namespace ComparisonTheorems.OneCusped

/-- The torus of radius two in the solid torus is a torus. -/
def edgeHomeomorph : edge ≃ₜ Circle × Circle where
  toFun x := (⟨(x.1.1 : ℂ) / 2, by
    simp [Submonoid.unitSphere, show ‖(x.1.1 : ℂ)‖ = 2 from x.2]⟩, x.1.2)
  invFun y := ⟨polar ⟨2, zero_le_two, le_rfl⟩ y.1 y.2, by simp [edge, norm_polar]⟩
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext (by simp [polar, mul_div_cancel₀])) rfl)
  right_inv y := Prod.ext (Subtype.ext (by simp [polar])) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_polar ?_ ?_ ?_) _ <;> fun_prop

/-- The boundary of the solid torus is a torus. -/
theorem boundary_solidTorus :
    Nonempty (TopManifold.boundary 3 SolidTorus.Space ≃ₜ Circle × Circle) :=
  ⟨(Homeomorph.setCongr boundary_space).trans edgeHomeomorph⟩

/-- The boundary of the solid torus without its core circle is a torus. -/
theorem boundary_punctured :
    Nonempty (TopManifold.boundary 3 Punctured ≃ₜ Circle × Circle) := by
  have h : Subtype.val '' TopManifold.boundary 3 Punctured = edge := by
    rw [SolidTorus.boundary_punctured]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, fun h0 => ?_⟩, hx, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · simp [edge, h0] at hx
  exact ⟨(isOpenEmbedding_punctured.isEmbedding.homeomorphImage _).trans
    ((Homeomorph.setCongr h).trans edgeHomeomorph)⟩

/-- The boundary of the solid torus with a three-sphere beside it is a torus. -/
theorem boundary_sum_sphere :
    Nonempty (TopManifold.boundary 3 (SolidTorus.Space ⊕ Sphere3) ≃ₜ Circle × Circle) :=
  ⟨(Homeomorph.setCongr SolidTorus.boundary_sum_sphere).trans
    ((IsEmbedding.inl.homeomorphImage edge).symm.trans edgeHomeomorph)⟩

/-- The boundary of the three-sphere with a torus attached is that torus. -/
theorem boundary_doubled : Nonempty (TopManifold.boundary 3 Doubled ≃ₜ Circle × Circle) :=
  ⟨(Homeomorph.setCongr SolidTorus.boundary_doubled).trans
    ((isOpenEmbedding_doubled_inl.isEmbedding.homeomorphImage edge).symm.trans edgeHomeomorph)⟩

/-- A subset of a Hausdorff space is a torus if the plane maps continuously onto it and the fibres
are the translates of the lattice `ℤ × ℤ`. -/
theorem nonempty_homeomorph_of_lattice {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
    {φ : ℝ × ℝ → M} (hφ : Continuous φ) (hS : range φ = S)
    (h : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let q : C(ℝ × ℝ, AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    ⟨Prod.map QuotientAddGroup.mk QuotientAddGroup.mk, by fun_prop⟩
  have hq : IsQuotientMap q := (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have key : ∀ x y, q x = q y ↔ φ x = φ y := fun x y => by
    rw [h]
    simp [q, Prod.ext_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff,
      sub_eq_iff_eq_add', eq_comm]
  have hfac : Function.FactorsThrough (⟨φ, hφ⟩ : C(ℝ × ℝ, M)) q := fun x y => (key x y).1
  let F : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), M) := hq.lift ⟨φ, hφ⟩ hfac
  have hF : ∀ x, F (q x) = φ x := DFunLike.congr_fun (hq.lift_comp ⟨φ, hφ⟩ hfac)
  have hinj : Function.Injective F := fun p p' e => by
    obtain ⟨x, rfl⟩ := hq.surjective p
    obtain ⟨x', rfl⟩ := hq.surjective p'
    rw [hF, hF] at e
    exact (key _ _).2 e
  have hrange : range F = S := by
    rw [← hS, ← hq.surjective.range_comp]
    exact congrArg range (funext hF)
  exact ⟨((Homeomorph.setCongr hrange.symm).trans
    (F.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero))⟩

/-- The boundary of the Möbius band times the circle is a torus. -/
theorem boundary_moebiusCircle :
    Nonempty (TopManifold.boundary 3 MoebiusCircle.Space ≃ₜ Circle × Circle) := by
  have := MoebiusCircle.isTopologicalManifold_space.2.1
  exact nonempty_homeomorph_of_lattice MoebiusCircle.continuous_param
    (MoebiusCircle.range_param.trans MoebiusCircle.boundary_space.symm) MoebiusCircle.param_eq_iff

end ComparisonTheorems.OneCusped

end
