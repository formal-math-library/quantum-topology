import Canon.Lemmas.Cluster.TorusGluingAutomorphism

/-!
# A torus glued to itself along `A ↦ 2 / A` is not covered by one chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

/-- In a scheme glued from copies of the torus `G_m` over the integers, if the coordinate of
some copy is the rational function `2 / A` on the copy of the root, then the copy of the root
is not the whole scheme: the birational map `A ↦ 2 / A` is not an isomorphism of `G_m` over the
integers, because `2` is not invertible. -/
theorem IsTorusGluing.not_isIso_of_coordinate_eq_two_div {V : Type} {root v : V}
    {c : V → Fin 1 → (torus (Fin 1)).functionField} {X : Scheme.{0}}
    {ι : V → (torus (Fin 1) ⟶ X)} (h : IsTorusGluing root c X ι)
    (hc : c v 0 = (1 + 1) / torus.coordinate 0) : ¬ IsIso (ι root) := by
  intro hiso
  obtain ⟨_, himm, -, hcoord, -⟩ := h
  have := himm v
  have := himm root
  obtain ⟨F, hF, hF'⟩ := hcoord v 0
  rw [hc] at hF'
  let φ : CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ⟶
      CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) := Spec.preimage (ι v ≫ inv (ι root))
  have hφ : Spec.map (CommRingCat.ofHom φ.hom) ≫ ι root = ι v := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.hom)) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    infer_instance
  have h1 : (Spec.map (CommRingCat.ofHom φ.hom)).functionFieldPullback.hom
      ((1 + 1) / torus.coordinate 0) = torus.coordinate 0 := by
    rw [← hF', ← GluedComparison.functionFieldPullback_comp_apply, ← hF]
    exact MonomialGluing.functionFieldPullback_congr_apply hφ F
  set x : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := AddMonoidAlgebra.single (Pi.single 0 1) 1 with hx
  have hA : torus.coordinate (0 : Fin 1) =
      algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField x := rfl
  have hfrac : IsFractionRing (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField :=
    functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)))
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField) :=
    IsFractionRing.injective _ _
  have hxu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(Pi.single 0 1)) 1) ?_
    rw [hx, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  have hne : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
      (φ.hom x) ≠ 0 := ((hxu.map φ.hom).map (algebraMap _ _)).ne_zero
  have h2 : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
      (φ.hom x) * algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField x =
      1 + 1 := by
    have h3 := h1
    rw [map_div₀, map_add, map_one, hA, torus.functionFieldPullback_specMap_algebraMap,
      div_eq_iff hne] at h3
    rw [h3, mul_comm]
  have h4 : φ.hom x * x = 1 + 1 := hinj (by rw [map_mul, h2, map_add, map_one])
  have h5 : IsUnit ((1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) + 1) := h4 ▸ (hxu.map φ.hom).mul hxu
  have h6 := h5.map (AddMonoidAlgebra.lift ℤ ℤ (Fin 1 → ℤ) 1)
  rw [map_add, map_one] at h6
  rcases Int.isUnit_iff.1 h6 with h | h <;> omega

end CoordinateSeed

end Cluster
