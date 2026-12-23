import Canon.Lemmas.Cluster.TorusGluingTwoDiv

/-!
# A torus glued to itself along `A ↦ 2 / A` is not a torus

A scheme glued from copies of the torus `G_m` over the integers, one of which has the coordinate
`2 / A` on the copy of the root, is not isomorphic to `G_m`.  The torus has exactly one point
with values in the field with two elements, so an isomorphism would make the two copies meet at
a point over the prime `2`; there the coordinate `A` of one copy is invertible, while the
function `2 / A` of the other copy vanishes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

/-- The ring of Laurent polynomials in one variable over the integers has at most one ring
homomorphism to the field with two elements: a monomial is invertible, so it is sent to `1`. -/
theorem torus.ringHom_zmod_two_ext
    (f g : AddMonoidAlgebra ℤ (Fin 1 → ℤ) →+* ZMod 2) : f = g := by
  have key (k : AddMonoidAlgebra ℤ (Fin 1 → ℤ) →+* ZMod 2) (w : Fin 1 → ℤ) :
      k (AddMonoidAlgebra.single w 1) = 1 := by
    have h : k (AddMonoidAlgebra.single w 1) * k (AddMonoidAlgebra.single (-w) 1) = 1 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def, map_one]
    generalize k (AddMonoidAlgebra.single w 1) = a at h
    generalize k (AddMonoidAlgebra.single (-w) 1) = b at h
    revert a b
    decide
  refine AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun v => ?_)
  show f (AddMonoidAlgebra.single (Multiplicative.toAdd v) 1) =
    g (AddMonoidAlgebra.single (Multiplicative.toAdd v) 1)
  rw [key f, key g]

/-- An open immersion between the spectra of a domain `R` is an isomorphism on local rings: for
a prime `q` of the source, every element `r` of `R` is, after the ring homomorphism `φ`, a
quotient of two elements whose denominator lies outside `q`. -/
theorem exists_map_eq_mul_of_isOpenImmersion_specMap {R : Type} [CommRing R] [IsDomain R]
    (φ : R →+* R) [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (q : Ideal R) [q.IsPrime]
    (r : R) : ∃ a s : R, φ s ∉ q ∧ φ a = r * φ s := by
  let p : PrimeSpectrum (CommRingCat.of R) := ⟨q, inferInstance⟩
  have hiso : IsIso ((Spec.map (CommRingCat.ofHom φ)).stalkMap
      (show ↥(Spec (CommRingCat.of R)) from p)) := inferInstance
  have hiso' : IsIso (CommRingCat.ofHom (Localization.localRingHom
      (p.comap (CommRingCat.ofHom φ).hom).asIdeal p.asIdeal (CommRingCat.ofHom φ).hom rfl)) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom φ) p)).1 hiso
  have hbij := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Localization.localRingHom
      (p.comap (CommRingCat.ofHom φ).hom).asIdeal p.asIdeal (CommRingCat.ofHom φ).hom rfl))
  obtain ⟨y, hy⟩ := hbij.2 (algebraMap R (Localization.AtPrime q) r)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (p.comap (CommRingCat.ofHom φ).hom).asIdeal.primeCompl y
  have hy' : IsLocalization.mk' (Localization.AtPrime q) (φ a)
      (⟨φ s, s.2⟩ : q.primeCompl) = algebraMap R (Localization.AtPrime q) r := by
    rw [← hy]
    exact (Localization.localRingHom_mk' (p.comap (CommRingCat.ofHom φ).hom).asIdeal q φ rfl
      a s).symm
  rw [IsLocalization.mk'_eq_iff_eq_mul] at hy'
  refine ⟨a, s, s.2, ?_⟩
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime q)) :=
    IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors
  exact hinj (by rw [hy', map_mul])

/-- A scheme glued from copies of the torus `G_m` over the integers in which the coordinate of
some copy is the rational function `2 / A` on the copy of the root is not isomorphic to the
torus `G_m`: over the prime `2` the two copies are not glued at all, so the fibre of the scheme
over `2` is not irreducible, or the two copies would meet at a point over `2`, where `2 / A`
vanishes and `A` does not. -/
theorem IsTorusGluing.not_nonempty_iso_torus_of_coordinate_eq_two_div {V : Type} {root v : V}
    {c : V → Fin 1 → (torus (Fin 1)).functionField} {X : Scheme.{0}}
    {ι : V → (torus (Fin 1) ⟶ X)} (h : IsTorusGluing root c X ι)
    (hc : c v 0 = (1 + 1) / torus.coordinate 0) : ¬ Nonempty (X ≅ torus (Fin 1)) := by
  rintro ⟨e⟩
  obtain ⟨_, himm, -, hcoord, -⟩ := h
  have := himm v
  have := himm root
  obtain ⟨F, hF, hF'⟩ := hcoord v 0
  rw [hc] at hF'
  let φ₀ : CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ⟶
      CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) := Spec.preimage (ι root ≫ e.hom)
  let φ₁ : CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ⟶
      CommRingCat.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) := Spec.preimage (ι v ≫ e.hom)
  have hφ₀ : Spec.map (CommRingCat.ofHom φ₀.hom) ≫ e.inv = ι root := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hφ₁ : Spec.map (CommRingCat.ofHom φ₁.hom) ≫ e.inv = ι v := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  have i₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀.hom)) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    infer_instance
  have i₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₁.hom)) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    infer_instance
  set G : (torus (Fin 1)).functionField := e.inv.functionFieldPullback.hom F with hG
  have h1 : (Spec.map (CommRingCat.ofHom φ₁.hom)).functionFieldPullback.hom G =
      torus.coordinate 0 := by
    rw [← hF, hG, ← GluedComparison.functionFieldPullback_comp_apply]
    exact MonomialGluing.functionFieldPullback_congr_apply hφ₁ F
  have h0 : (Spec.map (CommRingCat.ofHom φ₀.hom)).functionFieldPullback.hom G =
      (1 + 1) / torus.coordinate 0 := by
    rw [← hF', hG, ← GluedComparison.functionFieldPullback_comp_apply]
    exact MonomialGluing.functionFieldPullback_congr_apply hφ₀ F
  set x : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := AddMonoidAlgebra.single (Pi.single 0 1) 1 with hx
  have hA : torus.coordinate (0 : Fin 1) =
      algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField x := rfl
  have hfrac : IsFractionRing (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField :=
    functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ (Fin 1 → ℤ)))
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField) :=
    IsFractionRing.injective _ _
  have hdom : IsDomain (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) := hinj.isDomain _
  have hxu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(Pi.single 0 1)) 1) ?_
    rw [hx, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  let π : AddMonoidAlgebra ℤ (Fin 1 → ℤ) →+* ZMod 2 :=
    (AddMonoidAlgebra.lift ℤ (ZMod 2) (Fin 1 → ℤ) 1).toRingHom
  have hπ₀ : π.comp φ₀.hom = π := torus.ringHom_zmod_two_ext _ _
  have hπ₁ : π.comp φ₁.hom = π := torus.ringHom_zmod_two_ext _ _
  have hnzd : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have hdom₂ : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
  have hprime : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  obtain ⟨a, s, hs, has⟩ :=
    exists_map_eq_mul_of_isOpenImmersion_specMap φ₁.hom (RingHom.ker π) x
  have hs' : π s ≠ 0 := fun h0 => hs (by
    rw [RingHom.mem_ker, ← RingHom.comp_apply, hπ₁, h0])
  have hφ₁s : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
      (φ₁.hom s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    rintro h0
    exact hs (by rw [h0]; exact zero_mem _)
  have hφ₀s : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
      (φ₀.hom s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    rintro h0
    apply hs'
    rw [← hπ₀, RingHom.comp_apply, h0, map_zero]
  have hxne : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField x ≠ 0 :=
    (hxu.map (algebraMap _ _)).ne_zero
  have hG' : G = algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField a /
      algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField s := by
    refine (Spec.map (CommRingCat.ofHom φ₁.hom)).functionFieldPullback.hom.injective ?_
    rw [h1, map_div₀, torus.functionFieldPullback_specMap_algebraMap,
      torus.functionFieldPullback_specMap_algebraMap, has, map_mul, hA,
      mul_div_assoc, div_self hφ₁s, mul_one]
  have h2 : algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
      (φ₀.hom a) * algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField x =
      (1 + 1) * algebraMap (AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (torus (Fin 1)).functionField
        (φ₀.hom s) := by
    have h3 := h0
    rw [hG', map_div₀, torus.functionFieldPullback_specMap_algebraMap,
      torus.functionFieldPullback_specMap_algebraMap, hA, div_eq_div_iff hφ₀s hxne] at h3
    exact h3
  have h4 : φ₀.hom a * x = (1 + 1) * φ₀.hom s :=
    hinj (by rw [map_mul, h2, map_mul, map_add, map_one])
  have h5 : π a * π x = (1 + 1) * π (φ₀.hom s) := by
    have := congrArg π h4
    rw [map_mul, map_mul, map_add, map_one, ← RingHom.comp_apply, hπ₀] at this
    exact this
  have h6 : π a = π x * π s := by
    have h7 := congrArg π has
    rw [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply π φ₁.hom s, hπ₁] at h7
    exact h7
  obtain ⟨y, hy⟩ := (hxu.map π).exists_right_inv
  generalize π a = A at h5 h6
  generalize π x = B at h5 h6 hy
  generalize π s = S at h6 hs'
  generalize π (φ₀.hom s) = W at h5
  revert A B S W y
  decide

end CoordinateSeed

end Cluster
