import Canon.Lemmas.DerivedGeometry.SingularSupport.PullbackClass

/-!
# The singular codifferential of a smooth map

Let `f : A ⟶ B` be a map of semifree algebras whose linear complexes are exact above degree one,
with contractions.  If `f` is flat, and smooth on `H₀`, then the map from the classes of degree two
of `B` to the maps from the differentials of `A` to `B` is bijective.  So the singular
codifferential of `f` is an isomorphism: the singularities of `B` are the base change of those of
`A`.

## Main results

* `DerivedGeometry.tangentClassMap_bijective`: the map is bijective;
* `DerivedGeometry.exists_isRelatedClass_and_span_eq_top`,
  `DerivedGeometry.DG.eq_of_isRelatedClass_of_smooth`: every class of `A` has one related class of
  `B`, and these generate.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open DGModule FreeGenerators DG

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]
  [Fact (IsSemifree B)] (GA : FreeGenerators A) (GB : FreeGenerators B) {f : A ⟶ B}
  (hflat : IsFlatMap f) (hs : (mapZeroHomology f).toRingHom.Smooth)
  (hexactB : Amplitude.IsExactAfterTensor GB)
  (hcontractB : ∀ d, ∃ h : GB.linearPiece (d + 1) →ₗ[B.zeroHomology] GB.linearPiece (d + 2),
    ∀ z, GB.linearDiff (d + 1) (h (GB.linearDiff (d + 1) z)) = GB.linearDiff (d + 1) z)

include GA GB hflat hs hexactB hcontractB in
/-- Along a smooth map a class that vanishes on the differentials of the source vanishes. -/
theorem tangentClassMap_injective : Function.Injective (tangentClassMap f) := by
  refine (injective_iff_map_eq_zero _).2 fun η hη => ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective η
  obtain ⟨ψ, hψ⟩ := classValue_eq_of_mem_boundaries GA GB (f := f)
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hη))
  obtain ⟨θ, hθ⟩ := exists_trivial_values_of_smooth GA GB hflat hs (𝟙 B) (classValue GB GB g.1)
    (fun j hj => classValue_of_degree_ne GB GB (𝟙 B) (n := -1) g.2.1 (by omega))
    (fun z => by rw [evalValues_id, linearCombination_classValue_linearD]) ψ fun i _ => by
      rw [evalValues_id, ← classValue_comp_differentialsMap, Category.comp_id]
      exact hψ i
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    (mem_homBoundaries_of_classValue GB GB (𝟙 B) hexactB hcontractB (toValueModule g) θ hθ))

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

include GA GB hflat hs hexactB hcontractB hexact hcontract in
/-- Along a smooth map every class of maps from the differentials of the source comes from a class
of the target. -/
theorem tangentClassMap_surjective : Function.Surjective (tangentClassMap f) := fun ζ => by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
  obtain ⟨E, q, hEq, hnull, hinj, hsurj⟩ := exists_nullTests_factorization GA GB hflat hs
  subst hEq
  obtain ⟨e, he₁, he₀, he₂⟩ := CellExtension.exists_values_extending GA q (hnull 2 one_le_two)
    (classValue GA GB c.1)
    (fun i hi => classValue_of_degree_ne GA GB (E.incl ≫ q) (n := -1) c.2.1 (by omega))
    fun i _ => evalValues_classValue_linearPart_d GA GB (E.incl ≫ q) c (GA.gen i)
  obtain ⟨χ, hχ₁, hχ₂, ψ, hψ⟩ := exists_values_of_quasiIso GB (E.generators GA) q hinj hsurj e he₁
    (evalValues_linearD_eq_zero_of_gen (E.generators GA) he₁ he₂)
  obtain ⟨g, hg⟩ := exists_homCycles_classValue GB GB (𝟙 B) hexactB hcontractB χ hχ₁ fun j _ => by
    have h := hχ₂ (Finsupp.single j 1)
    rwa [GB.linearD_single, one_smul] at h
  refine ⟨homClass ⟨g.1, g.2⟩, QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
    (mem_homBoundaries_of_classValue GA GB (E.incl ≫ q) hexact hcontract _
      (fun i => ψ (E.baseIndex GA i)) fun i hi => ?_))⟩
  refine (map_sub GB.classZero _ _).trans ?_
  change classValue GA GB (AddMonoidHom.comp g.1 (differentialsMap (E.incl ≫ q))) i -
    classValue GA GB c.1 i = _
  rw [classValue_comp_differentialsMap GA GB (E.incl ≫ q) ⟨g.1, g.2⟩]
  let a := E.incl.hom.toAlgHom (GA.gen i)
  have ha : (E.generators GA).linearPart a ∈ (E.generators GA).linearPiece 1 :=
    (E.generators GA).mem_linearPiece.2 fun j hj => (E.generators GA).linearPart_apply_eq_zero
      (E.incl.hom.map_mem (GA.gen_mem i)) (by omega)
  have h : Finsupp.linearCombination B.zeroHomology χ (GB.linearPart (q.hom.toAlgHom a)) =
      valueDerivation (E.generators GA) q e a +
        valueDerivation (E.generators GA) q ψ (E.total.obj.d a) := by
    rw [← evalValues_id, linearPart_map GB (E.generators GA) q, hψ _ ha,
      ← FreeGenerators.linearPart_d]
    rfl
  rw [hg, show GB.linearPart ((E.incl ≫ q).hom.toAlgHom (GA.gen i)) =
    GB.linearPart (q.hom.toAlgHom a) from rfl, h, ← E.incl.hom.map_d,
    CellExtension.valueDerivation_incl, CellExtension.valueDerivation_incl, funext he₀,
    valueDerivation_gen, add_sub_cancel_left]
  rfl

end DerivedGeometry

namespace DerivedGeometry

open DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{u} k}
  [Fact (IsSemifree A)] [Fact (IsSemifree B)] (hA : IsSemifree A) (hB : IsSemifree B)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩) {f : A ⟶ B}
  (hflat : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
include hA hB hqA hqB hflat hs

/-- **The singular codifferential of a smooth map is an isomorphism**, here on linear functions. -/
theorem tangentClassMap_bijective : Function.Bijective (tangentClassMap f) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing B.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨m, y, hy⟩ := exists_surjective_classMap (A := B)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqA
  obtain ⟨eB, fB⟩ := (isQuasiSmoothAlgebra_iff GB).1 hqB
  have cA := Amplitude.exists_contraction GA x hx eA fA
  have cB := Amplitude.exists_contraction GB y hy eB fB
  rw [← mapZeroHomology_eq_zeroHomologyMap] at hs
  exact ⟨tangentClassMap_injective GA GB hflat hs eB cB,
    tangentClassMap_surjective GA GB hflat hs eB cB eA cA⟩

/-- Related classes exist along a smooth map and generate. -/
theorem exists_isRelatedClass_and_span_eq_top :
    (∀ ξ : DegreeTwoClass A, ∃ ξ', IsRelatedClass f ξ ξ') ∧
      Submodule.span B.zeroHomology {ξ' | ∃ ξ, IsRelatedClass f ξ ξ'} = ⊤ := by
  let e := LinearEquiv.ofBijective (tangentClassMap f)
    (tangentClassMap_bijective hA hB hqA hqB hflat hs)
  have he : ∀ ξ η, IsRelatedClass f ξ η ↔ η = e.symm (pullbackClass f ξ) := fun ξ η => by
    rw [isRelatedClass_iff_tangentClassMap, LinearEquiv.eq_symm_apply]
    rfl
  refine ⟨fun ξ => ⟨_, (he ξ _).2 rfl⟩, ?_⟩
  rw [show {η | ∃ ξ, IsRelatedClass f ξ η} = e.symm.toLinearMap '' Set.range (pullbackClass f) by
    ext η
    simp only [he, ← Set.range_comp, Set.mem_range, Set.mem_ofPred_eq, eq_comm]
    rfl, Submodule.span_image, span_range_pullbackClass hA hB hqA, Submodule.map_top,
    LinearEquiv.range]

/-- Related classes along a smooth map are unique. -/
theorem DG.eq_of_isRelatedClass_of_smooth {ξ : DegreeTwoClass A} {η η' : DegreeTwoClass B}
    (h : IsRelatedClass f ξ η) (h' : IsRelatedClass f ξ η') : η = η' :=
  (tangentClassMap_bijective hA hB hqA hqB hflat hs).1
    (((isRelatedClass_iff_tangentClassMap f).1 h).trans
      ((isRelatedClass_iff_tangentClassMap f).1 h').symm)

end DerivedGeometry
