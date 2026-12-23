import Canon.AlgebraicTopology.HomologyTheory.Coefficients

section

universe u v w

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

namespace HomologyTheory.Coefficients.Sanity

/-- A smash product whose first factor is a point is a point. -/
theorem subsingleton_smashProduct_punit {Y : Type u} (y₀ : Y) :
    Subsingleton (SmashProduct PUnit.unit.{u + 1} y₀) :=
  ⟨fun a b ↦ by
    induction a using Quot.ind
    induction b using Quot.ind
    exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

/-- The empty space has no singular simplices. -/
theorem isEmpty_toSSet_pempty (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1})) _⦋n⦌) := by
  refine ⟨fun σ ↦ ?_⟩
  obtain ⟨f⟩ := σ
  exact PEmpty.elim
    ((show SimplexCategory.toTop.obj ⦋n⦌ ⟶ TopCat.of PEmpty from f).hom (Classical.arbitrary _))

/-- Agreement (Hatcher's boundary formula in degree 1): in Mathlib's chains with coefficients in
an abelian group `G`, the boundary of `g σ` for the singular 1-simplex `σ` given by a path `f` is
`g σ(1) - g σ(0)`, the endpoint minus the starting point.
Catalogue: ht-def-chains-with-coefficients. -/
theorem singularChainComplexFunctor_d_path (G : ModuleCat.{u} ℤ) (X : TopCat.{u})
    (f : TopCat.I ⟶ X) :
    (TopCat.toSSet.obj X).ιChainComplex (R := G) (TopCat.toSSetObj₁Equiv.symm f) ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).obj X).d 1 0 =
      (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (f 1)) -
        (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (f 0)) := by
  change _ ≫ ((TopCat.toSSet.obj X).chainComplex G).d (0 + 1) 0 = _
  rw [SSet.ιChainComplex_d]
  simp only [Nat.reduceAdd, Int.reduceNeg, Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, pow_zero, TopCat.δ_zero_toSSetObj₁Equiv.symm, one_smul, Nat.mod_succ, pow_one,
    TopCat.δ_one_toSSetObj₁Equiv.symm, neg_smul]
  exact (sub_eq_add_neg (G := G ⟶ ((TopCat.toSSet.obj X).chainComplex G).X 0) _ _).symm

/-- Characterisation (Hatcher's boundary formula in every degree): in `C_*(X; G)`,
`∂(g σ) = Σⱼ (-1)ʲ g (σ ∘ δʲ)` for every singular `(n+1)`-simplex `σ`.
Catalogue: ht-def-chains-with-coefficients. -/
theorem singularChainComplexFunctor_d_ι (G : ModuleCat.{u} ℤ) (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := G) σ ≫
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).obj X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (TopCat.toSSet.obj X).ιChainComplex
        ((ConcreteCategory.hom (SimplicialObject.δ (TopCat.toSSet.obj X) i)) σ) :=
  SSet.ιChainComplex_d _ _ σ

/-- Degenerate case: `C_n(∅; G) = 0` in every degree.
Catalogue: ht-def-chains-with-coefficients. -/
theorem isZero_singularChainComplexFunctor_pempty (G : ModuleCat.{u} ℤ) (n : ℕ) :
    IsZero ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).obj
      (TopCat.of PEmpty.{u + 1})).X n) := by
  rw [IsZero.iff_id_eq_zero]
  exact SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}))
    fun σ ↦ (isEmpty_toSSet_pempty.{u} n).elim σ

/-- Relative chains, degenerate case `A = X`: the relative chain complex
`C_*(X, X; G) = coker(C_*(X; G) → C_*(X; G))` is zero.
Catalogue: ht-def-chains-with-coefficients. -/
theorem isZero_cokernel_singularChainComplexFunctor_map_id (G : ModuleCat.{u} ℤ)
    (X : TopCat.{u}) :
    IsZero (cokernel (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).map (𝟙 X))) :=
  isZero_cokernel_of_epi _

/-- Relative chains, degenerate case `A = ∅`: the quotient map
`C_*(X; G) → C_*(X, ∅; G) = coker(C_*(∅; G) → C_*(X; G))` is an isomorphism.
Catalogue: ht-def-chains-with-coefficients. -/
theorem isIso_cokernel_π_singularChainComplexFunctor_pempty (G : ModuleCat.{u} ℤ)
    (X : TopCat.{u}) (i : TopCat.of PEmpty.{u + 1} ⟶ X) :
    IsIso (cokernel.π (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).map i)) :=
  cokernel.π_of_zero (by
    ext n : 1
    exact (isZero_singularChainComplexFunctor_pempty G n).eq_of_src _ _)

section Augmentation

variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]

/-- Characterisation: `ε(1 · σ) = 1` for every singular `0`-simplex `σ`; the augmentation is the
identity on each summand `R` of `S_0(X; R)`.
Catalogue: ht-def-augmentation-map. -/
theorem ι_singularChainAugmentation (R : C) (X : TopCat.{u}) (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫ TopCat.singularChainAugmentation R X = 𝟙 R :=
  Sigma.ι_desc _ _

/-- Agreement with Mathlib (`Sigma.desc`, `SSet.π₀.fromChainComplexXZero`): `ε` factors as
the map `SSet.π₀.fromChainComplexXZero` from `S_0(X; R)` to the coproduct of copies of `R`
indexed by the path components, followed by the map `Sigma.desc` out of that coproduct that is
the identity of `R` on each summand.
Catalogue: ht-def-augmentation-map. -/
theorem singularChainAugmentation_eq_fromChainComplexXZero_desc (R : C) (X : TopCat.{u}) :
    TopCat.singularChainAugmentation R X =
      SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) R ≫ Sigma.desc fun _ ↦ 𝟙 R := by
  refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) fun x ↦ ?_
  rw [ι_singularChainAugmentation, SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_desc]

/-- Characterisation: `ε ∘ ∂₁ = 0`, `ε(σ(1) - σ(0)) = 0`, so `ε` passes to homology.
Catalogue: ht-def-augmentation-map. -/
theorem d_singularChainAugmentation (R : C) (X : TopCat.{u}) :
    (((singularChainComplexFunctor C).obj R).obj X).d 1 0 ≫
      TopCat.singularChainAugmentation R X = 0 :=
  (congrArg (fun g ↦ (((singularChainComplexFunctor C).obj R).obj X).d 1 0 ≫ g)
    (singularChainAugmentation_eq_fromChainComplexXZero_desc R X)).trans
    ((SSet.π₀.d_fromChainComplexXZero_assoc (TopCat.toSSet.obj X) R 1 _).trans zero_comp)

/-- Agreement with Mathlib's `ε_*` (`TopCat.singularHomology₀ε`): on the homology class of a
singular `0`-simplex `σ`, `ε_*[σ] = ε(σ)`.
Catalogue: ht-def-augmentation-map. -/
theorem singularHomology₀ε_homologyπ [CategoryWithHomology C] (R : C) (X : TopCat.{u})
    (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    ((TopCat.toSSet.obj X).chainComplex R).liftCycles ((TopCat.toSSet.obj X).ιChainComplex x) 0
        (by simp only [ChainComplex.next_nat_zero])
        (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true,
          HomologicalComplex.shape, comp_zero]) ≫
        ((TopCat.toSSet.obj X).chainComplex R).homologyπ 0 ≫ X.singularHomology₀ε R =
      (TopCat.toSSet.obj X).ιChainComplex x ≫ TopCat.singularChainAugmentation R X := by
  rw [ι_singularChainAugmentation]
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ _

/-- Degenerate case (the empty space): `S_0(∅; R) = 0`, so `ε = 0`.
Catalogue: ht-def-augmentation-map. -/
theorem singularChainAugmentation_empty (R : C) :
    TopCat.singularChainAugmentation R (TopCat.of PEmpty.{u + 1}) = 0 :=
  SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}))
    fun σ ↦ (isEmpty_toSSet_pempty.{u} 0).elim σ

end Augmentation

/-- Test (`ε(Σ rᵢσᵢ) = Σ rᵢ`): with integer coefficients, the augmentation of the `0`-chain
`2 [0] + 5 [1]` on the real line is `7`.
Catalogue: ht-def-augmentation-map. -/
theorem singularChainAugmentation_two_add_five :
    (TopCat.singularChainAugmentation (ModuleCat.of ℤ ℤ) (TopCat.of ℝ)).hom
        (((TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
            (TopCat.toSSetObj₀Equiv.symm (0 : ℝ))).hom 2 +
          ((TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
            (TopCat.toSSetObj₀Equiv.symm (1 : ℝ))).hom 5) = 7 := by
  have key : ∀ (x : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋0⦌) (r : ℤ),
      (TopCat.singularChainAugmentation (ModuleCat.of ℤ ℤ) (TopCat.of ℝ)).hom
        (((TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := ModuleCat.of ℤ ℤ) x).hom r) = r :=
    fun x r ↦ congrArg (fun f ↦ f.hom r)
      (ι_singularChainAugmentation (ModuleCat.of ℤ ℤ) (TopCat.of ℝ) x)
  refine (map_add (TopCat.singularChainAugmentation (ModuleCat.of ℤ ℤ) (TopCat.of ℝ)).hom
    _ _).trans ?_
  rw [key, key]
  norm_num

end HomologyTheory.Coefficients.Sanity

end
end
