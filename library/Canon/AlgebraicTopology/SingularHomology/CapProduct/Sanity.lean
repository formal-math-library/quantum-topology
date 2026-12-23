import Canon.AlgebraicTopology.SingularHomology.CapProduct

universe u

noncomputable section

open CategoryTheory Limits Simplicial

namespace CapProductSanity

variable (R : Type u) [CommRing R]

/-- The unit `1 ∈ C⁰(X; R)`: the `0`-cochain with value `1` on every singular `0`-simplex. -/
def augmentationCochain (X : TopCat.{u}) :
    ((TopCat.singularChainComplex R).obj X).X 0 ⟶ ModuleCat.of R R :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0)
    fun _ => 𝟙 _

/-- The unit `1 ∈ C⁰(X, ∅; R)` of the pair `(X, ∅)`: `1` descended through `C_*(∅) = 0`. -/
def emptyPairAugmentation (X : TopCat.{u}) :
    (TopPair.singularChainComplex R (TopPair.ofSubset (∅ : Set X))).X 0 ⟶ ModuleCat.of R R :=
  Cofork.IsColimit.desc (isColimitOfHasCokernelOfPreservesColimit (HomologicalComplex.eval _ _ 0)
      ((TopCat.singularChainComplex R).map (TopPair.ofSubset (∅ : Set X)).map))
    (augmentationCochain R X) (by
      refine Eq.trans ?_ zero_comp.symm
      exact SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of (∅ : Set X)))
        (R := ModuleCat.of R R) fun σ => False.elim ((TopCat.of (∅ : Set X)).toSSetObjEquiv _ σ
          default).2)

/-- A map descended through a colimit cofork in `ModuleCat`, on the image of `π`, is the map. -/
theorem cofork_desc_π_apply {M N W : ModuleCat.{u} R} {f g : M ⟶ N} {s : Cofork f g}
    (hs : IsColimit s) (k : N ⟶ W) (hk : f ≫ k = g ≫ k) (x : N) :
    (Cofork.IsColimit.desc hs k hk).hom (s.π.hom x) = k.hom x :=
  congrArg (fun h => ModuleCat.Hom.hom h x) (Cofork.IsColimit.π_desc' hs k hk)

/-- `1 ∈ C⁰` takes the value `1` on every singular `0`-simplex. -/
theorem augmentationCochain_simplexChain (X : TopCat.{u}) (τ : (TopCat.toSSet.obj X) _⦋0⦌) :
    (augmentationCochain R X).hom (TopCat.simplexChain R τ) = 1 :=
  congrArg (fun g => ModuleCat.Hom.hom g 1) (Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0) (fun _ => 𝟙 _) τ)

/-- The unit of `(X, ∅)` restricts to the unit of `X`, on elements. -/
theorem emptyPairAugmentation_apply (X : TopCat.{u})
    (c : ((TopCat.singularChainComplex R).obj X).X 0) :
    (emptyPairAugmentation R X).hom (((cokernel.π ((TopCat.singularChainComplex R).map
      (TopPair.ofSubset (∅ : Set X)).map)).f 0).hom c) = (augmentationCochain R X).hom c :=
  cofork_desc_π_apply R _ _ _ c

/-- `[v₀, v₁] = 𝟙` in `⦋1 + 0⦌`. -/
theorem subinterval_zero_one_one_zero :
    SimplexCategory.subinterval (n := 1 + 0) 0 1 (by omega) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

/-- `[v₀, v₁] = 𝟙` in `⦋0 + 1⦌`. -/
theorem subinterval_zero_one_zero_one :
    SimplexCategory.subinterval (n := 0 + 1) 0 1 (by omega) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

/-- The front edge `[v₀, v₁]` of `⦋2⦌` is `δ 2`. -/
theorem subinterval_zero_one_two :
    SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
  ext i; fin_cases i <;> rfl

/-- The back edge `[v₁, v₂]` of `⦋2⦌` is `δ 0`. -/
theorem subinterval_one_one_two :
    SimplexCategory.subinterval (n := 1 + 1) 1 1 (by omega) = SimplexCategory.δ 0 := by
  ext i; fin_cases i <;> rfl

/-- The front edge `[v₀, v₁]` of `⦋3⦌` is `δ 3 ∘ δ 2`. -/
theorem subinterval_zero_one_three :
    SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) =
      SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.δ (n := 2) 3 := by
  ext i; fin_cases i <;> rfl

/-- The back face `[v₁, v₂, v₃]` of `⦋3⦌` is `δ 0`. -/
theorem subinterval_one_two_three :
    SimplexCategory.subinterval (n := 1 + 2) 1 2 (by omega) = SimplexCategory.δ (n := 2) 0 := by
  ext i; fin_cases i <;> rfl

/-- A point has exactly one singular `n`-simplex. -/
theorem point_simplex_eq {n : ℕ} (x y : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋n⦌) :
    x = y :=
  ((TopCat.of PUnit.{u + 1}).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)

/-- For a singular `2`-simplex `σ`: `σ ⌢ φ = φ(d₂σ) · d₀σ` (front edge `[v₀, v₁]` evaluated, back
edge `[v₁, v₂]` scaled). Catches the faces swapped (Spanier's `φ ⌢ σ` order, cochain on the back
face) or both faces taken at the front.
Catalogue: ht-def-cap-product. -/
theorem capProductSimplex_one_one (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋1 + 1⦌)
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) X).X 1) :
    TopCat.capProductSimplex R X 1 1 σ φ =
      ModuleCat.Hom.hom φ (TopCat.simplexChain R ((TopCat.toSSet.obj X).map
        (SimplexCategory.δ 2).op σ)) •
        TopCat.simplexChain R ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op σ) := by
  simp [TopCat.capProductSimplex, subinterval_zero_one_two, subinterval_one_one_two]

/-- For a singular `3`-simplex `σ` and a `1`-cochain: `σ ⌢ φ = φ(σ|[v₀, v₁]) · d₀σ`, the edge
`[v₀, v₁] = d₂d₃σ` evaluated, the back `2`-face `[v₁, v₂, v₃]` scaled. Catches the faces swapped
when `ℓ ≠ m` (the evaluated face then has the wrong dimension's position).
Catalogue: ht-def-cap-product. -/
theorem capProductSimplex_one_two (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋1 + 2⦌)
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) X).X 1) :
    TopCat.capProductSimplex R X 1 2 σ φ =
      ModuleCat.Hom.hom φ (TopCat.simplexChain R ((TopCat.toSSet.obj X).map
        (SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.δ (n := 2) 3).op σ)) •
        TopCat.simplexChain R ((TopCat.toSSet.obj X).map (SimplexCategory.δ (n := 2) 0).op σ) := by
  simp [TopCat.capProductSimplex, subinterval_zero_one_three, subinterval_one_two_three]

/-- The cap product of the chain of a simplex `σ` is `σ ⌢ −`: the linear extension agrees with the
formula on the basis. Catches a `capProduct` whose family is not `capProductSimplex`.
Catalogue: ht-def-cap-product. -/
theorem capProduct_simplexChain (X : TopCat.{u}) (ℓ m : ℕ) (σ : (TopCat.toSSet.obj X) _⦋ℓ + m⦌) :
    TopCat.capProduct R X ℓ m (TopCat.simplexChain R σ) = TopCat.capProductSimplex R X ℓ m σ := by
  rw [TopCat.capProduct]
  erw [SSet.isColimitChainComplexXCofan_desc_apply]
  simp

/-- `capProduct` on a singular `2`-simplex: `σ ⌢ φ = φ(d₂σ) · d₀σ`. Catches the back face taken
at the front, or the faces swapped, in the linear extension.
Catalogue: ht-def-cap-product. -/
theorem capProduct_one_one (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋1 + 1⦌)
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) X).X 1) :
    TopCat.capProduct R X 1 1 (TopCat.simplexChain R σ) φ =
      ModuleCat.Hom.hom φ (TopCat.simplexChain R ((TopCat.toSSet.obj X).map
        (SimplexCategory.δ 2).op σ)) •
        TopCat.simplexChain R ((TopCat.toSSet.obj X).map (SimplexCategory.δ 0).op σ) := by
  rw [capProduct_simplexChain]
  exact capProductSimplex_one_one R X σ φ

/-- The Kronecker pairing: `ε(σ ⌢ φ) = φ(σ)` for a singular `1`-simplex and a `1`-cochain.
Catches a sign `(-1)^ℓ` and a cochain evaluated on a face other than the whole simplex.
Catalogue: ht-def-cap-product. -/
theorem capProduct_kronecker (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋1 + 0⦌)
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) X).X 1) :
    (augmentationCochain R X).hom (TopCat.capProduct R X 1 0 (TopCat.simplexChain R σ) φ) =
      ModuleCat.Hom.hom φ (TopCat.simplexChain R σ) := by
  rw [capProduct_simplexChain]
  simp [TopCat.capProductSimplex, subinterval_zero_one_one_zero]
  exact (congrArg (_ * ·) (augmentationCochain_simplexChain R X _)).trans (mul_one _)

/-- The unit: `σ ⌢ 1 = σ` for a singular `1`-simplex. Catches a zero map and
a back face that is not the whole simplex when `ℓ = 0`.
Catalogue: ht-def-cap-product. -/
theorem capProduct_unit (X : TopCat.{u}) (σ : (TopCat.toSSet.obj X) _⦋0 + 1⦌) :
    TopCat.capProduct R X 0 1 (TopCat.simplexChain R σ) (augmentationCochain R X) =
      TopCat.simplexChain R σ := by
  rw [capProduct_simplexChain]
  simp [TopCat.capProductSimplex, subinterval_zero_one_zero_one]
  exact (congrArg (· • TopCat.simplexChain R σ) (augmentationCochain_simplexChain R X _)).trans
    (one_smul R _)

/-- The cap product on a point: with `σ_n` the unique singular `n`-simplex of
a point, `σ_{ℓ+m} ⌢ φ = φ(σ_ℓ) · σ_m`; at `ℓ = m = 0` this is `R × R → R` multiplication. Catches
the zero map and a scaling other than by `φ(σ_ℓ)` (a sign `(-1)^ℓ`, say).
Catalogue: ht-def-cap-product. -/
theorem capProduct_point (ℓ m : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋ℓ + m⦌)
    (σℓ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋ℓ⦌)
    (σm : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋m⦌)
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) (TopCat.of PUnit.{u + 1})).X ℓ) :
    TopCat.capProduct R _ ℓ m (TopCat.simplexChain R σ) φ =
      ModuleCat.Hom.hom φ (TopCat.simplexChain R σℓ) • TopCat.simplexChain R σm := by
  rw [capProduct_simplexChain]
  exact congrArg₂ (fun a b => ModuleCat.Hom.hom φ (TopCat.simplexChain R a) •
    TopCat.simplexChain R b) (point_simplex_eq _ _) (point_simplex_eq _ _)

/-- The zero chain pairing induces the zero pairing on (co)homology. Catches a predicate that
drops the hypothesis `w = κ z φ` (it would then force `[w] = 0` for every cycle `w`).
Catalogue: ht-def-cap-product. -/
theorem isInducedCapPairing_zero {C E : ChainComplex (ModuleCat.{u} R) ℕ}
    {D : CochainComplex (ModuleCat.{u} R) ℕ} (ℓ m : ℕ) :
    ChainComplex.IsInducedCapPairing (C := C) (D := D) (E := E) (ℓ := ℓ) (m := m) 0 0 := by
  intro z φ w h
  have hw : w = 0 := (ModuleCat.mono_iff_injective (E.iCycles m)).1 inferInstance
    (h.trans (by simp))
  subst hw
  simp

/-- Only the zero pairing is induced by the zero chain pairing (uniqueness). Catches a predicate
that constrains `c` on no class.
Catalogue: ht-def-cap-product. -/
theorem eq_zero_of_isInducedCapPairing_zero {C E : ChainComplex (ModuleCat.{u} R) ℕ}
    {D : CochainComplex (ModuleCat.{u} R) ℕ} {ℓ m : ℕ}
    (c : C.homology (ℓ + m) →ₗ[R] D.homology ℓ →ₗ[R] E.homology m)
    (hc : ChainComplex.IsInducedCapPairing (0 : C.X (ℓ + m) →ₗ[R] D.X ℓ →ₗ[R] E.X m) c) :
    c = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (ℓ + m))).1 inferInstance x
  obtain ⟨φ, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ ℓ)).1 inferInstance y
  simpa using hc z φ 0 (by simp)

variable (P : TopPair.{u})

/-- `C_*(X, A) × C^*(X) → C_*(X, A)` is `[c] ⌢ φ = [c ⌢ φ]` on representatives. Catches a
relative form not induced by the absolute cap product (the zero map, say).
Catalogue: ht-con-cap-product-2. -/
theorem pairCapProduct_apply (ℓ m : ℕ) (c : ((TopCat.singularChainComplex R).obj P.fst).X (ℓ + m))
    (φ : (TopCat.singularCochainComplex R (ModuleCat.of R R) P.fst).X ℓ) :
    TopPair.capProduct R P ℓ m (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f
      (ℓ + m)).hom c) φ = ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f m).hom
        (TopCat.capProduct R P.fst ℓ m c φ) := by
  rw [TopPair.capProduct]
  erw [cofork_desc_π_apply]
  rfl

/-- The relative unit: `[σ] ⌢ 1 = [σ]` in `C₁(X, A)`. Catches the zero map.
Catalogue: ht-con-cap-product-2. -/
theorem pairCapProduct_unit (σ : (TopCat.toSSet.obj P.fst) _⦋0 + 1⦌) :
    TopPair.capProduct R P 0 1 (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f
      (0 + 1)).hom (TopCat.simplexChain R σ)) (augmentationCochain R P.fst) =
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f 1).hom
          (TopCat.simplexChain R σ) := by
  refine (pairCapProduct_apply R P 0 1 _ _).trans ?_
  exact congrArg ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f 1).hom
    (capProduct_unit R P.fst σ)

/-- `C_*(X, A) × C^*(X, A) → C_*(X)` is `[c] ⌢ φ = c ⌢ (φ ∘ π)` on representatives. Catches a
relative form not induced by the absolute cap product.
Catalogue: ht-con-cap-product-2. -/
theorem relCapProduct_apply (ℓ m : ℕ) (c : ((TopCat.singularChainComplex R).obj P.fst).X (ℓ + m))
    (φ : (TopPair.singularCochainComplex R (ModuleCat.of R R) P).X ℓ) :
    TopPair.relCapProduct R P ℓ m (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f
      (ℓ + m)).hom c) φ = TopCat.capProduct R P.fst ℓ m c
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ ≫ φ) := by
  rw [TopPair.relCapProduct]
  erw [cofork_desc_π_apply]
  rfl

/-- The relative Kronecker pairing: `ε([σ] ⌢ φ) = φ([σ])` for a `1`-simplex, `φ ∈ C¹(X, A)`.
Catches the zero map and a sign.
Catalogue: ht-con-cap-product-2. -/
theorem relCapProduct_kronecker (σ : (TopCat.toSSet.obj P.fst) _⦋1 + 0⦌)
    (φ : (TopPair.singularCochainComplex R (ModuleCat.of R R) P).X 1) :
    (augmentationCochain R P.fst).hom (TopPair.relCapProduct R P 1 0
      (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (1 + 0)).hom
        (TopCat.simplexChain R σ)) φ) =
      ModuleCat.Hom.hom φ (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f 1).hom
        (TopCat.simplexChain R σ)) := by
  rw [relCapProduct_apply]
  exact capProduct_kronecker R P.fst σ _

/-- `C_*(X, A+B) × C^*(X, A) → C_*(X, B)` is `[c] ⌢ φ = [c ⌢ (φ ∘ π)]` on representatives.
Catches a triad form not induced by the absolute cap product.
Catalogue: ht-con-cap-product. -/
theorem triadCapProduct_apply (X : TopCat.{u}) (A B : Set X) (ℓ m : ℕ)
    (c : ((TopCat.singularChainComplex R).obj X).X (ℓ + m))
    (φ : (TopPair.singularCochainComplex R (ModuleCat.of R R) (TopPair.ofSubset A)).X ℓ) :
    TopCat.triadCapProduct R X A B ℓ m
      (((cokernel.π (TopCat.smallChainComplexι R X ![A, B])).f (ℓ + m)).hom c) φ =
      ((cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset B).map)).f m).hom
        (TopCat.capProduct R X ℓ m c ((cokernel.π ((TopCat.singularChainComplex R).map
          (TopPair.ofSubset A).map)).f ℓ ≫ φ)) := by
  rw [TopCat.triadCapProduct]
  erw [cofork_desc_π_apply]
  rfl

/-- The unit for `A = ∅`: `[σ] ⌢ 1 = [σ]` in `C₁(X, B)` for a `1`-simplex `σ` of `X`. Catches
the zero map.
Catalogue: ht-con-cap-product. -/
theorem triadCapProduct_unit (X : TopCat.{u}) (B : Set X)
    (σ : (TopCat.toSSet.obj X) _⦋0 + 1⦌) :
    TopCat.triadCapProduct R X ∅ B 0 1
      (((cokernel.π (TopCat.smallChainComplexι R X ![∅, B])).f (0 + 1)).hom
        (TopCat.simplexChain R σ)) (emptyPairAugmentation R X) =
      ((cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset B).map)).f 1).hom
        (TopCat.simplexChain R σ) := by
  have he : @CategoryStruct.comp (ModuleCat.{u} R) _ _ _ _ ((cokernel.π
      ((TopCat.singularChainComplex R).map (TopPair.ofSubset (∅ : Set X)).map)).f 0)
        (emptyPairAugmentation R X) = augmentationCochain R X :=
    ModuleCat.hom_ext (LinearMap.ext (emptyPairAugmentation_apply R X))
  refine (triadCapProduct_apply R X ∅ B 0 1 _ _).trans ?_
  exact congrArg ((cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset B).map)).f
    1).hom ((congrArg (fun ψ => TopCat.capProduct R X 0 1 (TopCat.simplexChain R σ) ψ) he).trans
      (capProduct_unit R X σ))

/-- The comparison `C_*(X, A+B) ⟶ C_*(X, A ∪ B)` is `[c] ↦ [c]` on representatives. Catches the
zero map.
Catalogue: ht-con-cap-product. -/
theorem triadChainComparison_apply (X : TopCat.{u}) (A B : Set X) (n : ℕ)
    (c : ((TopCat.singularChainComplex R).obj X).X n) :
    ((TopCat.triadChainComparison R X A B).f n).hom
      (((cokernel.π (TopCat.smallChainComplexι R X ![A, B])).f n).hom c) =
      ((cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map)).f n).hom
        c := by
  have h : cokernel.π (TopCat.smallChainComplexι R X ![A, B]) ≫
      TopCat.triadChainComparison R X A B =
        cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map) :=
    cokernel.π_desc _ _ _
  exact congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g n) c) h

/-- For `A = B` the comparison `C_*(X, A+A) ⟶ C_*(X, A ∪ A)` is an isomorphism: an `{A, A}`-small
simplex is a simplex of `A`, so both sides are `C_*(X) / C_*(A)`. Catches the zero map and a
comparison not inverse to the descent of the projection through `C_*(X, A ∪ A)`.
Catalogue: ht-con-cap-product. -/
theorem triadChainComparison_self_isIso (X : TopCat.{u}) (A : Set X) :
    IsIso (TopCat.triadChainComparison R X A A) := by
  have w : (TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ A)).map ≫
      cokernel.π (TopCat.smallChainComplexι R X ![A, A]) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopPair.ofSubset (A ∪ A)).snd)
      (R := ModuleCat.of R R) fun τ => ?_
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    let σ : (TopCat.smallSimplices X ![A, A] : SSet.{u}) _⦋n⦌ :=
      ⟨(TopCat.toSSet.map (TopPair.ofSubset (A ∪ A)).map).app _ τ,
        ⟨0, Set.range_subset_iff.2 fun t =>
          (Set.union_self A).subset ((TopCat.of ↑(A ∪ A)).toSSetObjEquiv _ τ t).2⟩⟩
    have hτ : (((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ A)).map).f n).hom
        (TopCat.simplexChain R τ) = TopCat.simplexChain R σ.1 :=
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := τ) ..)
    have hσ : ((TopCat.smallChainComplexι R X ![A, A]).f n).hom
        (((TopCat.smallSimplices X ![A, A] : SSet.{u}).ιChainComplex
          (R := ModuleCat.of R R) σ).hom 1) = TopCat.simplexChain R σ.1 :=
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := σ) ..)
    change ((cokernel.π (TopCat.smallChainComplexι R X ![A, A])).f n).hom
      ((((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ A)).map).f n).hom
        (TopCat.simplexChain R τ)) = 0
    rw [hτ, ← hσ]
    exact congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g n) _)
      (cokernel.condition (TopCat.smallChainComplexι R X ![A, A]))
  have h₁ : cokernel.π (TopCat.smallChainComplexι R X ![A, A]) ≫
      TopCat.triadChainComparison R X A A =
        cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ A)).map) :=
    cokernel.π_desc _ _ _
  have h₂ : cokernel.π ((TopCat.singularChainComplex R).map (TopPair.ofSubset (A ∪ A)).map) ≫
      cokernel.desc _ _ w = cokernel.π (TopCat.smallChainComplexι R X ![A, A]) :=
    cokernel.π_desc _ _ _
  refine ⟨cokernel.desc _ _ w, coequalizer.hom_ext ?_, coequalizer.hom_ext ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      (h₂.trans (Category.comp_id _).symm))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (h₁.trans (Category.comp_id _).symm))

end CapProductSanity

