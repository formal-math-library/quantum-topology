import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Sanity

/-!
# Tests for the algebra of a gluing pattern

* The algebra `a_P` lives on `F_A^{⊗n}`, and it is the only monoid structure there with the
  product of the pattern: its unit is forced.
* The cross relations of Definition 5.11: a factor of the `j`-th copy of `F_A` times one of the
  `i`-th, `i < j`, is the crossing of the handles `H_i`, `H_j` followed by the product of the
  `i`-th copy by the `j`-th. For two handles this is `L`, `L⁻¹`, `N`, `N⁻¹`, `U` or `U⁻¹` by
  their position, and the product of the punctured torus has `L` between its inner factors.
* The algebra of the disc is the unit object, that of the annulus is `F_A`, that of a disjoint
  union is the tensor product in the braided category (Proposition 5.13), so that of the surface
  of genus `g` with `r + 1` boundary circles is the product of `g` algebras of punctured tori and
  `r` copies of `F_A` (Corollary 6.11).
* Each copy of `F_A` is a subalgebra with the product `m`, and two copies `i < j` multiply by
  `(m ⊗ m)(id ⊗ C ⊗ id)` as displayed in Definition 5.11, in every rank, with `C` read off from the
  order of the four feet.
* In the crossed sets of `S₃` the algebra of the annulus is not commutative, and the algebras of the punctured torus, of the pair of pants, of two
  nested handles and of two negatively linked handles differ.
-/

namespace GluingPatternAlgebraSanity

open CategoryTheory MonoidalCategory MonObj GluingPattern GluingPatternSanity

variable {n m : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The product of `a_P` is that of the pattern, and a monoid structure on `F_A^{⊗n}` with this
product is that of `a_P`: there is no choice of unit. -/
theorem algebra_unique (P : GluingPattern n) :
    ∃ e : (P.algebra A).X = tensorPow A.X n,
      (μ[(P.algebra A).X] ≫ eqToHom e = (eqToHom e ⊗ₘ eqToHom e) ≫ P.algebraMul A) ∧
        ∀ h : MonObj (tensorPow A.X n), h.mul = P.algebraMul A →
          h.one = tensorPowUnit A.one n := by
  refine ⟨rfl, ?_, fun h hm => ?_⟩
  · show P.algebraMul A ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ P.algebraMul A
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
  · have : h = (P.algebra A).mon := MonObj.ext _ _ hm
    rw [this]
    rfl

/-- **Definition 5.11**, the cross relations of `a_P`: a factor of the `j`-th copy of `F_A` times
a factor of the `i`-th copy, `i < j`, is the crossing of the handles `H_i`, `H_j` applied to the
two factors, followed by the product of the `i`-th copy by the `j`-th. -/
theorem algebra_incl_cross (P : GluingPattern n) (i j : Fin n) (hij : i < j) :
    let ι : Fin n → (A.X ⟶ (P.algebra A).X) := tensorPowIncl A.one n
    (ι j ⊗ₘ ι i) ≫ μ[(P.algebra A).X] =
      P.crossing A.linkedCrossing A.nestedCrossing i j ≫ (ι i ⊗ₘ ι j) ≫ μ[(P.algebra A).X] :=
  algebraMul_incl_cross P A i j hij

/-- In the product of a pattern, a factor of the `i`-th copy times a factor of the last
copy is their tensor product: nothing crosses. -/
theorem algebraMul_incl_last {k : ℕ} (P : GluingPattern (k + 1))
     (i : Fin k) :
    (tensorPowIncl A.one (k + 1) i.castSucc ⊗ₘ tensorPowIncl A.one (k + 1) (Fin.last k)) ≫
      P.algebraMul A = tensorPowIncl A.one k i ▷ A.X := by
  obtain ⟨hL1, hL2⟩ := A.linkedCrossing_unit
  obtain ⟨hN1, hN2⟩ := A.nestedCrossing_unit
  simp only [tensorPowIncl, Fin.lastCases_last, Fin.lastCases_castSucc]
  exact tensorPowMul_incl_last A.one (fun _ => A.mul)
    (P.crossing A.linkedCrossing A.nestedCrossing) k i A.one_mul (fun _ _ => A.mul_one)
    (fun l hl => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
      l k hl (by omega)).1)
    (fun l i hl hi => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
      l i hl (by omega)).2)

/-- For a pattern with two handles, a factor of the second copy times a factor of the
first is the crossing of the two handles, up to the unitor `F ⊗ F ≅ (𝟙 ⊗ F) ⊗ F`. -/
theorem algebraMul_two_cross (P : GluingPattern 2)  :
    (tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ P.algebraMul A =
      P.crossing A.linkedCrossing A.nestedCrossing 0 1 ≫ (λ_ A.X).inv ▷ A.X := by
  have h1 := algebraMul_incl_cross P A 0 1 (by decide)
  have h2 : (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫ P.algebraMul A =
      tensorPowIncl A.one 1 0 ▷ A.X := algebraMul_incl_last A P (0 : Fin 1)
  have h3 : tensorPowIncl A.one 1 0 = (λ_ A.X).inv := by
    show tensorPowIncl A.one 1 (Fin.last 0) = _
    simp only [tensorPowIncl, Fin.lastCases_last]
    show (λ_ A.X).inv ≫ (𝟙 _ ▷ A.X) = _
    rw [id_whiskerRight, Category.comp_id]
  rw [h1, h2, h3]
  rfl

/-- The six positions of two handles (Definitions 5.7 and 5.11) in the algebra `a_P`: a factor of
the second copy of `F_A` times one of the first is carried to the two copies by `L` for positively
linked handles (the punctured torus) and by `L⁻¹` for negatively linked ones, by `N` and `N⁻¹` for
positively and negatively nested ones, and by the braiding `U` and its inverse for positively and
negatively unlinked ones. -/
theorem algebra_twoHandle_cross :
    let x (P : GluingPattern 2) : A.X ⊗ A.X ⟶ (P.algebra A).X :=
      (tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ μ[(P.algebra A).X]
    let u : A.X ⊗ A.X ⟶ tensorPow A.X 2 := (λ_ A.X).inv ▷ A.X
    x puncturedTorus = A.linkedCrossing.hom ≫ u ∧
      x (exchange puncturedTorus) = A.linkedCrossing.inv ≫ u ∧
      x posNested = A.nestedCrossing.hom ≫ u ∧
      x (exchange posNested) = A.nestedCrossing.inv ≫ u ∧
      x posUnlinked = (β_ A.X A.X).hom ≫ u ∧
      x (exchange posUnlinked) = (β_ A.X A.X).inv ≫ u :=
  ⟨algebraMul_two_cross A puncturedTorus, algebraMul_two_cross A (exchange puncturedTorus),
    algebraMul_two_cross A posNested, algebraMul_two_cross A (exchange posNested),
    algebraMul_two_cross A posUnlinked, algebraMul_two_cross A (exchange posUnlinked)⟩

/-- The algebra of the punctured torus crosses the inner factors of `(x₁ x₂)(y₁ y₂)` by the linked
crossing: `(m ⊗ m)(x₁ ⊗ L(x₂ ⊗ y₁) ⊗ y₂)`. -/
theorem algebra_puncturedTorus_mul :
    μ[(puncturedTorus.algebra A).X] ≫ (λ_ A.X).hom ▷ A.X =
      (((λ_ A.X).hom ▷ A.X) ⊗ₘ ((λ_ A.X).hom ▷ A.X)) ≫ (α_ _ _ _).hom ≫
        (A.X ◁ ((α_ _ _ _).inv ≫ (A.linkedCrossing.hom ▷ A.X) ≫ (α_ _ _ _).hom)) ≫
          (α_ _ _ _).inv ≫ (A.mul ⊗ₘ A.mul) :=
  puncturedTorus_mul A

/-- `a_{D²} = 𝟙`: the algebra of the null gluing pattern is the unit object with its monoid
structure. -/
theorem algebra_null : null.algebra A = Mon.trivial C := rfl

/-- `a_{Ann} = F_A`: the algebra of the annulus is the coend algebra, by the unitor
`𝟙 ⊗ F_A ≅ F_A`. -/
theorem algebra_annulus : Nonempty (coendMon A ≅ annulus.algebra A) := by
  refine ⟨Mon.mkIso (M := coendMon A) (N := annulus.algebra A) (λ_ A.X).symm ?_ ?_⟩
  · show A.one ≫ (λ_ A.X).inv = (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ A.one)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  · show A.mul ≫ (λ_ A.X).inv =
      ((λ_ A.X).inv ⊗ₘ (λ_ A.X).inv) ≫ annulus.algebraMul A
    rw [annulus_mul A]
    show A.mul ≫ (λ_ A.X).inv =
      ((λ_ A.X).inv ⊗ₘ (λ_ A.X).inv) ≫ ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ A.mul ≫ (λ_ A.X).inv
    exact ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (by
      rw [Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp])).symm

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The unit of `F^{⊗(n+k)}` is the tensor product of those of `F^{⊗n}` and `F^{⊗k}`. -/
theorem tensorPowUnit_add {F : C} (u : 𝟙_ C ⟶ F) (n : ℕ) :
    ∀ k, tensorPowUnit u (n + k) ≫ (tensorPowAdd F n k).hom =
      (λ_ _).inv ≫ (tensorPowUnit u n ⊗ₘ tensorPowUnit u k)
  | 0 => by
    show tensorPowUnit u n ≫ (ρ_ _).inv = (λ_ _).inv ≫ (tensorPowUnit u n ⊗ₘ 𝟙 _)
    rw [tensorHom_id, rightUnitor_inv_naturality, unitors_inv_equal]
  | k + 1 => by
    have ih := tensorPowUnit_add u n k
    show ((λ_ _).inv ≫ (tensorPowUnit u (n + k) ⊗ₘ u)) ≫ (tensorPowAdd F n k).hom ▷ F ≫
      (α_ _ _ _).hom = (λ_ _).inv ≫ (tensorPowUnit u n ⊗ₘ ((λ_ _).inv ≫ (tensorPowUnit u k ⊗ₘ u)))
    calc _ = (λ_ _).inv ≫ ((tensorPowUnit u (n + k) ≫ (tensorPowAdd F n k).hom) ⊗ₘ u) ≫
          (α_ _ _ _).hom := by
          rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = _ := by
          rw [ih]
          simp only [MonoidalCategory.tensorHom_def]
          monoidal

/-- **Proposition 5.13** for monoid objects: the algebra of a disjoint union `P ⊔ Q` is the
tensor product of those of `P` and `Q` in the braided category. -/
theorem algebra_sum (P : GluingPattern n) (Q : GluingPattern m) :
    Nonempty ((P.sum Q).algebra A ≅ P.algebra A ⊗ Q.algebra A) := by
  refine ⟨Iso.symm (Mon.mkIso (M := P.algebra A ⊗ Q.algebra A) (N := (P.sum Q).algebra A)
    (tensorPowAdd A.X n m).symm ?_ ?_)⟩
  · show ((λ_ _).inv ≫ (tensorPowUnit A.one n ⊗ₘ tensorPowUnit A.one m)) ≫
      (tensorPowAdd A.X n m).inv = tensorPowUnit A.one (n + m)
    rw [← tensorPowUnit_add, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · show (tensorμ (tensorPow A.X n) (tensorPow A.X m) (tensorPow A.X n) (tensorPow A.X m) ≫
      (P.algebraMul A ⊗ₘ Q.algebraMul A)) ≫ (tensorPowAdd A.X n m).inv =
        ((tensorPowAdd A.X n m).inv ⊗ₘ (tensorPowAdd A.X n m).inv) ≫ (P.sum Q).algebraMul A
    rw [algebraMul_sum, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp, Category.assoc]

/-- The braided tensor product of `k` copies of a monoid object. -/
noncomputable def monPow (a : Mon C) : ℕ → Mon C
  | 0 => Mon.trivial C
  | k + 1 => monPow a k ⊗ a

/-- Isomorphic monoid objects have isomorphic tensor powers. -/
noncomputable def monPowIso {a b : Mon C} (e : a ≅ b) : (k : ℕ) → (monPow a k ≅ monPow b k)
  | 0 => Iso.refl _
  | k + 1 => monPowIso e k ⊗ᵢ e

/-- The algebra of `k` copies of a pattern side by side is the tensor power of its algebra. -/
theorem algebra_rep (P : GluingPattern m) :
    ∀ k, Nonempty ((P.rep k).algebra A ≅ monPow (P.algebra A) k)
  | 0 => ⟨eqToIso (algebra_null A)⟩
  | k + 1 => by
    obtain ⟨e⟩ := algebra_rep P k
    obtain ⟨e'⟩ := algebra_sum A (P.rep k) P
    exact ⟨e' ≪≫ (e ⊗ᵢ Iso.refl _)⟩

/-- **Corollary 6.11** for monoid objects: the algebra of the surface of genus `g` with `r + 1`
boundary circles is the tensor product in the braided category of `g` algebras of the punctured
torus and `r` copies of the coend algebra `F_A`. -/
theorem algebra_ofGenus (g r : ℕ) :
    Nonempty ((ofGenus g r).algebra A ≅
      monPow (puncturedTorus.algebra A) g ⊗ monPow (coendMon A) r) := by
  obtain ⟨ea⟩ := algebra_annulus A
  obtain ⟨e₁⟩ := algebra_rep A puncturedTorus g
  obtain ⟨e₂⟩ := algebra_rep A annulus r
  have key : ∀ (k : ℕ) (h : k = r) (Q : GluingPattern k),
      Nonempty (((puncturedTorus.rep g).sum (h ▸ Q)).algebra A ≅
        (puncturedTorus.rep g).algebra A ⊗ Q.algebra A) := by
    intro k h Q
    subst h
    exact algebra_sum A _ Q
  obtain ⟨e⟩ := key (1 * r) (one_mul r) (annulus.rep r)
  exact ⟨e ≪≫ (e₁ ⊗ᵢ (e₂ ≪≫ monPowIso ea.symm r))⟩

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- In `F^{⊗(k+1)}` the product of two factors of the last copy is their product there,
when the unit passes the crossings and is a unit of the products of the first copies. -/
theorem tensorPowMul_last_last {F : C} (e : 𝟙_ C ⟶ F) (p : F ⊗ F ⟶ F)
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k : ℕ)
    (hu : tensorPowUnit e k ▷ tensorPow F k ≫ tensorPowMul (fun _ => p) c k = (λ_ _).hom)
    (hp : F ◁ tensorPowUnit e k ≫ passAcross c k k =
      (ρ_ F).hom ≫ (λ_ F).inv ≫ tensorPowUnit e k ▷ F) :
    (((λ_ F).inv ≫ tensorPowUnit e k ▷ F) ⊗ₘ ((λ_ F).inv ≫ tensorPowUnit e k ▷ F)) ≫
        tensorPowMul (fun _ => p) c (k + 1) =
      p ≫ (λ_ F).inv ≫ tensorPowUnit e k ▷ F := by
  show _ ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul (fun _ => p) c k ⊗ₘ p) = _
  calc _ = 𝟙 _ ⊗≫ tensorPowUnit e k ▷ (F ⊗ F) ⊗≫
        tensorPow F k ◁ ((F ◁ tensorPowUnit e k ≫ passAcross c k k) ▷ F) ⊗≫
        (tensorPowMul (fun _ => p) c k ⊗ₘ p) := by
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, whiskerLeft_comp,
          Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ tensorPowUnit e k ≫ tensorPowUnit e k ▷ tensorPow F k) ≫
          tensorPowMul (fun _ => p) c k) ▷ (F ⊗ F) ⊗≫ tensorPow F k ◁ p := by
        rw [hp, whisker_exchange (tensorPowUnit e k) (tensorPowUnit e k)]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (tensorPowUnit e k ▷ (F ⊗ F) ≫ tensorPow F k ◁ p) ⊗≫ 𝟙 _ := by
        rw [Category.assoc, hu]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- **Definition 5.11**, the product within one factor: each copy `F_A → a_P` carries the product
`m` of `F_A`, not its opposite, to the product of `a_P`, and the unit of `F_A` to that of `a_P`. -/
theorem algebra_incl_same : ∀ {n : ℕ} (P : GluingPattern n) (i : Fin n),
    (tensorPowIncl A.one n i ⊗ₘ tensorPowIncl A.one n i) ≫ μ[(P.algebra A).X] =
        A.mul ≫ tensorPowIncl A.one n i ∧
      A.one ≫ tensorPowIncl A.one n i = η[(P.algebra A).X] := by
  obtain ⟨hL1, hL2⟩ := A.linkedCrossing_unit
  obtain ⟨hN1, hN2⟩ := A.nestedCrossing_unit
  intro n P i
  have hc := crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
  have key : ∀ k ≤ n, ∀ i : Fin k,
      (tensorPowIncl A.one k i ⊗ₘ tensorPowIncl A.one k i) ≫
          tensorPowMul (fun _ => A.mul) (P.crossing A.linkedCrossing A.nestedCrossing) k =
        A.mul ≫ tensorPowIncl A.one k i ∧
      A.one ≫ tensorPowIncl A.one k i = tensorPowUnit A.one k := by
    intro k hk
    induction k with
    | zero => exact fun i => i.elim0
    | succ k ih =>
      intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [tensorPowIncl, Fin.lastCases_last]
        refine ⟨tensorPowMul_last_last A.one A.mul _ k
          (unit_tensorPowMul A.one _ _ k (fun _ _ => A.one_mul)
            fun l i hl hi => (hc l i hl (by omega)).1)
          (passAcross_unit A.one _ k k fun l hl => (hc l k hl (by omega)).2), ?_⟩
        show A.one ≫ (λ_ A.X).inv ≫ tensorPowUnit A.one k ▷ A.X =
          (λ_ _).inv ≫ (tensorPowUnit A.one k ⊗ₘ A.one)
        rw [leftUnitor_inv_naturality_assoc, tensorHom_def']
      | cast i =>
        obtain ⟨h₁, h₂⟩ := ih (by omega) i
        simp only [tensorPowIncl, Fin.lastCases_castSucc]
        refine ⟨?_, ?_⟩
        · refine (tensorPowMul_succ_unit A.one _ _ k A.one_mul
            (fun l hl => (hc l k hl (by omega)).1) _ _).trans ?_
          rw [reassoc_of% h₁, rightUnitor_inv_naturality_assoc,
            MonoidalCategory.tensorHom_def]
          rfl
        · show A.one ≫ (ρ_ A.X).inv ≫ (tensorPowIncl A.one k i ⊗ₘ A.one) =
            (λ_ _).inv ≫ (tensorPowUnit A.one k ⊗ₘ A.one)
          rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, ← tensorHom_id,
            tensorHom_comp_tensorHom, h₂, Category.id_comp]
  exact key n le_rfl i

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Four factors of a monoid object multiplied in pairs, the middle two first. -/
theorem mul_mul_middle {M : C} [MonObj M] :
    (μ[M] ⊗ₘ μ[M]) ≫ μ[M] = (α_ M M (M ⊗ M)).hom ≫ M ◁ ((α_ M M M).inv ≫ μ[M] ▷ M) ≫
      M ◁ μ[M] ≫ μ[M] := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.mul_assoc,
    associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp_assoc, Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Two homomorphisms `f`, `g` into a monoid object with `g(y) f(x) = f(x') g(y')`, where
`x' ⊗ y'` is `c` of `y ⊗ x`: the product of `f(a) g(b)` and `f(a') g(b')` is that of
`m(a, b₁)` and `m(b₂, b')`, with `b₁ ⊗ b₂` the image of `b ⊗ a'` under `c`. -/
theorem pair_mul {M F : C} [MonObj M] (m : F ⊗ F ⟶ F) (f g : F ⟶ M) (c : F ⊗ F ⟶ F ⊗ F)
    (hf : (f ⊗ₘ f) ≫ μ[M] = m ≫ f) (hg : (g ⊗ₘ g) ≫ μ[M] = m ≫ g)
    (hc : (g ⊗ₘ f) ≫ μ[M] = c ≫ (f ⊗ₘ g) ≫ μ[M]) :
    (((f ⊗ₘ g) ≫ μ[M]) ⊗ₘ ((f ⊗ₘ g) ≫ μ[M])) ≫ μ[M] =
      (α_ F F (F ⊗ F)).hom ≫ F ◁ ((α_ F F F).inv ≫ c ▷ F ≫ (α_ F F F).hom) ≫
        (α_ F F (F ⊗ F)).inv ≫ (m ⊗ₘ m) ≫ (f ⊗ₘ g) ≫ μ[M] := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, mul_mul_middle]
  rw [tensorHom_comp_tensorHom_assoc, ← hf, ← hg, ← tensorHom_comp_tensorHom_assoc,
    mul_mul_middle]
  simp only [← whiskerLeft_comp_assoc, Category.assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, Iso.inv_hom_id_assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hc]
  simp only [whiskerLeft_comp_tensorHom_assoc, Category.assoc]
  rw [← whiskerRight_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- **Definition 5.11** as displayed: for `i < j`, on the image of the product of the `i`-th copy
by the `j`-th, `(x_i x_j)(y_i y_j)` is `m ⊗ m` after the crossing `C` of the two middle factors. -/
theorem algebra_pair_mul (P : GluingPattern n) (i j : Fin n) (hij : i < j) :
    let u := (tensorPowIncl A.one n i ⊗ₘ tensorPowIncl A.one n j) ≫ μ[(P.algebra A).X]
    (u ⊗ₘ u) ≫ μ[(P.algebra A).X] =
      (α_ A.X A.X (A.X ⊗ A.X)).hom ≫ A.X ◁ ((α_ _ _ _).inv ≫
        P.crossing A.linkedCrossing A.nestedCrossing i j ▷ A.X ≫ (α_ _ _ _).hom) ≫
          (α_ A.X A.X (A.X ⊗ A.X)).inv ≫ (A.mul ⊗ₘ A.mul) ≫ u :=
  pair_mul A.mul _ _ _ (algebra_incl_same A P i).1 (algebra_incl_same A P j).1
    (algebra_incl_cross A P i j hij)

/-- **Definitions 5.7 and 5.11** in every rank, by the order of the feet: for `i < j`, a factor of
the `j`-th copy passes one of the `i`-th by `L` or `L⁻¹` when the handles are linked, by `N` or
`N⁻¹` when nested and by the braiding or its inverse when unlinked, with the exponent `1` when the
first foot of `H_i` comes first. -/
theorem algebra_cross_position (P : GluingPattern n) (i j : Fin n) (hij : i < j) :
    let x := (tensorPowIncl A.one n j ⊗ₘ tensorPowIncl A.one n i) ≫ μ[(P.algebra A).X]
    let u := (tensorPowIncl A.one n i ⊗ₘ tensorPowIncl A.one n j) ≫ μ[(P.algebra A).X]
    let a := P.foot (.inl i); let a' := P.foot (.inr i)
    let b := P.foot (.inl j); let b' := P.foot (.inr j)
    (a < b ∧ b < a' ∧ a' < b' → x = A.linkedCrossing.hom ≫ u) ∧
      (b < a ∧ a < b' ∧ b' < a' → x = A.linkedCrossing.inv ≫ u) ∧
      (a < b ∧ b' < a' → x = A.nestedCrossing.hom ≫ u) ∧
      (b < a ∧ a' < b' → x = A.nestedCrossing.inv ≫ u) ∧
      (a' < b → x = (β_ A.X A.X).hom ≫ u) ∧ (b' < a → x = (β_ A.X A.X).inv ≫ u) := by
  have h := algebra_incl_cross A P i j hij
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    crossing_table P A.linkedCrossing A.nestedCrossing i j
  exact ⟨fun e => h₁ e ▸ h, fun e => h₂ e ▸ h, fun e => h₃ e ▸ h, fun e => h₄ e ▸ h,
    fun e => h₅ e ▸ h, fun e => h₆ e ▸ h⟩

/-- The product of the algebra of the annulus is `m`, not `m` after the braiding. -/
theorem algebra_annulus_mul :
    μ[(annulus.algebra A).X] ≫ (λ_ A.X).hom =
      ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ A.mul :=
  (congrArg (· ≫ (λ_ A.X).hom) (annulus_mul A)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (A.mul ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))))

section CrossedSets

open CategoryTheory.CrossedRel CoendAlgebraSanity

/-- For the crossed sets of the symmetric group `S₃`, with the coend algebra of pairs `(s, c)`,
the linked crossing `L` is neither the nested crossing `N` nor its own inverse. -/
theorem crossed_linkedCrossing_ne :
    (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≠
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing.hom ∧
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≠
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.inv := by
  have hL := rel_of_isLinkedCrossing
    (coendAlgebraCrossed (Equiv.Perm (Fin 3))).ι_linkedCrossing_hom
  have hN := rel_of_isNestedCrossing
    (coendAlgebraCrossed (Equiv.Perm (Fin 3))).ι_nestedCrossing_hom
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := (hL ⟨1, 1⟩ ⟨Equiv.swap 1 2, 1⟩ _).2 rfl
    rw [h] at h₁
    exact absurd ((hN _ _ _).1 h₁) (by decide +kernel)
  · have e : (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≫
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom = 𝟙 _ :=
      (congrArg ((coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≫ ·) h).trans
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom_inv_id
    have h₁ : CrossedRel.Hom.rel ((coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≫
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom)
        (((⟨1, 1⟩, ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩)) :
          CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
        (((⟨1, 1⟩, ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩)) :
          CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) := by
      rw [e]
      exact (rel_id _ _ _).2 rfl
    obtain ⟨⟨r₁, r₂⟩, hr, hp⟩ := (rel_comp _ _ _ _).1 h₁
    obtain ⟨h₂, h₃⟩ := _root_.Prod.ext_iff.1 ((hL _ _ _).1 hr)
    change r₁ = _ at h₂
    change r₂ = _ at h₃
    subst h₂ h₃
    exact absurd ((hL _ _ _).1 hp) (by decide +kernel)

/-- Two patterns of rank two with the same algebra cross their handles alike. -/
theorem crossing_eq_of_algebra_eq (P Q : GluingPattern 2) (h : P.algebra A = Q.algebra A) :
    P.crossing A.linkedCrossing A.nestedCrossing 0 1 =
      Q.crossing A.linkedCrossing A.nestedCrossing 0 1 := by
  have hm : P.algebraMul A = Q.algebraMul A := by
    have := eq_of_heq (Mon.mk.inj h).2
    exact congrArg (fun s : MonObj (tensorPow A.X 2) => s.mul) this
  have h1 := algebraMul_two_cross A P
  rw [hm, algebraMul_two_cross A Q] at h1
  exact ((cancel_mono ((λ_ A.X).inv ▷ A.X)).1 h1).symm

/-- The pattern matters, in kind and in sign: in the crossed sets of the symmetric group `S₃`, a
braided category that is not symmetric, with the coend algebra of pairs `(s, c)`, the algebra of
the punctured torus is not that of the pair of pants `Ann ⊔ Ann`, nor that of two nested handles,
nor that of two negatively linked handles, although all four live on `F ⊗ F`. -/
theorem crossed_algebra_puncturedTorus_ne :
    ∃ A : BraidedCategory.CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))),
      ∃ h : A.X = coend (Equiv.Perm (Fin 3)),
        (∀ (V : CrossedRel (Equiv.Perm (Fin 3))) [HasRightDual V],
          A.ι V ≫ eqToHom h = coendι V) ∧
          puncturedTorus.algebra A ≠ (annulus.sum annulus).algebra A ∧
          puncturedTorus.algebra A ≠ posNested.algebra A ∧
          puncturedTorus.algebra A ≠ (exchange puncturedTorus).algebra A :=
  ⟨coendAlgebraCrossed (Equiv.Perm (Fin 3)), rfl, fun _ _ => Category.comp_id _,
    fun h => crossed_puncturedTorus_algebraMul_ne
      (congrArg (fun s : MonObj (tensorPow (coendAlgebraCrossed (Equiv.Perm (Fin 3))).X 2) =>
        s.mul) (eq_of_heq (Mon.mk.inj h).2)),
    fun h => crossed_linkedCrossing_ne.1 (crossing_eq_of_algebra_eq _ puncturedTorus posNested h),
    fun h => crossed_linkedCrossing_ne.2
      (crossing_eq_of_algebra_eq _ puncturedTorus (exchange puncturedTorus) h)⟩

/-- The algebra of the annulus need not be commutative: in the crossed sets of `S₃` its product
changes when it is composed with the braiding. -/
theorem crossed_algebra_annulus_not_comm :
    ∃ A : BraidedCategory.CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))),
      (β_ (annulus.algebra A).X (annulus.algebra A).X).hom ≫ μ[(annulus.algebra A).X] ≠
        μ[(annulus.algebra A).X] := by
  refine ⟨coendAlgebraCrossed (Equiv.Perm (Fin 3)), fun h => coendMul_ne_braiding_coendMul ?_⟩
  have h' := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (λ_ (coend (Equiv.Perm (Fin 3)))).hom) h)
  have key := algebra_annulus_mul (coendAlgebraCrossed (Equiv.Perm (Fin 3)))
  have h₂ : ((λ_ (coend (Equiv.Perm (Fin 3)))).hom ⊗ₘ (λ_ (coend (Equiv.Perm (Fin 3)))).hom) ≫
      ((β_ _ _).hom ≫ coendMul) =
      ((λ_ (coend (Equiv.Perm (Fin 3)))).hom ⊗ₘ (λ_ (coend (Equiv.Perm (Fin 3)))).hom) ≫
        coendMul := by
    rw [BraidedCategory.braiding_naturality_assoc]
    exact ((congrArg ((β_ _ _).hom ≫ ·) key).symm.trans h').trans key
  exact ((cancel_epi _).1 h₂).symm

end CrossedSets

end GluingPatternAlgebraSanity
