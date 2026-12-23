import Canon.CategoryTheory.Omega.OrientedPolytope
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Canon.Aliases.CategoryG

open CategoryTheory Limits Opposite

namespace AugmentedDirectedComplex.OrientedPolytopeSanity

open OrientedPolytopeFamily

variable (O : OrientedPolytopeFamily)

/-- `O_n` has exactly one `n`-cell: `λ(O_n)_n ≅ ℤ`. Catches a family with no or several top cells.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
theorem family_top_rank_one (n : ℕ) : Nonempty ((O.obj n).obj.complex.X n ≃+ ℤ) := by
  obtain ⟨β, ⟨u⟩, -⟩ := O.topCell n
  exact ⟨((β.basis n).repr.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : β.ι n))).toAddEquiv⟩

/-- `O_n` has no cells above dimension `n`. Catches a family allowing higher cells.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
theorem family_subsingleton_above (n k : ℕ) (hk : n < k) :
    Subsingleton ((O.obj n).obj.complex.X k) := by
  obtain ⟨β, -, hβ⟩ := O.topCell n
  have := hβ k hk
  exact (β.basis k).repr.toEquiv.subsingleton

/-- The augmentation of `λ(O_n)` is onto `ℤ` (`O_n` is nonempty). Catches dropping acyclicity.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
theorem family_augmentation_surjective (n : ℕ) (m : ℤ) :
    ∃ x, ((O.obj n).obj.augmented.d 1 0).hom x = m := by
  have h := (ShortComplex.ab_exact_iff _).1 (((O.obj n).obj.augmented.exactAt_iff' 1 0 0
    (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero).1 (O.acyclic n 0))
  exact h m (by
    show ((O.obj n).obj.augmented.d 0 0).hom m = 0
    rw [HomologicalComplex.shape _ 0 0 (by simp only [ComplexShape.down_Rel]; omega)]
    rfl)

/-- `Ō_n = (O_n)^co` negates `∂₂`. Catches `op` in place of `co`, and the identity.
Catalogue: ht-not-antioriented-polytope-and-associated-anti-family. -/
theorem anti_d_two_one (n : ℕ) : (O.anti n).complex.d 2 1 = -(O.obj n).obj.complex.d 2 1 := by
  show ((-1 : ℤ) ^ (2 + 1)) • (O.obj n).obj.complex.d 2 1 = _
  rw [show ((-1 : ℤ) ^ (2 + 1)) = -1 by norm_num, neg_smul, one_smul]

/-- `Ō_n = (O_n)^co` keeps `∂₁`. Catches `op` and the total reversal `∂ ↦ -∂`.
Catalogue: ht-not-antioriented-polytope-and-associated-anti-family. -/
theorem anti_d_one_zero (n : ℕ) : (O.anti n).complex.d 1 0 = (O.obj n).obj.complex.d 1 0 := by
  show ((-1 : ℤ) ^ (1 + 1)) • (O.obj n).obj.complex.d 1 0 = _
  rw [show ((-1 : ℤ) ^ (1 + 1)) = 1 by norm_num, one_smul]

/-- Density is full faithfulness of the restricted Yoneda functor (the source's wording). Catches
density replaced by fullness of the inclusion.
Catalogue: ht-not-dense-family-of-oriented-polytopes. -/
theorem isDense_iff_restrictedYoneda :
    O.IsDense ↔
      Nonempty (Presheaf.restrictedULiftYoneda.{0} (inducedFunctor O.obj)).FullyFaithful :=
  Functor.isDense_iff_fullyFaithful_restrictedULiftYoneda _

/-- `N_O(O_n)` is representable: `N_O(O_n)(O_m) ≃ Hom_O(O_m, O_n)`. Catches a constant nerve.
Catalogue: ht-con-o-nerve-functor. -/
theorem nerve_polytope (n : ℕ) (c : O.PolytopeCatᵒᵖ) :
    Nonempty ((O.nerve.obj (O.obj n).obj).obj c ≃ (c.unop ⟶ (n : O.PolytopeCat))) :=
  ⟨Equiv.ulift.trans (Functor.FullyFaithful.ofFullyFaithful
    (inducedFunctor O.obj ⋙ ObjectProperty.ι _)).homEquiv.symm⟩

/-- Under density the restricted Yoneda functor on Steiner complexes is faithful: maps with the
same `O`-nerve map are equal. Catches density replaced by a property of `O` alone.
Catalogue: ht-not-dense-family-of-oriented-polytopes. -/
theorem isDense_map_injective (hO : O.IsDense) {X Y : SteinerComplex} {f g : X ⟶ Y}
    (h : (Presheaf.restrictedULiftYoneda.{0} (inducedFunctor O.obj)).map f =
      (Presheaf.restrictedULiftYoneda.{0} (inducedFunctor O.obj)).map g) : f = g :=
  ((isDense_iff_restrictedYoneda O).1 hO).some.map_injective h

/-- `N_O(∅)` is the empty `O`-set: a map `O_m → ∅` forces `ε = 0` on `λ(O_m)_0`, against
acyclicity in degree `0`. Catches a nerve of maps into `O_m` instead of out of it.
Catalogue: ht-con-o-nerve-functor. -/
theorem nerve_empty_isEmpty (c : O.PolytopeCatᵒᵖ) : IsEmpty ((O.nerve.obj empty).obj c) := by
  refine ⟨fun ⟨f⟩ => ?_⟩
  obtain ⟨x, hx⟩ := family_augmentation_surjective O c.unop 1
  have h0 : (O.obj c.unop).obj.augmentation = 0 := f.comp_augmentation.symm.trans comp_zero
  rw [ChainComplex.augment_d_one_zero, h0] at hx
  exact zero_ne_one (α := ℤ) hx

/-- `N_O(X)` is contravariant on `O`: along `f : O_m → O_k`, `N_O(X)(f)` precomposes with `f`.
Catches covariant `O`-objects and a nerve acting by postcomposition.
Catalogue: ht-def-o-object. -/
theorem nerve_map_op (X : AugmentedDirectedComplex) {m k : O.PolytopeCat} (f : m ⟶ k)
    (g : (O.nerve.obj X : O.OObject Type).obj (Opposite.op k)) :
    ((O.nerve.obj X : O.OObject Type).map f.op g).down =
      (inducedFunctor O.obj ⋙ ObjectProperty.ι _).map f ≫ g.down :=
  rfl

/-- An `O`-object reverses composition in `O`: `F(g ∘ f) = F(f) ∘ F(g)`. Catches `O`-objects
taken covariant (`O ⥤ C`).
Catalogue: ht-def-o-object. -/
theorem oObject_map_comp {C : Type*} [Category C] (F : O.OObject C) {a b c : O.PolytopeCat}
    (f : a ⟶ b) (g : b ⟶ c) : F.map (f ≫ g).op = F.map g.op ≫ F.map f.op := by
  rw [op_comp, F.map_comp]

/-- The discrete `O`-space on `N_O(X)` has the sets of `N_O(X)` as values, discretely
topologised. Catches `O`-spaces valued in sets rather than spaces.
Catalogue: ht-def-o-space. -/
theorem discrete_nerve_obj (X : AugmentedDirectedComplex) (c : O.PolytopeCatᵒᵖ) :
    ((O.nerve.obj X ⋙ TopCat.discrete : O.OSpace).obj c : Type) = (O.nerve.obj X).obj c ∧
      DiscreteTopology ((O.nerve.obj X ⋙ TopCat.discrete : O.OSpace).obj c) :=
  ⟨rfl, ⟨rfl⟩⟩

/-- The constant one-point `O`-space is terminal. Catches `O`-spaces valued in a category
without that terminal object (e.g. sets of points with the wrong morphisms).
Catalogue: ht-def-o-space. -/
theorem isTerminal_const_point :
    Nonempty (IsTerminal ((Functor.const O.PolytopeCatᵒᵖ).obj (TopCat.of PUnit.{1}) : O.OSpace)) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ })
    fun _ _ => NatTrans.ext (funext fun _ => TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))⟩

/-- `∂N_O(D⁰) = ∅`. Catches starting the induction at the point.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
theorem diskBoundaryNerve_zero_isEmpty (m : O.PolytopeCatᵒᵖ) :
    IsEmpty (((O.diskBoundaryNerve 0).1).obj m) :=
  ⟨fun x => PEmpty.elim ((initial.to ((Functor.const O.PolytopeCatᵒᵖ).obj PEmpty.{1})).app m x)⟩

/-- On the first summand of `∂N_O(D¹) = N_O(D⁰) ⊔ N_O(D⁰)` the map to `N_O(∂D¹)` is `N_O(σ)`.
Catches swapped or doubled ends.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
theorem diskBoundaryNerve_one_inl :
    pushout.inl ((O.diskBoundaryNerve 0).2 ≫ O.nerve.map (diskBoundary 0))
        ((O.diskBoundaryNerve 0).2 ≫ O.nerve.map (diskBoundary 0)) ≫
      (O.diskBoundaryNerve 1).2 = O.nerve.map (diskEnd false 0) :=
  pushout.inl_desc _ _ _

/-- `σ, τ : D⁰ → ∂D¹` send the point to the two distinct vertices `⊥ = (1, 0)`, `⊤ = (0, 1)`.
Catches `σ = τ` (a degenerate boundary) and swapped ends.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
theorem diskEnd_zero_vertex :
    ((diskEnd false 0).hom.f 0).hom (((0, 1) : PUnit.{1} × ℤ)) = (((1, 0) : ℤ × ℤ)) ∧
      ((diskEnd true 0).hom.f 0).hom (((0, 1) : PUnit.{1} × ℤ)) = (((0, 1) : ℤ × ℤ)) :=
  ⟨rfl, rfl⟩

/-- `σ, τ : D¹ → ∂D²` send the `1`-cell of `D¹` to the two distinct `1`-cells of `∂D²`.
Catches `σ = τ` above dimension `0`.
Catalogue: ht-con-boundary-o-space-n-o-d-n. -/
theorem diskEnd_one_cell (c : PLift (1 = 0 + 1) → ℤ) :
    ((diskEnd false 1).hom.f 1).hom ((0, c) : PUnit.{1} × (PLift (1 = 0 + 1) → ℤ)) =
        (((c ⟨rfl⟩, 0) : ℤ × ℤ)) ∧
      ((diskEnd true 1).hom.f 1).hom ((0, c) : PUnit.{1} × (PLift (1 = 0 + 1) → ℤ)) =
        (((0, c ⟨rfl⟩) : ℤ × ℤ)) := by
  refine ⟨?_, ?_⟩
  · show ((globeInclusion 1).hom.f 1).hom 0 + attachCellMap (globeCell false 1) 1 c = _
    rw [map_zero, attachCellMap, dif_pos rfl, zero_add]
    exact Prod.ext (mul_one _) (mul_zero _)
  · show ((globeInclusion 1).hom.f 1).hom 0 + attachCellMap (globeCell true 1) 1 c = _
    rw [map_zero, attachCellMap, dif_pos rfl, zero_add]
    exact Prod.ext (mul_zero _) (mul_one _)

/-- `α : Δ¹ → Δ²` fixes `v₀` and `v₁`. Catches `α` taken to be the back face.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInl_one_one_vertices :
    ((joinInl 1 1).hom.f 0).hom (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ) =
      ((((0, 1), 0), 0) : ((PUnit.{1} × ℤ) × ℤ) × ℤ) ∧
    ((joinInl 1 1).hom.f 0).hom (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ) =
      ((((0, 0), 1), 0) : ((PUnit.{1} × ℤ) × ℤ) × ℤ) :=
  ⟨rfl, rfl⟩

/-- `β : Δ¹ → Δ²` sends `v₀ ↦ v₁`, `v₁ ↦ v₂`. Catches `β` taken to be the front face.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInr_one_one_vertices :
    ((joinInr 1 1).hom.f 0).hom (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ) =
      ((((0, 0), 1), 0) : ((PUnit.{1} × ℤ) × ℤ) × ℤ) ∧
    ((joinInr 1 1).hom.f 0).hom (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ) =
      ((((0, 0), 0), 1) : ((PUnit.{1} × ℤ) × ℤ) × ℤ) :=
  ⟨rfl, rfl⟩

/-- The last vertex `n` of `Δⁿ`: the cone point. -/
def lastVertex : ∀ n, (oriental n).complex.X 0
  | 0 => show PUnit × ℤ from (0, 1)
  | n + 1 => show (oriental n).complex.X 0 × ℤ from (0, 1)

/-- The first vertex `0` of `Δᵐ`. -/
def firstVertex : ∀ m, (oriental m).complex.X 0
  | 0 => show PUnit × ℤ from (0, 1)
  | m + 1 => show (oriental m).complex.X 0 × ℤ from (firstVertex m, 0)

/-- The wedge condition `α(n) = β(0)` for all `n, m`: both are the vertex `n` of `Δⁿ⁺ᵐ`, so
`α + β` is defined on `Δⁿ ∨ Δᵐ`. Catches `β` not starting at the last vertex of `α`.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInl_last_eq_joinInr_first (n : ℕ) : ∀ m,
    ((joinInl n m).hom.f 0).hom (lastVertex n) = ((joinInr n m).hom.f 0).hom (firstVertex m)
  | 0 => by cases n <;> rfl
  | m + 1 => congrArg (fun v => (show (oriental (n + m)).complex.X 0 × ℤ from (v, 0)))
      (joinInl_last_eq_joinInr_first n m)

section

variable {A : AugmentedDirectedComplex}

/-- `p_A` is a quotient map (onto in every degree) when `A` has a vertex of augmentation `1`.
Catches `p_A` missing the cones `a ⋆ v` or the cone point.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squash_surjective (a₁ : A.complex.X 0) (h₁ : A.augmentation.hom a₁ = 1) (k : ℕ) :
    Function.Surjective ((squash (A := A)).hom.f k).hom := by
  rcases k with _ | k
  · intro x
    rw [pr0_eta x]
    generalize (show A.complex.X 0 × ℤ from x).1 = a
    generalize (show A.complex.X 0 × ℤ from x).2 = m
    refine ⟨tι 0 0 0 rfl a v₀ + tι 0 0 0 rfl (m • a₁) v₁, ?_⟩
    show (squashF 0).hom _ = _
    rw [map_add, squashF_tι_zero_zero, squashF_tι_zero_zero, pr0_add, map_zsmul, h₁]
    show pr0 ((1 : ℤ) • a + (0 : ℤ) • (m • a₁)) (0 * A.augmentation.hom a + 1 * (m • 1)) = _
    rw [one_smul, zero_smul, add_zero, zero_mul, zero_add, one_mul, smul_eq_mul, mul_one]
  · intro x
    rw [prS_eta k x]
    generalize (show A.complex.X (k + 1) × A.complex.X k from x).1 = a
    generalize (show A.complex.X (k + 1) × A.complex.X k from x).2 = c
    refine ⟨tι (k + 1) 0 (k + 1) rfl a v₀ + tι k 1 (k + 1) rfl c e₁, ?_⟩
    show (squashF (k + 1)).hom _ = _
    rw [map_add, squashF_tι_succ_zero, squashF_tι_right_one, prS_add]
    show prS k ((1 : ℤ) • a + 0) (0 + (1 : ℤ) • c) = _
    rw [one_smul, one_smul, add_zero, zero_add]

/-- `ℓ_A` is a quotient map (onto in every degree) when `A` has a vertex of augmentation `1`.
Catches `ℓ_A` missing the top point `⊤` or the suspended cells.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem collapse_surjective (a₁ : A.complex.X 0) (h₁ : A.augmentation.hom a₁ = 1) (k : ℕ) :
    Function.Surjective ((collapse A).hom.f k).hom := by
  rcases k with _ | k
  · intro (y : ℤ × ℤ)
    refine ⟨pr0 (y.1 • a₁) y.2, ?_⟩
    show (collapseF A 0).hom _ = _
    rw [collapseF_zero, map_zsmul, h₁, smul_eq_mul, mul_one]
  · intro c
    exact ⟨prS k 0 c, rfl⟩

end

/-- `q_A = ℓ_A ∘ p_A` is a quotient map. Catches `ℓ_A` not a quotient.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem suspensionQuotient_surjective {A : AugmentedDirectedComplex} (a₁ : A.complex.X 0)
    (h₁ : A.augmentation.hom a₁ = 1) (k : ℕ) :
    Function.Surjective ((suspensionQuotient A).hom.f k).hom :=
  (collapse_surjective a₁ h₁ k).comp (squash_surjective a₁ h₁ k)

/-- `p_A` on vertices: `a ⊗ v₀ ↦ a` and `a ⊗ v₁ ↦ ε(a) v`, so `A ⊠ {1}` goes to the cone point.
Catches collapsing `A ⊠ {0}` instead of `A ⊠ {1}`.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem squash_vertices (A : AugmentedDirectedComplex) (a : A.complex.X 0) :
    ((squash (A := A)).hom.f 0).hom (tι 0 0 0 rfl a v₀) = pr0 a 0 ∧
      ((squash (A := A)).hom.f 0).hom (tι 0 0 0 rfl a v₁) = pr0 0 (A.augmentation.hom a) := by
  refine ⟨(squashF_tι_zero_zero rfl a v₀).trans ?_, (squashF_tι_zero_zero rfl a v₁).trans ?_⟩
  · rw [vx_v₀, vy_v₀, one_smul, zero_mul]
  · rw [vx_v₁, vy_v₁, zero_smul, one_mul]

/-- `ℓ_A`: `(a, m) ↦ ε(a)⊥ + m⊤` on vertices, `(a, c) ↦ c` above, so `A` goes to `⊥`.
Catches `ℓ_A` collapsing the cone point instead of `A`.
Catalogue: ht-not-quotient-functors-p-a-a-q-a-for-a-bipointed-steiner-category. -/
theorem collapse_apply (A : AugmentedDirectedComplex) (a : A.complex.X 0) (m : ℤ) (k : ℕ)
    (b : A.complex.X (k + 1)) (c : A.complex.X k) :
    ((collapse A).hom.f 0).hom (pr0 a m) = (show ℤ × ℤ from (A.augmentation.hom a, m)) ∧
      ((collapse A).hom.f (k + 1)).hom (prS k b c) = c :=
  ⟨rfl, rfl⟩

/-- `s` is a section of `p_{D¹}` (Remark 2.8.2). Catches `s` not a section of the quotient.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem squareSection_comp_squash : squareSection ≫ squash = 𝟙 _ := by
    refine AugmentedDirectedComplex.Hom.ext (HomologicalComplex.hom_ext _ _ fun n =>
      AddCommGrpCat.ext fun x => ?_)
    show (squashF n).hom ((sectionF n).hom x) = x
    rcases n with _ | _ | _ | n
    · rw [pr0_eta x]
      generalize (show (oriental 1).complex.X 0 × ℤ from x).1 = a
      generalize (show (oriental 1).complex.X 0 × ℤ from x).2 = m
      rw [sectionF_zero, map_add, map_zsmul, squashF_tι_zero_zero, squashF_tι_zero_zero, vx_v₀,
        vy_v₀, vx_v₁, vy_v₁, augmentation_oriental_one_apply v₁, vx_v₁, vy_v₁, pr0_smul, pr0_add]
      congr 1 <;>
        simp only [one_smul, zero_smul, add_zero, zero_add, smul_zero, mul_one, zero_mul,
          smul_eq_mul]
    · rw [prS_eta 0 x]
      generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).1 = a
      generalize (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 from x).2 = c
      rw [sectionF_one, map_add, map_add, squashF_tι_one_zero, squashF_tι_zero_one,
        squashF_tι_one_zero, vx_v₀, vx_v₁, ec_e₁, prS_add, prS_add]
      congr 1 <;>
        simp only [one_smul, zero_smul, add_zero, zero_add]
    · rw [prS_eta 1 x]
      generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).1 = a
      generalize (show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 from x).2 = c
      obtain rfl : a = 0 := Subsingleton.elim _ _
      rw [sectionF_two, squashF_tι_one_one, ec_e₁, one_smul]
    · exact Subsingleton.elim _ _

/-- `s` on vertices: `0 ↦ (0,0) = v₀ ⊗ v₀`, `1 ↦ (1,0) = v₁ ⊗ v₀`, `2 ↦ (1,1) = v₁ ⊗ v₁`.
Catches the transposed square and a constant `s`.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem squareSection_vertices :
    (squareSection.hom.f 0).hom (pr0 v₀ 0) = tι 0 0 0 rfl v₀ v₀ ∧
      (squareSection.hom.f 0).hom (pr0 v₁ 0) = tι 0 0 0 rfl v₁ v₀ ∧
        (squareSection.hom.f 0).hom (pr0 0 1) = tι 0 0 0 rfl v₁ v₁ := by
  refine ⟨(sectionF_zero _ _).trans ?_, (sectionF_zero _ _).trans ?_,
    (sectionF_zero _ _).trans ?_⟩
  · rw [zero_smul, add_zero]
  · rw [zero_smul, add_zero]
  · rw [tι_zero_left, zero_add, one_smul]

/-- `s` on edges: `01 ↦ (0,0) → (1,0)`, `12 ↦ (1,0) → (1,1)`, and `02` to the path through
`(0,1)`, `v₀ ⊗ e + e ⊗ v₁`. Catches the other path (through `(1,0)`) for `02`.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem squareSection_edges :
    (squareSection.hom.f 1).hom (prS 0 e₁ 0) = tι 1 0 1 rfl e₁ v₀ ∧
      (squareSection.hom.f 1).hom (prS 0 0 v₁) = tι 0 1 1 rfl v₁ e₁ ∧
        (squareSection.hom.f 1).hom (prS 0 0 v₀) = tι 0 1 1 rfl v₀ e₁ + tι 1 0 1 rfl e₁ v₁ := by
  refine ⟨(sectionF_one _ _).trans ?_, (sectionF_one _ _).trans ?_,
    (sectionF_one _ _).trans ?_⟩
  · rw [tι_zero_left, map_zero, zero_smul, tι_zero_left, add_zero, add_zero]
  · rw [tι_zero_left, vx_v₁, zero_smul, tι_zero_left, zero_add, add_zero]
  · rw [tι_zero_left, vx_v₀, one_smul, zero_add]

/-- `s` sends the `2`-cell of `Δ²` (the cone on `01`) to the square `e ⊗ e`.
Catches `s` vanishing in degree `2`.
Catalogue: ht-not-the-comparison-functor-s. -/
theorem squareSection_cell : (squareSection.hom.f 2).hom (prS 1 0 e₁) = tι 1 1 2 rfl e₁ e₁ :=
  rfl

/-- `h = s ∘ q` is idempotent. Catches `s` not a section of `q`.
Catalogue: ht-not-the-endomorphism-h-of-the-square. -/
theorem squareEndo_idempotent : squareEndo ≫ squareEndo = squareEndo := by
  rw [squareEndo, Category.assoc, reassoc_of% squareSection_comp_squash]

/-- `h` lies over `Δ²`: `q ∘ h = q`. Catches `h = q ∘ s` misread as an endomorphism of `Δ²`.
Catalogue: ht-not-the-endomorphism-h-of-the-square. -/
theorem squareEndo_comp_squash : squareEndo ≫ squash = squash := by
  rw [squareEndo, Category.assoc, squareSection_comp_squash, Category.comp_id]

/-- `h` sends the vertex `(0, 1) = v₀ ⊗ v₁` to `(1, 1) = v₁ ⊗ v₁`, so `h ≠ id`. Catches `h = id`
and an `s` through the vertex `(0, 1)`.
Catalogue: ht-not-the-endomorphism-h-of-the-square. -/
theorem squareEndo_vertex :
    (squareEndo.hom.f 0).hom (tι 0 0 0 rfl v₀ v₁) = tι 0 0 0 rfl v₁ v₁ := by
  show (sectionF 0).hom ((squashF 0).hom (tι 0 0 0 rfl v₀ v₁)) = _
  rw [squashF_tι_zero_zero, vx_v₁, vy_v₁, zero_smul, one_mul,
    show (oriental 1).augmentation.hom v₀ = 1 from rfl, sectionF_zero, tι_zero_left, zero_add,
    one_smul]

/-- `h_X` acts as `h ⊗ id` on each summand `λ(D¹ ⊠ D¹)_p ⊗ λX_q`. Catches `h_X = id`.
Catalogue: ht-not-the-induced-endomorphism-h-x. -/
theorem squareEndoTensor_tι (X : AugmentedDirectedComplex) (p q n : ℕ) (hpq : p + q = n)
    (a : ((oriental 1).tensor (oriental 1)).complex.X p) (b : X.complex.X q) :
    ((squareEndoTensor X).hom.f n).hom (tι p q n hpq a b) =
      tι p q n hpq ((squareEndo.hom.f p).hom a) b :=
  mapBifunctorMap_tι _ _ p q n hpq a b

/-- `h_X` is idempotent, as `h` is. Catches `h_X` with a second factor other than `id_X`.
Catalogue: ht-not-the-induced-endomorphism-h-x. -/
theorem squareEndoTensor_idempotent (X : AugmentedDirectedComplex) :
    squareEndoTensor X ≫ squareEndoTensor X = squareEndoTensor X := by
  have hh : ∀ p a, (squareEndo.hom.f p).hom ((squareEndo.hom.f p).hom a) =
      (squareEndo.hom.f p).hom a :=
    fun p a => congrArg (fun φ : _ ⟶ _ => (φ.hom.f p).hom a) squareEndo_idempotent
  refine Hom.ext (HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex.mapBifunctor.hom_ext fun p q h => AddCommGrpCat.ext fun t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul a b =>
    show ((squareEndoTensor X).hom.f n).hom (((squareEndoTensor X).hom.f n).hom
      (tι p q n h a b)) = ((squareEndoTensor X).hom.f n).hom (tι p q n h a b)
    rw [squareEndoTensor_tι, squareEndoTensor_tι, hh]
  | add x x' hx hx' =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm)

/-- The constant point presheaf is reduced.
Catalogue: ht-def-reduced-presheaf. -/
theorem isReduced_const_point (C : Type) [SmallCategory C] [HasInitial C] :
    Presheaf.IsReduced ((Functor.const Cᵒᵖ).obj (TopCat.of PUnit.{1})) := by
  show ContractibleSpace PUnit
  infer_instance

/-- The constant empty presheaf is not reduced. Catches "at most one point" for ⸢contractible⸣.
Catalogue: ht-def-reduced-presheaf. -/
theorem not_isReduced_const_empty (C : Type) [SmallCategory C] [HasInitial C] :
    ¬ Presheaf.IsReduced ((Functor.const Cᵒᵖ).obj (TopCat.of PEmpty.{1})) := by
  intro h
  have : ContractibleSpace PEmpty.{1} := h
  exact PathConnectedSpace.nonempty.elim PEmpty.elim

/-- The walking isomorphism `J` is isomorphic (not merely equivalent) to its opposite
in `Cat`, and its two objects give naturally isomorphic functors from the point.
Catalogue: ht-def-free-living-isomorphism. -/
theorem walkingIso_test :
    Nonempty (Cat.of WalkingIso.{0} ≅ Cat.of WalkingIso.{0}ᵒᵖ) ∧
      Nonempty ((Functor.const (Discrete PUnit.{1})).obj (WalkingIso.zero : WalkingIso.{0}) ≅
        (Functor.const (Discrete PUnit.{1})).obj WalkingIso.one) :=
  ⟨⟨{ hom := (Codiscrete.oppositeEquivalence _).inverse.toCatHom
      inv := (Codiscrete.oppositeEquivalence _).functor.toCatHom
      hom_inv_id := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        @Subsingleton.elim _ (@Unique.instSubsingleton _ (Codiscrete.uniqueHom _ _)) _ _)
      inv_hom_id := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)) }⟩, ⟨Codiscrete.natIso⟩⟩

/-- `J` has two distinct objects and every morphism of `J` is an isomorphism. Catches the point
(one object) and the walking arrow (its arrow `0 → 1` is not invertible).
Catalogue: ht-def-free-living-isomorphism. -/
theorem walkingIso_zero_ne_one_isIso :
    (WalkingIso.zero : WalkingIso.{0}) ≠ WalkingIso.one ∧
      ∀ {a b : WalkingIso.{0}} (f : a ⟶ b), IsIso f :=
  ⟨fun h => Bool.false_ne_true (congrArg (fun x : WalkingIso.{0} => x.as.down) h),
    fun _ => ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

end AugmentedDirectedComplex.OrientedPolytopeSanity

namespace AugmentedDirectedComplex.OrientedPolytopeSanity

/-- `β : Δ¹ → Δ³` (`n = 2`) sends `v₀ ↦ v₂` and `v₁ ↦ v₃`: the wedge basepoint `β(0)` is the
vertex `n`. Catches `β` based at the vertex `n - 1` (or any other vertex of the front face).
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInr_two_one_vertices :
    ((joinInr 2 1).hom.f 0).hom (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ) =
      (((((0, 0), 0), 1), 0) : (((PUnit.{1} × ℤ) × ℤ) × ℤ) × ℤ) ∧
    ((joinInr 2 1).hom.f 0).hom (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ) =
      (((((0, 0), 0), 0), 1) : (((PUnit.{1} × ℤ) × ℤ) × ℤ) × ℤ) :=
  ⟨rfl, rfl⟩

/-- `β : Δ¹ → Δ³` in explicit coordinates of `Δ³_0 = (((PUnit × ℤ) × ℤ) × ℤ) × ℤ`: `v₀ ↦ v₂`,
`v₁ ↦ v₃`, a decidable equation. Catches `β` based at the vertex `n - 1 = 1` instead of `n = 2`.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInr_two_one_coords :
    (show (((PUnit.{1} × ℤ) × ℤ) × ℤ) × ℤ from
      ((joinInr 2 1).hom.f 0).hom (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ)) = ((((0, 0), 0), 1), 0) ∧
    (show (((PUnit.{1} × ℤ) × ℤ) × ℤ) × ℤ from
      ((joinInr 2 1).hom.f 0).hom (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ)) = ((((0, 0), 0), 0), 1) :=
  ⟨rfl, rfl⟩

/-- `β : Δ¹ → Δ²` in explicit coordinates of `Δ²_0 = ((PUnit × ℤ) × ℤ) × ℤ`: `v₀ ↦ v₁`,
`v₁ ↦ v₂`, a decidable equation. Catches `β` based at the vertex `0` instead of `n = 1`.
Catalogue: ht-not-canonical-functors-and-the-wedge-functor-on-orientals. -/
theorem joinInr_one_one_coords :
    (show ((PUnit.{1} × ℤ) × ℤ) × ℤ from
      ((joinInr 1 1).hom.f 0).hom (((0, 1), 0) : (PUnit.{1} × ℤ) × ℤ)) = (((0, 0), 1), 0) ∧
    (show ((PUnit.{1} × ℤ) × ℤ) × ℤ from
      ((joinInr 1 1).hom.f 0).hom (((0, 0), 1) : (PUnit.{1} × ℤ) × ℤ)) = (((0, 0), 0), 1) :=
  ⟨rfl, rfl⟩

/-- Mathlib's `WalkingIso` is the free-standing isomorphism `J` of the source: it has exactly two
objects, between any two objects there is a unique isomorphism, and functors `J ⥤ C` are the
same as isomorphisms `X ≅ Y` in `C`.
Catalogue: ht-def-free-living-isomorphism. -/
theorem walkingIso_mathlib_agreement :
    Nat.card WalkingIso.{0} = 2 ∧ (∀ a b : WalkingIso.{0}, Nonempty (Unique (a ≅ b))) ∧
      ∀ (C : Type) [Category.{0} C],
        Nonempty ((WalkingIso.{0} ⥤ C) ≃ Σ (X : C) (Y : C), X ≅ Y) :=
  ⟨(Nat.card_congr WalkingIso.equivBool).trans (by simp), fun a b => ⟨Codiscrete.uniqueIso a b⟩,
    fun _ _ => ⟨WalkingIso.equiv⟩⟩

end AugmentedDirectedComplex.OrientedPolytopeSanity

namespace AugmentedDirectedComplex.OrientedPolytopeSanity.OrientalFamilyPrep

theorem sq_sign {s : ℤ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- In a `ℤ`-basis, the submonoid generated by the basis is the nonnegative cone. -/
theorem mem_closure_range_iff {M : Type*} [AddCommGroup M] {κ : Type*}
    (c : Module.Basis κ ℤ M) (x : M) :
    x ∈ AddSubmonoid.closure (Set.range c) ↔ ∀ i, 0 ≤ c.repr x i := by
  classical
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      rw [c.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact add_nonneg (hx i) (hy i)
  · intro h
    rw [← c.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    rw [← Int.toNat_of_nonneg (h i), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

theorem single_smul_lt {κ : Type} (k : ℕ) (i j : κ)
    (h : ((-1 : ℤ) ^ k • Finsupp.single j (1 : ℤ)) i < 0) :
    i = j ∧ Odd k := by
  classical
  rw [Finsupp.smul_apply, Finsupp.single_apply] at h
  split_ifs at h with hji
  · refine ⟨hji.symm, ?_⟩
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow] at h
      norm_num at h
    · exact ho
  · simp at h

theorem single_smul_pos {κ : Type} (k : ℕ) (i j : κ)
    (h : 0 < ((-1 : ℤ) ^ k • Finsupp.single j (1 : ℤ)) i) :
    i = j ∧ Even k := by
  classical
  rw [Finsupp.smul_apply, Finsupp.single_apply] at h
  split_ifs at h with hji
  · refine ⟨hji.symm, ?_⟩
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · rw [ho.neg_one_pow] at h
      norm_num at h
  · simp at h

section Parts

variable {A : AugmentedDirectedComplex} {ι : ℕ → Type}
  (b : ∀ n, Module.Basis (ι n) ℤ (A.complex.X n))

/-- The coefficients of `x^s` are `max (s c) 0`. -/
theorem repr_basisPart (s : ℤ) (n : ℕ) (x : A.complex.X n) (i : ι n) :
    (b n).repr (A.basisPart b s n x) i = max (s * (b n).repr x i) 0 := by
  simp [basisPart]

/-- `x^s` has nonnegative coefficients. -/
theorem basisPart_nonneg (s : ℤ) (n : ℕ) (x : A.complex.X n) (i : ι n) :
    0 ≤ (b n).repr (A.basisPart b s n x) i := by
  rw [repr_basisPart]
  exact le_max_right _ _

/-- `x^s = 0` when every coefficient of `s x` is nonpositive. -/
theorem basisPart_eq_zero (s : ℤ) (n : ℕ) (x : A.complex.X n)
    (h : ∀ i, s * (b n).repr x i ≤ 0) : A.basisPart b s n x = 0 := by
  apply (b n).repr.injective
  ext i
  rw [repr_basisPart, map_zero, Finsupp.zero_apply]
  exact max_eq_right (h i)

/-- `(s y)^s = y` for `y ≥ 0`. -/
theorem basisPart_smul_self {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) (y : A.complex.X n)
    (hy : ∀ i, 0 ≤ (b n).repr y i) : A.basisPart b s n (s • y) = y := by
  apply (b n).repr.injective
  ext i
  rw [repr_basisPart, map_zsmul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, sq_sign hs,
    one_mul]
  exact max_eq_left (hy i)

/-- `(-s y)^s = 0` for `y ≥ 0`. -/
theorem basisPart_neg_smul {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) (y : A.complex.X n)
    (hy : ∀ i, 0 ≤ (b n).repr y i) : A.basisPart b s n ((-s) • y) = 0 :=
  basisPart_eq_zero b s n _ fun i => by
    rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, mul_neg, sq_sign hs]
    linarith [hy i]

/-- `(x - s x^s)^s = 0`. -/
theorem basisPart_sub_basisPart {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) (x : A.complex.X n) :
    A.basisPart b s n (x - s • A.basisPart b s n x) = 0 :=
  basisPart_eq_zero b s n _ fun i => by
    rw [map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, repr_basisPart,
      mul_sub, ← mul_assoc, sq_sign hs, one_mul]
    linarith [le_max_left (s * (b n).repr x i) 0]

end Parts

variable {A : AugmentedDirectedComplex} (β : A.SteinerBasis)

/-- A vertex with nonnegative coefficients has nonnegative augmentation. -/
theorem augmentation_nonneg_of (y : A.complex.X 0) (hy : ∀ i, 0 ≤ (β.basis 0).repr y i) :
    0 ≤ A.augmentation.hom y :=
  A.augmentation_nonneg y (by rw [β.submonoid_eq, mem_closure_range_iff]; exact hy)

/-- The cells of `A ⋆ D⁰`: the cells of `A`, and the cones on them (plus the new vertex). -/
abbrev coneIdx (ι : ℕ → Type) : ℕ → Type
  | 0 => ι 0 ⊕ Unit
  | k + 1 => ι (k + 1) ⊕ ι k

/-- The basis of `A ⋆ D⁰`: `(a, 0)`, `(0, c)` and the new vertex `(0, 1)`. -/
noncomputable def coneBasis : ∀ n, Module.Basis (coneIdx β.ι n) ℤ (A.coneRight.complex.X n)
  | 0 => (β.basis 0).prod (Module.Basis.singleton Unit ℤ)
  | k + 1 => (β.basis (k + 1)).prod (β.basis k)

theorem coneBasis_zero_inl (i : β.ι 0) : coneBasis β 0 (Sum.inl i) = pr0 (β.basis 0 i) 0 :=
  Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)

theorem coneBasis_zero_inr (u : Unit) : coneBasis β 0 (Sum.inr u) = pr0 0 1 :=
  Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
    ((Module.Basis.prod_apply_inr_snd _ _ _).trans (Module.Basis.singleton_apply _ _ _))

theorem coneBasis_succ_inl (k : ℕ) (i : β.ι (k + 1)) :
    coneBasis β (k + 1) (Sum.inl i) = prS k (β.basis (k + 1) i) 0 :=
  Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)

theorem coneBasis_succ_inr (k : ℕ) (i : β.ι k) :
    coneBasis β (k + 1) (Sum.inr i) = prS k 0 (β.basis k i) :=
  Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) (Module.Basis.prod_apply_inr_snd _ _ _)

theorem repr_cone_zero_inl (a : A.complex.X 0) (m : ℤ) (i : β.ι 0) :
    (coneBasis β 0).repr (pr0 a m) (Sum.inl i) = (β.basis 0).repr a i :=
  Module.Basis.prod_repr_inl _ _ _ _

theorem repr_cone_zero_inr (a : A.complex.X 0) (m : ℤ) (u : Unit) :
    (coneBasis β 0).repr (pr0 a m) (Sum.inr u) = m :=
  (Module.Basis.prod_repr_inr _ _ _ _).trans (Module.Basis.singleton_repr _ _ _ _)

theorem repr_cone_succ_inl (k : ℕ) (a : A.complex.X (k + 1)) (c : A.complex.X k)
    (i : β.ι (k + 1)) : (coneBasis β (k + 1)).repr (prS k a c) (Sum.inl i) =
      (β.basis (k + 1)).repr a i :=
  Module.Basis.prod_repr_inl _ _ _ _

theorem repr_cone_succ_inr (k : ℕ) (a : A.complex.X (k + 1)) (c : A.complex.X k) (i : β.ι k) :
    (coneBasis β (k + 1)).repr (prS k a c) (Sum.inr i) = (β.basis k).repr c i :=
  Module.Basis.prod_repr_inr _ _ _ _

theorem cone_basisPart_zero (s : ℤ) (a : A.complex.X 0) (m : ℤ) :
    A.coneRight.basisPart (coneBasis β) s 0 (pr0 a m) =
      pr0 (A.basisPart β.basis s 0 a) (max (s * m) 0) := by
  apply (coneBasis β 0).repr.injective
  ext (i | u)
  · rw [repr_basisPart, repr_cone_zero_inl, repr_cone_zero_inl, repr_basisPart]
  · rw [repr_basisPart, repr_cone_zero_inr, repr_cone_zero_inr]

theorem cone_basisPart_succ (s : ℤ) (k : ℕ) (a : A.complex.X (k + 1)) (c : A.complex.X k) :
    A.coneRight.basisPart (coneBasis β) s (k + 1) (prS k a c) =
      prS k (A.basisPart β.basis s (k + 1) a) (A.basisPart β.basis s k c) := by
  apply (coneBasis β (k + 1)).repr.injective
  ext (i | i)
  · rw [repr_basisPart, repr_cone_succ_inl, repr_cone_succ_inl, repr_basisPart]
  · rw [repr_basisPart, repr_cone_succ_inr, repr_cone_succ_inr, repr_basisPart]

theorem basisPart_zero' (s : ℤ) (n : ℕ) : A.basisPart β.basis s n 0 = 0 :=
  basisPart_eq_zero _ s n 0 fun i => by simp

theorem atomZero_succ {B : AugmentedDirectedComplex} {κ : ℕ → Type}
    (c : ∀ n, Module.Basis (κ n) ℤ (B.complex.X n)) (s : ℤ) (j : ℕ)
    (x : B.complex.X (j + 1)) :
    B.atomZero c s (j + 1) x =
      B.atomZero c s j (B.basisPart c s j ((B.complex.d (j + 1) j).hom x)) :=
  rfl

theorem basis_nonneg (n : ℕ) (i j : β.ι n) : 0 ≤ (β.basis n).repr (β.basis n j) i := by
  classical
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- `⟨(a, 0)⟩_0^± = (⟨a⟩_0^±, 0)`: the cells of `A` keep their iterated sources and targets. -/
theorem cone_atomZero_inl (s : ℤ) : ∀ (j : ℕ) (a : A.complex.X (j + 1)),
    A.coneRight.atomZero (coneBasis β) s (j + 1) (prS j a 0) =
      (pr0 (A.atomZero β.basis s (j + 1) a) 0)
  | 0, a => by
    rw [atomZero_succ, coneRight_d_one_zero, map_zero, sub_zero, cone_basisPart_zero, mul_zero,
      max_self]
    rfl
  | j + 1, a => by
    rw [atomZero_succ, coneRight_d_succ, map_zero, smul_zero, add_zero, cone_basisPart_succ,
      basisPart_zero', cone_atomZero_inl s j]
    rfl

/-- `ε⟨(0, y)⟩_0^± = ε⟨y⟩_0^±` for `y ≥ 0` (the cone cells), and the intermediate state
`(y, (∂y)^s)` reached when the sign `(-1)^j` of the cone differential is `s`. -/
theorem cone_augmentation_atomZero {s : ℤ} (hs : s = 1 ∨ s = -1) : ∀ j : ℕ,
    (∀ y : A.complex.X j, (∀ i, 0 ≤ (β.basis j).repr y i) →
      A.coneRight.augmentation.hom (A.coneRight.atomZero (coneBasis β) s (j + 1)
        (prS j 0 y)) =
          A.augmentation.hom (A.atomZero β.basis s j y)) ∧
    ((-1 : ℤ) ^ j = s → ∀ y : A.complex.X (j + 1),
      A.coneRight.augmentation.hom (A.coneRight.atomZero (coneBasis β) s (j + 1)
        (prS j y (A.basisPart β.basis s j ((A.complex.d (j + 1) j).hom y)))) =
        A.augmentation.hom
          (A.atomZero β.basis s j (A.basisPart β.basis s j ((A.complex.d (j + 1) j).hom y))))
  | 0 => by
    refine ⟨fun y hy => ?_, fun h y => ?_⟩
    · rw [atomZero_succ, coneRight_d_one_zero, map_zero, zero_sub, cone_basisPart_zero]
      refine (coneRight_augmentation _ _).trans ?_
      have hε := augmentation_nonneg_of β y hy
      rcases hs with rfl | rfl
      · rw [show -y = (-(1 : ℤ)) • y by simp, basisPart_neg_smul β.basis (Or.inl rfl) 0 y hy,
          map_zero, one_mul, max_eq_left hε, zero_add]
        rfl
      · rw [show -y = (-1 : ℤ) • y by simp, basisPart_smul_self β.basis (Or.inr rfl) 0 y hy,
          max_eq_right (by linarith), add_zero]
        rfl
    · rw [pow_zero] at h
      subst h
      rw [atomZero_succ, coneRight_d_one_zero, cone_basisPart_zero]
      refine (coneRight_augmentation _ _).trans ?_
      have h0 := basisPart_sub_basisPart β.basis (Or.inl rfl) 0 ((A.complex.d 1 0).hom y)
      rw [one_smul] at h0
      rw [h0, map_zero, zero_add, one_mul, max_eq_left
        (augmentation_nonneg_of β _ (basisPart_nonneg β.basis 1 0 _))]
      rfl
  | j + 1 => by
    obtain ⟨Z, W⟩ := cone_augmentation_atomZero hs j
    refine ⟨fun y hy => ?_, fun h y => ?_⟩
    · rw [atomZero_succ, coneRight_d_succ, map_zero, zero_add, cone_basisPart_succ]
      have hsign : (-1 : ℤ) ^ j = s ∨ (-1 : ℤ) ^ j = -s := by
        rcases neg_one_pow_eq_or ℤ j with h | h <;> rcases hs with rfl | rfl <;> simp [h]
      rcases hsign with h | h
      · rw [h, basisPart_smul_self β.basis hs _ y hy]
        exact W h y
      · rw [h, basisPart_neg_smul β.basis hs _ y hy]
        exact Z _ (basisPart_nonneg β.basis s j _)
    · have h' : (-1 : ℤ) ^ j = -s := by
        rw [← h, pow_succ]
        ring
      rw [atomZero_succ, coneRight_d_succ, cone_basisPart_succ, h', neg_smul, ← sub_eq_add_neg,
        basisPart_sub_basisPart β.basis hs]
      exact Z _ (basisPart_nonneg β.basis s j _)

theorem cone_unital (n : ℕ) (i : coneIdx β.ι n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    A.coneRight.augmentation.hom
      (A.coneRight.atomZero (coneBasis β) s n (coneBasis β n i)) = 1 := by
  have hu : ∀ n i, A.augmentation.hom (A.atomZero β.basis s n (β.basis n i)) = 1 :=
    fun n i => by
    rcases hs with rfl | rfl
    exacts [(β.unital n i).2, (β.unital n i).1]
  rcases n with _ | k
  · rcases i with i | u
    · rw [coneBasis_zero_inl]
      exact (coneRight_augmentation _ _).trans ((add_zero _).trans (hu 0 i))
    · rw [coneBasis_zero_inr]
      exact (coneRight_augmentation _ _).trans (by rw [map_zero, zero_add])
  · rcases i with i | i
    · rw [coneBasis_succ_inl, cone_atomZero_inl]
      exact (coneRight_augmentation _ _).trans ((add_zero _).trans (hu _ i))
    · rw [coneBasis_succ_inr, (cone_augmentation_atomZero β hs k).1 _ (basis_nonneg β k · i)]
      exact hu k i

theorem cone_submonoid_eq (n : ℕ) :
    A.coneRight.submonoid n = AddSubmonoid.closure (Set.range (coneBasis β n)) := by
  ext x
  rw [mem_closure_range_iff]
  rcases n with _ | k
  · rw [pr0_eta x]
    generalize (show A.complex.X 0 × ℤ from x).1 = a
    generalize (show A.complex.X 0 × ℤ from x).2 = m
    show (a ∈ A.submonoid 0 ∧ 0 ≤ m) ↔ _
    rw [β.submonoid_eq, mem_closure_range_iff, Sum.forall]
    exact Iff.and (forall_congr' fun i =>
      iff_of_eq (congrArg (0 ≤ ·) (repr_cone_zero_inl β a m i).symm))
      ⟨fun h u => h.trans (repr_cone_zero_inr β a m u).ge,
        fun h => (h ()).trans (repr_cone_zero_inr β a m ()).le⟩
  · rw [prS_eta k x]
    generalize (show A.complex.X (k + 1) × A.complex.X k from x).1 = a
    generalize (show A.complex.X (k + 1) × A.complex.X k from x).2 = c
    show (a ∈ A.submonoid (k + 1) ∧ c ∈ A.submonoid k) ↔ _
    rw [β.submonoid_eq, β.submonoid_eq, mem_closure_range_iff, mem_closure_range_iff, Sum.forall]
    exact Iff.and (forall_congr' fun i =>
      iff_of_eq (congrArg (0 ≤ ·) (repr_cone_succ_inl β k a c i).symm))
      (forall_congr' fun i => iff_of_eq (congrArg (0 ≤ ·) (repr_cone_succ_inr β k a c i).symm))

/-- The cell of `A` under a cell of `A ⋆ D⁰`: `a ↦ a`, `a ⋆ v ↦ a`, and `v ↦ none`. -/
def proj : (Σ n, coneIdx β.ι n) → Option (Σ n, β.ι n)
  | ⟨0, Sum.inl i⟩ => some ⟨0, i⟩
  | ⟨0, Sum.inr _⟩ => none
  | ⟨k + 1, Sum.inl i⟩ => some ⟨k + 1, i⟩
  | ⟨k + 1, Sum.inr i⟩ => some ⟨k, i⟩

/-- `false` on the cells of `A`, `true` on the cones and on `v`. -/
def side : (Σ n, coneIdx β.ι n) → Bool
  | ⟨0, Sum.inl _⟩ => false
  | ⟨0, Sum.inr _⟩ => true
  | ⟨_ + 1, Sum.inl _⟩ => false
  | ⟨_ + 1, Sum.inr _⟩ => true

/-- A step `a <_N a ⋆ v` (for `|a|` even) or `a ⋆ v <_N a` (for `|a|` odd). -/
def Cross (x y : Σ n, coneIdx β.ι n) : Prop :=
  ∃ a, proj β x = some a ∧ proj β y = some a ∧ side β x ≠ side β y ∧
    (side β x = false ↔ Even a.1)

/-- Every step of `A ⋆ D⁰` is a step of `A` under `proj`, a cross step, or a step into `v`. -/
theorem step_cases {x y : Σ n, coneIdx β.ι n}
    (h : A.coneRight.SteinerStep (coneBasis β) x y) :
    (∃ a a', proj β x = some a ∧ proj β y = some a' ∧ A.SteinerStep β.basis a a') ∨
      Cross β x y ∨ (proj β y = none ∧ proj β x ≠ none) := by
  classical
  cases h with
  | @source n i j h =>
    rcases n with _ | k
    · rcases j with j | j <;> rcases i with i | u
      · rw [coneBasis_succ_inl, coneRight_d_one_zero, map_zero, sub_zero,
          repr_cone_zero_inl] at h
        exact Or.inl ⟨_, _, rfl, rfl, .source i j h⟩
      · rw [coneBasis_succ_inl, coneRight_d_one_zero, map_zero, repr_cone_zero_inr] at h
        exact absurd h (lt_irrefl 0)
      · rw [coneBasis_succ_inr, coneRight_d_one_zero, map_zero, zero_sub, repr_cone_zero_inl,
          map_neg, Module.Basis.repr_self] at h
        have h' := single_smul_lt 1 i j (by simpa using h)
        obtain rfl := h'.1
        exact Or.inr (Or.inl ⟨⟨0, i⟩, rfl, rfl, by simp [side], by simp [side]⟩)
      · rw [coneBasis_succ_inr, coneRight_d_one_zero, repr_cone_zero_inr] at h
        exact absurd h (not_lt.2 (augmentation_nonneg_of β _ (basis_nonneg β 0 · j)))
    · rcases j with j | j <;> rcases i with i | i
      · rw [coneBasis_succ_inl, coneRight_d_succ, smul_zero, add_zero, repr_cone_succ_inl] at h
        exact Or.inl ⟨_, _, rfl, rfl, .source i j h⟩
      · rw [coneBasis_succ_inl, coneRight_d_succ, map_zero, repr_cone_succ_inr, map_zero] at h
        exact absurd h (lt_irrefl 0)
      · rw [coneBasis_succ_inr, coneRight_d_succ, map_zero, zero_add, repr_cone_succ_inl,
          map_zsmul, Module.Basis.repr_self] at h
        obtain ⟨rfl, hk⟩ := single_smul_lt k i j h
        exact Or.inr (Or.inl ⟨⟨k + 1, i⟩, rfl, rfl, by simp [side],
          by simp [side, hk.add_one]⟩)
      · rw [coneBasis_succ_inr, coneRight_d_succ, repr_cone_succ_inr] at h
        exact Or.inl ⟨_, _, rfl, rfl, .source i j h⟩
  | @target n i j h =>
    rcases n with _ | k
    · rcases i with i | i <;> rcases j with j | u
      · rw [coneBasis_succ_inl, coneRight_d_one_zero, map_zero, sub_zero,
          repr_cone_zero_inl] at h
        exact Or.inl ⟨_, _, rfl, rfl, .target i j h⟩
      · rw [coneBasis_succ_inl, coneRight_d_one_zero, map_zero, repr_cone_zero_inr] at h
        exact absurd h (lt_irrefl 0)
      · rw [coneBasis_succ_inr, coneRight_d_one_zero, map_zero, zero_sub, repr_cone_zero_inl,
          map_neg, Module.Basis.repr_self] at h
        rw [Finsupp.neg_apply] at h
        exact absurd h (not_lt.2 (neg_nonpos.2 (by rw [Finsupp.single_apply]; split_ifs <;> simp)))
      · exact Or.inr (Or.inr ⟨rfl, by simp [proj]⟩)
    · rcases i with i | i <;> rcases j with j | j
      · rw [coneBasis_succ_inl, coneRight_d_succ, smul_zero, add_zero, repr_cone_succ_inl] at h
        exact Or.inl ⟨_, _, rfl, rfl, .target i j h⟩
      · rw [coneBasis_succ_inl, coneRight_d_succ, map_zero, repr_cone_succ_inr, map_zero] at h
        exact absurd h (lt_irrefl 0)
      · rw [coneBasis_succ_inr, coneRight_d_succ, map_zero, zero_add, repr_cone_succ_inl,
          map_zsmul, Module.Basis.repr_self] at h
        obtain ⟨rfl, hk⟩ := single_smul_pos k j i h
        refine Or.inr (Or.inl ⟨⟨k + 1, j⟩, rfl, rfl, by simp [side], ?_⟩)
        simp only [side, Bool.true_eq_false, false_iff, Nat.not_even_iff_odd]
        exact hk.add_one
      · rw [coneBasis_succ_inr, coneRight_d_succ, repr_cone_succ_inr] at h
        exact Or.inl ⟨_, _, rfl, rfl, .target i j h⟩

theorem cone_loopFree (x : Σ n, coneIdx β.ι n) :
    ¬ Relation.TransGen (A.coneRight.SteinerStep (coneBasis β)) x x := by
  intro hx
  have key : ∀ x y, Relation.TransGen (A.coneRight.SteinerStep (coneBasis β)) x y →
      (∃ a a', proj β x = some a ∧ proj β y = some a' ∧
        Relation.TransGen (A.SteinerStep β.basis) a a') ∨ Cross β x y ∨ proj β y = none := by
    intro x y h
    induction h with
    | single h =>
      rcases step_cases β h with ⟨a, a', h1, h2, h3⟩ | h | h
      exacts [Or.inl ⟨a, a', h1, h2, .single h3⟩, Or.inr (Or.inl h), Or.inr (Or.inr h.1)]
    | @tail y z _ hyz ih =>
      rcases step_cases β hyz with
        ⟨b, b', hb, hb', hstep⟩ | ⟨c, hcy, hcz, hs, hse⟩ | ⟨hz, -⟩
      · rcases ih with ⟨a, a', ha, ha', hA⟩ | ⟨c, hcx, hcy, -, -⟩ | hnone
        · obtain rfl : a' = b := Option.some.inj (ha'.symm.trans hb)
          exact Or.inl ⟨a, b', ha, hb', hA.tail hstep⟩
        · obtain rfl : c = b := Option.some.inj (hcy.symm.trans hb)
          exact Or.inl ⟨c, b', hcx, hb', .single hstep⟩
        · simp [hnone] at hb
      · rcases ih with ⟨a, a', ha, ha', hA⟩ | ⟨c', hcx, hcy', hs', hse'⟩ | hnone
        · obtain rfl : a' = c := Option.some.inj (ha'.symm.trans hcy)
          exact Or.inl ⟨a, a', ha, hcz, hA⟩
        · obtain rfl : c' = c := Option.some.inj (hcy'.symm.trans hcy)
          exfalso
          revert hs hse hs' hse'
          cases side β x <;> cases side β y <;> simp
        · simp [hnone] at hcy
      · exact Or.inr (Or.inr hz)
  rcases key x x hx with ⟨a, a', h1, h2, hA⟩ | ⟨c, -, -, hne, -⟩ | hnone
  · obtain rfl : a = a' := Option.some.inj (h1.symm.trans h2)
    exact β.loopFree a hA
  · exact hne rfl
  · obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.mp hx
    rcases step_cases β hxy with ⟨a, -, h1, -⟩ | ⟨c, h1, -⟩ | ⟨-, h1⟩
    · simp [hnone] at h1
    · simp [hnone] at h1
    · exact h1 hnone

/-- `A ⋆ D⁰` is a Steiner complex when `A` is. -/
noncomputable def coneSteinerBasis : A.coneRight.SteinerBasis where
  ι := coneIdx β.ι
  basis := coneBasis β
  submonoid_eq := cone_submonoid_eq β
  unital n i := ⟨cone_unital β n i (-1) (Or.inr rfl), cone_unital β n i 1 (Or.inl rfl)⟩
  loopFree := cone_loopFree β

variable (A) in
/-- `ℤ ← λ(A ⋆ D⁰)` is exact in every degree: the cone contraction `(a, c) ↦ (0, ±a)`. -/
theorem cone_exactAt : ∀ k, A.coneRight.augmented.ExactAt k
  | 0 => by
    rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (ChainComplex.prev ℕ 0)
      ChainComplex.next_nat_zero,
      ShortComplex.ab_exact_iff]
    intro (m : ℤ) _
    refine ⟨pr0 0 m, (coneRight_augmentation (A := A) 0 m).trans ?_⟩
    rw [map_zero, zero_add]
  | 1 => by
    rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (ChainComplex.prev ℕ 1)
      (ChainComplex.next_nat_succ 0), ShortComplex.ab_exact_iff]
    intro x hx
    change A.coneRight.augmentation.hom x = 0 at hx
    rw [pr0_eta x] at hx ⊢
    generalize (show A.complex.X 0 × ℤ from x).1 = a at hx ⊢
    generalize (show A.complex.X 0 × ℤ from x).2 = m at hx ⊢
    rw [coneRight_augmentation] at hx
    refine ⟨prS 0 0 (-a), ?_⟩
    show (A.coneRight.complex.d 1 0).hom (prS 0 0 (-a)) = pr0 a m
    rw [coneRight_d_one_zero, map_zero, zero_sub, neg_neg, map_neg, pr0_inj]
    exact ⟨rfl, by linarith⟩
  | 2 => by
    rw [HomologicalComplex.exactAt_iff' _ 3 2 1 (ChainComplex.prev ℕ 2)
      (ChainComplex.next_nat_succ 1), ShortComplex.ab_exact_iff]
    intro x hx
    change (A.coneRight.complex.d 1 0).hom x = 0 at hx
    rw [prS_eta 0 x] at hx ⊢
    generalize (show A.complex.X 1 × A.complex.X 0 from x).1 = a at hx ⊢
    generalize (show A.complex.X 1 × A.complex.X 0 from x).2 = c at hx ⊢
    rw [coneRight_d_one_zero, ← pr0_zero, pr0_inj, sub_eq_zero] at hx
    refine ⟨prS 1 0 a, ?_⟩
    show (A.coneRight.complex.d (0 + 2) (0 + 1)).hom (prS (0 + 1) 0 a) = prS 0 a c
    rw [coneRight_d_succ]
    exact prS_inj.2 ⟨by simp, hx.1⟩
  | i + 3 => by
    rw [HomologicalComplex.exactAt_iff' _ (i + 4) (i + 3) (i + 2) (ChainComplex.prev ℕ _)
      (ChainComplex.next_nat_succ _), ShortComplex.ab_exact_iff]
    intro x hx
    change (A.coneRight.complex.d (i + 2) (i + 1)).hom x = 0 at hx
    rw [prS_eta (i + 1) x] at hx ⊢
    generalize (show A.complex.X (i + 2) × A.complex.X (i + 1) from x).1 = a at hx ⊢
    generalize (show A.complex.X (i + 2) × A.complex.X (i + 1) from x).2 = c at hx ⊢
    rw [coneRight_d_succ, ← prS_zero, prS_inj] at hx
    refine ⟨prS (i + 2) 0 ((-1 : ℤ) ^ (i + 1) • a), ?_⟩
    show (A.coneRight.complex.d (i + 1 + 2) (i + 1 + 1)).hom
      (prS (i + 1 + 1) 0 ((-1 : ℤ) ^ (i + 1) • a)) = prS (i + 1) a c
    rw [coneRight_d_succ, map_zero, zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul, map_zsmul, eq_neg_of_add_eq_zero_left hx.1, smul_neg,
      smul_smul, ← pow_add]
    refine prS_inj.2 ⟨rfl, ?_⟩
    rw [show i + 1 + i = 2 * i + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
      neg_one_smul, neg_neg]

/-- The empty basis of `λ(∅) = 0`. -/
noncomputable def emptyBasis : empty.SteinerBasis where
  ι _ := Empty
  basis _ := Module.Basis.empty _
  submonoid_eq n := by
    rw [Set.range_eq_empty, AddSubmonoid.closure_empty]
    rfl
  unital _ i := i.elim
  loopFree x := x.2.elim

/-- The Steiner basis of `Δⁿ = ∅ ⋆ D⁰ ⋆ ⋯ ⋆ D⁰`: its faces. -/
noncomputable def orientalBasis : ∀ n, (oriental n).SteinerBasis
  | 0 => coneSteinerBasis emptyBasis
  | n + 1 => coneSteinerBasis (orientalBasis n)

/-- `Δⁿ` has exactly one `n`-face and no faces above dimension `n`. -/
theorem orientalBasis_cells : ∀ n, Nonempty (Unique ((orientalBasis n).ι n)) ∧
    ∀ k, n < k → IsEmpty ((orientalBasis n).ι k)
  | 0 => by
    refine ⟨⟨show Unique (Empty ⊕ Unit) from
      { default := Sum.inr (), uniq := by rintro (e | u); exacts [e.elim, rfl] }⟩, ?_⟩
    rintro (_ | k) hk
    · exact absurd hk (lt_irrefl 0)
    · exact show IsEmpty (Empty ⊕ Empty) from inferInstance
  | n + 1 => by
    obtain ⟨⟨u⟩, he⟩ := orientalBasis_cells n
    have := he (n + 1) (Nat.lt_succ_self n)
    refine ⟨⟨show Unique ((orientalBasis n).ι (n + 1) ⊕ (orientalBasis n).ι n) from
      { default := Sum.inr default
        uniq := by rintro (e | x); exacts [isEmptyElim e, congrArg _ (Unique.eq_default x)] }⟩,
      ?_⟩
    rintro (_ | k) hk
    · exact absurd hk (Nat.not_lt_zero _)
    · have := he (k + 1) (by omega)
      have := he k (by omega)
      exact show IsEmpty ((orientalBasis n).ι (k + 1) ⊕ (orientalBasis n).ι k) from
        inferInstance

end AugmentedDirectedComplex.OrientedPolytopeSanity.OrientalFamilyPrep

namespace AugmentedDirectedComplex.OrientedPolytopeSanity

open OrientalFamilyPrep in
/-- The orientals `n ↦ Δⁿ` as a family of oriented polytopes: each `Δⁿ` is a Steiner complex
(its faces form a strongly loop-free unital basis) with exactly one `n`-cell and none above, and
`ℤ ← λ(Δⁿ)` is acyclic. Gepner–Heine's family `Δ` (Definition 3.1.2, Notation 2.6.34,
Theorem 2.7.8).
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
noncomputable def orientalFamily_prepWitness : OrientedPolytopeFamily where
  obj n := ⟨oriental n, ⟨orientalBasis n⟩⟩
  topCell n := ⟨orientalBasis n, (orientalBasis_cells n).1, (orientalBasis_cells n).2⟩
  acyclic n k := by
    cases n
    exacts [cone_exactAt empty k, cone_exactAt (oriental _) k]

/-- The `n`-th polytope of the oriental family is the oriental `Δⁿ` itself (not a trivial
stand-in): the family is Gepner–Heine's `Δ`.
Catalogue: ht-def-family-of-oriented-polytopes-axiomatic-definition. -/
theorem orientalFamily_prepWitness_obj :
    ∀ n, (orientalFamily_prepWitness.obj n).obj = oriental n :=
  fun _ => rfl

end AugmentedDirectedComplex.OrientedPolytopeSanity

namespace AliasAgreement.CategoryG
universe w v u
open CategoryTheory Limits MonoidalCategory Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-free-living-isomorphism. -/
theorem walkingIso_agreement :
    (WalkingIso.zero : WalkingIso.{0}) ≠ WalkingIso.one ∧
    (∀ a : WalkingIso.{0}, a = WalkingIso.zero ∨ a = WalkingIso.one) ∧
    (∀ a b : WalkingIso.{0}, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b)) ∧
    ∀ {a b : WalkingIso.{0}} (f : a ⟶ b), IsIso f := by
  first
  | exact Aliases.CategoryG.walkingIso_agreement
  | exact Aliases.CategoryG.walkingIso_agreement ..
  | (apply Aliases.CategoryG.walkingIso_agreement <;> assumption)

end AliasAgreement.CategoryG
