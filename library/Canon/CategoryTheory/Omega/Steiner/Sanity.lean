import Canon.CategoryTheory.Omega.Steiner
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.BigOperators

open CategoryTheory Limits TensorProduct HomologicalComplex

namespace AugmentedDirectedComplex.SteinerSanity

/-- The summand inclusion `K_p ⊗ L_q → (K ⊗ L)_n`, spelled as Mathlib's `ιMapBifunctor`. -/
local notation "ιT" =>
  ιMapBifunctor (F := AddCommGrpCat.tensorBifunctor) (c := ComplexShape.down ℕ)

/-- The vertex `v` of `Δ⁰`. -/
def vert : PUnit.{1} × ℤ := (0, 1)

/-- The vertex `v₀` of `Δ¹`. -/
def vertZero : (PUnit.{1} × ℤ) × ℤ := ((0, 1), 0)

/-- The vertex `v₁` of `Δ¹`. -/
def vertOne : (PUnit.{1} × ℤ) × ℤ := ((0, 0), 1)

/-- The edge `e₀₁` of `Δ¹`. -/
def edge : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) := (0, (0, 1))

/-- `v₁ - v₀` in `Δ¹`. -/
def edgeBoundary : (PUnit.{1} × ℤ) × ℤ := ((0, -1), 1)

/-- `ε(a ⊗ b) = ε(a) ε(b)` on `A_0 ⊗ B_0`. Catches a tensor product that drops the augmentation
(`ε = 0`), or uses only one factor's augmentation.
Catalogue: ht-not-tensor-product-of-augmented-directed-complexes. -/
theorem tensor_augmentation_tmul (A B : AugmentedDirectedComplex) (a : A.complex.X 0)
    (b : B.complex.X 0) :
    (ιT A.complex B.complex 0 0 0 rfl ≫ (A.tensor B).augmentation).hom (a ⊗ₜ b) =
      A.augmentation.hom a * B.augmentation.hom b := by
  show (ιT A.complex B.complex 0 0 0 rfl ≫
    tensorAugmentation A.augmentation B.augmentation).hom _ = _
  rw [show ιT A.complex B.complex 0 0 0 rfl ≫
    tensorAugmentation A.augmentation B.augmentation = _ from ι_mapBifunctorDesc ..]
  rfl

/-- `B ⊠ B'` contains `a ⊗ b` for `a ∈ B_p`, `b ∈ B'_q`. Catches a basis monoid that forgets the
generators (`B ⊠ B' = 0`).
Catalogue: ht-not-tensor-product-of-augmented-directed-complexes. -/
theorem tensor_tmul_mem (A B : AugmentedDirectedComplex) {p q : ℕ} {a : A.complex.X p}
    {b : B.complex.X q} (ha : a ∈ A.submonoid p) (hb : b ∈ B.submonoid q) :
    ιT A.complex B.complex p q (p + q) rfl (a ⊗ₜ[ℤ] b) ∈ (A.tensor B).submonoid (p + q) :=
  AddSubmonoid.subset_closure ⟨p, q, rfl, a, ha, b, hb, rfl⟩

/-- Koszul sign: `∂(a ⊗ b) = ∂a ⊗ b - a ⊗ ∂b` for `|a| = |b| = 1`. Catches the unsigned
(non-complex) differential and the sign on the wrong factor.
Catalogue: ht-not-tensor-product-of-augmented-directed-complexes. -/
theorem tensor_d_one_one (K L : ChainComplex AddCommGrpCat.{0} ℕ) :
    ιT K L 1 1 2 rfl ≫ (tensorComplex K L).d 2 1 =
      (AddCommGrpCat.tensorBifunctor.map (K.d 1 0)).app (L.X 1) ≫ ιT K L 0 1 1 rfl -
        (AddCommGrpCat.tensorBifunctor.obj (K.X 1)).map (L.d 1 0) ≫ ιT K L 1 0 1 rfl := by
  have e₁ : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (1, 1) = 1 := rfl
  have e₂ : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (1, 1) = -1 := rfl
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 1 rfl,
    mapBifunctor.d₂_eq _ _ _ _ 1 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 rfl,
    e₁, e₂, one_smul, Units.neg_smul, one_smul, sub_eq_add_neg]

/-- `M ⊗ N = 0` when `N` is trivial. -/
theorem tmul_subsingleton_right {M N : Type} [AddCommGroup M] [AddCommGroup N] [Subsingleton N]
    (u : M ⊗[ℤ] N) : u = 0 :=
  u.induction_on rfl (fun a b => (congrArg (a ⊗ₜ[ℤ] ·) (Subsingleton.elim b 0)).trans
    (tmul_zero _ _)) fun _ _ h h' => by rw [h, h', add_zero]

/-- `M ⊗ N = 0` when `M` is trivial. -/
theorem tmul_subsingleton_left {M N : Type} [AddCommGroup M] [AddCommGroup N] [Subsingleton M]
    (u : M ⊗[ℤ] N) : u = 0 :=
  u.induction_on rfl (fun a b => (congrArg (· ⊗ₜ[ℤ] b) (Subsingleton.elim a 0)).trans
    (zero_tmul _ _)) fun _ _ h h' => by rw [h, h', add_zero]

/-- `(K ⊗ L)_n` is trivial when every summand `K_p ⊗ L_q`, `p + q = n`, is. -/
theorem subsingleton_tensorComplex_X (K L : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ)
    (h : ∀ p q, p + q = n → Subsingleton (K.X p ⊗[ℤ] L.X q)) :
    Subsingleton ((tensorComplex K L).X n) := by
  have e : 𝟙 ((tensorComplex K L).X n) = 0 := mapBifunctor.hom_ext fun p q hpq => by
    have := h p q hpq
    rw [Category.comp_id, comp_zero]
    exact AddCommGrpCat.ext fun t => Subsingleton.elim (α := K.X p ⊗[ℤ] L.X q) t 0 ▸
      (map_zero _).trans (map_zero _).symm
  exact ⟨fun x y => (congrArg (fun f => f.hom x) e).trans
    (congrArg (fun f => f.hom y) e).symm⟩

/-- The groups of `λ(∅)` are trivial. -/
instance (n : ℕ) : Subsingleton (empty.complex.X n) := inferInstanceAs (Subsingleton PUnit)

/-- The degenerate case: `A ⊗ λ(∅) = 0` in every degree. Catches a tensor product that adds
the factors (`A ⊕ B`) or keeps a copy of `A`.
Catalogue: ht-not-tensor-product-of-augmented-directed-complexes. -/
theorem tensor_empty_subsingleton (A : AugmentedDirectedComplex) (n : ℕ) :
    Subsingleton ((A.tensor empty).complex.X n) :=
  subsingleton_tensorComplex_X _ _ n fun _ _ _ =>
    ⟨fun s t => (tmul_subsingleton_right s).trans (tmul_subsingleton_right t).symm⟩

/-- `ε(a ⊗ b) = ε_K(a) ε_L(b)` for any two augmentations; used to tell vertices of `□¹` apart. -/
theorem ι_tensorAugmentation_tmul (K L : ChainComplex AddCommGrpCat.{0} ℕ)
    (εK : K.X 0 ⟶ AddCommGrpCat.of ℤ) (εL : L.X 0 ⟶ AddCommGrpCat.of ℤ) (a : K.X 0)
    (b : L.X 0) :
    (ιT K L 0 0 0 rfl ≫ tensorAugmentation εK εL).hom (a ⊗ₜ b) = εK.hom a * εL.hom b := by
  rw [show ιT K L 0 0 0 rfl ≫ tensorAugmentation εK εL = _ from ι_mapBifunctorDesc ..]
  rfl

/-- `ε(a ⊗ m) = ε(a) m` on `Ã_1 ⊗ B̃_0 = A_0 ⊗ ℤ`: the vertices of `A` keep their augmentation in
`A ⋆ B`. Catches a join that drops the augmentation.
Catalogue: ht-def-join. -/
theorem join_augmentation_left (A B : AugmentedDirectedComplex) (a : A.complex.X 0) (m : ℤ) :
    (ιT A.augmented B.augmented 1 0 1 rfl ≫ (A.join B).augmentation).hom
      ((a : A.augmented.X 1) ⊗ₜ[ℤ] (m : B.augmented.X 0)) = A.augmentation.hom a * m := by
  have e₁ : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (1, 0) = 1 := rfl
  have key : ιT A.augmented B.augmented 1 0 1 rfl ≫
      (tensorComplex A.augmented B.augmented).d 1 0 =
      (AddCommGrpCat.tensorBifunctor.map (A.augmented.d 1 0)).app (B.augmented.X 0) ≫
        ιT A.augmented B.augmented 0 0 0 rfl := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₂_eq_zero _ _ _ _ 1 0 0 (Nat.succ_ne_zero _), add_zero,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 0 rfl,
      e₁, one_smul]
  show ((ιT A.augmented B.augmented 1 0 1 rfl ≫
    (tensorComplex A.augmented B.augmented).d 1 0) ≫
      tensorAugmentation (𝟙 _) (𝟙 _)).hom _ = _
  rw [key, Category.assoc, show ιT A.augmented B.augmented 0 0 0 rfl ≫
    tensorAugmentation (K := A.augmented) (L := B.augmented) (𝟙 _) (𝟙 _) = _ from
    ι_mapBifunctorDesc ..]
  rfl

/-- The vertices `a ⋆ ∅` of `A ⋆ B`, `a ∈ B_0`, lie in the basis monoid. Catches a basis monoid
built from `B ⊠ B'` alone, without the `ℕ ⊆ ℤ` of `Ã` in degree `0`.
Catalogue: ht-def-join. -/
theorem join_vertex_mem (A B : AugmentedDirectedComplex) {a : A.complex.X 0}
    (ha : a ∈ A.submonoid 0) :
    ιT A.augmented B.augmented 1 0 1 rfl
      ((a : A.augmented.X 1) ⊗ₜ[ℤ] ((1 : ℤ) : B.augmented.X 0)) ∈ (A.join B).submonoid 0 :=
  AddSubmonoid.subset_closure ⟨1, 0, rfl, a, ha, (1 : ℤ), ⟨1, rfl⟩, rfl⟩

/-- `∂(a ⋆ b) = ε(a) b - ε(b) a` for vertices `a`, `b`: the edge of `A ⋆ B` runs from `a` to `b`.
Catches the opposite order (`B ⋆ A`), the wrong sign, and the plain tensor product.
Catalogue: ht-def-join. -/
theorem join_d_vertex_vertex (A B : AugmentedDirectedComplex) (a : A.complex.X 0)
    (b : B.complex.X 0) :
    ((A.join B).complex.d 1 0).hom
        (ιT A.augmented B.augmented 1 1 2 rfl
          ((a : A.augmented.X 1) ⊗ₜ[ℤ] (b : B.augmented.X 1))) =
      ιT A.augmented B.augmented 0 1 1 rfl
          ((A.augmentation.hom a : A.augmented.X 0) ⊗ₜ[ℤ] (b : B.augmented.X 1)) -
        ιT A.augmented B.augmented 1 0 1 rfl
          ((a : A.augmented.X 1) ⊗ₜ[ℤ] (B.augmentation.hom b : B.augmented.X 0)) :=
  (congrArg (fun f => f.hom ((a : A.augmented.X 1) ⊗ₜ[ℤ] (b : B.augmented.X 1)))
    (tensor_d_one_one A.augmented B.augmented)).trans rfl

/-- The degenerate case: `∅ ⋆ ∅ = ∅`, trivial in every degree. Catches a join that keeps the
summand `ℤ ⊗ ℤ` of `Ã ⊗ B̃` in degree `0` (no truncation) or adds a cone point.
Catalogue: ht-def-join. -/
theorem join_empty_empty_subsingleton (n : ℕ) :
    Subsingleton ((empty.join empty).complex.X n) :=
  subsingleton_tensorComplex_X _ _ (n + 1) fun p q hpq => by
    rcases p with _ | p
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨n, by omega⟩
      have : Subsingleton (empty.augmented.X (q + 1)) := inferInstanceAs (Subsingleton PUnit)
      exact ⟨fun s t => (tmul_subsingleton_right s).trans (tmul_subsingleton_right t).symm⟩
    · have : Subsingleton (empty.augmented.X (p + 1)) := inferInstanceAs (Subsingleton PUnit)
      exact ⟨fun s t => (tmul_subsingleton_left s).trans (tmul_subsingleton_left t).symm⟩

/-- `x = x⁺ - x⁻` in the basis. Catches `basisPart` ignoring the sign `s` and the `min`/`max`
swap.
Catalogue: ht-def-strong-steiner-complex. -/
theorem basisPart_sub (A : AugmentedDirectedComplex) {ι : ℕ → Type}
    (b : ∀ n, Module.Basis (ι n) ℤ (A.complex.X n)) (n : ℕ) (x : A.complex.X n) :
    A.basisPart b 1 n x - A.basisPart b (-1) n x = x := by
  apply (b n).repr.injective
  ext i
  simp [basisPart, max_zero_sub_max_neg_zero_eq_self]

/-- `⟨x⟩_0^+ - ⟨x⟩_0^- = ∂x` for `x ∈ A_1`. Catches an `atomZero` that walks down with the wrong
sign or skips the differential.
Catalogue: ht-def-strong-steiner-complex. -/
theorem atomZero_one_sub (A : AugmentedDirectedComplex) {ι : ℕ → Type}
    (b : ∀ n, Module.Basis (ι n) ℤ (A.complex.X n)) (x : A.complex.X 1) :
    A.atomZero b 1 1 x - A.atomZero b (-1) 1 x = (A.complex.d 1 0).hom x :=
  basisPart_sub A b 0 _

/-- If `∂ c = -a` for basis elements then `a <_N c` (`a` is a source of `c`). Catches the
inverted sign condition in the source clause.
Catalogue: ht-def-strong-steiner-complex. -/
theorem steinerStep_source (A : AugmentedDirectedComplex) {ι : ℕ → Type}
    (b : ∀ n, Module.Basis (ι n) ℤ (A.complex.X n)) {n : ℕ} (i : ι n) (j : ι (n + 1))
    (h : (A.complex.d (n + 1) n).hom (b (n + 1) j) = -b n i) :
    A.SteinerStep b ⟨n, i⟩ ⟨n + 1, j⟩ :=
  .source i j (by simp [h])

/-- If `∂ c = a` for basis elements then `c <_N a` (`a` is a target of `c`). Catches the
inverted sign condition in the target clause.
Catalogue: ht-def-strong-steiner-complex. -/
theorem steinerStep_target (A : AugmentedDirectedComplex) {ι : ℕ → Type}
    (b : ∀ n, Module.Basis (ι n) ℤ (A.complex.X n)) {n : ℕ} (i : ι (n + 1)) (j : ι n)
    (h : (A.complex.d (n + 1) n).hom (b (n + 1) i) = b n j) :
    A.SteinerStep b ⟨n + 1, i⟩ ⟨n, j⟩ :=
  .target i j (by simp [h])

/-- Strongly loop-free excludes 2-cycles `x <_N y <_N x`. Catches ⸢loop-free⸣ read as
irreflexivity of `<_N` instead of its transitive closure.
Catalogue: ht-def-strong-steiner-complex. -/
theorem steinerBasis_no_two_cycle {A : AugmentedDirectedComplex} (B : A.SteinerBasis)
    {x y : Σ n, B.ι n} (h₁ : A.SteinerStep B.basis x y) (h₂ : A.SteinerStep B.basis y x) :
    False :=
  B.loopFree x (.tail (.single h₁) h₂)

/-- The empty complex has the empty Steiner basis.
Catalogue: ht-def-strong-steiner-complex. -/
noncomputable def emptySteinerBasis : empty.SteinerBasis where
  ι _ := Empty
  basis n := by
    haveI : Subsingleton (empty.complex.X n) := inferInstanceAs (Subsingleton PUnit)
    exact Module.Basis.empty _
  submonoid_eq _ := by rw [Set.range_eq_empty, AddSubmonoid.closure_empty]; rfl
  unital _ i := i.elim
  loopFree x := x.2.elim

/-- The degenerate case `λ(∅)` is a Steiner complex. Catches a definition that demands a nonempty
basis or positive degree.
Catalogue: ht-def-strong-steiner-complex. -/
theorem empty_isSteiner : empty.IsSteiner := ⟨emptySteinerBasis⟩

/-- `Δ⁰` with its augmentation replaced by `0`: not unital. -/
def zeroAug : AugmentedDirectedComplex where
  complex := (oriental 0).complex
  augmentation := 0
  d_comp_augmentation := comp_zero
  submonoid := (oriental 0).submonoid
  augmentation_nonneg _ _ := show (0 : ℤ) ≤ 0 from le_rfl

/-- A vertex with `ε = 0` has no unital basis. Catches a definition without the unitality
`ε⟨a⟩_0^± = 1` (or with `ε⟨a⟩^- = ε⟨a⟩^+` only).
Catalogue: ht-def-strong-steiner-complex. -/
theorem zeroAug_not_isSteiner : ¬ zeroAug.IsSteiner := by
  rintro ⟨B⟩
  have : Nontrivial (zeroAug.complex.X 0) := inferInstanceAs (Nontrivial (PUnit.{1} × ℤ))
  obtain ⟨i⟩ := (B.basis 0).index_nonempty
  exact zero_ne_one (α := ℤ) (B.unital 0 i).1

/-- `ADC^Steiner` does not contain the non-unital `zeroAug`. Catches the full subcategory on the
wrong predicate (e.g. all of `ADC`).
Catalogue: ht-not-full-subcategory-of-steiner-complexes. -/
theorem steinerComplex_ne_zeroAug (X : SteinerComplex) : X.obj ≠ zeroAug :=
  fun h => zeroAug_not_isSteiner (h ▸ X.property)

/-- `λ(∅)` is an object of `ADC^Steiner`. Catches an empty `ADC^Steiner` and the full
subcategory on a predicate that excludes `λ(∅)`.
Catalogue: ht-not-full-subcategory-of-steiner-complexes. -/
theorem empty_mem_steinerComplex : ∃ X : SteinerComplex, X.obj = empty :=
  ⟨⟨empty, empty_isSteiner⟩, rfl⟩

/-- `□⁰ = D⁰` is the point `Δ⁰`. Catches `□⁰ = ∅` (the cube indexed from `-1`).
Catalogue: ht-con-oriented-cube. -/
theorem orientedCube_zero : orientedCube 0 = oriental 0 := rfl

/-- A vertex `v ⊗ v₁` of `□¹` has augmentation `1`. Catches an empty or unaugmented `□¹`.
Catalogue: ht-con-oriented-cube. -/
theorem orientedCube_one_augmentation :
    (orientedCube 1).augmentation.hom (ιT (oriental 0).complex (oriental 1).complex 0 0 0 rfl
      ((vert : (oriental 0).complex.X 0) ⊗ₜ[ℤ] (vertOne : (oriental 1).complex.X 0))) = 1 :=
  (tensor_augmentation_tmul (oriental 0) (oriental 1) vert vertOne).trans rfl

/-- `□¹ = D¹` is the walking arrow: its edge `v ⊗ e₀₁` has `∂ = v ⊗ v₁ - v ⊗ v₀`. Catches the
opposite tensor order `Δ¹ ⊗ □ⁿ` and the tensor with the point instead of `Δ¹`.
Catalogue: ht-con-oriented-cube. -/
theorem orientedCube_one_d :
    ((orientedCube 1).complex.d 1 0).hom (ιT (oriental 0).complex (oriental 1).complex 0 1 1
      rfl ((vert : (oriental 0).complex.X 0) ⊗ₜ[ℤ] (edge : (oriental 1).complex.X 1))) =
      ιT (oriental 0).complex (oriental 1).complex 0 0 0 rfl
        ((vert : (oriental 0).complex.X 0) ⊗ₜ[ℤ]
          (edgeBoundary : (oriental 1).complex.X 0)) := by
  have e₂ : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (0, 1) = 1 := rfl
  have key : ιT (oriental 0).complex (oriental 1).complex 0 1 1 rfl ≫
      (tensorComplex (oriental 0).complex (oriental 1).complex).d 1 0 =
      (AddCommGrpCat.tensorBifunctor.obj ((oriental 0).complex.X 0)).map
        ((oriental 1).complex.d 1 0) ≫
          ιT (oriental 0).complex (oriental 1).complex 0 0 0 rfl := by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq_zero _ _ _ _ 0 1 0 (Nat.succ_ne_zero _), zero_add,
      mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 rfl,
      e₂, one_smul]
  exact (congrArg (fun f => f.hom ((vert : (oriental 0).complex.X 0) ⊗ₜ[ℤ]
    (edge : (oriental 1).complex.X 1))) key).trans rfl

/-- The object `n` of `Δ` is the oriental `Δⁿ`. Catches an off-by-one indexing (`n ↦ Δⁿ⁺¹`).
Catalogue: ht-not-full-subcategory-of-orientals-and-augmented-orientals. -/
theorem orientalCat_obj (n : ℕ) :
    (inducedFunctor (F := _) : OrientalCat ⥤ AugmentedDirectedComplex).obj n = oriental n :=
  rfl

/-- The object `Δ⁻¹` of `Δ_{≥-1}` is empty: its vertex group is trivial. Catches `Δ⁻¹ = Δ⁰`.
Catalogue: ht-not-full-subcategory-of-orientals-and-augmented-orientals. -/
theorem augmentedOrientalCat_none
    (x y : ((inducedFunctor (F := _) : AugmentedOrientalCat ⥤ AugmentedDirectedComplex).obj
      none).complex.X 0) : x = y :=
  Subsingleton.elim (α := PUnit.{1}) x y

/-- The object `some n` of `Δ_{≥-1}` is `Δⁿ`. Catches a shifted indexing.
Catalogue: ht-not-full-subcategory-of-orientals-and-augmented-orientals. -/
theorem augmentedOrientalCat_some (n : ℕ) :
    (inducedFunctor (F := _) : AugmentedOrientalCat ⥤ AugmentedDirectedComplex).obj (some n) =
      oriental n :=
  rfl

/-- The object `n` of `□` is the oriented cube `□ⁿ`. Catches `□` built on the orientals.
Catalogue: ht-not-full-subcategory-of-oriented-cubes. -/
theorem cubeCat_obj (n : ℕ) :
    (inducedFunctor (F := _) : CubeCat ⥤ AugmentedDirectedComplex).obj n = orientedCube n :=
  rfl

/-- The higher groups of `Δ⁰` are trivial. -/
instance (k : ℕ) : Subsingleton ((oriental 0).complex.X (k + 1)) :=
  inferInstanceAs (Subsingleton (PUnit.{1} × PUnit.{1}))

/-- The collapse `A → Δ⁰`, `x ↦ ε(x) v` in degree `0`. -/
def toPoint (A : AugmentedDirectedComplex) : A ⟶ oriental 0 where
  hom :=
    { f := fun
        | 0 => AddCommGrpCat.ofHom ((AddMonoidHom.inr (empty.complex.X 0) ℤ).comp
            A.augmentation.hom)
        | _ + 1 => 0
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rcases j with _ | k
        · refine AddCommGrpCat.ext fun x => Prod.ext rfl ?_
          exact (congrArg (fun f => f.hom x) A.d_comp_augmentation).symm
        · exact (zero_comp).trans comp_zero.symm }
  comp_augmentation := AddCommGrpCat.ext fun x => zero_add (A.augmentation.hom x)
  map_submonoid
    | 0, x, hx => ⟨zero_mem _, A.augmentation_nonneg x hx⟩
    | _ + 1, _, _ => zero_mem _

/-- The vertex `Δ⁰ → A`, `v ↦ x`, at a vertex `x ∈ B_0` with `ε(x) = 1`. -/
def fromPoint (A : AugmentedDirectedComplex) (x : A.complex.X 0) (hx : x ∈ A.submonoid 0)
    (hε : A.augmentation.hom x = 1) : oriental 0 ⟶ A where
  hom :=
    { f := fun
        | 0 => AddCommGrpCat.ofHom ((zmultiplesHom (A.complex.X 0) x).comp
            (AddMonoidHom.snd (empty.complex.X 0) ℤ))
        | _ + 1 => 0
      comm' := by
        rintro i j (rfl : j + 1 = i)
        exact AddCommGrpCat.ext fun y => by rw [Subsingleton.elim y 0, map_zero, map_zero] }
  comp_augmentation := AddCommGrpCat.ext fun y => by
    show A.augmentation.hom (y.2 • x) = 0 + y.2
    rw [map_zsmul, hε, smul_eq_mul, mul_one, zero_add]
  map_submonoid
    | 0, y, hy => by
      show y.2 • x ∈ A.submonoid 0
      rw [← Int.toNat_of_nonneg hy.2, natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ hx _
    | _ + 1, _, _ => zero_mem _

/-- The object of `Δ_{≥-1}` at `n : Option ℕ` (`none` is `Δ⁻¹ = ∅`). -/
def augOrientalObj (n : Option ℕ) : AugmentedOrientalCat := n

/-- The object `□ⁿ` of `□`. -/
def cubeObj (n : ℕ) : CubeCat := n

/-- There is no map `Δ⁰ → Δ⁻¹ = ∅` in `Δ_{≥-1}` (it would send `ε = 1` to `ε = 0`). Catches
`Δ⁻¹ = Δ⁰` and a category whose morphisms forget the augmentation.
Catalogue: ht-not-full-subcategory-of-orientals-and-augmented-orientals. -/
theorem augmentedOrientalCat_isEmpty_hom_point_empty :
    IsEmpty (augOrientalObj (some 0) ⟶ augOrientalObj none) :=
  ⟨fun f => zero_ne_one (α := ℤ)
    (congrArg (fun g => g.hom (vert : (oriental 0).complex.X 0)) f.hom.comp_augmentation)⟩

/-- `Δ⁻¹ = ∅` maps to every `Δⁿ` in `Δ_{≥-1}` (it is initial). Catches `Δ⁻¹` taken to be a
non-empty complex with a unital vertex.
Catalogue: ht-not-full-subcategory-of-orientals-and-augmented-orientals. -/
theorem augmentedOrientalCat_nonempty_hom_empty (n : ℕ) :
    Nonempty (augOrientalObj none ⟶ augOrientalObj (some n)) :=
  ⟨InducedCategory.homMk ⟨0, by rw [HomologicalComplex.zero_f, zero_comp]; rfl,
    fun _ _ _ => zero_mem _⟩⟩

/-- `v ∈ B_0(Δ⁰)`. -/
theorem vert_mem : (vert : (oriental 0).complex.X 0) ∈ (oriental 0).submonoid 0 :=
  ⟨AddSubmonoid.zero_mem _, zero_le_one⟩

/-- `v₀ ∈ B_0(Δ¹)`. -/
theorem vertZero_mem : (vertZero : (oriental 1).complex.X 0) ∈ (oriental 1).submonoid 0 :=
  ⟨vert_mem, le_rfl⟩

/-- `v₁ ∈ B_0(Δ¹)`. -/
theorem vertOne_mem : (vertOne : (oriental 1).complex.X 0) ∈ (oriental 1).submonoid 0 :=
  ⟨⟨AddSubmonoid.zero_mem _, le_rfl⟩, zero_le_one⟩

/-- The vertex `v ⊗ w` of `□¹ = Δ⁰ ⊗ Δ¹`. -/
noncomputable def cubeVertex (w : (oriental 1).complex.X 0) :
    ((oriental 0).tensor (oriental 1)).complex.X 0 :=
  ιT (oriental 0).complex (oriental 1).complex 0 0 0 rfl ((vert : (oriental 0).complex.X 0) ⊗ₜ w)

/-- `v ⊗ w ∈ B_0(□¹)` for `w ∈ B_0(Δ¹)`. -/
theorem cubeVertex_mem {w : (oriental 1).complex.X 0} (hw : w ∈ (oriental 1).submonoid 0) :
    cubeVertex w ∈ ((oriental 0).tensor (oriental 1)).submonoid 0 :=
  tensor_tmul_mem (oriental 0) (oriental 1) (p := 0) (q := 0) vert_mem hw

/-- `ε(v ⊗ w) = ε(w)`. -/
theorem cubeVertex_augmentation (w : (oriental 1).complex.X 0) :
    ((oriental 0).tensor (oriental 1)).augmentation.hom (cubeVertex w) =
      (oriental 1).augmentation.hom w :=
  (tensor_augmentation_tmul (oriental 0) (oriental 1) vert w).trans (one_mul _)

/-- The vertex inclusion `□⁰ → □¹`, `v ↦ v ⊗ w`. -/
noncomputable def cubeVertexHom {w : (oriental 1).complex.X 0}
    (hw : w ∈ (oriental 1).submonoid 0) (hε : (oriental 1).augmentation.hom w = 1) :
    cubeObj 0 ⟶ cubeObj 1 :=
  InducedCategory.homMk
    (fromPoint _ _ (cubeVertex_mem hw) ((cubeVertex_augmentation w).trans hε))

/-- `□⁰ → □¹` has two distinct maps, the vertex inclusions `v ↦ v ⊗ v₀` and `v ↦ v ⊗ v₁`.
Catches `□¹` with a single vertex (`□ⁿ⁺¹ = □ⁿ ⊗ Δ⁰`) and `□⁰ = ∅`.
Catalogue: ht-not-full-subcategory-of-oriented-cubes. -/
theorem cubeCat_exists_ne_hom_zero_one : ∃ f g : cubeObj 0 ⟶ cubeObj 1, f ≠ g := by
  refine ⟨cubeVertexHom vertZero_mem rfl, cubeVertexHom vertOne_mem rfl, fun h => ?_⟩
  let φ : ((oriental 0).tensor (oriental 1)).complex.X 0 ⟶ AddCommGrpCat.of ℤ :=
    tensorAugmentation (K := (oriental 0).complex) (L := (oriental 1).complex)
      (oriental 0).augmentation
      (AddCommGrpCat.ofHom (AddMonoidHom.snd ((oriental 0).complex.X 0) ℤ))
  have e := congrArg (fun k : cubeObj 0 ⟶ cubeObj 1 =>
    φ.hom ((k.hom.hom.f 0).hom (vert : (oriental 0).complex.X 0))) h
  have e₀ : φ.hom ((1 : ℤ) • cubeVertex vertZero) = 0 := by
    rw [one_smul]
    exact (ι_tensorAugmentation_tmul _ _ _ _ _ _).trans rfl
  have e₁ : φ.hom ((1 : ℤ) • cubeVertex vertOne) = 1 := by
    rw [one_smul]
    exact (ι_tensorAugmentation_tmul _ _ _ _ _ _).trans rfl
  exact zero_ne_one (e₀.symm.trans (e.trans e₁))

/-- The vertices `v₀`, `v₁` of `Δ¹`. -/
def vertOf (i : Fin 2) : (oriental 1).complex.X 0 :=
  ![(vertZero : (oriental 1).complex.X 0), vertOne] i

/-- `vᵢ ∈ B_0(Δ¹)`. -/
theorem vertOf_mem (i : Fin 2) : vertOf i ∈ (oriental 1).submonoid 0 := by
  fin_cases i
  exacts [vertZero_mem, vertOne_mem]

/-- `ε(vᵢ) = 1`. -/
theorem vertOf_augmentation (i : Fin 2) : (oriental 1).augmentation.hom (vertOf i) = 1 := by
  fin_cases i <;> rfl

/-- The `v₁`-coordinate `Δ¹_0 → ℤ`. -/
def edgeCoord : (oriental 1).complex.X 0 ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.snd ((oriental 0).complex.X 0) ℤ)

/-- The `v₁`-coordinate of `vᵢ` is `i`. -/
theorem edgeCoord_vertOf (i : Fin 2) : edgeCoord.hom (vertOf i) = i := by
  fin_cases i <;> rfl

/-- The vertex `v ⊗ vᵢ ⊗ vⱼ` of `□² = □¹ ⊗ Δ¹`. -/
noncomputable def squareVertex (i j : Fin 2) : (orientedCube 2).complex.X 0 :=
  ιT (orientedCube 1).complex (oriental 1).complex 0 0 0 rfl
    ((cubeVertex (vertOf i) : (orientedCube 1).complex.X 0) ⊗ₜ vertOf j)

/-- `v ⊗ vᵢ ⊗ vⱼ ∈ B_0(□²)`. -/
theorem squareVertex_mem (i j : Fin 2) : squareVertex i j ∈ (orientedCube 2).submonoid 0 :=
  tensor_tmul_mem (orientedCube 1) (oriental 1) (p := 0) (q := 0)
    (cubeVertex_mem (vertOf_mem i)) (vertOf_mem j)

/-- `ε(v ⊗ vᵢ ⊗ vⱼ) = 1`. -/
theorem squareVertex_augmentation (i j : Fin 2) :
    (orientedCube 2).augmentation.hom (squareVertex i j) = 1 :=
  (tensor_augmentation_tmul (orientedCube 1) (oriental 1) _ _).trans <|
    (congrArg₂ (· * ·) ((cubeVertex_augmentation _).trans (vertOf_augmentation i))
      (vertOf_augmentation j)).trans (one_mul 1)

/-- The vertex inclusion `□⁰ → □²`, `v ↦ v ⊗ vᵢ ⊗ vⱼ`. -/
noncomputable def squareVertexHom (i j : Fin 2) : cubeObj 0 ⟶ cubeObj 2 :=
  InducedCategory.homMk
    (fromPoint _ _ (squareVertex_mem i j) (squareVertex_augmentation i j))

/-- The first coordinate `□²_0 → ℤ`, `(ε ⊗ pr₂) ⊗ ε`, sending `v ⊗ vᵢ ⊗ vⱼ` to `i`. -/
noncomputable def squareCoordFst : (orientedCube 2).complex.X 0 ⟶ AddCommGrpCat.of ℤ :=
  tensorAugmentation (K := (orientedCube 1).complex) (L := (oriental 1).complex)
    (tensorAugmentation (K := (oriental 0).complex) (L := (oriental 1).complex)
      (oriental 0).augmentation edgeCoord)
    (oriental 1).augmentation

/-- The second coordinate `□²_0 → ℤ`, `ε ⊗ pr₂`, sending `v ⊗ vᵢ ⊗ vⱼ` to `j`. -/
noncomputable def squareCoordSnd : (orientedCube 2).complex.X 0 ⟶ AddCommGrpCat.of ℤ :=
  tensorAugmentation (K := (orientedCube 1).complex) (L := (oriental 1).complex)
    (orientedCube 1).augmentation edgeCoord

/-- The first coordinate of `v ⊗ vᵢ ⊗ vⱼ` is `i`. -/
theorem squareCoordFst_squareVertex (i j : Fin 2) :
    squareCoordFst.hom (squareVertex i j) = i := by
  refine (ι_tensorAugmentation_tmul (orientedCube 1).complex (oriental 1).complex _ _ _ _).trans ?_
  rw [vertOf_augmentation, mul_one]
  refine (ι_tensorAugmentation_tmul (oriental 0).complex (oriental 1).complex _ _ _ _).trans ?_
  rw [edgeCoord_vertOf]
  exact one_mul _

/-- The second coordinate of `v ⊗ vᵢ ⊗ vⱼ` is `j`. -/
theorem squareCoordSnd_squareVertex (i j : Fin 2) :
    squareCoordSnd.hom (squareVertex i j) = j := by
  refine (ι_tensorAugmentation_tmul (orientedCube 1).complex (oriental 1).complex _ _ _ _).trans ?_
  rw [edgeCoord_vertOf]
  exact (congrArg (· * (j : ℤ)) ((cubeVertex_augmentation _).trans (vertOf_augmentation i))).trans
    (one_mul _)

/-- `□⁰ → □²` has four distinct maps, the vertex inclusions `v ↦ v ⊗ vᵢ ⊗ vⱼ` of
`□² = □¹ ⊗ Δ¹`, told apart by the coordinates `i` and `j`. Catches a square with fewer than four
vertices (`□ⁿ⁺¹ = □ⁿ ⊗ Δ⁰`, or the recursion stopping at `□¹`), `□⁰ = ∅`, and `□` built on other
objects.
Catalogue: ht-not-full-subcategory-of-oriented-cubes. -/
theorem cubeCat_injective_hom_zero_two :
    ∃ f : Fin 4 → (cubeObj 0 ⟶ cubeObj 2), Function.Injective f := by
  have hg : Function.Injective fun ij : Fin 2 × Fin 2 => squareVertexHom ij.1 ij.2 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have e : ∀ (φ : (orientedCube 2).complex.X 0 ⟶ AddCommGrpCat.of ℤ),
        φ.hom ((1 : ℤ) • squareVertex i j) = φ.hom ((1 : ℤ) • squareVertex i' j') := fun φ =>
      congrArg (fun k : cubeObj 0 ⟶ cubeObj 2 =>
        φ.hom ((k.hom.hom.f 0).hom (vert : (oriental 0).complex.X 0))) h
    simp only [one_smul] at e
    have e₁ := e squareCoordFst
    have e₂ := e squareCoordSnd
    rw [squareCoordFst_squareVertex, squareCoordFst_squareVertex] at e₁
    rw [squareCoordSnd_squareVertex, squareCoordSnd_squareVertex] at e₂
    exact Prod.ext (Fin.ext (by exact_mod_cast e₁)) (Fin.ext (by exact_mod_cast e₂))
  exact ⟨_, hg.comp (finProdFinEquiv (m := 2) (n := 2)).symm.injective⟩

/-- Every element of a trivial group lies in `⊥`. -/
theorem mem_bot_of_subsingleton {M : Type*} [AddZeroClass M] [Subsingleton M] (x : M) :
    x ∈ (⊥ : AddSubmonoid M) :=
  AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)

/-- In a `ℤ`-basis, the submonoid generated by the basis is the nonnegative cone. -/
theorem mem_closure_range_basis_iff {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ M) (x : M) :
    x ∈ AddSubmonoid.closure (Set.range b) ↔ ∀ i, 0 ≤ b.repr x i := by
  classical
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      rw [b.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact add_nonneg (hx i) (hy i)
  · intro h
    rw [← b.sum_repr x]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    rw [← Int.toNat_of_nonneg (h i), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

namespace OrientalOneWitness

/-- The index sets: two vertices, one edge, no higher cells. -/
def idx : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 1
  | _ + 2 => Fin 0

/-- The index sets are finite. -/
instance instFintypeIdx : ∀ n, Fintype (idx n)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | 1 => inferInstanceAs (Fintype (Fin 1))
  | _ + 2 => inferInstanceAs (Fintype (Fin 0))

/-- Coordinates of `Δ¹_0 = (0 × ℤ) × ℤ`: `(v₀, v₁)`-coefficients. -/
def coord0 : (oriental 1).complex.X 0 ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun p := ![(p : (PUnit.{1} × ℤ) × ℤ).1.2, (p : (PUnit.{1} × ℤ) × ℤ).2]
  invFun f := show (PUnit.{1} × ℤ) × ℤ from ((0, f 0), f 1)
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- Coordinates of `Δ¹_1 = (0 × 0) × (0 × ℤ)`: the `e`-coefficient. -/
def coord1 : (oriental 1).complex.X 1 ≃ₗ[ℤ] (Fin 1 → ℤ) where
  toFun p := fun _ => (p : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ)).2.2
  invFun f := show (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) from ((0, 0), (0, f 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i; rfl

/-- The groups of `Δ¹` above degree `1` are trivial. -/
instance instSubsingletonOrientalOneX (k : ℕ) :
    Subsingleton ((oriental 1).complex.X (k + 2)) :=
  inferInstanceAs (Subsingleton ((PUnit.{1} × PUnit.{1}) × (PUnit.{1} × PUnit.{1})))

/-- The bases of the groups of `Δ¹`. -/
noncomputable def basis : ∀ n, Module.Basis (idx n) ℤ ((oriental 1).complex.X n)
  | 0 => Module.Basis.ofEquivFun (ι := Fin 2) coord0
  | 1 => Module.Basis.ofEquivFun (ι := Fin 1) coord1
  | _ + 2 => Module.Basis.empty (ι := Fin 0) _

/-- The vertex basis is `v₀, v₁`. -/
theorem basis_zero_apply (i : Fin 2) : basis 0 i = coord0.symm (Pi.single i 1) :=
  congrFun (Module.Basis.coe_ofEquivFun (ι := Fin 2) coord0) i

/-- The edge basis is `e`. -/
theorem basis_one_apply (i : Fin 1) : basis 1 i = coord1.symm (Pi.single i 1) :=
  congrFun (Module.Basis.coe_ofEquivFun (ι := Fin 1) coord1) i

/-- Vertex coordinates in the basis. -/
theorem repr_zero (x : (oriental 1).complex.X 0) (i : Fin 2) :
    (basis 0).repr x i = coord0 x i :=
  rfl

/-- Edge coordinates in the basis. -/
theorem repr_one (x : (oriental 1).complex.X 1) (i : Fin 1) :
    (basis 1).repr x i = coord1 x i :=
  rfl

/-- `ε(v₀-coefficient, v₁-coefficient) = a + b`. -/
theorem augmentation_apply (p : (oriental 1).complex.X 0) :
    (oriental 1).augmentation.hom p = coord0 p 0 + coord0 p 1 := by
  show (0 : ℤ) + _ + _ = _
  rw [zero_add]
  rfl

/-- `∂e = v₁ - v₀`. -/
theorem d_edge : ((oriental 1).complex.d 1 0).hom (coord1.symm (Pi.single 0 1)) =
    coord0.symm ![-1, 1] :=
  rfl

/-- `⟨x⟩_0^±` for `x` in degree `1`: the positive/negative part of `∂x`. -/
theorem atomZero_one (s : ℤ) (x : (oriental 1).complex.X 1) :
    (oriental 1).atomZero basis s 1 x =
      coord0.symm fun i => max (s * coord0 (((oriental 1).complex.d 1 0).hom x) i) 0 :=
  rfl

/-- `∂e = v₁ - v₀` in coordinates: `(-1, 1)`. -/
theorem repr_d_edge (j : idx 1) (i : idx 0) :
    (basis 0).repr (((oriental 1).complex.d 1 0).hom (basis 1 j)) i =
      (![-1, 1] : Fin 2 → ℤ) (show Fin 2 from i) := by
  change Fin 2 at i
  change Fin 1 at j
  rw [Subsingleton.elim j 0, repr_zero, basis_one_apply, d_edge, LinearEquiv.apply_symm_apply]

/-- The rank `v₀ ↦ 0`, `e ↦ 1`, `v₁ ↦ 2`, strictly increasing along `<_N`. -/
def rank : (Σ n, idx n) → ℕ
  | ⟨0, i⟩ => 2 * (show Fin 2 from i).val
  | ⟨_ + 1, _⟩ => 1

/-- `<_N` raises the rank. -/
theorem rank_lt {x y : Σ n, idx n} (h : (oriental 1).SteinerStep basis x y) :
    rank x < rank y := by
  cases h with
  | @source n i j h =>
    rcases n with _ | n
    · have h' : (![-1, 1] : Fin 2 → ℤ) (show Fin 2 from i) < 0 := by
        rw [← repr_d_edge j i]
        exact h
      clear h
      change Fin 2 at i
      fin_cases i
      · show 2 * 0 < 1
        omega
      · exact absurd h' (by decide)
    · exact Fin.elim0 (show Fin 0 from j)
  | @target n i j h =>
    rcases n with _ | n
    · have h' : 0 < (![-1, 1] : Fin 2 → ℤ) (show Fin 2 from j) := by
        rw [← repr_d_edge i j]
        exact h
      clear h
      change Fin 2 at j
      fin_cases j
      · exact absurd h' (by decide)
      · show 1 < 2 * 1
        omega
    · exact Fin.elim0 (show Fin 0 from i)

end OrientalOneWitness

open OrientalOneWitness in
/-- The Steiner basis of the oriental `Δ¹` (the walking arrow `λΔ¹`): vertices `v₀`, `v₁`,
edge `e` with `∂e = v₁ - v₀`; unital (`ε v₀ = ε v₁ = 1`, `⟨e⟩_0^- = v₀`, `⟨e⟩_0^+ = v₁`) and
strongly loop-free (`v₀ <_N e <_N v₁`). See more: Gepner–Heine, An Oriented Street–Roberts
Conjecture, Definition 2.6.15 and Definition 2.6.33.
Catalogue: ht-def-strong-steiner-complex. -/
noncomputable def arrow_prepWitness : (oriental 1).SteinerBasis where
  ι := idx
  basis := basis
  submonoid_eq
    | 0 => by
      ext p
      rw [mem_closure_range_basis_iff]
      change _ ↔ ∀ i : Fin 2, 0 ≤ (basis 0).repr p i
      simp only [repr_zero, Fin.forall_fin_two]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨mem_bot_of_subsingleton _, h.1⟩, h.2⟩⟩
    | 1 => by
      ext p
      rw [mem_closure_range_basis_iff]
      change _ ↔ ∀ i : Fin 1, 0 ≤ (basis 1).repr p i
      simp only [repr_one, Fin.forall_fin_one]
      exact ⟨fun h => h.2.2, fun h =>
        ⟨⟨mem_bot_of_subsingleton _, mem_bot_of_subsingleton _⟩,
          ⟨mem_bot_of_subsingleton _, h⟩⟩⟩
    | n + 2 => by
      ext p
      rw [mem_closure_range_basis_iff]
      exact ⟨fun _ i => Fin.elim0 (show Fin 0 from i), fun _ =>
        ⟨⟨mem_bot_of_subsingleton _, mem_bot_of_subsingleton _⟩,
          ⟨mem_bot_of_subsingleton _, mem_bot_of_subsingleton _⟩⟩⟩
  unital
    | 0, i => by
      change Fin 2 at i
      show (oriental 1).augmentation.hom (basis 0 i) = 1 ∧
        (oriental 1).augmentation.hom (basis 0 i) = 1
      rw [basis_zero_apply, augmentation_apply, LinearEquiv.apply_symm_apply]
      fin_cases i <;> simp
    | 1, i => by
      change Fin 1 at i
      rw [Subsingleton.elim i 0, atomZero_one, atomZero_one, basis_one_apply, d_edge,
        augmentation_apply, augmentation_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      simp
    | _ + 2, i => Fin.elim0 (show Fin 0 from i)
  loopFree x h := by
    have key : ∀ x y, Relation.TransGen ((oriental 1).SteinerStep basis) x y →
        rank x < rank y := fun x y h => by
      induction h with
      | single h => exact rank_lt h
      | tail _ h ih => exact ih.trans (rank_lt h)
    exact lt_irrefl _ (key x x h)

/-- `AugmentedDirectedComplex` is the source's notion (Definition 2.6.12): its objects are exactly
the quadruples `(A, ∂, ε, B)` of a chain complex of abelian groups in degrees `≥ 0`, an
augmentation `ε : A_0 → ℤ` with `ε ∘ ∂_1 = 0`, and a graded submonoid `B ⊆ A` with
`ε(B_0) ⊆ ℕ`; and a chain map underlies a map `A → A'` (`AugmentedDirectedComplex.Hom`) exactly
when it commutes with the augmentations and sends each `B_n` into `B'_n`.
Catalogue: ht-def-augmented-directed-complex. -/
theorem augmentedDirectedComplex_agreement :
    Nonempty (AugmentedDirectedComplex ≃
      {q : Σ K : ChainComplex AddCommGrpCat.{0} ℕ,
          (K.X 0 ⟶ AddCommGrpCat.of ℤ) × (∀ n, AddSubmonoid (K.X n)) //
        q.1.d 1 0 ≫ q.2.1 = 0 ∧ ∀ x ∈ q.2.2 0, q.2.1.hom x ∈ Set.range ((↑) : ℕ → ℤ)}) ∧
    ∀ (A A' : AugmentedDirectedComplex) (f : A.complex ⟶ A'.complex),
      (∃ g : AugmentedDirectedComplex.Hom A A', g.hom = f) ↔
        (f.f 0 ≫ A'.augmentation = A.augmentation ∧
          ∀ n, ∀ x ∈ A.submonoid n, (f.f n).hom x ∈ A'.submonoid n) := by
  refine ⟨⟨Equiv.mk
    (fun A => ⟨⟨A.complex, A.augmentation, A.submonoid⟩, A.d_comp_augmentation, fun x hx =>
      ⟨(A.augmentation.hom x).toNat, Int.toNat_of_nonneg (A.augmentation_nonneg x hx)⟩⟩)
    (fun q =>
      { complex := q.1.1
        augmentation := q.1.2.1
        d_comp_augmentation := q.2.1
        submonoid := q.1.2.2
        augmentation_nonneg := fun x hx => by
          obtain ⟨m, hm⟩ := q.2.2 x hx
          rw [← hm]
          exact Int.natCast_nonneg m })
    (fun _ => rfl) (fun _ => rfl)⟩, fun A A' f => ⟨?_, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.comp_augmentation, g.map_submonoid⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨f, h₁, h₂⟩, rfl⟩

/-- `AugmentedDirectedComplex.oriental` is the source's `Δⁿ = D⁰ ⋆ ⋯ ⋆ D⁰` (Definition 2.6.33),
built as `∅ ⋆ D⁰ ⋆ ⋯ ⋆ D⁰`: `Δ⁰ = ∅ ⋆ D⁰` and `Δⁿ⁺¹ = Δⁿ ⋆ D⁰` (`coneRight`, the join with the
point), where the new point `v` is a unital vertex (`ε v = 1`) and the join edge `a ⋆ v` on a
vertex `a` has `∂(a ⋆ v) = ε(a) v - a`, the join formula `∂(a ⋆ b) = ε(a) b - ε(b) a` of
`join_d_vertex_vertex` at `b = v`.
Catalogue: ht-def-oriental. -/
theorem oriental_agreement (n : ℕ) :
    oriental 0 = empty.coneRight ∧ oriental (n + 1) = (oriental n).coneRight ∧
    ∀ (A : AugmentedDirectedComplex) (a : A.complex.X 0),
      A.coneRight.augmentation.hom (((0 : A.complex.X 0), (1 : ℤ)) : A.complex.X 0 × ℤ) = 1 ∧
      (A.coneRight.complex.d 1 0).hom
          ((((0 : A.complex.X 1), a) : A.complex.X 1 × A.complex.X 0) :
            A.coneRight.complex.X 1) =
        (((-a, A.augmentation.hom a) : A.complex.X 0 × ℤ) : A.coneRight.complex.X 0) := by
  refine ⟨rfl, rfl, fun A a => ⟨?_, ?_⟩⟩
  · show A.augmentation.hom 0 + 1 = 1
    rw [map_zero, zero_add]
  · exact Prod.ext ((congrArg (· - a) (map_zero (A.complex.d 1 0).hom)).trans (zero_sub a)) rfl

/-- `AugmentedDirectedComplex.instCategory` is the source's `ADC` (Notation 2.6.13): its
morphisms are the maps of augmented directed complexes (`AugmentedDirectedComplex.Hom`), with the
identity chain map as identity and composition of chain maps as composition.
Catalogue: ht-not-category-of-augmented-directed-complexes. -/
theorem category_agreement :
    (∀ A A' : AugmentedDirectedComplex,
      @Quiver.Hom _ instCategory.toCategoryStruct.toQuiver A A' =
        AugmentedDirectedComplex.Hom A A') ∧
    (∀ A : AugmentedDirectedComplex,
      (@CategoryStruct.id _ instCategory.toCategoryStruct A).hom = 𝟙 A.complex) ∧
    ∀ {A B C : AugmentedDirectedComplex} (f : AugmentedDirectedComplex.Hom A B)
      (g : AugmentedDirectedComplex.Hom B C),
      (@CategoryStruct.comp _ instCategory.toCategoryStruct A B C f g).hom = f.hom ≫ g.hom :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end AugmentedDirectedComplex.SteinerSanity
