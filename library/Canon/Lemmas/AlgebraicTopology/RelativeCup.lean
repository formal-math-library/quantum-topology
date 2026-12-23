import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The cup product in the relative cohomology of a pair

The cup product of two singular cochains of a space `X` is a relative cochain of the pair
`(X, S)` as soon as one factor is: the front face and the back face of a singular simplex lying
in `S` lie in `S`.  So the relative cocycles of `(X, S)` are closed under the product, and the
product of a cocycle with a relative coboundary is a relative coboundary.  This gives the cup
product of relative cohomology classes of one pair, which is associative.

## Main definitions and statements

* `AlgebraicTopology.cochainCup_mem_relativeCocycles`,
  `AlgebraicTopology.cochainCup_mem_relativeCoboundaries_left`,
  `AlgebraicTopology.cochainCup_mem_relativeCoboundaries_right`: the cup product of cochains and
  the relative cochains of a pair.
* `AlgebraicTopology.relativeCupProduct m`: the cup product
  `H^p(X, S; A) →ₗ[R] H^q(X, S; B) →ₗ[R] H^(p+q)(X, S; C)` of relative cohomology classes, for a
  bilinear pairing `m` of the coefficient modules.
* `AlgebraicTopology.gradedMonoid_mk_relativeCupProduct_assoc`: its associativity, as an equality
  of homogeneous elements.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-! ### The cup product and relative cochains -/

/-- A product of two cochains whose first factor is a relative cochain of `(X, S)` is a relative
cochain of `(X, S)`: the front face of a singular simplex lying in `S` lies in `S`. -/
theorem cochainCupAux_mem_relativeCochains_left (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCochains R X A S p) (q n : ℕ)
    (ψ : singularCochain X B q) :
    cochainCupAux m p q n φ ψ ∈ relativeCochains R X C S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hφ ⊢
  funext s
  have h := congrFun hφ
    ((TopCat.toSSet.obj (TopCat.of ↥S)).map (frontFace p n).op s)
  simp only [singularCochainMap, LinearMap.funLeft_apply, Pi.zero_apply] at h ⊢
  rw [cochainCupAux_apply, ← NatTrans.naturality_apply, h, map_zero, LinearMap.zero_apply]

/-- A product of two cochains whose second factor is a relative cochain of `(X, S)` is a relative
cochain of `(X, S)`: the back face of a singular simplex lying in `S` lies in `S`. -/
theorem cochainCupAux_mem_relativeCochains_right (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {q : ℕ}
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCochains R X B S q) (p n : ℕ)
    (φ : singularCochain X A p) :
    cochainCupAux m p q n φ ψ ∈ relativeCochains R X C S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hψ ⊢
  funext s
  have h := congrFun hψ
    ((TopCat.toSSet.obj (TopCat.of ↥S)).map (backFace q n).op s)
  simp only [singularCochainMap, LinearMap.funLeft_apply, Pi.zero_apply] at h ⊢
  rw [cochainCupAux_apply, ← NatTrans.naturality_apply (F := TopCat.toSSet.obj (TopCat.of ↥S)) _
    (backFace q n).op, h, map_zero]

/-- The cup product of two relative cocycles of `(X, S)` is a relative cocycle of `(X, S)`. -/
theorem cochainCup_mem_relativeCocycles (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCocycles R X B S q) :
    cochainCup m p q φ ψ ∈ relativeCocycles R X C S (p + q) :=
  ⟨cochainCupAux_mem_relativeCochains_left m hφ.1 q (p + q) ψ,
    cochainCup_mem_singularCocycles m hφ.2 hψ.2⟩

/-- A product landing in a degree that is a successor, whose first factor is the coboundary of a
relative cochain of `(X, S)` and whose second factor is a cocycle, is a relative coboundary. -/
theorem cochainCupAux_singularCoboundary_left_mem_relativeCoboundaries
    (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ} {χ : singularCochain X A p}
    (hχ : χ ∈ relativeCochains R X A S p) {ψ : singularCochain X B q}
    (hψ : ψ ∈ singularCocyclesB R X B q) (N : ℕ) (hN : N = p + q + 1) :
    cochainCupAux m (p + 1) q N (singularCoboundary R X A p χ) ψ ∈
      relativeCoboundaries R X C S N := by
  subst hN
  rw [mem_singularCocycles] at hψ
  refine ⟨cochainCupAux m p q (p + q) χ ψ,
    cochainCupAux_mem_relativeCochains_left m hχ q (p + q) ψ, ?_⟩
  rw [singularCoboundary_cochainCupAux, hψ]
  simp

/-- The cup product of a relative coboundary of `(X, S)` and a cocycle is a relative
coboundary. -/
theorem cochainCup_mem_relativeCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCoboundaries R X A S p) (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ relativeCoboundaries R X C S (p + q) := by
  cases p with
  | zero =>
    have h0 : φ = 0 := hφ
    rw [h0]
    simp
  | succ p =>
    obtain ⟨χ, hχ, rfl⟩ := hφ
    exact cochainCupAux_singularCoboundary_left_mem_relativeCoboundaries m hχ hψ _ (by omega)

/-- The cup product of a cocycle and a relative coboundary of `(X, S)` is a relative
coboundary. -/
theorem cochainCup_mem_relativeCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ singularCocyclesB R X A p) (hψ : ψ ∈ relativeCoboundaries R X B S q) :
    cochainCup m p q φ ψ ∈ relativeCoboundaries R X C S (p + q) := by
  cases q with
  | zero =>
    have h0 : ψ = 0 := hψ
    rw [h0]
    simp
  | succ q =>
    obtain ⟨χ, hχ, rfl⟩ := hψ
    rw [mem_singularCocycles] at hφ
    refine ⟨(-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ,
      Submodule.smul_of_tower_mem _ _ (cochainCupAux_mem_relativeCochains_right m hχ p (p + q) φ),
      ?_⟩
    show singularCoboundary R X C (p + q) ((-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ) =
      cochainCupAux m p (q + 1) (p + q + 1) φ (singularCoboundary R X B q χ)
    rw [map_zsmul, singularCoboundary_cochainCupAux, hφ, smul_add, smul_smul, ← pow_add,
      ← two_mul, pow_mul]
    simp

/-- Every relative cohomology class is the class of a relative cocycle. -/
theorem relativeCohomology.exists_mk_eq {S : Set X} {n : ℕ}
    (c : relativeCohomology R X A S n) :
    ∃ φ : relativeCocycles R X A S n, Submodule.Quotient.mk φ = c :=
  Submodule.Quotient.mk_surjective _ c

/-- Two relative cocycles of degrees that are equal, with the same values, have the same class,
as homogeneous elements. -/
theorem relativeCohomology.gradedMonoid_mk_eq {S : Set X} {n n' : ℕ} (h : n = n')
    (χ : relativeCocycles R X A S n) (ψ : relativeCocycles R X A S n')
    (hχ : ∀ s, (χ : singularCochain X A n) s =
      (ψ : singularCochain X A n') (cast (congrArg (fun k =>
        (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) h) s)) :
    GradedMonoid.mk (A := fun k => relativeCohomology R X A S k) n (Submodule.Quotient.mk χ) =
      GradedMonoid.mk n' (Submodule.Quotient.mk ψ) := by
  subst h
  have : χ = ψ := Subtype.ext (funext fun s => hχ s)
  rw [this]


/-- The cup product of two cochains of degree `0` takes, on a simplex of degree `0`, the pairing
of their values. -/
theorem cochainCup_degree_zero_apply {T : SSet.{u}} (m : A →ₗ[R] B →ₗ[R] C) (φ : T _⦋0⦌ → A)
    (ψ : T _⦋0⦌ → B) (s : T _⦋0 + 0⦌) : cochainCup m 0 0 φ ψ s = m (φ s) (ψ s) := by
  have h1 : frontFace 0 (0 + 0) = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val]
    have : i.val < 0 + 1 := i.isLt
    show min i.val 0 = i.val
    omega
  have h2 : backFace 0 (0 + 0) = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
    rw [backFace_val]
    have : i.val < 0 + 1 := i.isLt
    show 0 - (0 - i.val) = i.val
    omega
  show m (φ (T.map (frontFace 0 (0 + 0)).op s)) (ψ (T.map (backFace 0 (0 + 0)).op s)) = _
  rw [h1, h2]
  simp

/-! ### The relative cup product -/

/-- The relative cohomology class of the cup product of two relative cocycles of the pair
`(X, S)`, as a bilinear map on relative cocycles. -/
noncomputable def relativeCocycleCup (m : A →ₗ[R] B →ₗ[R] C) (S : Set X) (p q : ℕ) :
    relativeCocycles R X A S p →ₗ[R] relativeCocycles R X B S q →ₗ[R]
      relativeCohomology R X C S (p + q) :=
  LinearMap.mk₂ R
    (fun φ ψ => Submodule.Quotient.mk
      ⟨cochainCup (m := m) p q φ.1 ψ.1, cochainCup_mem_relativeCocycles _ φ.2 ψ.2⟩)
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))

/-- The **relative cup product** `H^p(X, S; A) × H^q(X, S; B) → H^(p+q)(X, S; C)` of the pair
formed by a topological space `X` and a subset `S`, with respect to a bilinear pairing
`m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules: the `R`-bilinear map sending the classes of
relative cocycles `φ` and `ψ` to the class of the cochain `cochainCup m p q φ ψ`, whose value on
a singular `(p + q)`-simplex is `m` of the value of `φ` on its front `p`-face and the value of
`ψ` on its back `q`-face.  This cochain vanishes on the singular simplices of `S` because `φ`
does, and it is the coboundary of a cochain vanishing on them when `φ` or `ψ` is. -/
noncomputable def relativeCupProduct (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ} :
    relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B S q →ₗ[R]
      relativeCohomology R X C S (p + q) :=
  LinearMap.liftQ₂ _ _ (relativeCocycleCup (m := m) S p q)
    (fun _ hφ => LinearMap.ext fun ψ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_relativeCoboundaries_left _ hφ ψ.2.2))
    (fun _ hψ => LinearMap.ext fun φ =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (cochainCup_mem_relativeCoboundaries_right _ φ.2.2 hψ))

/-- The relative cup product of the classes of two relative cocycles is the class of their
product. -/
theorem relativeCupProduct_mk_mk (m : A →ₗ[R] B →ₗ[R] C) {S : Set X} {p q : ℕ}
    (φ : relativeCocycles R X A S p) (ψ : relativeCocycles R X B S q) :
    relativeCupProduct m (Submodule.Quotient.mk φ : relativeCohomology R X A S p)
        (Submodule.Quotient.mk ψ : relativeCohomology R X B S q) =
      Submodule.Quotient.mk
        ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_relativeCocycles m φ.2 ψ.2⟩ :=
  rfl

section Associativity

variable {D : Type*} [AddCommGroup D] [Module R D]
  {AB : Type*} [AddCommGroup AB] [Module R AB] {BC : Type*} [AddCommGroup BC] [Module R BC]

/-- Associativity of the relative cup product, for pairings of the coefficient modules that are
associative together: `(x ∪ y) ∪ z` and `x ∪ (y ∪ z)` are the same homogeneous element. -/
theorem gradedMonoid_mk_relativeCupProduct_assoc (m₁ : A →ₗ[R] B →ₗ[R] AB)
    (m₂ : AB →ₗ[R] C →ₗ[R] D) (m₃ : B →ₗ[R] C →ₗ[R] BC) (m₄ : A →ₗ[R] BC →ₗ[R] D)
    (hm : ∀ a b c, m₂ (m₁ a b) c = m₄ a (m₃ b c)) {S : Set X} {p q r : ℕ}
    (x : relativeCohomology R X A S p) (y : relativeCohomology R X B S q)
    (z : relativeCohomology R X C S r) :
    GradedMonoid.mk (A := fun k => relativeCohomology R X D S k) (p + q + r)
        (relativeCupProduct m₂ (relativeCupProduct m₁ x y) z) =
      GradedMonoid.mk (p + (q + r)) (relativeCupProduct m₄ x (relativeCupProduct m₃ y z)) := by
  obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := relativeCohomology.exists_mk_eq y
  obtain ⟨χ, rfl⟩ := relativeCohomology.exists_mk_eq z
  exact relativeCohomology.gradedMonoid_mk_eq (Nat.add_assoc p q r) _ _ fun s =>
    cochainCup_assoc m₁ m₂ m₃ m₄ hm p q r φ.1 ψ.1 χ.1 s

end Associativity

end AlgebraicTopology
