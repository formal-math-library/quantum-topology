import Canon.AlgebraicTopology.Quasicategory.Deformation.SquareZero
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Algebra
import Canon.AlgebraicTopology.Quasicategory.TStructure
import Canon.AlgebraicTopology.Quasicategory.DoldKan
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

/-- A *differential graded algebra* over a commutative ring `R`: an associative `R`-algebra with
an internal `ℤ`-grading and an `R`-linear map `d` that lowers the degree by one, squares to zero
and satisfies the signed Leibniz rule on a first factor that is homogeneous. By
`DGAlgCat.exists_equivalence_mon` dg algebras are the monoids in the complexes of `R`-modules, with
the same elements, differential and products.

See more: lurie-ha p.1220
Catalogue: ht-def-differential-graded-algebra-2. -/
structure DGAlgCat (R : Type u) [CommRing R] where
  /-- The underlying algebra `A`. -/
  carrier : Type v
  [ring : Ring carrier] [algebra : Algebra R carrier]
  /-- The grading: `deg n` is `Aₙ`. -/
  deg : ℤ → Submodule R carrier
  [gradedAlgebra : GradedAlgebra deg]
  /-- The differential. -/
  d : carrier →ₗ[R] carrier
  d_mem {n : ℤ} {x : carrier} : x ∈ deg n → d x ∈ deg (n - 1)
  d_d (x : carrier) : d (d x) = 0
  d_mul : ∀ {m : ℤ} {x : carrier} (y : carrier), x ∈ deg m →
    d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)

attribute [instance] DGAlgCat.ring DGAlgCat.algebra DGAlgCat.gradedAlgebra

namespace DGAlgCat

variable {R : Type u} [CommRing R]

/-- A morphism of dg algebras: an algebra map that preserves each degree and commutes with `d`. The
morphisms are those of the monoids in complexes of `R`-modules (`DGAlgCat.exists_equiv_monHom`).
With these morphisms the dg algebras are equivalent to the monoids in the complexes of `R`-modules
(`DGAlgCat.exists_equivalence_mon`).

See more: lurie-ha p.1220
Catalogue: ht-def-differential-graded-algebra-2. -/
@[ext] structure Hom (A B : DGAlgCat.{v} R) where
  /-- The underlying algebra map. -/
  toAlgHom : A.carrier →ₐ[R] B.carrier
  map_mem : ∀ {n : ℤ} {x : A.carrier}, x ∈ A.deg n → toAlgHom x ∈ B.deg n
  map_d : ∀ x, toAlgHom (A.d x) = B.d (toAlgHom x)

/-- The category `Alg^dg(R)` of dg algebras over `R`.
See more: Lurie, Higher Algebra, Definition 7.1.4.1.
Catalogue: ht-def-differential-graded-algebra-2. -/
instance : Category (DGAlgCat.{v} R) where
  Hom := Hom
  id A := ⟨AlgHom.id R A.carrier, id, fun _ => rfl⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, fun h => g.map_mem (f.map_mem h),
    fun x => by simp only [AlgHom.coe_comp, Function.comp_apply, f.map_d, g.map_d]⟩
  id_comp f := Hom.ext (AlgHom.comp_id _)
  comp_id f := Hom.ext (AlgHom.id_comp _)
  assoc f g h := Hom.ext (AlgHom.comp_assoc _ _ _)

/-- The underlying chain complex `⋯ → Aₙ₊₁ → Aₙ → ⋯` of `R`-modules.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
noncomputable def toChainComplex (A : DGAlgCat.{v} R) : ChainComplex (ModuleCat.{v} R) ℤ :=
  ChainComplex.of (fun n => ModuleCat.of R (A.deg n))
    (fun n => ModuleCat.ofHom (A.d.restrict fun x hx => by
      simpa only [add_sub_cancel_right] using A.d_mem hx))
    (fun n => by
      ext x
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero,
        ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_restrict_apply]
      exact A.d_d _)

/-- The chain map underlying a morphism of dg algebras.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-def-quasi-isomorphism-3. -/
noncomputable def Hom.toChainMap {A B : DGAlgCat.{v} R} (f : A ⟶ B) :
    A.toChainComplex ⟶ B.toChainComplex :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (f.toAlgHom.toLinearMap.restrict
    fun _ hx => f.map_mem hx)) (fun n => by
      ext x
      simp only [toChainComplex, ChainComplex.of_d, ModuleCat.hom_comp,
        ConcreteCategory.hom_ofHom]
      have hx := f.map_d x.1
      exact Subtype.ext hx.symm)

/-- A *quasi-isomorphism* of dg algebras: the underlying chain map is a quasi-isomorphism.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-def-quasi-isomorphism-3. -/
def IsQuasiIso {A B : DGAlgCat.{v} R} (f : A ⟶ B) : Prop :=
  QuasiIso (Hom.toChainMap f)

/-- The cycles of `A`: the span of the homogeneous cycles `Aₙ ∩ ker d`, a subalgebra.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
def cycles (A : DGAlgCat.{v} R) : Subalgebra R A.carrier :=
  Submodule.toSubalgebra (⨆ n, A.deg n ⊓ LinearMap.ker A.d)
    (Submodule.mem_iSup_of_mem 0 ⟨SetLike.GradedOne.one_mem, by
      simpa only [SetLike.mem_coe, LinearMap.mem_ker, mul_one, Int.negOnePow_zero, Units.val_one,
        one_mul, one_smul, left_eq_add] using A.d_mul (1 : A.carrier) SetLike.GradedOne.one_mem⟩)
    (fun x y hx hy => by
      refine (show (⨆ m, A.deg m ⊓ LinearMap.ker A.d) * (⨆ n, A.deg n ⊓ LinearMap.ker A.d) ≤
          ⨆ k, A.deg k ⊓ LinearMap.ker A.d from ?_) (Submodule.mul_mem_mul hx hy)
      rw [Submodule.iSup_mul]
      refine iSup_le fun m => ?_
      rw [Submodule.mul_iSup]
      refine iSup_le fun n => Submodule.mul_le.2 fun a ha b hb => ?_
      refine Submodule.mem_iSup_of_mem (m + n) ⟨SetLike.GradedMul.mul_mem ha.1 hb.1, ?_⟩
      show A.d (a * b) = 0
      rw [A.d_mul b ha.1, LinearMap.mem_ker.1 ha.2, LinearMap.mem_ker.1 hb.2]
      simp only [zero_mul, mul_zero, smul_zero, add_zero])

/-- The boundaries of `A`: the span of the `d(Aₙ)`.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
def boundaries (A : DGAlgCat.{v} R) : Submodule R A.carrier :=
  ⨆ n, (A.deg n).map A.d

/-- The boundaries, as a two-sided ideal of the cycles (by the Leibniz rule).
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
def homologyIdeal (A : DGAlgCat.{v} R) : TwoSidedIdeal A.cycles :=
  have hB : ∀ {m n : ℤ} {a z : A.carrier}, a ∈ A.deg m → z ∈ A.deg n → A.d z = 0 →
      A.d a * z ∈ A.boundaries ∧ z * A.d a ∈ A.boundaries := fun {m n a z} ha hz hdz => by
    have h₁ := A.d_mul z ha
    have h₂ := A.d_mul a hz
    simp only [hdz, mul_zero, smul_zero, add_zero, zero_mul, zero_add] at h₁ h₂
    refine ⟨h₁ ▸ Submodule.mem_iSup_of_mem (m + n) ⟨_, SetLike.GradedMul.mul_mem ha hz, rfl⟩, ?_⟩
    have : z * A.d a = (n.negOnePow : ℤ) • A.d (z * a) := by
      rw [h₂, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact this ▸ Submodule.smul_of_tower_mem _ _
      (Submodule.mem_iSup_of_mem (n + m) ⟨_, SetLike.GradedMul.mul_mem hz ha, rfl⟩)
  have hZ : (⨆ n, A.deg n ⊓ LinearMap.ker A.d) * A.boundaries ≤ A.boundaries ∧
      A.boundaries * (⨆ n, A.deg n ⊓ LinearMap.ker A.d) ≤ A.boundaries := by
    simp only [boundaries, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le,
      Submodule.mem_map]
    refine ⟨fun n m z hz _ ⟨a, ha, e⟩ => ?_, fun m n _ ⟨a, ha, e⟩ z hz => ?_⟩ <;> subst e
    exacts [(hB ha hz.1 hz.2).2, (hB ha hz.1 hz.2).1]
  TwoSidedIdeal.mk' {z | (z : A.carrier) ∈ A.boundaries}
    (by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, zero_mem])
    (fun {x y} hx hy => by
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      simpa only [AddMemClass.coe_add] using add_mem hx hy)
    (fun {x} hx => by
      rw [Set.mem_ofPred_eq] at hx ⊢
      simpa only [NegMemClass.coe_neg, neg_mem_iff] using neg_mem hx)
    (fun {x _} hy => hZ.1 (Submodule.mul_mem_mul x.2 hy))
    (fun {_ y} hx => hZ.2 (Submodule.mul_mem_mul hx y.2))

/-- The *homology algebra* `H_*(A)`: cycles modulo boundaries, with the induced product.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
abbrev homology (A : DGAlgCat.{v} R) : Type v :=
  A.homologyIdeal.ringCon.Quotient

/-- The grading of `H_*(A)`: `Hₙ(A)` is the image of the homogeneous cycles of degree `n`.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
def homologyDeg (A : DGAlgCat.{v} R) (n : ℤ) : Submodule R A.homology :=
  ((A.deg n).comap A.cycles.val.toLinearMap).map
    (RingCon.mkₐ R A.homologyIdeal.ringCon).toLinearMap

/-- The `R`-algebra map `H_*(f) : H_*(A) → H_*(B)` induced by a morphism of dg algebras: `f`
carries homogeneous cycles to homogeneous cycles and boundaries to boundaries.
See more: Lurie, Higher Algebra, Remark 7.1.4.4.
Catalogue: ht-con-homology-of-a-differential-graded-algebra. -/
noncomputable def homologyMap {A B : DGAlgCat.{v} R} (f : A ⟶ B) :
    A.homology →ₐ[R] B.homology :=
  have hZ : (⨆ n, A.deg n ⊓ LinearMap.ker A.d) ≤
      (⨆ n, B.deg n ⊓ LinearMap.ker B.d).comap f.toAlgHom.toLinearMap :=
    iSup_le fun n y hy => Submodule.mem_iSup_of_mem n ⟨f.map_mem hy.1, by
      show B.d (f.toAlgHom y) = 0
      rw [← f.map_d, LinearMap.mem_ker.1 hy.2, map_zero]⟩
  have hB : A.boundaries ≤ B.boundaries.comap f.toAlgHom.toLinearMap :=
    iSup_le fun n _ ⟨z, hz, e⟩ => by
      subst e
      exact Submodule.mem_iSup_of_mem n ⟨f.toAlgHom z, f.map_mem hz, (f.map_d z).symm⟩
  A.homologyIdeal.ringCon.liftₐ ((RingCon.mkₐ R B.homologyIdeal.ringCon).comp
    ((f.toAlgHom.comp A.cycles.val).codRestrict B.cycles fun x => hZ x.2))
    fun x y h => (RingCon.ker_apply _).2 ((RingCon.eq _).2 (by
      have h' : f.toAlgHom ((x : A.carrier) - y) ∈ B.boundaries := hB h
      rw [map_sub] at h'
      exact h'))

/-- A dg algebra is *graded commutative* if two homogeneous elements commute up to the Koszul
sign of the product of their degrees. Equivalently its monoid in complexes is commutative for the
symmetry with the sign rule of Koszul (`DGAlgCat.CochainMonoid.isGradedCommutative_iff`).

See more: lurie-ha p.1222
Catalogue: ht-def-commutative-differential-graded-algebra-2. -/
def IsGradedCommutative (A : DGAlgCat.{v} R) : Prop :=
  ∀ {m n : ℤ} {x y : A.carrier}, x ∈ A.deg m → y ∈ A.deg n →
    x * y = ((m * n).negOnePow : ℤ) • (y * x)

end DGAlgCat

/-- The category of commutative dg algebras over `R`: all dg algebras that are graded
commutative, with every map of dg algebras between them. It is equivalent to the category of
commutative monoids in the complexes of `R`-modules (`CommDGAlgCat.exists_equivalence_commMon`).

See more: lurie-ha p.1222
Catalogue: ht-def-commutative-differential-graded-algebra-2. -/
abbrev CommDGAlgCat (R : Type u) [CommRing R] : Type (max u (v + 1)) :=
  ObjectProperty.FullSubcategory fun A : DGAlgCat.{v} R => A.IsGradedCommutative

namespace SSet

/-- A vertex `x` is *compact projective* if `Map(x, -)` preserves small sifted colimits: for a
colimit cocone `c` of a small diagram indexed by a sifted `K` (a nonempty quasi-category with
final diagonal), with legs `q : Δ¹ × K ⟶ X`, the fibre inclusion over `{0} × K` of `x ↓ q` is a
weak equivalence.
See more: Lurie, Higher Algebra, §7.1.4, unnumbered (recalled before Proposition 7.1.4.12).
Catalogue: ht-def-compact-projective-object, ht-def-projectively-generated-category. -/
def IsCompactProjective {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    (K.Quasicategory ∧ Nonempty (K _⦋0⦌) ∧ IsFinal (lift (𝟙 K) (𝟙 K))) → IsColimitCocone c →
      IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x)
        (coconeHomotopy c)) (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))

/-- A presentable ∞-category is *projectively generated* if a small set of compact projective
objects generates it under small colimits: every class containing them and closed under
colimits of small diagrams contains every object.
See more: Lurie, Higher Algebra, §7.1.4, unnumbered (recalled before Proposition 7.1.4.12).
Catalogue: ht-def-projectively-generated-category. -/
def IsProjectivelyGenerated (X : SSet.{u}) : Prop :=
  IsPresentable.{w} X ∧ ∃ S : Set (X _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCompactProjective.{w} s) ∧
    ∀ P : X _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
        (∀ k : K _⦋0⦌, P (p.app _ k)) → IsColimitCocone c → P (coconeApex c)) → ∀ x, P x

end SSet
