import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Canon.NumberTheory.GaloisRepresentation.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.FieldTheory.IsSepClosed

open CategoryTheory MonObj Opposite
open scoped TensorProduct

noncomputable section

namespace AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The `ℤ_ℓ`-linear map `T_ℓf : T_ℓM → T_ℓN`, `(aₙ) ↦ (f(aₙ))`, of a homomorphism `f : M → N`.
Original citation: Milne (2008), Abelian Varieties, p. 45.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (10.2), (10.5);
Stein, Algebraic Number Theory, a Computational Approach, Definition 10.2.1.
Catalogue: nt-con-functoriality-of-the-tate-module. -/
def tateModuleLinearMap (f : M →+ N) (ℓ : ℕ) [Fact ℓ.Prime] :
    tateModule M (ℓ : ℤ) →ₗ[ℤ_[ℓ]] tateModule N (ℓ : ℤ) where
  toFun x := ⟨fun n => f (x.1 n), fun n => by rw [← map_zsmul, x.2.1 n, map_zero],
    fun n => (map_zsmul _ _ _).symm.trans (congrArg _ (x.2.2 n))⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => map_nsmul _ _ _

end AddCommGroup

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace GroupScheme

/-- The group `A(K)` of `K`-points of a commutative group scheme `A` over `k`, for a field `K`
over `k`: the `k`-morphisms `Spec K ⟶ A`, with the group law of `A` (written additively).
Original citation: Milne (2008), Abelian Varieties, Remark 7.3.
See more: Stacks Project, Tag 022R.
Catalogue: nt-def-n-torsion-subgroup-of-an-abelian-variety. -/
def Points (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] (K : Type u) [Field K]
    [Algebra k K] : Type u :=
  Additive ((algSpec (.of k)).obj (op (CommAlgCat.of k K)) ⟶ A)

/-- The group law on `A(K)`, from the group object `A`.
Original citation: Milne (2008), Abelian Varieties, Remark 7.3.
See more: Stacks Project, Tag 022R.
Catalogue: nt-def-n-torsion-subgroup-of-an-abelian-variety. -/
instance (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] (K : Type u) [Field K]
    [Algebra k K] : AddCommGroup (Points A K) :=
  inferInstanceAs (AddCommGroup (Additive _))

variable (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]

/-- The `n`-torsion subgroup `A_n(K) = Ker(n : A(K) → A(K))` of the `K`-points of `A` (the usual setting:
`K = k` separably closed, `n` prime to `char k`); `A_0(K) = A(K)`.
Original citation: Milne (2008), Abelian Varieties, Remark 7.3.
See more: Stacks Project, Tag 022R.
Catalogue: nt-def-n-torsion-subgroup-of-an-abelian-variety. -/
def torsionPoints (n : ℕ) (K : Type u) [Field K] [Algebra k K] : AddSubgroup (Points A K) :=
  AddSubgroup.torsionBy (Points A K) n

/-- The `ℓ`-adic Tate module `T_ℓA = lim_n A_{ℓⁿ}(k^sep)`, the Tate module of the abelian group
`A(k^sep)` (sequences `(aₙ)` with `ℓⁿaₙ = 0` and `ℓa_{n+1} = aₙ`), a `ℤ_ℓ`-module.
Original citation: Milne (2008), Abelian Varieties, p. 45.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (10.2), (10.5);
Stein, Algebraic Number Theory, a Computational Approach, Definition 10.2.1.
See more: tate-bsd-bourbaki, p. 435, prose (diagram caption).
Catalogue: nt-def-tate-module-5. -/
abbrev tateModule (ℓ : ℕ) : Type u :=
  AddCommGroup.tateModule (Points A (SeparableClosure k)) (ℓ : ℤ)

/-- The rational Tate module `V_ℓA = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓA`, a `ℚ_ℓ`-vector space.
Original citation: Milne (2008), Abelian Varieties, p. 46.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (10.3); Genestier,
Ngô, Lectures on Shimura varieties, Definition 3.1.1.
See more: brinon-conrad-cmi, p. 84, prose (§7).
Catalogue: nt-def-rational-tate-module. -/
abbrev rationalTateModule (ℓ : ℕ) [Fact ℓ.Prime] : Type u :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] tateModule A ℓ

/-- The `ℓ`-primary component `A(ℓ^∞) = ⋃ₙ A_{ℓⁿ}(k^sep)` of `A(k^sep)`, the direct limit of the
`ℓⁿ`-torsion subgroups under the inclusions `A_{ℓⁿ} ⊆ A_{ℓⁿ⁺¹}`.
Original citation: Milne (2008), Abelian Varieties.
See more: Arias-de-Reyna, Gajda, Petersen, Big monodromy theorem for abelian varieties over finitely
generated fields, arXiv:1201.2335, §1; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-divisible-group-of-an-abelian-variety. -/
def primaryComponent (ℓ : ℕ) : AddSubgroup (Points A (SeparableClosure k)) :=
  AddCommGroup.primaryComponent (Points A (SeparableClosure k)) ℓ

variable {A} {B : Over (Spec (.of k))} [GrpObj B] [IsCommMonObj B]

/-- The map `α : A(K) → B(K)`, `a ↦ α ∘ a`, of a homomorphism `α : A ⟶ B`; it maps `A_n(K)` to
`B_n(K)`.
Original citation: Milne (2008), Abelian Varieties, p. 45.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (10.2), (10.5);
Stein, Algebraic Number Theory, a Computational Approach, Definition 10.2.1.
Catalogue: nt-con-functoriality-of-the-tate-module. -/
def pointsMap (α : A ⟶ B) [IsMonHom α] (K : Type u) [Field K] [Algebra k K] :
    Points A K →+ Points B K where
  toFun x := (x : (algSpec (.of k)).obj (op (CommAlgCat.of k K)) ⟶ A) ≫ α
  map_zero' := MonObj.one_comp α
  map_add' x y := MonObj.mul_comp x y α

variable (A)

/-- The action of `Aut_k(K)` on `A(K)`, `σ • x = Spec(σ) ≫ x`; for `K = k^sep` it is the action of
`Gal(k^sep/k)` on `A(k^sep)`. It is additive, as `Spec(σ) ≫ -` preserves the group law of `A`.
See more: brinon-conrad-cmi, p. 84, prose (§7).
Catalogue: nt-def-rational-tate-module. -/
instance (K : Type u) [Field K] [Algebra k K] : DistribMulAction (K ≃ₐ[k] K) (Points A K) where
  smul σ x := (algSpec (.of k)).map (CommAlgCat.ofHom (σ : K →ₐ[k] K)).op ≫
    (x : (algSpec (.of k)).obj (op (CommAlgCat.of k K)) ⟶ A)
  one_smul x := by
    revert x
    change ∀ x : (algSpec (.of k)).obj (op (CommAlgCat.of k K)) ⟶ A,
      (algSpec (.of k)).map (𝟙 _) ≫ x = x
    intro x
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  mul_smul σ τ x := by
    revert x
    change ∀ x : (algSpec (.of k)).obj (op (CommAlgCat.of k K)) ⟶ A,
      (algSpec (.of k)).map ((CommAlgCat.ofHom (τ : K →ₐ[k] K) ≫
        CommAlgCat.ofHom (σ : K →ₐ[k] K)).op) ≫ x = (algSpec (.of k)).map
        (CommAlgCat.ofHom (σ : K →ₐ[k] K)).op ≫ (algSpec (.of k)).map
        (CommAlgCat.ofHom (τ : K →ₐ[k] K)).op ≫ x
    intro x
    rw [op_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  smul_zero _ := MonObj.comp_one _
  smul_add _ x y := MonObj.comp_mul _ x y

/-- The `ℤ_ℓ`-linear representation of `Gal(k^sep/k)` on `T_ℓA = T_ℓ(A(k^sep))`,
`σ(aₙ) = (σaₙ)`: the map `T_ℓσ` of the additive action of `σ` on `A(k^sep)`. The carrier is
written out; it is `tateModule A ℓ` by definition.
See more: brinon-conrad-cmi, p. 84, prose (§7).
Catalogue: nt-def-rational-tate-module. -/
def tateModuleGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℤ_[ℓ] (SeparableClosure k ≃ₐ[k] SeparableClosure k)
      (AddCommGroup.tateModule (Points A (SeparableClosure k)) (ℓ : ℤ)) where
  toFun σ := AddCommGroup.tateModuleLinearMap (DistribSMul.toAddMonoidHom _ σ) ℓ
  map_one' := LinearMap.ext fun x => Subtype.ext <| funext fun n => one_smul _ (x.1 n)
  map_mul' σ τ := LinearMap.ext fun x => Subtype.ext <| funext fun n => mul_smul σ τ (x.1 n)

/-- The `ℓ`-adic representation of `Gal(k^sep/k)` on `V_ℓA = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓA`, the base change
`q ⊗ t ↦ q ⊗ σt` of the representation on `T_ℓA`. The carrier is written out; it is
`rationalTateModule A ℓ` by definition.
See more: brinon-conrad-cmi, p. 84, prose (§7).
Catalogue: nt-def-rational-tate-module. -/
def rationalTateModuleGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] (SeparableClosure k ≃ₐ[k] SeparableClosure k)
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] AddCommGroup.tateModule (Points A (SeparableClosure k)) (ℓ : ℤ)) where
  toFun σ := (tateModuleGaloisRep A ℓ σ).baseChange ℚ_[ℓ]
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' σ τ := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

end GroupScheme

open GroupScheme in
variable (k) in
/-- The functor `T_ℓ` from abelian varieties over `k` to `ℤ_ℓ`-modules: `A ↦ T_ℓA`, and a
homomorphism `α : A → B` goes to `T_ℓα : (a₁, a₂, …) ↦ (α(a₁), α(a₂), …)` on `k^sep`-points.
Original citation: Milne (2008), Abelian Varieties, p. 45.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (10.2), (10.5);
Stein, Algebraic Number Theory, a Computational Approach, Definition 10.2.1.
Catalogue: nt-con-functoriality-of-the-tate-module. -/
def AbelianVarietyCat.tateModuleFunctor (ℓ : ℕ) [Fact ℓ.Prime] :
    AbelianVarietyCat k ⥤ ModuleCat.{u} ℤ_[ℓ] where
  obj A := ModuleCat.of ℤ_[ℓ] (tateModule A.obj.X ℓ)
  map f := ModuleCat.ofHom
    (AddCommGroup.tateModuleLinearMap (pointsMap f.hom.hom.hom.hom _) ℓ)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| funext fun n =>
    Category.comp_id (x.1 n : _ ⟶ _)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| funext fun n =>
    (Category.assoc (x.1 n : _ ⟶ _) f.hom.hom.hom.hom g.hom.hom.hom.hom).symm

end AlgebraicGeometry
