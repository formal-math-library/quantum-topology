import Canon.RingTheory.Derivation.Bimodule
import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.TrivSqZeroExt.Basic
/-!
# André–Quillen cohomology

Algebra sections of square-zero extensions, cofibrant resolutions of simplicial commutative
algebras, André–Quillen cohomology and the cotangent complex.
-/

universe u v w

open CategoryTheory Opposite Simplicial HomotopicalAlgebra TensorProduct

namespace TrivSqZeroExt

variable (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- The `A`-algebra sections `s : B → B ⊕ M` of the projection `B ⊕ M → B` of the square-zero
extension (`M` a square-zero ideal); `b ↦ (s b).snd` are the `A`-derivations `B → M`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-derivation-square-zero-extension-description. -/
def AlgSection : Type (max v w) :=
  {s : B →ₐ[A] TrivSqZeroExt B M // (fstHom A B M).comp s = AlgHom.id A B}

end TrivSqZeroExt

namespace CommAlgCat

variable {A : Type u} [CommRing A]

open modelCategoryQuillen in
/-- A cofibrant resolution `A → Q• → B•` of a simplicial commutative `A`-algebra: the unit
`A → Q•` is a cofibration and `Q• → B•` a weak equivalence, in Quillen's model structure.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-andr-quillen-cohomology. -/
structure CofibrantResolution (B : SimplicialObject (CommAlgCat.{u} A)) where
  /-- The resolving simplicial commutative algebra `Q•`. -/
  P : SimplicialObject (CommAlgCat.{u} A)
  /-- The map `Q• → B•`. -/
  π : P ⟶ B
  /-- The unit `A → Q•`, out of the constant simplicial algebra `A`, is a cofibration. -/
  cofibration_unit : Cofibration (X := (SimplicialObject.const _).obj (CommAlgCat.of A A)) (Y := P)
    (NatTrans.mk (fun n => ofHom (Algebra.ofId A (P.obj n)))
      fun _ _ _ => hom_ext (Subsingleton.elim (α := A →ₐ[A] _) _ _))
  /-- `Q• → B•` is a weak equivalence. -/
  weakEquivalence_π : WeakEquivalence π

variable {B : Type u} [CommRing B] [Algebra A B] (M : Type u) [AddCommGroup M] [Module B M]
  [Module A M] [IsScalarTower A B M]

/-- `Der_A(Q, M)` for a `B`-module `M`, a `Q`-module along `π : Q → B`: the `A`-linear `d : Q → M`
with `d (a b) = π(a) d(b) + π(b) d(a)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-andr-quillen-cohomology. -/
def derivationsAlong {Q : Type u} [CommRing Q] [Algebra A Q] (π : Q →ₐ[A] B) :
    Submodule A (Q →ₗ[A] M) where
  carrier := {d | ∀ a b, d (a * b) = π a • d b + π b • d a}
  add_mem' {d e} hd he a b := by
    simp only [LinearMap.add_apply, hd a b, he a b, smul_add]
    abel
  zero_mem' a b := by simp only [LinearMap.zero_apply, smul_zero, add_zero]
  smul_mem' c d hd a b := by simp only [LinearMap.smul_apply, hd a b, smul_add, smul_comm c]

/-- The cosimplicial `A`-module `[n] ↦ Der_A(Qₙ, M)` of `π : Q• → B`, by precomposition.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-andr-quillen-cohomology. -/
def derivationsCosimplicial (P : SimplicialObject (CommAlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (CommAlgCat.of A B)) :
    CosimplicialObject (ModuleCat.{u} A) where
  obj n := ModuleCat.of A (derivationsAlong (B := B) M (π.app (op n)).hom)
  map {n m} f := ModuleCat.ofHom <| (LinearMap.lcomp A M (P.map f.op).hom.toLinearMap).restrict
    fun d hd a b => by
      have hπ : P.map f.op ≫ π.app (op n) = π.app (op m) :=
        (π.naturality f.op).trans (Category.comp_id _)
      simp only [LinearMap.lcomp_apply, AlgHom.toLinearMap_apply, map_mul, hd _ _, ← hπ]
      rfl
  map_id n := by
    ext d q
    simp only [Functor.const_obj_obj, op_id, CategoryTheory.Functor.map_id, hom_id,
      AlgHom.toLinearMap_id, ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply,
      LinearMap.lcomp_apply, LinearMap.id_coe, id_eq, ModuleCat.hom_id]
  map_comp f g := by
    ext d q
    simp only [Functor.const_obj_obj, op_comp, Functor.map_comp, hom_comp,
      AlgHom.comp_toLinearMap, ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply,
      LinearMap.lcomp_apply, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
      ModuleCat.hom_comp]
    rfl

/-- André–Quillen cohomology `H^s_A(B, M) = H^s(Der_A(Q•, M))` for a cofibrant resolution
`Q• → B` of the commutative `A`-algebra `B` (alternating coface complex).
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-andr-quillen-cohomology. -/
noncomputable def andreQuillenCohomology
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (CommAlgCat.of A B))) (s : ℕ) :
    ModuleCat.{u} A :=
  ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (derivationsCosimplicial M Q.P Q.π)).homology s

variable {Q Q' : Type u} [CommRing Q] [Algebra A Q] [CommRing Q'] [Algebra A Q']

/-- The relations presenting `B ⊗_Q Ω_{Q/A}` on the free `B`-module `Q →₀ B` on symbols `dq`:
`dq + dq' - d(q + q')`, `π(q) dq' + π(q') dq - d(q q')` and `d(a)`, `a ∈ A`, for `π : Q → B`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-cotangent-complex-3. -/
noncomputable def cotangentRel (π : Q →ₐ[A] B) : Submodule B (Q →₀ B) :=
  Submodule.span B
    (((Set.range fun x : Q × Q =>
        Finsupp.single x.1 1 + Finsupp.single x.2 1 - Finsupp.single (x.1 + x.2) (1 : B)) ∪
      Set.range fun x : Q × Q =>
        Finsupp.single x.2 (π x.1) + Finsupp.single x.1 (π x.2) - Finsupp.single (x.1 * x.2) 1) ∪
      Set.range fun a : A => Finsupp.single (algebraMap A Q a) 1)

/-- The `B`-module `B ⊗_Q Ω_{Q/A}` of `π : Q → B`, presented by `cotangentRel`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-cotangent-complex-3. -/
noncomputable def cotangentModule (π : Q →ₐ[A] B) : ModuleCat.{u} B :=
  ModuleCat.of B ((Q →₀ B) ⧸ cotangentRel π)

/-- The map `B ⊗_Q Ω_{Q/A} → B ⊗_{Q'} Ω_{Q'/A}`, `dq ↦ d(g q)`, of `g : Q → Q'` over `B`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-cotangent-complex-3. -/
noncomputable def cotangentMap {π : Q →ₐ[A] B} {π' : Q' →ₐ[A] B} (g : Q →ₐ[A] Q')
    (h : π'.comp g = π) : cotangentModule π ⟶ cotangentModule π' :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (Finsupp.lmapDomain B B g) <| Submodule.span_le.2 <| by
    rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨a, rfl⟩) <;>
      refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    · refine Or.inl (Or.inl ⟨(g x.1, g x.2), ?_⟩)
      simp only [map_sub, map_add]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_add]
    · refine Or.inl (Or.inr ⟨(g x.1, g x.2), ?_⟩)
      subst h
      simp only [map_sub, map_add, AlgHom.comp_apply]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_mul]
    · exact Or.inr ⟨a, by simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        AlgHom.commutes]⟩

/-- The cotangent complex `L_{B/A}`, `[n] ↦ B ⊗_{Qₙ} Ω_{Qₙ/A}`, of a commutative `A`-algebra `B`
for a cofibrant resolution `Q• → B` (Rezk's `L_{B/A}`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.1, unnumbered.
Catalogue: ht-def-cotangent-complex-3. -/
noncomputable def cotangentComplex
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (CommAlgCat.of A B))) :
    SimplicialObject (ModuleCat.{u} B) where
  obj n := cotangentModule (B := B) (Q.π.app n).hom
  map {n m} f := cotangentMap (Q.P.map f).hom (congrArg Hom.hom
    (show Q.P.map f ≫ Q.π.app m = Q.π.app n from (Q.π.naturality f).trans (Category.comp_id _)))
  map_id n := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring <| by
      change Submodule.Quotient.mk (Finsupp.mapDomain (Q.P.map (𝟙 n)).hom (Finsupp.single q 1)) =
        Submodule.Quotient.mk (Finsupp.single q 1)
      rw [Finsupp.mapDomain_single, Q.P.map_id, hom_id, AlgHom.id_apply]
  map_comp f g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring <| by
      change Submodule.Quotient.mk (Finsupp.mapDomain (Q.P.map (f ≫ g)).hom (Finsupp.single q 1)) =
        Submodule.Quotient.mk (Finsupp.mapDomain (Q.P.map g).hom
          (Finsupp.mapDomain (Q.P.map f).hom (Finsupp.single q 1)))
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Q.P.map_comp, hom_comp, AlgHom.comp_apply]

end CommAlgCat

namespace Algebra.TensorProduct

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The multiplication `Bᵉ = B ⊗[A] Bᵐᵒᵖ → B`, `b ⊗ cᵒᵖ ↦ b c`, of a commutative `A`-algebra.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.2, unnumbered.
Catalogue: ht-def-the-simplicial-b-module-b-a. -/
noncomputable def envMul : B ⊗[A] Bᵐᵒᵖ →+* B :=
  (Algebra.TensorProduct.lift (AlgHom.id A B) (AlgEquiv.toOpposite A B).symm.toAlgHom
    fun _ _ => Commute.all _ _).toRingHom

end Algebra.TensorProduct

namespace AlgCat

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The simplicial `B`-module `Λ_{B/A} = D_{B/A} ⊗_{Bᵉ} B` of a commutative `A`-algebra `B`, for a
cofibrant resolution `P• → B` of `B` as an associative `A`-algebra.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20.2, unnumbered.
Catalogue: ht-def-the-simplicial-b-module-b-a. -/
noncomputable def derivedDifferentialsSymm
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A B))) :
    SimplicialObject (ModuleCat.{u} B) :=
  ((SimplicialObject.whiskering _ _).obj (ModuleCat.extendScalars
    (Algebra.TensorProduct.envMul A B))).obj
    (differentialsSimplicial Q.P Q.π)

end AlgCat
