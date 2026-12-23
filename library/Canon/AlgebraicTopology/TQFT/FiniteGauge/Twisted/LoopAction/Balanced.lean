import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.SumTwo
import Mathlib.Topology.Subpath

noncomputable section

namespace HomotopyGaugeTheory

open Representation TensorProduct

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

/-- The fundamental group of a product is the product of the fundamental groups: a loop class of
`X × Y` at `p` goes to its two projections, and a pair of loop classes to the class of the product
loop.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def fundamentalGroupProdEquiv (p : X × Y) :
    FundamentalGroup (X × Y) p ≃* FundamentalGroup X p.1 × FundamentalGroup Y p.2 where
  toFun g :=
    (FundamentalGroup.map ContinuousMap.fst p g, FundamentalGroup.map ContinuousMap.snd p g)
  invFun q := FundamentalGroup.fromPath
    (Path.Homotopic.prod (FundamentalGroup.toPath q.1) (FundamentalGroup.toPath q.2))
  left_inv g := Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath g)
  right_inv q := Prod.ext (Path.Homotopic.projLeft_prod (FundamentalGroup.toPath q.1) _)
    (Path.Homotopic.projRight_prod _ (FundamentalGroup.toPath q.2))
  map_mul' a b := Prod.ext (map_mul _ a b) (map_mul _ a b)

/-- The first component of `hofibApexMap`: a loop `δ` of the apex at `x` goes to the class of the
first coordinate of `γ⁻¹ · (c ∘ δ) · γ`, a loop of `X` at `p.1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def apexLeft (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    FundamentalGroup C x →* FundamentalGroup X p.1 :=
  (MonoidHom.fst _ _).comp ((fundamentalGroupProdEquiv p).toMonoidHom.comp (hofibApexMap c p x γ))

/-- The second component of `hofibApexMap`: a loop `δ` of the apex at `x` goes to the class of the
second coordinate of `γ⁻¹ · (c ∘ δ) · γ`, a loop of `Y` at `p.2`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def apexRight (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    FundamentalGroup C x →* FundamentalGroup Y p.2 :=
  (MonoidHom.snd _ _).comp ((fundamentalGroupProdEquiv p).toMonoidHom.comp (hofibApexMap c p x γ))

/-- The two components of `hofibApexMap` are `apexLeft` and `apexRight`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem fundamentalGroupProdEquiv_hofibApexMap (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (k : FundamentalGroup C x) :
    fundamentalGroupProdEquiv p (hofibApexMap c p x γ k) =
      (apexLeft c p x γ k, apexRight c p x γ k) :=
  rfl

section Balanced

variable (K : Type*) [CommRing K]

/-- The relations of the tensor product over `R_1(C) = K[π₁(C, x)]`: the `K`-span of all
`(a · r) ⊗ b − a ⊗ (r · b)` in `K[π₁ X] ⊗_K K[π₁ Y]`, where `r` acts on `K[π₁ X]` on the right
through `apexLeft` and on `K[π₁ Y]` on the left through `apexRight`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedRel (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    Submodule K (MonoidAlgebra K (FundamentalGroup X p.1) ⊗[K]
      MonoidAlgebra K (FundamentalGroup Y p.2)) :=
  Submodule.span K {v | ∃ (a : MonoidAlgebra K (FundamentalGroup X p.1))
    (r : MonoidAlgebra K (FundamentalGroup C x)) (b : MonoidAlgebra K (FundamentalGroup Y p.2)),
    v = (a * MonoidAlgebra.mapDomainAlgHom K K (apexLeft c p x γ) r) ⊗ₜ[K] b -
      a ⊗ₜ[K] (MonoidAlgebra.mapDomainAlgHom K K (apexRight c p x γ) r * b)}

/-- The balanced tensor product `R_1(X) ⊗_{R_1(C)} R_1(Y) = K[π₁ X] ⊗_{K[π₁ C]} K[π₁ Y]` of the
printed presentation at `n = 2` (connected spaces, read at the point `p` and the point
`(γ, x, *)` of the fibre): the quotient of `K[π₁ X] ⊗_K K[π₁ Y]` by `balancedRel`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev BalancedTensor (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) : Type _ :=
  (MonoidAlgebra K (FundamentalGroup X p.1) ⊗[K] MonoidAlgebra K (FundamentalGroup Y p.2)) ⧸
    balancedRel K c p x γ

/-- The class `a ⊗ b` in the balanced tensor product, bilinear in `a` and `b`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedMk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    MonoidAlgebra K (FundamentalGroup X p.1) →ₗ[K] MonoidAlgebra K (FundamentalGroup Y p.2) →ₗ[K]
      BalancedTensor K c p x γ :=
  (TensorProduct.mk K _ _).compr₂ (balancedRel K c p x γ).mkQ

/-- In the balanced tensor product, `(a · r) ⊗ b = a ⊗ (r · b)` for `r ∈ K[π₁ C]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedMk_balanced (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) (r : MonoidAlgebra K (FundamentalGroup C x))
    (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedMk K c p x γ (a * MonoidAlgebra.mapDomainAlgHom K K (apexLeft c p x γ) r) b =
      balancedMk K c p x γ a (MonoidAlgebra.mapDomainAlgHom K K (apexRight c p x γ) r * b) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, r, b, rfl⟩)

/-- The map of the tensor product `K[π₁ X] ⊗_K K[π₁ Y]` to the induced module `sumTwoInduced`:
`a ⊗ b` (loop classes) goes to the class of `(a⁻¹, b) ⊗ 1`, read in `π₁(X × Y, p)` through
`fundamentalGroupProdEquiv`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def tensorToSumTwo (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    MonoidAlgebra K (FundamentalGroup X p.1) ⊗[K] MonoidAlgebra K (FundamentalGroup Y p.2) →ₗ[K]
      IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) :=
  TensorProduct.lift
    ((Finsupp.lsum K fun a => LinearMap.smulRight LinearMap.id
      ((Finsupp.lsum K fun b => IndV.mk (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)
        ((fundamentalGroupProdEquiv p).symm (a⁻¹, b))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)

/-- `tensorToSumTwo` on basis elements.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tensorToSumTwo_single (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : FundamentalGroup X p.1) (b : FundamentalGroup Y p.2) :
    tensorToSumTwo K c p x γ (MonoidAlgebra.single a 1 ⊗ₜ MonoidAlgebra.single b 1) =
      IndV.mk _ _ ((fundamentalGroupProdEquiv p).symm (a⁻¹, b)) 1 := by
  simp [tensorToSumTwo]

/-- The image of a basis element under `MonoidAlgebra.mapDomainAlgHom`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem mapDomainAlgHom_single_one {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    MonoidAlgebra.mapDomainAlgHom K K f (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single (f g) 1 := by
  simp

/-- The balancing on group elements: `((a · hX k)⁻¹, b)` is `φ(k⁻¹) · (a⁻¹, hY k · b)` in
`π₁(X × Y, p)`, `φ` the apex map and `hX`, `hY` its components.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem fundamentalGroupProdEquiv_symm_apex (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (k : FundamentalGroup C x) (a : FundamentalGroup X p.1)
    (b : FundamentalGroup Y p.2) :
    (fundamentalGroupProdEquiv p).symm ((a * apexLeft c p x γ k)⁻¹, b) =
      hofibApexMap c p x γ k⁻¹ *
        (fundamentalGroupProdEquiv p).symm (a⁻¹, apexRight c p x γ k * b) := by
  apply (fundamentalGroupProdEquiv p).injective
  rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    fundamentalGroupProdEquiv_hofibApexMap, Prod.mk_mul_mk, map_inv, map_inv, mul_inv_rev,
    inv_mul_cancel_left]

/-- `tensorToSumTwo` respects the relations of the tensor product over `K[π₁ C]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tensorToSumTwo_balanced (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) (r : MonoidAlgebra K (FundamentalGroup C x))
    (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    tensorToSumTwo K c p x γ
        ((a * MonoidAlgebra.mapDomainAlgHom K K (apexLeft c p x γ) r) ⊗ₜ b) =
      tensorToSumTwo K c p x γ
        (a ⊗ₜ (MonoidAlgebra.mapDomainAlgHom K K (apexRight c p x γ) r * b)) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction r using MonoidAlgebra.induction_on with
    | of k =>
      induction b using MonoidAlgebra.induction_on with
      | of h =>
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
          mapDomainAlgHom_single_one, mapDomainAlgHom_single_one, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, mul_one, tensorToSumTwo_single, tensorToSumTwo_single,
          fundamentalGroupProdEquiv_symm_apex]
        exact sumTwo_mk_apex_mul K c p x γ k⁻¹ _
      | add b b' hb hb' =>
        simp only [mul_add, tmul_add, map_add]
        rw [hb, hb']
      | smul s b hb =>
        simp only [mul_smul_comm, tmul_smul, map_smul]
        rw [hb]
    | add r r' hr hr' =>
      simp only [map_add, mul_add, add_mul, add_tmul, tmul_add]
      rw [hr, hr']
    | smul s r hr =>
      simp only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_tmul', tmul_smul]
      rw [hr]
  | add a a' ha ha' =>
    simp only [add_mul, add_tmul, map_add]
    rw [ha, ha']
  | smul s a ha =>
    simp only [smul_mul_assoc, ← smul_tmul', map_smul]
    rw [ha]

/-- The map of the balanced tensor product to the induced module `sumTwoInduced`: the class of
`a ⊗ b` (loop classes) goes to the class of `(a⁻¹, b) ⊗ 1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedToSumTwo (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    BalancedTensor K c p x γ →ₗ[K]
      IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) :=
  (balancedRel K c p x γ).liftQ (tensorToSumTwo K c p x γ) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, r, b, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (tensorToSumTwo_balanced K c p x γ a r b))

/-- `balancedToSumTwo` on a class `a ⊗ b` is `tensorToSumTwo` of `a ⊗ b`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedToSumTwo_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedToSumTwo K c p x γ (balancedMk K c p x γ a b) = tensorToSumTwo K c p x γ (a ⊗ₜ b) :=
  rfl

/-- In the balanced tensor product, the basis class of `φ(k) · g` equals that of `g`, read through
`fundamentalGroupProdEquiv` as `a⁻¹ ⊗ b` for `g = (a, b)` (`φ` the apex map).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedMk_apex_mul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (k : FundamentalGroup C x) (g : FundamentalGroup (X × Y) p) :
    balancedMk K c p x γ
        (MonoidAlgebra.single (fundamentalGroupProdEquiv p (hofibApexMap c p x γ k * g)).1⁻¹ 1)
        (MonoidAlgebra.single (fundamentalGroupProdEquiv p (hofibApexMap c p x γ k * g)).2 1) =
      balancedMk K c p x γ (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).1⁻¹ 1)
        (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).2 1) := by
  have e := balancedMk_balanced K c p x γ
    (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).1⁻¹ 1) (MonoidAlgebra.single k⁻¹ 1)
    (MonoidAlgebra.single (apexRight c p x γ k * (fundamentalGroupProdEquiv p g).2) 1)
  rw [mapDomainAlgHom_single_one, mapDomainAlgHom_single_one, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one, map_inv, map_inv, inv_mul_cancel_left] at e
  rw [map_mul, fundamentalGroupProdEquiv_hofibApexMap, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
  exact e

/-- The map of the induced module `sumTwoInduced` to the balanced tensor product: the class of
`g ⊗ 1` goes to the class of `a⁻¹ ⊗ b`, where `g = (a, b)` through `fundamentalGroupProdEquiv`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoToBalanced (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) →ₗ[K]
      BalancedTensor K c p x γ :=
  Coinvariants.lift _
    ((Finsupp.lsum K fun g => LinearMap.toSpanSingleton K _
        (balancedMk K c p x γ (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).1⁻¹ 1)
          (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).2 1))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap ∘ₗ (TensorProduct.rid K _).toLinearMap)
    (fun k => by
      ext g
      simp only [LinearMap.coe_comp, Function.comp_apply]
      simp
      exact balancedMk_apex_mul K c p x γ k g)

/-- `sumTwoToBalanced` on the class of `g ⊗ 1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoToBalanced_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (g : FundamentalGroup (X × Y) p) :
    sumTwoToBalanced K c p x γ (IndV.mk _ _ g 1) =
      balancedMk K c p x γ (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).1⁻¹ 1)
        (MonoidAlgebra.single (fundamentalGroupProdEquiv p g).2 1) := by
  simp [sumTwoToBalanced]

/-- The balanced tensor product `K[π₁ X] ⊗_{K[π₁ C]} K[π₁ Y]`, written as a quotient of
`K[π₁ X] ⊗_K K[π₁ Y]`, is `K`-linearly isomorphic to the induced module `sumTwoInduced`: the class
of `a ⊗ b` goes to the class of `(a⁻¹, b) ⊗ 1`. No connectivity of the apex is needed here.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedEquiv (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    BalancedTensor K c p x γ ≃ₗ[K]
      IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) :=
  LinearEquiv.ofLinearMap (balancedToSumTwo K c p x γ) (sumTwoToBalanced K c p x γ)
    (IndV.hom_ext _ _ fun g => LinearMap.ext_ring (by
      change balancedToSumTwo K c p x γ (sumTwoToBalanced K c p x γ (IndV.mk _ _ g 1)) =
        IndV.mk _ _ g 1
      rw [sumTwoToBalanced_mk, balancedToSumTwo_mk, tensorToSumTwo_single, inv_inv, Prod.mk.eta,
        MulEquiv.symm_apply_apply]))
    (Submodule.linearMap_qext _ (TensorProduct.ext (MonoidAlgebra.lhom_ext' fun a =>
      LinearMap.ext_ring (MonoidAlgebra.lhom_ext' fun b => LinearMap.ext_ring (by
        change sumTwoToBalanced K c p x γ (balancedToSumTwo K c p x γ
            (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1))) =
          balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)
        rw [balancedToSumTwo_mk, tensorToSumTwo_single, sumTwoToBalanced_mk,
          MulEquiv.apply_symm_apply, inv_inv])))))

/-- `balancedEquiv` on the class of `a ⊗ b` (loop classes).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedEquiv_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : FundamentalGroup X p.1) (b : FundamentalGroup Y p.2) :
    balancedEquiv K c p x γ
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)) =
      IndV.mk _ _ ((fundamentalGroupProdEquiv p).symm (a⁻¹, b)) 1 :=
  tensorToSumTwo_single K c p x γ a b

/-- The printed presentation at `n = 2` with the tensor product taken literally: for a
path-connected apex, `R_1(X) ⊗_{R_1(C)} R_1(Y) = R_0(F)`, the balanced product
`K[π₁ X] ⊗_{K[π₁ C]} K[π₁ Y]` being `K`-linearly isomorphic to the free module `K[π₀ F]` on the
path components of the homotopy fibre; the class of `a ⊗ b` (loop classes) goes to the component
`(a, b⁻¹) · (γ, x, *)` (`balancedComponentsEquiv_mk`).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedComponentsEquiv [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) :
    BalancedTensor K c p x γ ≃ₗ[K] MonoidAlgebra K (ZerothHomotopy (hofib c p)) :=
  (balancedEquiv K c p x γ).trans (sumTwoEquiv K c p x γ)

/-- `balancedComponentsEquiv` sends the class of `a ⊗ b` to the basis element of the component
`(a, b⁻¹) · (γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_mk [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (a : FundamentalGroup X p.1) (b : FundamentalGroup Y p.2) :
    balancedComponentsEquiv K c p x γ
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)) =
      MonoidAlgebra.single ((hofibComponentAction c p).smul
        ((fundamentalGroupProdEquiv p).symm (a, b⁻¹)) ⟦hofibMk c p x γ⟧) 1 := by
  change sumTwoEquiv K c p x γ (balancedEquiv K c p x γ
    (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1))) = _
  rw [balancedEquiv_mk]
  change sumTwoToComponents K c p x γ _ = _
  rw [sumTwoToComponents_mk, ← map_inv, Prod.inv_mk, inv_inv]

/-- The loop `(ℓ, 1)` of `X × Y` has the projections `ℓ` and `1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem fundamentalGroupProdEquiv_inl (p : X × Y) (g : FundamentalGroup X p.1) :
    fundamentalGroupProdEquiv p
        (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1 g) =
      (g, 1) := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hg
  rfl

/-- The loop `(1, m)` of `X × Y` has the projections `1` and `m`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem fundamentalGroupProdEquiv_inr (p : X × Y) (m : FundamentalGroup Y p.2) :
    fundamentalGroupProdEquiv p
        (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2 m) =
      (1, m) := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath m)
  have hm : m = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hm
  rfl

/-- The left action of `R_1(X) = K[π₁ X]` on the balanced tensor product: `a' · (a ⊗ b) = a'a ⊗ b`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedLeft (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a' : MonoidAlgebra K (FundamentalGroup X p.1)) :
    BalancedTensor K c p x γ →ₗ[K] BalancedTensor K c p x γ :=
  (balancedRel K c p x γ).mapQ (balancedRel K c p x γ)
    (TensorProduct.map (LinearMap.mulLeft K a') LinearMap.id) (by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, r, b, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨a' * a, r, b, ?_⟩
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        mul_assoc])

/-- The right action of `R_1(Y) = K[π₁ Y]` on the balanced tensor product:
`(a ⊗ b) · b' = a ⊗ bb'`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedRight (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (b' : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    BalancedTensor K c p x γ →ₗ[K] BalancedTensor K c p x γ :=
  (balancedRel K c p x γ).mapQ (balancedRel K c p x γ)
    (TensorProduct.map LinearMap.id (LinearMap.mulRight K b')) (by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, r, b, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨a, r, b * b', ?_⟩
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply,
        mul_assoc])

/-- `balancedLeft` on a class: `a' · (a ⊗ b) = a'a ⊗ b`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a' a : MonoidAlgebra K (FundamentalGroup X p.1))
    (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedLeft K c p x γ a' (balancedMk K c p x γ a b) = balancedMk K c p x γ (a' * a) b :=
  rfl

/-- `balancedRight` on a class: `(a ⊗ b) · b' = a ⊗ bb'`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRight_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a : MonoidAlgebra K (FundamentalGroup X p.1))
    (b b' : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedRight K c p x γ b' (balancedMk K c p x γ a b) = balancedMk K c p x γ a (b * b') :=
  rfl

/-- The left and right actions on the balanced tensor product commute (the laws of
an action in `a'`, `b'` are not stated here).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_comp_balancedRight (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (a' : MonoidAlgebra K (FundamentalGroup X p.1))
    (b' : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedLeft K c p x γ a' ∘ₗ balancedRight K c p x γ b' =
      balancedRight K c p x γ b' ∘ₗ balancedLeft K c p x γ a' :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

/-- The action of `π₁(X × Y, p)` on `π₀ F` written through a product of classes.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentAction_mul (c : C(C, X × Y)) (p : X × Y)
    (g₁ g₂ : FundamentalGroup (X × Y) p) (z : ZerothHomotopy (hofib c p)) :
    (hofibComponentAction c p).smul (g₁ * g₂) z =
      (hofibComponentAction c p).smul g₁ ((hofibComponentAction c p).smul g₂ z) := by
  let _ := hofibComponentAction c p
  exact mul_smul g₁ g₂ z

/-- `balancedComponentsEquiv` carries the left action of a loop class `g` of `X` on the balanced
tensor product to the left action `hofibFinsuppLeft` on `K[π₀ F]`: the printed
`(R_1(X), R_1(Y))`-bimodule structures agree on the left.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_left [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y)
    (x : C) (γ : Path (c x) p) (g : FundamentalGroup X p.1) (v : BalancedTensor K c p x γ) :
    balancedComponentsEquiv K c p x γ (balancedLeft K c p x γ (MonoidAlgebra.single g 1) v) =
      hofibFinsuppLeft K c p (MonoidAlgebra.of K _ g) (balancedComponentsEquiv K c p x γ v) := by
  have h : (balancedComponentsEquiv K c p x γ).toLinearMap ∘ₗ
        balancedLeft K c p x γ (MonoidAlgebra.single g 1) =
      hofibFinsuppLeft K c p (MonoidAlgebra.of K _ g) ∘ₗ
        (balancedComponentsEquiv K c p x γ).toLinearMap := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext (MonoidAlgebra.lhom_ext' fun a =>
      LinearMap.ext_ring (MonoidAlgebra.lhom_ext' fun b => LinearMap.ext_ring ?_)))
    change balancedComponentsEquiv K c p x γ (balancedLeft K c p x γ (MonoidAlgebra.single g 1)
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1))) =
      hofibFinsuppLeft K c p (MonoidAlgebra.of K _ g) (balancedComponentsEquiv K c p x γ
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)))
    rw [balancedLeft_mk, MonoidAlgebra.single_mul_single, mul_one, balancedComponentsEquiv_mk,
      balancedComponentsEquiv_mk, hofibFinsuppLeft_of_single]
    have key : (fundamentalGroupProdEquiv p).symm (g * a, b⁻¹) =
        @HMul.hMul (FundamentalGroup (X × Y) p) (FundamentalGroup (X × Y) p) _ _
          (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1 g)
          ((fundamentalGroupProdEquiv p).symm (a, b⁻¹)) := by
      apply (fundamentalGroupProdEquiv p).injective
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      refine Eq.trans ?_ (map_mul (fundamentalGroupProdEquiv p) _ _).symm
      rw [fundamentalGroupProdEquiv_inl, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, one_mul]
    exact congrArg (fun z => MonoidAlgebra.single z (1 : K))
      ((congrArg (fun g' => (hofibComponentAction c p).smul g' ⟦hofibMk c p x γ⟧) key).trans
        (hofibComponentAction_mul c p _ _ _))
  exact LinearMap.congr_fun h v

/-- `balancedComponentsEquiv` carries the right action of a loop class `m` of `Y` on the balanced
tensor product to the right action `hofibFinsuppRight` on `K[π₀ F]`: the printed
`(R_1(X), R_1(Y))`-bimodule structures agree on the right.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_right [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y)
    (x : C) (γ : Path (c x) p) (m : FundamentalGroup Y p.2) (v : BalancedTensor K c p x γ) :
    balancedComponentsEquiv K c p x γ (balancedRight K c p x γ (MonoidAlgebra.single m 1) v) =
      (hofibFinsuppRight K c p (MonoidAlgebra.of K _ m)).unop
        (balancedComponentsEquiv K c p x γ v) := by
  have h : (balancedComponentsEquiv K c p x γ).toLinearMap ∘ₗ
        balancedRight K c p x γ (MonoidAlgebra.single m 1) =
      (hofibFinsuppRight K c p (MonoidAlgebra.of K _ m)).unop ∘ₗ
        (balancedComponentsEquiv K c p x γ).toLinearMap := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext (MonoidAlgebra.lhom_ext' fun a =>
      LinearMap.ext_ring (MonoidAlgebra.lhom_ext' fun b => LinearMap.ext_ring ?_)))
    change balancedComponentsEquiv K c p x γ (balancedRight K c p x γ (MonoidAlgebra.single m 1)
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1))) =
      (hofibFinsuppRight K c p (MonoidAlgebra.of K _ m)).unop (balancedComponentsEquiv K c p x γ
        (balancedMk K c p x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)))
    rw [balancedRight_mk, MonoidAlgebra.single_mul_single, mul_one, balancedComponentsEquiv_mk,
      balancedComponentsEquiv_mk, hofibFinsuppRight_of_single]
    have key : (fundamentalGroupProdEquiv p).symm (a, (b * m)⁻¹) =
        @HMul.hMul (FundamentalGroup (X × Y) p) (FundamentalGroup (X × Y) p) _ _
          (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2 m⁻¹)
          ((fundamentalGroupProdEquiv p).symm (a, b⁻¹)) := by
      apply (fundamentalGroupProdEquiv p).injective
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      refine Eq.trans ?_ (map_mul (fundamentalGroupProdEquiv p) _ _).symm
      rw [fundamentalGroupProdEquiv_inr, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, one_mul,
        mul_inv_rev]
    exact congrArg (fun z => MonoidAlgebra.single z (1 : K))
      ((congrArg (fun g' => (hofibComponentAction c p).smul g' ⟦hofibMk c p x γ⟧) key).trans
        (hofibComponentAction_mul c p _ _ _))
  exact LinearMap.congr_fun h v

end Balanced

section Components

/-- The path component of the apex with index `i`, as a space: the points of `C` joined to the
base point `GroupoidRing.basepoint i` of `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev ApexComponent (i : ZerothHomotopy C) : Type _ :=
  pathComponent (GroupoidRing.basepoint i)

/-- Each path component of the apex is path-connected, so the connected presentation
(`balancedComponentsEquiv`) applies to the correspondence restricted to it.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexComponent_pathConnected (i : ZerothHomotopy C) :
    PathConnectedSpace (ApexComponent i) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

/-- The inclusion of the path component `i` into the apex.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def apexIncl (i : ZerothHomotopy C) : C(ApexComponent i, C) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The homotopy fibre of the correspondence restricted to the path component `i` of the apex
maps into the homotopy fibre of `c`: `(γ, x, *)` goes to `(γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibRestrict (c : C(C, X × Y)) (p : X × Y) (i : ZerothHomotopy C) :
    C(hofib (c.comp (apexIncl i)) p, hofib c p) where
  toFun F := ⟨(F.1.1, F.1.2.1.1, ()), F.2.1, F.2.2⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
      continuous_subtype_val))).prodMk continuous_const)) _

/-- The map of path components `π₀ F_i → π₀ F` of `hofibRestrict`, and the map out of their sum
over the path components `i` of the apex.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def componentsSigmaToHofib (c : C(C, X × Y)) (p : X × Y) :
    (Σ i : ZerothHomotopy C, ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) →
      ZerothHomotopy (hofib c p) :=
  fun z => Quotient.map (hofibRestrict c p z.1)
    (fun _ _ h => Joined.map h (hofibRestrict c p z.1).continuous) z.2

/-- Every path component of the fibre comes from the fibre over the path component of its apex
coordinate.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsSigmaToHofib_surjective (c : C(C, X × Y)) (p : X × Y) :
    Function.Surjective (componentsSigmaToHofib c p) := by
  intro z
  induction z using Quotient.inductionOn with
  | h F =>
    have hx : F.1.2.1 ∈ pathComponent
        (GroupoidRing.basepoint (⟦F.1.2.1⟧ : ZerothHomotopy C)) :=
      Quotient.mk_out (s := pathSetoid C) F.1.2.1
    exact ⟨⟨⟦F.1.2.1⟧, ⟦⟨(F.1.1, ⟨F.1.2.1, hx⟩, ()), F.2.1, F.2.2⟩⟧⟩, rfl⟩

/-- Two points of the fibres over path components `i`, `j` of the apex that lie in one path
component of the fibre of `c` come from one component `i = j`, and lie in one path component of
the fibre over it: a path in the fibre of `c` keeps its apex coordinate in one path component.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsSigmaToHofib_injective (c : C(C, X × Y)) (p : X × Y) :
    Function.Injective (componentsSigmaToHofib c p) := by
  rintro ⟨i, z⟩ ⟨j, z'⟩ h
  induction z using Quotient.inductionOn with | h A => ?_
  induction z' using Quotient.inductionOn with | h B => ?_
  have hJ : Joined (hofibRestrict c p i A) (hofibRestrict c p j B) := Quotient.exact h
  obtain ⟨q⟩ := hJ
  let δ : Path A.1.2.1.1 B.1.2.1.1 := q.map (f := fun F : hofib c p => F.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hij : i = j := by
    have hA : Joined (GroupoidRing.basepoint i) A.1.2.1.1 := A.1.2.1.2
    have hB : Joined (GroupoidRing.basepoint j) B.1.2.1.1 := B.1.2.1.2
    have e : (⟦GroupoidRing.basepoint i⟧ : ZerothHomotopy C) = ⟦GroupoidRing.basepoint j⟧ :=
      Quotient.sound ((hA.trans ⟨δ⟩).trans hB.symm)
    exact (Quotient.out_eq i).symm.trans (e.trans (Quotient.out_eq j))
  subst hij
  have hmem : ∀ t, (q t).1.2.1 ∈ pathComponent (GroupoidRing.basepoint i) := fun t =>
    Joined.mem_pathComponent ⟨(δ.subpath 0 t).cast δ.source.symm rfl⟩ A.1.2.1.2
  let r : Path A B :=
    { toFun := fun t => ⟨((q t).1.1, ⟨(q t).1.2.1, hmem t⟩, ()), (q t).2.1, (q t).2.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp q.continuous)).prodMk
          ((Continuous.subtype_mk δ.continuous hmem).prodMk continuous_const))
        (fun t => ⟨(q t).2.1, (q t).2.2⟩)
      source' := Subtype.ext (Prod.ext (congrArg (fun F : hofib c p => F.1.1) q.source)
        (Prod.ext (Subtype.ext (congrArg (fun F : hofib c p => F.1.2.1) q.source)) rfl))
      target' := Subtype.ext (Prod.ext (congrArg (fun F : hofib c p => F.1.1) q.target)
        (Prod.ext (Subtype.ext (congrArg (fun F : hofib c p => F.1.2.1) q.target)) rfl)) }
  exact congrArg (Sigma.mk i) (Quotient.sound ⟨r⟩)

/-- Decomposition over the apex: the path components of the homotopy fibre of
`c` are the disjoint union, over the path components `i` of the apex, of the path components of
the fibres of `c` restricted to `i`. Each restricted apex is path-connected
(`apexComponent_pathConnected`), so for each `i` whose fibre `F_i` is non-empty (where
`F_i` has a point `(γ, x, *)`) the summand is given by the connected presentation.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibComponentsSigma (c : C(C, X × Y)) (p : X × Y) :
    (Σ i : ZerothHomotopy C, ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) ≃
      ZerothHomotopy (hofib c p) :=
  Equiv.ofBijective (componentsSigmaToHofib c p)
    ⟨componentsSigmaToHofib_injective c p, componentsSigmaToHofib_surjective c p⟩

/-- The free module `K[π₀ F]` on the path components of the fibre of `c` is the direct sum, over
the path components `i` of the apex, of the free modules `K[π₀ F_i]` (the finitely supported
functions on the disjoint union of the `π₀ F_i`); for each `i` whose fibre is non-empty (where
`F_i` has a point `(γ, x, *)`), `K[π₀ F_i]` is `R_1(X) ⊗_{R_1(C_i)} R_1(Y)` by
`balancedComponentsEquiv` for `c` restricted to `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFinsuppSigma (K : Type*) [CommRing K] (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (ZerothHomotopy (hofib c p)) ≃ₗ[K]
      ((Σ i : ZerothHomotopy C, ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) →₀ K) :=
  (MonoidAlgebra.coeffLinearEquiv K).trans (Finsupp.domLCongr (hofibComponentsSigma c p).symm)

/-- `hofibFinsuppSigma` sends the basis element of the image of a component `z` of the fibre over
`i` to the basis element of `(i, z)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppSigma_single (K : Type*) [CommRing K] (c : C(C, X × Y)) (p : X × Y)
    (z : Σ i : ZerothHomotopy C, ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) (r : K) :
    hofibFinsuppSigma K c p (MonoidAlgebra.single (hofibComponentsSigma c p z) r) =
      Finsupp.single z r := by
  simp [hofibFinsuppSigma]

end Components

section PiOne

open CategoryTheory

/-- The projection of the homotopy fibre to the apex: `(γ, x, *)` goes to `x`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibProj (c : C(C, X × Y)) (p : X × Y) : C(hofib c p, C) :=
  ⟨fun F => F.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- A path `q` in the homotopy fibre from `(γ₁, x₁, *)` to `(γ₂, x₂, *)` is a square in `X × Y`:
`γ₁ ≃ (c ∘ δ) · γ₂` rel end points, for `δ` the projection of `q` to the apex.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibPath_homotopic_of_path (c : C(C, X × Y)) (p : X × Y) {F₁ F₂ : hofib c p}
    (q : Path F₁ F₂) :
    (hofibPath c p F₁).Homotopic
      (((q.map (hofibProj c p).continuous).map c.continuous).trans (hofibPath c p F₂)) := by
  let H : ContinuousMap.Homotopy F₁.1.1 F₂.1.1 :=
    { toFun := fun st => (q st.1).1.1 st.2
      continuous_toFun := continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
        (q.continuous.comp continuous_fst))).prodMk continuous_snd)
      map_zero_left := fun t => by simp [q.source]
      map_one_left := fun t => by simp [q.target] }
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  have K' : ((((Path.id).map F₁.1.1.continuous).cast F₁.2.1.symm F₁.2.2.symm).trans
      ((H.evalAt 1).cast F₁.2.2.symm F₂.2.2.symm)).Homotopic
      (((H.evalAt 0).cast F₁.2.1.symm F₂.2.1.symm).trans
        (((Path.id).map F₂.1.1.continuous).cast F₂.2.1.symm F₂.2.2.symm)) :=
    ⟨K.pathCast F₁.2.1.symm F₂.2.2.symm⟩
  have e1 : ((Path.id).map F₁.1.1.continuous).cast F₁.2.1.symm F₁.2.2.symm =
      hofibPath c p F₁ :=
    Path.ext rfl
  have e2 : (H.evalAt 1).cast F₁.2.2.symm F₂.2.2.symm = Path.refl p :=
    Path.ext (funext fun s => (q s).2.2)
  have e3 : (H.evalAt 0).cast F₁.2.1.symm F₂.2.1.symm =
      (q.map (hofibProj c p).continuous).map c.continuous :=
    Path.ext (funext fun s => (q s).2.1)
  have e4 : ((Path.id).map F₂.1.1.continuous).cast F₂.2.1.symm F₂.2.2.symm =
      hofibPath c p F₂ :=
    Path.ext rfl
  rw [e1, e2, e3, e4] at K'
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩).trans K'

/-- The map `π₁(F, F₀) → π₁(C, x₀)` of the projection of the homotopy fibre to the apex, `x₀` the
apex coordinate of `F₀`: the first map of the fibre sequence `F → C → X × Y` read on `π₁ F`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibPiOneMap (c : C(C, X × Y)) (p : X × Y) (F₀ : hofib c p) :
    FundamentalGroup (hofib c p) F₀ →* FundamentalGroup C F₀.1.2.1 :=
  FundamentalGroup.map (hofibProj c p) F₀

/-- The image of `π₁ F` in `π₁ C` lies in the kernel of `π₁ C → π₁(X × Y) = π₁ X × π₁ Y` (the apex
map at `(γ, x, *)`): the loop of the apex under a loop of the fibre bounds, in `X × Y`, the square
that the loop of the fibre is. (The converse is `exists_hofibPiOneMap_eq`; the kernel of
`π₁ F → π₁ C`, which is the image of `π₂(X × Y)`, is not here.)

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibApexMap_hofibPiOneMap (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (g : FundamentalGroup (hofib c p) (hofibMk c p x γ)) :
    hofibApexMap c p x γ (hofibPiOneMap c p (hofibMk c p x γ) g) = 1 := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦q⟧ := by rw [hq]
  subst hg
  have h := hofibPath_homotopic_of_path c p q
  let α := (Groupoid.isoEquivHom _ _).symm
    (show FundamentalGroupoid.mk (c x) ⟶ FundamentalGroupoid.mk p from ⟦γ⟧)
  change α.inv ≫ ((FundamentalGroupoid.map c).map
    (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x from
      ⟦q.map (hofibProj c p).continuous⟧) ≫ α.hom) = 𝟙 _
  rw [Iso.inv_comp_eq, Category.comp_id]
  change (⟦((q.map (hofibProj c p).continuous).map c.continuous).trans γ⟧ :
    Path.Homotopic.Quotient _ _) = ⟦γ⟧
  exact Quotient.sound h.symm

/-- The path in the homotopy fibre over a fixed apex point `x` given by a homotopy `H` (rel end
points) from `γ₁` to `γ₂`: at time `t` the point `(H_t, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFibrePath (c : C(C, X × Y)) (p : X × Y) (x : C) {γ₁ γ₂ : Path (c x) p}
    (H : Path.Homotopy γ₁ γ₂) : Path (hofibMk c p x γ₁) (hofibMk c p x γ₂) where
  toFun s := hofibMk c p x (H.eval s)
  continuous_toFun := Continuous.subtype_mk
    (Continuous.prodMk H.toContinuousMap.curry.continuous continuous_const) _
  source' := by simp [H.eval_zero]
  target' := by simp [H.eval_one]

/-- Sliding the apex along a path `δ` from `x` to `x'`: the path in the homotopy fibre from
`(refl · γ, x, *)` to `((c ∘ δ)⁻¹ · γ, x', *)` whose point at time `s` is
`((c ∘ δ|[s,0]) · γ, δ s, *)`; its apex coordinate runs along `δ`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibSlidePath (c : C(C, X × Y)) (p : X × Y) {x x' : C} (δ : Path x x')
    (γ : Path (c x) p) :
    Path (hofibMk c p x ((Path.refl (c x)).trans γ))
      (hofibMk c p x' ((δ.map c.continuous).symm.trans γ)) where
  toFun s := hofibMk c p (δ s) ((slideBack c δ s).trans γ)
  continuous_toFun := by
    have h₁ : Continuous ↿(slideBack c δ) := by
      change Continuous fun st : unitInterval × unitInterval =>
        c (δ (st.1 * unitInterval.symm st.2))
      fun_prop
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact Path.trans_continuous_family (slideBack c δ) h₁ (fun _ => γ) (by fun_prop)
    · exact δ.continuous.prodMk continuous_const
  source' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext δ.source rfl))
    ext t <;> simp [hofibMk, slideBack, Path.trans_apply]
  target' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext δ.target rfl))
    ext t <;> simp [hofibMk, slideBack, Path.trans_apply, Path.symm_apply]

/-- A loop class `k` of the apex at `x` that the apex map at `(γ, x, *)` kills comes from a loop
of the homotopy fibre: slide the apex once around a loop `δ` of class `k`, then return inside the
fibre over `x` along a homotopy `(c ∘ δ)⁻¹ · γ ≃ γ`. With `hofibApexMap_hofibPiOneMap`: the image
of `π₁ F → π₁ C` is exactly the kernel of `π₁ C → π₁(X × Y) = π₁ X × π₁ Y`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem exists_hofibPiOneMap_eq (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (k : FundamentalGroup C x) (hk : hofibApexMap c p x γ k = 1) :
    ∃ g : FundamentalGroup (hofib c p) (hofibMk c p x γ),
      hofibPiOneMap c p (hofibMk c p x γ) g = k := by
  obtain ⟨δ, hδ'⟩ := Quotient.exists_rep (FundamentalGroup.toPath k)
  have hk' : k = FundamentalGroup.fromPath ⟦δ⟧ := by rw [hδ']
  subst hk'
  have hδ : ((δ.map c.continuous).trans γ).Homotopic γ := by
    let α := (Groupoid.isoEquivHom _ _).symm
      (show FundamentalGroupoid.mk (c x) ⟶ FundamentalGroupoid.mk p from ⟦γ⟧)
    have h2 : α.inv ≫ ((FundamentalGroupoid.map c).map
        (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x from ⟦δ⟧) ≫ α.hom) = 𝟙 _ :=
      hk
    rw [Iso.inv_comp_eq, Category.comp_id] at h2
    have h3 : (⟦(δ.map c.continuous).trans γ⟧ : Path.Homotopic.Quotient _ _) = ⟦γ⟧ := h2
    exact Quotient.exact h3
  have h4 : ((δ.map c.continuous).symm.trans γ).Homotopic γ :=
    (Path.Homotopic.hcomp (Path.Homotopic.refl _) hδ.symm).trans
      ((Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
        ((Path.Homotopic.hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans _⟩)
          (Path.Homotopic.refl γ)).trans ⟨Path.Homotopy.reflTrans γ⟩))
  let loop : Path (hofibMk c p x γ) (hofibMk c p x γ) :=
    ((hofibFibrePath c p x (Path.Homotopy.reflTrans γ).symm).trans
      (hofibSlidePath c p δ γ)).trans (hofibFibrePath c p x h4.some)
  refine ⟨FundamentalGroup.fromPath ⟦loop⟧, ?_⟩
  have e1 : ∀ {γ₁ γ₂ : Path (c x) p} (H : Path.Homotopy γ₁ γ₂),
      (hofibFibrePath c p x H).map (hofibProj c p).continuous = Path.refl x :=
    fun _ => Path.ext rfl
  have e2 : (hofibSlidePath c p δ γ).map (hofibProj c p).continuous = δ := Path.ext rfl
  change (⟦loop.map (hofibProj c p).continuous⟧ : Path.Homotopic.Quotient _ _) = ⟦δ⟧
  refine Quotient.sound ?_
  simp only [loop, Path.map_trans, e1, e2]
  exact (Path.Homotopic.hcomp ⟨Path.Homotopy.reflTrans δ⟩ (Path.Homotopic.refl _)).trans
    ⟨Path.Homotopy.transRefl δ⟩

/-- The image of `π₁(F, (γ, x, *)) → π₁(C, x)` is the kernel of the apex map
`π₁(C, x) → π₁(X × Y, p) = π₁ X × π₁ Y`: exactness of the fibre sequence at `π₁ C`. The
characterisation `π₁ F ≅ ker(π₁ C → π₁ X × π₁ Y)` holds when moreover `π₁ F → π₁ C` is injective,
which holds exactly when `π₂(X × Y)` maps trivially to `π₁ F` (its image in `π₁ F` is the
kernel); that is not here.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem range_hofibPiOneMap (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    (hofibPiOneMap c p (hofibMk c p x γ)).range = (hofibApexMap c p x γ).ker :=
  Subgroup.ext fun k => ⟨fun ⟨g, hg⟩ => hg ▸ MonoidHom.mem_ker.mpr
      (hofibApexMap_hofibPiOneMap c p x γ g),
    fun hk => exists_hofibPiOneMap_eq c p x γ k (MonoidHom.mem_ker.mp hk)⟩

end PiOne

end HomotopyGaugeTheory
