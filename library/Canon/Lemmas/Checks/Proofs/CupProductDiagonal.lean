/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.Checks.Proofs.CapProductDiagonal
import Canon.Lemmas.SingularCohomology.HomExtend

/-!
# The cup product by a diagonal approximation

A diagonal approximation `τ` gives the product `(α × β) ∘ τ` of two singular cochains, where `α × β`
is their algebraic cross product.  For cocycles its class does not depend on `τ`, and it is the cup
product of the two classes.  An Eilenberg–Zilber map gives the cross product of cochains of two
spaces; the cup product is its restriction to the diagonal.

## Main definitions

* `Checks.DiagonalApproximation.algCross`: the algebraic cross product of two cochains.
* `Checks.DiagonalApproximation.cupBy`: the cup product of cochains by a diagonal approximation.
* `Checks.DiagonalApproximation.crossBy`: the cross product of cochains by an Eilenberg–Zilber map.

## Main results

* `Checks.DiagonalApproximation.cupProductB_eq_cupBy`: the cup product by any diagonal
  approximation.
* `Checks.DiagonalApproximation.cupProductB_eq_map_crossBy`: the cup product is the pull-back of the
  cross product along the diagonal.
* `Checks.DiagonalApproximation.mk_crossBy`: the cross product is the cup product of the pull-backs.
-/

open CategoryTheory MonoidalCategory Simplicial TensorProduct AlgebraicTopology
open StatementNotions.ChainPairing

universe u

noncomputable section

namespace Checks.DiagonalApproximation

variable {R : Type u} [CommRing R] {A B C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (m : A →ₗ[R] B →ₗ[R] C)

section Tensor

variable {K L : ChainComplex (ModuleCat.{u} R) ℕ} {p q n : ℕ}

/-- The **algebraic cross product** `a × b` of two cochains: its value on `x ⊗ y` is the product of
`a x` and `b y`, and it vanishes on the summands of other degrees. -/
def algCross (a : K.X p →ₗ[R] A) (b : L.X q →ₗ[R] B) (h : p + q = n) : (K ⊗ L).X n →ₗ[R] C :=
  (HomologicalComplex.mapBifunctorDesc fun i j (hij : i + j = n) => if hj : j = q then
      ((K.XIsoOfEq (show i = p by omega)).hom ⊗ₘ (L.XIsoOfEq hj).hom) ≫
        ModuleCat.ofHom (TensorProduct.lift (m.compl₁₂ a b))
    else 0 : (K ⊗ L).X n ⟶ ModuleCat.of R C).hom

/-- The cross product on the summand of the degrees of the cochains. -/
theorem algCross_ι (a : K.X p →ₗ[R] A) (b : L.X q →ₗ[R] B) (h : p + q = n) (x : K.X p)
    (y : L.X q) : algCross m a b h ((HomologicalComplex.ιTensorObj K L p q n h).hom (x ⊗ₜ y)) =
      m (a x) (b y) := by
  refine congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := K)
    (K₂ := L) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
    (A := ModuleCat.of R C) _ p q h) (x ⊗ₜ[R] y)).trans ?_
  simp only [↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, tensorHom_id,
    id_whiskerRight]
  rfl

/-- The cross product on a summand of other degrees. -/
theorem algCross_ι_of_ne (a : K.X p →ₗ[R] A) (b : L.X q →ₗ[R] B) (h : p + q = n) {i j : ℕ}
    (hj : j ≠ q) (hij : i + j = n) (x : K.X i) (y : L.X j) :
    algCross m a b h ((HomologicalComplex.ιTensorObj K L i j n hij).hom (x ⊗ₜ y)) = 0 := by
  refine congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := K)
    (K₂ := L) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
    (A := ModuleCat.of R C) _ i j hij) (x ⊗ₜ[R] y)).trans ?_
  rw [dif_neg hj]
  rfl

/-- The cross product is natural in the two complexes. -/
theorem algCross_tensorHom {K' L' : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ K') (g : L ⟶ L')
    (a : K'.X p →ₗ[R] A) (b : L'.X q →ₗ[R] B) (h : p + q = n) (t : (K ⊗ L).X n) :
    algCross m a b h (((HomologicalComplex.tensorHom f g).f n).hom t) =
      algCross m (a ∘ₗ (f.f p).hom) (b ∘ₗ (g.f q).hom) h t := by
  have e : (HomologicalComplex.tensorHom f g).f n ≫ ModuleCat.ofHom (algCross m a b h) =
      ModuleCat.ofHom (algCross m (a ∘ₗ (f.f p).hom) (b ∘ₗ (g.f q).hom) h) := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j (hij : i + j = n) => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (congrArg (algCross m a b h) (?_ : _ = (HomologicalComplex.ιTensorObj K' L' i j n
      hij).hom ((f.f i).hom x ⊗ₜ (g.f j).hom y))).trans ?_
    · exact congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorMap f g
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.down ℕ) i j n hij) (x ⊗ₜ[R] y))
    · by_cases hj : j = q
      · subst hj
        obtain rfl : i = p := by omega
        exact (algCross_ι m a b h _ _).trans
          (algCross_ι m (a ∘ₗ (f.f i).hom) (b ∘ₗ (g.f j).hom) h x y).symm
      · exact (algCross_ι_of_ne m a b h hj hij _ _).trans
          (algCross_ι_of_ne m _ _ h hj hij x y).symm
  exact congr(ModuleCat.Hom.hom $e t)

/-- The cross product of two cocycles is a cocycle. -/
theorem algCross_d (a : K.X p →ₗ[R] A) (b : L.X q →ₗ[R] B) (h : p + q = n)
    (ha : a ∘ₗ (K.d (p + 1) p).hom = 0) (hb : b ∘ₗ (L.d (q + 1) q).hom = 0)
    (t : (K ⊗ L).X (n + 1)) : algCross m a b h (((K ⊗ L).d (n + 1) n).hom t) = 0 := by
  have e : (K ⊗ L).d (n + 1) n ≫ ModuleCat.ofHom (algCross m a b h) =
      (0 : (K ⊗ L).X (n + 1) ⟶ ModuleCat.of R C) := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j (hij : i + j = n + 1) => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (congrArg (algCross m a b h) (FieldTheoryResults.BlobAction.pairing_leibniz (𝟙 (K ⊗ L)) hij rfl
      x y)).trans ?_
    refine Eq.trans ?_ (rfl : (0 : C) = _)
    rw [map_add, map_smul]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    · split_ifs with hp
      · by_cases hj : j = q
        · subst hj
          obtain rfl : i = p + 1 := by omega
          refine (algCross_ι m a b h _ y).trans ?_
          exact (congrArg (fun c => m c (b y)) congr($ha x)).trans (by simp)
        · exact algCross_ι_of_ne m a b h hj hp _ _
      · exact map_zero _
    · refine (congrArg _ ?_).trans (smul_zero _)
      split_ifs with hq
      · by_cases hj : j = q + 1
        · subst hj
          obtain rfl : i = p := by omega
          refine (algCross_ι m a b h x _).trans ?_
          exact (congrArg (m (a x)) congr($hb y)).trans (map_zero _)
        · exact algCross_ι_of_ne m a b h (by omega) hq _ _
      · exact map_zero _
  exact congr(ModuleCat.Hom.hom $e t)

end Tensor

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- The algebraic cross product of two singular cochains. -/
def cochainCross (α : singularCochain X A p) (β : singularCochain Y B q) (h : p + q = n) :
    (chains R (TopCat.of X) ⊗ chains R (TopCat.of Y)).X n →ₗ[R] C :=
  algCross m (singularCochainEquivDual R X A p α) (singularCochainEquivDual R Y B q β) h

variable (R) in
/-- A cocycle, as a linear map on chains, vanishes on boundaries. -/
theorem dual_comp_d (α : singularCocyclesB R X A n) : singularCochainEquivDual R X A n α.1 ∘ₗ
    ((chains R (TopCat.of X)).d (n + 1) n).hom = 0 := by
  refine (singularCochainEquivDual_singularCoboundary R X A n α.1).symm.trans ?_
  rw [mem_singularCocycles.1 α.2, map_zero]

/-- The algebraic cross product of two singular cocycles is a cocycle. -/
theorem cochainCross_d (α : singularCocyclesB R X A p) (β : singularCocyclesB R Y B q)
    (h : p + q = n) (t : (chains R (TopCat.of X) ⊗ chains R (TopCat.of Y)).X (n + 1)) :
    cochainCross m α.1 β.1 h
      (((chains R (TopCat.of X) ⊗ chains R (TopCat.of Y)).d (n + 1) n).hom t) = 0 :=
  algCross_d m _ _ h (dual_comp_d R α) (dual_comp_d R β) t

/-- The **cup product of cochains by a diagonal approximation**: the composite `(α × β) ∘ τ`. -/
def cupBy (τ : TopCat.DiagonalApproximation R) (α : singularCochain X A p)
    (β : singularCochain X B q) (h : p + q = n) : singularCochain X C n := fun σ =>
  cochainCross m α β h (((τ.app (TopCat.of X)).f n).hom (singularChainOfSimplex R σ))

/-- The cup product of cochains, as a linear map on chains. -/
theorem dual_cupBy (τ : TopCat.DiagonalApproximation R) (α : singularCochain X A p)
    (β : singularCochain X B q) (h : p + q = n) :
    singularCochainEquivDual R X C n (cupBy m τ α β h) =
      cochainCross m α β h ∘ₗ ((τ.app (TopCat.of X)).f n).hom :=
  singular_ext fun σ => singularCochainEquivDual_apply_singularChainOfSimplex R _ σ

section Cocycles

variable (τ τ' : TopCat.DiagonalApproximation R) (α : singularCocyclesB R X A p)
  (β : singularCocyclesB R X B q) (h : p + q = n)

/-- The cup product of two cocycles by a diagonal approximation is a cocycle. -/
theorem cupBy_mem : cupBy m τ α.1 β.1 h ∈ singularCocyclesB R X C n := by
  refine mem_singularCocycles.2 ((singularCochainEquivDual R X C (n + 1)).injective ?_)
  rw [singularCochainEquivDual_singularCoboundary, dual_cupBy, map_zero]
  exact singular_ext fun σ => (congrArg (cochainCross m α.1 β.1 h)
    (d_app τ (TopCat.of X) n (singularChainOfSimplex R σ)).symm).trans (cochainCross_d m α β h _)

/-- The cup products of two cocycles by two diagonal approximations differ by a coboundary. -/
theorem cupBy_sub_mem :
    cupBy m τ α.1 β.1 h - cupBy m τ' α.1 β.1 h ∈ singularCoboundariesB R X C n := by
  obtain ⟨b, b', -, hb⟩ := exists_natural τ τ' n
  have key (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
      (cupBy m τ α.1 β.1 h - cupBy m τ' α.1 β.1 h) σ =
        cochainCross m α.1 β.1 h (b' (TopCat.of X)
          (((chains R (TopCat.of X)).d n (n - 1)).hom (singularChainOfSimplex R σ))) := by
    refine (map_sub (cochainCross m α.1 β.1 h) _ _).symm.trans ?_
    refine (congrArg (cochainCross m α.1 β.1 h)
      (hb (TopCat.of X) (singularChainOfSimplex R σ)).symm).trans ?_
    rw [map_add, cochainCross_d, zero_add]
  cases n with
  | zero =>
    refine (Submodule.mem_bot R).2 (funext fun σ => (key σ).trans ?_)
    rw [(chains R (TopCat.of X)).shape 0 (0 - 1) (by simp)]
    exact (congrArg (cochainCross m _ _ h) (map_zero _)).trans (map_zero _)
  | succ k =>
    let e := singularCochainEquivDual R X C k
    let f : (chains R (TopCat.of X)).X k →ₗ[R] C :=
      cochainCross m α.1 β.1 h ∘ₗ b' (TopCat.of X)
    refine ⟨e.symm f, funext fun σ => Eq.trans ?_ (key σ).symm⟩
    refine (singularCochainEquivDual_apply_singularChainOfSimplex R _ σ).symm.trans ?_
    rw [singularCochainEquivDual_singularCoboundary, LinearEquiv.apply_symm_apply]
    rfl

end Cocycles

open HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct in
/-- The cup product of cochains by the diagonal approximation of Alexander and Whitney. -/
theorem cupBy_awDiagonal (α : singularCochain X A p) (β : singularCochain X B q) :
    cupBy m (awDiagonal R) α β rfl = cochainCup m p q α β := by
  funext σ
  refine (apply_awDiagonal (cochainCross m α β rfl)
    (fun i j hij x y hj => algCross_ι_of_ne m _ _ rfl hj hij x y) σ).trans ?_
  refine (algCross_ι m _ _ rfl _ _).trans ?_
  refine (congrArg₂ (fun a b => m a b)
    (singularCochainEquivDual_apply_singularChainOfSimplex R α _)
    (singularCochainEquivDual_apply_singularChainOfSimplex R β _)).trans ?_
  rw [back_eq_backFace]
  rfl

/-- **The cup product by any diagonal approximation.** For a diagonal approximation `τ` the cup
product of the classes of `α` and `β` is the class of `(α × β) ∘ τ`. -/
theorem cupProductB_eq_cupBy (τ : TopCat.DiagonalApproximation R) (α : singularCocyclesB R X A p)
    (β : singularCocyclesB R X B q) :
    cupProductB m (Submodule.Quotient.mk α : singularCohomologyB R X A p)
      (Submodule.Quotient.mk β : singularCohomologyB R X B q) =
      Submodule.Quotient.mk ⟨cupBy m τ α.1 β.1 rfl, cupBy_mem m τ α β rfl⟩ := by
  refine (Submodule.Quotient.eq _).2 ?_
  have h := cupBy_sub_mem m
    (HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct.awDiagonal R) τ α β rfl
  rw [cupBy_awDiagonal] at h
  exact h

section EilenbergZilber

open HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct (diag prl prr)

variable (E : TopCat.ProdToTensorChainMap R)

/-- The diagonal approximation `E ∘ Δ_*` of an Eilenberg–Zilber map `E`. -/
def ofProdToTensor : TopCat.DiagonalApproximation R where
  app Z := (TopCat.singularChainComplex R).map (diag Z) ≫ E.app Z Z
  naturality {Z W} f := by
    rw [← Category.assoc, ← Functor.map_comp,
      show f ≫ diag W = diag Z ≫ TopCat.ofHom (f.hom.prodMap f.hom) from rfl, Functor.map_comp,
      Category.assoc, E.naturality, Category.assoc]
  app_zero Z σ := (congrArg ((E.app Z Z).f 0).hom (chainComplexMap_simplexChain R
    (TopCat.toSSet.map (diag Z)) σ)).trans (E.app_zero Z Z σ σ)

/-- An Eilenberg–Zilber map is determined by its diagonal approximation. -/
theorem ofProdToTensor_comp : (ofProdToTensor E).app (TopCat.of (X × Y)) ≫
    HomologicalComplex.tensorHom ((TopCat.singularChainComplex R).map (prl (.of X) (.of Y)))
      ((TopCat.singularChainComplex R).map (prr (.of X) (.of Y))) =
    E.app (TopCat.of X) (TopCat.of Y) := by
  refine (Category.assoc _ _ _).trans ?_
  rw [← E.naturality, ← Category.assoc, ← Functor.map_comp]
  exact (congrArg (· ≫ _) ((TopCat.singularChainComplex R).map_id _)).trans (Category.id_comp _)

/-- The pull-back of a cochain along a continuous map, as a linear map on chains. -/
theorem dual_singularCochainMap (f : C(X, Y)) (α : singularCochain Y A n) :
    singularCochainEquivDual R X A n (singularCochainMap R A n f α) =
      singularCochainEquivDual R Y A n α ∘ₗ
        (((TopCat.singularChainComplex R).map (TopCat.ofHom f)).f n).hom :=
  singular_ext fun σ => (singularCochainEquivDual_apply_singularChainOfSimplex R _ σ).trans
    (((congrArg (singularCochainEquivDual R Y A n α)
      (chainComplexMap_simplexChain R (TopCat.toSSet.map (TopCat.ofHom f)) σ)).trans
        (singularCochainEquivDual_apply_singularChainOfSimplex R α _)).symm)

/-- The **cross product of cochains by an Eilenberg–Zilber map**: the composite `(α × β) ∘ E`. -/
def crossBy (α : singularCochain X A p) (β : singularCochain Y B q) (h : p + q = n) :
    singularCochain (X × Y) C n := fun σ =>
  cochainCross m α β h
    (((E.app (TopCat.of X) (TopCat.of Y)).f n).hom (singularChainOfSimplex R σ))

/-- The cup product of cochains is the restriction of the cross product to the diagonal. -/
theorem cupBy_ofProdToTensor (α : singularCochain X A p) (β : singularCochain X B q)
    (h : p + q = n) : cupBy m (ofProdToTensor E) α β h =
      singularCochainMap R C n ((ContinuousMap.id X).prodMk (ContinuousMap.id X))
        (crossBy m E α β h) :=
  funext fun σ => congrArg (fun z => cochainCross m α β h
    (((E.app (TopCat.of X) (TopCat.of X)).f n).hom z)) (chainComplexMap_simplexChain R
      (TopCat.toSSet.map (diag (TopCat.of X))) σ)

/-- The cross product of two cochains is the cup product of their pull-backs to the product. -/
theorem crossBy_eq_cupBy (α : singularCochain X A p) (β : singularCochain Y B q) (h : p + q = n) :
    crossBy m E α β h = cupBy m (ofProdToTensor E) (singularCochainMap R A p ContinuousMap.fst α)
      (singularCochainMap R B q ContinuousMap.snd β) h := by
  funext σ
  refine (congrArg (cochainCross m α β h) congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f
    $((ofProdToTensor_comp E).symm) n) (singularChainOfSimplex R σ))).trans ?_
  refine (algCross_tensorHom m _ _ _ _ h _).trans ?_
  rw [cupBy, cochainCross, dual_singularCochainMap, dual_singularCochainMap]
  rfl

variable (α : singularCocyclesB R X A p)

/-- The cross product of two cocycles is a cocycle. -/
theorem crossBy_mem (β : singularCocyclesB R Y B q) (h : p + q = n) :
    crossBy m E α.1 β.1 h ∈ singularCocyclesB R (X × Y) C n := by
  rw [crossBy_eq_cupBy]
  exact cupBy_mem m _ (singularCocycleMap R A p ContinuousMap.fst α)
    (singularCocycleMap R B q ContinuousMap.snd β) h

/-- The cross product of two classes, by any Eilenberg–Zilber map, is the cup product of their
pull-backs to the product. -/
theorem mk_crossBy (β : singularCocyclesB R Y B q) :
    (Submodule.Quotient.mk ⟨crossBy m E α.1 β.1 rfl, crossBy_mem m E α β rfl⟩ :
      singularCohomologyB R (X × Y) C (p + q)) =
      cupProductB m (singularCohomologyB.map R A p ContinuousMap.fst (Submodule.Quotient.mk α))
        (singularCohomologyB.map R B q ContinuousMap.snd (Submodule.Quotient.mk β)) := by
  refine Eq.trans ?_ (cupProductB_eq_cupBy m (ofProdToTensor E)
    (singularCocycleMap R A p ContinuousMap.fst α)
    (singularCocycleMap R B q ContinuousMap.snd β)).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext (crossBy_eq_cupBy m E α.1 β.1 rfl))

/-- **The cup product is the pull-back of the cross product along the diagonal**, for the cross
product by any Eilenberg–Zilber map. -/
theorem cupProductB_eq_map_crossBy (β : singularCocyclesB R X B q) :
    cupProductB m (Submodule.Quotient.mk α : singularCohomologyB R X A p)
      (Submodule.Quotient.mk β : singularCohomologyB R X B q) =
      singularCohomologyB.map R C (p + q) ((ContinuousMap.id X).prodMk (ContinuousMap.id X))
        (Submodule.Quotient.mk ⟨crossBy m E α.1 β.1 rfl, crossBy_mem m E α β rfl⟩) :=
  (cupProductB_eq_cupBy m (ofProdToTensor E) α β).trans
    (congrArg Submodule.Quotient.mk (Subtype.ext (cupBy_ofProdToTensor m E α.1 β.1 rfl)))

end EilenbergZilber

end Checks.DiagonalApproximation
