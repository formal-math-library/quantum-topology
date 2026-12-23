/-
The cap product by any diagonal approximation.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct
import Canon.Lemmas.Checks.DiagonalApproximation

/-!
# The cap product by a diagonal approximation

A diagonal approximation `τ` gives the product `α ∩ z = E(α ⊗ τ(z))` of a cochain with a chain,
where `E` evaluates the cochain on the last factor.  For a cocycle and a cycle its class does not
depend on `τ`, and it is the cap product of the two classes.

## Main statements

* `Checks.DiagonalApproximation.evaluate_d`: evaluation of a cocycle commutes with boundaries.
* `Checks.DiagonalApproximation.isCapProduct_iff`: the cap product by any diagonal approximation.
-/

open CategoryTheory Limits MonoidalCategory Simplicial TensorProduct
open StatementNotions.ChainPairing

universe u

noncomputable section

namespace Checks.DiagonalApproximation

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {p q n : ℕ}

/-- The evaluation `E(a ⊗ x ⊗ y) = a(y) x` of a cochain on the last factor of the tensor square of
the chains. -/
def evaluate (a : (chains R X).X q →ₗ[R] R) (h : p + q = n) :
    (square R X).X n →ₗ[R] (chains R X).X p :=
  (HomologicalComplex.mapBifunctorDesc fun i j (hij : i + j = n) => if hj : j = q then
      (((chains R X).XIsoOfEq (show i = p by omega)).hom ⊗ₘ
        ((chains R X).XIsoOfEq hj).hom) ≫
      ModuleCat.ofHom (TopCat.partialEvaluation R X X p q ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ TensorProduct.mk R _ _ a)
    else 0 : (square R X).X n ⟶ (chains R X).X p).hom

/-- The evaluation on the summand of the degree of the cochain. -/
theorem evaluate_ι (a : (chains R X).X q →ₗ[R] R) (h : p + q = n)
    (x : (chains R X).X p)
    (y : (chains R X).X q) :
    evaluate a h ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) p q n h).hom
      (x ⊗ₜ y)) = a y • x := by
  refine congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := chains R X)
    (K₂ := chains R X) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
    (A := (chains R X).X p) _ p q h) (x ⊗ₜ[R] y)).trans ?_
  simp only [curriedTensor_obj_obj, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    tensorHom_id, id_whiskerRight]
  rfl

/-- The evaluation on a summand of another degree. -/
theorem evaluate_ι_of_ne (a : (chains R X).X q →ₗ[R] R) (h : p + q = n) {i j : ℕ} (hj : j ≠ q)
    (hij : i + j = n) (x : (chains R X).X i) (y : (chains R X).X j) :
    evaluate a h ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) i j n hij).hom
      (x ⊗ₜ y)) = 0 := by
  refine congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := chains R X)
    (K₂ := chains R X) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
    (A := (chains R X).X p) _ i j hij) (x ⊗ₜ[R] y)).trans ?_
  rw [dif_neg hj]
  rfl

/-- The boundary of the tensor square on a homogeneous element. -/
theorem square_d_ι {i j : ℕ} (h : i + j = n + 1) (x : (chains R X).X i) (y : (chains R X).X j) :
    ((square R X).d (n + 1) n).hom ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) i j
        (n + 1) h).hom (x ⊗ₜ y)) =
      (if hp : i - 1 + j = n then (HomologicalComplex.ιTensorObj (chains R X) (chains R X) (i - 1) j
        n hp).hom (((chains R X).d i (i - 1)).hom x ⊗ₜ y) else 0) +
      (-1 : R) ^ i • (if hq : i + (j - 1) = n then (HomologicalComplex.ιTensorObj (chains R X)
        (chains R X) i (j - 1) n hq).hom (x ⊗ₜ ((chains R X).d j (j - 1)).hom y) else 0) :=
  FieldTheoryResults.BlobAction.pairing_leibniz (𝟙 (square R X)) h rfl x y

/-- The evaluation of a cocycle commutes with the boundary. -/
theorem evaluate_d (a : (chains R X).X q →ₗ[R] R)
    (ha : a ∘ₗ ((chains R X).d (q + 1) q).hom = 0) (h : p + q = n) (h' : p + 1 + q = n + 1)
    (t : (square R X).X (n + 1)) :
    evaluate a h (((square R X).d (n + 1) n).hom t) =
      ((chains R X).d (p + 1) p).hom (evaluate a h' t) := by
  have e : (square R X).d (n + 1) n ≫ ModuleCat.ofHom (evaluate a h) =
      ModuleCat.ofHom (evaluate a h') ≫ (chains R X).d (p + 1) p := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j (hij : i + j = n + 1) => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (congrArg (evaluate a h) (square_d_ι hij x y)).trans ?_
    refine Eq.trans ?_ (congrArg ((chains R X).d (p + 1) p).hom
      (rfl : evaluate a h' ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) i j
        (n + 1) hij).hom (x ⊗ₜ y)) = _))
    rw [map_add, map_smul]
    by_cases hj : j = q
    · subst hj
      obtain rfl : i = p + 1 := by omega
      rw [evaluate_ι, map_smul, dif_pos (show p + 1 - 1 + j = n by omega)]
      refine (congrArg₂ (· + ·) (evaluate_ι a h (((chains R X).d (p + 1) p).hom x) y) ?_).trans
        (add_zero _)
      split_ifs with hq
      · rw [evaluate_ι_of_ne a h (by omega), smul_zero]
      · rw [map_zero, smul_zero]
    · rw [evaluate_ι_of_ne a h' hj, map_zero]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · split_ifs with hp
        · exact evaluate_ι_of_ne a h hj hp _ _
        · exact map_zero _
      · split_ifs with hq
        · by_cases hj' : j = q + 1
          · subst hj'
            obtain rfl : i = p := by omega
            have e := evaluate_ι a h x (((chains R X).d (q + 1) q).hom y)
            exact (congrArg _ (e.trans ((congrArg (· • x) congr($ha y)).trans
              (zero_smul _ _)))).trans (smul_zero _)
          · rw [evaluate_ι_of_ne a h (by omega), smul_zero]
        · rw [map_zero, smul_zero]
  exact congr(ModuleCat.Hom.hom $e t)

/-- The **cap product by a diagonal approximation**: `a ∩ z = E(a ⊗ τ(z))`. -/
def capBy (τ : TopCat.DiagonalApproximation R) (p : ℕ) (a : (chains R X).X q →ₗ[R] R) :
    (chains R X).X (p + q) →ₗ[R] (chains R X).X p :=
  evaluate a rfl ∘ₗ ((τ.app X).f (p + q)).hom

/-- The cap products of a cocycle with a cycle by two diagonal approximations differ by a
boundary. -/
theorem exists_d_eq_capBy_sub (τ τ' : TopCat.DiagonalApproximation R)
    (a : (chains R X).X q →ₗ[R] R) (ha : a ∘ₗ ((chains R X).d (q + 1) q).hom = 0)
    (z : (chains R X).X (p + q)) (hz : ((chains R X).d (p + q) (p + q - 1)).hom z = 0) :
    ∃ s, ((chains R X).d (p + 1) p).hom s = capBy τ p a z - capBy τ' p a z := by
  obtain ⟨t, ht⟩ := exists_d_eq_sub τ τ' z hz
  refine ⟨evaluate a (show p + 1 + q = p + q + 1 by omega) t, ?_⟩
  rw [← evaluate_d a ha rfl, ht, map_sub]
  rfl

open HT.Witnesses.AlgebraicTopology.SingularHomology in
open CrossProduct in
/-- The elementary tensor of two simplices. -/
theorem T_one {i j : ℕ} (h : i + j = n) (σ : (TopCat.toSSet.obj X) _⦋i⦌)
    (σ' : (TopCat.toSSet.obj X) _⦋j⦌) :
    (T R n σ σ').hom 1 = (HomologicalComplex.ιTensorObj (chains R X) (chains R X) i j n h).hom
      (simplexChain R σ ⊗ₜ simplexChain R σ') := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ i j n h]
  rfl

open HT.Witnesses.AlgebraicTopology.SingularHomology in
open CrossProduct in
/-- A linear map that vanishes on all summands but one sees of the diagonal approximation of
Alexander and Whitney the front face and the back face of the simplex. -/
theorem apply_awDiagonal {M : Type*} [AddCommGroup M] [Module R M]
    (f : (square R X).X (p + q) →ₗ[R] M)
    (hf : ∀ (i j : ℕ) (h : i + j = p + q) x y, j ≠ q →
      f ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) i j (p + q) h).hom
        (x ⊗ₜ y)) = 0)
    (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    f ((((awDiagonal R).app X).f (p + q)).hom (simplexChain R σ)) =
      f ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) p q (p + q) rfl).hom
        (simplexChain R ((TopCat.toSSet.obj X).map (front p (p + q)).op σ) ⊗ₜ
          simplexChain R ((TopCat.toSSet.obj X).map (back q (p + q)).op σ))) := by
  let K := TopCat.toSSet.obj X
  let g (i : ℕ) : (square R X).X (p + q) := (T R (p + q) (K.map (front i (p + q)).op σ)
    (K.map (back (p + q - i) (p + q)).op σ)).hom 1
  have e : (((awDiagonal R).app X).f (p + q)).hom (simplexChain R σ) =
      ∑ i ∈ Finset.range (p + q + 1), g i := by
    refine (congrArg (((alexanderWhitney R).app X X).f (p + q)).hom (chainComplexMap_simplexChain R
      (TopCat.toSSet.map (CrossProduct.diag X)) σ)).trans ?_
    refine congr(ModuleCat.Hom.hom $(ι_awHom_f (R := R) (TopCat.toSSet.map (prl X X))
      (TopCat.toSSet.map (prr X X)) ((TopCat.toSSet.map (CrossProduct.diag X)).app _ σ)) 1).trans ?_
    rw [awF, ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  refine (congrArg f e).trans ?_
  rw [map_sum, Finset.sum_eq_single p]
  · have key (j : ℕ) (hj : j = q) : f ((T R (p + q) (K.map (front p (p + q)).op σ)
        (K.map (back j (p + q)).op σ)).hom 1 : (square R X).X (p + q)) =
        f ((HomologicalComplex.ιTensorObj (chains R X) (chains R X) p q (p + q) rfl).hom
          (simplexChain R (K.map (front p (p + q)).op σ) ⊗ₜ
            simplexChain R (K.map (back q (p + q)).op σ))) := by
      subst hj
      exact congrArg f (T_one rfl _ _)
    exact key _ (by omega)
  · intro i hi hp
    have hi' := Finset.mem_range.1 hi
    exact (congrArg f (T_one (by omega) _ _)).trans (hf _ _ (by omega) _ _ (by omega))
  · intro hp
    exact absurd (Finset.mem_range.2 (by omega)) hp

open HT.Witnesses.AlgebraicTopology.SingularHomology in
open CrossProduct in
/-- For the diagonal approximation of Alexander and Whitney the cap product of a simplex is its
front face, with the value of the cochain on the back face. -/
theorem capBy_awDiagonal (a : (chains R X).X q →ₗ[R] R) (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    capBy (awDiagonal R) p a (simplexChain R σ) =
      a (simplexChain R ((TopCat.toSSet.obj X).map (back q (p + q)).op σ)) •
        simplexChain R ((TopCat.toSSet.obj X).map (front p (p + q)).op σ) :=
  (apply_awDiagonal _ (fun _ _ h x y hj => evaluate_ι_of_ne a rfl hj h x y) σ).trans
    (evaluate_ι a rfl _ _)

variable (R X n) in
/-- The chains as finitely supported functions on the simplices. -/
def toChains : ((TopCat.toSSet.obj X) _⦋n⦌ →₀ R) ≃ₗ[R] (chains R X).X n :=
  LinearEquiv.ofLinearMap (Finsupp.linearCombination R (simplexChain R))
    (chainLift R fun σ => Finsupp.single σ 1)
    (singular_ext fun σ => by
      refine (congrArg (Finsupp.linearCombination R (simplexChain R))
        (chainLift_simplexChain R _ σ)).trans ?_
      exact (Finsupp.linearCombination_single R 1 σ).trans (one_smul R _))
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring <| by
      refine (congrArg (chainLift R fun σ => Finsupp.single σ 1)
        ((Finsupp.linearCombination_single R 1 σ).trans (one_smul R _))).trans ?_
      exact chainLift_simplexChain R _ σ)

/-- The chain of a simplex as a function. -/
theorem toChains_single (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    toChains R X n (Finsupp.single σ 1) = simplexChain R σ :=
  (Finsupp.linearCombination_single R 1 σ).trans (one_smul R _)

section Integral

open AlgebraicTopology

variable {Y : Type} [TopologicalSpace Y]

/-- The boundary of chains as finitely supported functions. -/
theorem d_toChains (μ : singularChain Y (n + 1)) :
    ((chains ℤ (TopCat.of Y)).d (n + 1) n).hom (toChains ℤ (TopCat.of Y) (n + 1) μ) =
      toChains ℤ (TopCat.of Y) n (singularChainBoundary Y (n + 1) μ) := by
  have e : (((chains ℤ (TopCat.of Y)).d (n + 1) n).hom.toAddMonoidHom.comp
      (toChains ℤ (TopCat.of Y) (n + 1)).toAddEquiv.toAddMonoidHom) =
      (toChains ℤ (TopCat.of Y) n).toAddEquiv.toAddMonoidHom.comp
        (singularChainBoundary Y (n + 1)).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    refine (congrArg ((chains ℤ (TopCat.of Y)).d (n + 1) n).hom (toChains_single σ)).trans ?_
    refine (d_simplexChain ℤ σ).trans ?_
    refine Eq.trans ?_ (congrArg (toChains ℤ (TopCat.of Y) n)
      (singularChainBoundary_single_succ n σ 1)).symm
    refine Eq.trans ?_ (map_sum (toChains ℤ (TopCat.of Y) n) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ ((toChains ℤ (TopCat.of Y) n).toAddEquiv.toAddMonoidHom.map_zsmul _ _).symm
    exact congrArg _ (toChains_single _).symm
  exact congr($e μ)

/-- The cap product by a diagonal approximation, of a cochain with a finitely supported chain. -/
def capChainBy (τ : TopCat.DiagonalApproximation ℤ) (p : ℕ) (α : singularCochain Y ℤ q)
    (μ : singularChain Y (p + q)) : singularChain Y p :=
  (toChains ℤ (TopCat.of Y) p).symm (capBy τ p (chainLift ℤ α) (toChains ℤ (TopCat.of Y) (p + q) μ))

open HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct in
/-- The two forms of the inclusion of the back face. -/
theorem back_eq_backFace (p q : ℕ) : back q (p + q) = backFace q (p + q) := by
  ext i
  have := i.isLt
  show min (i.val + (p + q - q)) (p + q) = p + q - (q - i.val)
  omega

open HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct in
/-- The cap product by the diagonal approximation of Alexander and Whitney. -/
theorem capChainBy_awDiagonal (α : singularCochain Y ℤ q) (μ : singularChain Y (p + q)) :
    capChainBy (awDiagonal ℤ) p α μ = capChain p q (p + q) α μ := by
  have e : (toChains ℤ (TopCat.of Y) p).symm.toAddEquiv.toAddMonoidHom.comp
      ((capBy (awDiagonal ℤ) p (chainLift ℤ α)).toAddMonoidHom.comp
        (toChains ℤ (TopCat.of Y) (p + q)).toAddEquiv.toAddMonoidHom) =
      (capChain p q (p + q) α).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun σ => AddMonoidHom.ext_int ?_
    refine (congrArg (fun z => (toChains ℤ (TopCat.of Y) p).symm
      (capBy (awDiagonal ℤ) p (chainLift ℤ α) z)) (toChains_single σ)).trans ?_
    refine (congrArg (toChains ℤ (TopCat.of Y) p).symm (capBy_awDiagonal _ σ)).trans ?_
    refine ((toChains ℤ (TopCat.of Y) p).symm.map_smul _ _).trans ?_
    refine (congrArg₂ (· • ·) (chainLift_simplexChain ℤ α _)
      ((LinearEquiv.symm_apply_eq _).2 (toChains_single _).symm)).trans ?_
    refine Eq.trans ?_ (Finsupp.linearCombination_single ℤ 1 σ).symm
    rw [one_smul, Finsupp.smul_single, smul_eq_mul, mul_one, back_eq_backFace]
    rfl
  exact congr($e μ)

/-- A cocycle vanishes on boundaries. -/
theorem chainLift_comp_d (α : singularCochain Y ℤ q) (hα : singularCoboundary ℤ Y ℤ q α = 0) :
    chainLift ℤ α ∘ₗ ((chains ℤ (TopCat.of Y)).d (q + 1) q).hom = 0 := by
  refine singular_ext fun σ => ?_
  refine (congrArg (chainLift ℤ α) (d_simplexChain ℤ σ)).trans ?_
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (show ∑ i : Fin (q + 2),
    (-1 : ℤ) ^ (i : ℕ) • α ((TopCat.toSSet.obj (TopCat.of Y)).δ i σ) = 0 from congr($hα σ))
  exact ((chainLift ℤ α).toAddMonoidHom.map_zsmul _ _).trans
    (congrArg _ (chainLift_simplexChain ℤ α _))

/-- A cycle as a chain of the complex. -/
theorem d_toChains_eq_zero (μ : singularChain Y n) (hμ : singularChainBoundary Y n μ = 0) :
    ((chains ℤ (TopCat.of Y)).d n (n - 1)).hom (toChains ℤ (TopCat.of Y) n μ) = 0 := by
  cases n with
  | zero =>
    rw [(chains ℤ (TopCat.of Y)).shape 0 (0 - 1) (by simp)]
    rfl
  | succ n => exact (d_toChains μ).trans ((congrArg _ hμ).trans (map_zero _))

/-- The cap products of a cocycle with a cycle by any diagonal approximation and by that of
Alexander and Whitney differ by a boundary. -/
theorem exists_boundary_eq_sub (τ : TopCat.DiagonalApproximation ℤ) (α : singularCochain Y ℤ q)
    (hα : singularCoboundary ℤ Y ℤ q α = 0) (μ : singularChain Y (p + q))
    (hμ : singularChainBoundary Y (p + q) μ = 0) :
    ∃ β, singularChainBoundary Y (p + 1) β = capChainBy τ p α μ - capChain p q (p + q) α μ := by
  obtain ⟨s, hs⟩ := exists_d_eq_capBy_sub τ
    (HT.Witnesses.AlgebraicTopology.SingularHomology.CrossProduct.awDiagonal ℤ) _
    (chainLift_comp_d α hα) _ (d_toChains_eq_zero μ hμ)
  refine ⟨(toChains ℤ (TopCat.of Y) (p + 1)).symm s, (toChains ℤ (TopCat.of Y) p).injective ?_⟩
  rw [← capChainBy_awDiagonal]
  refine (d_toChains _).symm.trans ?_
  rw [LinearEquiv.apply_symm_apply, hs, map_sub, capChainBy, capChainBy,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The cap product by a diagonal approximation, of a cocycle with a cycle, is a cycle in the class
of the cap product. -/
theorem cycleClass_capChainBy (τ : TopCat.DiagonalApproximation ℤ) (α : singularCochain Y ℤ q)
    (hα : singularCoboundary ℤ Y ℤ q α = 0) (μ : singularChain Y (p + q))
    (hμ : singularChainBoundary Y (p + q) μ = 0) :
    singularChainBoundary Y p (capChainBy τ p α μ) = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ Y) p
          ((singularChainLinearEquivFinsupp ℤ Y p).symm (capChainBy τ p α μ)) =
        cycleClass ℤ (singularChainComplexB ℤ Y) p
          ((singularChainLinearEquivFinsupp ℤ Y p).symm (capChain p q (p + q) α μ)) := by
  obtain ⟨β, hβ⟩ := exists_boundary_eq_sub τ α hα μ hμ
  have h1 := singularChainBoundary_capChain_eq_zero p q (p + q) rfl α hα μ hμ
  have h2 : singularChainBoundary Y p (capChainBy τ p α μ) = 0 := by
    rw [← sub_add_cancel (capChainBy τ p α μ) (capChain p q (p + q) α μ), ← hβ, map_add, h1,
      add_zero]
    cases p with
    | zero => rfl
    | succ p =>
      refine (toChains ℤ (TopCat.of Y) p).injective ?_
      refine (d_toChains _).symm.trans ((congrArg _ (d_toChains β).symm).trans ?_)
      rw [map_zero]
      exact congr(ModuleCat.Hom.hom $((chains ℤ (TopCat.of Y)).d_comp_d (p + 2) (p + 1) p)
        (toChains ℤ (TopCat.of Y) (p + 2) β))
  exact ⟨h2, (cycleClass_symm_eq_iff _ _ h2 h1).2 ⟨β, hβ⟩⟩

/-- The chain of an element of the cycles has no boundary. -/
theorem boundary_iCycles (c : (singularChainComplexB ℤ Y).cycles n) :
    singularChainBoundary Y n (singularChainLinearEquivFinsupp ℤ Y n
      (((singularChainComplexB ℤ Y).iCycles n).hom c)) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := Y) n) _).trans ?_
    refine (congrArg (singularChainLinearEquivFinsupp ℤ Y n) ?_).trans (map_zero _)
    exact congr(ModuleCat.Hom.hom $((singularChainComplexB ℤ Y).iCycles_d (n + 1) n) c)

/-- **The cap product of the page.** By any diagonal approximation `τ` the class `γ ∩ w` is that of
`E(α ⊗ τ(μ))`, for a cocycle `α` in `γ` and a cycle `μ` in `w`. -/
theorem isCapProduct_iff (τ : TopCat.DiagonalApproximation ℤ) (γ : singularCohomologyB ℤ Y ℤ q)
    (w : (singularHomologyB ℤ (p + q)).obj (TopCat.of Y))
    (y : (singularHomologyB ℤ p).obj (TopCat.of Y)) :
    IsCapProduct γ w y ↔
      ∃ (α : singularCocyclesB ℤ Y ℤ q) (c : (singularChainComplexB ℤ Y).cycles (p + q)),
        Submodule.Quotient.mk α = γ ∧ ((singularChainComplexB ℤ Y).homologyπ (p + q)).hom c = w ∧
        y = cycleClass ℤ (singularChainComplexB ℤ Y) p
          ((singularChainLinearEquivFinsupp ℤ Y p).symm (capChainBy τ p α
            (singularChainLinearEquivFinsupp ℤ Y (p + q)
              (((singularChainComplexB ℤ Y).iCycles (p + q)).hom c)))) := by
  refine exists_congr fun α => exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have e := (cycleClass_capChainBy τ α (mem_singularCocycles.1 α.2) _ (boundary_iCycles c)).2
  exact ⟨fun h => h.trans e.symm, fun h => h.trans e⟩

end Integral

end Checks.DiagonalApproximation
