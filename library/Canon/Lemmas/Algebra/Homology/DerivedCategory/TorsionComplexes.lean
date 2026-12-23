import Canon.Lemmas.Algebra.Homology.DerivedCategory.PresentedAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization

/-!
# Maps out of torsion complexes

Let `r` be an element of a ring whose powers can be moved to the right of every element, such as a
function in a ring of differential operators. There are no maps in the derived category from a
complex whose cohomology is killed by powers of `r` to one on whose cohomology `r` is invertible.

## Main definitions and results

* `DerivedCategory.torsionComplexes`: the complexes whose cohomology is killed by powers of `r`.
* `DerivedCategory.eq_zero_of_torsionComplexes`: maps out of them.
* `DerivedCategory.bijective_smul_single`: modules on which `r` is invertible, as complexes.
-/

noncomputable section

universe u

open CategoryTheory Category Limits MulOpposite Pretriangulated Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open scoped ZeroObject

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)] (r : R)

/-- The complexes whose cohomology consists of elements killed by powers of `r`. -/
def torsionComplexes : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun N =>
  ∀ (i : ℤ) (x : (homologyFunctor (ModuleCat.{u} R) i).obj N), ∃ q : ℕ, r ^ q • x = 0

instance : (torsionComplexes r).IsClosedUnderIsomorphisms where
  of_iso {N N'} e hN i x := by
    obtain ⟨q, hq⟩ := hN i ((homologyFunctor (ModuleCat.{u} R) i).map e.inv x)
    have h : (homologyFunctor (ModuleCat.{u} R) i).map e.hom
        ((homologyFunctor (ModuleCat.{u} R) i).map e.inv x) = x :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (((homologyFunctor (ModuleCat.{u} R) i).mapIso e).inv_hom_id)) x
    exact ⟨q, by rw [← h, ← map_smul, hq, map_zero]⟩

instance : (torsionComplexes r).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i x => ⟨0, by
    have := ModuleCat.subsingleton_of_isZero ((homologyFunctor (ModuleCat.{u} R) i).map_isZero
      (isZero_zero _))
    exact Subsingleton.elim _ _⟩⟩
  isStableUnderShiftBy n :=
    { le_shift := fun N hN i x => by
        let e := (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app
          N).toLinearEquiv
        obtain ⟨q, hq⟩ := hN (n + i) (e x)
        exact ⟨q, e.injective ((map_smul e _ _).trans (hq.trans (map_zero e).symm))⟩ }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun i x => by
    obtain ⟨q, hq⟩ := h₃ i ((homologyFunctor (ModuleCat.{u} R) i).map T.mor₂ x)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (HomologySequence.exact₂ T hT i)
      (r ^ q • x) ((map_smul _ _ _).trans hq)
    obtain ⟨p, hp⟩ := h₁ i y
    refine ⟨p + q, ?_⟩
    rw [pow_add, mul_smul, ← hy]
    exact (map_smul _ _ _).symm.trans ((congrArg _ hp).trans (map_zero _))

instance (J : Type u) : (torsionComplexes r).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun N ⟨p⟩ i x => by
    let H := homologyFunctor (ModuleCat.{u} R) i
    let S : Submodule R (H.obj N) := ⨆ j : Discrete J, LinearMap.range (H.map (p.ι.app j)).hom
    have hS : ModuleCat.ofHom S.mkQ = 0 :=
      (isColimitOfPreserves H p.isColimit).hom_ext fun j => by
        rw [comp_zero]
        exact ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_iSup_of_mem j ⟨y, rfl⟩))
    have hx : x ∈ S := (Submodule.Quotient.mk_eq_zero S).1
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hS) x)
    refine Submodule.iSup_induction _ (motive := fun x => ∃ q : ℕ, r ^ q • x = 0) hx ?_
      ⟨0, smul_zero _⟩ ?_
    · rintro j _ ⟨y, rfl⟩
      obtain ⟨q, hq⟩ := p.prop_diag_obj j i y
      exact ⟨q, (map_smul _ _ _).symm.trans ((congrArg _ hq).trans (map_zero _))⟩
    · rintro x y ⟨q, hq⟩ ⟨q', hq'⟩
      refine ⟨q + q', ?_⟩
      rw [smul_add, pow_add, mul_smul _ _ y, hq', smul_zero, add_zero,
        ((Commute.refl r).pow_pow q q').eq, mul_smul, hq, smul_zero]⟩

/-- Right multiplication by `r` on the free module. -/
private abbrev rightMul : freeObject R ⟶ freeObject R :=
  (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))

variable {r}

/-- An object concentrated in one degree has no cohomology in the others. -/
private theorem subsingleton_homology_single (M : ModuleCat.{u} R) {i n : ℤ} (hi : i ≠ n) :
    Subsingleton ((homologyFunctor (ModuleCat.{u} R) i).obj ((singleFunctor _ n).obj M)) := by
  apply ModuleCat.subsingleton_of_isZero
  obtain hn | hn := lt_or_gt_of_ne hi
  · exact (isGE_iff _ n).1 inferInstance i hn
  · exact (isLE_iff _ n).1 inferInstance i hn

/-- The kernel and the cokernel of right multiplication by `r` are killed by powers of `r`. -/
private theorem exists_pow_smul (hr : ∀ P : R, ∃ q : ℕ, (∃ Q, r ^ q * P = Q * r) ∧
    (P * r = 0 → r ^ q * P = 0)) (i : ℤ)
    (y : (homologyFunctor (ModuleCat.{u} R) i).obj (freeObject R)) : ∃ q : ℕ,
    (∃ y', (homologyFunctor (ModuleCat.{u} R) i).map (rightMul r) y' = r ^ q • y) ∧
      ((homologyFunctor (ModuleCat.{u} R) i).map (rightMul r) y = 0 → r ^ q • y = 0) := by
  by_cases hi : i = 0
  · subst hi
    let e : (homologyFunctor (ModuleCat.{u} R) 0).obj (freeObject R) ≃ₗ[R] R :=
      (singleHomologyIso (ModuleCat.of R R)).toLinearEquiv
    have he (P : R) : (homologyFunctor (ModuleCat.{u} R) 0).map (rightMul r) (e.symm P) =
        e.symm (P * r) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (singleHomologyIso_inv_naturality (FilteredAlgebra.rightScalar (op r)))) P).symm
    obtain ⟨P, rfl⟩ := e.symm.surjective y
    obtain ⟨q, ⟨Q, hQ⟩, h⟩ := hr P
    refine ⟨q, ⟨e.symm Q, by rw [he, ← hQ, ← smul_eq_mul, map_smul]⟩, fun hy => ?_⟩
    rw [he, map_eq_zero_iff _ e.symm.injective] at hy
    rw [← map_smul, smul_eq_mul, h hy, map_zero]
  · have := subsingleton_homology_single (ModuleCat.of R R) hi
    exact ⟨0, ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- Maps out of a shift are maps into the opposite shift. -/
private theorem forall_shift_eq_zero_iff {K Z : DerivedCategory (ModuleCat.{u} R)} (n : ℤ) :
    (∀ f : K⟦n⟧ ⟶ Z, f = 0) ↔ ∀ f : K ⟶ Z⟦-n⟧, f = 0 := by
  let e := (shiftEquiv (DerivedCategory (ModuleCat.{u} R)) n).toAdjunction.homEquiv K Z
  have h0 : e 0 = 0 := by
    rw [Adjunction.homEquiv_unit]
    exact (congrArg _ (Functor.map_zero _ _ _)).trans comp_zero
  exact ⟨fun h f => (e.apply_symm_apply f).symm.trans ((congrArg e (h _)).trans h0),
    fun h f => e.injective ((h _).trans h0.symm)⟩

omit [HasDerivedCategory.{u} (ModuleCat.{u} R)] in
/-- The element `r` is invertible on isomorphic modules. -/
private theorem bijective_smul_of_equiv {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (h : Function.Bijective fun x : M' => r • x) : Function.Bijective fun x : M => r • x := by
  refine ⟨fun x y hxy => e.injective (h.1 ?_), fun y => ?_⟩
  · exact (map_smul e r x).symm.trans ((congrArg e hxy).trans (map_smul e r y))
  · obtain ⟨x, hx⟩ := h.2 (e y)
    exact ⟨e.symm x, (map_smul e.symm r x).symm.trans
      ((congrArg e.symm hx).trans (e.symm_apply_apply y))⟩

/-- A module on which `r` is invertible, as a complex. -/
theorem bijective_smul_single {M : ModuleCat.{u} R} (h : Function.Bijective fun x : M => r • x)
    (n i : ℤ) : Function.Bijective fun x :
      (homologyFunctor (ModuleCat.{u} R) i).obj ((singleFunctor _ n).obj M) => r • x := by
  by_cases hi : i = n
  · subst hi
    exact bijective_smul_of_equiv
      ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) i).app M).toLinearEquiv h
  · have := subsingleton_homology_single M hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩

/-- **There are no maps from a torsion complex** to a complex on whose cohomology `r` is
invertible. -/
theorem eq_zero_of_torsionComplexes (hr : ∀ P : R, ∃ q : ℕ, (∃ Q, r ^ q * P = Q * r) ∧
    (P * r = 0 → r ^ q * P = 0)) {N Z : DerivedCategory (ModuleCat.{u} R)}
    (hN : torsionComplexes r N)
    (hZ : ∀ i, Function.Bijective fun x : (homologyFunctor (ModuleCat.{u} R) i).obj Z => r • x)
    (f : N ⟶ Z) : f = 0 := by
  let H := homologyFunctor (ModuleCat.{u} R)
  have hshift {Z : DerivedCategory (ModuleCat.{u} R)}
      (hZ : ∀ i, Function.Bijective fun x : (H i).obj Z => r • x) (n i : ℤ) :
      Function.Bijective fun x : (H i).obj (Z⟦n⟧) => r • x :=
    bijective_smul_of_equiv (((H 0).shiftIso n i (n + i) rfl).app Z).toLinearEquiv (hZ (n + i))
  obtain ⟨K, g, δ, hT⟩ := distinguished_cocone_triangle (rightMul r)
  have h0 : rightMul r ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hK : torsionComplexes r K := fun i x => by
    let d := HomologySequence.δ (Triangle.mk (rightMul r) g δ) i (i + 1) rfl
    obtain ⟨q, -, hq⟩ := exists_pow_smul hr (i + 1) (d x)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (HomologySequence.exact₃ _ hT i (i + 1) rfl) (r ^ q • x) ((map_smul d.hom _ _).trans
        (hq (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (HomologySequence.δ_comp _ hT i (i + 1) rfl)) x)))
    obtain ⟨p, ⟨z, hz⟩, -⟩ := exists_pow_smul hr i y
    have h1 : (H i).map (rightMul r) ≫ (H i).map g = 0 := by
      rw [← Functor.map_comp, h0, Functor.map_zero]
    refine ⟨p + q, ?_⟩
    rw [pow_add, mul_smul, ← hy]
    exact (map_smul ((H i).map g).hom (r ^ p) y).symm.trans ((congrArg ((H i).map g).hom
      hz.symm).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) z))
  have hK' : factorsFiniteSums.{u} _ K :=
    (factorsFiniteSums.{u} _).ext_of_isTriangulatedClosed₃ _ hT factorsFiniteSums_free
      factorsFiniteSums_free
  have h1 {Z : DerivedCategory (ModuleCat.{u} R)}
      (hZ : ∀ i, Function.Bijective fun x : (H i).obj Z => r • x) (f : K ⟶ Z) : f = 0 := by
    have h2 : g ≫ f = 0 := (zeroClass Z).injective ((hZ 0).1 (by
      beta_reduce
      rw [← zeroClass_rightScalar, reassoc_of% h0, zero_comp, map_zero, smul_zero]))
    obtain ⟨h, rfl⟩ := Triangle.yoneda_exact₃ _ hT f h2
    let adj := (shiftEquiv (DerivedCategory (ModuleCat.{u} R)) (1 : ℤ)).toAdjunction
    obtain ⟨x, hx⟩ := (hshift hZ (-1) 0).2 (zeroClass _ (adj.homEquiv _ _ h))
    obtain ⟨h', rfl⟩ := (zeroClass _).surjective x
    have h3 : h = (rightMul r)⟦(1 : ℤ)⟧' ≫ (adj.homEquiv _ _).symm h' := by
      refine (adj.homEquiv _ _).injective ((zeroClass _).injective (hx.symm.trans ?_))
      refine (zeroClass_rightScalar r h').symm.trans (congrArg _ ?_)
      exact ((adj.homEquiv_naturality_left (rightMul r) _).trans
        (congrArg (rightMul r ≫ ·) ((adj.homEquiv _ _).apply_symm_apply h'))).symm
    have h4 : δ ≫ (rightMul r)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    exact (congrArg (δ ≫ ·) h3).trans ((assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h4).trans zero_comp))
  have h2 : torsionComplexes r ≤ localizing fun _ : PUnit.{u + 1} => K :=
    le_localizing _ (fun _ => hK') _ (fun _ => hK) fun Z hZ h => by
      refine isZero_of_free_shift fun n => (forall_shift_eq_zero_iff n).2 fun f => ?_
      have h3 := (forall_shift_eq_zero_iff n).1 (h ⟨⟩ n)
      have h4 (f : freeObject R ⟶ Z⟦-n⟧) (hf : rightMul r ≫ f = 0) : f = 0 := by
        obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ hT f hf
        exact hh.trans ((congrArg (g ≫ ·) (h3 h)).trans comp_zero)
      obtain ⟨q, hq⟩ := (torsionComplexes r).le_shift (-n) _ hZ 0 (zeroClass _ f)
      induction q generalizing f with
      | zero =>
        rw [pow_zero, one_smul, ← map_zero (zeroClass _)] at hq
        exact (zeroClass _).injective hq
      | succ q ih =>
        refine h4 f (ih _ ?_)
        rwa [zeroClass_rightScalar, ← mul_smul, ← pow_succ]
  exact (rightOrthogonal_localizing_iff (fun _ : PUnit.{u + 1} => K) Z).2
    (fun _ n => (forall_shift_eq_zero_iff n).2 (h1 (hshift hZ (-n)))) f (h2 _ hN)

end DerivedCategory
