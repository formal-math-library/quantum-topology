/-
The additive formal group of a module.
-/
import Canon.AlgebraicTopology.Chromatic.CoordinateLaw
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The additive formal group of a module

For a module `L` over `R` let `G` be the functor that sends an algebra `B` to the additive group of
the linear maps `L → B` with nilpotent values.  Over an algebra `S` over which `L` becomes free of
rank one, `G` has a coordinate, and its law is the additive one.
-/

noncomputable section

universe u

open CategoryTheory FormalGroup TensorProduct

namespace ComplementaryLemmas.Landweber

/-- The additive group of the linear maps with nilpotent values from a module to an algebra. -/
def nilpotentHom (R L B : Type*) [CommRing R] [AddCommGroup L] [Module R L] [CommRing B]
    [Algebra R B] : AddSubgroup (L →ₗ[R] B) where
  carrier := {h | ∀ x, IsNilpotent (h x)}
  zero_mem' _ := IsNilpotent.zero
  add_mem' hf hg x := (Commute.all _ _).isNilpotent_add (hf x) (hg x)
  neg_mem' hf x := (hf x).neg

/-- The formal group of a module `L`: the functor that sends an algebra to the additive group of the
linear maps from `L` to it with nilpotent values. -/
def nilpotentHomFunctor (R : CommRingCat.{u}) (L : Type u) [AddCommGroup L] [Module R L] :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (nilpotentHom R L B)
  map f := AddCommGrpCat.ofHom
    { toFun h := ⟨f.hom.toLinearMap ∘ₗ h.1, fun x ↦ (h.2 x).map f.hom⟩
      map_zero' := Subtype.ext (LinearMap.ext fun _ ↦ map_zero f.hom)
      map_add' h h' := Subtype.ext (LinearMap.ext fun x ↦ map_add f.hom (h.1 x) (h'.1 x)) }

section Values

variable {S : Type u} {B : Type*} [CommRing S] [CommRing B] [Algebra S B]

/-- A formal group law adds two elements at which its terms of higher degree vanish. -/
theorem evalNilpotent_eq_add (F : FormalGroup S) (x y : B)
    (h : ∀ d : Fin 2 →₀ ℕ, d ≠ Finsupp.single 0 1 → d ≠ Finsupp.single 1 1 →
      algebraMap S B (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1) = 0) :
    F.evalNilpotent x y = x + y := by
  classical
  have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  rw [evalNilpotent, finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 1 1})
    _ fun d hd ↦ ?_, Finset.sum_pair hne, F.lin_coeff_X, F.lin_coeff_Y]
  · simp
  · by_contra hd'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hd'
    exact hd (h d hd'.1 hd'.2)

/-- The additive law adds nilpotent elements. -/
theorem additive_add_val (x y : (𝔾ₐ : FormalGroup S).NilpotentPoint B) :
    (x + y).1 = x.1 + y.1 := by
  refine evalNilpotent_eq_add _ _ _ fun d h0 h1 ↦ ?_
  rw [𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_neg h0,
    if_neg h1, _root_.add_zero, map_zero, zero_mul]

end Values

section Free

variable {R L : Type*} {S : Type u} {B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [CommRing S] [Algebra R S] [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- The linear extension of a map with nilpotent values has nilpotent values. -/
theorem isNilpotent_liftBaseChange {h : L →ₗ[R] B} (hh : ∀ x, IsNilpotent (h x)) (t : S ⊗[R] L) :
    IsNilpotent (h.liftBaseChange S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    rw [LinearMap.liftBaseChange_tmul]
    exact (hh x).smul s
  | add t t' ht ht' =>
    rw [map_add]
    exact (Commute.all _ _).isNilpotent_add ht ht'

/-- Over an algebra `S` over which the module becomes free of rank one, the linear maps with
nilpotent values are the nilpotent elements, with the additive law. -/
def nilpotentHomEquiv (e : S ⊗[R] L ≃ₗ[S] S) :
    nilpotentHom R L B ≃+ (𝔾ₐ : FormalGroup S).NilpotentPoint B where
  toFun h := ⟨h.1.liftBaseChange S (e.symm 1), isNilpotent_liftBaseChange h.2 _⟩
  invFun b := ⟨(LinearMap.liftBaseChangeEquiv S).symm (LinearMap.toSpanSingleton S B b.1 ∘ₗ e),
    fun x ↦ b.2.smul (e (1 ⊗ₜ x))⟩
  left_inv h := Subtype.ext (LinearMap.ext fun x ↦ by
    change e (1 ⊗ₜ x) • h.1.liftBaseChange S (e.symm 1) = h.1 x
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply,
      LinearMap.liftBaseChange_tmul, one_smul])
  right_inv b := Subtype.ext (by
    change LinearMap.liftBaseChangeEquiv S ((LinearMap.liftBaseChangeEquiv S).symm
      (LinearMap.toSpanSingleton S B b.1 ∘ₗ e.toLinearMap)) (e.symm 1) = b.1
    rw [LinearEquiv.apply_symm_apply]
    simp)
  map_add' h h' := Subtype.ext (by
    refine Eq.trans ?_ (additive_add_val _ _).symm
    exact LinearMap.congr_fun (map_add (LinearMap.liftBaseChangeEquiv S) h.1 h'.1) (e.symm 1))

end Free

/-- Over an algebra `S` over which the module `L` becomes free of rank one, the formal group of `L`
has a coordinate, whose formal group law is the additive one. -/
theorem hasCoordinateLaw_nilpotentHomFunctor {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (L : Type u) [AddCommGroup L] [Module R L] (e : S ⊗[R] L ≃ₗ[S] S) :
    HasCoordinateLaw (CommRingCat.ofHom (algebraMap R S)) (nilpotentHomFunctor (.of R) L)
      ⟨𝔾ₐ⟩ := by
  let r := restrictCommAlg (CommRingCat.ofHom (algebraMap R S))
  let _ (B : CommAlgCat.{u} S) : Algebra S (r.obj B) := B.algebra
  have _ (B : CommAlgCat.{u} S) : IsScalarTower R S (r.obj B) := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨NatIso.ofComponents
    (fun B ↦ (nilpotentHomEquiv (R := R) (L := L) (B := r.obj B) e).toAddMonCatIso)
    fun {B C} f ↦ ?_⟩
  ext h
  refine Subtype.ext ?_
  let f' : r.obj B →ₐ[S] r.obj C := f.hom
  exact (LinearMap.congr_fun (LinearMap.liftBaseChange_comp S h.1 f'.toLinearMap) (e.symm 1)).symm

end ComplementaryLemmas.Landweber
