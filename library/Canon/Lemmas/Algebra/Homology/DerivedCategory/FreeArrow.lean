import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Maps out of a cyclic module with a free presentation

An element of a module is an arrow out of the free module. If a module `X` is the cokernel of
right multiplication by `d`, injective, then the arrows from `X` to the first translate of a
module `M` are `M ⧸ d M`, and to no other translate when `d` is injective on `M`.

## Main definitions and results

* `DerivedCategory.freeArrow`: elements as arrows.
* `DerivedCategory.extArrow`, `DerivedCategory.surjective_extArrow`,
  `DerivedCategory.extArrow_eq_zero_iff`: the arrows to the first translate.
* `DerivedCategory.presented_shift_hom_eq_zero`: the vanishing.
-/

noncomputable section

open CategoryTheory Category Limits MulOpposite Pretriangulated

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The arrows out of the free module given by the elements of a module. -/
def freeArrow (M : ModuleCat.{u} R) : M ≃+ (freeObject R ⟶ (singleFunctor _ 0).obj M) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun m => (singleFunctor _ 0).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)))
      fun m m' => by
        rw [← Functor.map_add]
        exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun r => smul_add r m m')))
    ⟨fun m m' h => by
      have h' := (singleFunctor _ 0).map_injective h
      simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') (1 : R),
    fun f => by
      obtain ⟨g, rfl⟩ := (singleFunctor (ModuleCat.{u} R) 0).map_surjective f
      exact ⟨g.hom (1 : R), congrArg (singleFunctor _ 0).map
        (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _)))⟩⟩

theorem freeArrow_comp_map {M N : ModuleCat.{u} R} (f : M ⟶ N) (m : M) :
    freeArrow M m ≫ (singleFunctor _ 0).map f = freeArrow N (f.hom m) := by
  refine ((singleFunctor _ 0).map_comp _ _).symm.trans (congrArg (singleFunctor _ 0).map ?_)
  exact ModuleCat.hom_ext (LinearMap.ext fun r => f.hom.map_smul r m)

theorem map_rightScalar_comp_freeArrow {M : ModuleCat.{u} R} (r : R) (m : M) :
    (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)) ≫ freeArrow M m =
      freeArrow M (r • m) := by
  refine ((singleFunctor _ 0).map_comp _ _).symm.trans (congrArg (singleFunctor _ 0).map ?_)
  exact ModuleCat.hom_ext (LinearMap.ext fun x => mul_smul x r m)

section Presented

variable {d : R} {X : ModuleCat.{u} R} {g : ModuleCat.of R R ⟶ X}
  {w : FilteredAlgebra.rightScalar (op d) ≫ g = 0}
  (h : (ShortComplex.mk (FilteredAlgebra.rightScalar (op d)) g w).ShortExact)
  (M : ModuleCat.{u} R)

/-- The arrow to the first translate given by an element. -/
def extArrow : M →+ ((singleFunctor _ 0).obj X ⟶ ((singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :=
  AddMonoidHom.mk' (fun m => h.singleδ ≫ (shiftFunctor _ (1 : ℤ)).map (freeArrow M m))
    fun m m' => by rw [map_add, Functor.map_add, Preadditive.comp_add]

/-- Every arrow to the first translate is given by an element. -/
theorem surjective_extArrow : Function.Surjective (extArrow h M) := fun f => by
  have hf : (singleFunctor _ 0).map g ≫ f = 0 := by
    rw [← cancel_epi ((shiftFunctorZero _ ℤ).app (freeObject R)).hom, comp_zero]
    exact free_shift_hom_single_eq_zero (by omega) _
  obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ _ h.singleTriangle_distinguished f hf
  obtain ⟨y, rfl⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective x
  obtain ⟨m, rfl⟩ := (freeArrow M).surjective y
  exact ⟨m, hx.symm⟩

/-- The elements giving the zero arrow are the multiples of `d`. -/
theorem extArrow_eq_zero_iff (m : M) : extArrow h M m = 0 ↔ ∃ s : M, m = d • s := by
  constructor
  · intro hm
    obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ _
      (rot_of_distTriang _ h.singleTriangle_distinguished)
      ((shiftFunctor _ (1 : ℤ)).map (freeArrow M m)) hm
    obtain ⟨y, rfl⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective x
    obtain ⟨s, rfl⟩ := (freeArrow M).surjective y
    refine ⟨-s, (freeArrow M).injective ((shiftFunctor _ (1 : ℤ)).map_injective ?_)⟩
    rw [smul_neg, map_neg, ← map_rightScalar_comp_freeArrow d s, Functor.map_neg,
      Functor.map_comp, ← Preadditive.neg_comp]
    exact hx
  · rintro ⟨s, rfl⟩
    show h.singleδ ≫ (shiftFunctor _ (1 : ℤ)).map (freeArrow M (d • s)) = 0
    rw [← map_rightScalar_comp_freeArrow, Functor.map_comp, ← assoc]
    exact (congrArg (· ≫ _) (comp_distTriang_mor_zero₃₁ _ h.singleTriangle_distinguished)).trans
      zero_comp

theorem extArrow_comp_map {N : ModuleCat.{u} R} (f : M ⟶ N) (m : M) :
    extArrow h M m ≫ (shiftFunctor _ (1 : ℤ)).map ((singleFunctor _ 0).map f) =
      extArrow h N (f.hom m) := by
  show (h.singleδ ≫ _) ≫ _ = h.singleδ ≫ _
  rw [assoc, ← Functor.map_comp, freeArrow_comp_map]

include h in
/-- There are arrows to the first translate only when `d` is injective on the module. -/
theorem presented_shift_hom_eq_zero (hd : ∀ m : M, d • m = 0 → m = 0) {a b : ℤ}
    (hab : b ≠ a + 1)
    (f : ((singleFunctor _ 0).obj X)⟦a⟧ ⟶ ((singleFunctor _ 0).obj M)⟦b⟧) : f = 0 := by
  let N := (singleFunctor (ModuleCat.{u} R) 0).obj M
  suffices h' : ∀ p : ℤ, p ≠ 1 → ∀ x : (singleFunctor _ 0).obj X ⟶ N⟦p⟧, x = 0 by
    let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) (b - a) a b (by omega)).app N
    obtain ⟨x, hx⟩ := (shiftFunctor _ a).map_surjective (f ≫ e.hom)
    rw [← cancel_mono e.hom, zero_comp, ← hx, h' (b - a) (by omega) x,
      CategoryTheory.Functor.map_zero]
  intro p hp x
  -- the restriction to the free module vanishes
  have hx : (singleFunctor _ 0).map g ≫ x = 0 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · let e₀ := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).app N
      obtain ⟨t, ht⟩ := (freeArrow M).surjective ((singleFunctor _ 0).map g ≫ x ≫ e₀.hom)
      have h0 : t = 0 := hd t <| (freeArrow M).injective <| by
        rw [map_zero, ← map_rightScalar_comp_freeArrow, ht, ← assoc, ← Functor.map_comp, w,
          Functor.map_zero, zero_comp]
      rw [← cancel_mono e₀.hom, assoc, ← ht, h0, map_zero, zero_comp]
    · rw [← cancel_epi ((shiftFunctorZero _ ℤ).app (freeObject R)).hom, comp_zero]
      exact free_shift_hom_single_eq_zero hp0.symm _
  obtain ⟨y, rfl⟩ := Triangle.yoneda_exact₃ _ h.singleTriangle_distinguished x hx
  exact (congrArg (_ ≫ ·) (free_shift_hom_single_eq_zero hp.symm y)).trans comp_zero

end Presented

end DerivedCategory

end
