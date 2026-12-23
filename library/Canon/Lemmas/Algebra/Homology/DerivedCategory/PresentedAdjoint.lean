import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeArrow
import Canon.Lemmas.SatakeTheory.Unique.Cobar.UniversalShift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Homology of right adjoints

The homology of a complex of modules over a ring consists of the maps out of the translates of the
free module.  So if the value of an exact functor on the free module is the quotient of the free
module by right multiplication by an element `d` that is not a zero divisor, the homology of its
right adjoint consists of the kernel and the cokernel of `d`.

## Main definitions and results

* `DerivedCategory.homologyClass`: homology as maps.
* `DerivedCategory.exists_exact_homology_of_presentation`: the exact sequence.
-/

noncomputable section

open CategoryTheory Category Limits MulOpposite Pretriangulated

universe u

namespace DerivedCategory

section Homology

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The maps out of the free module are the homology in degree zero. -/
def zeroClass (X : DerivedCategory (ModuleCat.{u} R)) :
    (freeObject R ⟶ X) ≃+ (homologyFunctor (ModuleCat.{u} R) 0).obj X :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun x => ((singleHomologyIso (ModuleCat.of R R)).inv ≫ (homologyFunctor _ 0).map x).hom
        (1 : R))
      fun x y => by
        rw [Functor.map_add, Preadditive.comp_add]
        rfl)
    ⟨fun x y hxy => (existsUnique_map_homologyFunctor (P := ModuleCat.of R R) _).unique rfl
      (ModuleCat.hom_ext (LinearMap.ext_ring hxy.symm)),
    fun y => by
      obtain ⟨x, hx, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := X)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y))
      exact ⟨x, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hx) (1 : R)).trans
        (one_smul R y)⟩⟩

theorem zeroClass_comp {X Y : DerivedCategory (ModuleCat.{u} R)} (x : freeObject R ⟶ X)
    (f : X ⟶ Y) :
    zeroClass Y (x ≫ f) = ((homologyFunctor _ 0).map f).hom (zeroClass X x) := by
  change ((singleHomologyIso (ModuleCat.of R R)).inv ≫ (homologyFunctor _ 0).map (x ≫ f)).hom
    (1 : R) = _
  rw [Functor.map_comp]
  rfl

theorem zeroClass_rightScalar {X : DerivedCategory (ModuleCat.{u} R)} (r : R)
    (x : freeObject R ⟶ X) :
    zeroClass X ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)) ≫ x) =
      r • zeroClass X x := by
  change ((singleHomologyIso (ModuleCat.of R R)).inv ≫ (homologyFunctor _ 0).map
    ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)) ≫ x)).hom (1 : R) = _
  rw [Functor.map_comp, ← assoc, ← singleHomologyIso_inv_naturality, assoc]
  change ((singleHomologyIso (ModuleCat.of R R)).inv ≫ (homologyFunctor _ 0).map x).hom
    ((1 : R) * r) = _
  rw [one_mul]
  conv_lhs => rw [← mul_one r]
  exact ((singleHomologyIso (ModuleCat.of R R)).inv ≫ (homologyFunctor _ 0).map x).hom.map_smul r
    (1 : R)

/-- **The maps out of the free module to the translates are the homology.** -/
def homologyClass (X : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) :
    (freeObject R ⟶ X⟦m⟧) ≃+ (homologyFunctor (ModuleCat.{u} R) m).obj X :=
  (zeroClass (X⟦m⟧)).trans
    (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso m 0 m (add_zero m)).app
      X).toLinearEquiv.toAddEquiv

theorem homologyClass_comp {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) {m : ℤ}
    (x : freeObject R ⟶ X⟦m⟧) :
    homologyClass Y m (x ≫ (shiftFunctor _ m).map f) =
      ((homologyFunctor _ m).map f).hom (homologyClass X m x) := by
  refine (congrArg (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso m 0 m
    (add_zero m)).app Y).hom.hom (zeroClass_comp x ((shiftFunctor _ m).map f))).trans ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso m 0 m (add_zero m)).hom.naturality f))
    (zeroClass (X⟦m⟧) x)

theorem homologyClass_rightScalar {X : DerivedCategory (ModuleCat.{u} R)} {m : ℤ} (r : R)
    (x : freeObject R ⟶ X⟦m⟧) :
    homologyClass X m ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)) ≫ x) =
      r • homologyClass X m x :=
  (congrArg (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso m 0 m
    (add_zero m)).app X).hom.hom (zeroClass_rightScalar r x)).trans
    ((((homologyFunctor (ModuleCat.{u} R) 0).shiftIso m 0 m
      (add_zero m)).app X).hom.hom.map_smul r _)

end Homology

variable {R S : Type u} [Ring R] [Ring S] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  [HasDerivedCategory.{u} (ModuleCat.{u} S)]

/-- **The exact sequence of a right adjoint** of an exact functor whose value on the free module is
the quotient of the free module by right multiplication by `d`, injective: its homology consists of
the kernel and the cokernel of `d`. -/
theorem exists_exact_homology_of_presentation
    {F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S)} [F.CommShift ℤ]
    [F.Additive] {d : S} {T : ModuleCat.{u} S} {g : ModuleCat.of S S ⟶ T}
    {w : FilteredAlgebra.rightScalar (op d) ≫ g = 0}
    (h : (ShortComplex.mk (FilteredAlgebra.rightScalar (op d)) g w).ShortExact) {ι : R →+* S}
    (hι : ∀ r, Commute d (ι r)) {t : R → (T ⟶ T)}
    (ht : ∀ r, FilteredAlgebra.rightScalar (op (ι r)) ≫ g = g ≫ t r)
    {e : F.obj (freeObject R) ≅ (singleFunctor _ 0).obj T}
    (he : ∀ r, F.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
      e.hom ≫ (singleFunctor _ 0).map (t r))
    {N : DerivedCategory (ModuleCat.{u} R)} {K : DerivedCategory (ModuleCat.{u} S)}
    {γ : F.obj N ⟶ K} (hγ : ∀ U, Function.Bijective fun v : U ⟶ N => F.map v ≫ γ) (i : ℤ) :
    ∃ (w : (ModuleCat.restrictScalars ι).obj ((homologyFunctor _ i).obj K) ⟶
        (homologyFunctor _ (i + 1)).obj N)
      (u : (homologyFunctor _ (i + 1)).obj N ⟶
        (ModuleCat.restrictScalars ι).obj ((homologyFunctor _ (i + 1)).obj K)),
      Function.Exact (fun x : (homologyFunctor (ModuleCat.{u} S) i).obj K => d • x) w ∧
      Function.Exact w u ∧
      Function.Exact u (fun x : (homologyFunctor (ModuleCat.{u} S) (i + 1)).obj K => d • x) ∧
      ∀ (g : N ⟶ N) (f : K ⟶ K), F.map g ≫ γ = γ ≫ f →
        w ≫ (homologyFunctor _ (i + 1)).map g =
          (ModuleCat.restrictScalars ι).map ((homologyFunctor _ i).map f) ≫ w ∧
        (homologyFunctor _ (i + 1)).map g ≫ u =
          u ≫ (ModuleCat.restrictScalars ι).map ((homologyFunctor _ (i + 1)).map f) := by
  let s := singleFunctor (ModuleCat.{u} S) 0
  let ρ (r : R) := FilteredAlgebra.rightScalar (op r)
  let ρ' (r : S) := FilteredAlgebra.rightScalar (op r)
  -- maps out of the free module as maps out of `T`
  let τ : (freeObject R ⟶ N⟦i + 1⟧) ≃+ (s.obj T ⟶ K⟦i + 1⟧) :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk'
        (fun x => e.inv ≫ F.map x ≫ (F.commShiftIso (i + 1)).hom.app N ≫ γ⟦i + 1⟧' )
        fun x y => by rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add])
      (e.homFromEquiv.bijective.comp (SatakeTheory.bijective_shift_of_universal F hγ (i + 1) _))
  have hτ (x : freeObject R ⟶ N⟦i + 1⟧) :
      τ x = e.inv ≫ F.map x ≫ (F.commShiftIso (i + 1)).hom.app N ≫ γ⟦i + 1⟧' := rfl
  have hτs (r : R) (x : freeObject R ⟶ N⟦i + 1⟧) :
      τ ((singleFunctor _ 0).map (ρ r) ≫ x) = s.map (t r) ≫ τ x := by
    have h1 : e.inv ≫ F.map ((singleFunctor _ 0).map (ρ r)) = s.map (t r) ≫ e.inv := by
      rw [Iso.inv_comp_eq, ← assoc, ← he r, assoc, Iso.hom_inv_id, comp_id]
    rw [hτ, hτ, F.map_comp, assoc, reassoc_of% h1]
  have hτc {g : N ⟶ N} {f : K ⟶ K} (hf : F.map g ≫ γ = γ ≫ f) (x : freeObject R ⟶ N⟦i + 1⟧) :
      τ (x ≫ g⟦i + 1⟧' ) = τ x ≫ f⟦i + 1⟧' := by
    rw [hτ, hτ, F.map_comp]
    simp only [assoc]
    rw [← Functor.map_comp, ← hf, Functor.map_comp, F.commShiftIso_hom_naturality_assoc]
  have hdist := h.singleTriangle_distinguished
  -- the connecting arrow
  let a := shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} S)) i 1 (i + 1) rfl
  let η : (freeObject S ⟶ K⟦i⟧) ≃+ ((freeObject S)⟦(1 : ℤ)⟧ ⟶ K⟦i + 1⟧) :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun y => y⟦(1 : ℤ)⟧' ≫ a.inv.app K)
        fun x y => by rw [Functor.map_add, Preadditive.add_comp])
      ((a.app K).symm.homToEquiv.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (1 : ℤ))).map_bijective _ _))
  have hη (y : freeObject S ⟶ K⟦i⟧) : η y = y⟦(1 : ℤ)⟧' ≫ a.inv.app K := rfl
  have hηs (r : S) (y : freeObject S ⟶ K⟦i⟧) :
      η (s.map (ρ' r) ≫ y) = (s.map (ρ' r))⟦(1 : ℤ)⟧' ≫ η y := by
    rw [hη, hη, Functor.map_comp, assoc]
  have hηc (f : K ⟶ K) (y : freeObject S ⟶ K⟦i⟧) : η (y ≫ f⟦i⟧' ) = η y ≫ f⟦i + 1⟧' := by
    rw [hη, hη, Functor.map_comp, assoc, assoc]
    exact congrArg (y⟦(1 : ℤ)⟧' ≫ ·) (a.inv.naturality f)
  have hδ (r : R) : s.map (t r) ≫ h.singleδ = h.singleδ ≫ (s.map (ρ' (ι r)))⟦(1 : ℤ)⟧' :=
    let φ : ShortComplex.mk (FilteredAlgebra.rightScalar (op d)) g w ⟶
        ShortComplex.mk (FilteredAlgebra.rightScalar (op d)) g w :=
      ShortComplex.homMk (ρ' (ι r)) (ρ' (ι r)) (t r)
        (ModuleCat.hom_ext (LinearMap.ext fun (x : S) => by
          change x * ι r * d = x * d * ι r
          rw [mul_assoc, mul_assoc, (hι r).eq])) (ht r)
    ((ShortComplex.ShortExact.singleTriangle.map h h φ).comm₃).symm
  let cN := homologyClass N (i + 1)
  let cK := homologyClass K (i + 1)
  let cK' := homologyClass K i
  let w₀ : (homologyFunctor (ModuleCat.{u} S) i).obj K →+
      (homologyFunctor (ModuleCat.{u} R) (i + 1)).obj N :=
    AddMonoidHom.mk' (fun y => cN (τ.symm (h.singleδ ≫ η (cK'.symm y)))) fun x y => by
      rw [map_add, map_add, Preadditive.comp_add, map_add, map_add]
  let u₀ : (homologyFunctor (ModuleCat.{u} R) (i + 1)).obj N →+
      (homologyFunctor (ModuleCat.{u} S) (i + 1)).obj K :=
    AddMonoidHom.mk' (fun z => cK (s.map g ≫ τ (cN.symm z))) fun x y => by
      rw [map_add, map_add, Preadditive.comp_add, map_add]
  have hw₀ (y : freeObject S ⟶ K⟦i⟧) : w₀ (cK' y) = cN (τ.symm (h.singleδ ≫ η y)) := by
    change cN (τ.symm (h.singleδ ≫ η (cK'.symm (cK' y)))) = _
    rw [AddEquiv.symm_apply_apply]
  have hu₀ (x : freeObject R ⟶ N⟦i + 1⟧) : u₀ (cN x) = cK (s.map g ≫ τ x) := by
    change cK (s.map g ≫ τ (cN.symm (cN x))) = _
    rw [AddEquiv.symm_apply_apply]
  have hws (r : R) (y : (homologyFunctor (ModuleCat.{u} S) i).obj K) :
      w₀ (ι r • y) = r • w₀ y := by
    obtain ⟨y, rfl⟩ := cK'.surjective y
    rw [← homologyClass_rightScalar (ι r) y, hw₀, hw₀, ← homologyClass_rightScalar, hηs,
      ← reassoc_of% (hδ r)]
    refine congrArg cN (τ.injective ?_)
    rw [AddEquiv.apply_symm_apply, hτs, AddEquiv.apply_symm_apply]
  have hus (r : R) (z : (homologyFunctor (ModuleCat.{u} R) (i + 1)).obj N) :
      u₀ (r • z) = ι r • u₀ z := by
    obtain ⟨z, rfl⟩ := cN.surjective z
    rw [← homologyClass_rightScalar r z, hu₀, hu₀, ← homologyClass_rightScalar, hτs,
      ← assoc, ← assoc, ← s.map_comp, ← s.map_comp, ht]
  refine ⟨ModuleCat.ofHom (X := (ModuleCat.restrictScalars ι).obj _) { w₀ with map_smul' := hws },
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ι).obj _) { u₀ with map_smul' := hus },
    ?_, ?_, ?_, fun g f hf => ⟨?_, ?_⟩⟩
  · intro y
    obtain ⟨y, rfl⟩ := cK'.surjective y
    change w₀ (cK' y) = 0 ↔ _
    rw [hw₀, map_eq_zero_iff cN cN.injective, map_eq_zero_iff τ.symm τ.symm.injective]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hdist) (η y) hy
      obtain ⟨z, rfl⟩ := η.surjective x
      refine ⟨cK' (-z), (homologyClass_rightScalar d (-z)).symm.trans
        (congrArg cK' (η.injective ?_))⟩
      rw [hηs, map_neg, Preadditive.comp_neg, ← Preadditive.neg_comp]
      exact hx.symm
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := cK'.surjective x
      obtain rfl := cK'.injective ((homologyClass_rightScalar d x).trans hx)
      rw [hηs]
      exact (assoc _ _ _).symm.trans
        ((congrArg (· ≫ η x) (comp_distTriang_mor_zero₃₁ _ hdist)).trans zero_comp)
  · intro z
    obtain ⟨z, rfl⟩ := cN.surjective z
    change u₀ (cN z) = 0 ↔ _
    rw [hu₀, map_eq_zero_iff cK cK.injective]
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := Triangle.yoneda_exact₃ _ hdist (τ z) hz
      obtain ⟨y, rfl⟩ := η.surjective x
      refine ⟨cK' y, (hw₀ y).trans (congrArg cN (τ.injective ?_))⟩
      rw [AddEquiv.apply_symm_apply]
      exact hx.symm
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := cK'.surjective y
      obtain rfl := cN.injective ((hw₀ y).symm.trans hy)
      rw [AddEquiv.apply_symm_apply]
      exact (assoc _ _ _).symm.trans
        ((congrArg (· ≫ η y) (comp_distTriang_mor_zero₂₃ _ hdist)).trans zero_comp)
  · intro y
    obtain ⟨y, rfl⟩ := cK.surjective y
    change d • cK y = 0 ↔ _
    rw [← homologyClass_rightScalar, map_eq_zero_iff _ (homologyClass K (i + 1)).injective]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := Triangle.yoneda_exact₂ _ hdist y hy
      obtain ⟨z, rfl⟩ := τ.surjective x
      exact ⟨cN z, (hu₀ z).trans (congrArg cK hx.symm)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := cN.surjective z
      obtain rfl := cK.injective ((hu₀ z).symm.trans hz)
      exact (assoc _ _ _).symm.trans
        ((congrArg (· ≫ τ z) (comp_distTriang_mor_zero₁₂ _ hdist)).trans zero_comp)
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := cK'.surjective y
    change (homologyFunctor (ModuleCat.{u} R) (i + 1)).map g (w₀ (cK' y)) =
      w₀ ((homologyFunctor (ModuleCat.{u} S) i).map f (cK' y))
    refine (congrArg _ (hw₀ y)).trans ((homologyClass_comp g _).symm.trans ?_)
    refine Eq.trans (congrArg cN (τ.injective ?_))
      (((congrArg w₀ (homologyClass_comp f y)).symm.trans (hw₀ _)).symm)
    rw [hτc hf, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hηc, assoc]
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := cN.surjective z
    change u₀ ((homologyFunctor (ModuleCat.{u} R) (i + 1)).map g (cN z)) =
      (homologyFunctor (ModuleCat.{u} S) (i + 1)).map f (u₀ (cN z))
    refine (congrArg u₀ (homologyClass_comp g z)).symm.trans ((hu₀ _).trans ?_)
    refine Eq.trans (congrArg cK ?_) ((homologyClass_comp f _).trans (congrArg _ (hu₀ z).symm))
    rw [hτc hf, assoc]

end DerivedCategory

end
