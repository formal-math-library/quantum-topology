/-
Open–closed functors concentrated at the empty boundary type, with values in a dg algebra.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer
import Canon.Lemmas.ChainFactorization.EmptyTheory
import Canon.Lemmas.ChainFactorization.OnePointThickening

/-!
# A commutative dg algebra at the empty boundary type

A symmetric monoidal functor `N` from the category with one object and morphisms `ℚ` to complexes is
a commutative dg algebra.  Put at the empty boundary type, with zero at every other, it is a
symmetric monoidal functor on `OC^d_Λ` for every dimension and set of branes: the empty surface acts
by `1` and every other surface by `0`.

* `ChainFactorization.EmptyTheory.withValues N d L`: this functor.
* `ChainFactorization.EmptyTheory.isHSplit_withValues_thick`: it is h-split for the ground field
  thickened by a contractible ideal.
-/

noncomputable section

namespace ChainFactorization.EmptyTheory

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open CellList (boundaryChain glueChain)

variable (N : LeftModule.{0, 0, 0, 0} ℚ OnePoint) {d : ℤ} {L : Type}

/-- The values: those of `N` at the empty boundary type, zero elsewhere. -/
def valuesIn (X : OpenClosed ℚ d L) : Submodule ℚ (N.obj .pt) where
  carrier := {x | IsBare ℚ d L X ∨ x = 0}
  add_mem' := by
    rintro x y (h | rfl) (h' | rfl)
    exacts [.inl h, .inl h, .inl h', .inr (add_zero 0)]
  zero_mem' := .inr rfl
  smul_mem' := by
    rintro c x (h | rfl)
    exacts [.inl h, .inr (smul_zero c)]

/-- The pieces of the values. -/
def degreeIn (X : OpenClosed ℚ d L) (n : ℤ) : Submodule ℚ (valuesIn N X) :=
  (N.deg .pt n).comap (valuesIn N X).subtype

variable {N} in
theorem eq_zero_of_not_isBare {X : OpenClosed ℚ d L} (h : ¬ IsBare ℚ d L X) (x : valuesIn N X) :
    x = 0 :=
  Subtype.ext (x.2.resolve_left h)

open Classical in
/-- A homogeneous element of `N` as a value, zero if there are boundaries. -/
def toPiece (X : OpenClosed ℚ d L) (n : ℤ) : N.deg .pt n →ₗ[ℚ] degreeIn N X n :=
  if h : IsBare ℚ d L X then
    { toFun := fun y => ⟨⟨y, .inl h⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

/-- The decomposition of the values into their pieces. -/
@[instance_reducible]
def decompositionIn (X : OpenClosed ℚ d L) : DirectSum.Decomposition (degreeIn N X) :=
  letI := N.decomposition .pt
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lmap (toPiece N X) ∘ₗ (DirectSum.decomposeLinearEquiv (N.deg .pt)).toLinearMap ∘ₗ
      (valuesIn N X).subtype)
    (by
      by_cases h : IsBare ℚ d L X
      · have key : (valuesIn N X).subtype ∘ₗ DirectSum.coeLinearMap (degreeIn N X) ∘ₗ
            DirectSum.lmap (toPiece N X) = DirectSum.coeLinearMap (N.deg .pt) := by
          refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun y => ?_
          simp [toPiece, h]
        exact LinearMap.ext fun x => Subtype.ext ((LinearMap.congr_fun key _).trans
          ((N.decomposition .pt).left_inv _))
      · exact LinearMap.ext fun x => (eq_zero_of_not_isBare h _).trans
          (eq_zero_of_not_isBare h _).symm)
    (by
      refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun ⟨z, hz⟩ => ?_
      have hz' : (z : N.obj .pt) ∈ N.deg .pt n := hz
      have e : toPiece N X n ⟨z, hz'⟩ = ⟨z, hz⟩ := by
        by_cases h : IsBare ℚ d L X
        · simp [toPiece, h]
        · exact Subtype.ext ((eq_zero_of_not_isBare h _).trans (eq_zero_of_not_isBare h _).symm)
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, Submodule.subtype_apply,
        LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hz',
        ← DirectSum.lof_eq_of ℚ, DirectSum.lmap_lof, LinearMap.id_apply, e])

/-- The functor with the values of `N` at the empty boundary type and zero elsewhere. -/
def withValues (d : ℤ) (L : Type) : LeftModule.{0, 0, 0, 0} ℚ (OpenClosed ℚ d L) where
  obj X := ModuleCat.of ℚ (valuesIn N X)
  deg := degreeIn N
  decomposition := decompositionIn N
  d X := (N.d .pt).restrict (p := valuesIn N X) (q := valuesIn N X) (by
    rintro x (h | rfl)
    exacts [.inl h, .inr (map_zero _)])
  d_mem := fun {X p x} hx => N.d_mem (a := .pt) hx
  d_d x := Subtype.ext (N.d_d _)
  act {X Y} := LinearMap.mk₂ ℚ (fun φ x => ⟨count ℚ d X.boundary Y.boundary φ • (x : N.obj .pt), by
      by_cases h : IsBare ℚ d L Y
      · exact .inl h
      · rw [count_eq_zero (fun h' => h h'.2.2) φ, zero_smul]
        exact .inr rfl⟩)
    (fun φ φ' x => Subtype.ext (by
      show count ℚ d _ _ (φ + φ') • (x : N.obj .pt) = _
      rw [map_add, add_smul]; rfl))
    (fun r φ x => Subtype.ext (by
      show count ℚ d _ _ (r • φ) • (x : N.obj .pt) = _
      rw [map_smul, smul_eq_mul, mul_smul]; rfl))
    (fun φ x y => Subtype.ext (smul_add _ _ _))
    (fun r φ x => Subtype.ext (smul_comm _ _ _))
  act_mem {X Y p q φ x} hφ hx := by
    show count ℚ d _ _ φ • (x : N.obj .pt) ∈ N.deg .pt (q + p)
    by_cases hp : p = 0
    · subst hp
      rw [add_zero]
      exact Submodule.smul_mem _ _ hx
    · rw [count_eq_zero_of_degree hp hφ, zero_smul]
      exact Submodule.zero_mem _
  d_act {X Y p φ} x hφ := by
    refine Subtype.ext ?_
    show N.d .pt (count ℚ d _ _ φ • (x : N.obj .pt)) =
      count ℚ d _ _ (boundaryChain ℚ d _ _ φ) • (x : N.obj .pt) +
        (p.negOnePow • (count ℚ d _ _ φ • N.d .pt (x : N.obj .pt)))
    rw [count_boundary, zero_smul, zero_add, map_smul]
    by_cases hp : p = 0
    · rw [hp, Int.negOnePow_zero, one_smul]
    · rw [count_eq_zero_of_degree hp hφ, zero_smul, smul_zero]
  act_id {X} x := Subtype.ext (by
    show count ℚ d _ _ (surfaceId ℚ d X.boundary) • (x : N.obj .pt) = x
    by_cases h : IsBare ℚ d L X
    · rw [← surfaceRelabel_refl, count_relabel h, one_smul]
    · rw [eq_zero_of_not_isBare h x]
      exact smul_zero _)
  act_comp φ ψ x := Subtype.ext (by
    show count ℚ d _ _ (glueChain ℚ d _ _ _ φ ψ) • (x : N.obj .pt) =
      count ℚ d _ _ ψ • count ℚ d _ _ φ • (x : N.obj .pt)
    rw [count_comp, mul_comm, mul_smul])
  μ X Y := TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y =>
      ⟨N.μ .pt .pt ((x : N.obj .pt) ⊗ₜ (y : N.obj .pt)), by
        rcases x.2 with h | h
        · rcases y.2 with h' | h'
          · exact .inl (isBare_tensorObj.2 ⟨h, h'⟩)
          · exact .inr (by rw [h', TensorProduct.tmul_zero, map_zero])
        · exact .inr (by rw [h, TensorProduct.zero_tmul, map_zero])⟩)
    (fun x x' y => Subtype.ext (by simp [TensorProduct.add_tmul]))
    (fun r x y => Subtype.ext (by simp [← TensorProduct.smul_tmul']))
    (fun x y y' => Subtype.ext (by simp [TensorProduct.tmul_add]))
    (fun r x y => Subtype.ext (by simp)))
  μ_mem {X Y p q x y} hx hy := N.μ_mem (a := .pt) (a' := .pt) hx hy
  d_μ {X Y p x} y hx := Subtype.ext (N.d_μ (a := .pt) (a' := .pt) (y : N.obj .pt) hx)
  μ_act {X Y X' Y' p q} φ {ψ x} y hx hψ := by
    refine Subtype.ext ?_
    show N.μ .pt .pt ((count ℚ d _ _ φ • (x : N.obj .pt)) ⊗ₜ (count ℚ d _ _ ψ • (y : N.obj .pt))) =
      (p * q).negOnePow • (count ℚ d _ _ (CellList.unionChains ℚ d _ _ _ _ φ ψ) •
        N.μ .pt .pt ((x : N.obj .pt) ⊗ₜ (y : N.obj .pt)))
    rw [count_union]
    by_cases hq : q = 0
    · rw [hq, mul_zero, Int.negOnePow_zero, one_smul, TensorProduct.smul_tmul_smul, map_smul]
    · rw [count_eq_zero_of_degree hq hψ, zero_smul, TensorProduct.tmul_zero, map_zero, mul_zero,
        zero_smul, smul_zero]
  μ_assoc {X Y Z} x y z := Subtype.ext (by
    show count ℚ d _ _ (surfaceRelabel ℚ d _) • N.μ .pt .pt (N.μ .pt .pt
      ((x : N.obj .pt) ⊗ₜ (y : N.obj .pt)) ⊗ₜ (z : N.obj .pt)) =
        N.μ .pt .pt ((x : N.obj .pt) ⊗ₜ N.μ .pt .pt ((y : N.obj .pt) ⊗ₜ (z : N.obj .pt)))
    rcases x.2 with h | h
    · rcases y.2 with h' | h'
      · rcases z.2 with h'' | h''
        · erw [count_relabel (isBare_tensorObj.2 ⟨isBare_tensorObj.2 ⟨h, h'⟩, h''⟩), one_smul]
          exact (N.act_id _).symm.trans (N.μ_assoc (x : N.obj .pt) (y : N.obj .pt) (z : N.obj .pt))
        · simp [h'']
      · simp [h']
    · simp [h])
  μ_braiding {X Y p q x y} hx hy := Subtype.ext (by
    show count ℚ d _ _ (surfaceRelabel ℚ d _) • N.μ .pt .pt
      ((x : N.obj .pt) ⊗ₜ (y : N.obj .pt)) =
        (p * q).negOnePow • N.μ .pt .pt ((y : N.obj .pt) ⊗ₜ (x : N.obj .pt))
    rcases x.2 with h | h
    · rcases y.2 with h' | h'
      · erw [count_relabel (isBare_tensorObj.2 ⟨h, h'⟩), one_smul]
        exact (N.act_id _).symm.trans (N.μ_braiding (a := .pt) (a' := .pt) hx hy)
      · simp [h']
    · simp [h])

variable {N} in
/-- The comparison maps are onto if that of `N` is. -/
theorem surjective_withValues (h : Function.Surjective (N.μ .pt .pt)) (X Y : OpenClosed ℚ d L) :
    Function.Surjective ((withValues N d L).μ X Y) := fun z => by
  by_cases hXY : IsBare ℚ d L X ∧ IsBare ℚ d L Y
  · obtain ⟨t, ht⟩ := h (show valuesIn N (tensorObj (R := ℚ) X Y) from z).1
    have key : N.μ .pt .pt ∘ₗ TensorProduct.map (valuesIn N X).subtype (valuesIn N Y).subtype =
        (valuesIn N (tensorObj (R := ℚ) X Y)).subtype ∘ₗ (withValues N d L).μ X Y :=
      TensorProduct.ext' fun x y => rfl
    have hs : Function.Surjective
        (TensorProduct.map (valuesIn N X).subtype (valuesIn N Y).subtype) :=
      TensorProduct.map_surjective (fun x => ⟨⟨x, .inl hXY.1⟩, rfl⟩)
        fun x => ⟨⟨x, .inl hXY.2⟩, rfl⟩
    obtain ⟨t', rfl⟩ := hs t
    exact ⟨t', Subtype.ext ((LinearMap.congr_fun key t').symm.trans ht)⟩
  · exact ⟨0, (eq_zero_of_not_isBare (mt isBare_tensorObj.1 hXY) _).trans
      (eq_zero_of_not_isBare (mt isBare_tensorObj.1 hXY) _).symm⟩

/-- The ground field at the empty boundary type, inside its thickening by a contractible ideal. -/
def toThick (d : ℤ) (L : Type) : functor ℚ d L ⟶ withValues OnePoint.thick d L :=
  { app := fun X => LinearMap.codRestrict (valuesIn OnePoint.thick X)
      (LinearMap.inl ℚ ℚ (ℚ × ℚ) ∘ₗ (values ℚ d L X).subtype) fun x => by
        by_cases h : IsBare ℚ d L X
        · exact .inl h
        · exact .inr (Prod.ext (eq_zero_of_not h x) rfl)
    app_mem := fun {X p x} hx => OnePoint.mem_tripleDeg.2
      ⟨(eq_zero_of_mem ℚ d L hx).imp_right (congrArg Subtype.val), .inr rfl, .inr rfl⟩
    d_app := fun x => Subtype.ext rfl
    app_act := fun φ x => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
    app_μ := fun {X Y} x y => Subtype.ext (Prod.ext rfl ((show ∀ (x : values ℚ d L X)
      (y : values ℚ d L Y), (0 : ℚ × ℚ) = (x : ℚ) • (0 : ℚ × ℚ) + (y : ℚ) • (0 : ℚ × ℚ) from
        fun x y => by simp) x y)) }

/-- The ground field, thickened by a contractible ideal, at the empty boundary type. -/
theorem isHSplit_withValues_thick : IsHSplit (withValues OnePoint.thick d L) := by
  refine DerivedExtension.isHSplit_of_quasiIso' (φ := toThick d L) (fun X => ⟨?_, ?_, ?_⟩)
    (isHSplit_functor ℚ d L)
  · exact LinearMap.ext fun x => Subtype.ext rfl
  · rintro x - ⟨⟨⟨a, u, v⟩, hw⟩, h⟩
    refine ⟨0, Subtype.ext ?_⟩
    exact congrArg (fun t : valuesIn OnePoint.thick X => (t.1 : OnePoint.Triple).1) h
  · rintro ⟨⟨a, u, v⟩, hz⟩ h
    have hv : v = 0 := congrArg (fun t : valuesIn OnePoint.thick X => (t.1 : OnePoint.Triple).2.1) h
    subst hv
    refine ⟨⟨a, ?_⟩, rfl, ⟨(0, 0, u), ?_⟩, Subtype.ext
      (by simp : ((0, u, 0) : OnePoint.Triple) = (a, u, 0) - (a, 0, 0))⟩
    · rcases hz with h' | h'
      · exact mem_values_of h' a
      · rw [show a = 0 from congrArg Prod.fst (h' : ((a, u, 0) : OnePoint.Triple) = 0)]
        exact Submodule.zero_mem _
    · refine hz.imp_right fun h' => ?_
      rw [show u = 0 from congrArg (fun t => t.2.1) (h' : ((a, u, 0) : OnePoint.Triple) = 0)]
      rfl

end ChainFactorization.EmptyTheory

end
