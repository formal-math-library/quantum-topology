import Canon.Lemmas.Algebra.InvertibleRingEquiv
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor

/-!
# The bundle on two charts of a line bundle

The intersection of the charts of a model is where the coordinate is invertible. So for an
invertible module its sections on the two charts and on their intersection, with restriction, form
a bundle on the two charts.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.basicOpen₀`, `basicOpen₁`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.toBundle`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- An affine open inside an affine open with the same functions is equal to it. -/
theorem IsAffineOpen.eq_of_bijective_res {U V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U)
    (hbij : Function.Bijective (Y.presheaf.map (homOfLE h).op)) : V = U := by
  have : IsIso (Y.presheaf.map (homOfLE h).op) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  ext1
  rw [← hU.range_fromSpec, ← hV.range_fromSpec, ← hU.map_fromSpec hV (homOfLE h).op]
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [Set.range_eq_univ.2 (ConcreteCategory.bijective_of_isIso
    (Spec.map (Y.presheaf.map (homOfLE h).op)).base).2, Set.image_univ]

/-- An affine open inside an affine `U` is `D(t)` if its functions are those of `U` with `t`
inverted and restriction of functions is injective. -/
theorem IsAffineOpen.eq_basicOpen_of_res {U V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (t : Γ(Y, U))
    (hinj : Function.Injective (Y.presheaf.map (homOfLE h).op))
    (hu : IsUnit (Y.presheaf.map (homOfLE h).op t))
    (hsurj : ∀ v, ∃ n : ℕ, Y.presheaf.map (homOfLE h).op t ^ n * v ∈
      Set.range (Y.presheaf.map (homOfLE h).op)) : V = Y.basicOpen t := by
  have hle : V ≤ Y.basicOpen t := by
    have h1 := (Y.basicOpen_res t (homOfLE h).op).symm.trans (Y.basicOpen_of_isUnit hu)
    exact inf_eq_left.1 h1
  have hres : ∀ b, Y.presheaf.map (homOfLE hle).op
      (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op b) = Y.presheaf.map (homOfLE h).op b :=
    fun b ↦ by simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  have hut : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op t) :=
    RingedSpace.isUnit_res_basicOpen Y.toRingedSpace t
  refine (hU.basicOpen t).eq_of_bijective_res hV hle
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun v ↦ ?_⟩
  · let := hU.isLocalization_basicOpen t
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj t z
    have h1 := congrArg (Y.presheaf.map (homOfLE hle).op) hb
    rw [map_mul, hz, zero_mul, RingHom.algebraMap_toAlgebra, hres] at h1
    have hb0 : b = 0 := hinj (h1.symm.trans (map_zero _).symm)
    rw [hb0, map_zero] at hb
    exact ((hut.pow n).mul_left_eq_zero).1 hb
  · obtain ⟨n, b, hb⟩ := hsurj v
    refine ⟨↑(hut.pow n).unit⁻¹ * Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op b, ?_⟩
    refine (hu.pow n).mul_left_cancel ?_
    rw [← map_pow, ← hres, ← map_mul, ← mul_assoc, map_pow, (hut.pow n).mul_val_inv, one_mul,
      hres, hb, map_pow, hres]

end AlgebraicGeometry

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y)

/-- The coordinate on the first chart is the coordinate on the intersection. -/
theorem map_t : Y.presheaf.map (homOfLE inf_le_left).op (M.e₀ (1 ⊗ₜ C.t)) =
    M.e (C.coord R) := by
  rw [M.map_e₀, C.res₀_tmul_t]

/-- The coordinate on the second chart is the inverse coordinate on the intersection. -/
theorem map_s : Y.presheaf.map (homOfLE inf_le_right).op (M.e₁ (1 ⊗ₜ C.s)) =
    M.e ↑(C.coord R)⁻¹ := by
  rw [M.map_e₁, C.res₁_tmul_s]

/-- Functions on the first chart restrict injectively. -/
theorem injective_res₀ :
    Function.Injective (Y.presheaf.map (homOfLE (inf_le_left : M.U₀ ⊓ M.U₁ ≤ M.U₀)).op) :=
  fun a b hab ↦ by
    obtain ⟨a, rfl⟩ := M.e₀.surjective a
    obtain ⟨b, rfl⟩ := M.e₀.surjective b
    rw [M.map_e₀, M.map_e₀] at hab
    rw [C.res₀_injective R (M.e.injective hab)]

/-- Functions on the second chart restrict injectively. -/
theorem injective_res₁ :
    Function.Injective (Y.presheaf.map (homOfLE (inf_le_right : M.U₀ ⊓ M.U₁ ≤ M.U₁)).op) :=
  fun a b hab ↦ by
    obtain ⟨a, rfl⟩ := M.e₁.surjective a
    obtain ⟨b, rfl⟩ := M.e₁.surjective b
    rw [M.map_e₁, M.map_e₁] at hab
    rw [C.res₁_injective R (M.e.injective hab)]

/-- The intersection is where the coordinate of the first chart is invertible. -/
theorem basicOpen₀ : Y.basicOpen (M.e₀ (1 ⊗ₜ C.t)) = M.U₀ ⊓ M.U₁ := by
  refine (M.isAffineOpen₀.eq_basicOpen_of_res M.isAffineOpen inf_le_left _ M.injective_res₀
    ?_ fun v ↦ ?_).symm
  · rw [M.map_t]
    exact (C.coord R).isUnit.map M.e
  · obtain ⟨v, rfl⟩ := M.e.surjective v
    obtain ⟨n, c, hc⟩ := C.exists_pow_res₀ R v
    exact ⟨n, M.e₀ c, by rw [M.map_t, M.map_e₀, ← map_pow, ← map_mul, ← hc]; rfl⟩

/-- The intersection is where the coordinate of the second chart is invertible. -/
theorem basicOpen₁ : Y.basicOpen (M.e₁ (1 ⊗ₜ C.s)) = M.U₀ ⊓ M.U₁ := by
  refine (M.isAffineOpen₁.eq_basicOpen_of_res M.isAffineOpen inf_le_right _ M.injective_res₁
    ?_ fun v ↦ ?_).symm
  · rw [M.map_s]
    exact (C.coord R)⁻¹.isUnit.map M.e
  · obtain ⟨v, rfl⟩ := M.e.surjective v
    obtain ⟨n, c, hc⟩ := C.exists_pow_res₁ R v
    exact ⟨n, M.e₁ c, by rw [M.map_s, M.map_e₁, ← map_pow, ← map_mul, ← hc]; rfl⟩

variable {L : Y.Modules}

/-- A section of an invertible module on an affine open vanishing where a non-zero-divisor is
invertible vanishes. -/
theorem eq_zero_of_res_eq_zero (hL : L.IsInvertible) {U V : Y.Opens} (hU : IsAffineOpen U)
    (h : V ≤ U) (t : Γ(Y, U)) (hV : Y.basicOpen t = V)
    (hinj : Function.Injective (Y.presheaf.map (homOfLE h).op)) {x : Γ(L, U)}
    (hx : L.res h x = 0) : x = 0 := by
  have := hL.isQuasicoherent
  have := hL.invertible_sections hU
  subst hV
  obtain ⟨n, hn⟩ :=
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := L) hU).exists_torsion t x hx
  refine (Module.forall_dual_apply_eq_zero_iff Γ(Y, U) x).1 fun f ↦ hinj ?_
  have h1 : t ^ n * f x = 0 := by
    rw [← smul_eq_mul, ← LinearMap.map_smul, hn, map_zero]
  have h2 := congrArg (Y.presheaf.map (homOfLE h).op) h1
  rw [map_mul, map_zero, map_pow] at h2
  rw [map_zero]
  exact ((RingedSpace.isUnit_res_basicOpen Y.toRingedSpace t).pow n).mul_right_eq_zero.1 h2

/-- A section on `D(t)`, multiplied by a power of `t`, extends. -/
theorem exists_pow_smul_mem (hL : L.IsInvertible) {U V : Y.Opens} (hU : IsAffineOpen U)
    (h : V ≤ U) (t : Γ(Y, U)) (hV : Y.basicOpen t = V) (s : Γ(L, V)) :
    ∃ (n : ℕ) (x : Γ(L, U)), L.res h x = Y.presheaf.map (homOfLE h).op t ^ n • s := by
  have := hL.isQuasicoherent
  subst hV
  exact (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := L) hU).exists_lift t s

/-- The bundle on the two charts given by the sections of an invertible module. -/
def toBundle (L : Y.Modules) (hL : L.IsInvertible) : C.Bundle R :=
  letI := Module.compHom Γ(L, M.U₀) M.e₀.toRingHom
  letI := Module.compHom Γ(L, M.U₁) M.e₁.toRingHom
  letI := Module.compHom Γ(L, M.U₀ ⊓ M.U₁) M.e.toRingHom
  letI := Module.compHom Γ(L, M.U₀) (M.e₀.toRingHom.comp (algebraMap R (R ⊗[k] C.A₀)))
  letI := Module.compHom Γ(L, M.U₁) (M.e₁.toRingHom.comp (algebraMap R (R ⊗[k] C.A₁)))
  letI := Module.compHom Γ(L, M.U₀ ⊓ M.U₁) (M.e.toRingHom.comp (algebraMap R (R ⊗[k] C.A)))
  haveI : IsScalarTower R (R ⊗[k] C.A₀) Γ(L, M.U₀) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R (R ⊗[k] C.A₁) Γ(L, M.U₁) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R (R ⊗[k] C.A) Γ(L, M.U₀ ⊓ M.U₁) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI := hL.invertible_sections M.isAffineOpen₀
  haveI := hL.invertible_sections M.isAffineOpen₁
  haveI := hL.invertible_sections M.isAffineOpen
  { M₀ := Γ(L, M.U₀)
    M₁ := Γ(L, M.U₁)
    M := Γ(L, M.U₀ ⊓ M.U₁)
    invertible₀ := .of_ringEquiv M.e₀ fun _ _ ↦ rfl
    invertible₁ := .of_ringEquiv M.e₁ fun _ _ ↦ rfl
    invertible := .of_ringEquiv M.e fun _ _ ↦ rfl
    ι₀ :=
      { toFun := L.res inf_le_left
        map_add' := map_add _
        map_smul' := fun r x ↦ (Scheme.Modules.res_smul inf_le_left _ x).trans
          (congrArg (· • L.res inf_le_left x)
            ((M.map_e₀ _).trans (congrArg M.e ((C.res₀ R).commutes r)))) }
    ι₁ :=
      { toFun := L.res inf_le_right
        map_add' := map_add _
        map_smul' := fun r x ↦ (Scheme.Modules.res_smul inf_le_right _ x).trans
          (congrArg (· • L.res inf_le_right x)
            ((M.map_e₁ _).trans (congrArg M.e ((C.res₁ R).commutes r)))) }
    map_smul₀ := fun a x ↦ (Scheme.Modules.res_smul inf_le_left _ x).trans
      (congrArg (· • L.res inf_le_left x) (M.map_e₀ a))
    map_smul₁ := fun a x ↦ (Scheme.Modules.res_smul inf_le_right _ x).trans
      (congrArg (· • L.res inf_le_right x) (M.map_e₁ a))
    injective₀ := (injective_iff_map_eq_zero _).2 fun _ hx ↦
      eq_zero_of_res_eq_zero hL M.isAffineOpen₀ inf_le_left _ M.basicOpen₀ M.injective_res₀ hx
    injective₁ := (injective_iff_map_eq_zero _).2 fun _ hx ↦
      eq_zero_of_res_eq_zero hL M.isAffineOpen₁ inf_le_right _ M.basicOpen₁ M.injective_res₁ hx
    exists_pow₀ := fun m ↦ by
      obtain ⟨n, x, hx⟩ := exists_pow_smul_mem hL M.isAffineOpen₀ inf_le_left _ M.basicOpen₀ m
      refine ⟨n, x, hx.trans (congrArg (· • m) ?_)⟩
      rw [M.map_t, ← map_pow]
      rfl
    exists_pow₁ := fun m ↦ by
      obtain ⟨n, x, hx⟩ := exists_pow_smul_mem hL M.isAffineOpen₁ inf_le_right _ M.basicOpen₁ m
      refine ⟨n, x, hx.trans (congrArg (· • m) ?_)⟩
      rw [M.map_s, ← map_pow]
      rfl }

end ClassicalLanglands.Picard.TwoChartCurve.Model
