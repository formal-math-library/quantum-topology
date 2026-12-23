/-
H-splitness and unit homology are stable under quasi-isomorphism.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor

/-!
# Transfer along quasi-isomorphisms

Over a field, a module quasi-isomorphic to an h-split one is h-split, in either direction, and so
is having the homology of the field at an object.

* `isHSplit_of_quasiIso`, `isHSplit_of_quasiIso'`.
* `hasUnitHomology_of_quasiIso`, `hasUnitHomology_of_quasiIso'`.
-/

universe u v

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct

section Homotopic

variable {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f g : M →ₗ[R] N}

/-- A map that differs from a quasi-isomorphism by a boundary on cycles is one. -/
theorem isHomologyIso_of_sub_boundary (hf : IsHomologyIso dM dN f) (hg : g ∘ₗ dM = dN ∘ₗ g)
    (h : ∀ x, dM x = 0 → g x - f x ∈ LinearMap.range dN) : IsHomologyIso dM dN g := by
  refine ⟨hg, fun x hx hgx => hf.2.1 x hx ?_, fun z hz => ?_⟩
  · simpa using sub_mem hgx (h x hx)
  · obtain ⟨x, hx, hzx⟩ := hf.2.2 z hz
    exact ⟨x, hx, by simpa using sub_mem hzx (h x hx)⟩

end Homotopic

section Part

variable {R : Type u} [CommRing R] (C : GComplex.{u, v} R)

/-- The part of degree `n` of an element. -/
def part (n : ℤ) : C.carrier →ₗ[R] C.carrier :=
  C.scale fun m => if m = n then 1 else 0

theorem part_of_mem {n m : ℤ} {x : C.carrier} (hx : x ∈ C.deg m) :
    part C n x = if m = n then x else 0 := by
  rw [part, C.scale_apply _ hx]
  split_ifs <;> simp

theorem part_mem (n : ℤ) (x : C.carrier) : part C n x ∈ C.deg n := by
  revert x
  refine C.induction (by simp) (fun {m x} hx => ?_)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  rw [part_of_mem C hx]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

theorem d_part (n : ℤ) (x : C.carrier) : C.d (part C n x) = part C (n - 1) (C.d x) := by
  revert x
  refine C.induction (by simp) (fun {m x} hx => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb])
  rw [part_of_mem C hx, part_of_mem C (C.d_mem hx), apply_ite C.d, map_zero]
  simp only [sub_left_inj]

end Part

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  {M N : LeftModule.{u, u, u, u} R A} {φ : M ⟶ N}

theorem app_part (φ : M ⟶ N) (a : A) (n : ℤ) (x : M.obj a) :
    φ.app a (part (ofFamily M.toComplexFamily a) n x) =
      part (ofFamily N.toComplexFamily a) n (φ.app a x) := by
  refine (ofFamily M.toComplexFamily a).induction (P := fun x =>
    φ.app a (part (ofFamily M.toComplexFamily a) n x) =
      part (ofFamily N.toComplexFamily a) n (φ.app a x)) (by simp) (fun {m x} hx => ?_)
    (fun s t hs ht => by simp only [map_add, hs, ht]) x
  rw [part_of_mem (ofFamily M.toComplexFamily a) hx,
    part_of_mem (ofFamily N.toComplexFamily a) (φ.app_mem hx), apply_ite (φ.app a), map_zero]

theorem degreeSign_sq (M : LeftModule.{u, u, u, u} R A) (a : A) :
    degreeSign M.toComplexFamily a ∘ₗ degreeSign M.toComplexFamily a = LinearMap.id :=
  LinearMap.ext fun x => (ofFamily M.toComplexFamily a).sign_sign x

theorem d_degreeSign (M : LeftModule.{u, u, u, u} R A) (a : A) :
    M.d a ∘ₗ degreeSign M.toComplexFamily a + degreeSign M.toComplexFamily a ∘ₗ M.d a = 0 :=
  LinearMap.ext fun x => add_eq_zero_iff_eq_neg.2 ((ofFamily M.toComplexFamily a).d_sign x)

theorem app_degreeSign (φ : M ⟶ N) (a : A) :
    φ.app a ∘ₗ degreeSign M.toComplexFamily a = degreeSign N.toComplexFamily a ∘ₗ φ.app a := by
  refine GComplex.hom_ext (ofFamily M.toComplexFamily a) fun n x hx => ?_
  simp [degreeSign_apply M.toComplexFamily hx, degreeSign_apply N.toComplexFamily (φ.app_mem hx),
    Units.smul_def]

/-- The tensor product of the components of a quasi-isomorphism is one. -/
theorem isHomologyIso_map_app (hφ : quasiIso φ) (a a' : A) :
    IsHomologyIso (tensorD M.toComplexFamily M.toComplexFamily a a')
      (tensorD N.toComplexFamily N.toComplexFamily a a')
      (TensorProduct.map (φ.app a) (φ.app a')) :=
  IsHomologyIso.tensorMap (LinearMap.ext M.d_d) (LinearMap.ext N.d_d) (LinearMap.ext M.d_d)
    (LinearMap.ext N.d_d) (d_degreeSign M a) (d_degreeSign N a) (degreeSign_sq N a)
    (app_degreeSign φ a) (hφ a) (hφ a')

theorem μ_comp_tensorD (M : LeftModule.{u, u, u, u} R A) (a a' : A) :
    M.μ a a' ∘ₗ tensorD M.toComplexFamily M.toComplexFamily a a' =
      M.d (tensorObj a a') ∘ₗ M.μ a a' := by
  refine LinearMap.ext fun t => tensor_induction (ofFamily M.toComplexFamily a)
    (ofFamily M.toComplexFamily a')
    (P := fun t => (M.μ a a' ∘ₗ tensorD M.toComplexFamily M.toComplexFamily a a') t =
      (M.d (tensorObj a a') ∘ₗ M.μ a a') t) (by simp) (fun {p q x y} hx _ => ?_)
    (fun s t hs ht => by simp only [map_add, hs, ht]) t
  simp [tensorD_tmul M.toComplexFamily M.toComplexFamily hx, M.d_μ y hx, Units.smul_def]

theorem μ_square (φ : M ⟶ N) (a a' : A) :
    N.μ a a' ∘ₗ TensorProduct.map (φ.app a) (φ.app a') = φ.app (tensorObj a a') ∘ₗ M.μ a a' :=
  TensorProduct.ext' fun x y => (φ.app_μ x y).symm

/-- A module that maps by a quasi-isomorphism to an h-split one is h-split. -/
theorem isHSplit_of_quasiIso (hφ : quasiIso φ) (hN : IsHSplit N) : IsHSplit M := fun a a' => by
  refine IsHomologyIso.of_comp_left (μ_comp_tensorD M a a') (hφ (tensorObj a a')) ?_
  rw [← μ_square]
  exact (isHomologyIso_map_app hφ a a').comp (hN a a')

/-- A module that receives a quasi-isomorphism from an h-split one is h-split. -/
theorem isHSplit_of_quasiIso' (hφ : quasiIso φ) (hM : IsHSplit M) : IsHSplit N := fun a a' => by
  refine IsHomologyIso.of_comp_right (μ_comp_tensorD N a a') (isHomologyIso_map_app hφ a a') ?_
  rw [μ_square]
  exact (hM a a').comp (hφ (tensorObj a a'))

/-- The homology of the ground field at an object passes back along a quasi-isomorphism. -/
theorem hasUnitHomology_of_quasiIso (hφ : quasiIso φ) {e : A} (hN : HasUnitHomology N e) :
    HasUnitHomology M e := by
  obtain ⟨y, hy, hiso⟩ := hN
  have hdy : N.d e y = 0 := by simpa using (LinearMap.congr_fun hiso.1 1).symm
  obtain ⟨x, hdx, w, hw⟩ := (hφ e).2.2 y hdy
  let x₀ := part (ofFamily M.toComplexFamily e) 0 x
  have hdx₀ : M.d e x₀ = 0 :=
    (d_part (ofFamily M.toComplexFamily e) 0 x).trans (by
      show part (ofFamily M.toComplexFamily e) _ (M.d e x) = 0
      rw [hdx, map_zero])
  refine ⟨x₀, part_mem (ofFamily M.toComplexFamily e) 0 x, IsHomologyIso.of_comp_left ?_ (hφ e) ?_⟩
  · exact LinearMap.ext fun c => by simp [hdx₀]
  refine isHomologyIso_of_sub_boundary hiso (LinearMap.ext fun c => ?_) fun c _ => ?_
  · simp [← φ.d_app, hdx₀]
  · refine ⟨-(c • part (ofFamily N.toComplexFamily e) 1 w), ?_⟩
    rw [map_neg, map_smul, show N.d e (part (ofFamily N.toComplexFamily e) 1 w) =
      part (ofFamily N.toComplexFamily e) 0 (N.d e w) from
        d_part (ofFamily N.toComplexFamily e) 1 w, hw, map_sub,
      part_of_mem (ofFamily N.toComplexFamily e) hy, if_pos rfl, ← app_part φ e 0 x]
    simp [x₀, smul_sub]

/-- The homology of the ground field at an object passes along a quasi-isomorphism. -/
theorem hasUnitHomology_of_quasiIso' (hφ : quasiIso φ) {e : A} (hM : HasUnitHomology M e) :
    HasUnitHomology N e := by
  obtain ⟨x, hx, hiso⟩ := hM
  refine ⟨φ.app e x, φ.app_mem hx, ?_⟩
  convert hiso.comp (hφ e) using 1
  exact LinearMap.ext fun c => by simp

end ChainFactorization.DerivedExtension
