import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ModuleBaseChange
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localisations of modules over a ring of differential operators

An additive endomorphism of a module over a commutative ring `R` that is semilinear along a
derivation of `R` extends to every localisation of the module. So for a differential frame of `D`
over `R` the localisation of a `D`-module at any multiplicative set of functions is again a module
over the same ring `D`.

## Main results

* `Derivation.exists_extend_isLocalizedModule`: the extension.
* `DifferentialFrame.exists_localization`: localised modules over `D`.
-/

noncomputable section

universe u v

namespace Derivation

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- An additive endomorphism obeying the Leibniz rule for a derivation extends to a localised
module. -/
theorem exists_extend_isLocalizedModule (δ : Derivation ℤ R R) (S : Submonoid R) (ι : M →ₗ[R] N)
    [IsLocalizedModule S ι] (e : M →+ M) (he : ∀ (f : R) m, e (f • m) = f • e m + δ f • m) :
    ∃ e' : N →+ N, (∀ m, e' (ι m) = ι (e m)) ∧ ∀ (f : R) y, e' (f • y) = f • e' y + δ f • y := by
  have hbij : ∀ s ∈ S, Function.Bijective fun y : N => s • y := fun s hs =>
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units ι ⟨s, hs⟩)
  -- the value at a fraction `m / s` is `e m / s - δ s • m / s ^ 2`
  have hex : ∀ y : N, ∃ z, ∀ s ∈ S, ∀ m, s • y = ι m → s • z + δ s • y = ι (e m) := by
    intro y
    obtain ⟨⟨m, ⟨s, hs⟩⟩, hm⟩ := IsLocalizedModule.surj S ι y
    change s • y = ι m at hm
    obtain ⟨z, hz⟩ := (hbij s hs).2 (ι (e m) - δ s • y)
    change s • z = _ at hz
    refine ⟨z, fun t ht n hn => ?_⟩
    obtain ⟨⟨u, hu⟩, huv⟩ := (IsLocalizedModule.eq_iff_exists S ι (x₁ := t • m) (x₂ := s • n)).1
      (by rw [_root_.map_smul, _root_.map_smul, ← hm, ← hn, smul_comm])
    change u • t • m = u • s • n at huv
    have h1 := congrArg (fun x => ι (e x)) huv
    simp only [he, _root_.map_add, _root_.map_smul] at h1
    rw [← hm, ← hn, smul_comm t s y, add_left_inj] at h1
    have h2 := (hbij u hu).1 h1
    refine (hbij s hs).1 ?_
    show s • (t • z + δ t • y) = s • ι (e n)
    have h3 : s • t • z = t • ι (e m) - δ s • t • y := by
      rw [smul_comm, hz, smul_sub, smul_comm t]
    rw [smul_add, h3, smul_comm s (δ t) y]
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add]
    exact h2
  choose f hf using hex
  have hf' : ∀ {y z s m}, s ∈ S → s • y = ι m → s • z + δ s • y = ι (e m) → f y = z :=
    fun {y z s m} hs h h' => (hbij s hs).1 (add_right_cancel ((hf y s hs m h).trans h'.symm))
  refine ⟨AddMonoidHom.mk' f fun y y' => ?_, fun m => ?_, fun a y => ?_⟩
  · obtain ⟨⟨m, ⟨s, hs⟩⟩, hm⟩ := IsLocalizedModule.surj S ι y
    obtain ⟨⟨m', ⟨s', hs'⟩⟩, hm'⟩ := IsLocalizedModule.surj S ι y'
    change s • y = ι m at hm
    change s' • y' = ι m' at hm'
    have h₁ : (s * s') • y = ι (s' • m) := by rw [_root_.map_smul, ← hm, mul_smul, smul_comm]
    have h₂ : (s * s') • y' = ι (s • m') := by rw [_root_.map_smul, ← hm', mul_smul]
    refine hf' (mul_mem hs hs') (m := s' • m + s • m') ?_ ?_
    · rw [smul_add, _root_.map_add, h₁, h₂]
    · rw [smul_add, smul_add, _root_.map_add, _root_.map_add, ← hf y _ (mul_mem hs hs') _ h₁,
        ← hf y' _ (mul_mem hs hs') _ h₂]
      abel
  · exact hf' (one_mem S) (one_smul R _) (by rw [one_smul, δ.map_one_eq_zero, zero_smul, add_zero])
  · show f (a • y) = a • f y + δ a • y
    obtain ⟨⟨m, ⟨s, hs⟩⟩, hm⟩ := IsLocalizedModule.surj S ι y
    change s • y = ι m at hm
    refine hf' hs (m := a • m) ?_ ?_
    · rw [_root_.map_smul, ← hm, smul_comm]
    · rw [he, _root_.map_add, _root_.map_smul, _root_.map_smul, ← hf y s hs m hm, ← hm, smul_add, smul_add,
        smul_comm s a, smul_comm s (δ a), smul_comm (δ s) a]
      abel

end Derivation

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ}

/-- A module over `D` has at every multiplicative set of functions a localisation that is again a
module over `D`. -/
theorem exists_localization (Φ : DifferentialFrame R D n) (S : Submonoid R) (M : Type u)
    [AddCommGroup M] [Module D M] :
    ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module D M') (ι : M →ₗ[D] M'),
      (∀ f ∈ S, Function.Bijective fun y : M' => Φ.coeff f • y) ∧
      (∀ y, ∃ f ∈ S, ∃ m, Φ.coeff f • y = ι m) ∧
      ∀ m, ι m = 0 → ∃ f ∈ S, Φ.coeff f • m = 0 := by
  let _ : Module R M := Module.compHom M Φ.coeff
  let M' := LocalizedModule S M
  let ℓ : M →ₗ[R] M' := LocalizedModule.mkLinearMap S M
  have hrule : ∀ (i : Fin n) (f : R) (m : M), DistribSMul.toAddMonoidHom M (Φ.op i) (f • m) =
      f • DistribSMul.toAddMonoidHom M (Φ.op i) m + Φ.der i f • m := fun i f m => by
    show Φ.op i • Φ.coeff f • m = Φ.coeff f • Φ.op i • m + Φ.coeff (Φ.der i f) • m
    rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul]
  choose e he hlin using fun i =>
    (Φ.der i).exists_extend_isLocalizedModule S ℓ (DistribSMul.toAddMonoidHom M (Φ.op i)) (hrule i)
  let a : Fin n → AddMonoid.End M' := e
  have hcomm : ∀ i j, Commute (a i) (a j) := fun i j => by
    let c : M' →ₗ[R] M' :=
      { toFun := fun y => e i (e j y) - e j (e i y)
        map_add' := fun y z => by simp only [map_add]; abel
        map_smul' := fun f y => by
          simp only [hlin, map_add, smul_sub, RingHom.id_apply, Φ.der_comm i j f]
          abel }
    have hc : c = 0 := IsLocalizedModule.ext S ℓ (IsLocalizedModule.map_units ℓ) <|
      LinearMap.ext fun m => by
        show e i (e j (ℓ m)) - e j (e i (ℓ m)) = 0
        rw [he, he, he, he, sub_eq_zero]
        refine congrArg ℓ ?_
        show Φ.op i • Φ.op j • m = Φ.op j • Φ.op i • m
        rw [← mul_smul, ← mul_smul, (Φ.op_commute i j).eq]
    exact AddMonoidHom.ext fun y => sub_eq_zero.1 (LinearMap.congr_fun hc y)
  have hrel : ∀ (i : Fin n) (f : R), a i * Module.toAddMonoidEnd R M' f =
      Module.toAddMonoidEnd R M' f * a i + Module.toAddMonoidEnd R M' (Φ.der i f) := fun i f =>
    AddMonoidHom.ext fun y => hlin i f y
  let act : D →+* AddMonoid.End M' := Φ.lift (Module.toAddMonoidEnd R M') a hcomm hrel
  let _ : Module D M' := Module.compHom M' act
  have hcoeff : ∀ (f : R) (y : M'), Φ.coeff f • y = f • y := fun f y => by
    exact DFunLike.congr_fun (Φ.lift_coeff _ a hcomm hrel f) y
  have hop : ∀ (i : Fin n) (y : M'), Φ.op i • y = e i y := fun i y => by
    exact DFunLike.congr_fun (Φ.lift_op _ a hcomm hrel i) y
  let ι : M →ₗ[D] M' :=
    { toFun := ℓ
      map_add' := map_add ℓ
      map_smul' := fun P m => by
        obtain ⟨u, hu⟩ := Φ.smul_mem_of_forall (N := (AddMonoidHom.id M).prod ℓ.toAddMonoidHom |>.range)
          (by
            rintro f _ ⟨u, rfl⟩
            exact ⟨Φ.coeff f • u, Prod.ext rfl ((ℓ.map_smul f u).trans (hcoeff f (ℓ u)).symm)⟩)
          (by
            rintro i _ ⟨u, rfl⟩
            exact ⟨Φ.op i • u, Prod.ext rfl ((he i u).symm.trans (hop i (ℓ u)).symm)⟩)
          P (m := (m, ℓ m)) ⟨m, rfl⟩
        obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hu
        exact h }
  refine ⟨M', inferInstance, inferInstance, ι, fun f hf => ?_, fun y => ?_, fun m hm => ?_⟩
  · simp only [hcoeff]
    exact (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units ℓ ⟨f, hf⟩)
  · obtain ⟨⟨m, f⟩, h⟩ := IsLocalizedModule.surj S ℓ y
    exact ⟨f, f.2, m, (hcoeff _ y).trans h⟩
  · obtain ⟨f, hf⟩ := (IsLocalizedModule.eq_zero_iff S ℓ).1 hm
    exact ⟨f, f.2, hf⟩

end DifferentialFrame
