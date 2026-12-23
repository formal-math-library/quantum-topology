import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor.Sanity
import Mathlib.Data.ZMod.Basic

noncomputable section

open Coalgebra TensorProduct CategoryTheory

universe u

namespace HT.Witnesses.RingTheory.HopfAlgebra.Comodule.Cotensor

/-- The underlying module `R ⊕ R` (basis `1, ξ`) of the exterior coalgebra `E(ξ)`. -/
def ExtCoalg (R : Type u) : Type u := R × R

variable {R : Type u} [CommRing R]

instance : AddCommGroup (ExtCoalg R) := inferInstanceAs (AddCommGroup (R × R))

instance : Module R (ExtCoalg R) := inferInstanceAs (Module R (R × R))

/-- The basis element `1` of `E(ξ)`. -/
def e₀ : ExtCoalg R := ((1 : R), (0 : R))

/-- The basis element `ξ` of `E(ξ)`. -/
def e₁ : ExtCoalg R := ((0 : R), (1 : R))

theorem eq_smul_add_smul (x : ExtCoalg R) :
    x = (show R × R from x).1 • e₀ + (show R × R from x).2 • e₁ := by
  obtain ⟨a, b⟩ := x
  show (a, b) = (a * 1 + b * 0, a * 0 + b * 1)
  simp

theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ExtCoalg R →ₗ[R] M} (h₀ : f e₀ = g e₀) (h₁ : f e₁ = g e₁) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_smul_add_smul x, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₀, h₁]

/-- The first coordinate (coefficient of `1`) as a linear map. -/
def fstL : ExtCoalg R →ₗ[R] R := LinearMap.fst R R R

/-- The second coordinate (coefficient of `ξ`) as a linear map. -/
def sndL : ExtCoalg R →ₗ[R] R := LinearMap.snd R R R

@[simp] theorem fstL_e₀ : fstL (e₀ : ExtCoalg R) = 1 := rfl
@[simp] theorem fstL_e₁ : fstL (e₁ : ExtCoalg R) = 0 := rfl
@[simp] theorem sndL_e₀ : sndL (e₀ : ExtCoalg R) = 0 := rfl
@[simp] theorem sndL_e₁ : sndL (e₁ : ExtCoalg R) = 1 := rfl

instance : CoalgebraStruct R (ExtCoalg R) where
  comul := fstL.smulRight (e₀ ⊗ₜ e₀) + sndL.smulRight (e₁ ⊗ₜ e₀ + e₀ ⊗ₜ e₁)
  counit := fstL

@[simp] theorem comul_e₀ : comul (R := R) (e₀ : ExtCoalg R) = e₀ ⊗ₜ e₀ := by
  simp [comul]

@[simp] theorem comul_e₁ : comul (R := R) (e₁ : ExtCoalg R) = e₁ ⊗ₜ e₀ + e₀ ⊗ₜ e₁ := by
  simp [comul]

@[simp] theorem counit_e₀ : counit (R := R) (e₀ : ExtCoalg R) = 1 := rfl

@[simp] theorem counit_e₁ : counit (R := R) (e₁ : ExtCoalg R) = 0 := rfl

/-- The exterior coalgebra `E(ξ)`: `1` group-like, `ξ` primitive. -/
instance : Coalgebra R (ExtCoalg R) where
  coassoc := linearMap_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc])
  rTensor_counit_comp_comul := linearMap_ext (by simp) (by simp)
  lTensor_counit_comp_comul := linearMap_ext (by simp) (by simp)

/-- The group-like element `1` of `E(ξ)`. -/
def oneGL : GroupLike R (ExtCoalg R) := ⟨e₀, ⟨by simp, by simp⟩⟩

/-- The differential `ξ ↦ 1`, `1 ↦ 0` of `E(ξ)`: the comodule map dual to `Sq¹ ·`. -/
def dE : ExtCoalg R →ₗ[R] ExtCoalg R := sndL.smulRight e₀

@[simp] theorem dE_e₀ : dE (e₀ : ExtCoalg R) = 0 := by simp [dE]

@[simp] theorem dE_e₁ : dE (e₁ : ExtCoalg R) = e₀ := by simp [dE]

theorem dE_comp_dE : (dE : ExtCoalg R →ₗ[R] ExtCoalg R) ∘ₗ dE = 0 :=
  linearMap_ext (by simp) (by simp)

theorem dE_apply (x : ExtCoalg R) : dE x = sndL x • e₀ := rfl

theorem ker_dE : LinearMap.ker (dE : ExtCoalg R →ₗ[R] ExtCoalg R) =
    LinearMap.range (LinearMap.toSpanSingleton R (ExtCoalg R) e₀) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.toSpanSingleton_apply]
  constructor
  · intro h
    have hb : sndL x = 0 := by
      simpa [dE_apply] using congrArg fstL h
    refine ⟨fstL x, ?_⟩
    conv_rhs => rw [eq_smul_add_smul x]
    change fstL x • e₀ = fstL x • e₀ + sndL x • e₁
    rw [hb, zero_smul, add_zero]
  · rintro ⟨r, hr⟩
    rw [← hr, map_smul, dE_e₀, smul_zero]

theorem range_dE : LinearMap.range (dE : ExtCoalg R →ₗ[R] ExtCoalg R) =
    LinearMap.range (LinearMap.toSpanSingleton R (ExtCoalg R) e₀) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.toSpanSingleton_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨sndL y, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r • e₁, by simp⟩

theorem fstL_toSpanSingleton (r : R) :
    fstL (LinearMap.toSpanSingleton R (ExtCoalg R) e₀ r) = r := by
  simp

/-- The cochain complex `E(ξ) → E(ξ) → ⋯` with every differential `dE`. -/
def resComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun _ ↦ ModuleCat.of R (ExtCoalg R)) (fun _ ↦ ModuleCat.ofHom dE)
    (fun _ ↦ by ext1; exact dE_comp_dE)

theorem resComplex_d (s : ℕ) : (resComplex.d s (s + 1)).hom = (dE : ExtCoalg R →ₗ[R] _) := by
  simp [resComplex]
  rfl

theorem dE_mem_hom :
    dE ∈ (LeftComodule.self R (ExtCoalg R)).hom (LeftComodule.self R (ExtCoalg R)) := by
  show comul ∘ₗ dE = dE.lTensor _ ∘ₗ comul
  exact linearMap_ext (by simp) (by simp)

/-- Model: the minimal injective resolution `0 → 𝔽₂ → E(ξ) → E(ξ) → ⋯` of the trivial
`E(ξ)`-comodule `𝔽₂` over the exterior coalgebra `E(ξ) = E[Sq¹]^∨` (Bruner–Rognes, Definition
2.5); its `Cotor` is `𝔽₂[h₀]`. -/
def extCoalgResolution :
    (LeftComodule.trivial (ZMod 2) (oneGL (R := ZMod 2))).InjectiveResolution where
  X := resComplex
  comod _ := LeftComodule.self (ZMod 2) (ExtCoalg (ZMod 2))
  ι := LinearMap.toSpanSingleton (ZMod 2) (ExtCoalg (ZMod 2)) e₀
  ι_mem_hom := by
    show comul ∘ₗ LinearMap.toSpanSingleton (ZMod 2) (ExtCoalg (ZMod 2)) e₀ =
      (LinearMap.toSpanSingleton (ZMod 2) (ExtCoalg (ZMod 2)) e₀).lTensor (ExtCoalg (ZMod 2)) ∘ₗ
        TensorProduct.mk (ZMod 2) (ExtCoalg (ZMod 2)) (ZMod 2) e₀
    exact LinearMap.ext_ring (by simp)
  d_mem_hom s := by rw [resComplex_d]; exact dE_mem_hom
  injective _ := ComoduleCotensorSanity.self_isInjective
  ι_injective r r' h := by
    exact (fstL_toSpanSingleton r).symm.trans ((congrArg fstL h).trans (fstL_toSpanSingleton r'))
  exact_zero := by rw [resComplex_d 0]; exact ker_dE
  exact s := by
    rw [resComplex_d (s + 1), resComplex_d s]
    exact ker_dE.trans range_dE.symm

end HT.Witnesses.RingTheory.HopfAlgebra.Comodule.Cotensor

