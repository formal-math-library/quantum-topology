import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.LocalFlatness
import Canon.Lemmas.ClassicalLanglands.Mukai.RegularPoint
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Flatness of the last cohomology of the dual complex

Let `C → O` be a flat local map of Noetherian local rings and `K` a complex of finite free
`O`-modules in degrees `0` to `g`. If the ring `O ⧸ m_C O` is regular of dimension `g` and the
cohomology of `K` modulo `m_C` is killed by powers of the maximal ideal, the dual of that
reduction is exact below its top degree, so the last cohomology of the dual of `K` is flat over
`C`. If moreover the fibre of `K` at the closed point has one class in degree zero, that
cohomology is `O ⧸ I`, and modulo `I` the class extends.

For a family of line bundles `N = P ⊗ L⁻¹` on `A × (B × T)` near a point where it is trivial, `V(I)`
is the graph of the morphism of the parameters `T` to the dual abelian variety.

## Main results

* `CochainFamily.flat_dual_coker`.
* `CochainFamily.exists_flat_ideal_cocycle`.
-/

universe u v

namespace CochainFamily

open IsLocalRing RingTheory.Sequence Module

variable {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C] {O : Type u} [CommRing O]
  [IsLocalRing O] [IsNoetherianRing O] [Algebra C O] [IsLocalHom (algebraMap C O)]
  [Module.Flat C O] {M : ℤ → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module O (M i)]
  [∀ i, Module.Finite O (M i)] [∀ i, Module.Projective O (M i)]
  (d : ∀ i j, M i →ₗ[O] M j) (hd : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
  {g : ℕ} (hneg : ∀ i, i < 0 → Subsingleton (M i)) (hpos : ∀ i, (g : ℤ) < i → Subsingleton (M i))
  [IsRegularLocalRing (O ⧸ (maximalIdeal C).map (algebraMap C O))]
  (hdim : ringKrullDim (O ⧸ (maximalIdeal C).map (algebraMap C O)) = g)
  (htors : ∀ r ∈ maximalIdeal O, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z,
    d j k z ∈ (maximalIdeal C).map (algebraMap C O) • (⊤ : Submodule O (M k)) →
      ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j) ⊔
        (maximalIdeal C).map (algebraMap C O) • (⊤ : Submodule O (M j)))

omit [IsNoetherianRing C] [IsLocalHom (algebraMap C O)] [Module.Flat C O] in
include hd hneg hpos hdim htors in
set_option maxHeartbeats 1000000 in
-- quotients of the terms are slow to unify
/-- A functional in positive degree whose composite with the differential vanishes modulo `m_C`
is, modulo `m_C`, a composite with the differential. -/
theorem exists_functional_sub_mem {a b c : ℤ} (hab : a + 1 = b) (hbc : b + 1 = c) (hb : 0 < b)
    (η : Dual O (M b)) (hη : ∀ x, η (d a b x) ∈ (maximalIdeal C).map (algebraMap C O)) :
    ∃ ξ : Dual O (M c), ∀ y, η y - ξ (d b c y) ∈ (maximalIdeal C).map (algebraMap C O) := by
  set J := (maximalIdeal C).map (algebraMap C O) with hJ
  let R₀ := O ⧸ J
  let N : ℤ → Type v := fun i => M i ⧸ J • (⊤ : Submodule O (M i))
  have hsurj : Function.Surjective (algebraMap O R₀) := Ideal.Quotient.mk_surjective
  have hfin : ∀ i, Module.Finite R₀ (N i) := fun i => Module.Finite.of_restrictScalars_finite O _ _
  have hproj : ∀ i, Module.Projective R₀ (N i) := fun i =>
    Module.Projective.of_equiv ((TensorProduct.quotTensorEquivQuotSMul (M i) J).extendScalarsOfSurjective
      hsurj)
  let e : ∀ i j, N i →ₗ[R₀] N j := fun i j => LinearMap.extendScalarsOfSurjective hsurj
    ((J • (⊤ : Submodule O (M i))).mapQ (J • ⊤) (d i j) (Submodule.smul_top_le_comap_smul_top _ _))
  have he : ∀ i j x, e i j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (d i j x) :=
    fun i j x => rfl
  have hed : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, e j k (e i j x) = 0 := fun i j k h₁ h₂ x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [he, he, hd i j k h₁ h₂ x, Submodule.Quotient.mk_zero]
  have hNneg : ∀ i, i < 0 → Subsingleton (N i) := fun i hi => by
    have := hneg i hi
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  have hNpos : ∀ i, (g : ℤ) < i → Subsingleton (N i) := fun i hi => by
    have := hpos i hi
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  have hetors : ∀ r ∈ maximalIdeal R₀, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, e j k z = 0 →
      ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (e i j) := by
    intro r hr i j k h₁ h₂ z hz
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨r, rfl⟩ := hsurj r
    rw [he, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨n, hn⟩ := htors r (fun hu => hr (hu.map (algebraMap O R₀))) i j k h₁ h₂ z hz
    obtain ⟨p, ⟨w, rfl⟩, q, hq, hpq⟩ := Submodule.mem_sup.1 hn
    refine ⟨n, Submodule.Quotient.mk w, ?_⟩
    rw [he, ← map_pow, algebraMap_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← hpq, sub_add_cancel_left]
    exact neg_mem hq
  obtain ⟨-, -, rs, hrs, hmem, hlen⟩ := IsRegularLocalRing.isCohenMacaulayLocalRing R₀
  have hlen' : rs.length = g := by exact_mod_cast hlen.trans hdim
  have hmem' : ∀ r ∈ rs, r ∈ maximalIdeal R₀ := fun r hr => (mem_maximalIdeal r).2 (hmem r hr)
  let D : ℤ → Type _ := fun i => Dual R₀ (N (g - i))
  let dD : ∀ i j, D i →ₗ[R₀] D j := fun i j => (e (g - j) (g - i)).dualMap
  have hdD : ∀ i j k, i + 1 = j → j + 1 = k → ∀ ψ, dD j k (dD i j ψ) = 0 :=
    fun i j k h₁ h₂ ψ => LinearMap.ext fun x => by
      change ψ (e (g - j) (g - i) (e (g - k) (g - j) x)) = 0
      rw [hed (g - k) (g - j) (g - i) (by omega) (by omega) x, map_zero]
  have hDneg : ∀ i, i < 0 → Subsingleton (D i) := fun i hi => by
    have := hNpos (g - i) (by omega)
    exact ⟨fun f f' => LinearMap.ext fun x => by simp [Subsingleton.elim x 0]⟩
  have hDex : ∀ i j k, i + 1 = j → j + 1 = k → j < (g : ℤ) → ∀ ψ, dD j k ψ = 0 →
      ψ ∈ LinearMap.range (dD i j) := fun i j k h₁ h₂ h₃ =>
    exact_of_isWeaklyRegular rs D dD hdD (fun _ => isWeaklyRegular_of_flat hrs.toIsWeaklyRegular)
      (fun r hr i j k h₁ h₂ ψ hψ => exists_pow_smul_mem_range_dual e hed hNneg hNpos hetors
        (hmem' r hr) i j k h₁ h₂ ψ hψ) 0 hDneg i j k h₁ h₂ (by omega)
  -- the reduced functional
  let η' : N b →ₗ[R₀] R₀ := LinearMap.extendScalarsOfSurjective hsurj
    ((J • (⊤ : Submodule O (M b))).liftQ ((Submodule.mkQ J) ∘ₗ η) fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact dual_apply_mem hy η)
  have hη' : ∀ y, η' (Submodule.Quotient.mk y) = Ideal.Quotient.mk J (η y) := fun y => rfl
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, c = g - i := ⟨g - c, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, b = g - j := ⟨g - b, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = g - k := ⟨g - a, by omega⟩
  obtain ⟨ξ', hξ'⟩ := hDex i j k (by omega) (by omega) (by omega) η' (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change η' (e (g - k) (g - j) (Submodule.Quotient.mk x)) = 0
    rw [he, hη']
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hη x))
  let ξ₁ : Dual R₀ (N (g - i)) := ξ'
  let θ : M (g - i) →ₗ[O] O ⧸ J := (ξ₁.restrictScalars O) ∘ₗ Submodule.mkQ _
  obtain ⟨ξ, hξ⟩ := Module.projective_lifting_property (Submodule.mkQ J) θ
    (Submodule.mkQ_surjective _)
  refine ⟨ξ, fun y => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have h1 := LinearMap.congr_fun hξ (d (g - j) (g - i) y)
  have h2 := LinearMap.congr_fun hξ' (Submodule.Quotient.mk y : N (g - j))
  rw [← hη']
  refine h2.symm.trans ?_
  change ξ₁ (e (g - j) (g - i) (Submodule.Quotient.mk y)) = _
  rw [he]
  exact h1.symm

include hd hneg hpos hdim htors in
/-- The last cohomology of the dual complex is flat over the parameters. -/
theorem flat_dual_coker :
    Module.Flat C (Dual O (M 0) ⧸ LinearMap.range (d 0 1).dualMap) := by
  have : ∀ i, Module.Free O (M i) := fun i => Module.free_of_flat_of_isLocalRing
  have : Module.Flat C (Dual O (M 0)) := Module.Flat.trans C O _
  have hle : (maximalIdeal C).map (algebraMap C O) ≤ (⊥ : Ideal O).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.map_le_iff_le_comap]
    exact fun c hc hu => hc (IsLocalHom.map_nonunit c hu)
  refine ClassicalLanglands.Flatness.flat_quotient_of_inter_maximalIdeal_le hle _ ?_
  rintro x ⟨η, rfl⟩ hx
  rw [← Ideal.smul_restrictScalars, Submodule.restrictScalars_mem]
  rw [← Submodule.restrictScalars_top C O, ← Ideal.smul_restrictScalars,
    Submodule.restrictScalars_mem] at hx
  obtain ⟨ξ, hξ⟩ := exists_functional_sub_mem d hd hneg hpos hdim htors
    (a := 0) (b := 1) (c := 2) (by omega) (by omega) one_pos η fun y => by
      simpa using dual_apply_mem hx (Dual.eval O (M 0) y)
  have h0 : (d 0 1).dualMap (ξ ∘ₗ d 1 2) = 0 := LinearMap.ext fun y => by
    simp [hd 0 1 2 (by omega) (by omega) y]
  rw [show (d 0 1).dualMap η = (d 0 1).dualMap (η - ξ ∘ₗ d 1 2) by
    rw [map_sub, h0, sub_zero]]
  have hmem : η - ξ ∘ₗ d 1 2 ∈
      (maximalIdeal C).map (algebraMap C O) • (⊤ : Submodule O (Dual O (M 1))) :=
    mem_smul_top_of_forall_dual fun Φ => by
      obtain ⟨y, rfl⟩ := (Module.evalEquiv O (M 1)).surjective Φ
      simpa using hξ y
  have := Submodule.mem_map_of_mem (f := (d 0 1).dualMap) hmem
  rwa [Submodule.map_smul'', Submodule.map_top] at this

variable {x₀ : M 0} (hx₀ : x₀ ∉ maximalIdeal O • (⊤ : Submodule O (M 0)))
  (hdx₀ : d 0 1 x₀ ∈ maximalIdeal O • (⊤ : Submodule O (M 1)))
  (hline : ∀ x : M 0, d 0 1 x ∈ maximalIdeal O • (⊤ : Submodule O (M 1)) →
    ∃ a : O, x - a • x₀ ∈ maximalIdeal O • (⊤ : Submodule O (M 0)))

include hd hneg hpos hdim htors hx₀ hdx₀ hline in
/-- There is a proper ideal with quotient flat over the parameters modulo which the complex has a
class of degree zero that does not vanish at the closed point. -/
theorem exists_flat_ideal_cocycle :
    ∃ (I : Ideal O) (x : M 0), I ≤ maximalIdeal O ∧ Module.Flat C (O ⧸ I) ∧
      x ∉ maximalIdeal O • (⊤ : Submodule O (M 0)) ∧ d 0 1 x ∈ I • (⊤ : Submodule O (M 1)) := by
  obtain ⟨q, L, I, x, -, hI, hx, hdx, hIq, hL, -⟩ :=
    exists_dual_cyclic d hx₀ hdx₀ hline (o := 0) (p := 1) rfl rfl
  refine ⟨I, x, hI, ?_, hx, hdx⟩
  let Q := Dual O (M 0) ⧸ LinearMap.range (d 0 1).dualMap
  let π : O →ₗ[O] Q := LinearMap.toSpanSingleton O Q (Submodule.Quotient.mk q)
  have hπ : Function.Surjective π := fun y => by
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨L ψ, by
      rw [LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, eq_comm,
        Submodule.Quotient.eq]
      exact hL ψ⟩
  have hker : LinearMap.ker π = I := by
    ext r
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, hIq]
  have := flat_dual_coker d hd hneg hpos hdim htors
  exact Module.Flat.of_linearEquiv (((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (π.quotKerEquivOfSurjective hπ)).restrictScalars C)

end CochainFamily
