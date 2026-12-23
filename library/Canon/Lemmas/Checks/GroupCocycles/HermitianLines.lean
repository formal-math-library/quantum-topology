import Canon.Lemmas.GroupCohomology.CircleThree
import Canon.Lemmas.GroupCohomology.HermitianLineIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# 2-cocycles with values in hermitian lines are classes in `H³(G, 𝕋)`

A 2-cocycle with values in hermitian lines has a line `K x y` for each pair of elements of the group
and an isometry `K y z ⊗ (K (x * y) z)⁻¹ ⊗ K x (y * z) ⊗ (K x y)⁻¹ → ℂ` for each triple. The library
has in its place a map of four vectors that multiplies norms. This file proves that the two are the
same, and that isomorphism classes of these 2-cocycles are the classes of the third cohomology group
with values in the circle group, in the sense of Mathlib.

* `bijective_ofIsometry`: isometries of the tensor product are the maps of four vectors.
* `lineClass`, `lineClass_eq`: the class of a 2-cocycle, by the values on any frame.
* `lineClass_eq_iff`, `surjective_lineClass`: isomorphism classes correspond to cohomology classes.
-/

open CategoryTheory groupCohomology
open scoped ComplexConjugate TensorProduct

namespace Checks.GroupCocycles

noncomputable section

section Inverse

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The inverse `E⁻¹` of a hermitian line `E`: its dual. -/
def Inverse : Type _ := StrongDual ℂ E

instance : NormedAddCommGroup (Inverse E) := inferInstanceAs (NormedAddCommGroup (StrongDual ℂ E))

instance : NormedSpace ℂ (Inverse E) := inferInstanceAs (NormedSpace ℂ (StrongDual ℂ E))

variable [CompleteSpace E]

variable {E} in
/-- The vector `⟪b, ·⟫` of the inverse line. -/
def inverse : E ≃ₗᵢ⋆[ℂ] Inverse E := InnerProductSpace.toDual ℂ E

/-- The inner product of the inverse line, for which `b ↦ ⟪b, ·⟫` is an isometry. -/
instance : InnerProductSpace ℂ (Inverse E) where
  inner f g := inner ℂ (inverse.symm g) (inverse.symm f)
  norm_sq_eq_re_inner f := by
    refine (Eq.trans ?_ (inner_self_eq_norm_sq (𝕜 := ℂ) (inverse.symm f)).symm)
    rw [LinearIsometryEquiv.norm_map]
  conj_inner_symm f g := inner_conj_symm _ _
  add_left f g h := by rw [map_add, inner_add_right]
  smul_left f g r := by rw [LinearIsometryEquiv.map_smulₛₗ, inner_smul_right]

/-- The inverse of a hermitian line is a hermitian line. -/
theorem finrank_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hE : Module.finrank ℂ E = 1) : Module.finrank ℂ (Inverse E) = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (hE ▸ one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine (finrank_eq_one_iff_of_nonzero' (inverse v) (by simpa using hv)).2 fun f => ?_
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hE (inverse.symm f)
  exact ⟨conj r, by rw [← LinearIsometryEquiv.map_smulₛₗ, hr, LinearIsometryEquiv.apply_symm_apply]⟩

end Inverse

section Isometry

variable {A B C D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

/-- The value of an isometry `A ⊗ B⁻¹ ⊗ C ⊗ D⁻¹ → ℂ` on four vectors. -/
def ofIsometry (Θ : (A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D) ≃ₗᵢ[ℂ] ℂ) :
    A →ₗ[ℂ] B →ₗ⋆[ℂ] C →ₗ[ℂ] D →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _ (fun a b => LinearMap.mk₂'ₛₗ _ _
      (fun c d => Θ ((a ⊗ₜ inverse b) ⊗ₜ (c ⊗ₜ inverse d)))
      (fun c c' d => by rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add])
      (fun r c d => by
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, RingHom.id_apply])
      (fun c d d' => by rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add])
      (fun r c d => by
        rw [LinearIsometryEquiv.map_smulₛₗ, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          map_smul]))
    (fun a a' b => LinearMap.ext₂ fun c d => by
      simp [TensorProduct.add_tmul])
    (fun r a b => LinearMap.ext₂ fun c d => by
      simp [← TensorProduct.smul_tmul'])
    (fun a b b' => LinearMap.ext₂ fun c d => by
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    fun r a b => LinearMap.ext₂ fun c d => by
      simp [← TensorProduct.smul_tmul', LinearIsometryEquiv.map_smulₛₗ, TensorProduct.tmul_smul]

/-- The map of four vectors of an isometry takes its value at the tensor of the vectors, the second
and the fourth as elements of the inverse lines. -/
theorem ofIsometry_apply (Θ : (A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D) ≃ₗᵢ[ℂ] ℂ) (a : A) (b : B)
    (c : C) (d : D) : ofIsometry Θ a b c d = Θ ((a ⊗ₜ inverse b) ⊗ₜ (c ⊗ₜ inverse d)) :=
  rfl

/-- The map of four vectors of an isometry multiplies norms. -/
theorem norm_ofIsometry (Θ : (A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D) ≃ₗᵢ[ℂ] ℂ) (a : A) (b : B)
    (c : C) (d : D) : ‖ofIsometry Θ a b c d‖ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  rw [ofIsometry_apply, LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul,
    TensorProduct.norm_tmul, TensorProduct.norm_tmul, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, ← mul_assoc]

/-- A hermitian line has a unit vector. -/
theorem exists_norm_eq_one {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (hL : Module.finrank ℂ L = 1) : ∃ e : L, ‖e‖ = 1 := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℂ) (hL ▸ one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  exact ⟨(‖v‖⁻¹ : ℂ) • v, by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- **The isometries of the source.** For hermitian lines, the isometries `A ⊗ B⁻¹ ⊗ C ⊗ D⁻¹ → ℂ`
are the maps of four vectors, linear in the first and the third and conjugate-linear in the others,
that multiply norms. -/
theorem bijective_ofIsometry (hA : Module.finrank ℂ A = 1) (hB : Module.finrank ℂ B = 1)
    (hC : Module.finrank ℂ C = 1) (hD : Module.finrank ℂ D = 1) :
    Function.Bijective fun Θ : (A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D) ≃ₗᵢ[ℂ] ℂ =>
      (⟨ofIsometry Θ, norm_ofIsometry Θ⟩ : {θ : A →ₗ[ℂ] B →ₗ⋆[ℂ] C →ₗ[ℂ] D →ₗ⋆[ℂ] ℂ //
        ∀ a b c d, ‖θ a b c d‖ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖}) := by
  obtain ⟨a, ha⟩ := exists_norm_eq_one hA
  obtain ⟨b, hb⟩ := exists_norm_eq_one hB
  obtain ⟨c, hc⟩ := exists_norm_eq_one hC
  obtain ⟨d, hd⟩ := exists_norm_eq_one hD
  let t : (A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D) := (a ⊗ₜ inverse b) ⊗ₜ (c ⊗ₜ inverse d)
  have ht : ‖t‖ = 1 := by simp [t, ha, hb, hc, hd]
  have hT : Module.finrank ℂ ((A ⊗[ℂ] Inverse B) ⊗[ℂ] (C ⊗[ℂ] Inverse D)) = 1 := by
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      hA, hC, finrank_inverse hB, finrank_inverse hD]
  constructor
  · intro Θ Θ' h
    have h' : Θ t = Θ' t := congr($h |>.1 a b c d)
    refine LinearIsometryEquiv.ext fun v => ?_
    rw [← HermitianLineCocycle.inner_smul_of_finrank_eq_one hT ht v, map_smul, map_smul, h']
  · rintro ⟨θ, hθ⟩
    have hs : ‖θ a b c d‖ = 1 := by rw [hθ, ha, hb, hc, hd]; norm_num
    refine ⟨HermitianLineCocycle.lineIsometry hT (Module.finrank_self ℂ) ht hs,
      Subtype.ext (LinearMap.ext fun a' => LinearMap.ext fun b' => LinearMap.ext fun c' =>
        LinearMap.ext fun d' => ?_)⟩
    rw [← HermitianLineCocycle.inner_smul_of_finrank_eq_one hA ha a',
      ← HermitianLineCocycle.inner_smul_of_finrank_eq_one hB hb b',
      ← HermitianLineCocycle.inner_smul_of_finrank_eq_one hC hc c',
      ← HermitianLineCocycle.inner_smul_of_finrank_eq_one hD hd d']
    simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
    have : HermitianLineCocycle.lineIsometry hT (Module.finrank_self ℂ) ht hs t = θ a b c d := by
      rw [HermitianLineCocycle.lineIsometry_apply, inner_self_eq_norm_sq_to_K, ht]
      simp
    rw [ofIsometry_apply, this]

end Isometry

section Classes

open HermitianLineCocycle

/-- Two cocycles with the same class in group cohomology differ by a coboundary. -/
theorem exists_eq_add_of_π_eq {k H : Type} [CommRing k] [Group H] {A : Rep.{0} k H} {n : ℕ}
    {f f' : (Fin (n + 1) → H) → A} (hf : inhomogeneousCochains.d A (n + 1) f = 0)
    (hf' : inhomogeneousCochains.d A (n + 1) f' = 0)
    (h : π A (n + 1) (cocyclesMk f' hf') = π A (n + 1) (cocyclesMk f hf)) :
    ∃ b : (Fin n → H) → A, f' = f + inhomogeneousCochains.d A n b := by
  let S := ShortComplex.mk (toCocycles A n (n + 1)) (π A (n + 1))
    (HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1))
  have hS : S.Exact := S.exact_of_g_is_cokernel
    ((inhomogeneousCochains A).homologyIsCokernel n (n + 1) (by simp))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS
    (cocyclesMk f' hf' - cocyclesMk f hf) (by rw [map_sub]; exact sub_eq_zero.2 h)
  refine ⟨b, ?_⟩
  have hb' := congrArg (iCocycles A (n + 1)) hb
  rw [map_sub, iCocycles_mk, iCocycles_mk] at hb'
  have h₁ : iCocycles A (n + 1) (S.f b) = inhomogeneousCochains.d A n b := by
    change iCocycles A (n + 1) (toCocycles A n (n + 1) b) = _
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, inhomogeneousCochains.d_def]
  rw [h₁] at hb'
  rw [hb']
  exact (add_sub_cancel f f').symm

variable {G : Type} [Group G]

/-- A number on the unit circle is determined by the unit of the complex numbers that it gives. -/
theorem toUnits_injective : Function.Injective Circle.toUnits := fun _ _ h =>
  Circle.ext (congrArg Units.val h)

/-- A function that the differential of the trivial representation kills is a 3-cocycle. -/
theorem isMulCocycle₃B_of_d_eq_zero {f : (Fin 3 → G) → Additive Circle}
    (hf : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3 f = 0) :
    IsMulCocycle₃B fun x y z => (f ![x, y, z]).toMul := by
  intro x y z w
  have h0 : Fin.contractNth 0 (· * ·) ![x, y, z, w] = ![x * y, z, w] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth 1 (· * ·) ![x, y, z, w] = ![x, y * z, w] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth 2 (· * ·) ![x, y, z, w] = ![x, y, z * w] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth 3 (· * ·) ![x, y, z, w] = ![x, y, z] := by
    ext i; fin_cases i <;> rfl
  have hd : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3 f ![x, y, z, w] =
      f ![y, z, w] + ∑ j : Fin 4, (-1 : ℤ) ^ ((j : ℕ) + 1) •
        f (Fin.contractNth j (· * ·) ![x, y, z, w]) := rfl
  rw [Fin.sum_univ_four, h0, h1, h2, h3, hf] at hd
  have key : ∀ p q r s t : Additive Circle, 0 = p + ((-1 : ℤ) ^ (0 + 1) • q +
      (-1 : ℤ) ^ (1 + 1) • r + (-1 : ℤ) ^ (2 + 1) • s + (-1 : ℤ) ^ (3 + 1) • t) →
        q + s = t + r + p := by
    intro p q r s t h
    norm_num at h
    rw [← add_zero (q + s), h]
    abel
  exact congrArg Additive.toMul (key _ _ _ _ _ hd)

/-- The class in `H³(G, 𝕋)` of a 3-cocycle with values in the circle group. -/
def circleClass {ω : G → G → G → Circle} (hω : IsMulCocycle₃B ω) :
    groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3 :=
  π (Rep.trivial ℤ G (Additive Circle)) 3
    (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (ω (x 0) (x 1) (x 2)))
      (d_circleThree_eq_zero hω))

/-- Two 3-cocycles with values in the circle group have one class in cohomology exactly when they
differ by the coboundary of a 2-cochain. -/
theorem circleClass_eq_iff {ω ω' : G → G → G → Circle} (hω : IsMulCocycle₃B ω)
    (hω' : IsMulCocycle₃B ω') : circleClass hω' = circleClass hω ↔ ∃ c : G → G → Circle, ∀ x y z,
      ω' x y z = ω x y z * (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_eq_add_of_π_eq (d_circleThree_eq_zero hω) (d_circleThree_eq_zero hω') h
    refine ⟨fun x y => (b ![x, y]).toMul, fun x y z => ?_⟩
    have h0 : Fin.contractNth 0 (· * ·) ![x, y, z] = ![x * y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : Fin.contractNth 1 (· * ·) ![x, y, z] = ![x, y * z] := by
      ext i; fin_cases i <;> rfl
    have h2 : Fin.contractNth 2 (· * ·) ![x, y, z] = ![x, y] := by
      ext i; fin_cases i <;> rfl
    have hd : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 2 b ![x, y, z] =
        b ![y, z] + ∑ j : Fin 3, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          b (Fin.contractNth j (· * ·) ![x, y, z]) := rfl
    rw [Fin.sum_univ_three, h0, h1, h2] at hd
    have h' := congrArg Additive.toMul ((congrFun hb ![x, y, z]).trans
      (congrArg (Additive.ofMul (ω x y z) + ·) hd))
    refine h'.trans ?_
    have key : ∀ w p q r s : Additive Circle, w + (p + ((-1 : ℤ) ^ (0 + 1) • q +
        (-1 : ℤ) ^ (1 + 1) • r + (-1 : ℤ) ^ (2 + 1) • s)) = w + (p + -q + r + -s) := by
      intro w p q r s
      norm_num
      abel
    exact congrArg Additive.toMul (key _ _ _ _ _)
  · rintro ⟨c, hc⟩
    refine π_circleThree_eq (fun x y => (c x y)⁻¹) (fun x y z => ?_) _ _
    rw [hc, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_inv, mul_assoc (ω x y z)]
    congr 1
    ac_rfl

/-- The class in `H³(G, 𝕋)` of a 2-cocycle with values in hermitian lines. -/
def lineClass (τ : HermitianLineCocycle G) :
    groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3 :=
  circleClass (τ.exists_circle_frameValue τ.nonempty_frame.some).choose_spec.1

/-- The class is that of the values on any frame. -/
theorem lineClass_eq (τ : HermitianLineCocycle G) (k : τ.Frame) {ω : G → G → G → Circle}
    (hω : IsMulCocycle₃B ω) (h : ∀ x y z, τ.frameValue k x y z = Circle.toUnits (ω x y z)) :
    lineClass τ = circleClass hω := by
  have h' := (τ.exists_circle_frameValue τ.nonempty_frame.some).choose_spec
  obtain ⟨c, -, hc⟩ := exists_frameValue_eq_mul τ k τ.nonempty_frame.some
  refine (circleClass_eq_iff hω h'.1).2 ⟨c, fun x y z => toUnits_injective ?_⟩
  rw [map_mul, ← h'.2, ← h, hc]

/-- **Isomorphism classes.** Two 2-cocycles with values in hermitian lines have one class in
`H³(G, 𝕋)` exactly when they are isomorphic. -/
theorem lineClass_eq_iff {τ τ' : HermitianLineCocycle G} :
    lineClass τ' = lineClass τ ↔ Nonempty (HermitianLineCocycle.Iso τ τ') := by
  have h := (τ.exists_circle_frameValue τ.nonempty_frame.some).choose_spec
  have h' := (τ'.exists_circle_frameValue τ'.nonempty_frame.some).choose_spec
  rw [nonempty_iso_iff τ τ' τ.nonempty_frame.some τ'.nonempty_frame.some]
  refine (circleClass_eq_iff h.1 h'.1).trans (exists_congr fun c => forall₃_congr fun x y z => ?_)
  rw [h.2, h'.2, ← map_mul, toUnits_injective.eq_iff]

/-- Every class in `H³(G, 𝕋)` is that of a 2-cocycle with values in hermitian lines. -/
theorem surjective_lineClass : Function.Surjective (lineClass (G := G)) := by
  intro q
  induction q using groupCohomology_induction_on with | h x => ?_
  let f : (Fin 3 → G) → Additive Circle := iCocycles (Rep.trivial ℤ G (Additive Circle)) 3 x
  have hf : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3 f = 0 := by
    rw [← inhomogeneousCochains.d_def]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((inhomogeneousCochains (Rep.trivial ℤ G (Additive Circle))).iCycles_d 3 4)) x
  have hω := isMulCocycle₃B_of_d_eq_zero hf
  refine ⟨ofMulCocycle₃ _ hω, (lineClass_eq _ (oneFrame _ hω) hω
    (frameValue_ofMulCocycle₃ _ hω)).trans (congrArg (ConcreteCategory.hom (π _ 3)) ?_)⟩
  refine (ModuleCat.mono_iff_injective (iCocycles _ 3)).1 inferInstance ?_
  refine (iCocycles_mk _ _).trans (funext fun g => congrArg f ?_)
  ext i; fin_cases i <;> rfl

end Classes

end

end Checks.GroupCocycles
