/-
Tests for the Zariski tangent space of a subset of an affine algebraic set.
-/
import Canon.CharacterVariety.GoldmanBracket.TangentSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Zariski tangent spaces: tests

The tangent vectors at a point are the linear forms on `𝔪/𝔪²`, for the maximal ideal `𝔪` of the
local ring.  In the affine plane the velocity of a curve that stays in a subset is tangent to the
subset, the tangent space of a parabola is its tangent line, and two crossing lines have the whole
plane as tangent space at the crossing and a line elsewhere.
-/

noncomputable section

open AlgebraicSet IsLocalRing

namespace ComparisonTheorems.GoldmanBracket.TangentSpaceSanity

section General

variable {k V : Type*} [Field k] {A : Subalgebra k (V → k)}

/-- A linear form that vanishes on the kernel of a linear map factors through the map. -/
theorem exists_dual_apply_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (T : M →ₗ[k] N) (D : Module.Dual k M) (h : ∀ f, T f = 0 → D f = 0) :
    ∃ φ : Module.Dual k N, ∀ f, φ (T f) = D f := by
  have hD : D ∈ LinearMap.range T.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨φ, hφ⟩ := hD
  exact ⟨φ, LinearMap.congr_fun hφ⟩

/-- A tangent vector vanishes on constants. -/
theorem apply_algebraMap {Z : Set V} {x : V} (D : tangentSpace A Z x) (r : k) :
    D.1 (algebraMap k A r) = 0 := by
  have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- The regular functions that vanish at a point form a prime ideal. -/
theorem isPrime_vanishingIdeal (x : V) : (vanishingIdeal A {x}).IsPrime := by
  refine ⟨fun h => one_ne_zero (α := k) ?_, fun {f h} hfh => ?_⟩
  · exact (h ▸ Submodule.mem_top : (1 : A) ∈ vanishingIdeal A {x}) x rfl
  · refine (mul_eq_zero.1 (hfh x rfl)).imp (fun h y hy => ?_) fun h y hy => ?_ <;>
      rwa [Set.mem_singleton_iff.1 hy]

/-- The **tangent space is the dual of `𝔪/𝔪²`**, for the maximal ideal `𝔪` of the local ring `O` of
the point: a linear form on `𝔪/𝔪²` is the same as a tangent vector. -/
theorem exists_dual_cotangentSpace_equiv (x : V) [(vanishingIdeal A {x}).IsPrime] (O : Type*)
    [CommRing O] [IsLocalRing O] [Algebra A O] [Algebra k O] [IsScalarTower k A O]
    [IsLocalization.AtPrime O (vanishingIdeal A {x})] :
    ∃ e : Module.Dual k (CotangentSpace O) ≃ₗ[k] tangentSpace A Set.univ x,
      ∀ φ f (hf : algebraMap A O f ∈ maximalIdeal O),
        (e φ).1 f = φ ((maximalIdeal O).toCotangent ⟨_, hf⟩) := by
  have hm : ∀ f : A, algebraMap A O f ∈ maximalIdeal O ↔ f.1 x = 0 := fun f => by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff O (vanishingIdeal A {x})]
    exact ⟨fun h => h x rfl, fun h y hy => by rwa [Set.mem_singleton_iff.1 hy]⟩
  -- the germ of a function, its value at the point subtracted
  let P : A →ₗ[k] maximalIdeal O :=
    { toFun := fun f => ⟨algebraMap A O (f - algebraMap k A (f.1 x)), (hm _).2 (by simp)⟩
      map_add' := fun f h => Subtype.ext (by simp [add_sub_add_comm])
      map_smul' := fun r f => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k A O]
        ring) }
  have hP : ∀ f, (P f).1 = algebraMap A O f - algebraMap k O (f.1 x) := fun f => by
    show algebraMap A O (f - algebraMap k A (f.1 x)) = _
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
  let T : maximalIdeal O →ₗ[k] CotangentSpace O := (maximalIdeal O).toCotangent.restrictScalars k
  -- the germs of functions span the cotangent space
  have hsurj : ∀ y, ∃ f, T (P f) = y := fun y => by
    obtain ⟨z, rfl⟩ := (maximalIdeal O).toCotangent_surjective y
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (vanishingIdeal A {x}).primeCompl z.1
    have hs : s.1.1 x ≠ 0 := fun h => s.2 fun y hy => by rwa [Set.mem_singleton_iff.1 hy]
    have ha : a.1 x = 0 := (hm a).1 (hz ▸ Ideal.mul_mem_right _ _ z.2)
    refine ⟨(s.1.1 x)⁻¹ • a, (maximalIdeal O).toCotangent_eq.2 ?_⟩
    have h1 : algebraMap A O ((s.1.1 x)⁻¹ • s.1 - 1) ∈ maximalIdeal O := (hm _).2 (by simp [hs])
    rw [pow_two]
    convert Ideal.mul_mem_mul z.2 h1 using 1
    rw [hP, map_sub, map_one, mul_sub, mul_one, Algebra.smul_def, Algebra.smul_def, map_mul,
      map_mul, ← hz]
    simp [ha]
    ring
  -- if the germ lies in the square of the maximal ideal, the derivatives are zero
  have hsq : ∀ (D : tangentSpace A Set.univ x), ∀ f ∈ vanishingIdeal A {x} ^ 2, D.1 f = 0 :=
    fun D f hf => by
    rw [pow_two] at hf
    refine Submodule.mul_induction_on (C := fun r => D.1 r = 0) hf (fun a ha b hb => ?_)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    rw [D.2.1, ha x rfl, hb x rfl, zero_mul, zero_mul, add_zero]
  have hker : ∀ (D : tangentSpace A Set.univ x) f, T (P f) = 0 → D.1 f = 0 := fun D f hf => by
    have h2 : algebraMap A O (f - algebraMap k A (f.1 x)) ∈ maximalIdeal O ^ 2 :=
      ((maximalIdeal O).toCotangent_eq_zero _).1 hf
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (vanishingIdeal A {x}) O, ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff (vanishingIdeal A {x}).primeCompl O] at h2
    obtain ⟨⟨b, s⟩, hb⟩ := h2
    rw [← map_mul] at hb
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (vanishingIdeal A {x}).primeCompl O).1 hb
    have hv : ∀ s : (vanishingIdeal A {x}).primeCompl, s.1.1 x ≠ 0 := fun s h =>
      s.2 fun y hy => by rwa [Set.mem_singleton_iff.1 hy]
    have h3 := hsq D _ (Ideal.mul_mem_left _ t.1 b.2)
    rw [← ht, D.2.1, D.2.1, map_sub, apply_algebraMap, sub_zero] at h3
    simpa [hv s, hv t] using h3
  let F : Module.Dual k (CotangentSpace O) →ₗ[k] tangentSpace A Set.univ x :=
    { toFun := fun φ => ⟨φ ∘ₗ T ∘ₗ P, fun f h => by
        have h2 : T (P (f * h)) = T (f.1 x • P h + h.1 x • P f) :=
          (maximalIdeal O).toCotangent_eq.2 <| by
            rw [pow_two]
            convert Ideal.mul_mem_mul (P f).2 (P h).2 using 1
            simp only [hP, Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def,
              MulMemClass.coe_mul, Pi.mul_apply, map_mul]
            ring
        refine (congrArg φ h2).trans ?_
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        rfl, fun f hf => by
        have : f = 0 := Subtype.ext (funext fun y => hf y trivial)
        rw [this, map_zero]⟩
      map_add' := fun φ ψ => rfl
      map_smul' := fun r φ => rfl }
  refine ⟨LinearEquiv.ofBijective F ⟨fun φ ψ h => LinearMap.ext fun y => ?_, fun D => ?_⟩,
    fun φ f hf => ?_⟩
  · obtain ⟨f, rfl⟩ := hsurj y
    exact congrArg (fun D => D.1 f) h
  · obtain ⟨φ, hφ⟩ := exists_dual_apply_eq (T ∘ₗ P) D.1 (hker D)
    exact ⟨φ, Subtype.ext (LinearMap.ext hφ)⟩
  · refine congrArg (fun z => φ (T z)) (Subtype.ext ?_)
    rw [hP, (hm f).1 hf, map_zero, sub_zero]

/-- At a point where a function that vanishes on `Z` is not zero the only vector tangent to `Z` is
zero. -/
theorem tangentSpace_eq_bot {Z : Set V} {x : V} {f : A} (hf : ∀ z ∈ Z, f.1 z = 0)
    (hx : f.1 x ≠ 0) : tangentSpace A Z x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun D hD => LinearMap.ext fun h => ?_
  have h1 : D (f * h) = 0 := hD.2 _ fun z hz => by simp [hf z hz]
  rw [hD.1, hD.2 f hf, mul_zero, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left hx

/-- A point has no tangent vector but zero. -/
theorem tangentSpace_singleton (x : V) : tangentSpace A {x} x = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun D hD => LinearMap.ext fun h => ?_
  have h1 : D (h - algebraMap k A (h.1 x)) = 0 := hD.2 _ fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    simp
  rwa [map_sub, apply_algebraMap ⟨D, hD⟩, sub_zero] at h1

/-- A vector tangent to a subset is tangent to every larger subset. -/
theorem tangentSpace_mono {Z W : Set V} (h : Z ⊆ W) (x : V) :
    tangentSpace A Z x ≤ tangentSpace A W x :=
  fun _ hD => ⟨hD.1, fun f hf => hD.2 f fun z hz => hf z (h hz)⟩

end General

section Plane

/-- The polynomial functions on the affine plane. -/
def planeRing : Subalgebra ℂ (ℂ × ℂ → ℂ) := Algebra.adjoin ℂ {Prod.fst, Prod.snd}

/-- The first coordinate of the plane. -/
def coordX : planeRing := ⟨Prod.fst, Algebra.subset_adjoin (by simp)⟩

/-- The second coordinate of the plane. -/
def coordY : planeRing := ⟨Prod.snd, Algebra.subset_adjoin (by simp)⟩

/-- Polynomial functions are differentiable. -/
theorem differentiable (f : planeRing) : Differentiable ℂ f.1 := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact differentiable_fst
    · exact differentiable_snd
  | algebraMap r => exact differentiable_const r
  | add f h _ _ hf hh => exact hf.add hh
  | mul f h _ _ hf hh => exact hf.mul hh

/-- The velocity of a curve that stays in a subset of the plane is tangent to the subset. -/
theorem exists_tangent_of_curve {Z : Set (ℂ × ℂ)} {c : ℂ → ℂ × ℂ} {v : ℂ × ℂ}
    (hc : HasDerivAt c v 0) (hZ : ∀ t, c t ∈ Z) :
    ∃ D : tangentSpace planeRing Z (c 0), ∀ f, HasDerivAt (fun t => f.1 (c t)) (D.1 f) 0 := by
  have h : ∀ f : planeRing, HasDerivAt (fun t => f.1 (c t)) (fderiv ℂ f.1 (c 0) v) 0 := fun f =>
    (differentiable f (c 0)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc
  let D : planeRing →ₗ[ℂ] ℂ :=
    { toFun := fun f => fderiv ℂ f.1 (c 0) v
      map_add' := fun f h' => (h (f + h')).unique ((h f).add (h h'))
      map_smul' := fun r f => (h (r • f)).unique ((h f).const_mul r) }
  refine ⟨⟨D, fun f h' => ?_, fun f hf => ?_⟩, h⟩
  · refine ((h (f * h')).unique ((h f).mul (h h'))).trans ?_
    show _ = f.1 (c 0) * fderiv ℂ h'.1 (c 0) v + h'.1 (c 0) * fderiv ℂ f.1 (c 0) v
    ring
  · have h0 : (fun t => f.1 (c t)) = fun _ => 0 := funext fun t => hf _ (hZ t)
    exact (h0 ▸ h f).unique (hasDerivAt_const 0 0)

/-- A tangent vector of the plane is determined by its two coordinates. -/
theorem tangent_ext {Z : Set (ℂ × ℂ)} {p : ℂ × ℂ} {D E : tangentSpace planeRing Z p}
    (hX : D.1 coordX = E.1 coordX) (hY : D.1 coordY = E.1 coordY) : D = E := by
  refine Subtype.ext (LinearMap.ext fun ⟨f, hf⟩ => ?_)
  induction hf using Algebra.adjoin_induction with
  | mem f hm =>
    rcases hm with rfl | rfl
    · exact hX
    · exact hY
  | algebraMap r => exact (apply_algebraMap D r).trans (apply_algebraMap E r).symm
  | add f h hf hh h1 h2 =>
    exact (map_add D.1 ⟨f, hf⟩ ⟨h, hh⟩).trans
      ((congrArg₂ (· + ·) h1 h2).trans (map_add E.1 ⟨f, hf⟩ ⟨h, hh⟩).symm)
  | mul f h hf hh h1 h2 =>
    refine (D.2.1 ⟨f, hf⟩ ⟨h, hh⟩).trans (Eq.trans ?_ (E.2.1 ⟨f, hf⟩ ⟨h, hh⟩).symm)
    rw [h1, h2]

/-- The vector `(a, b)` is tangent to the subset `Z` of the plane at `p`. -/
def IsTangent (Z : Set (ℂ × ℂ)) (p : ℂ × ℂ) (a b : ℂ) : Prop :=
  ∃ D : tangentSpace planeRing Z p, D.1 coordX = a ∧ D.1 coordY = b

/-- The velocity of a curve in `Z`, given by its coordinates, is tangent to `Z`. -/
theorem isTangent_of_curve {Z : Set (ℂ × ℂ)} {p : ℂ × ℂ} {a b : ℂ} (c d : ℂ → ℂ)
    (hc : HasDerivAt c a 0) (hd : HasDerivAt d b 0) (hp : (c 0, d 0) = p)
    (hZ : ∀ t, (c t, d t) ∈ Z) : IsTangent Z p a b := by
  subst hp
  obtain ⟨D, hD⟩ := exists_tangent_of_curve (hc.prodMk hd) hZ
  exact ⟨D, (hD coordX).unique hc, (hD coordY).unique hd⟩

/-- The tangent space of the parabola `y = x²` at `(s, s²)` is the line of slope `2 s`. -/
theorem isTangent_parabola_iff (s a b : ℂ) :
    IsTangent {p | p.2 = p.1 ^ 2} (s, s ^ 2) a b ↔ b = 2 * s * a := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    have h : D.1 (coordY - coordX * coordX) = 0 := D.2.2 _ fun p (hp : p.2 = p.1 ^ 2) => by
      show p.2 - p.1 * p.1 = 0
      rw [hp]; ring
    rw [map_sub, D.2.1, sub_eq_zero] at h
    rw [h]
    show s * _ + s * _ = _
    ring
  · rintro rfl
    have hc : HasDerivAt (fun t : ℂ => s + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const a).const_add s
    refine isTangent_of_curve _ (fun t => (s + t * a) ^ 2) hc ?_ (by simp) fun t => rfl
    exact (hc.pow 2).congr_deriv (by simp)

/-- Two crossing lines have a tangent plane at the crossing. -/
theorem isTangent_cross_zero (a b : ℂ) : IsTangent {p | p.1 * p.2 = 0} (0, 0) a b := by
  obtain ⟨D, hD⟩ := isTangent_of_curve (Z := {p | p.1 * p.2 = 0}) (p := (0, 0)) (fun t => t)
    (fun _ => 0) (hasDerivAt_id 0) (hasDerivAt_const 0 0) rfl fun t => mul_zero t
  obtain ⟨E, hE⟩ := isTangent_of_curve (Z := {p | p.1 * p.2 = 0}) (p := (0, 0)) (fun _ => 0)
    (fun t => t) (hasDerivAt_const 0 0) (hasDerivAt_id 0) rfl fun t => zero_mul t
  exact ⟨a • D + b • E, by simp [hD.1, hE.1], by simp [hD.2, hE.2]⟩

/-- Away from the crossing two crossing lines have a tangent line. -/
theorem isTangent_cross_one_iff (a b : ℂ) :
    IsTangent {p | p.1 * p.2 = 0} (1, 0) a b ↔ b = 0 := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    have h : D.1 (coordX * coordY) = 0 := D.2.2 _ fun p hp => hp
    rw [D.2.1] at h
    simpa [coordX, coordY] using h
  · rintro rfl
    have hc : HasDerivAt (fun t : ℂ => 1 + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const a).const_add 1
    exact isTangent_of_curve _ (fun _ => 0) hc (hasDerivAt_const 0 0) (by simp)
      fun t => mul_zero (1 + t * a)

end Plane

end ComparisonTheorems.GoldmanBracket.TangentSpaceSanity

end
