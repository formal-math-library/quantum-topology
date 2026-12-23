/-
The maps of the surgery exact triangle are exact for every type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurveInvariant.Models
import Canon.Lemmas.BorderedFloer.CurveTwist.Duality
import Canon.Published2.HatFloer

/-!
# The maps of the surgery exact triangle

The type D structures of the solid tori of slopes `∞`, `-1` and `0` form a short exact sequence. So
the complexes of morphisms from one type D structure to these three give an exact triangle.

## Main results

* `Checks.SurgeryTriangle.isExactTriangle_compose`: the triangle is exact for every type D structure.
* `Checks.SurgeryTriangle.isExactTriangle_homologyMap`: the exact triangle of a short exact sequence
  of complexes that splits as one of vector spaces.
-/

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveTwist BorderedFloer.TorusAlgebra
  Published2 Published2.HatFloer

namespace Checks.SurgeryTriangle

section Split

variable {K A B C : Type*} [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module K A] [Module K B] [Module K C] {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} {dC : C →ₗ[K] C}
  {i : A →ₗ[K] B} {p : B →ₗ[K] C} {θ : C →ₗ[K] A} {r : B →ₗ[K] A} {s : C →ₗ[K] B}

/-- A short exact sequence of complexes that splits as one of vector spaces gives an exact triangle,
with the connecting map that measures how far the section is from a map of complexes. -/
theorem isExactTriangle_homologyMap (hi : ∀ a, i (dA a) = dB (i a)) (hp : ∀ b, p (dB b) = dC (p b))
    (hθ : ∀ c, θ (dC c) = dA (θ c)) (hpi : ∀ a, p (i a) = 0) (hri : ∀ a, r (i a) = a)
    (hps : ∀ c, p (s c) = c) (hsum : ∀ b, i (r b) + s (p b) = b) (hdd : ∀ b, dB (dB b) = 0)
    (hs : ∀ c, dB (s c) = s (dC c) + i (θ c)) :
    IsExactTriangle (homologyMap p hp) (homologyMap θ hθ) (homologyMap i hi) := by
  have hinj : Function.Injective i := Function.LeftInverse.injective hri
  have hd : ∀ b, dB b = i (dA (r b) + θ (p b)) + s (dC (p b)) := fun b => by
    conv_lhs => rw [← hsum b]
    rw [map_add, hs, ← hi, map_add]
    abel
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      replace ha : dA a = θ c := ha
      have hb : dB (s c - i a) = 0 := by
        rw [map_sub, hs, LinearMap.mem_ker.1 hc, map_zero, zero_add, ← hi, ha, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨s c - i a, hb⟩, ?_⟩
      rw [homologyMap_mk]
      congr 2
      rw [map_sub, hps, hpi, sub_zero]
    · rintro ⟨x, hx⟩
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [homologyMap_mk] at hx
      obtain ⟨c', hc'⟩ := (Submodule.Quotient.eq _).1 hx
      replace hc' : dC c' = p b - c := hc'
      have hb0 : dB b = 0 := hb
      have h1 := hd b
      rw [← hp, hb0, map_zero, map_zero, add_zero, eq_comm, ← map_zero i] at h1
      have h2 := hinj h1
      refine ⟨-(r b) - θ c', ?_⟩
      show dA (-(r b) - θ c') = θ c
      rw [map_sub, map_neg, ← hθ, hc', map_sub]
      linear_combination (norm := abel) -h2
  · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b, hb⟩
      replace hb : dB b = i a := hb
      have hc : dC (p b) = 0 := by rw [← hp, hb, hpi]
      refine ⟨Submodule.Quotient.mk ⟨p b, hc⟩, ?_⟩
      rw [homologyMap_mk]
      refine (Submodule.Quotient.eq _).2 ⟨-(r b), ?_⟩
      show dA (-(r b)) = θ (p b) - a
      have h1 := hd b
      rw [hc, map_zero, add_zero, hb] at h1
      rw [hinj h1, map_neg]
      abel
    · rintro ⟨x, hx⟩
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [homologyMap_mk] at hx
      obtain ⟨a', ha'⟩ := (Submodule.Quotient.eq _).1 hx
      replace ha' : dA a' = θ c - a := ha'
      refine ⟨s c - i a', ?_⟩
      show dB (s c - i a') = i a
      rw [map_sub, hs, LinearMap.mem_ker.1 hc, map_zero, zero_add, ← hi, ha', map_sub]
      abel
  · obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [homologyMap_mk, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨c, hc⟩
      replace hc : dC c = p b := hc
      have hb' : i (r b - θ c) = b - dB (s c) := by
        rw [hs, map_sub, hc]
        linear_combination (norm := abel) hsum b
      have ha : dA (r b - θ c) = 0 := by
        refine hinj ?_
        rw [hi, hb', map_sub, LinearMap.mem_ker.1 hb, hdd, sub_zero, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨r b - θ c, ha⟩, ?_⟩
      rw [homologyMap_mk]
      refine (Submodule.Quotient.eq _).2 ⟨-(s c), ?_⟩
      show dB (-(s c)) = i (r b - θ c) - b
      rw [hb', map_neg]
      abel
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [homologyMap_mk] at hx
      obtain ⟨b', hb'⟩ := (Submodule.Quotient.eq _).1 hx
      replace hb' : dB b' = i a - b := hb'
      refine ⟨-(p b'), ?_⟩
      show dC (-(p b')) = p b
      rw [map_neg, ← hp, hb', map_sub, hpi, zero_sub, neg_neg]

end Split

/-- The structure of the solid torus of slope `-1` is the one that the library has already. -/
theorem minusOneTorus_eq : minusOneTorus = CurveInvariantModel.slopeOne := by
  unfold minusOneTorus CurveInvariantModel.slopeOne
  congr 1
  decide +kernel

/-- The twist carries the solid torus of slope `-1` to that of slope `0`. -/
theorem isHomotopyEquivalent_twist_minusOneTorus :
    (twist minusOneTorus).IsHomotopyEquivalent zeroTorus := by
  let f : Matrix (TwistGen minusOneTorus.idem) (Fin 1) TorusAlgebra :=
    Matrix.of fun x _ => Sum.elim ![ι 0, ρ {2}] (fun _ => 0) x
  let g : Matrix (Fin 1) (TwistGen minusOneTorus.idem) TorusAlgebra :=
    Matrix.of fun _ x => Sum.elim ![ι 0, 0] (fun _ => ρ {1}) x
  let h : Matrix (TwistGen minusOneTorus.idem) (TwistGen minusOneTorus.idem) TorusAlgebra :=
    Matrix.of fun x y => Sum.elim ![0, Sum.elim ![0, 0] (fun _ => ι 1) y] (fun _ => 0) x
  refine ⟨f, g, h, 0, ?_, ?_, ?_, fun x y => by simp, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) y <;> fin_cases y
    · fin_cases x <;> decide +kernel
    · exact (by decide +kernel : ι 1 * 0 * ι 0 = 0)
  · rintro x (y | y) <;> fin_cases x
    · fin_cases y <;> decide +kernel
    · exact (by decide +kernel : ι 0 * ρ {1} * ι 1 = ρ {1})
  · rintro (x | x) (y | y)
    · fin_cases x <;> fin_cases y <;> decide +kernel
    · fin_cases x
      · exact (by decide +kernel : ι 0 * 0 * ι 1 = 0)
      · exact (by decide +kernel : ι 1 * ι 1 * ι 1 = ι 1)
    · fin_cases y
      · exact (by decide +kernel : ι 1 * 0 * ι 0 = 0)
      · exact (by decide +kernel : ι 1 * 0 * ι 1 = 0)
    · exact (by decide +kernel : ι 1 * 0 * ι 1 = 0)
  all_goals decide +kernel

/-- The solid torus of slope `∞` is the dual of that of slope `0`. -/
theorem isHomotopyEquivalent_dual_zeroTorus :
    infinityTorus.IsHomotopyEquivalent (dual zeroTorus) := by
  refine CurveUniqueness.isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => ?_)
    fun x y => ?_
  · fin_cases x
    decide +kernel
  · fin_cases x
    fin_cases y
    decide +kernel

/-- **The triangle is exact** for every type D structure, geometric or not. -/
theorem isExactTriangle_compose {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) :
    IsExactTriangle (compose N projection) (compose N connection) (compose N inclusion) := by
  have hS : zeroTorus.IsCompatible minusOneTorus !![ι 0, 0] := fun x y => by
    fin_cases x; fin_cases y <;> decide +kernel
  have hR : minusOneTorus.IsCompatible infinityTorus !![0; ι 1] := fun x y => by
    fin_cases x <;> fin_cases y <;> decide +kernel
  let i : morphisms N infinityTorus →ₗ[ZMod 2] morphisms N minusOneTorus :=
    postcomp N inclusion.1.2
  let p : morphisms N minusOneTorus →ₗ[ZMod 2] morphisms N zeroTorus := postcomp N projection.1.2
  let θ : morphisms N zeroTorus →ₗ[ZMod 2] morphisms N infinityTorus := postcomp N connection.1.2
  refine isExactTriangle_homologyMap (i := i) (p := p) (θ := θ) (r := postcomp N hR)
    (s := postcomp N hS) _ _ _
    (fun f => Subtype.ext ?_) (fun f => Subtype.ext ?_) (fun f => Subtype.ext ?_)
    (fun f => Subtype.ext ?_)
    (fun f => LinearMap.congr_fun (morphismDiff_comp_self N minusOneTorus) f)
    fun f => Subtype.ext ?_
  · show f.1 * inclusion.1.1 * projection.1.1 = 0
    rw [Matrix.mul_assoc, show inclusion.1.1 * projection.1.1 = 0 by decide +kernel, Matrix.mul_zero]
  · show f.1 * inclusion.1.1 * !![0; ι 1] = f.1
    rw [Matrix.mul_assoc, show inclusion.1.1 * !![0; ι 1] = infinityTorus.idMatrix by decide +kernel,
      CurveExistence.mul_idMatrix f.2]
  · show f.1 * !![ι 0, 0] * projection.1.1 = f.1
    rw [Matrix.mul_assoc, show !![ι 0, 0] * projection.1.1 = zeroTorus.idMatrix by decide +kernel,
      CurveExistence.mul_idMatrix f.2]
  · show f.1 * !![0; ι 1] * inclusion.1.1 + f.1 * projection.1.1 * !![ι 0, 0] = f.1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      show !![0; ι 1] * inclusion.1.1 + projection.1.1 * !![ι 0, 0] = minusOneTorus.idMatrix by
        decide +kernel, CurveExistence.mul_idMatrix f.2]
  · show N.δ * (f.1 * !![ι 0, 0]) + f.1 * !![ι 0, 0] * minusOneTorus.δ =
      (N.δ * f.1 + f.1 * zeroTorus.δ) * !![ι 0, 0] + f.1 * connection.1.1 * inclusion.1.1
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      add_assoc, ← Matrix.mul_add, show !![ι 0, 0] * minusOneTorus.δ =
        zeroTorus.δ * !![ι 0, 0] + connection.1.1 * inclusion.1.1 by decide +kernel]

end Checks.SurgeryTriangle
