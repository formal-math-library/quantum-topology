import Canon.Alexander.Module
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.Split
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Alexander.TorusBundle
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Alexander.Homology
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.Alexander.FiniteCyclicCover
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.DoubleCover
import Canon.Lemmas.Alexander.SplitSpacePolynomial
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.TwistedAlexander.Group
import Mathlib.LinearAlgebra.Matrix.ZPow
import Canon.Lemmas.Checks.AlexanderZeroSurgery

/-!
# Tests for Alexander modules and Alexander polynomials
-/

namespace Alexander.Sanity

open LaurentPolynomial
open scoped Manifold ContDiff

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- The class in the Alexander module of an element of the kernel of `φ`. -/
def cls (k : φ.ker) : Alexander.Module φ hφ :=
  Additive.ofMul (Abelianization.of k)

/-- The variable `T` sends the class of an element `k` of the kernel to the class of
`g * k * g⁻¹`, for every `g` that `φ` sends to the generator `1`. -/
theorem T_smul_cls (g : G) (hg : φ g = Multiplicative.ofAdd 1) (k : φ.ker) :
    (T 1 : ℤ[T;T⁻¹]) • cls φ hφ k =
      cls φ hφ ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩ :=
  T_one_smul_mk φ hφ g hg k

/-- A constant Laurent polynomial acts on the Alexander module as an integer. -/
theorem C_smul_eq_zsmul (a : ℤ) (x : Alexander.Module φ hφ) : (C a : ℤ[T;T⁻¹]) • x = a • x :=
  C_smul φ hφ a x

/-- The Alexander module of the infinite cyclic group, with the identity as surjection, is
zero. -/
theorem subsingleton_module_int :
    Subsingleton (Alexander.Module (MonoidHom.id (Multiplicative ℤ)) Function.surjective_id) := by
  refine ⟨fun x y => ?_⟩
  induction x using Module.induction_on with
  | h k =>
    induction y using Module.induction_on with
    | h l =>
      have : k = l := Subtype.ext (k.2.trans l.2.symm)
      rw [this]

/-- Every module `M` over the Laurent polynomials is an Alexander module: that of the semidirect
product `M ⋊ ℤ` in which `n : ℤ` acts on `M` as multiplication by `T ^ n`, with its projection
onto `ℤ`. -/
theorem nonempty_linearEquiv_split (M : Type*) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
    (θ : Multiplicative ℤ →* MulAut (Multiplicative M))
    (hθ : ∀ (n : Multiplicative ℤ) (x : Multiplicative M),
      θ n x = Multiplicative.ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd)) :
    Nonempty (Alexander.Module
      (SemidirectProduct.rightHom : Multiplicative M ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
      SemidirectProduct.rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] M) :=
  ⟨Module.ofSplit θ (MonoidHom.id (Multiplicative M)) (fun n x => by rw [hθ]; rfl)
    Function.surjective_id (by
      rw [commutator_eq_bot]
      exact (MonoidHom.ker_eq_bot_iff _).2 Function.injective_id)⟩

/-- In the semidirect product `ℤ[T;T⁻¹] ⋊ ℤ`, where `n : ℤ` acts as multiplication by `T ^ n`,
the variable `T` sends the class of the Laurent polynomial `1` to the class of `T`. -/
theorem T_smul_cls_split (θ : Multiplicative ℤ →* MulAut (Multiplicative ℤ[T;T⁻¹]))
    (hθ : ∀ (n : Multiplicative ℤ) (x : Multiplicative ℤ[T;T⁻¹]),
      θ n x = Multiplicative.ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) * x.toAdd)) :
    (T 1 : ℤ[T;T⁻¹]) • cls
        (SemidirectProduct.rightHom :
          Multiplicative ℤ[T;T⁻¹] ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
        SemidirectProduct.rightHom_surjective
        ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1),
          MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)⟩ =
      cls
        (SemidirectProduct.rightHom :
          Multiplicative ℤ[T;T⁻¹] ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
        SemidirectProduct.rightHom_surjective
        ⟨SemidirectProduct.inl (Multiplicative.ofAdd (T 1)),
          MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)⟩ := by
  have h := T_one_smul_mk
    (SemidirectProduct.rightHom :
      Multiplicative ℤ[T;T⁻¹] ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
    SemidirectProduct.rightHom_surjective (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    (SemidirectProduct.rightHom_inr _)
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1),
          MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)⟩
  refine h.trans (congrArg (Module.mk _ _) (Subtype.ext ?_))
  change SemidirectProduct.inr (Multiplicative.ofAdd 1) *
    SemidirectProduct.inl (Multiplicative.ofAdd 1) *
    (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ = _
  rw [← map_inv, ← SemidirectProduct.inl_aut, hθ]
  simp

/-- The Alexander polynomials of the circle are the units of the ring of Laurent polynomials. -/
theorem isAlexanderPolynomial_circle_iff_isUnit (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial Circle Δ ↔ IsUnit Δ :=
  isAlexanderPolynomial_circle_iff Δ

/-- The constant `1` is an Alexander polynomial of the circle. -/
theorem isAlexanderPolynomial_circle_one : IsAlexanderPolynomial Circle 1 :=
  (isAlexanderPolynomial_circle_iff 1).2 isUnit_one

/-- The zero polynomial is not an Alexander polynomial of the circle. -/
theorem not_isAlexanderPolynomial_circle_zero : ¬ IsAlexanderPolynomial Circle 0 := by
  rw [isAlexanderPolynomial_circle_iff]
  exact not_isUnit_zero

/-- The real line has no Alexander polynomial. -/
theorem not_isAlexanderPolynomial_real (Δ : ℤ[T;T⁻¹]) : ¬ IsAlexanderPolynomial ℝ Δ :=
  not_isAlexanderPolynomial_of_simplyConnectedSpace Δ

/-- The Alexander polynomials of the unknot, that is, of the complement of the standard unknot
in the three-sphere, are the units `± T ^ n` of the ring of Laurent polynomials. -/
theorem isAlexanderPolynomial_unknot_complement_iff_isUnit (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ↔ IsUnit Δ :=
  isAlexanderPolynomial_unknot_complement_iff Δ

/-- The constant `1` is an Alexander polynomial of the unknot. -/
theorem isAlexanderPolynomial_unknot_complement_one :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) 1 :=
  (isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one

/-- The polynomial `T ^ 2 - T + 1` of the trefoil knot is not an Alexander polynomial of the
unknot. -/
theorem not_isAlexanderPolynomial_unknot_complement_trefoil :
    ¬ IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (T 2 - T 1 + 1) := by
  rw [isAlexanderPolynomial_unknot_complement_iff]
  intro h
  have h3 := h.map (eval₂ (RingHom.id ℤ) (-1 : ℤˣ))
  rw [map_add, map_sub, eval₂_T, eval₂_T, map_one] at h3
  norm_num at h3
  exact absurd (Int.isUnit_iff.mp h3) (by decide)

/-- **Every knot has an Alexander polynomial.**  The complement of a knot in the 3-sphere has
an Alexander polynomial. -/
theorem exists_isAlexanderPolynomial_knot_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ :=
  Alexander.exists_isAlexanderPolynomial_knot_complement K

/-- The Alexander polynomial of a knot in the 3-sphere is not zero, and its value at `1` is
`1` or `-1`. -/
theorem eval₂_one_of_isAlexanderPolynomial_knot_complement
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial ↥K.complement Δ) :
    Δ ≠ 0 ∧ (eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1) :=
  ⟨h.ne_zero_of_knot, h.eval₂_one_of_knot⟩

/-- **The Alexander polynomial of a knot is symmetric.**  Every Alexander polynomial `Δ` of a
knot in the 3-sphere satisfies `Δ(T⁻¹) = T ^ j Δ(T)` for an integer `j`. -/
theorem exists_invert_eq_T_mul_of_isAlexanderPolynomial_knot_complement
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial ↥K.complement Δ) : ∃ j : ℤ, invert Δ = T j * Δ :=
  h.exists_invert_eq_of_knot

/-- **The symmetric Alexander polynomial of a knot.**  Among the Alexander polynomials of a knot
in the 3-sphere, which differ by the units `± T ^ k`, exactly one satisfies `Δ(T⁻¹) = Δ(T)` and
`Δ(1) = 1`. -/
theorem existsUnique_isAlexanderPolynomial_knot_complement_and_invert_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ ∧ invert Δ = Δ ∧
      eval₂ (RingHom.id ℤ) 1 Δ = 1 :=
  existsUnique_isAlexanderPolynomial_and_isConwayNormalized K

/-- **The trefoil.**  The Alexander polynomials of the complement in the 3-sphere of the torus
knot `T(2, 3)` are the Laurent polynomials `± t ^ k (t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_trefoil_complement_iff (h : Int.gcd 2 3 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  isAlexanderPolynomial_torusKnot_two_three_complement_iff h Δ

/-- The symmetric Alexander polynomial of the trefoil, the one with `Δ(T⁻¹) = Δ(T)` and
`Δ(1) = 1`, is `T - 1 + T⁻¹`. -/
theorem isAlexanderPolynomial_trefoil_complement_and_invert_eq_iff (h : Int.gcd 2 3 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ∧ invert Δ = Δ ∧
        eval₂ (RingHom.id ℤ) 1 Δ = 1 ↔ Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ

/-- The constant `1`, the Alexander polynomial of the unknot, is not an Alexander polynomial of
the trefoil. -/
theorem not_isAlexanderPolynomial_trefoil_complement_one (h : Int.gcd 2 3 = 1) :
    ¬ IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement 1 :=
  not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit h isUnit_one

/-- The mirror image `T(-3, 2)` of the trefoil `T(3, 2)` has the same Alexander polynomials. -/
theorem isAlexanderPolynomial_mirror_trefoil_complement_iff (h : Int.gcd (-3) 2 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot (-3) 2 h).complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  isAlexanderPolynomial_torusKnot_neg_three_two_complement_iff h Δ

/-- The Alexander polynomials of the complement of the torus knot `T(2, 5)` are the Laurent
polynomials `± t ^ k (t ^ 4 - t ^ 3 + t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_cinquefoil_complement_iff (h : Int.gcd 2 5 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ ↔
      Associated Δ (T 4 - T 3 + T 2 - T 1 + 1) :=
  isAlexanderPolynomial_torusKnot_two_five_complement_iff h Δ

/-- **Torus knots.**  For coprime nonzero `p` and `q`, the Alexander polynomials of the
complement of the torus knot `T(p, q)` are the Laurent polynomials `Δ` with
`Δ (t ^ p - 1) (t ^ q - 1) = ± t ^ k (t ^ (p q) - 1) (t - 1)`. -/
theorem isAlexanderPolynomial_torusKnot_complement_iff_associated_mul (p q : ℤ)
    (h : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot p q h).complement Δ ↔
      Associated (Δ * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)) :=
  isAlexanderPolynomial_torusKnot_complement_iff p q h hp hq Δ

/-- **The zero surgery.**  The Alexander polynomials of a knot `K` in an integral homology
`3`-sphere may be read off from the knot complement or from the closed manifold `N` obtained from
the zero surgery on `K`, with the first homology of its infinite cyclic covering: the two spaces
have the same Alexander polynomials. -/
theorem isAlexanderPolynomial_zeroSurgery_iff {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {A : Knot.Tube K} (hA : A.IsZeroFramed) {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery oY A (fun _ => 0) (fun _ => 1) oN) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial N Δ ↔ IsAlexanderPolynomial ↥K.complement Δ :=
  Checks.AlexanderZeroSurgery.isAlexanderPolynomial_iff hY hA hN Δ

/-- The torus has no Alexander polynomial: its first homology has rank two, so no surjection of
its fundamental group onto the integers has the commutator subgroup as kernel. -/
theorem not_isAlexanderPolynomial_torus (Δ : ℤ[T;T⁻¹]) :
    ¬ IsAlexanderPolynomial (Circle × Circle) Δ :=
  Alexander.not_isAlexanderPolynomial_torus Δ

/-- Two disjoint circles have no Alexander polynomial, although each of them has the Alexander
polynomial `1`: the space has to be path connected. -/
theorem not_isAlexanderPolynomial_two_circles (Δ : ℤ[T;T⁻¹]) :
    ¬ IsAlexanderPolynomial (Circle × Bool) Δ := by
  intro h
  have := h.1
  have h1 := (isPreconnected_univ.image (Prod.snd : Circle × Bool → Bool)
    continuous_snd.continuousOn).subsingleton
  exact absurd (h1 ⟨((1 : Circle), true), trivial, rfl⟩ ⟨((1 : Circle), false), trivial, rfl⟩)
    (by decide)

/-- Homeomorphic spaces have the same Alexander polynomials. -/
theorem isAlexanderPolynomial_iff_of_homeomorph {C D : Type*} [TopologicalSpace C]
    [TopologicalSpace D] (e : C ≃ₜ D) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔ IsAlexanderPolynomial D Δ :=
  Alexander.isAlexanderPolynomial_iff_of_homeomorph e Δ

/-- The Alexander polynomial is well defined up to units and the substitution `T ↦ T⁻¹`, which
exchanges the two generators of the first homology: if `Δ₀` is an Alexander polynomial of a
space, its Alexander polynomials are the Laurent polynomials that differ by a unit from `Δ₀` or
from the image of `Δ₀` under `T ↦ T⁻¹`. -/
theorem isAlexanderPolynomial_iff_associated_or {C : Type*} [TopologicalSpace C]
    {Δ₀ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ₀) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔ Associated Δ Δ₀ ∨ Associated Δ (invert Δ₀) :=
  h.iff_associated_or Δ

/-- The base point does not matter: the Alexander polynomials of a path connected space can be
read off from its fundamental group at any point. -/
theorem isAlexanderPolynomial_iff_exists_of_basepoint {C : Type*} [TopologicalSpace C]
    [PathConnectedSpace C] (x : C) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔
      ∃ (φ : FundamentalGroup C x →* Multiplicative ℤ) (hφ : Function.Surjective φ),
        φ.ker = commutator (FundamentalGroup C x) ∧
          _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ :=
  isAlexanderPolynomial_iff_of_pathConnectedSpace x Δ

/-- The Alexander module depends only on the isomorphism class of the pair `(G, φ)`: an
isomorphism of groups that is compatible with the surjections onto the integers induces a linear
equivalence of Alexander modules. -/
theorem nonempty_linearEquiv_of_mulEquiv {H : Type*} [Group H] (ψ : H →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) (e : G ≃* H) (he : ψ.comp e.toMonoidHom = φ) :
    Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module ψ hψ) :=
  ⟨Module.congr φ hφ ψ hψ e he⟩

/-- Replacing `φ` by `φ⁻¹`, the other surjection with the same kernel, replaces the Alexander
module by its conjugate: the same abelian group, on which a Laurent polynomial `p` acts as its
image under `T ↦ T⁻¹` did. -/
theorem exists_addEquiv_inv (hφ' : Function.Surjective ⇑φ⁻¹) :
    ∃ f : Alexander.Module φ⁻¹ hφ' ≃+ Alexander.Module φ hφ,
      (∀ k : G, ∀ hk : k ∈ φ.ker, ∀ hk' : k ∈ (φ⁻¹).ker,
        f (cls φ⁻¹ hφ' ⟨k, hk'⟩) = cls φ hφ ⟨k, hk⟩) ∧
      ∀ (p : ℤ[T;T⁻¹]) (x : Alexander.Module φ⁻¹ hφ'), f (p • x) = invert p • f x :=
  ⟨Module.addEquivOfKerEq φ hφ hφ' (ker_inv φ), fun _ _ _ => rfl,
    Module.addEquivOfKerEq_inv_smul φ hφ hφ'⟩

/-- The Alexander polynomials of a space are closed under the substitution `T ↦ T⁻¹`, which
exchanges the two generators of the first homology. -/
theorem isAlexanderPolynomial_invert_iff {C : Type*} [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C (invert Δ) ↔ IsAlexanderPolynomial C Δ := by
  constructor
  · intro h
    refine (h.iff_associated_or Δ).2 (Or.inr ?_)
    rw [involutive_invert]
  · intro h
    exact (h.iff_associated_or (invert Δ)).2 (Or.inr (Associated.refl _))

/-- Two points of `ℝ² × ℝ` are related when the second is the image of the first under one of
the maps `(x, s) ↦ (A ^ n x + v, s + n)`, for an integer `n` and an integer vector `v`, where `A`
is the matrix `!![0, -1; 1, 1]` of order six. These maps form a group that acts freely and
properly discontinuously, and the quotient is the torus bundle over the circle with monodromy
`A`, a closed three-manifold with infinite cyclic first homology. -/
def torusBundleRel (p q : (Fin 2 → ℝ) × ℝ) : Prop :=
  ∃ (n : ℤ) (v : Fin 2 → ℤ),
    q = (Matrix.mulVec ((!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) p.1 +
      (fun i => (v i : ℝ)), p.2 + n)

/-- **A space whose Alexander polynomial is not a unit.**  The Alexander polynomials of the torus
bundle over the circle with monodromy `!![0, -1; 1, 1]` are the Laurent polynomials
`± T ^ k (T ^ 2 - T + 1)`: the characteristic polynomial of the monodromy, which is also the
Alexander polynomial of the trefoil knot. -/
theorem isAlexanderPolynomial_torusBundle_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial (Quot torusBundleRel) Δ ↔ Associated Δ (T 2 - T 1 + 1) := by
  have hpow : ∀ n : ℤ, TorusBundle.realMonodromy n =
      (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ n := by
    intro n
    let f : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ :=
      (Int.castRingHom ℝ).mapMatrix
    have h1 : f (TorusBundle.monodromy : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, TorusBundle.monodromy]
    have h2 : ∀ u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, f (u : Matrix (Fin 2) (Fin 2) ℤ) =
        ((Units.map f.toMonoidHom u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℝ) := fun u => rfl
    change f ((TorusBundle.monodromy ^ n : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [← h1, h2, map_zpow, Matrix.coe_units_zpow, ← h2]
  have hrel : torusBundleRel =
      (MulAction.orbitRel TorusBundle.DeckGroup ((Fin 2 → ℝ) × ℝ)).r := by
    funext p q
    apply propext
    rw [show (MulAction.orbitRel TorusBundle.DeckGroup ((Fin 2 → ℝ) × ℝ)).r p q ↔
      (MulAction.orbitRel TorusBundle.DeckGroup ((Fin 2 → ℝ) × ℝ)).r q p from
        ⟨fun h => (MulAction.orbitRel _ _).symm h, fun h => (MulAction.orbitRel _ _).symm h⟩]
    constructor
    · rintro ⟨n, v, rfl⟩
      refine ⟨⟨Multiplicative.ofAdd (TorusBundle.Lattice.vec.symm v), Multiplicative.ofAdd n⟩, ?_⟩
      change ((TorusBundle.realMonodromy n).mulVec p.1 + _, p.2 + (n : ℝ)) = _
      rw [hpow]
      rfl
    · rintro ⟨γ, rfl⟩
      refine ⟨γ.right.toAdd, TorusBundle.Lattice.vec γ.left.toAdd, ?_⟩
      rw [← hpow]
      rfl
  rw [hrel]
  exact TorusBundle.isAlexanderPolynomial_space_iff Δ

/-- The polynomial `T ^ 2 - T + 1` is an Alexander polynomial of the torus bundle. -/
theorem isAlexanderPolynomial_torusBundle :
    IsAlexanderPolynomial (Quot torusBundleRel) (T 2 - T 1 + 1) :=
  (isAlexanderPolynomial_torusBundle_iff _).2 (Associated.refl _)

/-- The constant `1` is not an Alexander polynomial of the torus bundle. -/
theorem not_isAlexanderPolynomial_torusBundle_one :
    ¬ IsAlexanderPolynomial (Quot torusBundleRel) 1 := fun h =>
  TorusBundle.not_isUnit (((isAlexanderPolynomial_torusBundle_iff 1).1 h).isUnit isUnit_one)

/-- The value at `T = 1` of a nonzero Alexander polynomial of a space is `1` or `-1`. -/
theorem eval₂_one_of_isAlexanderPolynomial {C : Type*} [TopologicalSpace C] {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial C Δ) (h0 : Δ ≠ 0) :
    eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1 :=
  h.eval₂_one h0

/-- The value at `T = -1` of a nonzero Alexander polynomial of a space is odd. -/
theorem odd_eval₂_neg_one_of_isAlexanderPolynomial {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) (h0 : Δ ≠ 0) :
    Odd (eval₂ (RingHom.id ℤ) (-1) Δ) :=
  h.odd_eval₂_neg_one h0

/-- A space has an Alexander polynomial exactly when it is path connected and its fundamental
group has a surjective homomorphism onto the infinite cyclic group whose kernel is the commutator
subgroup, that is, when its first homology is infinite cyclic. -/
theorem exists_isAlexanderPolynomial_iff_infinite_cyclic (C : Type*) [TopologicalSpace C] :
    (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial C Δ) ↔
      PathConnectedSpace C ∧ ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ),
        Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup C x) :=
  exists_isAlexanderPolynomial_iff C

/-- If the kernel of `φ` is the commutator subgroup, then `T - 1` acts surjectively on the
Alexander module. -/
theorem surjective_T_smul_sub_of_ker_eq_commutator (hker : φ.ker = commutator G) :
    Function.Surjective fun x : Alexander.Module φ hφ => (T 1 : ℤ[T;T⁻¹]) • x - x :=
  Module.surjective_T_smul_sub φ hφ hker

/-- The Alexander module always has an order. -/
theorem exists_isOrder :
    ∃ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ :=
  exists_isOrder_module φ hφ

/-- The Alexander module is the first homology of the infinite cyclic covering, the variable `T`
acting as a generating deck transformation. Let `p : E → X` be a covering map that is the
quotient by an action of the group of integers on a path connected space `E`, and let `e` be a
point of `E`. Then the fundamental group of `X` at `p e` has a surjective homomorphism `ψ` onto
the integers whose kernel is the image of the fundamental group of `E`, and the Alexander module
of `ψ` is isomorphic to the first singular homology of `E` with integer coefficients, by an
isomorphism of abelian groups that carries multiplication by `T` to the map induced by the deck
transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_addEquiv_homology_covering {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) [PathConnectedSpace E]
    (e : E) :
    ∃ (ψ : FundamentalGroup X (p e) →* Multiplicative ℤ) (hψ : Function.Surjective ψ),
      ψ.ker = (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range ∧
      ∃ Φ : Alexander.Module ψ hψ ≃+
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
        ∀ m, Φ ((T 1 : ℤ[T;T⁻¹]) • m) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom
            (Φ m) :=
  ⟨(Hurewicz.monodromyInt hp e)⁻¹, surjective_inv (Hurewicz.monodromyInt_surjective hp e),
    (ker_inv _).trans (Hurewicz.ker_monodromyInt hp e), exists_addEquiv_homology_vadd hp e⟩

/-- **The Alexander polynomial of a knot as a characteristic polynomial.**  Let `K` be a knot in
the 3-sphere and `p : E → S³ ∖ K` a covering map that is the quotient by an action of the group
of integers on a path connected space `E`, an infinite cyclic covering of the knot complement.
Then the first singular homology of `E` with rational coefficients is finite dimensional, and
some Alexander polynomial of `K` agrees, up to a unit of `ℚ[T;T⁻¹]`, with the characteristic
polynomial of the map induced on it by the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_isAlexanderPolynomial_associated_charpoly_deck
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] [AddAction ℤ E]
    {p : E → ↥K.complement} (hp : IsAddQuotientCoveringMap p ℤ) :
    ∃ _ : _root_.Module.Finite ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)),
      ∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ ∧
        Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
          (Polynomial.toLaurent (LinearMap.charpoly
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
              (ModuleCat.of ℚ ℚ)).map
                (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom)) :=
  exists_isAlexanderPolynomial_associated_charpoly_vadd K hp

/-- **The Alexander polynomial as a characteristic polynomial.**  If the Alexander module is a
free abelian group of finite rank, as for a fibred knot, then the characteristic polynomial of
multiplication by `T`, the monodromy, is an order of it. -/
theorem isOrder_charpoly_of_free [_root_.Module.Free ℤ (Alexander.Module φ hφ)]
    [_root_.Module.Finite ℤ (Alexander.Module φ hφ)] :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ)
      (Polynomial.toLaurent (LinearMap.charpoly
        (Algebra.lsmul ℤ ℤ (Alexander.Module φ hφ) (T 1 : ℤ[T;T⁻¹])))) :=
  isOrder_toLaurent_charpoly_mulT ℤ (Alexander.Module φ hφ)

/-- **The Alexander module as group homology.**  Let `A` be a representation of `G` on a free
module of rank one over `ℤ[t, t⁻¹]` on which `g` acts as multiplication by `t ^ φ(g)`. The
Alexander module of `(G, φ)` is isomorphic to the first homology `H₁(G; A)` of Mathlib, by an
isomorphism of abelian groups that exchanges `t` and `t⁻¹`: on the chains of Mathlib `t` acts on
the abelianised kernel through `k ↦ g⁻¹ * k * g`. -/
theorem exists_addEquiv_groupHomology {G : Type} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (A : Rep ℤ[T;T⁻¹] G)
    (hA : ∀ (g : G) (a : A), A.ρ g a = (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • a)
    (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    ∃ f : Alexander.Module φ hφ ≃+ groupHomology.H1 A,
      ∀ (p : ℤ[T;T⁻¹]) (x : Alexander.Module φ hφ), f (p • x) = invert p • f x :=
  ⟨moduleAddEquivH1 φ hφ A hA ε, moduleAddEquivH1_smul φ hφ A hA ε⟩

/-- **Link with twisted Alexander polynomials.**  The orders of the Alexander module of `(G, φ)`
are the images under `t ↦ t⁻¹` of the twisted Alexander polynomials of degree one of `(G, φ)` for
the trivial representation on `ℤ`. -/
theorem isOrder_iff_isGroupPolynomial {G : Type} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ↔
      TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ G ℤ) 1 (invert Δ) := by
  have hA : ∀ (g : G)
      (a : Rep.of (TwistedAlexanderB.coefficientRep φ (Representation.trivial ℤ G ℤ))),
      (Rep.of (TwistedAlexanderB.coefficientRep φ (Representation.trivial ℤ G ℤ))).ρ g a =
        (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • a := by
    intro g
    change ∀ a : TensorProduct ℤ ℤ[T;T⁻¹] ℤ,
      TwistedAlexanderB.coefficientRep φ (Representation.trivial ℤ G ℤ) g a = _
    intro a
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul p r =>
      change (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) •
        (Representation.trivial ℤ G ℤ g).baseChange ℤ[T;T⁻¹] (TensorProduct.tmul ℤ p r) = _
      rw [LinearMap.baseChange_tmul, Representation.trivial_apply]
  have h := isOrder_H1_iff φ hφ
    (Rep.of (TwistedAlexanderB.coefficientRep φ (Representation.trivial ℤ G ℤ))) hA
    (TensorProduct.AlgebraTensorModule.rid ℤ ℤ[T;T⁻¹] ℤ[T;T⁻¹]) (invert Δ)
  rw [involutive_invert] at h
  exact h.symm

/-- For `t` with `φ t` the generator, the class of `g * t ^ (-φ g)` is a crossed homomorphism in
`g`: the map sending `g` to the pair of `φ g` and this class is a homomorphism to the semidirect
product of the integers and the Alexander module, in which `n` acts as multiplication by
`T ^ n`. -/
theorem cls_mul_zpow_neg_mul (t : G) (ht : φ t = Multiplicative.ofAdd 1) (g h : G) :
    cls φ hφ ⟨g * h * t ^ (-(φ (g * h)).toAdd), mul_zpow_neg_mem_ker φ ht (g * h)⟩ =
      cls φ hφ ⟨g * t ^ (-(φ g).toAdd), mul_zpow_neg_mem_ker φ ht g⟩ +
        (T (φ g).toAdd : ℤ[T;T⁻¹]) •
          cls φ hφ ⟨h * t ^ (-(φ h).toAdd), mul_zpow_neg_mem_ker φ ht h⟩ := by
  have h1 := T_smul_mk φ hφ g ⟨h * t ^ (-(φ h).toAdd), mul_zpow_neg_mem_ker φ ht h⟩
  change Module.mk φ hφ _ = Module.mk φ hφ _ + (T (φ g).toAdd : ℤ[T;T⁻¹]) • Module.mk φ hφ _
  rw [h1, add_comm, ← Module.mk_mul]
  congr 1
  apply Subtype.ext
  change g * h * t ^ (-(φ (g * h)).toAdd) =
    g * (h * t ^ (-(φ h).toAdd)) * g⁻¹ * (g * t ^ (-(φ g).toAdd))
  rw [map_mul, toAdd_mul, neg_add_rev, zpow_add]
  group

/-- **The finite cyclic coverings.**  Let `t` be an element that `φ` sends to the generator,
and `k` a natural number. The quotient of the Alexander module `M` by `(T ^ k - 1) M` is
isomorphic to the abelianisation of the subgroup `φ⁻¹(k ℤ)` of `G`, the group of the `k`-fold
cyclic covering, modulo the class of `t ^ k`; the isomorphism sends the class of an element of
the kernel of `φ` to its class. -/
theorem exists_addEquiv_quotient_T_pow_sub_one (t : G) (ht : φ t = Multiplicative.ofAdd 1)
    (k : ℕ) :
    ∃ f : (Alexander.Module φ hφ ⧸ (Ideal.span {(T k - 1 : ℤ[T;T⁻¹])} • ⊤ :
          Submodule ℤ[T;T⁻¹] (Alexander.Module φ hφ))) ≃+
        Additive (Abelianization ↥((Subgroup.zpowers (Multiplicative.ofAdd (k : ℤ))).comap φ)) ⧸
          AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
            (⟨t ^ k, pow_mem_comap_zpowers φ ht k⟩ :
              ↥((Subgroup.zpowers (Multiplicative.ofAdd (k : ℤ))).comap φ)))),
      ∀ x : φ.ker, f (Submodule.Quotient.mk (cls φ hφ x)) =
        QuotientAddGroup.mk (Additive.ofMul (Abelianization.of
          (Subgroup.inclusion (ker_le_comap_zpowers φ k) x))) :=
  Module.exists_addEquiv_quotient_comap_zpowers φ hφ ht k

/-- **The double cyclic covering of a knot.**  Let `φ` be a homomorphism of the group of a knot
in the 3-sphere onto the integers, `t` an element that `φ` sends to the generator, and `Δ` an
Alexander polynomial of the knot. The abelianisation of the subgroup `φ⁻¹(2 ℤ)` modulo the class
of `t ^ 2`, which by the preceding test is isomorphic to the Alexander module modulo
`T ^ 2 - 1`, is finite and has `|Δ(-1)|` elements. -/
theorem natCard_quotient_comap_zpowers_two_of_isAlexanderPolynomial_knot_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement)
    (φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    {t : FundamentalGroup ↥K.complement x} (ht : φ t = Multiplicative.ofAdd 1) {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial ↥K.complement Δ) :
    Finite (Additive (Abelianization
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
        (⟨t ^ 2, pow_mem_comap_zpowers φ ht 2⟩ :
          ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) ∧
    Nat.card (Additive (Abelianization
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
        (⟨t ^ 2, pow_mem_comap_zpowers φ ht 2⟩ :
          ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) =
      (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs := by
  obtain ⟨n, P, ⟨e⟩, hdet⟩ := Module.exists_square_presentation_of_knot K x (MulEquiv.refl _) φ hφ
  have hP : IsAlexanderPolynomial ↥K.complement P.det :=
    isAlexanderPolynomial_complement_of_isOrder K x φ hφ hdet
  have hassoc : Associated P.det Δ :=
    (hP.associated_or h).elim id fun h' => h'.trans h.associated_invert_of_knot
  have hnat : (eval₂ (RingHom.id ℤ) (-1) P.det).natAbs = (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs :=
    Int.natAbs_eq_iff_associated.2 (hassoc.map (eval₂ (RingHom.id ℤ) (-1)))
  have hne : eval₂ (RingHom.id ℤ) (-1) P.det ≠ 0 := by
    intro h0
    have hodd := hP.odd_eval₂_neg_one hP.ne_zero_of_knot
    rw [h0] at hodd
    exact (Int.not_odd_iff_even.2 ⟨0, rfl⟩) hodd
  rw [← hnat]
  exact Module.natCard_quotient_comap_zpowers_two φ hφ (ker_eq_commutator_of_knot K x φ hφ) P e
    hne ht

/-- A finitely generated Alexander module is a torsion module when the kernel of `φ` is the
commutator subgroup, as it is for the group of a knot. -/
theorem isTorsion_of_ker_eq_commutator (hker : φ.ker = commutator G)
    [_root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ)] :
    _root_.Module.IsTorsion ℤ[T;T⁻¹] (Alexander.Module φ hφ) :=
  Module.isTorsion φ hφ hker

/-- The Alexander module of a knot in the 3-sphere, for any homomorphism of the knot group onto
the integers, is a finitely generated torsion module over `ℤ[T;T⁻¹]`. -/
theorem finite_and_isTorsion_module_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement)
    (φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) ∧
      _root_.Module.IsTorsion ℤ[T;T⁻¹] (Alexander.Module φ hφ) :=
  have h := Module.finite_of_knot K x φ hφ
  ⟨h, Module.isTorsion φ hφ (ker_eq_commutator_of_knot K x φ hφ)⟩

/-- **Fox calculus computes the orders of the Alexander module.**  Let `G = ⟨x | r⟩` be the group
presented by finitely many relators `r` on finitely many generators, and `φ` a homomorphism of
`G` onto the integers. Push the Alexander matrix of the presentation, whose entries are the
images of the Fox derivatives in the group ring of the abelianised group, to `ℤ[T;T⁻¹]` along
`φ`. Then the orders of the Alexander module of `(G, φ)` are the generators of the smallest
principal ideal that contains the first elementary ideal of this matrix. -/
theorem isOrder_iff_elementaryIdeal_one_matrix {α ι : Type*} [DecidableEq α] [Fintype α]
    [Finite ι] (r : ι → FreeGroup α)
    (φ : PresentedGroup (Set.range r) →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (d : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d ↔
      ((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
          ((AddMonoidAlgebra.of ℤ ℤ).comp (Abelianization.lift φ)))).elementaryIdeal 1 ≤
            Ideal.span {d} ∧
        ∀ e : ℤ[T;T⁻¹], ((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
          ((AddMonoidAlgebra.of ℤ ℤ).comp (Abelianization.lift φ)))).elementaryIdeal 1 ≤
            Ideal.span {e} → e ∣ d := by
  have h : (Abelianization.lift φ).comp
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) =
        φ.comp (PresentedGroup.mk (Set.range r)) := by
    ext a
    simp
  rw [map_lift_matrix, h]
  exact isOrder_module_iff_elementaryIdeal_one r (PresentedGroup.mk (Set.range r))
    (PresentedGroup.mk_surjective _) (QuotientGroup.ker_mk' _) φ hφ d

/-- The relator `x y x (y x y)⁻¹` of the presentation `⟨x, y | x y x = y x y⟩` of the group of
the trefoil knot. -/
def trefoilRelator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- **The trefoil group.**  For the group `⟨x, y | x y x = y x y⟩` of the trefoil knot and
every homomorphism onto the integers, the orders of the Alexander module are the Laurent
polynomials `± T ^ k (T ^ 2 - T + 1)`. -/
theorem isOrder_module_trefoilGroup_iff
    (φ : PresentedGroup {trefoilRelator} →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  isOrder_module_braidRelation_iff (PresentedGroup.mk {trefoilRelator})
    (QuotientGroup.ker_mk' _) φ (PresentedGroup.mk_surjective _) hφ Δ

/-- The Alexander module of the trefoil group is not zero: the constant `1` is not an order of
it. -/
theorem not_isOrder_module_trefoilGroup_one
    (φ : PresentedGroup {trefoilRelator} →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ¬ _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) 1 := fun h =>
  TorusBundle.not_isUnit
    (((isOrder_module_trefoilGroup_iff φ hφ 1).1 h).isUnit isUnit_one)

/-- **The Alexander polynomial does not see a finite Alexander module.**  The module with three
elements on which `T` acts as `-1` is the Alexander module of a space that has the Alexander
polynomial `1`, although the module is not zero. -/
theorem isAlexanderPolynomial_splitSpace_threeModule :
    IsAlexanderPolynomial (SplitSpace ThreeModule) 1 :=
  Alexander.isAlexanderPolynomial_splitSpace_threeModule

/-- **The Alexander polynomial is an order, not a generator of the annihilator.**  The sum of two
copies of the Alexander module `ℤ[T;T⁻¹] / (T ^ 2 - T + 1)` of the trefoil is the Alexander module
of a space whose Alexander polynomials are `± T ^ k (T ^ 2 - T + 1) ^ 2`. -/
theorem isAlexanderPolynomial_splitSpace_prod_iff (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomial
    (SplitSpace ((ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])}) ×
      (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])}))) Δ ↔
        Associated Δ ((T 2 - T 1 + 1) ^ 2) :=
  Alexander.isAlexanderPolynomial_splitSpace_prod_iff Δ

end Alexander.Sanity
