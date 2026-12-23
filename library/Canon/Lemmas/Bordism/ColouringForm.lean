/-
The standard hermitian form of the colouring theory, and adjoints of span maps.
-/
import Canon.Lemmas.Bordism.AdjointForms
import Canon.Lemmas.Bordism.Colouring
import Mathlib.Algebra.Star.BigOperators

/-!
# The standard hermitian form on functions on colourings

Let `k` be a commutative ring with a star.  The functions on a finite type `X` with values in `k`
carry the standard form `⟨f, g⟩ = ∑ a, star (f a) * g a` (`LinearMap.starForm`); it is hermitian
and non-degenerate, and for a span `A ← S → B` of finite types the two span maps, one in each
direction, are adjoint to one another (`LinearMap.starForm_spanMap`).

The colouring theory `BordismB.colouringTQFT k κ m` sends a closed manifold to the functions on
the finite set of its colourings and a bordism to the map of the span of restrictions to the two
ends.  A bordism with the opposite orientation has the same colourings and its two ends exchange
their roles, so its map is the adjoint for the standard forms
(`BordismB.Colouring.form_map_reverse`).  The standard forms may be multiplied by a weight of the
manifold (`BordismB.Colouring.weightedForm`), and keep those of their laws which the weight
respects.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

noncomputable section

namespace LinearMap

variable (k : Type*) [CommRing k] [StarRing k]

/-- The standard hermitian form on the functions on a finite type `X`, conjugate-linear in the
first argument and linear in the second: `⟨f, g⟩ = ∑ a, star (f a) * g a`. -/
def starForm (X : Type*) [Finite X] : (X → k) →ₗ⋆[k] (X → k) →ₗ[k] k :=
  let _ : Fintype X := Fintype.ofFinite X
  mk₂'ₛₗ (starRingEnd k) (RingHom.id k) (fun f g => ∑ a : X, star (f a) * g a)
    (fun f₁ f₂ g => by
      simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib])
    (fun c f g => by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply, Finset.mul_sum,
        mul_assoc])
    (fun f g₁ g₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c f g => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring)

variable {k}

/-- The formula for the standard form, for any enumeration of the finite type. -/
theorem starForm_apply {X : Type*} [Fintype X] (f g : X → k) :
    starForm k X f g = ∑ a : X, star (f a) * g a := by
  unfold starForm
  simp only [mk₂'ₛₗ_apply]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The standard form is hermitian. -/
theorem starForm_symm {X : Type*} [Finite X] (f g : X → k) :
    starForm k X g f = star (starForm k X f g) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [starForm_apply, starForm_apply, star_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [star_mul', star_star, mul_comm]

/-- The standard form is non-degenerate: every linear functional on the functions on `X` is
`g ↦ ⟨f, g⟩` for exactly one function `f`. -/
theorem starForm_bijective {X : Type*} [Finite X] : Function.Bijective (starForm k X) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    funext a
    have h := congrArg (fun φ : (X → k) →ₗ[k] k => φ (Pi.single a 1)) hf
    simp only [starForm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, zero_apply] at h
    simpa using congrArg star h
  · intro φ
    refine ⟨fun a => star (φ (Pi.single a 1)), LinearMap.ext fun g => ?_⟩
    rw [starForm_apply]
    simp only [star_star]
    conv_rhs => rw [pi_apply_eq_sum_univ φ g]
    exact Finset.sum_congr rfl fun a _ => by
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext b
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl

/-- The maps of a span of finite types in its two directions are adjoint for the standard
forms. -/
theorem starForm_spanMap {A B S : Type*} [Finite A] [Finite B] [Finite S] (p : S → A) (q : S → B)
    (f : A → k) (g : B → k) :
    starForm k B (spanMap k p q f) g = starForm k A f (spanMap k q p g) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype S := Fintype.ofFinite S
  rw [starForm_apply, starForm_apply]
  simp only [spanMap_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h₁ : ∀ b : B, star (if q s = b then f (p s) else 0) * g b =
      if q s = b then star (f (p s)) * g (q s) else 0 := by
    intro b
    split_ifs with hb
    · rw [hb]
    · rw [star_zero, zero_mul]
  have h₂ : ∀ a : A, star (f a) * (if p s = a then g (q s) else 0) =
      if p s = a then star (f (p s)) * g (q s) else 0 := by
    intro a
    split_ifs with ha
    · rw [ha]
    · rw [mul_zero]
  simp only [h₁, h₂, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end LinearMap

namespace BordismB

universe u

variable {m : ℕ}

namespace Colouring

variable (k : Type u) [CommRing k] [StarRing k] (κ : Type) [Finite κ]

/-- The standard hermitian form of the colouring theory on the module of a closed manifold `S`,
the functions on the colourings of `S`: `⟨f, g⟩ = ∑ c, star (f c) * g c`. -/
def form (m : ℕ) (S : ClosedOrientedManifold m) :
    (colouringTQFT k κ m).obj S →ₗ⋆[k] (colouringTQFT k κ m).obj S →ₗ[k] k :=
  LinearMap.starForm k (LocallyConstant S.carrier κ)

variable {k κ}

/-- The standard forms of the colouring theory are hermitian. -/
theorem form_symm (S : ClosedOrientedManifold m) (x y : (colouringTQFT k κ m).obj S) :
    form k κ m S y x = star (form k κ m S x y) :=
  LinearMap.starForm_symm x y

/-- The standard forms of the colouring theory are non-degenerate. -/
theorem form_bijective (S : ClosedOrientedManifold m) : Function.Bijective (form k κ m S) :=
  LinearMap.starForm_bijective

/-- In the colouring theory the map of a bordism with the opposite orientation is the adjoint,
for the standard forms, of the map of the bordism. -/
theorem form_map_reverse {S T : ClosedOrientedManifold m} (W : S ⟶ T)
    (x : (colouringTQFT k κ m).obj S) (y : (colouringTQFT k κ m).obj T) :
    form k κ m T (((colouringTQFT k κ m).map W).hom x) y =
      form k κ m S x (((colouringTQFT k κ m).map (Hom.reverse W : T ⟶ S)).hom y) := by
  obtain ⟨W', rfl⟩ := Hom.exists_rep W
  exact LinearMap.starForm_spanMap (resIn W') (resOut W') x y

variable (κ) in
/-- The unit of the colouring theory has norm one. -/
theorem form_map_ε :
    form k κ m (𝟙_ (ClosedOrientedManifold m)) ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))
      ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k)) = 1 := by
  classical
  let _ : Fintype (LocallyConstant (ClosedOrientedManifold.empty m).carrier κ) := Fintype.ofFinite _
  obtain ⟨c₀, hc₀⟩ := exists_forall_eq_empty m κ
  refine (LinearMap.starForm_apply (unitMap k κ m 1) (unitMap k κ m 1)).trans ?_
  refine (Finset.sum_eq_single c₀ (fun c _ hc => absurd (hc₀ c) hc)
    (fun hc => absurd (Finset.mem_univ _) hc)).trans ?_
  rw [unitMap_apply, star_one, one_mul]

/-- In the colouring theory the reverse of a bordism out of the empty manifold is the pairing with
the vector of the bordism. -/
theorem form_map_reverse_vector {S : ClosedOrientedManifold m}
    (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S) (y : (colouringTQFT k κ m).obj S) :
    ((colouringTQFT k κ m).map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom y =
      (ε (colouringTQFT k κ m).toFunctor).hom (form k κ m S (((colouringTQFT k κ m).map W).hom
        ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))) y) :=
  TQFT.map_reverse_vector_of_map_reverse (colouringTQFT k κ m) (form k κ m) (form_map_ε κ)
    (fun W x y => form_map_reverse W x y) W y

/-- The standard forms of the colouring theory are preserved by the isomorphisms of
orientation-preserving diffeomorphisms. -/
theorem form_map_ofDiffeo {S T : ClosedOrientedManifold m}
    (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier) (hf : S.orientation.Preserves T.orientation f)
    (x y : (colouringTQFT k κ m).obj S) :
    form k κ m T (((colouringTQFT k κ m).map (Hom.ofDiffeo f hf : S ⟶ T)).hom x)
        (((colouringTQFT k κ m).map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) = form k κ m S x y :=
  TQFT.form_map_ofDiffeo_of_map_reverse (colouringTQFT k κ m) (form k κ m)
    (fun W x y => form_map_reverse W x y) f hf x y

variable (k κ) in
/-- The standard forms of the colouring theory, multiplied on every manifold by its weight. -/
def weightedForm (w : ClosedOrientedManifold m → k) (S : ClosedOrientedManifold m) :
    (colouringTQFT k κ m).obj S →ₗ⋆[k] (colouringTQFT k κ m).obj S →ₗ[k] k :=
  w S • form k κ m S

theorem weightedForm_apply (w : ClosedOrientedManifold m → k) (S : ClosedOrientedManifold m)
    (x y : (colouringTQFT k κ m).obj S) : weightedForm k κ w S x y = w S * form k κ m S x y :=
  rfl

/-- With a self-conjugate weight the form is hermitian. -/
theorem weightedForm_symm {w : ClosedOrientedManifold m → k} {S : ClosedOrientedManifold m}
    (hw : star (w S) = w S) (x y : (colouringTQFT k κ m).obj S) :
    weightedForm k κ w S y x = star (weightedForm k κ w S x y) := by
  rw [weightedForm_apply, weightedForm_apply, star_mul', hw, form_symm S x y]

/-- With an invertible weight the form is non-degenerate. -/
theorem weightedForm_bijective {w : ClosedOrientedManifold m → k} {S : ClosedOrientedManifold m}
    (hw : IsUnit (w S)) : Function.Bijective (weightedForm k κ w S) :=
  (LinearEquiv.smulOfUnit hw.unit : ((colouringTQFT k κ m).obj S →ₗ[k] k) ≃ₗ[k] _).bijective.comp
    (form_bijective S)

/-- When the ends of a bordism have the same weight, its reverse gives the adjoint. -/
theorem weightedForm_map_reverse {w : ClosedOrientedManifold m → k}
    {S T : ClosedOrientedManifold m} (hw : w T = w S) (W : S ⟶ T)
    (x : (colouringTQFT k κ m).obj S) (y : (colouringTQFT k κ m).obj T) :
    weightedForm k κ w T (((colouringTQFT k κ m).map W).hom x) y =
      weightedForm k κ w S x (((colouringTQFT k κ m).map (Hom.reverse W : T ⟶ S)).hom y) := by
  rw [weightedForm_apply, weightedForm_apply, hw, form_map_reverse]

/-- When the boundary has weight one, the reverse of a bordism out of the empty manifold is the
pairing with its vector. -/
theorem weightedForm_map_reverse_vector {w : ClosedOrientedManifold m → k}
    {S : ClosedOrientedManifold m} (hw : w S = 1) (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S)
    (y : (colouringTQFT k κ m).obj S) :
    ((colouringTQFT k κ m).map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom y =
      (ε (colouringTQFT k κ m).toFunctor).hom (weightedForm k κ w S
        (((colouringTQFT k κ m).map W).hom ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))) y) := by
  rw [weightedForm_apply, hw, one_mul]
  exact form_map_reverse_vector W y

/-- When diffeomorphic manifolds have the same weight, the forms are natural. -/
theorem weightedForm_map_ofDiffeo {w : ClosedOrientedManifold m → k}
    {S T : ClosedOrientedManifold m} (hw : w T = w S)
    (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier) (hf : S.orientation.Preserves T.orientation f)
    (x y : (colouringTQFT k κ m).obj S) :
    weightedForm k κ w T (((colouringTQFT k κ m).map (Hom.ofDiffeo f hf : S ⟶ T)).hom x)
        (((colouringTQFT k κ m).map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) =
      weightedForm k κ w S x y := by
  rw [weightedForm_apply, weightedForm_apply, hw, form_map_ofDiffeo f hf x y]

end Colouring

end BordismB
