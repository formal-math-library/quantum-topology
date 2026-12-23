/-
The Pontryagin-Whitehead function of a braided action takes 2-cocycles to 4-cocycles.
-/
import Canon.GroupCohomology.AbelianCocycle
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Frames

/-!
# The Pontryagin-Whitehead function takes 2-cocycles to 4-cocycles

Let a group `G` act on an abelian group `A` through `σ`, and let `(ω, c)` be an abelian 3-cocycle
on `A` with values in `M`: the associator and the braiding of a pointed braided category whose
invertible objects are the elements of `A`.  Suppose that `G` acts on this category by braided
functors: `γ g x y` is the structure isomorphism `g x ⊗ g y → g (x ⊗ y)` and `η f g x` is the
isomorphism `f (g x) → (f g) x`.  A 2-cocycle `L` of `G` with values in `A` then gives a 4-cochain
with values in `M`, the scalar met on the way once round the six products

`L(fgh,k) L(fg,h) L(f,g)`, `L(fgh,k) L(f,gh) f L(g,h)`, `L(f,ghk) f L(gh,k) f L(g,h)`,
`L(f,ghk) f L(g,hk) fg L(h,k)`, `L(fg,hk) L(f,g) fg L(h,k)`, `L(fg,hk) fg L(h,k) L(f,g)`.

It is a cocycle, and its class depends only on the classes of `L` and of the action.

## Main results

* `ComplementaryLemmas.PontryaginWhitehead.cocycle`: the 4-cochain of a 2-cocycle is a 4-cocycle.
* `ComplementaryLemmas.PontryaginWhitehead.exists_coboundary`: cohomologous 2-cocycles have cohomologous
  4-cocycles.
* `ComplementaryLemmas.PontryaginWhitehead.coboundary_of_gauge`: equivalent actions have cohomologous
  4-cocycles.
-/

namespace ComplementaryLemmas.PontryaginWhitehead

open groupCohomology

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M] {σ : G →* MulAut A}

section Cochain

variable {ω : A → A → A → M} {c : A → A → M} {γ : G → A → A → M} {η : G → G → A → M}

variable (hωc : IsAbelianMulCocycle₃ ω c)
  (hγ : ∀ g x y z, γ g (x * y) z * γ g x y * ω x y z =
    ω (σ g x) (σ g y) (σ g z) * γ g x (y * z) * γ g y z)
  (hγc : ∀ g x y, c x y * γ g x y = γ g y x * c (σ g x) (σ g y))
  (hη : ∀ f g x y, η f g (x * y) * γ g x y * γ f (σ g x) (σ g y) =
    γ (f * g) x y * η f g x * η f g y)
  (hηη : ∀ f g h x, η (f * g) h x * η f g (σ h x) = η f (g * h) x * η g h x)

/-- The family of pointed braided categories over the elements of the group, as vertices, that an
action by braided functors gives. -/
def Frames.ofAction : Frames G A (Additive M) :=
  have hσ (u v : G) (x : A) : σ (u⁻¹ * v) (σ v⁻¹ x) = σ u⁻¹ x := by
    rw [← MulAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hg (u v w : G) : u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w := by
    rw [mul_assoc, mul_inv_cancel_left]
  have hσm (u : G) (x y : A) : σ u (x * y) = σ u x * σ u y := map_mul _ _ _
  { W u x y z := .ofMul (ω (σ u⁻¹ x) (σ u⁻¹ y) (σ u⁻¹ z))
    C u x y := .ofMul (c (σ u⁻¹ x) (σ u⁻¹ y))
    Y u v x y := .ofMul (γ (u⁻¹ * v) (σ v⁻¹ x) (σ v⁻¹ y))
    E u v w x := .ofMul (η (u⁻¹ * v) (v⁻¹ * w) (σ w⁻¹ x))
    pentagon u x y z w := by simp only [hσm, ← ofMul_mul, hωc.1 (σ u⁻¹ x)]
    hexagon_right u x y z := by simp only [hσm, ← ofMul_mul, hωc.2.1 (σ u⁻¹ x)]
    hexagon_left u x y z := by
      simp only [hσm, ← ofMul_mul, ← ofMul_inv, sub_eq_add_neg, hωc.2.2 (σ u⁻¹ x)]
    tensor u v x y z := by simp only [hσm, ← ofMul_mul, hγ (u⁻¹ * v), hσ]
    braided u v x y := by simp only [← ofMul_mul, hγc (u⁻¹ * v), hσ]
    monoidal u v w x y := by simp only [hσm, ← ofMul_mul, ← hg u v w, ← hη (u⁻¹ * v), hσ]
    assoc u v w r x := by
      simp only [← ofMul_mul, ← hg u v w, ← hg v w r, hσ, ← hηη (u⁻¹ * v)] }

variable {ν : (G → G → A) → G → G → G → G → M}
  (hν : ∀ L f g h k, ν L f g h k = c (L f g) (σ (f * g) (L h k)) * η f g (L h k) *
    (γ f (L (g * h) k) (L g h) / γ f (L g (h * k)) (σ g (L h k))) *
    (ω (L f (g * h * k)) (σ f (L (g * h) k)) (σ f (L g h)) /
      ω (L (f * g * h) k) (L f (g * h)) (σ f (L g h))) *
    (ω (L (f * g) (h * k)) (L f g) (σ (f * g) (L h k)) /
      ω (L f (g * h * k)) (σ f (L g (h * k))) (σ (f * g) (L h k))) *
    (ω (L (f * g * h) k) (L (f * g) h) (L f g) /
      ω (L (f * g) (h * k)) (σ (f * g) (L h k)) (L f g)))

include hν in
/-- The loops of the homogeneous cochain of `L` are the values of the 4-cochain of `L`. -/
theorem loop_ofAction (L : G → G → A) (u v w r s : G) :
    (Frames.ofAction hωc hγ hγc hη hηη).loop (fun u v w => σ u (L (u⁻¹ * v) (v⁻¹ * w)))
      u v w r s = .ofMul (ν L (u⁻¹ * v) (v⁻¹ * w) (w⁻¹ * r) (r⁻¹ * s)) := by
  have hσ (u v : G) (x : A) : σ u⁻¹ (σ v x) = σ (u⁻¹ * v) x := by
    rw [← MulAut.mul_apply, ← map_mul]
  have hg (u v w : G) : u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w := by
    rw [mul_assoc, mul_inv_cancel_left]
  simp only [Frames.loop, Frames.ofAction, hν, ofMul_mul, ofMul_div, hσ, hg, inv_mul_cancel,
    map_one, MulAut.one_apply]

/-- The homogeneous cochain of a 2-cocycle of `G` with values in `A` is a cocycle. -/
theorem homogeneous_cocycle {L : G → G → A}
    (hL : ∀ f g h, L f g * L (f * g) h = σ f (L g h) * L f (g * h)) (u v w r : G) :
    σ u (L (u⁻¹ * v) (v⁻¹ * w)) * σ u (L (u⁻¹ * w) (w⁻¹ * r)) =
      σ v (L (v⁻¹ * w) (w⁻¹ * r)) * σ u (L (u⁻¹ * v) (v⁻¹ * r)) := by
  have hg (u v w : G) : u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w := by
    rw [mul_assoc, mul_inv_cancel_left]
  have h := hL (u⁻¹ * v) (v⁻¹ * w) (w⁻¹ * r)
  rw [hg, hg] at h
  rw [← map_mul, h, map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- The loops of a cochain on two copies of the group on which the group acts do not change when
all vertices are multiplied by an element of the group. -/
theorem prism_ofAction_mul_left {m : G × Bool → G × Bool → G × Bool → A} {g : G}
    (hm : ∀ u v w i j k, m (g * u, i) (g * v, j) (g * w, k) = σ g (m (u, i) (v, j) (w, k)))
    (u v w r : G) : (Frames.ofAction hωc hγ hγc hη hηη).prism m (g * u) (g * v) (g * w) (g * r) =
      (Frames.ofAction hωc hγ hγc hη hηη).prism m u v w r := by
  have hσ (u : G) (x : A) : σ (u⁻¹ * g⁻¹) (σ g x) = σ u⁻¹ x := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
  simp only [Frames.prism, Frames.loop, Frames.comap, Frames.ofAction, hm, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left, hσ]

include hωc hγ hγc hη hηη hν

/-- **The Pontryagin-Whitehead function takes 2-cocycles to 4-cocycles.**  Let `(ω, c)` be an
abelian 3-cocycle on `A` with values in `M`, and let `γ` and `η` make the action `σ` of `G` on `A`
an action on the braided category of `(ω, c)`: `γ g` is a braided tensor structure on `g`, and
`η f g` is a monoidal isomorphism from the composite of `g` and `f` to `f * g`, associative in the
elements of the group.  If `L` is a 2-cocycle of `G` with values in `A`, then the 4-cochain `ν L`
with the values `hν` is a 4-cocycle with values in `M`, on which `G` acts trivially. -/
theorem cocycle {L : G → G → A} (hL : ∀ f g h, L f g * L (f * g) h = σ f (L g h) * L f (g * h))
    (f g h k l : G) : ν L g h k l * ν L f (g * h) k l * ν L f g h (k * l) =
      ν L (f * g) h k l * ν L f g (h * k) l * ν L f g h k := by
  have key := (Frames.ofAction hωc hγ hγc hη hηη).loop_cocycle (homogeneous_cocycle hL)
    1 f (f * g) (f * g * h) (f * g * h * k) (f * g * h * k * l)
  simp only [loop_ofAction hωc hγ hγc hη hηη hν] at key
  exact Additive.ofMul.injective (by simpa [mul_assoc, ← ofMul_mul] using key)

/-- **Cohomologous 2-cocycles have cohomologous 4-cocycles.**  If the 2-cocycle `L'` is the
product of `L` with the coboundary of `l`, then the 4-cocycles `ν L'` and `ν L` differ by the
coboundary of a 3-cochain. -/
theorem exists_coboundary {L L' : G → G → A} {l : G → A}
    (hL : ∀ f g h, L f g * L (f * g) h = σ f (L g h) * L f (g * h))
    (hl : ∀ f g, L' f g * l (f * g) = L f g * l f * σ f (l g)) :
    ∃ ζ : G → G → G → M, ∀ f g h k, ν L' f g h k = ν L f g h k *
      (ζ g h k * ζ f (g * h) k * ζ f g h / (ζ (f * g) h k * ζ f g (h * k))) := by
  let a (u v : G × Bool) : A := σ u.1 (if v.2 then l (u.1⁻¹ * v.1) else 1)
  let m (u v w : G × Bool) : A :=
    σ u.1 (L (u.1⁻¹ * v.1) (v.1⁻¹ * w.1)) * a u v * a v w / a u w
  have hm (u v w r : G × Bool) : m u v w * m u w r = m v w r * m u v r := by
    have h := congrArg Additive.ofMul (homogeneous_cocycle hL u.1 v.1 w.1 r.1)
    apply Additive.ofMul.injective
    simp only [m, ofMul_mul, ofMul_div] at h ⊢
    linear_combination (norm := abel) h
  have hmul (g u v w : G) (i j k : Bool) :
      m (g * u, i) (g * v, j) (g * w, k) = σ g (m (u, i) (v, j) (w, k)) := by
    simp only [m, a, mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul, map_div,
      MulAut.mul_apply]
  have htrue : (fun u v w => m (u, true) (v, true) (w, true)) =
      fun u v w => σ u (L' (u⁻¹ * v) (v⁻¹ * w)) := by
    funext u v w
    have h := hl (u⁻¹ * v) (v⁻¹ * w)
    rw [mul_assoc, mul_inv_cancel_left] at h
    have hv : σ v (l (v⁻¹ * w)) = σ u (σ (u⁻¹ * v) (l (v⁻¹ * w))) := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    simp only [m, a, if_true, hv, ← map_mul, ← map_div, ← h, mul_div_cancel_right]
  have hfalse : (fun u v w => m (u, false) (v, false) (w, false)) =
      fun u v w => σ u (L (u⁻¹ * v) (v⁻¹ * w)) := by
    funext u v w
    simp [m, a]
  have key := (Frames.ofAction hωc hγ hγc hη hηη).loop_sub_loop hm
  rw [htrue, hfalse] at key
  simp only [loop_ofAction hωc hγ hγc hη hηη hν] at key
  refine ⟨fun f g h => ((Frames.ofAction hωc hγ hγc hη hηη).prism m 1 f (f * g) (f * g * h)).toMul,
    fun f g h k => ?_⟩
  have h₁ := key 1 f (f * g) (f * g * h) (f * g * h * k)
  have h₂ := prism_ofAction_mul_left hωc hγ hγc hη hηη (hmul f) 1 g (g * h) (g * h * k)
  simp only [inv_one, one_mul, mul_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h₁ h₂
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_toMul, mul_assoc]
  linear_combination (norm := abel) h₁ + h₂

end Cochain

/-- **Equivalent actions have cohomologous 4-cocycles.**  Let `(ω', c', γ', η')` arise from
`(ω, c, γ, η)` by the change `κ` of the isomorphisms `x ⊗ y → x * y` and by the change `θ g` of
the isomorphisms from the functor of `g` to `σ g`.  Then the 4-cochains `ν' ` and `ν` of a
2-cocycle `L` differ by the coboundary of an explicit 3-cochain. -/
theorem coboundary_of_gauge {ω ω' : A → A → A → M} {c c' : A → A → M} {γ γ' : G → A → A → M}
    {η η' : G → G → A → M} {κ : A → A → M} {θ : G → A → M}
    (hω : ∀ x y z, ω' x y z = ω x y z * (κ y z * κ x (y * z) / (κ (x * y) z * κ x y)))
    (hc : ∀ x y, c' x y = c x y * (κ y x / κ x y))
    (hγ : ∀ g x y, γ' g x y =
      γ g x y * (κ x y / κ (σ g x) (σ g y)) * (θ g x * θ g y / θ g (x * y)))
    (hη : ∀ f g x, η' f g x = η f g x * (θ f (σ g x) * θ g x / θ (f * g) x))
    {ν ν' : G → G → G → G → M} {L : G → G → A}
    (hL : ∀ f g h, L f g * L (f * g) h = σ f (L g h) * L f (g * h))
    (hν : ∀ f g h k, ν f g h k = c (L f g) (σ (f * g) (L h k)) * η f g (L h k) *
      (γ f (L (g * h) k) (L g h) / γ f (L g (h * k)) (σ g (L h k))) *
      (ω (L f (g * h * k)) (σ f (L (g * h) k)) (σ f (L g h)) /
        ω (L (f * g * h) k) (L f (g * h)) (σ f (L g h))) *
      (ω (L (f * g) (h * k)) (L f g) (σ (f * g) (L h k)) /
        ω (L f (g * h * k)) (σ f (L g (h * k))) (σ (f * g) (L h k))) *
      (ω (L (f * g * h) k) (L (f * g) h) (L f g) /
        ω (L (f * g) (h * k)) (σ (f * g) (L h k)) (L f g)))
    (hν' : ∀ f g h k, ν' f g h k = c' (L f g) (σ (f * g) (L h k)) * η' f g (L h k) *
      (γ' f (L (g * h) k) (L g h) / γ' f (L g (h * k)) (σ g (L h k))) *
      (ω' (L f (g * h * k)) (σ f (L (g * h) k)) (σ f (L g h)) /
        ω' (L (f * g * h) k) (L f (g * h)) (σ f (L g h))) *
      (ω' (L (f * g) (h * k)) (L f g) (σ (f * g) (L h k)) /
        ω' (L f (g * h * k)) (σ f (L g (h * k))) (σ (f * g) (L h k))) *
      (ω' (L (f * g * h) k) (L (f * g) h) (L f g) /
        ω' (L (f * g) (h * k)) (σ (f * g) (L h k)) (L f g)))
    {ζ : G → G → G → M} (hζ : ∀ f g h, ζ f g h =
      κ (L (f * g) h) (L f g) / κ (L f (g * h)) (σ f (L g h)) * θ f (L g h)) (f g h k : G) :
    ν' f g h k = ν f g h k *
      (ζ g h k * ζ f (g * h) k * ζ f g h / (ζ (f * g) h k * ζ f g (h * k))) := by
  have e (f g h : G) : L f (g * h) * σ f (L g h) = L (f * g) h * L f g := by
    rw [mul_comm, ← hL, mul_comm]
  have e₁ : L f (g * (h * k)) * σ f (L (g * h) k) = L (f * (g * h)) k * L f (g * h) := by
    rw [← e, mul_assoc]
  have e₂ : L (g * h) k * L g h = L g (h * k) * σ g (L h k) := (e g h k).symm
  have e₃ : σ f (L (g * h) k) * σ f (L g h) = σ f (L g (h * k)) * σ f (σ g (L h k)) := by
    rw [← map_mul, ← map_mul, e₂]
  have e₄ : L (f * g) (h * k) * σ f (σ g (L h k)) = L (f * (g * h)) k * L (f * g) h := by
    rw [← MulAut.mul_apply, ← map_mul, e, mul_assoc]
  apply Additive.ofMul.injective
  simp only [hν, hν', hζ, hω, hc, hγ, hη, ofMul_mul, ofMul_div, map_mul, MulAut.mul_apply,
    mul_assoc, e₁, e₂, e₃, e₄, e f g h, e f g (h * k), mul_comm (σ f (σ g (L h k))) (L f g)]
  abel

end ComplementaryLemmas.PontryaginWhitehead
