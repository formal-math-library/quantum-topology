/-
The implementation of a commutator of diffeomorphisms of an interval.
-/
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.ConformalNet.TensorDefect

/-!
# The implementation of a commutator of diffeomorphisms

An implementation of a diffeomorphism of an interval in the algebra of a net is determined up to a
central unitary. The commutator of two implementations does not see that central unitary, so a
commutator of diffeomorphisms has one distinguished implementation. Being unique, it is kept by
every isomorphism of algebras that commutes with the two diffeomorphisms, and the one of a tensor
product of nets is the product of those of the factors.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsImplementer`: a unitary that implements a map of an interval.
* `FieldTheoryResults.ConformalNets.IsCommutatorImplementer`: the commutator of two implementations.

## Main results

* `FieldTheoryResults.ConformalNets.IsCommutatorImplementer.eq`: it is unique.
* `FieldTheoryResults.ConformalNets.IsCommutatorImplementer.map`: it is natural.
* `FieldTheoryResults.ConformalNets.IsCommutatorImplementer.tensor`: it respects tensor products.
* `FieldTheoryResults.ConformalNets.exists_isCommutatorImplementer`: it exists in a conformal net.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B T : Net} {I : Interval} {a b a' b' g : Interval.Emb I I}
  {s t u v : (A.alg I).Elements}

/-- The unitary `u` implements the map `g` of the interval `I` in the net `A`. -/
def IsImplementer (A : Net) {I : Interval} (g : Interval.Emb I I) (u : (A.alg I).Elements) :
    Prop :=
  u ∈ unitary (A.alg I).Elements ∧ ∀ x, A.map g x = u * x * star u

/-- The element `u` is the commutator of an implementer of `a` and one of `b`. -/
def IsCommutatorImplementer (A : Net) {I : Interval} (a b : Interval.Emb I I)
    (u : (A.alg I).Elements) : Prop :=
  ∃ s t, IsImplementer A a s ∧ IsImplementer A b t ∧ u = s * t * star s * star t

namespace IsImplementer

/-- An implementer carries `x` to its image, before it. -/
theorem mul_eq (h : IsImplementer A g u) (x : (A.alg I).Elements) : u * x = A.map g x * u := by
  rw [h.2, mul_assoc, Unitary.star_mul_self_of_mem h.1, mul_one]

/-- The adjoint of an implementer implements the inverse map. -/
theorem star {k : Interval.Emb I I} (h : IsImplementer A g u)
    (hgk : g.comp k = Interval.Emb.id I) : IsImplementer A k (Star.star u) := by
  refine ⟨Unitary.star_mem h.1, fun x => ?_⟩
  have hx : u * A.map k x * Star.star u = x := by rw [← h.2, ← A.map_comp, hgk, A.map_id]
  conv_rhs => rw [← hx, star_star]
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem h.1, one_mul]
  rw [mul_assoc, Unitary.star_mul_self_of_mem h.1, mul_one]

/-- Implementers multiply to an implementer of the composite. -/
theorem mul {k : Interval.Emb I I} (h : IsImplementer A g u) (h' : IsImplementer A k v) :
    IsImplementer A (g.comp k) (u * v) :=
  ⟨mul_mem h.1 h'.1, fun x => by rw [A.map_comp, h'.2, h.2, star_mul]; simp only [mul_assoc]⟩

/-- Two implementers of one map differ by a central element. -/
theorem commute_star_mul (h : IsImplementer A g u) (h' : IsImplementer A g v)
    (x : (A.alg I).Elements) : Commute (Star.star u * v) x := by
  show _ * _ = _ * _
  rw [mul_assoc, h'.mul_eq, h.2]
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem h.1, one_mul]

/-- A star isomorphism of the algebras that commutes with a map carries implementers of it to
implementers. -/
theorem map {φ : NormalStarAlgHom (A.alg I).alg (B.alg I).alg}
    (hφ : Function.Surjective φ.toStarAlgHom) (hg : ∀ x, φ (A.map g x) = B.map g (φ x))
    (h : IsImplementer A g u) : IsImplementer B g (φ u) := by
  refine ⟨Unitary.map_mem φ.toStarAlgHom h.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hφ y
  refine (hg x).symm.trans ?_
  rw [h.2]
  exact (map_mul φ.toStarAlgHom _ _).trans (congrArg₂ (· * ·) (map_mul φ.toStarAlgHom u x)
    (StarHomClass.map_star φ.toStarAlgHom u))

/-- Implementers of the factors multiply to an implementer of a tensor product. -/
theorem tensor (τ : Net.TensorProduct A B T) (hg : g.IsPreserving) {w : (B.alg I).Elements}
    (h : IsImplementer A g u) (h' : IsImplementer B g w) :
    IsImplementer T g (τ.first I u * τ.second I w) := by
  have hfu : τ.first I u ∈ unitary (T.alg I).Elements :=
    Unitary.map_mem (τ.first I).toStarAlgHom h.1
  have hsw : τ.second I w ∈ unitary (T.alg I).Elements :=
    Unitary.map_mem (τ.second I).toStarAlgHom h'.1
  have hU := mul_mem hfu hsw
  refine ⟨hU, fun z => ?_⟩
  have hc := τ.commute_first_second I
  -- conjugation by the product, as a homomorphism of the algebra
  let U : (T.alg I).Elements := τ.first I u * τ.second I w
  let Ψ : (T.alg I).Elements →ₗ[ℂ] (T.alg I).Elements :=
    { toFun := fun z => U * z * Star.star U
      map_add' := fun x y => by simp only [mul_add, add_mul]
      map_smul' := fun c x => by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have hΨ : IsOrientedHom g.IsPreserving Ψ := by
    refine ⟨?_, fun x => ?_, fun _ x y => ?_, fun hn => absurd hg hn, ?_⟩
    · show U * 1 * Star.star U = 1
      rw [mul_one, Unitary.mul_star_self_of_mem hU]
    · show U * Star.star x * Star.star U = Star.star (U * x * Star.star U)
      simp only [star_mul, star_star, mul_assoc]
    · show U * (x * y) * Star.star U = U * x * Star.star U * (U * y * Star.star U)
      simp only [mul_assoc]
      rw [← mul_assoc (Star.star U) U, Unitary.star_mul_self_of_mem hU, one_mul]
    · let e : (T.alg I).space ≃ₗᵢ[ℂ] (T.alg I).space := Unitary.linearIsometryEquiv
        ⟨U.1, congrArg Subtype.val hU.1, congrArg Subtype.val hU.2⟩
      have h := (isNormalMap_subtype (T.alg I).alg).compress
        (e.symm.toContinuousLinearEquiv : (T.alg I).space →L[ℂ] (T.alg I).space)
        e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      rw [e.symm.adjoint_eq_symm] at h
      exact h
  refine LinearMap.congr_fun (τ.hom_ext (T.isOrientedHom g) hΨ (fun z x hz => ?_)
    (fun z y hz => ?_)) z
  · obtain rfl : z = τ.first I x := (τ.bijective I).1 (hz.trans (τ.iso_first I x).symm)
    rw [τ.map_first, h.2]
    show _ = τ.first I u * τ.second I w * τ.first I x * Star.star (τ.first I u * τ.second I w)
    rw [show τ.first I (u * x * Star.star u) = τ.first I u * τ.first I x * Star.star (τ.first I u)
        from (map_mul (τ.first I).toStarAlgHom _ _).trans (congrArg₂ (· * ·)
          (map_mul (τ.first I).toStarAlgHom u x)
          (StarHomClass.map_star (τ.first I).toStarAlgHom u)),
      mul_assoc (τ.first I u) (τ.second I w), (hc x w).eq.symm, star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (τ.second I w), Unitary.mul_star_self_of_mem hsw, one_mul]
  · obtain rfl : z = τ.second I y := (τ.bijective I).1 (hz.trans (τ.iso_second I y).symm)
    rw [τ.map_second, h'.2]
    show _ = τ.first I u * τ.second I w * τ.second I y * Star.star (τ.first I u * τ.second I w)
    rw [(hc u w).eq, show τ.second I (w * y * Star.star w) =
      τ.second I w * τ.second I y * Star.star (τ.second I w) from
        (map_mul (τ.second I).toStarAlgHom _ _).trans (congrArg₂ (· * ·)
          (map_mul (τ.second I).toStarAlgHom w y)
          (StarHomClass.map_star (τ.second I).toStarAlgHom w)),
      mul_assoc (τ.second I w) (τ.first I u), (hc u y).eq, star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (τ.first I u), Unitary.mul_star_self_of_mem hfu, one_mul]

end IsImplementer

namespace IsCommutatorImplementer

/-- A commutator of implementers is unique. -/
theorem eq (h : IsCommutatorImplementer A a b u) (h' : IsCommutatorImplementer A a b v) :
    u = v := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  obtain ⟨s', t', hs', ht', rfl⟩ := h'
  have hz := hs.commute_star_mul hs'
  have hw := ht.commute_star_mul ht'
  have es : s' = s * (Star.star s * s') := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hs.1, one_mul]
  have et : t' = t * (Star.star t * t') := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem ht.1, one_mul]
  have hzu : Star.star s * s' ∈ unitary (A.alg I).Elements :=
    mul_mem (Unitary.star_mem hs.1) hs'.1
  have hwu : Star.star t * t' ∈ unitary (A.alg I).Elements :=
    mul_mem (Unitary.star_mem ht.1) ht'.1
  generalize Star.star s * s' = z at es hz hzu
  generalize Star.star t * t' = w at et hw hwu
  subst es et
  rw [star_mul, star_mul]
  simp only [mul_assoc]
  congr 1
  have hz' : ∀ c, z * (Star.star z * c) = c := fun c => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hzu, one_mul]
  have hw' : ∀ c, w * (Star.star w * c) = c := fun c => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hwu, one_mul]
  rw [(hz _).left_comm, (hw _).left_comm]
  congr 1
  rw [hz', (hw _).left_comm, hw']

/-- It is unitary. -/
theorem mem_unitary (h : IsCommutatorImplementer A a b u) : u ∈ unitary (A.alg I).Elements := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact mul_mem (mul_mem (mul_mem hs.1 ht.1) (Unitary.star_mem hs.1)) (Unitary.star_mem ht.1)

/-- It implements the commutator of the maps. -/
theorem isImplementer (h : IsCommutatorImplementer A a b u) (ha : a.comp a' = Interval.Emb.id I)
    (hb : b.comp b' = Interval.Emb.id I) :
    IsImplementer A (((a.comp b).comp a').comp b') u := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  exact ((hs.mul ht).mul (hs.star ha)).mul (ht.star hb)

/-- A star isomorphism of the algebras that commutes with the two maps keeps it. -/
theorem map {φ : NormalStarAlgHom (A.alg I).alg (B.alg I).alg}
    (hφ : Function.Surjective φ.toStarAlgHom) (ha : ∀ x, φ (A.map a x) = B.map a (φ x))
    (hb : ∀ x, φ (A.map b x) = B.map b (φ x)) (h : IsCommutatorImplementer A a b u) :
    IsCommutatorImplementer B a b (φ u) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  refine ⟨φ s, φ t, hs.map hφ ha, ht.map hφ hb, ?_⟩
  show φ.toStarAlgHom _ = φ.toStarAlgHom _ * φ.toStarAlgHom _ * _ * _
  rw [map_mul, map_mul, map_mul, StarHomClass.map_star, StarHomClass.map_star]

/-- In a tensor product of nets it is the product of those of the factors. -/
theorem tensor (τ : Net.TensorProduct A B T) (ha : a.IsPreserving) (hb : b.IsPreserving)
    {w : (B.alg I).Elements} (h : IsCommutatorImplementer A a b u)
    (h' : IsCommutatorImplementer B a b w) :
    IsCommutatorImplementer T a b (τ.first I u * τ.second I w) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h
  obtain ⟨s', t', hs', ht', rfl⟩ := h'
  refine ⟨_, _, hs.tensor τ ha hs', ht.tensor τ hb ht', ?_⟩
  have hc := τ.commute_first_second I
  show (τ.first I).toStarAlgHom _ * (τ.second I).toStarAlgHom _ = _
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, StarHomClass.map_star,
    StarHomClass.map_star, StarHomClass.map_star, StarHomClass.map_star, star_mul, star_mul]
  have hs₂ : Star.star (τ.second I s') = τ.second I (Star.star s') :=
    (StarHomClass.map_star (τ.second I).toStarAlgHom s').symm
  have hs₁ : Star.star (τ.first I t) = τ.first I (Star.star t) :=
    (StarHomClass.map_star (τ.first I).toStarAlgHom t).symm
  have hs₀ : Star.star (τ.first I s) = τ.first I (Star.star s) :=
    (StarHomClass.map_star (τ.first I).toStarAlgHom s).symm
  have hs₃ : Star.star (τ.second I t') = τ.second I (Star.star t') :=
    (StarHomClass.map_star (τ.second I).toStarAlgHom t').symm
  simp only [hs₀, hs₁, hs₂, hs₃]
  rw [(hc (Star.star s) (Star.star s')).symm.eq, (hc (Star.star t) (Star.star t')).symm.eq,
    (hc t s').symm.mul_mul_mul_comm,
    ((hc (Star.star s) s').mul_right (hc _ t')).symm.mul_mul_mul_comm,
    (((hc (Star.star t) s').mul_right (hc _ t')).mul_right
      (hc _ (Star.star s'))).symm.mul_mul_mul_comm]

end IsCommutatorImplementer

/-- In a conformal net two maps that fix neighbourhoods of the ends have a commutator of
implementers. -/
theorem exists_isCommutatorImplementer (hA : A.IsConformal) (ha : a.range = I.carrier)
    (ha' : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → a x = x)
    (hb : b.range = I.carrier)
    (hb' : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → b x = x) :
    ∃ u, IsCommutatorImplementer A a b u := by
  obtain ⟨s, hs, hs'⟩ := hA.innerCovariance a ha ha'
  obtain ⟨t, ht, ht'⟩ := hA.innerCovariance b hb hb'
  exact ⟨_, s, t, ⟨hs, hs'⟩, ⟨ht, ht'⟩, rfl⟩

end FieldTheoryResults.ConformalNets
