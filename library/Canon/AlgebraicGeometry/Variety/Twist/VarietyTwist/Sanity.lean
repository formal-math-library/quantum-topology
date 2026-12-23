import Canon.AlgebraicGeometry.Variety.Twist.VarietyTwist
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.AlgebraicGeometry.Limits

universe u

namespace AlgebraicGeometry.Scheme

open CategoryTheory Limits

section VarietyTwist

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- A twist in Poonen's sense is a twist of base changes: `IsVarietyTwist` implies `IsTwist`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem IsVarietyTwist.isTwist {X Y : Over (Spec (.of k))} (h : IsVarietyTwist k' X Y) :
    IsTwist k' X Y :=
  h.2

/-- A twist in Poonen's sense is a `k`-variety.
Catalogue: nt-def-twist-of-a-variety. -/
theorem IsVarietyTwist.isVariety {X Y : Over (Spec (.of k))} (h : IsVarietyTwist k' X Y) :
    IsVariety Y.hom :=
  h.1

/-- A `k`-variety `k`-isomorphic to `X` is a (trivial) `k'/k`-twist of `X`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem isVarietyTwist_of_iso {X Y : Over (Spec (.of k))} [IsVariety Y.hom] (e : X ≅ Y) :
    IsVarietyTwist k' X Y :=
  ⟨inferInstance, ⟨(Over.pullback _).mapIso e⟩⟩

/-- The point `Spec k` is a `k'/k`-twist of itself: `Spec k → Spec k` is a `k`-variety.
Catalogue: nt-def-twist-of-a-variety. -/
theorem isVarietyTwist_spec :
    IsVarietyTwist k' (Over.mk (𝟙 (Spec (.of k)))) (Over.mk (𝟙 (Spec (.of k)))) :=
  have h : IsVariety (𝟙 (Spec (.of k))) :=
    { toIsSeparated := inferInstance, toLocallyOfFiniteType := inferInstance,
      toQuasiCompact := inferInstance }
  ⟨h, ⟨Iso.refl _⟩⟩

/-- The near miss: `Spec k(x)` over `k` has `Spec k(x)_{k'} ≅ Spec k(x)_{k'}`, yet it is not a
`k'/k`-twist of itself, since `k(x)` is not of finite type over `k`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem not_isVarietyTwist_ratFunc :
    ¬ IsVarietyTwist k' (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k))))) := by
  rintro ⟨h, -⟩
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))) :=
    h.toLocallyOfFiniteType
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  have : Algebra.FiniteType k (RatFunc k) := RingHom.finiteType_algebraMap.mp h1
  have : Module.Finite k (RatFunc k) := finite_of_finite_type_of_isJacobsonRing k (RatFunc k)
  exact RatFunc.transcendental_X (K := k) (Algebra.IsAlgebraic.isAlgebraic _)

/-- The empty `k`-scheme, a `k`-variety, is not a `k'/k`-twist of the point `Spec k`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem not_isVarietyTwist_spec_empty :
    ¬ IsVarietyTwist k' (Over.mk (𝟙 (Spec (.of k)))) (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨-, ⟨e⟩⟩
  obtain ⟨x⟩ : Nonempty
      (pullback (C := Scheme.{u}) (𝟙 (Spec (.of k)))
        (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
    inferInstance
  exact IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme.{u}))
    ((e.hom.left ≫ pullback.fst (Scheme.emptyTo (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x)

end VarietyTwist

end AlgebraicGeometry.Scheme
