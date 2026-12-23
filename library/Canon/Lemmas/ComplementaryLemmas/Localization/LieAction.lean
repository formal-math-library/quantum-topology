import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpAffine
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Lie algebras that act on a scheme by vector fields

Let a Lie algebra `L` over `k` act on the functions of a scheme `X` by derivations over `k` that
commute with restriction.  Then the enveloping algebra of `L` maps to the ring of global
differential operators on `X`.

## Main results

* `ComplementaryLemmas.Localization.vectorFieldHom`: the map from the Lie algebra.
* `ComplementaryLemmas.Localization.envelopingHom`: the map from the enveloping algebra.
-/

universe u v

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.Localization

/-- An additive map with the product rule that vanishes on scalars is a differential operator. -/
theorem isDiffOp_of_leibniz {k A : Type u} [CommRing k] [CommRing A] {ι : k →+* A}
    {P : AddMonoid.End A} (hP : ∀ a b, P (a * b) = a * P b + b * P a) (hι : ∀ c, P (ι c) = 0) :
    IsDiffOp ι P := by
  let := ι.toAlgebra
  let D : Derivation k A A := Derivation.mk'
    { toFun := P, map_add' := map_add P, map_smul' := fun c a ↦ by
        rw [Algebra.smul_def, hP]
        change ι c * P a + a * P (ι c) = _
        rw [hι, mul_zero, add_zero]
        rfl } hP
  exact ⟨D.toDiffOp.1, D.toDiffOp.2, fun _ ↦ rfl⟩

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (ι : k →+* Γ(X, ⊤))

/-- Scalars commute with differential operators. -/
theorem functionFamily_commute (U : X.Opens) (c : k) (P : diffOpFamilies X ι U) :
    (functionFamily X ι U).comp ((restrict le_top).comp ι) c * P =
      P * (functionFamily X ι U).comp ((restrict le_top).comp ι) c := by
  refine Subtype.ext (funext fun W ↦ AddMonoidHom.ext fun f ↦ ?_)
  obtain ⟨Q, -, hQ⟩ := P.2.1 W
  let := sectionsAlgebra X ι W.1.1
  have h : restrict W.2 (restrict le_top (ι c)) = algebraMap k Γ(X, W.1.1) c :=
    restrict_restrict _ _ _
  change restrict W.2 (restrict le_top (ι c)) * P.1 W f =
    P.1 W (restrict W.2 (restrict le_top (ι c)) * f)
  rw [h, ← Algebra.smul_def, ← Algebra.smul_def, ← hQ, ← hQ, map_smul]

/-- Families of differential operators are an algebra over the scalars. -/
@[reducible] def familyAlgebra (U : X.Opens) : Algebra k (diffOpFamilies X ι U) :=
  ((functionFamily X ι U).comp ((restrict le_top).comp ι)).toAlgebra' (functionFamily_commute ι U)

/-- A family of differential operators as a section of the sheaf of differential operators. -/
def familyToSection (U : X.Opens) : diffOpFamilies X ι U →+* (diffOpSheaf X ι).obj.obj (op U) :=
  ((toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι)).app (op U)).hom

attribute [local instance] familyAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type v} [LieRing L] [LieAlgebra k L] (ρ : L → ∀ W : X.Opens, AddMonoid.End Γ(X, W))
  (hmul : ∀ a W s t, ρ a W (s * t) = s * ρ a W t + t * ρ a W s)
  (hscalar : ∀ a W c, ρ a W (restrict le_top (ι c)) = 0)
  (hrestrict : ∀ a {V W : X.Opens} (h : W ≤ V) s, restrict h (ρ a V s) = ρ a W (restrict h s))
  (hadd : ∀ a b W s, ρ (a + b) W s = ρ a W s + ρ b W s)
  (hsmul : ∀ (c : k) a W s, ρ (c • a) W s = restrict le_top (ι c) * ρ a W s)
  (hlie : ∀ a b W s, ρ ⁅a, b⁆ W s = ρ a W (ρ b W s) - ρ b W (ρ a W s))

/-- A Lie algebra that acts on the functions by derivations maps to the differential operators. -/
def vectorFieldHom : L →ₗ⁅k⁆ diffOpFamilies X ι ⊤ where
  toFun a := ⟨fun W ↦ ρ a W.1.1, fun W ↦ isDiffOp_of_leibniz (hmul a W.1.1) (hscalar a W.1.1),
    fun _ _ h ↦ hrestrict a h⟩
  map_add' a b := Subtype.ext <| funext fun W ↦ AddMonoidHom.ext (hadd a b W.1.1)
  map_smul' c a := by
    rw [Algebra.smul_def]
    refine Subtype.ext <| funext fun W ↦ AddMonoidHom.ext fun s ↦ (hsmul c a W.1.1 s).trans ?_
    exact congrArg (· * _) (restrict_restrict _ _ _).symm
  map_lie' {a b} := Subtype.ext <| funext fun W ↦ AddMonoidHom.ext (hlie a b W.1.1)

/-- The map from the enveloping algebra of a Lie algebra to the ring of global differential
operators that belongs to an action by derivations. -/
def envelopingHom : UniversalEnvelopingAlgebra k L →+* (diffOpSheaf X ι).obj.obj (op ⊤) :=
  (familyToSection ι ⊤).comp (UniversalEnvelopingAlgebra.lift k
    (vectorFieldHom ι ρ hmul hscalar hrestrict hadd hsmul hlie)).toRingHom

/-- An element of the Lie algebra acts by its vector field. -/
theorem envelopingHom_ι (a : L) : envelopingHom ι ρ hmul hscalar hrestrict hadd hsmul hlie
    (UniversalEnvelopingAlgebra.ι k a) = familyToSection ι ⊤
      (vectorFieldHom ι ρ hmul hscalar hrestrict hadd hsmul hlie a) :=
  congrArg (familyToSection ι ⊤) (UniversalEnvelopingAlgebra.lift_ι_apply k _ a)

/-- The enveloping algebra acts on functions: a quadratic element that kills all functions goes to
zero. -/
theorem envelopingHom_quadratic {a b c : L}
    (h : ∀ W s, ρ c W (ρ c W s) + 2 • (ρ a W (ρ b W s) + ρ b W (ρ a W s)) = 0) :
    envelopingHom ι ρ hmul hscalar hrestrict hadd hsmul hlie
      (.ι k c * .ι k c + 2 • (.ι k a * .ι k b + .ι k b * .ι k a)) = 0 := by
  let φ := vectorFieldHom ι ρ hmul hscalar hrestrict hadd hsmul hlie
  have h₀ : φ c * φ c + 2 • (φ a * φ b + φ b * φ a) = 0 := by
    rw [two_nsmul]
    refine Subtype.ext <| funext fun W ↦ AddMonoidHom.ext fun s ↦ ?_
    have := h W.1.1 s
    rwa [two_nsmul] at this
  simp only [map_add, map_mul, map_nsmul, envelopingHom_ι]
  simp only [← map_add, ← map_mul, ← map_nsmul]
  exact (congrArg (familyToSection ι ⊤) h₀).trans (map_zero _)

end ComplementaryLemmas.Localization
