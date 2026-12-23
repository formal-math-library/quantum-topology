import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Tests for realised homomorphisms of fundamental groups

The identity realises the identity and every inner automorphism; a map realises the homomorphism
it induces; the condition is the change of base point along a path after the induced
homomorphism, and may be written with the path reversed. A constant map of the circle does not
realise the identity, and a map into another component realises nothing.
-/

namespace FundamentalGroup.RealizedSanity

open CategoryTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- Realised means: the induced homomorphism followed by the change of base point along some
path. -/
theorem iff_changeBasePoint (φ : FundamentalGroup X x →* FundamentalGroup Y y) (f : C(X, Y)) :
    IsRealizedBy φ f ↔ ∃ γ : Path (f x) y,
      φ = (fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (map f x) := by
  refine exists_congr fun γ => ⟨fun h => MonoidHom.ext fun p => ?_, fun h α => ?_⟩
  · induction p using Quotient.inductionOn with | h α => ?_
    exact (h α).trans (key γ α).symm
  · rw [h]
    exact key γ α
where
  key {f : C(X, Y)} (γ : Path (f x) y) (α : Path x x) :
      fundamentalGroupMulEquivOfPath γ (map f x (fromPath (Path.Homotopic.Quotient.mk α))) =
        fromPath (Path.Homotopic.Quotient.mk ((γ.symm.trans (α.map f.continuous)).trans γ)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    exact (@Category.assoc (FundamentalGroupoid Y) _ ⟨y⟩ ⟨f x⟩ ⟨f x⟩ ⟨y⟩
      (Path.Homotopic.Quotient.mk γ.symm) (Path.Homotopic.Quotient.mk (α.map f.continuous))
      (Path.Homotopic.Quotient.mk γ)).symm

/-- A map realises the homomorphism that it induces. -/
theorem map_isRealizedBy (f : C(X, Y)) : IsRealizedBy (FundamentalGroup.map f x) f := by
  refine (iff_changeBasePoint _ f).2 ⟨Path.refl _, MonoidHom.ext fun p => ?_⟩
  change _ = (𝟙 _) ≫ _ ≫ (𝟙 _)
  simp

/-- The identity map realises the change of base point along every path. -/
theorem changeBasePoint {x' : X} (γ : Path x x') :
    IsRealizedBy (fundamentalGroupMulEquivOfPath γ).toMonoidHom (ContinuousMap.id X) := by
  refine (iff_changeBasePoint _ _).2 ⟨γ, MonoidHom.ext fun p => ?_⟩
  induction p using Quotient.inductionOn with | h α => ?_
  rfl

/-- The condition may be written with a path from `y` to `f x`. -/
theorem iff_reversed (φ : FundamentalGroup X x →* FundamentalGroup Y y) (f : C(X, Y)) :
    IsRealizedBy φ f ↔ ∃ γ : Path y (f x), ∀ α : Path x x,
      φ (fromPath (Path.Homotopic.Quotient.mk α)) = fromPath (Path.Homotopic.Quotient.mk
        ((γ.trans (α.map f.continuous)).trans γ.symm)) :=
  ⟨fun ⟨γ, h⟩ => ⟨γ.symm, by simpa using h⟩, fun ⟨γ, h⟩ => ⟨γ.symm, by simpa using h⟩⟩

/-- The identity of the circle realises the identity of its fundamental group. -/
theorem id_circle (z : Circle) :
    IsRealizedBy (MonoidHom.id (FundamentalGroup Circle z)) (ContinuousMap.id Circle) := by
  have h : FundamentalGroup.map (ContinuousMap.id Circle) z =
      MonoidHom.id (FundamentalGroup Circle z) := MonoidHom.ext fun p => by
    induction p using Quotient.inductionOn with | h α => ?_
    rfl
  exact h ▸ map_isRealizedBy (ContinuousMap.id Circle)

/-- A constant map of the circle does not realise the identity of its fundamental group. -/
theorem not_circle (z : Circle) :
    ¬ IsRealizedBy (MonoidHom.id (FundamentalGroup Circle z)) (ContinuousMap.const Circle z) := by
  rintro h
  obtain ⟨γ, h⟩ := (iff_changeBasePoint _ _).1 h
  have h1 : ∀ p : FundamentalGroup Circle z, p = 1 := fun p => by
    rw [← MonoidHom.id_apply (FundamentalGroup Circle z) p, h]
    induction p using Quotient.inductionOn with | h α => ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath γ) ?_).trans (map_one _)
    change Path.Homotopic.Quotient.mk (α.map (ContinuousMap.const Circle z).continuous) =
      Path.Homotopic.Quotient.mk (Path.refl z)
    congr 1
  have h2 : (Multiplicative.ofAdd (1 : ℤ)) = 1 := (MulEquiv.apply_symm_apply _ _).symm.trans
    ((congrArg (Circle.fundamentalGroupEquiv z)
      (h1 ((Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1)))).trans (map_one _))
  exact absurd (congrArg Multiplicative.toAdd h2) (by simp)

/-- A map into another component realises no homomorphism. -/
theorem not_other_component (φ : FundamentalGroup Unit () →* FundamentalGroup Bool true) :
    ¬ IsRealizedBy φ (ContinuousMap.const Unit false) := by
  rintro ⟨γ, -⟩
  have h := (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  exact Bool.false_ne_true h

end FundamentalGroup.RealizedSanity
