/-
The relations and the universal property of the skein algebra of oriented tangles over a ring.
-/
import Canon.Homfly.MarkovTrace.Statements.TangleAlgebra
import Canon.FurtherNotions.TangleSkein

/-!
# The skein algebra of oriented tangles over a commutative ring: first properties

## Main results

* `MixedLemmas.Homfly.TangleAlgebra.ofTangle_crossing`, `ofTangle_kink`, `ofTangle_circle`:
  the three relations.
* `MixedLemmas.Homfly.TangleAlgebra.lift`: the universal property.
* `MixedLemmas.Homfly.TangleAlgebra.span_range_ofTangle`: the classes of tangles span.
-/

open CategoryTheory MonoidalCategory TangleB

universe w u

noncomputable section

namespace MixedLemmas.Homfly.TangleAlgebra

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}

/-- The class of a placed tangle. -/
theorem mk_placed {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (c : X ⟶ Y) (g : p ⊗ Y ⊗ q ⟶ upRow n) :
    RingQuot.mkAlgHom R (SkeinRelation x v z n) (placed f c g) =
      ofTangle x v z (f ≫ p ◁ c ▷ q ≫ g) :=
  rfl

/-- The class of a placed row of straight strands. -/
theorem mk_placed_id {p q X : FT} (f : upRow n ⟶ p ⊗ X ⊗ q) (g : p ⊗ X ⊗ q ⟶ upRow n) :
    RingQuot.mkAlgHom R (SkeinRelation x v z n) (placed f (𝟙 X) g) = ofTangle x v z (f ≫ g) := by
  rw [mk_placed, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The crossing relation, with any strands on both sides and any tangles below and above. -/
theorem ofTangle_crossing {p q : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q)
    (g : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n) :
    (↑x⁻¹ : R) • ofTangle x v z (f ≫ p ◁ (β_ up up).hom ▷ q ≫ g) -
        (x : R) • ofTangle x v z (f ≫ p ◁ (β_ up up).inv ▷ q ≫ g) =
      z • ofTangle x v z (f ≫ g) := by
  have h := RingQuot.mkAlgHom_rel R (SkeinRelation.crossing (x := x) (v := v) (z := z) f g)
  rwa [map_sub, map_smul, map_smul, map_smul, mk_placed_id] at h

/-- A full positive turn of the ribbon of an upward strand has the value `x v⁻¹`. -/
theorem ofTangle_kink {p q : FT} (f : upRow n ⟶ p ⊗ up ⊗ q) (g : p ⊗ up ⊗ q ⟶ upRow n) :
    ofTangle x v z (f ≫ p ◁ FT.twist.hom.app up ▷ q ≫ g) =
      ((x : R) * (↑v⁻¹ : R)) • ofTangle x v z (f ≫ g) := by
  have h := RingQuot.mkAlgHom_rel R (SkeinRelation.kink (x := x) (v := v) (z := z) f g)
  rwa [map_smul, mk_placed_id] at h

/-- The relation of a trivial circle. -/
theorem ofTangle_circle {p q : FT} (f : upRow n ⟶ p ⊗ FT.of [] ⊗ q)
    (g : p ⊗ FT.of [] ⊗ q ⟶ upRow n) :
    z • ofTangle x v z (f ≫ p ◁ Homfly.circle ▷ q ≫ g) =
      ((↑v⁻¹ : R) - v) • ofTangle x v z (f ≫ g) := by
  have h := RingQuot.mkAlgHom_rel R (SkeinRelation.circle (x := x) (v := v) (z := z) f g)
  rwa [map_smul, map_smul, mk_placed_id] at h

/-- A tangle beside strands on the left only. -/
theorem comp_whiskerLeft_unit {U W p X Y : FT} (f : U ⟶ p ⊗ X) (c : X ⟶ Y) (g : p ⊗ Y ⟶ W) :
    (f ≫ p ◁ (ρ_ X).inv) ≫ p ◁ c ▷ 𝟙_ FT ≫ p ◁ (ρ_ Y).hom ≫ g = f ≫ p ◁ c ≫ g := by
  simp

/-- Straight strands beside strands on the left only. -/
theorem comp_unit_comp {U W p X : FT} (f : U ⟶ p ⊗ X) (g : p ⊗ X ⟶ W) :
    (f ≫ p ◁ (ρ_ X).inv) ≫ p ◁ (ρ_ X).hom ≫ g = f ≫ g := by
  simp

/-- The crossing relation, with strands on the left. -/
theorem ofTangle_crossing_left {p : FT} (f : upRow n ⟶ p ⊗ (up ⊗ up))
    (g : p ⊗ (up ⊗ up) ⟶ upRow n) :
    (↑x⁻¹ : R) • ofTangle x v z (f ≫ p ◁ (β_ up up).hom ≫ g) -
        (x : R) • ofTangle x v z (f ≫ p ◁ (β_ up up).inv ≫ g) =
      z • ofTangle x v z (f ≫ g) := by
  have h := ofTangle_crossing x v z (f ≫ p ◁ (ρ_ (up ⊗ up)).inv) (p ◁ (ρ_ (up ⊗ up)).hom ≫ g)
  rwa [comp_whiskerLeft_unit, comp_whiskerLeft_unit, comp_unit_comp] at h

/-- The relation of a kink, with strands on the left. -/
theorem ofTangle_kink_left {p : FT} (f : upRow n ⟶ p ⊗ up) (g : p ⊗ up ⟶ upRow n) :
    ofTangle x v z (f ≫ p ◁ FT.twist.hom.app up ≫ g) =
      ((x : R) * (↑v⁻¹ : R)) • ofTangle x v z (f ≫ g) := by
  have h := ofTangle_kink x v z (f ≫ p ◁ (ρ_ up).inv) (p ◁ (ρ_ up).hom ≫ g)
  rw [comp_unit_comp] at h
  exact (congrArg _ (comp_whiskerLeft_unit f _ g).symm).trans h

/-- The relation of a trivial circle, with strands on the left. -/
theorem ofTangle_circle_left {p : FT} (f : upRow n ⟶ p ⊗ FT.of []) (g : p ⊗ FT.of [] ⟶ upRow n) :
    z • ofTangle x v z (f ≫ p ◁ Homfly.circle ≫ g) =
      ((↑v⁻¹ : R) - v) • ofTangle x v z (f ≫ g) := by
  have h := ofTangle_circle x v z (f ≫ p ◁ (ρ_ (FT.of [])).inv) (p ◁ (ρ_ (FT.of [])).hom ≫ g)
  rwa [comp_whiskerLeft_unit, comp_unit_comp] at h

variable {x v z} {A : Type u} [Ring A] [Algebra R A]

/-- Two algebra maps out of the skein algebra are equal when they agree on the classes of
tangles. -/
theorem algHom_ext {φ ψ : TangleAlgebra R x v z n →ₐ[R] A}
    (h : ∀ T, φ (ofTangle x v z T) = ψ (ofTangle x v z T)) : φ = ψ :=
  RingQuot.ringQuot_ext' R _ _ ((MonoidAlgebra.lift R A _).symm.injective (MonoidHom.ext h))

/-- The classes of tangles span the skein algebra. -/
theorem span_range_ofTangle : Submodule.span R (Set.range (ofTangle x v z (n := n))) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (SkeinRelation x v z n) a
  induction b using MonoidAlgebra.induction_on with
  | of T => exact Submodule.subset_span ⟨T, rfl⟩
  | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
  | smul r f hf => rw [map_smul]; exact Submodule.smul_mem _ _ (hf trivial)

/-- The universal property of the skein algebra: a homomorphism of monoids from the tangles to an
algebra extends when it satisfies the three relations. -/
def lift (f : End (upRow n) →* A)
    (crossing : ∀ {p q : FT} (a : upRow n ⟶ p ⊗ (up ⊗ up) ⊗ q) (b : p ⊗ (up ⊗ up) ⊗ q ⟶ upRow n),
      (↑x⁻¹ : R) • f (a ≫ p ◁ (β_ up up).hom ▷ q ≫ b) -
        (x : R) • f (a ≫ p ◁ (β_ up up).inv ▷ q ≫ b) = z • f (a ≫ b))
    (kink : ∀ {p q : FT} (a : upRow n ⟶ p ⊗ up ⊗ q) (b : p ⊗ up ⊗ q ⟶ upRow n),
      f (a ≫ p ◁ FT.twist.hom.app up ▷ q ≫ b) = ((x : R) * (↑v⁻¹ : R)) • f (a ≫ b))
    (circle : ∀ {p q : FT} (a : upRow n ⟶ p ⊗ FT.of [] ⊗ q) (b : p ⊗ FT.of [] ⊗ q ⟶ upRow n),
      z • f (a ≫ p ◁ Homfly.circle ▷ q ≫ b) = ((↑v⁻¹ : R) - v) • f (a ≫ b)) :
    TangleAlgebra R x v z n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R A _ f, by
    rintro _ _ (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · simpa [placed] using crossing a b
    · simpa [placed] using kink a b
    · simpa [placed, sub_smul] using circle a b⟩

/-- The extension to the skein algebra has the given value on the class of each tangle. -/
@[simp]
theorem lift_ofTangle (f : End (upRow n) →* A) (h₁ h₂ h₃) (T : End (upRow n)) :
    lift (x := x) (v := v) (z := z) f h₁ h₂ h₃ (ofTangle x v z T) = f T :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (by simp)

end MixedLemmas.Homfly.TangleAlgebra

end
