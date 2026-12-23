/-
Projections of pairs of graded scalars, twisted by an endomorphism of the values and by a
bilinear tensorator.
-/
import Canon.Lemmas.Bicategory.GradedBalanced

/-!
# Twisted projections

For an additive commutative group `A`, an additive monoid `G`, an endomorphism `σ` of `A` and a
bilinear `c : G →+ G →+ A`, the two projections of pairs of graded scalars compose with the
monoidal endofunctor that applies `σ` to values and has tensorator `c`. They are sources of
monoidal functors of two variables that are isomorphic to a unit constraint on objects and are
none: `σ` spoils naturality, `c` compatibility with the tensorator.

* `GradedScalar.twistFst σ c`, `GradedScalar.twistSnd σ c`: the twisted projections.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.GradedScalar

open CategoryTheory.GradedScalar

variable {G : Type u} {A : Type v} [AddCommGroup A]

/-- The first projection with `σ` applied to the values. -/
def twistFst (σ : A →+ A) : GradedScalar G A × GradedScalar G A ⥤ GradedScalar G A where
  obj p := p.1
  map f := ⟨σ f.1.val, f.1.deg_eq⟩
  map_id _ := Hom.ext (map_zero σ)
  map_comp f g := Hom.ext (map_add σ f.1.val g.1.val)

/-- The second projection with `σ` applied to the values. -/
def twistSnd (σ : A →+ A) : GradedScalar G A × GradedScalar G A ⥤ GradedScalar G A where
  obj p := p.2
  map f := ⟨σ f.2.val, f.2.deg_eq⟩
  map_id _ := Hom.ext (map_zero σ)
  map_comp f g := Hom.ext (map_add σ f.2.val g.2.val)

/-- The value of the twisted first projection on a morphism. -/
@[simp]
theorem val_twistFst_map (σ : A →+ A) {p q : GradedScalar G A × GradedScalar G A} (f : p ⟶ q) :
    ((twistFst σ).map f).val = σ f.1.val :=
  rfl

/-- The value of the twisted second projection on a morphism. -/
@[simp]
theorem val_twistSnd_map (σ : A →+ A) {p q : GradedScalar G A × GradedScalar G A} (f : p ⟶ q) :
    ((twistSnd σ).map f).val = σ f.2.val :=
  rfl

variable [AddMonoid G]

/-- The twisted first projection is monoidal, with tensorator `c` of the two degrees. -/
@[instance_reducible]
def twistFstMonoidal (σ : A →+ A) (c : G →+ G →+ A) : (twistFst (G := G) σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfVal rfl 0
      μIso := fun p q => isoOfVal rfl (c p.1.deg q.1.deg)
      μIso_hom_natural_left := fun {p p'} f q => by
        apply Hom.ext
        have h : p.1.deg = p'.1.deg := f.1.deg_eq
        change σ f.1.val + c p'.1.deg q.1.deg = c p.1.deg q.1.deg + σ f.1.val
        rw [h, add_comm]
      μIso_hom_natural_right := fun {p q} r f => by
        apply Hom.ext
        have h : p.1.deg = q.1.deg := f.1.deg_eq
        change σ f.1.val + c r.1.deg q.1.deg = c r.1.deg p.1.deg + σ f.1.val
        rw [h, add_comm]
      associativity := fun p q r => by
        apply Hom.ext
        change c p.1.deg q.1.deg + (c (p.1.deg + q.1.deg) r.1.deg + σ 0) =
          (0 : A) + (c q.1.deg r.1.deg + c p.1.deg (q.1.deg + r.1.deg))
        simp only [map_add, map_zero, AddMonoidHom.add_apply]
        abel
      left_unitality := fun p => by
        apply Hom.ext
        change (0 : A) = 0 + (c 0 p.1.deg + σ 0)
        simp
      right_unitality := fun p => by
        apply Hom.ext
        change (0 : A) = 0 + (c p.1.deg 0 + σ 0)
        simp }

/-- The twisted second projection is monoidal, with tensorator `c` of the two degrees. -/
@[instance_reducible]
def twistSndMonoidal (σ : A →+ A) (c : G →+ G →+ A) : (twistSnd (G := G) σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfVal rfl 0
      μIso := fun p q => isoOfVal rfl (c p.2.deg q.2.deg)
      μIso_hom_natural_left := fun {p p'} f q => by
        apply Hom.ext
        have h : p.2.deg = p'.2.deg := f.2.deg_eq
        change σ f.2.val + c p'.2.deg q.2.deg = c p.2.deg q.2.deg + σ f.2.val
        rw [h, add_comm]
      μIso_hom_natural_right := fun {p q} r f => by
        apply Hom.ext
        have h : p.2.deg = q.2.deg := f.2.deg_eq
        change σ f.2.val + c r.2.deg q.2.deg = c r.2.deg p.2.deg + σ f.2.val
        rw [h, add_comm]
      associativity := fun p q r => by
        apply Hom.ext
        change c p.2.deg q.2.deg + (c (p.2.deg + q.2.deg) r.2.deg + σ 0) =
          (0 : A) + (c q.2.deg r.2.deg + c p.2.deg (q.2.deg + r.2.deg))
        simp only [map_add, map_zero, AddMonoidHom.add_apply]
        abel
      left_unitality := fun p => by
        apply Hom.ext
        change (0 : A) = 0 + (c 0 p.2.deg + σ 0)
        simp
      right_unitality := fun p => by
        apply Hom.ext
        change (0 : A) = 0 + (c p.2.deg 0 + σ 0)
        simp }

end BraidedDualizability.GradedScalar
