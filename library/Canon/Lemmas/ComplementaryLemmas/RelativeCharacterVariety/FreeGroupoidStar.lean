/-
Free groupoids on stars and on quivers without arrows.
-/
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

/-!
# Free groupoids with at most one arrow between two objects

The free groupoid on a star, a quiver with one arrow from a centre to each other vertex, has one
arrow between any two objects.  That on a quiver without arrows has only identities.
-/

open CategoryTheory Quiver

namespace ComplementaryLemmas.FreeGroupoidStar

variable {V : Type*} [Quiver V]

/-- Let each vertex be joined to a centre by an arrow of the free groupoid such that the arrows of
the quiver take these to each other.  Then parallel arrows are equal. -/
theorem eq_of_star {v₀ : Quiver.FreeGroupoid V} (σ : ∀ v : V, v₀ ⟶ (FreeGroupoid.of V).obj v)
    (h : ∀ {v w : V} (β : v ⟶ w), σ v ≫ (FreeGroupoid.of V).map β = σ w)
    {v w : Quiver.FreeGroupoid V} (f g : v ⟶ w) : f = g := by
  let τ (v : Quiver.FreeGroupoid V) : v₀ ⟶ v := σ v.as
  let Φ : Quiver.FreeGroupoid V ⥤ Quiver.FreeGroupoid V :=
    { obj := fun _ => v₀
      map := fun {v w} f => τ v ≫ f ≫ inv (τ w)
      map_id := fun v => by rw [Category.id_comp, IsIso.hom_inv_id]
      map_comp := fun f g => by simp only [Category.assoc, IsIso.inv_hom_id_assoc] }
  have hΦ : Φ = (Functor.const _).obj v₀ := by
    rw [FreeGroupoid.lift_unique (FreeGroupoid.of V ⋙q Φ.toPrefunctor) Φ rfl]
    refine (FreeGroupoid.lift_unique _ _ ?_).symm
    refine Prefunctor.ext (fun _ => rfl) fun v w β => ?_
    change 𝟙 v₀ = σ v ≫ (FreeGroupoid.of V).map β ≫ inv (σ w)
    rw [← Category.assoc, h, IsIso.hom_inv_id]
  have key (f : v ⟶ w) : τ v ≫ f ≫ inv (τ w) = 𝟙 v₀ := by
    have := Functor.congr_hom hΦ f
    simpa using this
  have h1 := (key f).trans (key g).symm
  rwa [cancel_epi, cancel_mono] at h1

/-- Without arrows in the quiver there are only identities. -/
theorem exists_eq_eqToHom [∀ v w : V, IsEmpty (v ⟶ w)] {v w : Quiver.FreeGroupoid V} (f : v ⟶ w) :
    ∃ h : v = w, f = eqToHom h := by
  let Ψ : Quiver.FreeGroupoid V ⥤ Discrete V := FreeGroupoid.lift
    { obj := Discrete.mk
      map := fun {v w} β => isEmptyElim (α := v ⟶ w) β }
  have h {v w : Quiver.FreeGroupoid V} (f : v ⟶ w) : v = w :=
    congrArg (fun x => (⟨x⟩ : Quiver.FreeGroupoid V)) (Discrete.eq_of_hom (Ψ.map f))
  let Φ : Quiver.FreeGroupoid V ⥤ Quiver.FreeGroupoid V :=
    { obj := fun v => v
      map := fun f => eqToHom (h f) }
  have hΦ : Φ = 𝟭 _ := by
    rw [FreeGroupoid.lift_unique (FreeGroupoid.of V) Φ
      (Prefunctor.ext (fun _ => rfl) fun v w β => isEmptyElim (α := v ⟶ w) β)]
    exact (FreeGroupoid.lift_unique _ (𝟭 _) rfl).symm
  refine ⟨h f, ?_⟩
  have := Functor.congr_hom hΦ f
  simpa using this.symm

end ComplementaryLemmas.FreeGroupoidStar
