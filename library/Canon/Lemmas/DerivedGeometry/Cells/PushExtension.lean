import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cobase change of cell extensions

A cell extension of `B` gives one of `B'` along a map `φ : B ⟶ B'`, on the same generators, with
the differentials carried over by `φ` on the coefficients.  The extended algebras form a pushout
square of commutative dg algebras.

* `DerivedGeometry.CellExtension.push`: the extension of `B'`.
* `DerivedGeometry.CellExtension.pushHom`: the map of extended algebras.
* `DerivedGeometry.CellExtension.isPushout_pushHom`: the square is a pushout.
-/

universe u

open CategoryTheory Limits

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B B' : CommDGAlgCat.{u} k}
  (E : CellExtension B) (φ : B ⟶ B')

attribute [local instance] CellExtension.order

/-- The map of graded algebras given by `φ` on the coefficients and the identity on the
generators. -/
noncomputable def pushCoeff : FreeExtension B E.degree →ₐ[k] FreeExtension B' E.degree :=
  FreeExtension.extend (S := freeExtension B' E.degree)
    (φ ≫ FreeExtension.incl B' E.degree).hom.toAlgHom
    (φ ≫ FreeExtension.incl B' E.degree).hom.map_mem (fun i => FreeExtension.gen_mem i)

theorem pushCoeff_coeff (a : B.obj.carrier) :
    E.pushCoeff φ (FreeExtension.monomial B E.degree 0 a) =
      FreeExtension.monomial B' E.degree 0 (φ.hom.toAlgHom a) :=
  FreeExtension.extend_coeff (S := freeExtension B' E.degree) _
    (φ ≫ FreeExtension.incl B' E.degree).hom.map_mem _ a

theorem pushCoeff_gen (i : E.Index) :
    E.pushCoeff φ (FreeExtension.gen B E.degree i) = FreeExtension.gen B' E.degree i :=
  FreeExtension.extend_gen (S := freeExtension B' E.degree) _
    (φ ≫ FreeExtension.incl B' E.degree).hom.map_mem _ i

theorem pushCoeff_monomial (e : E.Index →₀ ℕ) (a : B.obj.carrier) :
    E.pushCoeff φ (FreeExtension.monomial B E.degree e a) =
      FreeExtension.monomial B' E.degree e (φ.hom.toAlgHom a) :=
  (FreeExtension.extend_monomial (S := freeExtension B' E.degree) _
    (φ ≫ FreeExtension.incl B' E.degree).hom.map_mem _ e a).trans
    ((congrArg (FreeExtension.monomial B' E.degree 0 (φ.hom.toAlgHom a) * ·)
      (FreeExtension.orderedMonomial_gen e)).trans
        (FreeExtension.monomial_eq_mul e (φ.hom.toAlgHom a)).symm)

theorem pushCoeff_mem {N : ℤ} {p : FreeExtension B E.degree}
    (hp : p ∈ FreeExtension.deg B E.degree N) :
    E.pushCoeff φ p ∈ FreeExtension.deg B' E.degree N :=
  FreeExtension.extend_mem_deg (S := freeExtension B' E.degree) _
    (φ ≫ FreeExtension.incl B' E.degree).hom.map_mem _ hp

/-- The cobase change of a cell extension along `φ`. -/
@[reducible] noncomputable def push : CellExtension B' where
  Index := E.Index
  order := E.order
  degree := E.degree
  val i := E.pushCoeff φ (E.val i)
  val_mem i := E.pushCoeff_mem φ (E.val_mem i)
  d_val i := by
    have h := FreeExtension.map_deriv (S := freeExtension B' E.degree) E.val_mem (E.pushCoeff φ)
      (fun hp => E.pushCoeff_mem φ hp)
      (FreeExtension.deriv fun j => E.pushCoeff_mem φ (E.val_mem j))
      (fun {N x} y hx => FreeExtension.deriv_mul _ y hx)
      (fun a => (E.pushCoeff_coeff φ _).trans ((congrArg _ (φ.hom.map_d a)).trans
        ((FreeExtension.deriv_coeff (fun j => E.pushCoeff_mem φ (E.val_mem j)) _).symm.trans
          (congrArg (FreeExtension.deriv _) (E.pushCoeff_coeff φ a).symm))))
      (fun j => (FreeExtension.deriv_gen (fun j => E.pushCoeff_mem φ (E.val_mem j)) j).symm.trans
        (congrArg (FreeExtension.deriv _) (E.pushCoeff_gen φ j).symm))
      (E.val i)
    exact h.symm.trans ((congrArg (E.pushCoeff φ) (E.d_val i)).trans (map_zero _))

/-- The map of extended algebras. -/
noncomputable def pushHom : E.total ⟶ (E.push φ).total :=
  lift (φ ≫ (E.push φ).incl) (y := fun i => (E.push φ).gen i) (fun i => (E.push φ).gen_mem i)
    fun i => (E.push φ).d_gen i

theorem incl_pushHom : E.incl ≫ E.pushHom φ = φ ≫ (E.push φ).incl :=
  incl_lift _ _ _

theorem pushHom_gen (i : E.Index) : (E.pushHom φ).hom.toAlgHom (E.gen i) = (E.push φ).gen i :=
  lift_gen _ _ _ i

theorem pushHom_apply (p : FreeExtension B E.degree) :
    (E.pushHom φ).hom.toAlgHom p = E.pushCoeff φ p :=
  rfl

/-- A map out of `E.total` is an extension precomposed with the map on coefficients. -/
theorem extend_pushCoeff {S : CommDGAlgCat.{u} k} (g : B' ⟶ S) (G : E.total ⟶ S)
    (h : E.incl ≫ G = φ ≫ g) (p : FreeExtension B E.degree) :
    extend (E := E.push φ) g (y := fun i => G.hom.toAlgHom (E.gen i))
        (fun i => G.hom.map_mem (E.gen_mem i)) (E.pushCoeff φ p) = G.hom.toAlgHom p := by
  refine DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := (extend (E := E.push φ) g (y := fun i => G.hom.toAlgHom (E.gen i))
      (fun i => G.hom.map_mem (E.gen_mem i))).comp (E.pushCoeff φ))
    (g := (G.hom.toAlgHom : FreeExtension B E.degree →ₐ[k] _)) (fun a => ?_) fun i => ?_) p
  · refine (congrArg (extend (E := E.push φ) g (y := fun i => G.hom.toAlgHom (E.gen i))
      (fun i => G.hom.map_mem (E.gen_mem i))) (E.pushCoeff_coeff φ a)).trans
      ((extend_coeff (E := E.push φ) g _ _).trans ?_)
    exact (congrArg (fun F : B ⟶ S => F.hom.toAlgHom a) h).symm
  · exact (congrArg (extend (E := E.push φ) g (y := fun i => G.hom.toAlgHom (E.gen i))
      (fun i => G.hom.map_mem (E.gen_mem i))) (E.pushCoeff_gen φ i)).trans
      (extend_gen (E := E.push φ) g _ i)

/-- The map out of the cobase change given by maps out of `B'` and out of `E.total`. -/
noncomputable def pushDesc {S : CommDGAlgCat.{u} k} (g : B' ⟶ S) (G : E.total ⟶ S)
    (h : E.incl ≫ G = φ ≫ g) : (E.push φ).total ⟶ S :=
  lift g (y := fun i => G.hom.toAlgHom (E.gen i)) (fun i => G.hom.map_mem (E.gen_mem i))
    fun i => ((G.hom.map_d (E.gen i)).symm.trans (congrArg G.hom.toAlgHom (E.d_gen i))).trans
      (E.extend_pushCoeff φ g G h (E.val i)).symm

theorem pushDesc_gen {S : CommDGAlgCat.{u} k} (g : B' ⟶ S) (G : E.total ⟶ S)
    (h : E.incl ≫ G = φ ≫ g) (i : E.Index) :
    (E.pushDesc φ g G h).hom.toAlgHom ((E.push φ).gen i) = G.hom.toAlgHom (E.gen i) :=
  lift_gen (E := E.push φ) _ _ _ i

theorem incl_pushDesc {S : CommDGAlgCat.{u} k} (g : B' ⟶ S) (G : E.total ⟶ S)
    (h : E.incl ≫ G = φ ≫ g) : (E.push φ).incl ≫ E.pushDesc φ g G h = g :=
  incl_lift _ _ _

theorem pushHom_pushDesc {S : CommDGAlgCat.{u} k} (g : B' ⟶ S) (G : E.total ⟶ S)
    (h : E.incl ≫ G = φ ≫ g) : E.pushHom φ ≫ E.pushDesc φ g G h = G := by
  refine hom_ext ?_ fun i => ?_
  · exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) (E.incl_pushHom φ)).trans
      (Category.assoc _ _ _)).trans ((congrArg (φ ≫ ·) (E.incl_pushDesc φ g G h)).trans h.symm))
  · exact (congrArg (E.pushDesc φ g G h).hom.toAlgHom (E.pushHom_gen φ i)).trans
      (E.pushDesc_gen φ g G h i)

/-- **The cobase change is a pushout.** -/
theorem isPushout_pushHom : IsPushout E.incl φ (E.pushHom φ) (E.push φ).incl :=
  ⟨⟨E.incl_pushHom φ⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => E.pushDesc φ s.inr s.inl s.condition)
    (fun s => E.pushHom_pushDesc φ s.inr s.inl s.condition)
    (fun s => E.incl_pushDesc φ s.inr s.inl s.condition)
    fun s m h₁ h₂ => hom_ext (h₂.trans (E.incl_pushDesc φ s.inr s.inl s.condition).symm) fun i =>
      ((congrArg m.hom.toAlgHom (E.pushHom_gen φ i)).symm.trans
        (congrArg (fun F : E.total ⟶ s.pt => F.hom.toAlgHom (E.gen i)) h₁)).trans
          (E.pushDesc_gen φ s.inr s.inl s.condition i).symm⟩⟩

end DerivedGeometry.CellExtension
