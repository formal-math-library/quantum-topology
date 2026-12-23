/-
Forgetting the orientations of closed oriented manifolds and of oriented bordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Unoriented.Monoidal

/-!
# Forgetting orientations

Every closed oriented manifold is a closed manifold and every oriented bordism is a bordism: drop
the orientations.  This file defines the two forgetful maps and shows that they carry the
structure of the oriented bordism category to that of the unoriented one: equivalent bordisms to
equivalent bordisms, gluings to gluings, cylinders to cylinders, disjoint unions to disjoint
unions, and the bordism attached to a diffeomorphism to the bordism attached to it.  Together
they make the forgetful functor from the oriented to the unoriented bordism category, which
commutes with the tensor products and sends the associativity, unit and symmetry isomorphisms of
one to those of the other.

## Main definitions

* `BordismB.ClosedOrientedManifold.forget M`: the closed manifold under a closed oriented one.
* `BordismB.forget W`: the bordism under an oriented bordism, with the same collars.
* `BordismB.forgetFunctor m`: the forgetful functor between the bordism categories.

## Main results

* `BordismB.Equiv.forget`, `BordismB.IsGluing.forget`: equivalences and gluings are kept.
* `BordismB.forget_cylinder`, `BordismB.forget_sum`, `BordismB.forget_ofDiffeo`: cylinders, disjoint
  unions and the bordisms attached to diffeomorphisms are kept, on the nose.
* `BordismB.forgetFunctor_map_tensorHom`, `BordismB.forgetFunctor_map_associator_hom`,
  `BordismB.forgetFunctor_map_braiding_hom` and the two unitor lemmas: the forgetful functor is
  strictly compatible with the symmetric monoidal structures.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The closed manifold under a closed oriented manifold: the same space with the same smooth
structure, the orientation being dropped. -/
def ClosedOrientedManifold.forget (M : ClosedOrientedManifold m) :
    Unoriented.BordismB.ClosedManifold m where
  carrier := M.carrier

variable {M N P M' N' : ClosedOrientedManifold m}

/-- The bordism under an oriented bordism: the same manifold with the same two collars, the
orientation and the two conditions on the collars which mention it being dropped. -/
def forget (W : BordismB M N) : Unoriented.BordismB M.forget N.forget where
  carrier := W.carrier
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      W.isLocalDiffeomorph_inCollar
      W.isLocalDiffeomorph_outCollar
  injective_collar := Manifold.injective_elimCollar
      W.injective_inCollar
      W.injective_outCollar
      W.disjoint_range
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar W.boundary_eq

/-- Equivalent oriented bordisms are equivalent as bordisms: forget that the diffeomorphism
preserves orientation. -/
theorem Equiv.forget {W W' : BordismB M N} (h : W.Equiv W') : W.forget.Equiv W'.forget := by
  obtain ⟨ψ, -, hin, hout⟩ := h
  exact ⟨ψ, hin, hout⟩

/-- A gluing of oriented bordisms is a gluing of the bordisms under them, by the same maps. -/
theorem IsGluing.forget {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Unoriented.BordismB.IsGluing W₁.forget W₂.forget X.forget j₁ j₂ :=
  Unoriented.BordismB.IsGluing.mk h.continuous_left h.continuous_right h.injective_left
    h.injective_right h.range_union h.eq_iff h.isLocalDiffeomorphAt_left
    h.isLocalDiffeomorphAt_right h.isLocalDiffeomorphAt_bicollar h.exists_inCollar
    h.exists_outCollar

/-- The bordism under the oriented cylinder over `M` is the cylinder over the manifold under
`M`. -/
theorem forget_cylinder (M : ClosedOrientedManifold m) :
    (cylinder M).forget = Unoriented.BordismB.cylinder M.forget :=
  rfl

/-- The closed manifold under a disjoint union is the disjoint union of the closed manifolds
under the summands. -/
theorem ClosedOrientedManifold.forget_sum (M N : ClosedOrientedManifold m) :
    (M.sum N).forget = M.forget.sum N.forget :=
  rfl

/-- The closed manifold under the empty oriented manifold is the empty manifold. -/
theorem ClosedOrientedManifold.forget_empty (m : ℕ) :
    (ClosedOrientedManifold.empty m).forget = Unoriented.BordismB.ClosedManifold.empty m :=
  rfl

/-- The bordism under a disjoint union of oriented bordisms is the disjoint union of the bordisms
under them. -/
theorem forget_sum (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').forget = W.forget.sum W'.forget :=
  rfl

/-- Forgetting the orientations commutes with relabelling the incoming end. -/
theorem forget_relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    (W.relabelIn f hf).forget = W.forget.relabelIn (M' := M'.forget) f :=
  rfl

/-- Forgetting the orientations commutes with relabelling the outgoing end. -/
theorem forget_relabelOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    (W.relabelOut g hg).forget = W.forget.relabelOut (N' := N'.forget) g :=
  rfl

/-- The bordism under the oriented bordism attached to an orientation-preserving diffeomorphism
is the bordism attached to that diffeomorphism. -/
theorem forget_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (ofDiffeo f hf).forget = Unoriented.BordismB.ofDiffeo (M := M.forget) (N := N.forget) f :=
  rfl

/-- The map on classes of bordisms induced by forgetting the orientations. -/
def Hom.forget (f : Hom M N) : Unoriented.BordismB.Hom M.forget N.forget :=
  Quotient.map BordismB.forget (fun _ _ h => Equiv.forget h) f

/-- The class of an oriented bordism goes to the class of the bordism under it. -/
theorem Hom.forget_mk (W : BordismB M N) :
    (Hom.mk W).forget = Unoriented.BordismB.Hom.mk W.forget :=
  rfl

/-- Forgetting the orientations is compatible with the composition of classes of bordisms. -/
theorem Hom.forget_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).forget = f.forget.comp g.forget := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  rw [Hom.mk_comp_mk, Hom.forget_mk, Hom.forget_mk, Hom.forget_mk]
  exact (Unoriented.BordismB.Hom.mk_comp_mk_eq_of_isGluing (isGluing_glue W₁ W₂).forget).symm

/-- The forgetful functor from the oriented bordism category to the unoriented one: a closed
oriented manifold goes to the closed manifold under it, and the class of an oriented bordism to
the class of the bordism under it. -/
def forgetFunctor (m : ℕ) :
    ClosedOrientedManifold m ⥤ Unoriented.BordismB.ClosedManifold m where
  obj M := M.forget
  map f := Hom.forget f
  map_id _ := rfl
  map_comp f g := Hom.forget_comp f g

/-- The forgetful functor on objects. -/
theorem forgetFunctor_obj (M : ClosedOrientedManifold m) : (forgetFunctor m).obj M = M.forget :=
  rfl

/-- The forgetful functor on the class of a bordism. -/
theorem forgetFunctor_map_mk (W : BordismB M N) :
    (forgetFunctor m).map (X := M) (Y := N) (Hom.mk W) = Unoriented.BordismB.Hom.mk W.forget :=
  rfl

/-- The forgetful functor sends a disjoint union of morphisms to the disjoint union of their
images. -/
theorem forgetFunctor_map_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    (forgetFunctor m).map (f ⊗ₘ g) =
      ((forgetFunctor m).map f ⊗ₘ (forgetFunctor m).map g :
        M.forget ⊗ M'.forget ⟶ N.forget ⊗ N'.forget) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  rfl

/-- The forgetful functor sends the associator of the oriented bordism category to that of the
unoriented one. -/
theorem forgetFunctor_map_associator_hom (X Y Z : ClosedOrientedManifold m) :
    (forgetFunctor m).map (α_ X Y Z).hom = (α_ X.forget Y.forget Z.forget).hom :=
  rfl

/-- The forgetful functor sends the left unitor of the oriented bordism category to that of the
unoriented one. -/
theorem forgetFunctor_map_leftUnitor_hom (X : ClosedOrientedManifold m) :
    (forgetFunctor m).map (λ_ X).hom = (λ_ X.forget).hom :=
  rfl

/-- The forgetful functor sends the right unitor of the oriented bordism category to that of the
unoriented one. -/
theorem forgetFunctor_map_rightUnitor_hom (X : ClosedOrientedManifold m) :
    (forgetFunctor m).map (ρ_ X).hom = (ρ_ X.forget).hom :=
  rfl

/-- The forgetful functor sends the braiding of the oriented bordism category to that of the
unoriented one. -/
theorem forgetFunctor_map_braiding_hom (X Y : ClosedOrientedManifold m) :
    (forgetFunctor m).map (β_ X Y).hom = (β_ X.forget Y.forget).hom :=
  rfl

end BordismB
