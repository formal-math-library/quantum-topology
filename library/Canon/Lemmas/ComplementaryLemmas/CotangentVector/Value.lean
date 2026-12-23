import Canon.Lemmas.ComplementaryLemmas.CotangentVector.ZeroSection

/-!
# The values of functions at a rational point

The local ring of a scheme at a rational point maps onto the ground field: a germ of functions is
sent to its value at the point.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra sectionAlgebra

namespace RationalPoint

/-- The value at a rational point of a germ of functions. -/
def germValue (x : RationalPoint X) : X.left.presheaf.stalk x.image →+* k :=
  (Scheme.stalkClosedPointTo (R := .of k) x.left).hom

/-- A germ of functions is invertible exactly if its value is not zero. -/
theorem germValue_ne_zero_iff (x : RationalPoint X) (r : X.left.presheaf.stalk x.image) :
    x.germValue r ≠ 0 ↔ IsUnit r := by
  have : IsLocalHom x.germValue :=
    inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo (R := .of k) x.left).hom)
  rw [← isUnit_iff_ne_zero, isUnit_map_iff]

/-- The value of the germ of a function. -/
theorem germValue_germ (x : RationalPoint X) (c : Γ(X.left, ⊤)) :
    x.germValue (X.left.presheaf.germ ⊤ x.image trivial c) = x.value c := by
  refine (congrArg (fun f => f.hom c)
    (Scheme.germ_stalkClosedPointTo (R := .of k) x.left ⊤ trivial)).trans ?_
  exact congrArg (Scheme.ΓSpecIso (.of k)).hom (congrArg (fun f => f.hom (x.left.appTop c))
    ((Spec (.of k)).presheaf.map_id _))

/-- The evaluation of functions at a rational point, as a ring homomorphism. -/
def valueHom (x : RationalPoint X) : Γ(X.left, ⊤) →+* k :=
  (x.left.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

/-- The value of a constant germ. -/
theorem germValue_algebraMap (x : RationalPoint X) (c : k) :
    x.germValue (algebraMap k _ c) = c := by
  have h := x.germValue_germ (algebraMap k _ c)
  rw [value_algebraMap] at h
  refine Eq.trans (congrArg x.germValue ?_) h
  have e : X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop := X.hom.appLE_eq_app
  exact congrArg (fun f => X.left.presheaf.germ ⊤ x.image trivial
    (f.hom ((Scheme.ΓSpecIso (.of k)).inv c))) e.symm

/-- The value at `g(x)` of a germ `r` is the value at `x` of `r ∘ g`. -/
theorem germValue_comp (g : X ⟶ Y) (x : RationalPoint X)
    (r : Y.left.presheaf.stalk (g.left x.image)) :
    germValue (x ≫ g) r = x.germValue (g.left.stalkMap x.image r) :=
  congrArg (fun f => f.hom r) (Scheme.stalkClosedPointTo_comp (R := .of k) x.left g.left)

/-- In the cotangent space at a rational point functions act by their values. -/
theorem mk_smul (y : RationalPoint Y) (r : Y.left.presheaf.stalk y.image)
    (m : Ω[Y.left.presheaf.stalk y.image⁄k]) :
    (Submodule.Quotient.mk (r • m) : CotangentSpace y) =
      y.germValue r • (Submodule.Quotient.mk m : CotangentSpace y) := by
  have h : r - algebraMap k _ (y.germValue r) ∈ maximalIdeal (Y.left.presheaf.stalk y.image) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← y.germValue_ne_zero_iff, not_not, map_sub,
      germValue_algebraMap, sub_self]
  refine (Submodule.Quotient.eq _).2 (?_ : r • m - y.germValue r • m ∈ _)
  rw [← algebraMap_smul (Y.left.presheaf.stalk y.image) (y.germValue r) m, ← sub_smul]
  exact Submodule.smul_mem_smul h trivial

end RationalPoint

end ComplementaryLemmas
