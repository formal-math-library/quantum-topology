/-
Tests for three-dimensional topological quantum field theories.
-/
import Canon.Bordism.ThreeDimTQFT
import Canon.Bordism.TQFT.Sanity

/-!
# Tests for `Canon.Bordism.ThreeDimTQFT`

Examples: the trivial theory; the theory of `n` colours, whose value on a connected surface, for
instance on the sphere, has dimension `n` and whose value on a connected closed three-manifold is
`n`; the tensor product of two theories, whose dimensions and invariants are the products.

The axioms, for every theory `Z`: the values have finite dimension; the empty surface goes to
`ℂ` and a disjoint union of surfaces to the tensor product; the value on a surface with the
opposite orientation is the dual space, and has the same dimension; an orientation-preserving
diffeomorphism of surfaces acts by an isomorphism, compatibly with composition and identity, and
carries the vector of a three-manifold to the vector of a diffeomorphic three-manifold; the
linear map of a gluing is the composite, that of a cylinder is the identity, that of a disjoint
union is the tensor product, and diffeomorphic bordisms have the same linear map; a closed
three-manifold has a number as its value, and the product of a surface with the circle, made
of the two bent cylinders over the surface, has the dimension of the value on the surface.

What is not a theory: no theory is constant at `ℂ²`, and none has a zero space on the empty
surface.
-/

namespace BordismB.ThreeDimTQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct

/-! ### Examples -/

/-- **The trivial theory.**  There is a three-dimensional theory whose value on every surface
has dimension one and whose value on every closed three-manifold is the identity. -/
theorem exists_trivial :
    ∃ Z : ThreeDimTQFT, (∀ S : ClosedOrientedManifold 2, Module.finrank ℂ (Z.obj S) = 1) ∧
      ∀ (X : BordismB (empty 2) (empty 2)) (v : Z.obj (empty 2)),
        (Z.map (Hom.mk X : empty 2 ⟶ empty 2)).hom v = v :=
  ⟨⟨TQFTSanity.trivial 2 (ModuleCat.{0} ℂ)⟩, fun _ => Module.finrank_self ℂ, fun _ _ => rfl⟩

/-- The value of the colouring theory on a connected surface is a vector space whose dimension
is the number of colours: a colouring of a connected surface is constant. -/
theorem finrank_colouringTQFT_obj (κ : Type) [Finite κ] (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] :
    Module.finrank ℂ ((colouringTQFT ℂ κ 2).obj S) = Nat.card κ := by
  classical
  let _ := Fintype.ofFinite κ
  let e : LocallyConstant S.carrier κ ≃ κ :=
    { toFun := fun c => c (Classical.arbitrary S.carrier)
      invFun := fun a => LocallyConstant.const _ a
      left_inv := fun c => LocallyConstant.ext fun x => c.apply_eq_of_preconnectedSpace _ _
      right_inv := fun _ => rfl }
  let _ : Fintype (LocallyConstant S.carrier κ) := Fintype.ofEquiv κ e.symm
  change Module.finrank ℂ (LocallyConstant S.carrier κ → ℂ) = Nat.card κ
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr e]

/-- **The theory of `n` colours.**  For every `n` there is a three-dimensional theory whose
value on every connected surface, for instance on the sphere, has dimension `n`, and whose value
on every connected closed three-manifold is the multiplication by `n`. -/
theorem exists_colouring (n : ℕ) :
    ∃ Z : ThreeDimTQFT,
      (∀ S : ClosedOrientedManifold 2, ConnectedSpace S.carrier →
        Module.finrank ℂ (Z.obj S) = n) ∧
      Module.finrank ℂ (Z.obj (unitSphere 2)) = n ∧
      ∀ X : BordismB (empty 2) (empty 2), ConnectedSpace X.carrier →
        ∀ v : Z.obj (empty 2), (Z.map (Hom.mk X : empty 2 ⟶ empty 2)).hom v = (n : ℂ) • v := by
  have h : ∀ S : ClosedOrientedManifold 2, ConnectedSpace S.carrier →
      Module.finrank ℂ ((colouringTQFT ℂ (Fin n) 2).obj S) = n := fun S _ =>
    (finrank_colouringTQFT_obj (Fin n) S).trans (Nat.card_fin n)
  refine ⟨⟨colouringTQFT ℂ (Fin n) 2⟩, h, h _ (connectedSpace_unitSphere 1), fun X _ v => ?_⟩
  have := TQFTSanity.colouringTQFT_map_mk_closed ℂ (Fin n) X v
  rwa [Nat.card_fin] at this

/-- **The tensor product of two theories** is a theory: the dimensions of the values multiply,
and so do the values on a closed three-manifold. -/
theorem exists_tensorProduct (Z Z' : ThreeDimTQFT) :
    ∃ Z'' : ThreeDimTQFT,
      (∀ S : ClosedOrientedManifold 2, Module.finrank ℂ (Z''.obj S) =
        Module.finrank ℂ (Z.obj S) * Module.finrank ℂ (Z'.obj S)) ∧
      ∀ (X : BordismB (empty 2) (empty 2)) (c c' : ℂ),
        (∀ v : Z.obj (empty 2), (Z.map (Hom.mk X : empty 2 ⟶ empty 2)).hom v = c • v) →
        (∀ v : Z'.obj (empty 2), (Z'.map (Hom.mk X : empty 2 ⟶ empty 2)).hom v = c' • v) →
        ∀ t : Z''.obj (empty 2),
          (Z''.map (Hom.mk X : empty 2 ⟶ empty 2)).hom t = (c * c') • t :=
  ⟨⟨TQFTSanity.tensorProduct Z.toTQFT Z'.toTQFT⟩,
    fun S => TQFTSanity.finrank_tensorProduct_obj Z.toTQFT Z'.toTQFT S,
    fun X c c' hc hc' t =>
      TQFTSanity.tensorProduct_map_mk_closed Z.toTQFT Z'.toTQFT X c c' hc hc' t⟩

/-! ### The vector spaces of the surfaces -/

/-- The vector space of every surface has finite dimension. -/
theorem finite_obj (Z : ThreeDimTQFT) (S : ClosedOrientedManifold 2) :
    Module.Finite ℂ (Z.obj S) :=
  TQFTSanity.finite_obj Z.toTQFT S

/-- The vector space of the empty surface is `ℂ`. -/
theorem nonempty_linearEquiv_obj_empty (Z : ThreeDimTQFT) :
    Nonempty (Z.obj (empty 2) ≃ₗ[ℂ] ℂ) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv⟩

/-- The vector space of a disjoint union of two surfaces is the tensor product of their vector
spaces. -/
theorem nonempty_linearEquiv_obj_sum (Z : ThreeDimTQFT) (S S' : ClosedOrientedManifold 2) :
    Nonempty (Z.obj (S.sum S') ≃ₗ[ℂ] Z.obj S ⊗[ℂ] Z.obj S') :=
  ⟨(Functor.Monoidal.μIso Z.toFunctor S S').symm.toLinearEquiv⟩

/-- The dimension of the vector space of a disjoint union of two surfaces is the product of the
dimensions. -/
theorem finrank_obj_sum (Z : ThreeDimTQFT) (S S' : ClosedOrientedManifold 2) :
    Module.finrank ℂ (Z.obj (S.sum S')) =
      Module.finrank ℂ (Z.obj S) * Module.finrank ℂ (Z.obj S') := by
  obtain ⟨e⟩ := nonempty_linearEquiv_obj_sum Z S S'
  rw [e.finrank_eq, Module.finrank_tensorProduct]

/-- The vector space of a surface with the opposite orientation is the dual of the vector space
of the surface: the linear map of the bent cylinder from `-S ⊔ S` to the empty surface is a
perfect pairing. -/
theorem exists_dualEquiv (Z : ThreeDimTQFT) (S : ClosedOrientedManifold 2) :
    ∃ e : Z.obj S.reverse ≃ₗ[ℂ] Module.Dual ℂ (Z.obj S),
      ∀ (b : Z.obj S.reverse) (a : Z.obj S),
        e b a = (η Z.toFunctor).hom
          ((Z.map (Hom.mk (cylinder S).bendOut : S.reverse.sum S ⟶ empty 2)).hom
            ((μ Z.toFunctor S.reverse S).hom (b ⊗ₜ[ℂ] a))) :=
  TQFTSanity.exists_dualEquiv Z.toTQFT S

/-- A surface and the surface with the opposite orientation have vector spaces of the same
dimension. -/
theorem finrank_obj_reverse (Z : ThreeDimTQFT) (S : ClosedOrientedManifold 2) :
    Module.finrank ℂ (Z.obj S.reverse) = Module.finrank ℂ (Z.obj S) :=
  TQFTSanity.finrank_obj_reverse Z.toTQFT S

/-! ### Diffeomorphisms of surfaces -/

section Diffeomorphisms

variable (Z : ThreeDimTQFT) {S S' S'' : ClosedOrientedManifold 2}

/-- An orientation-preserving diffeomorphism of surfaces acts by a linear isomorphism. -/
theorem isIso_map_ofDiffeo (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    IsIso (Z.map (Hom.ofDiffeo f hf : S ⟶ S')) :=
  TQFTSanity.isIso_map_ofDiffeo Z.toTQFT f hf

/-- The action of a composite of two diffeomorphisms is the composite of their actions. -/
theorem map_ofDiffeo_trans (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    (g : S'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.carrier)
    (hg : S'.orientation.Preserves S''.orientation g) :
    Z.map (Hom.ofDiffeo (f.trans g) (preserves_trans hf hg) : S ⟶ S'') =
      Z.map (Hom.ofDiffeo f hf : S ⟶ S') ≫ Z.map (Hom.ofDiffeo g hg : S' ⟶ S'') := by
  rw [← Z.map_comp]
  exact congrArg Z.map (Hom.ofDiffeo_comp_ofDiffeo f hf g hg).symm

/-- The identity diffeomorphism acts by the identity. -/
theorem map_ofDiffeo_refl (S : ClosedOrientedManifold 2) :
    Z.map (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) S.carrier ∞) (preserves_refl S) : S ⟶ S) =
      𝟙 (Z.obj S) :=
  Z.map_id S

end Diffeomorphisms

/-! ### Three-manifolds -/

/-- The vector of a compact oriented three-manifold `M` with boundary `S`, a bordism from the
empty surface to `S`: the image of `1` under the linear map of `M`, from the vector space of the
empty surface, which is `ℂ`, to the vector space of `S`. -/
noncomputable def vector (Z : ThreeDimTQFT) {S : ClosedOrientedManifold 2}
    (M : BordismB (empty 2) S) : Z.obj S :=
  (Z.map (Hom.mk M : empty 2 ⟶ S)).hom ((ε Z.toFunctor).hom (1 : ℂ))

section Bordisms

variable (Z : ThreeDimTQFT) {S S' S₁ S₂ S₃ : ClosedOrientedManifold 2}

/-- **Naturality.**  If a diffeomorphism of three-manifolds `M → M'` restricts on the boundary
to the orientation-preserving diffeomorphism `f : S → S'`, that is, if `M` with its boundary
identified with `S'` through `f` is equivalent to `M'`, then the action of `f` carries the vector
of `M` to the vector of `M'`. -/
theorem map_ofDiffeo_vector (M : BordismB (empty 2) S) (M' : BordismB (empty 2) S')
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f)
    (h : (M.relabelOut f hf).Equiv M') :
    (Z.map (Hom.ofDiffeo f hf : S ⟶ S')).hom (vector Z M) = vector Z M' := by
  have h1 : Z.map (Hom.mk M : empty 2 ⟶ S) ≫ Z.map (Hom.ofDiffeo f hf : S ⟶ S') =
      Z.map (Hom.mk M' : empty 2 ⟶ S') := by
    rw [← Z.map_comp]
    exact congrArg Z.map ((Hom.mk_comp_ofDiffeo M f hf).trans (Hom.mk_eq_mk h))
  exact congrArg (fun φ => φ.hom ((ε Z.toFunctor).hom (1 : ℂ))) h1

/-- **Gluing is composition.**  The linear map of a gluing of two bordisms along a surface is
the composite of their linear maps. -/
theorem map_mk_eq_of_isGluing {W₁ : BordismB S₁ S₂} {W₂ : BordismB S₂ S₃} {X : BordismB S₁ S₃}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.map (Hom.mk X : S₁ ⟶ S₃) = Z.map (Hom.mk W₁ : S₁ ⟶ S₂) ≫ Z.map (Hom.mk W₂ : S₂ ⟶ S₃) :=
  TQFTSanity.map_mk_eq_of_isGluing Z.toTQFT h

/-- **The cylinder acts trivially.**  The linear map of the cylinder over a surface is the
identity. -/
theorem map_mk_cylinder (S : ClosedOrientedManifold 2) :
    Z.map (Hom.mk (cylinder S) : S ⟶ S) = 𝟙 (Z.obj S) :=
  Z.map_id S

/-- Bordisms which are diffeomorphic, by a diffeomorphism which respects the collars of the
ends, have the same linear map. -/
theorem map_mk_eq_of_equiv {W W' : BordismB S₁ S₂} (h : W.Equiv W') :
    Z.map (Hom.mk W : S₁ ⟶ S₂) = Z.map (Hom.mk W' : S₁ ⟶ S₂) :=
  TQFTSanity.map_mk_eq_of_equiv Z.toTQFT h

/-- **Disjoint unions are tensor products.**  The linear map of the disjoint union of two
bordisms is the tensor product of their linear maps, between the identifications of the vector
spaces of the disjoint unions with the tensor products. -/
theorem map_mk_sum {S₁' S₂' : ClosedOrientedManifold 2} (W : BordismB S₁ S₂)
    (W' : BordismB S₁' S₂') :
    Z.map (Hom.mk (W.sum W') : S₁.sum S₁' ⟶ S₂.sum S₂') =
      δ Z.toFunctor S₁ S₁' ≫ (Z.map (Hom.mk W : S₁ ⟶ S₂) ⊗ₘ Z.map (Hom.mk W' : S₁' ⟶ S₂')) ≫
        μ Z.toFunctor S₂ S₂' :=
  TQFTSanity.map_mk_sum Z.toTQFT W W'

/-- The value of a theory on a closed three-manifold, a bordism from the empty surface to
itself, is a number: its linear map is the multiplication by a unique scalar. -/
theorem existsUnique_map_mk_closed (X : BordismB (empty 2) (empty 2)) :
    ∃! c : ℂ, ∀ v : Z.obj (empty 2), (Z.map (Hom.mk X : empty 2 ⟶ empty 2)).hom v = c • v :=
  TQFTSanity.existsUnique_map_mk_closed Z.toTQFT X

/-- The value of a theory on the closed three-manifold made of the two bent cylinders over a
surface `S`, the product of `S` with the circle, is the dimension of the vector space of `S`. -/
theorem map_bendIn_comp_sumComm_comp_bendOut (S : ClosedOrientedManifold 2) :
    (η Z.toFunctor).hom
      ((Z.map ((Hom.mk (cylinder S).bendIn : empty 2 ⟶ S.sum S.reverse) ≫
        (Hom.ofDiffeo (sumComm S S.reverse) (preserves_sumComm S S.reverse) :
          S.sum S.reverse ⟶ S.reverse.sum S) ≫
        (Hom.mk (cylinder S).bendOut : S.reverse.sum S ⟶ empty 2))).hom
        ((ε Z.toFunctor).hom (1 : ℂ))) = (Module.finrank ℂ (Z.obj S) : ℂ) :=
  TQFTSanity.map_bendIn_comp_sumComm_comp_bendOut Z.toTQFT S

end Bordisms

/-! ### What is not a theory -/

/-- The vector space of the empty surface has dimension one: it is not zero. -/
theorem finrank_obj_empty (Z : ThreeDimTQFT) : Module.finrank ℂ (Z.obj (empty 2)) = 1 :=
  TQFTSanity.finrank_obj_empty Z.toTQFT

/-- No theory is constant at `ℂ²`: the functor which sends every surface to `ℂ²` and every
bordism to the identity underlies no theory. -/
theorem toFunctor_ne_const (Z : ThreeDimTQFT) :
    Z.toFunctor ≠
      (Functor.const (ClosedOrientedManifold 2)).obj (ModuleCat.of ℂ (Fin 2 → ℂ)) := by
  refine TQFTSanity.toFunctor_ne_const Z.toTQFT _ ⟨fun e => ?_⟩
  have h : Module.finrank ℂ (Fin 2 → ℂ) = Module.finrank ℂ ℂ := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h
  exact absurd h (by norm_num)

end BordismB.ThreeDimTQFTSanity
