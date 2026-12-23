import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Defs

universe u

open CategoryTheory Limits Opposite TensorProduct

namespace AlgebraicGeometry.Scheme

section NormalizationIn

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [CommRing L] [Algebra X.functionField L]

/-- For an integral scheme `X` with function field `K` and a `K`-algebra `L`, the morphism
`Spec L → Spec K → X` through the generic point.
Original citation: Milne, Lectures on Étale Cohomology, p. 22.
See more: Stacks Project, Tag 0BAK.
Catalogue: nt-con-normalization. -/
noncomputable def fromSpecOverFunctionField : Spec (.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ X.fromSpecStalk (genericPoint X)

/-- `Spec L → X` is quasi-compact: it factors through `Spec K(X)`, a point. Needed for the
relative normalization of `Spec L → X`.
Original citation: Milne, Lectures on Étale Cohomology, p. 22.
See more: Stacks Project, Morphisms of Schemes, Definition 29.53.3.
Catalogue: nt-con-normalization. -/
instance quasiCompact_fromSpecOverFunctionField : QuasiCompact (X.fromSpecOverFunctionField L) :=
  haveI : QuasiCompact (X.fromSpecStalk (genericPoint X)) :=
    ⟨fun _ _ _ => Set.Subsingleton.isCompact fun a _ b _ =>
      Subsingleton.elim (α := PrimeSpectrum X.functionField) a b⟩
  inferInstanceAs (QuasiCompact (_ ≫ X.fromSpecStalk (genericPoint X)))

/-- The *normalization of `X` in `L`*, as a scheme `Y` with its morphism `ν : Y → X`: for an
integral scheme `X` with function field `K` and a `K`-algebra `L` (in the usual setting, `X` connected
normal and `L/K` finite separable), `Y` is obtained by gluing `Spec B`, `B` the integral closure
of `A` in `L`, over the affine opens `Spec A ⊆ X`; it is the relative normalization of
`Spec L → X`, and `ν` is integral (finite when `X` is normal noetherian and `L/K` finite
separable).
Original citation: Milne, Lectures on Étale Cohomology, p. 22.
See more: Stacks Project, Tag 0BAK.
Catalogue: nt-con-normalization. -/
noncomputable def normalizationInAlgebra : Over X :=
  Over.mk (X.fromSpecOverFunctionField L).fromNormalization

end NormalizationIn

/-- The multiplicative group `G_m` on the small étale site of `X`: the presheaf
`V ↦ Γ(V, O_V)^×`, written additively.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181.
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
noncomputable def etaleUnits (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙
    CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

/-- The sections of `G_m` over `V` are the units of `Γ(V, O_V)`.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181.
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
@[simp]
lemma etaleUnits_obj (X : Scheme.{u}) (V : X.Etaleᵒᵖ) :
    X.etaleUnits.obj V = AddCommGrpCat.of (Additive Γ(V.unop.left, ⊤)ˣ) :=
  rfl

/-- For a ring map `φ : A → B` from a domain `A` with fraction field `F`, the *generic norm* of
`b ∈ B`: the norm of `1 ⊗ b` from the `F`-algebra `F ⊗_A B` down to `F` (the field norm at the
generic point when `F ⊗_A B` is a product of fields; `1` when `F ⊗_A B` is not finite over `F`).
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181.
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
noncomputable def _root_.RingHom.genericNorm {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B) (b : B) : FractionRing A :=
  letI := φ.toAlgebra
  Algebra.norm (FractionRing A) ((1 : FractionRing A) ⊗ₜ[A] b)

/-- A *norm map* `Nm : ν_* G_{m,U'} → G_{m,U}` for `ν : U' ⟶ U`: a morphism of presheaves on the
small étale site of `U` which, on an affine `V` étale over `U` with `A = Γ(V, O_V)` a domain with
fraction field `F`, sends a unit `s` of `Γ(V ×_U U')` to the element whose image in `F` is the
norm of `1 ⊗ s` from `F ⊗_A Γ(V ×_U U')` to `F` (the field norm `K' ⊗_K L → L`). For `ν` the
normalization of `U` in a finite Galois `K'/K` this is Milne's canonical norm map.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181.
Catalogue: nt-con-norm-map-for-the-multiplicative-group-sheaf. -/
structure Hom.UnitsNorm {U U' : Scheme.{u}} (ν : U' ⟶ U) where
  /-- The morphism `ν_* G_{m,U'} ⟶ G_{m,U}`. -/
  hom : (ν.etaleDirectImage AddCommGrpCat.{u}).obj U'.etaleUnits ⟶ U.etaleUnits
  /-- On affine `V` with `Γ(V)` a domain, `Nm(s)` is the norm of `1 ⊗ s` at the generic point. -/
  algebraMap_hom_app : ∀ (V : U.Etale) [IsAffine V.left] [IsDomain Γ(V.left, ⊤)]
    (s : Γ(pullback V.hom ν, ⊤)ˣ),
    algebraMap Γ(V.left, ⊤) (FractionRing Γ(V.left, ⊤))
        ((Additive.toMul ((hom.app (op V)).hom (Additive.ofMul s)) : Γ(V.left, ⊤)ˣ) :
          Γ(V.left, ⊤)) =
      RingHom.genericNorm (A := Γ(V.left, ⊤)) (B := Γ(pullback V.hom ν, ⊤))
        (pullback.fst V.hom ν).appTop.hom s

end AlgebraicGeometry.Scheme
