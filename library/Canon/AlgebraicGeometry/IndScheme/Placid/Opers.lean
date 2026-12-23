import Canon.AlgebraicGeometry.Prestack.Placid
import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.RanSpace.Basic

universe u

open CategoryTheory Limits Opposite IsLocalRing TensorProduct

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The completed tensor product `Ô ⊗̂ R = lim_n (O/𝔪ⁿ ⊗_k R)`, `O` a local `k`-algebra.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
abbrev completedTensor (O : Type u) [CommRing O] [IsLocalRing O] [Algebra k O] (R : Type u)
    [CommRing R] [Algebra k R] : Type u :=
  AdicCompletion ((maximalIdeal O).map (Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] R))
    (O ⊗[k] R)

variable (k) in
/-- `F̂ ⊗̂ R = (Ô ⊗̂ R)[1/t]`, obtained by inverting the non-zero-divisors of `O`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
abbrev completedTensorPunctured (O : Type u) [CommRing O] [IsLocalRing O] [Algebra k O]
    (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  Localization ((nonZeroDivisors O).map (algebraMap O (completedTensor k O R)))

namespace Scheme

variable (X : Scheme.{u})

/-- The complete local ring `O_x` of `X` at `x`: the `𝔪_x`-adic completion of the stalk.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
abbrev completeLocalRing (x : X) : Type u :=
  AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

/-- The fraction field `F_x` of the complete local ring `O_x`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
abbrev completeLocalField (x : X) : Type u := FractionRing (X.completeLocalRing x)

/-- The punctured curve `X* = X − {x}` at a closed point `x`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
def puncturedAt (x : X) (hx : IsClosed ({x} : Set X)) : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩

variable {X}

/-- The `k`-algebra structure on the stalk `O_{X,x}` of a `k`-scheme `π : X ⟶ Spec k`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
@[instance_reducible] def stalkAlgebra (π : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra

variable {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) (R : Type u) [CommRing R] [Algebra k R]

/-- The disc `D_{x,R} = Spec(Ô_x ⊗̂ R)` at `x`, for a `k`-algebra `R`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
def disc (x : X) : Scheme.{u} :=
  letI := stalkAlgebra π x
  Spec (.of (completedTensor k (X.presheaf.stalk x) R))

/-- The punctured disc `D*_{x,R} = Spec(F̂_x ⊗̂ R)` at `x`, for a `k`-algebra `R`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
def puncturedDisc (x : X) : Scheme.{u} :=
  letI := stalkAlgebra π x
  Spec (.of (completedTensorPunctured k (X.presheaf.stalk x) R))

/-- The graph `Γ_y : Spec R → X_R = X ×_k Spec R` of an `R`-point `y` of `X` over `k`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
def graph (y : Spec (.of R) ⟶ X) (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    Spec (.of R) ⟶ pullback π (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  pullback.lift y (𝟙 _) (by rw [hy, Category.id_comp])

/-- The formal completion `Γ̂_y` of the graph `Γ_y` in `X_R`, a sub-prestack of `X_R`.
See more: Zhu, Introduction to affine Grassmannians and geometric Satake, §0.3.4, prose.
Catalogue: rt-con-disc-point-curve. -/
def formalGraph (y : Spec (.of R) ⟶ X)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    Subfunctor (affinePoints.obj (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k R))))) :=
  AffineScheme.formalCompletion (affinePoints.map (graph π R y hy))

end Scheme

namespace Prestack

/-- A placid affine `S`-scheme in the sense of GLC II: `p : T ⟶ S` with
`T ≅ lim_α U_α` over a cofiltered category, each `U_α` affine of finite type over `S`, flat
transitions, compatibly with `p`.
See more: GLC III (compatibility with parabolic induction), §4.5.2, eq. (4.27)–(4.29).
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
def IsFlatPlacid {S T : Scheme.{u}} (p : T ⟶ S) : Prop :=
  ∃ (A : Type u) (_ : SmallCategory A) (_ : IsCofiltered A) (U : A ⥤ Scheme.{u})
    (q : U ⟶ (Functor.const A).obj S) (c : Cone U) (_ : IsLimit c) (e : c.pt ≅ T),
    (∀ a, IsAffine (U.obj a) ∧ LocallyOfFiniteType (q.app a) ∧ e.inv ≫ c.π.app a ≫ q.app a = p) ∧
      ∀ ⦃a b : A⦄ (g : a ⟶ b), Flat (U.map g)

/-- An ind-affine ind-scheme `Y` over `S` is ind-placid if it is a filtered colimit, in prestacks,
of placid affine `S`-schemes `T_i` whose transition maps `T_i → T_j` are of finite presentation.
See more: GLC III (compatibility with parabolic induction), §4.5.2, eq. (4.27)–(4.29).
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
def IsIndPlacid {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (q : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  IsIndAffine Y ∧ ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (T : I ⥤ Scheme.{u})
    (ι : T ⋙ Scheme.affinePoints ⟶ (Functor.const I).obj Y), Nonempty (IsColimit (Cocone.mk Y ι)) ∧
    (∀ i, ∃ p : T.obj i ⟶ S, IsFlatPlacid p ∧ Scheme.affinePoints.map p = ι.app i ≫ q) ∧
      ∀ ⦃i j : I⦄ (g : i ⟶ j), LocallyOfFinitePresentation (T.map g)

end Prestack

section Free

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] {A : Type u}
  [CommRing A] [Algebra k A] (ρA : A →ₐ[k] A ⊗[k] H)

/-- An object of `Coh^K(Spec A)` for `K = Spec H` acting on `Spec A` through `ρA`: a finite
`A`-module `M` with a coassociative, counital coaction `M → M ⊗ H` satisfying
`ρ(a m) = ρA(a) ρ(m)`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker, p. 7.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
structure EquivariantCoherentModule where
  /-- The underlying module. -/
  M : Type u
  [addCommGroup : AddCommGroup M]
  [module : Module A M]
  [moduleK : Module k M]
  [isScalarTower : IsScalarTower k A M]
  [finite : Module.Finite A M]
  /-- The coaction. -/
  coact : M →ₗ[k] M ⊗[k] H
  coassoc : (TensorProduct.assoc k M H H).toLinearMap ∘ₗ coact.rTensor H ∘ₗ coact =
    (Coalgebra.comul (R := k) (A := H)).lTensor M ∘ₗ coact
  counit : (TensorProduct.rid k M).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor M ∘ₗ coact = LinearMap.id
  coact_smul (a : A) (m : M) : coact (a • m) =
    homTensorHomMap (σ₁₂ := RingHom.id k) (M := M) (N := H) (M₂ := M) (N₂ := H)
      (TensorProduct.map (Algebra.lsmul k k M).toLinearMap (LinearMap.mul k H) (ρA a)) (coact m)

attribute [instance] EquivariantCoherentModule.addCommGroup EquivariantCoherentModule.module
  EquivariantCoherentModule.moduleK EquivariantCoherentModule.isScalarTower

variable {k H ρA}

/-- A morphism of `Coh^K(Spec A)`: an `A`-linear map commuting with the coactions.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker, p. 7.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
@[ext] structure EquivariantCoherentModule.Hom (E₁ E₂ : EquivariantCoherentModule k H ρA) where
  /-- The underlying `A`-linear map. -/
  toLinearMap : E₁.M →ₗ[A] E₂.M
  comm (m : E₁.M) : (toLinearMap.restrictScalars k).rTensor H (E₁.coact m) =
    E₂.coact (toLinearMap m)

/-- `Coh^K(Spec A)`: equivariant coherent modules and equivariant `A`-linear maps.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker, p. 7.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
instance : Category (EquivariantCoherentModule k H ρA) where
  Hom := EquivariantCoherentModule.Hom
  id E := ⟨LinearMap.id, fun m => LinearMap.rTensor_id_apply _ _ (E.coact m)⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun m => by
    rw [LinearMap.restrictScalars_comp, LinearMap.rTensor_comp_apply, f.comm, g.comm]; rfl⟩

/-- The free objects `V ⊗ O_{Spec A}`, `V ∈ Rep(K)`: some finite-dimensional sub-comodule
`V ⊆ M` makes `A ⊗ V → M`, `a ⊗ v ↦ a v`, bijective.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker, p. 7.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
def EquivariantCoherentModule.IsFree : ObjectProperty (EquivariantCoherentModule k H ρA) :=
  fun E => ∃ V : Submodule k E.M, FiniteDimensional k V ∧
    (∀ v ∈ V, E.coact v ∈ LinearMap.range (V.subtype.rTensor H)) ∧
    Function.Bijective (TensorProduct.lift
      ((Algebra.lsmul k k E.M (A := A)).toLinearMap.compl₂ V.subtype))

/-- The full subcategory `Coh^K_{fr}(Spec A) ⊂ Coh^K(Spec A)` of free objects.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker, p. 7.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
abbrev EquivariantCoherentModule.Free :=
  (EquivariantCoherentModule.IsFree (k := k) (ρA := ρA)).FullSubcategory

end Free

end AlgebraicGeometry
