import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

universe u

open TensorProduct CategoryTheory Limits MonoidalCategory

namespace PointedCone

variable {N : Type u} [AddCommGroup N]

/-- A strongly convex polyhedral cone in `N_ℝ = ℝ ⊗[ℤ] N`: a cone `ℝ_{≥0} x_1 + ⋯ + ℝ_{≥0} x_n`
spanned by finitely many lattice points `x_i ∈ N` that contains no line through the origin (its
lineality space `σ ∩ -σ` is `0`).

See more: Scholze, Perfectoid spaces, §8, Definition 8.2 (i), p. 44.
Catalogue: nt-def-strongly-convex-polyhedral-cone. -/
def IsStronglyConvexPolyhedral [Module.Free ℤ N] [Module.Finite ℤ N]
    (σ : PointedCone ℝ (ℝ ⊗[ℤ] N)) : Prop :=
  (∃ s : Finset N, σ = hull ℝ ((fun x : N ↦ (1 : ℝ) ⊗ₜ[ℤ] x) '' s)) ∧ σ.lineal = ⊥

/-- A fan `Σ` in `N_ℝ`: a nonempty finite set of strongly convex polyhedral cones that is closed
under taking faces, and such that the intersection of any two of its cones is a face of both.

See more: Scholze, Perfectoid spaces, §8, Definition 8.2 (ii), p. 45.
Catalogue: nt-def-fan. -/
structure Fan (N : Type u) [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] where
  /-- The cones of the fan. -/
  cones : Finset (PointedCone ℝ (ℝ ⊗[ℤ] N))
  nonempty : cones.Nonempty
  isStronglyConvexPolyhedral : ∀ σ ∈ cones, σ.IsStronglyConvexPolyhedral
  isFaceOf_mem : ∀ σ ∈ cones, ∀ τ : PointedCone ℝ (ℝ ⊗[ℤ] N), τ.IsFaceOf σ → τ ∈ cones
  inf_isFaceOf : ∀ σ ∈ cones, ∀ τ ∈ cones, (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ

/-- The pairing `⟨m, v⟩ ∈ ℝ` of a character `m ∈ M = Hom(N, ℤ)` with `v ∈ N_ℝ`, that is, the
`ℝ`-linear extension `m ⊗ ℝ : N_ℝ → ℝ` of `m`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def dualPairing [Module.Free ℤ N] [Module.Finite ℤ N] (m : Module.Dual ℤ N) :
    ℝ ⊗[ℤ] N →ₗ[ℝ] ℝ :=
  (AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap ∘ₗ m.baseChange ℝ

/-- The semigroup `σ^∨ ∩ M = {m ∈ M | ⟨m, v⟩ ≥ 0 for all v ∈ σ}`, whose semigroup algebra
`k[σ^∨ ∩ M]` is the coordinate ring of the affine chart `U_σ`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def dualSemigroup [Module.Free ℤ N] [Module.Finite ℤ N]
    (σ : PointedCone ℝ (ℝ ⊗[ℤ] N)) : AddSubmonoid (Module.Dual ℤ N) where
  carrier := {m | ∀ v ∈ σ, 0 ≤ dualPairing m v}
  add_mem' {a b} ha hb := fun v hv ↦ by
    have h := add_nonneg (ha v hv) (hb v hv)
    simpa only [dualPairing, LinearMap.baseChange_add, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.add_apply, map_add, ge_iff_le] using h
  zero_mem' := fun v _ ↦ by
    simp only [dualPairing, LinearMap.baseChange_zero, LinearMap.comp_zero, LinearMap.zero_apply,
      le_refl]

namespace Fan

variable [Module.Free ℤ N] [Module.Finite ℤ N] (k : Type u) [Field k] (F : Fan N)

/-- The diagram of affine toric charts of a fan: `σ ↦ U_σ = Spec k[σ^∨ ∩ M]`, and a face `τ ≤ σ`
goes to `U_τ → U_σ`, the spectrum of the inclusion `k[σ^∨ ∩ M] → k[τ^∨ ∩ M]`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartDiagram : {σ // σ ∈ F.cones} ⥤ AlgebraicGeometry.Scheme.{u} where
  obj σ := AlgebraicGeometry.Spec (CommRingCat.of (AddMonoidAlgebra k (dualSemigroup σ.1)))
  map {τ σ} f := AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom k
      (AddSubmonoid.inclusion fun m hm v hv ↦ hm v (leOfHom f hv))))
  map_id σ := by
    have e : AddSubmonoid.inclusion (le_refl (dualSemigroup σ.1)) = AddMonoidHom.id _ := rfl
    rw [e]
    simp only [AddMonoidAlgebra.mapDomainRingHom_id, CommRingCat.ofHom_id,
      AlgebraicGeometry.Spec.map_id]
  map_comp f g := by
    rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl

/-- The toric variety `X_Σ` of a fan: the colimit of its affine charts `U_σ` along the open
immersions `U_τ → U_σ` for faces `τ ≤ σ`, i.e. the scheme glued from the `U_σ`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def toricVariety [HasColimit (F.chartDiagram k)] : AlgebraicGeometry.Scheme.{u} :=
  colimit (F.chartDiagram k)

/-- The orbit closure `D(τ) = V(τ) ⊆ X_Σ` of a cone `τ ∈ Σ`: the closure of the image of the closed
subscheme `V(χ^m : m ∈ τ^∨ ∩ M, m ∉ τ^⊥)` of the chart `U_τ`. For a ray `τ_i` it is the divisor
`D_i`, the closure of `{0} × 𝔾_m^{n-1}` in `U_{τ_i} ≅ 𝔸^1 × 𝔾_m^{n-1}`.

See more: Scholze, Perfectoid spaces, §8, Definition/Proposition 8.4 (definitional part), p. 45.
Catalogue: nt-def-torus-invariant-weil-divisor. -/
def orbitClosure [HasColimit (F.chartDiagram k)] (τ : {σ // σ ∈ F.cones}) :
    Set (F.toricVariety k) :=
  closure ((colimit.ι (F.chartDiagram k) τ).base '' PrimeSpectrum.zeroLocus
    {f | ∃ m : dualSemigroup τ.1, (∃ v ∈ τ.1, 0 < dualPairing (m : Module.Dual ℤ N) v) ∧
      f = AddMonoidAlgebra.single m 1})

/-- The T-Weil divisors on `X_Σ`: the group `⊕_i ℤ D_i`, realised as the Weil divisors (algebraic
cycles with `ℤ` coefficients) supported at generic points of the divisors `D_i = D(τ_i)`, where the
`τ_i` are the one-dimensional cones of `Σ`.

See more: Scholze, Perfectoid spaces, §8, Definition/Proposition 8.4 (definitional part), p. 45.
Catalogue: nt-def-torus-invariant-weil-divisor. -/
def torusInvariantWeilDivisors [HasColimit (F.chartDiagram k)] :
    AddSubgroup (AlgebraicGeometry.AlgebraicCycle (F.toricVariety k) ℤ) where
  carrier := {D | ∀ x, D x ≠ 0 → ∃ τ : {σ // σ ∈ F.cones},
    Module.finrank ℝ (Submodule.span ℝ (τ.1 : Set (ℝ ⊗[ℤ] N))) = 1 ∧
      closure {x} = F.orbitClosure k τ}
  zero_mem' := fun x hx ↦ by
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, ne_eq,
      not_true_eq_false] at hx
  add_mem' {D E} hD hE := fun x hx ↦ by
    by_cases h : D x = 0
    · exact hE x (by
        simpa only [ne_eq, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, h, zero_add]
          using hx)
    · exact hD x h
  neg_mem' {D} hD := fun x hx ↦ hD x (by
    simpa only [ne_eq, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, neg_eq_zero]
      using hx)

open Classical in
/-- The cycle `[V(τ)]` of the orbit closure `V(τ) = orbitClosure τ` of a cone `τ ∈ Σ`: value `1` at
the point whose closure is `V(τ)`, and `0` elsewhere. A scheme is `T0`, so at most one point has
closure `V(τ)` and the support is finite; no irreducibility is needed. Only for a ray `τ_i` is this
the T-invariant prime divisor `D_i`; for `τ = {0}` it is the fundamental cycle `[X_Σ]`, and for
`dim τ ≥ 2` an orbit-closure cycle of codimension `dim τ`.

See more: Scholze, Perfectoid spaces, §8, Definition/Proposition 8.4 (definitional part), p. 45.
Catalogue: nt-def-torus-invariant-weil-divisor. -/
noncomputable def torusInvariantDivisor [HasColimit (F.chartDiagram k)]
    (τ : {σ // σ ∈ F.cones}) : AlgebraicGeometry.AlgebraicCycle (F.toricVariety k) ℤ where
  toFun x := if closure {x} = F.orbitClosure k τ then 1 else 0
  supportWithinDomain' := by simp only [Set.subset_univ]
  supportLocallyFiniteWithinDomain' _ _ := by
    refine ⟨Set.univ, Filter.univ_mem, Set.Subsingleton.finite fun x hx y hy ↦ ?_⟩
    simp only [Set.univ_inter, Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hx hy
    exact (inseparable_iff_closure_eq.2 (hx.trans hy.symm)).eq

end Fan

end PointedCone

namespace AlgebraicGeometry

variable (k : Type u) [Field k] (N : Type u) [AddCommGroup N]

/-- The split torus `T_N = Spec k[M] ≅ 𝔾_m^n` over `k`, `M = Hom(N, ℤ)`, as a group object of
`Over (Spec k)` (from the Hopf algebra `k[M]`).

See more: Scholze, Perfectoid spaces, §8, Definition 8.1, p. 44.
Catalogue: nt-def-toric-variety. -/
noncomputable abbrev splitTorus [Module.Free ℤ N] [Module.Finite ℤ N] :
    Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k (Module.Dual ℤ N)))).asOver (Spec (CommRingCat.of k))

variable {k N} in
/-- The orbit morphism `T_N → X`, `t ↦ t · x`, of a `k`-point `x` of a scheme with a `T_N`-action.

See more: Scholze, Perfectoid spaces, §8, Definition 8.1, p. 44.
Catalogue: nt-def-toric-variety. -/
noncomputable def orbitMap [Module.Free ℤ N] [Module.Finite ℤ N]
    {X : Over (Spec (CommRingCat.of k))} [ModObj (splitTorus k N) X]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) : splitTorus k N ⟶ X :=
  (ρ_ (splitTorus k N)).inv ≫ (splitTorus k N ◁ x) ≫
    ModObj.smul (M := splitTorus k N) (X := X)

/-- A toric variety over a field `k`: a scheme `X` over `k`, separated and of finite type, with an
action of the split torus `T_N` and a point `x ∈ X(k)` with trivial stabiliser, such that the orbit
`T_N ≅ T_N x = U ⊆ X` is open and dense (the orbit morphism is an open immersion with dense range).

See more: Scholze, Perfectoid spaces, §8, Definition 8.1, p. 44.
Catalogue: nt-def-toric-variety. -/
structure ToricVariety [Module.Free ℤ N] [Module.Finite ℤ N] where
  /-- The underlying scheme over `k`. -/
  X : Over (Spec (CommRingCat.of k))
  /-- The action `T_N ×_k X → X` of the split torus on `X`. -/
  [action : ModObj (splitTorus k N) X]
  isSeparated : IsSeparated X.hom
  locallyOfFiniteType : LocallyOfFiniteType X.hom
  quasiCompact : QuasiCompact X.hom
  isNormal : ∀ x : X.left,
    IsDomain (X.left.presheaf.stalk x) ∧ IsIntegrallyClosed (X.left.presheaf.stalk x)
  /-- The base point `x ∈ X(k)`. -/
  basepoint : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X
  isOpenImmersion_orbitMap : IsOpenImmersion (orbitMap (N := N) basepoint).left
  dense_range_orbitMap : Dense (Set.range (orbitMap (N := N) basepoint).left.base)

end AlgebraicGeometry

namespace PointedCone.Fan

open AlgebraicGeometry Opposite

variable {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (k : Type u) [Field k] (F : Fan N)

/-- The coordinate bialgebras of the charts: `σ ↦ k[σ^∨ ∩ M]` (the monoid algebra of the
semigroup `σ^∨ ∩ M`, a bialgebra), and a face `τ ≤ σ` goes to the inclusion
`k[σ^∨ ∩ M] → k[τ^∨ ∩ M]`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartBialg : {σ // σ ∈ F.cones} ⥤ (CommBialgCat.{u} k)ᵒᵖ where
  obj σ := op (CommBialgCat.of k (AddMonoidAlgebra k (dualSemigroup σ.1)))
  map {τ σ} f := (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k
      (AddSubmonoid.inclusion (S := dualSemigroup σ.1) (T := dualSemigroup τ.1)
        fun m hm v hv ↦ hm v (leOfHom f hv)))).op
  map_id σ := by
    have e : AddSubmonoid.inclusion (le_refl (dualSemigroup σ.1)) = AddMonoidHom.id _ := rfl
    apply Quiver.Hom.unop_inj
    rw [e, AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Quiver.Hom.unop_op]
    rw [← CommBialgCat.ofHom_comp, ← AddMonoidAlgebra.mapDomainBialgHom_comp]
    rfl

/-- The affine toric charts `U_σ = Spec k[σ^∨ ∩ M]` as commutative monoid schemes over `k` (the
monoid structure comes from the bialgebra `k[σ^∨ ∩ M]`), with the monoid morphisms `U_τ → U_σ`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartMon : {σ // σ ∈ F.cones} ⥤ Mon (Over (Spec (CommRingCat.of k))) :=
  F.chartBialg k ⋙ bialgSpec (CommRingCat.of k)

/-- The diagram of affine toric charts `U_σ` as schemes over `Spec k`. Forgetting the structure
morphisms gives `chartDiagram` (definitionally).

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartDiagramOver : {σ // σ ∈ F.cones} ⥤ Over (Spec (CommRingCat.of k)) :=
  F.chartMon k ⋙ Mon.forget _

/-- The chart `U_σ` is a monoid scheme over `k`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable instance monObjChart (σ : {σ // σ ∈ F.cones}) :
    MonObj ((F.chartDiagramOver k).obj σ) :=
  inferInstanceAs (MonObj ((F.chartMon k).obj σ).X)

/-- The chart maps `U_τ → U_σ` are morphisms of monoid schemes.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
instance isMonHom_chartDiagramOver_map {τ σ : {σ // σ ∈ F.cones}} (f : τ ⟶ σ) :
    IsMonHom ((F.chartDiagramOver k).map f) :=
  inferInstanceAs (IsMonHom ((F.chartMon k).map f).hom)

/-- The structure morphisms `U_σ → Spec k`, as a cocone on the chart diagram.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartStructure : Cocone (F.chartDiagram k) where
  pt := Spec (CommRingCat.of k)
  ι :=
    { app σ := Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualSemigroup σ.1))))
      naturality {τ σ} f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact ((F.chartDiagramOver k).map f).w }

/-- The toric variety `X_Σ` as a scheme over `k`: the structure morphism `X_Σ → Spec k` is
glued (`colimit.desc`) from the structure morphisms of the charts `U_σ`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def toricVarietyOver [HasColimit (F.chartDiagram k)] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (colimit.desc (F.chartDiagram k) (F.chartStructure k))

/-- The inclusion `U_σ → X_Σ` of a chart, as a morphism of schemes over `k`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartι [HasColimit (F.chartDiagram k)] (σ : {σ // σ ∈ F.cones}) :
    (F.chartDiagramOver k).obj σ ⟶ F.toricVarietyOver k :=
  Over.homMk (colimit.ι (F.chartDiagram k) σ) (colimit.ι_desc _ _)

/-- The charts `U_σ → X_Σ` as a cocone over `k`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def chartCocone [HasColimit (F.chartDiagram k)] :
    Cocone (F.chartDiagramOver k) where
  pt := F.toricVarietyOver k
  ι := { app σ := F.chartι k σ
         naturality {τ σ} f := by
           ext
           simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
           exact colimit.w (F.chartDiagram k) f }

/-- `X_Σ` is also the colimit of the charts over `k`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def isColimitChartCocone [HasColimit (F.chartDiagram k)] :
    IsColimit (F.chartCocone k) :=
  isColimitOfReflects (Over.forget _) (colimit.isColimit (F.chartDiagram k))

/-- The zero cone `{0}` as a cone of the fan; its chart is `U_{0} = Spec k[M] ≅ T_N`. It lies in
every fan: it is the lineality space of any cone of the fan, and a face of it.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
def botCone : {σ // σ ∈ F.cones} :=
  ⟨⊥, by
    obtain ⟨σ, hσ⟩ := F.nonempty
    have h := IsFaceOf.lineal σ
    rw [(F.isStronglyConvexPolyhedral σ hσ).2] at h
    exact F.isFaceOf_mem σ hσ ⊥ h⟩

/-- The monoid morphism `T_N = Spec k[M] → U_σ = Spec k[σ^∨ ∩ M]`, the spectrum of the inclusion
of bialgebras `k[σ^∨ ∩ M] → k[M]`, as a morphism of monoid objects.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def torusHomBialg (σ : {σ // σ ∈ F.cones}) :
    (bialgSpec (CommRingCat.of k)).obj (op (CommBialgCat.of k (AddMonoidAlgebra k
      (Module.Dual ℤ N)))) ⟶ (F.chartMon k).obj σ :=
  (bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k
    (dualSemigroup σ.1).subtype)).op

/-- The monoid morphism `T_N → U_σ` (the open immersion of the torus into the chart).

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def torusHom (σ : {σ // σ ∈ F.cones}) :
    splitTorus k N ⟶ (F.chartDiagramOver k).obj σ :=
  (F.torusHomBialg k σ).hom

/-- `T_N → U_σ` is a morphism of monoid schemes.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
instance isMonHom_torusHom (σ : {σ // σ ∈ F.cones}) : IsMonHom (F.torusHom k σ) :=
  inferInstanceAs (IsMonHom (F.torusHomBialg k σ).hom)

/-- The action of `T_N` on a chart `U_σ`: `(t, u) ↦ t · u` through `T_N → U_σ` and the
multiplication of `U_σ`, i.e. the coaction `χ^m ↦ χ^m ⊗ χ^m` of `k[σ^∨ ∩ M]`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
@[instance_reducible]
noncomputable def chartSmul (σ : {σ // σ ∈ F.cones}) :
    ModObj (splitTorus k N) ((F.chartDiagramOver k).obj σ) :=
  letI := ModObj.regular ((F.chartDiagramOver k).obj σ)
  Mod.scalarRestriction (F.torusHom k σ) _

section Action

variable [HasColimit (F.chartDiagram k)]
  [∀ Y : Over (Spec (CommRingCat.of k)), PreservesColimit (F.chartDiagramOver k) (tensorLeft Y)]

/-- `Y ×_k X_Σ` is the colimit of the `Y ×_k U_σ` (the instance argument: base change over `k`
preserves the gluing colimit).

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def isColimitTensorLeft (Y : Over (Spec (CommRingCat.of k))) :
    IsColimit ((tensorLeft Y).mapCocone (F.chartCocone k)) :=
  isColimitOfPreserves _ (F.isColimitChartCocone k)

/-- The action morphism `T_N ×_k X_Σ → X_Σ`, glued from the actions of `T_N` on the charts (the
chart maps `U_τ → U_σ` are `T_N`-equivariant, because the maps `T_N → U_σ` are compatible with
them).

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def torusSmul : splitTorus k N ⊗ F.toricVarietyOver k ⟶ F.toricVarietyOver k :=
  (F.isColimitTensorLeft k (splitTorus k N)).desc
    { pt := F.toricVarietyOver k
      ι :=
        { app σ := (F.chartSmul k σ).smul ≫ F.chartι k σ
          naturality {τ σ} f := by
            have hcomp : F.torusHom k τ ≫ (F.chartDiagramOver k).map f = F.torusHom k σ := by
              have : F.torusHomBialg k τ ≫ (F.chartMon k).map f = F.torusHomBialg k σ := by
                simp only [torusHomBialg, chartMon, Functor.comp_map, chartBialg,
                  ← Functor.map_comp, ← op_comp, ← CommBialgCat.ofHom_comp,
                  ← AddMonoidAlgebra.mapDomainBialgHom_comp]
                rfl
              exact congrArg Mon.Hom.hom this
            have hnat : splitTorus k N ◁ (F.chartDiagramOver k).map f ≫ (F.chartSmul k σ).smul =
                (F.chartSmul k τ).smul ≫ (F.chartDiagramOver k).map f := by
              change _ ≫ F.torusHom k σ ▷ _ ≫ MonObj.mul =
                (F.torusHom k τ ▷ _ ≫ MonObj.mul) ≫ _
              rw [← hcomp, Category.assoc, IsMonHom.mul_hom, tensorHom_def, comp_whiskerRight,
                Category.assoc, whisker_exchange_assoc, Category.assoc, whisker_exchange_assoc]
            have h := (F.chartCocone k).w f
            dsimp only [chartCocone, Functor.comp_obj, curriedTensor_obj_obj,
              Functor.const_obj_obj, Functor.comp_map, curriedTensor_obj_map,
              Functor.const_obj_map] at h ⊢
            rw [Category.comp_id, reassoc_of% hnat, h] } }

/-- The action of the torus `T_N` on `X_Σ`, extending the regular action on `U_{0} = T_N`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable instance torusAction : ModObj (splitTorus k N) (F.toricVarietyOver k) where
  smul := F.torusSmul k
  one_smul := (F.isColimitTensorLeft k _).hom_ext fun σ ↦ by
    let := F.chartSmul k σ
    have hι : splitTorus k N ◁ F.chartι k σ ≫ F.torusSmul k =
        (F.chartSmul k σ).smul ≫ F.chartι k σ :=
      (F.isColimitTensorLeft k _).fac _ σ
    have h := ModObj.one_smul (M := splitTorus k N) ((F.chartDiagramOver k).obj σ)
    dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionUnitIso, Functor.comp_obj, curriedTensor_obj_obj, chartCocone,
      Functor.mapCocone_pt, Functor.mapCocone_ι_app, curriedTensor_obj_map] at h ⊢
    rw [whisker_exchange_assoc, hι, reassoc_of% h, leftUnitor_naturality]
  mul_smul := (F.isColimitTensorLeft k _).hom_ext fun σ ↦ by
    let := F.chartSmul k σ
    have hι : splitTorus k N ◁ F.chartι k σ ≫ F.torusSmul k =
        (F.chartSmul k σ).smul ≫ F.chartι k σ :=
      (F.isColimitTensorLeft k _).fac _ σ
    have h := ModObj.mul_smul (M := splitTorus k N) ((F.chartDiagramOver k).obj σ)
    dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionAssocIso, selfLeftAction_actionHomRight, Functor.comp_obj,
      curriedTensor_obj_obj, chartCocone, Functor.mapCocone_pt, Functor.mapCocone_ι_app,
      curriedTensor_obj_map] at h ⊢
    rw [whisker_exchange_assoc, hι, reassoc_of% h, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, hι, whiskerLeft_comp_assoc, hι]

end Action

open MonObj in
/-- The base point `x ∈ X_Σ(k)`: the unit section `1 : Spec k → T_N`, followed by
`T_N → U_{0}` and the chart inclusion `ι_{0} : U_{0} → X_Σ`.

See more: Scholze, Perfectoid spaces, §8, unnumbered (p. 45, before Theorem 8.3).
Catalogue: nt-con-toric-variety-associated-to-a-fan. -/
noncomputable def basepoint [HasColimit (F.chartDiagram k)] :
    𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F.toricVarietyOver k :=
  η[splitTorus k N] ≫ F.torusHom k F.botCone ≫ F.chartι k F.botCone

end PointedCone.Fan
