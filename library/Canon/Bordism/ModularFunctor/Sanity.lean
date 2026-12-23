/-
Tests of the modular functors.
-/
import Canon.Bordism.ModularFunctor
import Canon.Lemmas.Bordism.ComplexLine
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.Checks.LevelOneDimensions
import Canon.Lemmas.Checks.ModularFunctorTraces
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaValues
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Tests of the modular functors

* The example of the source: the vacua of `sl(N)` at level `K`.  At level one those of `sl(2)`
  are a modular functor on two labels, with the dimension `2 ^ g` in genus `g`, with the fusion
  rules of the group of order two, with a diffeomorphism that acts by `i` and with the integers `n`
  acting by `exp (- π i n / 4)`.
* The smallest example: the modular functor of rank one on the label set with one label, with its
  duality, the multiplication of `ℂ`, and its unitary structure, the inner product of `ℂ`,
  which is compatible with the duality.
* Values which the axioms force: the dimensions of the spaces of the empty surface, of
  disjoint unions, of glued surfaces, of the spheres with two marked points and of the torus,
  whose space has as many dimensions as there are labels; with a duality, the space of the
  orientation reversal has the same dimension.
* Properties: every morphism acts by an isomorphism, and the integers act by the powers of one
  number; an empty surface has a unit for disjoint union; the trace of a glued morphism is a sum
  over the labels; the glueing isomorphism does not depend on how the labelling is written; the
  factorization isomorphisms, the inverses of the glueing isomorphisms, are natural for glued
  morphisms and commute for two glueings; the glueing isomorphisms of a disjoint union of which one
  surface is glued, on pure tensors; the pairings of a duality represent every linear functional,
  and the summand of `μ` of a glued surface pairs with the summand of `μ̂` of its orientation
  reversal; the maps of morphisms are unitary, with the map of the inverse morphism for
  adjoint; the summands of a glueing are orthogonal, and the factorization isomorphism is
  isometric on each; every glueing has an orientation reversal, and on the functor of rank one
  glueing keeps the values of a duality and of a unitary structure; the compatibility of a unitary
  structure with a duality is the commutation of the square of the source, and on the functor of
  rank one it is one equation for each surface.
* What is not a modular functor, a duality or a unitary structure: the zero functor, a functor
  of rank one on two labels, the zero pairing, the multiplication and the inner product of `ℂ`
  with a factor `2`, or with a factor `2` for every marked point.
-/

noncomputable section

namespace BordismB.ModularFunctorSanity

open CategoryTheory MarkedSurface

open _root_.ModularFunctor (LabelSet)

open scoped Manifold ContDiff TensorProduct DirectSum ComplexConjugate

section Values

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ)

/-- **The empty marked surface has a line for space**, whatever its labelling, the empty
family, is called. -/
theorem finrank_obj_empty (l : MarkedSurface.empty.points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk MarkedSurface.empty l)) = 1 :=
  V.finrank_empty _ (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier))

/-- **Dimensions multiply under disjoint union**:
`dim V(X ⊔ Y) = dim V(X) · dim V(Y)`. -/
theorem finrank_obj_sum (X Y : Labeled Λ) :
    Module.finrank ℂ (V.obj (X.sum Y)) =
      Module.finrank ℂ (V.obj X) * Module.finrank ℂ (V.obj Y) := by
  rw [(V.unionIso X Y).finrank_eq, Module.finrank_tensorProduct]

/-- **Dimensions add up under glueing**: the dimension of the space of the glued surface is the
sum over the labels `μ` of the dimensions of the spaces of the surface with the labels
`(μ, μ̂, l)`. -/
theorem finrank_obj_glue {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk S' l)) =
      ∑ᶠ μ : Λ, Module.finrank ℂ (V.obj (Labeled.mk S (G.label l μ))) := by
  cases nonempty_fintype Λ
  rw [(V.glueIso G l).finrank_eq, Module.finrank_directSum, finsum_eq_sum_of_fintype]

/-- **The space of the sphere with two marked points is not zero exactly when the two labels
are dual to each other**, and then it is a line. -/
theorem finrank_obj_sphere_two_ne_zero_iff
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) :
    Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P r) l)) ≠ 0 ↔
      l x = LabelSet.dual (l y) := by
  by_cases hl : l x = LabelSet.dual (l y)
  · simp [(V.finrank_sphere_two P r l x y hxy h).1 hl, hl]
  · simp [(V.finrank_sphere_two P r l x y hxy h).2 hl, hl]

/-- **The order of the two marked points of the sphere does not matter**: the space is not zero
exactly when the label of the second point is the dual of the label of the first, as the
involution of the label set is one. -/
theorem finrank_obj_sphere_two_ne_zero_iff_symm
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) :
    Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P r) l)) ≠ 0 ↔
      l y = LabelSet.dual (l x) :=
  (finrank_obj_sphere_two_ne_zero_iff V P r l x y hxy h).trans
    ⟨fun h => by rw [h, LabelSet.dual_dual], fun h => by rw [h, LabelSet.dual_dual]⟩

/-- **The labelling `(μ, μ̂, l)` of a glueing is determined by its values**: the space of `S`
with any labelling which gives `μ` to the first point, `μ̂` to the second and, to each point
under a marked point `y` of the glued surface, the label of `y`, is the summand of `μ`. -/
theorem obj_mk_eq_obj_label {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) (m : S.points → Λ) (hp : m p = μ)
    (hq : m q = LabelSet.dual μ)
    (h : ∀ (y : S'.points) (x : S.points), G.collapse y = x → m x = l y) :
    V.obj (Labeled.mk S m) = V.obj (Labeled.mk S (G.label l μ)) := by
  refine congrArg (fun m => V.obj (Labeled.mk S m)) (funext fun x => ?_)
  by_cases hxp : x = p
  · rw [hxp, hp, G.label_left]
  by_cases hxq : x = q
  · rw [hxq, hq, G.label_right]
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hxp hxq
  rw [h y x hy, G.label_collapse l μ y x hy]

/-- **Every summand of the glueing of a sphere at its two marked points is a line**: the sphere
with the labels `μ` and `μ̂` at its two marked points has a space of dimension one. -/
theorem finrank_obj_label_sphere_two (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) {S' : MarkedSurface}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (y : (ClosedOrientedManifold.sphere 2).carrier))}
    (G : (markedSphere P r).Glueing x y c S') (l : S'.points → Λ) (μ : Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P r) (G.label l μ))) = 1 :=
  (V.finrank_sphere_two P r (G.label l μ) x y hxy h).1
    (by rw [G.label_left, G.label_right, LabelSet.dual_dual])

/-- **The space of the torus has as many dimensions as there are labels.**  The torus without
marked points, with the Lagrangian subgroup spanned by the first winding class, is the glueing
of the sphere at its two poles; its space is the sum over the labels `μ` of the spaces of the
sphere with the labels `μ` and `μ̂` at the poles, which are lines. -/
theorem finrank_obj_torus
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r').points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) = Nat.card Λ := by
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := SphereTorus.torusGlueing 0 ∅ r ∅ r' rfl (fun y => by simp)
    (fun y hy => absurd hy (by simp))
  have hne : SphereTorus.northPoint 0 ∅ r ≠ SphereTorus.southPoint 0 ∅ r := fun h =>
    SphereTorus.north_ne_south (congrArg Subtype.val h)
  have hall : ∀ z : (SphereTorus.markedPoleSphere 0 ∅ r).points,
      z = SphereTorus.northPoint 0 ∅ r ∨ z = SphereTorus.southPoint 0 ∅ r := fun z => by
    rcases (SphereTorus.mem_points_markedPoleSphere 0 ∅ r).1 z.2 with hz | hz
    · rcases SphereTorus.mem_poles.1 hz with hz | hz
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · exact absurd hz (Finset.notMem_empty _)
  have h1 : ∀ μ : Λ, Module.finrank ℂ
      (V.obj (Labeled.mk (SphereTorus.markedPoleSphere 0 ∅ r) (G.label l μ))) = 1 := fun μ =>
    finrank_obj_label_sphere_two V _ _ _ _ hne hall G l μ
  rw [finrank_obj_glue V G l]
  cases nonempty_fintype Λ
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun μ _ => h1 μ]
  simp [Nat.card_eq_fintype_card]

/-- **Two morphisms have a disjoint union**: the union of the morphisms `f` and `g` of labelled
marked surfaces preserves the labels, so the naturality of the isomorphisms of disjoint unions
applies to it, and on pure tensors `V(f ⊔ g)` is `V(f) ⊗ V(g)`. -/
theorem exists_sum_hom_tmul {X X' Y Y' : Labeled Λ} (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ h : X.sum Y ⟶ X'.sum Y', h.toMorphism = Morphism.sum f.toMorphism g.toMorphism ∧
      ∀ (x : V.obj X) (y : V.obj Y),
        V.map h ((V.unionIso X Y).symm (x ⊗ₜ y)) =
          (V.unionIso X' Y').symm (V.map f x ⊗ₜ V.map g y) := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
  have hl : (Morphism.sum f.toMorphism g.toMorphism).PreservesLabels (X.sum Y).label
      (X'.sum Y').label := by
    refine Morphism.preservesLabels_of_mk (φ.sum ψ) ?_ ?_
    · unfold Morphism.sum
      dsimp only
      simp only [← hφ, ← hψ]
      rfl
    · rintro ⟨a | b, hp⟩
      · exact f.preservesLabels φ hφ ⟨a, Finset.inl_mem_disjSum.1 hp⟩
      · exact g.preservesLabels ψ hψ ⟨b, Finset.inr_mem_disjSum.1 hp⟩
  let h : X.sum Y ⟶ X'.sum Y' := ⟨Morphism.sum f.toMorphism g.toMorphism, hl⟩
  refine ⟨h, rfl, fun x y => ?_⟩
  apply (V.unionIso X' Y').injective
  rw [V.unionIso_map f g h rfl, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- **Every morphism acts by an isomorphism**: the linear map which a modular functor gives to
a morphism of labelled marked surfaces is bijective, its inverse being the map of the inverse
morphism `(f⁻¹, -s)`.  So the automorphisms of a labelled marked surface act on its space. -/
theorem bijective_map {X Y : Labeled Λ} (f : X ⟶ Y) : Function.Bijective (V.map f) := by
  let g : Y ⟶ X := ⟨f.toMorphism.inv, Morphism.preservesLabels_inv f.preservesLabels⟩
  have hfg : f ≫ g = 𝟙 X := Labeled.Hom.ext (Morphism.inv_comp f.toMorphism)
  have hgf : g ≫ f = 𝟙 Y := Labeled.Hom.ext (Morphism.comp_inv f.toMorphism)
  refine Function.bijective_iff_has_inverse.2 ⟨V.map g, fun x => ?_, fun y => ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← V.map_comp, hfg, V.map_id, ConcreteCategory.id_apply]
  · rw [← ConcreteCategory.comp_apply, ← V.map_comp, hgf, V.map_id, ConcreteCategory.id_apply]

/-- **Isomorphic labelled marked surfaces have spaces of the same dimension.** -/
theorem finrank_obj_eq_of_hom {X Y : Labeled Λ} (f : X ⟶ Y) :
    Module.finrank ℂ (V.obj X) = Module.finrank ℂ (V.obj Y) :=
  (LinearEquiv.ofBijective (V.map f).hom.hom (bijective_map V f)).finrank_eq

/-- **The glueing isomorphism does not depend on how the labelling is written**: for two
labellings `l`, `l₂` of the glued surface which agree point by point, the glueing isomorphisms
agree through the maps of the morphisms which are the identity. -/
theorem glueIso_map_of_toMorphism_eq_id {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l l₂ : S'.points → Λ)
    (f' : Labeled.mk S' l ⟶ Labeled.mk S' l₂) (hf' : f'.toMorphism = Morphism.id S')
    (ι : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G.label l₂ μ))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S)
    (x : V.obj (Labeled.mk S' l)) (μ : Λ) :
    V.glueIso G l₂ (V.map f' x) μ = V.map (ι μ) (V.glueIso G l x μ) :=
  V.glueIso_map G G l l₂ f' ι (fun μ => by rw [hι μ, hf']; exact G.isGluedMorphism_id) x μ

/-- **The factorization isomorphism is natural**: a morphism `f'` of the glued surfaces which
is glued from the morphisms `f μ` carries the vector of `V(S', l)` whose one summand is `z`, at
the label `μ`, to the vector of `V(T', l₂)` whose one summand is the image of `z` by the map of
`f μ`, at the label `μ`. -/
theorem map_glueIso_symm_of [DecidableEq Λ] {S S' T T' : MarkedSurface} {p q : S.points}
    {p₂ q₂ : T.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (l : S'.points → Λ)
    (l₂ : T'.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ))
    (hf : ∀ μ, G.IsGluedMorphism G₂ (f μ).toMorphism f'.toMorphism) (μ : Λ)
    (z : V.obj (Labeled.mk S (G.label l μ))) :
    V.map f' ((V.glueIso G l).symm
        (DirectSum.of (fun μ => V.obj (Labeled.mk S (G.label l μ))) μ z)) =
      (V.glueIso G₂ l₂).symm
        (DirectSum.of (fun μ => V.obj (Labeled.mk T (G₂.label l₂ μ))) μ (V.map (f μ) z)) := by
  rw [LinearEquiv.eq_symm_apply]
  refine DirectSum.ext_component (R := ℂ) ?_
  intro ν
  change V.glueIso G₂ l₂ (V.map f' ((V.glueIso G l).symm
    (DirectSum.of (fun μ => V.obj (Labeled.mk S (G.label l μ))) μ z))) ν =
    DirectSum.of (fun μ => V.obj (Labeled.mk T (G₂.label l₂ μ))) μ (V.map (f μ) z) ν
  rw [V.glueIso_map G G₂ l l₂ f' f hf _ ν, LinearEquiv.apply_symm_apply]
  by_cases h : ν = μ
  · subst h
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h]
    exact map_zero (ConcreteCategory.hom (V.map (f ν)))

/-- **An empty surface has a unit**: its line holds a vector `u` with which the disjoint union with
the empty surface, on either side of any surface `X`, changes nothing: the morphisms which forget
the empty surface carry the vectors given by `x ⊗ u` and by `u ⊗ x` to `x`. -/
theorem exists_unit (R : Labeled Λ) [IsEmpty R.toMarkedSurface.surface.carrier] :
    ∃ u : V.obj R,
      (∀ (X : Labeled Λ) (r : X.sum R ⟶ X)
        (φ : Morphism.MarkedDiffeo (X.sum R).toMarkedSurface X.toMarkedSurface),
        r.toMorphism = ⟨Quot.mk _ φ, 0⟩ → (∀ a, φ.1 (Sum.inl a) = a) →
          ∀ x : V.obj X, V.map r ((V.unionIso X R).symm (x ⊗ₜ u)) = x) ∧
      ∀ (X : Labeled Λ) (r : R.sum X ⟶ X)
        (φ : Morphism.MarkedDiffeo (R.sum X).toMarkedSurface X.toMarkedSurface),
        r.toMorphism = ⟨Quot.mk _ φ, 0⟩ → (∀ a, φ.1 (Sum.inr a) = a) →
          ∀ x : V.obj X, V.map r ((V.unionIso R X).symm (u ⊗ₜ x)) = x :=
  let ⟨u, _, hu⟩ := FarTopology.ConformalBlocks.Comparison.exists_unit V R
  ⟨u, hu⟩

/-- **The integers of the morphisms act by the powers of one number**, the same for all surfaces. -/
theorem exists_map_eq_zpow_smul :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (X : Labeled Λ) (f : X ⟶ X) (n : ℤ),
      f.toMorphism = ⟨(Morphism.id X.toMarkedSurface).isotopyClass, n⟩ →
        ∀ x : V.obj X, V.map f x = a ^ n • x :=
  let ⟨a, ha, h⟩ := V.exists_map_weightHom_eq_zpow_smul
  ⟨a, ha, fun X _ n hf x => (congrArg (fun f => V.map f x) (Labeled.Hom.ext hf)).trans (h X n x)⟩

/-- **The trace of a glued morphism** of a glued surface to itself is the sum, over the labels `μ`,
of the traces of the morphisms of the surface with the labels `(μ, μ̂, l)`. -/
theorem trace_map_glue {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk S' l)
    (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G.label l μ))
    (hf : ∀ μ, G.IsGluedMorphism G (f μ).toMorphism f'.toMorphism) :
    LinearMap.trace ℂ _ (V.map f').hom.hom = ∑ᶠ μ, LinearMap.trace ℂ _ (V.map (f μ)).hom.hom :=
  V.trace_map_of_isGluedMorphism G l f' f hf

/-- **The glueing isomorphism of a disjoint union on pure tensors**, the glued surface first:
the summand of `μ` of the vector of `V(S' ⊔ T)` given by `y ⊗ t` is the vector of
`V((S, μ, μ̂, l) ⊔ T)` given by the tensor of the summand of `μ` of `y` with `t`. -/
theorem glueIso_unionIso_symm_tmul_left {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ μ, Labeled.mk (S.union T) (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label μ) ⟶
      (Labeled.mk S (G.label l μ)).sum (Labeled.mk T m))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (S.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (y : V.obj (Labeled.mk S' l)) (t : V.obj (Labeled.mk T m)) (μ : Λ) :
    V.map (ι μ)
        (V.glueIso G' _ ((V.unionIso (Labeled.mk S' l) (Labeled.mk T m)).symm (y ⊗ₜ t)) μ) =
      (V.unionIso (Labeled.mk S (G.label l μ)) (Labeled.mk T m)).symm
        (V.glueIso G l y μ ⊗ₜ t) := by
  have h := V.glueIso_sum_left G G' l m ι hι hG
    ((V.unionIso (Labeled.mk S' l) (Labeled.mk T m)).symm (y ⊗ₜ t)) μ
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] at h
  rw [LinearEquiv.eq_symm_apply]
  exact h

/-- **The glueing isomorphism of a disjoint union on pure tensors**, the glued surface second:
the summand of `μ` of the vector of `V(T ⊔ S')` given by `t ⊗ y` is the vector of
`V(T ⊔ (S, μ, μ̂, l))` given by the tensor of `t` with the summand of `μ` of `y`. -/
theorem glueIso_unionIso_symm_tmul_right {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ μ, Labeled.mk (T.union S) (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label μ) ⟶
      (Labeled.mk T m).sum (Labeled.mk S (G.label l μ)))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (T.union S))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (t : V.obj (Labeled.mk T m)) (y : V.obj (Labeled.mk S' l)) (μ : Λ) :
    V.map (ι μ)
        (V.glueIso G' _ ((V.unionIso (Labeled.mk T m) (Labeled.mk S' l)).symm (t ⊗ₜ y)) μ) =
      (V.unionIso (Labeled.mk T m) (Labeled.mk S (G.label l μ))).symm
        (t ⊗ₜ V.glueIso G l y μ) := by
  have h := V.glueIso_sum_right G G' l m ι hι hG
    ((V.unionIso (Labeled.mk T m) (Labeled.mk S' l)).symm (t ⊗ₜ y)) μ
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] at h
  rw [LinearEquiv.eq_symm_apply]
  exact h

/-- **The factorization isomorphisms of two glueings commute**: when `S` is glued at `(p, q)`
and at `(a, b)` in either order, with the same twice glued surface, a vector `z` of the space
of `S` with the labels `μ`, `μ̂` at `p`, `q` and `ν`, `ν̂` at `a`, `b` gives the same vector
of the space of the twice glued surface by the two orders. -/
theorem glueIso_symm_of_comm [DecidableEq Λ] {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points}
    {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
    (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
    (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (l : S₁₂.points → Λ)
    (ι : ∀ μ ν, Labeled.mk S (G₁.label (G₁₂.label l ν) μ) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l μ) ν))
    (hι : ∀ μ ν, (ι μ ν).toMorphism = Morphism.id S)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (μ ν : Λ) (z : V.obj (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) :
    (V.glueIso G₁₂ l).symm
        (DirectSum.of (fun ν => V.obj (Labeled.mk S₁ (G₁₂.label l ν))) ν
          ((V.glueIso G₁ (G₁₂.label l ν)).symm
            (DirectSum.of (fun μ => V.obj (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) μ z))) =
      (V.glueIso G₂₁ l).symm
        (DirectSum.of (fun μ => V.obj (Labeled.mk S₂ (G₂₁.label l μ))) μ
          ((V.glueIso G₂ (G₂₁.label l μ)).symm
            (DirectSum.of (fun ν => V.obj (Labeled.mk S (G₂.label (G₂₁.label l μ) ν))) ν
              (V.map (ι μ ν) z)))) := by
  rw [LinearEquiv.eq_symm_apply]
  refine DirectSum.ext_component (R := ℂ) ?_
  intro μ'
  apply (V.glueIso G₂ (G₂₁.label l μ')).injective
  refine DirectSum.ext_component (R := ℂ) ?_
  intro ν'
  change V.glueIso G₂ (G₂₁.label l μ') (V.glueIso G₂₁ l ((V.glueIso G₁₂ l).symm
      (DirectSum.of (fun ν => V.obj (Labeled.mk S₁ (G₁₂.label l ν))) ν
        ((V.glueIso G₁ (G₁₂.label l ν)).symm
          (DirectSum.of (fun μ => V.obj (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) μ z))))
      μ') ν' =
    V.glueIso G₂ (G₂₁.label l μ')
      (DirectSum.of (fun μ => V.obj (Labeled.mk S₂ (G₂₁.label l μ))) μ
        ((V.glueIso G₂ (G₂₁.label l μ)).symm
          (DirectSum.of (fun ν => V.obj (Labeled.mk S (G₂.label (G₂₁.label l μ) ν))) ν
            (V.map (ι μ ν) z))) μ') ν'
  rw [← V.glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG _ μ' ν', LinearEquiv.apply_symm_apply]
  by_cases hμ : μ' = μ
  · subst hμ
    rw [DirectSum.of_eq_same, LinearEquiv.apply_symm_apply]
    by_cases hν : ν' = ν
    · subst hν
      rw [DirectSum.of_eq_same, LinearEquiv.apply_symm_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hν, DirectSum.of_eq_of_ne _ _ _ hν, map_zero,
        DirectSum.zero_apply]
      exact map_zero (ConcreteCategory.hom (V.map (ι _ _)))
  · rw [DirectSum.of_eq_of_ne _ _ _ hμ, map_zero, DirectSum.zero_apply]
    by_cases hν : ν' = ν
    · subst hν
      rw [DirectSum.of_eq_same, LinearEquiv.apply_symm_apply, DirectSum.of_eq_of_ne _ _ _ hμ]
      exact map_zero (ConcreteCategory.hom (V.map (ι _ _)))
    · rw [DirectSum.of_eq_of_ne _ _ _ hν, map_zero, DirectSum.zero_apply]
      exact map_zero (ConcreteCategory.hom (V.map (ι _ _)))

end Values

section Example

/-- The label set with one label. -/
@[reducible] def unitLabelSet : LabelSet Unit := ⟨id, fun _ => rfl, (), rfl⟩

attribute [local instance] unitLabelSet

/-- **The modular functor of rank one** on the label set with one label: every labelled marked
surface goes to the line `ℂ` and every morphism to the identity; the isomorphisms of disjoint
unions are `ℂ ≅ ℂ ⊗ ℂ`, and the glueing isomorphisms are `ℂ ≅ ⨁_μ ℂ`, a sum with one term. -/
def rankOne : ModularFunctor Unit where
  toFunctor := (Functor.const (Labeled Unit)).obj (FGModuleCat.of ℂ ℂ)
  unionIso _ _ := (TensorProduct.lid ℂ ℂ).symm
  unionIso_map _ _ _ _ _ := by
    change (TensorProduct.lid ℂ ℂ).symm _ =
      TensorProduct.map LinearMap.id LinearMap.id ((TensorProduct.lid ℂ ℂ).symm _)
    rw [TensorProduct.map_id]
    rfl
  unionIso_assoc _ _ _ x := by
    change TensorProduct.assoc ℂ ℂ ℂ ℂ (TensorProduct.map (TensorProduct.lid ℂ ℂ).symm.toLinearMap
      LinearMap.id ((TensorProduct.lid ℂ ℂ).symm x)) = TensorProduct.map LinearMap.id
        (TensorProduct.lid ℂ ℂ).symm.toLinearMap ((TensorProduct.lid ℂ ℂ).symm x)
    simp
  glueIso _ _ := (DirectSum.lid ℂ ℂ Unit).symm
  glueIso_map _ _ _ _ _ _ _ _ _ := rfl
  glueIso_glueingMap _ _ _ _ _ _ _ _ _ _ := rfl
  glueIso_sum_left _ _ _ _ _ _ _ x μ := by
    change (TensorProduct.lid ℂ ℂ).symm ((DirectSum.lid ℂ ℂ Unit).symm x μ) =
      TensorProduct.map (DirectSum.component ℂ Unit (fun _ => ℂ) μ ∘ₗ
        (DirectSum.lid ℂ ℂ Unit).symm.toLinearMap) LinearMap.id ((TensorProduct.lid ℂ ℂ).symm x)
    simp
  glueIso_sum_right _ _ _ _ _ _ _ x μ := by
    change (TensorProduct.lid ℂ ℂ).symm ((DirectSum.lid ℂ ℂ Unit).symm x μ) =
      TensorProduct.map LinearMap.id (DirectSum.component ℂ Unit (fun _ => ℂ) μ ∘ₗ
        (DirectSum.lid ℂ ℂ Unit).symm.toLinearMap) ((TensorProduct.lid ℂ ℂ).symm x)
    simp
  glueIso_comm _ _ _ _ _ _ _ _ _ _ _ _ x μ ν := by
    change (DirectSum.lid ℂ ℂ Unit).symm ((DirectSum.lid ℂ ℂ Unit).symm x ν) μ =
      (DirectSum.lid ℂ ℂ Unit).symm ((DirectSum.lid ℂ ℂ Unit).symm x μ) ν
    simp
  finrank_empty _ _ := Module.finrank_self ℂ
  finrank_sphere_one _ _ _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => (h rfl).elim⟩
  finrank_sphere_two _ _ _ _ _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => (h rfl).elim⟩

/-- **The spaces of the modular functor of rank one are lines.** -/
theorem finrank_rankOne_obj (X : Labeled Unit) : Module.finrank ℂ (rankOne.obj X) = 1 :=
  Module.finrank_self ℂ

/-- **In the modular functor of rank one every morphism acts as the identity.** -/
theorem rankOne_map_apply {X Y : Labeled Unit} (f : X ⟶ Y) (x : ℂ) :
    (rankOne.map f : ℂ → ℂ) x = x :=
  rfl

/-- **In the modular functor of rank one the isomorphisms of disjoint unions multiply**: the
vector of `V(X ⊔ Y)` given by `x ⊗ y` is the product `x y`. -/
theorem rankOne_unionIso_symm_tmul (X Y : Labeled Unit) (x y : ℂ) :
    ((rankOne.unionIso X Y).symm : ℂ ⊗[ℂ] ℂ → ℂ) (x ⊗ₜ[ℂ] y) = x * y := by
  change TensorProduct.lid ℂ ℂ (x ⊗ₜ[ℂ] y) = x * y
  simp

/-- **In the modular functor of rank one the glueing isomorphism has one component**, the
identity. -/
theorem rankOne_glueIso_apply {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Unit) (x : ℂ) (μ : Unit) :
    (rankOne.glueIso G l x μ : ℂ) = x :=
  (DirectSum.lid_apply (R := ℂ) _).symm.trans ((DirectSum.lid ℂ ℂ Unit).apply_symm_apply x)

/-- **A modular functor exists on the label set with one label**, with all its spaces of
dimension one. -/
theorem exists_rank_one :
    ∃ V : ModularFunctor Unit, ∀ X : Labeled Unit, Module.finrank ℂ (V.obj X) = 1 :=
  ⟨rankOne, finrank_rankOne_obj⟩

/-- **On one label the space of the torus is a line**, for every modular functor. -/
theorem finrank_obj_torus_unit (V : ModularFunctor Unit)
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r').points → Unit) :
    Module.finrank ℂ (V.obj (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) = 1 := by
  rw [finrank_obj_torus V r' l]
  simp

end Example

section Vacua

open FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.VacuaValues (levelOneBox)

/-- **The example of the source: the vacua of `sl(N)` at level `K`.**  They are a modular functor
on the dominant weights of level at most `K`, of which there are `(N - 1 + K).choose K`. -/
theorem exists_vacua {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    Nonempty (ModularFunctor (LevelLabel hN K)) ∧
      Nat.card (LevelLabel hN K) = (N - 1 + K).choose K :=
  ⟨let ⟨V, _, _⟩ := exists_isVacuaIdentification_level hN K; ⟨V⟩, VacuaClass.natCard_levelLabel⟩

/-- The modular functor of the vacua of `sl(2)` at level one. -/
def levelOne : ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1) :=
  (exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 1).choose

/-- The sections which the spaces of `levelOne` are identified with are those of the vacua. -/
theorem isVacuaModularFunctor_levelOne : IsVacuaModularFunctor levelOne :=
  (exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 1).choose_spec

/-- **Two labels**: beside the label `0` there is the label of the vector representation, which is
its own dual. -/
theorem levelOne_labels :
    levelOneBox ≠ LabelSet.one ∧ LabelSet.dual levelOneBox = levelOneBox ∧
      ∀ μ : LevelLabel (le_rfl : 2 ≤ 2) 1, μ = LabelSet.one ∨ μ = levelOneBox := by
  have hne : levelOneBox ≠ LabelSet.one := fun h =>
    one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  refine ⟨hne, rfl, fun μ => ?_⟩
  have hc : Nat.card (LevelLabel (le_rfl : 2 ≤ 2) 1) = 2 :=
    VacuaClass.natCard_levelLabel.trans (by decide)
  obtain ⟨b, -, hb⟩ := (Nat.card_eq_two_iff' LabelSet.one).1 hc
  by_cases h : μ = LabelSet.one
  · exact Or.inl h
  · exact Or.inr ((hb μ h).trans (hb _ hne).symm)

/-- **The spaces of the connected surfaces**: for genus `g` the dimension is `2 ^ g` when the label
that is not `0` stands at an even number of marked points, and zero otherwise.  In genus zero, with
three marked points, these are the fusion rules of the group of order two. -/
theorem finrank_levelOne {X : MarkedSurface} {g : ℕ}
    (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (l : X.points → LevelLabel (le_rfl : 2 ≤ 2) 1) :
    Module.finrank ℂ (levelOne.obj (Labeled.mk X l)) =
      if Even (Nat.card {x // l x = levelOneBox}) then 2 ^ g else 0 :=
  Checks.TwoLabels.finrank_obj_levelOne isVacuaModularFunctor_levelOne hX l

/-- **The integers of the morphisms act**: on every surface the identity with the integer `n`
multiplies by `exp (- π i n / 4)`. -/
theorem levelOne_map_weight (X : Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1)) (f : X ⟶ X) (n : ℤ)
    (hf : f.toMorphism = ⟨(Morphism.id X.toMarkedSurface).isotopyClass, n⟩) (x : levelOne.obj X) :
    levelOne.map f x = Complex.exp (-(Real.pi * Complex.I * n) / 4) • x := by
  let R : Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1) :=
    Labeled.mk MarkedSurface.empty fun p => absurd p.2 (Finset.notMem_empty _)
  have : IsEmpty R.toMarkedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨u, -, hu⟩ := Comparison.exists_unit levelOne R
  obtain rfl : f = Comparison.weightHom X n := Labeled.Hom.ext hf
  refine Comparison.map_weightHom_of_map_unit levelOne hu hu (Comparison.weightHom R n) ?_ X x
  rw [VacuaClass.map_eq_smul_of_empty isVacuaModularFunctor_levelOne R _ u]
  congr 2
  push_cast
  ring_nf
  rfl

/-- **A modular functor need not forget the integers of the morphisms**: for some modular functor
the identity with the integer `1` fixes no vector but zero, on any surface. -/
theorem exists_weight_acts :
    ∃ (Λ : Type) (_ : LabelSet Λ) (_ : Finite Λ) (V : ModularFunctor Λ),
      ∀ (X : Labeled Λ) (f : X ⟶ X),
        f.toMorphism = ⟨(Morphism.id X.toMarkedSurface).isotopyClass, 1⟩ →
          ∀ x : V.obj X, V.map f x = x → x = 0 := by
  refine ⟨_, _, inferInstance, levelOne, fun X f hf x hx => ?_⟩
  rw [levelOne_map_weight X f 1 hf x] at hx
  by_contra h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
    (smul_left_injective ℂ h0 (hx.trans (one_smul ℂ x).symm))
  have h1 : (8 * n + 1 : ℂ) * (Real.pi * Complex.I) = 0 := by
    push_cast at hn
    linear_combination -4 * hn
  have h2 : (8 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 8 * n + 1 ≠ 0)
  exact mul_ne_zero h2 (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) h1

/-- **The diffeomorphisms act**: on the line of the sphere with two marked points whose label is
not `0`, a full turn at one of the points, with the integer `0`, multiplies by `i`. -/
theorem levelOne_map_pointTurn (x : levelOne.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) :
    Module.finrank ℂ (levelOne.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) = 1 ∧
      levelOne.map (pointTurnHom (fun _ : Fin 2 => levelOneBox) 0 1 0) x = Complex.I • x :=
  ⟨VacuaValues.finrank_obj_standard_pair levelOne,
    VacuaValues.map_pointTurnHom_levelOne isVacuaModularFunctor_levelOne x⟩

end Vacua

section NonExamples

/-- **The zero functor is not a modular functor**: no modular functor has all its spaces of
dimension zero, as the space of the empty surface is a line. -/
theorem not_exists_finrank_eq_zero (Λ : Type) [LabelSet Λ] [Finite Λ] :
    ¬ ∃ V : ModularFunctor Λ, ∀ X : Labeled Λ, Module.finrank ℂ (V.obj X) = 0 := by
  rintro ⟨V, h⟩
  have h1 := finrank_obj_empty V fun p => absurd p.2 (Finset.notMem_empty _)
  rw [h] at h1
  exact zero_ne_one h1

/-- A label set with two labels: the label `false` is the distinguished label `0`, and each
label is its own dual. -/
@[reducible] def boolLabelSet : LabelSet Bool := ⟨id, fun _ => rfl, false, rfl⟩

attribute [local instance] boolLabelSet

/-- **On two labels the space of the torus is a plane.** -/
theorem finrank_obj_torus_bool (V : ModularFunctor Bool)
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r').points → Bool) :
    Module.finrank ℂ (V.obj (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) = 2 := by
  rw [finrank_obj_torus V r' l]
  simp

/-- **No modular functor on two labels has all its spaces of dimension one**: the space of
the torus is a plane.  So the constant functor with value a line, a modular functor on one
label, is not one on two labels. -/
theorem not_exists_rank_one_bool :
    ¬ ∃ V : ModularFunctor Bool, ∀ X : Labeled Bool, Module.finrank ℂ (V.obj X) = 1 := by
  rintro ⟨V, h⟩
  have h2 := finrank_obj_torus_bool V (fun _ => planeRay 0)
    fun p => absurd p.2 (Finset.notMem_empty _)
  rw [h] at h2
  exact absurd h2 (by norm_num)

/-- **The sphere with one marked point labelled by the non-trivial label has the zero
space.** -/
theorem finrank_obj_sphere_one_true (V : ModularFunctor Bool)
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (x : P) (hx : ∀ z : P, z = x) :
    Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P r) fun _ => true)) = 0 :=
  (V.finrank_sphere_one P r (fun _ => true) x hx).2 (by decide)

end NonExamples

section Duality

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V : ModularFunctor Λ}

/-- **Orientation reversal keeps the dimension**: with a duality, the space of the orientation
reversal `(−Σ, λ̂)` has the dimension of the space of `(Σ, λ)`, being its dual. -/
theorem finrank_obj_reverse (D : V.Duality) (X : Labeled Λ) :
    Module.finrank ℂ (V.obj X.reverse) = Module.finrank ℂ (V.obj X) :=
  haveI := D.isPerfPair X
  (Module.finrank_of_isPerfPair (D.pairing X)).symm

/-- **The pairing is not degenerate on the left**: a vector of `V(Σ, λ)` which pairs to zero
with all of `V(−Σ, λ̂)` is zero. -/
theorem eq_zero_of_pairing_left (D : V.Duality) (X : Labeled Λ) (x : V.obj X)
    (h : ∀ y : V.obj X.reverse, D.pairing X x y = 0) : x = 0 :=
  (map_eq_zero_iff _ (D.isPerfPair X).bijective_left.injective).1 (LinearMap.ext h)

/-- **The pairing is not degenerate on the right**: a vector of `V(−Σ, λ̂)` which pairs to
zero with all of `V(Σ, λ)` is zero. -/
theorem eq_zero_of_pairing_right (D : V.Duality) (X : Labeled Λ) (y : V.obj X.reverse)
    (h : ∀ x : V.obj X, D.pairing X x y = 0) : y = 0 :=
  (map_eq_zero_iff _ (D.isPerfPair X).bijective_right.injective).1 (LinearMap.ext h)

/-- **The pairing identifies `V(Σ, λ)` with the dual of `V(−Σ, λ̂)`**: every linear functional
on `V(−Σ, λ̂)` is `⟨x, ·⟩` for exactly one vector `x` of `V(Σ, λ)`. -/
theorem existsUnique_pairing_left (D : V.Duality) (X : Labeled Λ)
    (f : Module.Dual ℂ (V.obj X.reverse)) :
    ∃! x : V.obj X, ∀ y : V.obj X.reverse, D.pairing X x y = f y := by
  obtain ⟨x, hx⟩ := (D.isPerfPair X).bijective_left.surjective f
  exact ⟨x, fun y => congrArg (fun g : Module.Dual ℂ (V.obj X.reverse) => g y) hx, fun x' hx' =>
    (D.isPerfPair X).bijective_left.injective (hx ▸ LinearMap.ext hx')⟩

/-- **The pairing identifies `V(−Σ, λ̂)` with the dual of `V(Σ, λ)`**: every linear functional
on `V(Σ, λ)` is `⟨·, y⟩` for exactly one vector `y` of `V(−Σ, λ̂)`. -/
theorem existsUnique_pairing_right (D : V.Duality) (X : Labeled Λ) (f : Module.Dual ℂ (V.obj X)) :
    ∃! y : V.obj X.reverse, ∀ x : V.obj X, D.pairing X x y = f x := by
  obtain ⟨y, hy⟩ := (D.isPerfPair X).bijective_right.surjective f
  exact ⟨y, fun x => congrArg (fun g : Module.Dual ℂ (V.obj X) => g x) hy, fun y' hy' =>
    (D.isPerfPair X).bijective_right.injective (hy ▸ LinearMap.ext hy')⟩

/-- **The two induced isomorphisms are adjoint**: the map `V(−Σ, λ̂) → V(Σ, λ)*` which the
pairing of the orientation reversal induces is the transpose of the map
`V(Σ, λ) → V(−Σ, λ̂)*` which the pairing of `(Σ, λ)` induces, evaluated on `V(−Σ, λ̂)`. -/
theorem pairing_reverse_eq_dualMap (D : V.Duality) (X : Labeled Λ) (y : V.obj X.reverse) :
    D.pairing X.reverse y ∘ₗ (V.map X.reverseReverse).hom.hom =
      (D.pairing X).dualMap (Module.Dual.eval ℂ (V.obj X.reverse) y) :=
  LinearMap.ext fun x => D.pairing_reverse X x y

omit [Finite Λ] in
/-- **Every morphism has an orientation reversal**: for a morphism `f` of labelled marked
surfaces, `-f` carries the dual labels of the reversed surfaces to one another, so the
naturality of the pairings applies to every morphism. -/
theorem exists_reverse_hom {X Y : Labeled Λ} (f : X ⟶ Y) :
    ∃ f' : X.reverse ⟶ Y.reverse, f'.toMorphism = f.toMorphism.reverse := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  refine ⟨⟨f.toMorphism.reverse, ?_⟩, rfl⟩
  refine Morphism.preservesLabels_of_mk φ.reverse ?_ fun p =>
    congrArg LabelSet.dual (f.preservesLabels φ hφ ⟨p.1, p.2⟩)
  unfold Morphism.reverse
  dsimp only
  rw [← hφ]
  rfl

/-- **The map of `-f` is the inverse of the transpose of the map of `f`**: it is the only map
under which the pairings with `V(f) x` go to the pairings with `x`. -/
theorem map_reverse_hom_unique (D : V.Duality) {X Y : Labeled Λ} (f : X ⟶ Y)
    (f' : X.reverse ⟶ Y.reverse) (hf : f'.toMorphism = f.toMorphism.reverse)
    (y : V.obj X.reverse) (z : V.obj Y.reverse)
    (hz : ∀ x : V.obj X, D.pairing Y (V.map f x) z = D.pairing X x y) : z = V.map f' y := by
  refine (D.isPerfPair Y).bijective_right.injective (LinearMap.ext fun u => ?_)
  obtain ⟨x, rfl⟩ := (bijective_map V f).surjective u
  exact (hz x).trans (D.pairing_map f f' hf x y).symm

/-- **Reversing the orientation twice gives the pairing back**: through the identifications
of `−(−Σ)` with `Σ`, the pairing of `−(−Σ)` is the pairing of `Σ`. -/
theorem pairing_reverse_reverse (D : V.Duality) (X : Labeled Λ) (x : V.obj X)
    (y : V.obj X.reverse) :
    D.pairing X.reverse.reverse (V.map X.reverseReverse x) (V.map X.reverse.reverseReverse y) =
      D.pairing X x y := by
  rw [D.pairing_reverse X.reverse y (V.map X.reverseReverse x), D.pairing_reverse X x y]

/-- **Every glueing has an orientation reversal**: the same collapse exhibits `−S'` as the glueing
of `−S` at the same two points, so the compatibility of a duality with glueings says something on
every glueing. -/
theorem exists_opposite_glueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') :
    ∃ G' : S.opposite.Glueing (S.reversePoint p) (S.reversePoint q) c S'.opposite,
      ∀ y, G'.collapse y = G.collapse y := by
  obtain ⟨hpq, A, hA, ho, hr⟩ := G.isGlueingMap
  exact ⟨{
    isGlueingMap := ⟨hpq, A, hA,
      (Orientation.map_neg A (S.surface.orientation.toFun p)).trans (congrArg Neg.neg ho), hr⟩
    seam := G.seam
    collapse := G.collapse
    injective_seam := G.injective_seam
    collapse_seam := G.collapse_seam
    bijOn_collapse := G.bijOn_collapse
    contMDiffOn_collapse := G.contMDiffOn_collapse
    preservesAt_collapse := fun y hy =>
      Manifold.Orientation.preservesAt_neg_neg_iff.2 (G.preservesAt_collapse y hy)
    exists_polar := G.exists_polar
    continuous_pinch := G.continuous_pinch
    mem_points_iff := G.mem_points_iff
    ray_eq := G.ray_eq
    lagrangian_eq := G.lagrangian_eq }, fun _ => rfl⟩

/-- **Summands of different labels of a glueing pair to zero**: when for every label `μ` the
component of `x` at `μ` or the component of `y` at `μ̂` vanishes, the vectors `x` and `y` of
the spaces of the glued surface and of its orientation reversal pair to zero. -/
theorem pairing_glue_eq_zero (D : V.Duality) {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint p : S.opposite.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint q : S.opposite.surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : S.opposite.Glueing (S.reversePoint p) (S.reversePoint q) c' S'.opposite)
    (l : S'.points → Λ)
    (ι : ∀ μ, Labeled.mk S.opposite (G'.label (Labeled.mk S' l).reverse.label (LabelSet.dual μ)) ⟶
      (Labeled.mk S (G.label l μ)).reverse)
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S.opposite)
    (hG : ∀ y, G'.collapse y = G.collapse y)
    (x : V.obj (Labeled.mk S' l)) (y : V.obj (Labeled.mk S' l).reverse)
    (h : ∀ μ, V.glueIso G l x μ = 0 ∨ V.glueIso G' _ y (LabelSet.dual μ) = 0) :
    D.pairing (Labeled.mk S' l) x y = 0 := by
  rw [D.pairing_glue G G' l ι hι hG x y]
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  rcases h μ with h | h
  · rw [h, map_zero, LinearMap.zero_apply]
  · rw [h]
    exact (congrArg (D.pairing _ _) (map_zero (V.map (ι μ)).hom.hom)).trans (map_zero _)

/-- **The summand of `μ` pairs with the summand of `μ̂`** by the pairing of the surface with
the labels `(μ, μ̂, l)`: for `z` in the space of `S` with these labels and `w` in the space of
the orientation reversal of `S` with the label `μ̂` at the first point of the glueing, the
vectors of the spaces of the glued surface and of its orientation reversal with the one summand
`z` at `μ` and the one summand `w` at `μ̂` pair to the pairing of `z` with `w`. -/
theorem pairing_glueIso_symm_of [DecidableEq Λ] (D : V.Duality) {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint p : S.opposite.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.reversePoint q : S.opposite.surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : S.opposite.Glueing (S.reversePoint p) (S.reversePoint q) c' S'.opposite)
    (l : S'.points → Λ)
    (ι : ∀ μ, Labeled.mk S.opposite (G'.label (Labeled.mk S' l).reverse.label (LabelSet.dual μ)) ⟶
      (Labeled.mk S (G.label l μ)).reverse)
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S.opposite)
    (hG : ∀ y, G'.collapse y = G.collapse y) (μ : Λ)
    (z : V.obj (Labeled.mk S (G.label l μ)))
    (w : V.obj (Labeled.mk S.opposite
      (G'.label (Labeled.mk S' l).reverse.label (LabelSet.dual μ)))) :
    D.pairing (Labeled.mk S' l)
        ((V.glueIso G l).symm (DirectSum.of (fun μ => V.obj (Labeled.mk S (G.label l μ))) μ z))
        ((V.glueIso G' (Labeled.mk S' l).reverse.label).symm
          (DirectSum.of (fun ν => V.obj (Labeled.mk S.opposite
            (G'.label (Labeled.mk S' l).reverse.label ν))) (LabelSet.dual μ) w)) =
      D.pairing (Labeled.mk S (G.label l μ)) z (V.map (ι μ) w) := by
  refine (D.pairing_glue G G' l ι hι hG _ _).trans ?_
  rw [finsum_eq_single _ μ fun ν hν => ?_]
  · rw [LinearEquiv.apply_symm_apply, DirectSum.of_eq_same]
    have hw : V.glueIso G' (Labeled.mk S' l).reverse.label
        ((V.glueIso G' (Labeled.mk S' l).reverse.label).symm
          (DirectSum.of (fun ν => V.obj (Labeled.mk S.opposite
            (G'.label (Labeled.mk S' l).reverse.label ν))) (LabelSet.dual μ) w))
        (LabelSet.dual μ) = w := by
      rw [LinearEquiv.apply_symm_apply, DirectSum.of_eq_same]
    exact congrArg (D.pairing (Labeled.mk S (G.label l μ)) z) (congrArg (V.map (ι μ)) hw)
  · rw [LinearEquiv.apply_symm_apply, DirectSum.of_eq_of_ne _ _ _ hν, map_zero,
      LinearMap.zero_apply]

end Duality

section DualityExample

attribute [local instance] unitLabelSet

/-- **The duality of the modular functor of rank one**: the pairing of `V(Σ, λ) = ℂ` with
`V(−Σ, λ̂) = ℂ` is the multiplication `⟨x, y⟩ = x y`. -/
def rankOneDuality : rankOne.Duality where
  pairing _ := LinearMap.mul ℂ ℂ
  isPerfPair _ := ComplexLine.isPerfPair_mul
  pairing_map _ _ _ _ _ := rfl
  pairing_reverse _ x y := mul_comm (show ℂ from y) (show ℂ from x)
  pairing_sum _ _ x₁ x₂ y₁ y₂ := ComplexLine.lid_tmul_mul_lid_tmul x₁ x₂ y₁ y₂
  pairing_glue _ _ _ _ _ _ x y := ComplexLine.mul_eq_finsum_lid_symm x y LabelSet.dual

/-- **The pairing of the duality of rank one is the multiplication.** -/
theorem rankOneDuality_pairing_apply (X : Labeled Unit) (x y : ℂ) :
    (rankOneDuality.pairing X : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) x y = x * y :=
  rfl

/-- **A modular functor with duality exists**: a modular functor on the label set with one
label has a duality. -/
theorem exists_duality : ∃ V : ModularFunctor Unit, Nonempty V.Duality :=
  ⟨rankOne, ⟨rankOneDuality⟩⟩

/-- The vector `1` of the line `V(X) = ℂ` of the modular functor of rank one. -/
def unit (X : Labeled Unit) : rankOne.obj X :=
  (1 : ℂ)

/-- **The zero pairing is not a duality**: a duality of the modular functor of rank one does
not vanish on the vectors `1`. -/
theorem pairing_unit_ne_zero (D : rankOne.Duality) (X : Labeled Unit) :
    D.pairing X (unit X) (unit X.reverse) ≠ 0 := by
  intro h
  have h1 : unit X = 0 := eq_zero_of_pairing_left D X (unit X) fun y => by
    have hy : y = (show ℂ from y) • unit X.reverse := (mul_one (show ℂ from y)).symm
    rw [hy, map_smul, h, smul_zero]
  exact one_ne_zero (α := ℂ) h1

/-- **On the modular functor of rank one the pairings of a duality multiply under disjoint
union**: the value `⟨1, 1⟩` of a disjoint union is the product of the values of the two
surfaces. -/
theorem pairing_sum_unit (D : rankOne.Duality) (X Y : Labeled Unit) :
    D.pairing (X.sum Y) (unit (X.sum Y)) (unit (X.sum Y).reverse) =
      D.pairing X (unit X) (unit X.reverse) * D.pairing Y (unit Y) (unit Y.reverse) := by
  have h := D.pairing_sum X Y (unit X) (unit Y) (unit X.reverse) (unit Y.reverse)
  have h1 : (rankOne.unionIso X Y).symm (unit X ⊗ₜ[ℂ] unit Y) = unit (X.sum Y) :=
    (rankOne_unionIso_symm_tmul X Y 1 1).trans (mul_one (1 : ℂ))
  have h2 : (rankOne.unionIso X.reverse Y.reverse).symm (unit X.reverse ⊗ₜ[ℂ] unit Y.reverse) =
      unit (X.reverse.sum Y.reverse) :=
    (rankOne_unionIso_symm_tmul X.reverse Y.reverse 1 1).trans (mul_one (1 : ℂ))
  rw [h1, h2] at h
  exact h

/-- **On the modular functor of rank one the pairings of a duality are symmetric**: the value
`⟨1, 1⟩` of the orientation reversal is the value of the surface. -/
theorem pairing_reverse_unit (D : rankOne.Duality) (X : Labeled Unit) :
    D.pairing X.reverse (unit X.reverse) (unit X.reverse.reverse) =
      D.pairing X (unit X) (unit X.reverse) :=
  D.pairing_reverse X (unit X) (unit X.reverse)

/-- **On the modular functor of rank one glueing keeps the value of a duality**: the value `⟨1, 1⟩`
of a glued surface is the value of the surface, without a factor. -/
theorem pairing_glue_unit (D : rankOne.Duality) {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Unit) (m : S.points → Unit) :
    D.pairing (Labeled.mk S' l) (unit _) (unit _) =
      D.pairing (Labeled.mk S m) (unit _) (unit _) := by
  obtain ⟨G', hG'⟩ := exists_opposite_glueing G
  obtain rfl : m = G.label l () := Subsingleton.elim _ _
  have h := D.pairing_glue G G' l
    (fun μ => ⟨Morphism.id S.opposite, fun _ _ _ => Subsingleton.elim _ _⟩) (fun _ => rfl) hG'
    (unit _) (unit _)
  rw [finsum_unique] at h
  have h1 : rankOne.glueIso G l (unit _) () = unit _ := rankOne_glueIso_apply G l 1 ()
  have h2 : rankOne.glueIso G' (Labeled.mk S' l).reverse.label (unit _) () = unit _ :=
    rankOne_glueIso_apply G' _ 1 ()
  rw [show (default : Unit) = () from rfl, h1] at h
  exact h.trans (congrArg _ h2)

/-- **The multiplication with a factor `2` is not a duality**: no duality of the modular
functor of rank one has the value `⟨1, 1⟩ = 2` on every surface; such pairings are perfect and
symmetric but not multiplicative under disjoint union. -/
theorem not_exists_duality_two :
    ¬ ∃ D : rankOne.Duality, ∀ X : Labeled Unit, D.pairing X (unit X) (unit X.reverse) = 2 := by
  rintro ⟨D, h⟩
  have h1 := pairing_sum_unit D (Labeled.mk MarkedSurface.empty fun p =>
    absurd p.2 (Finset.notMem_empty _)) (Labeled.mk MarkedSurface.empty fun p =>
    absurd p.2 (Finset.notMem_empty _))
  rw [h, h] at h1
  norm_num at h1

/-- The sphere from which the torus is glued has two marked points, its poles. -/
theorem card_points_markedPoleSphere (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    (SphereTorus.markedPoleSphere 0 ∅ r).points.card = 2 :=
  congrArg Finset.card (Finset.union_empty SphereTorus.poles)

/-- **The multiplication with a factor `2` for every marked point is not a duality**: such
pairings are perfect, natural, symmetric and multiplicative under disjoint union, but the sphere
with its two poles for marked points would have the value `4`, and the torus glued from it the
value `1`. -/
theorem not_exists_duality_pow_card :
    ¬ ∃ D : rankOne.Duality, ∀ X : Labeled Unit,
      D.pairing X (unit X) (unit X.reverse) = 2 ^ X.toMarkedSurface.points.card := by
  rintro ⟨D, h⟩
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  have h1 := pairing_glue_unit D (SphereTorus.torusGlueing 0 ∅ r ∅ (fun _ => planeRay 0) rfl
    (fun y => by simp) fun y hy => absurd hy (by simp)) (fun _ => ()) fun _ => ()
  have h2 : (2 : ℂ) ^ 0 = 2 ^ (SphereTorus.markedPoleSphere 0 ∅ r).points.card :=
    (h _).symm.trans (h1.trans (h _))
  rw [card_points_markedPoleSphere r] at h2
  norm_num at h2

end DualityExample

section Unitary

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V : ModularFunctor Λ} {D : Option V.Duality}

/-- **The inner products are Hermitian**: exchanging the arguments conjugates the value. -/
theorem inner_conj_symm (U : V.Unitary D) (X : Labeled Λ) (x y : V.obj X) :
    conj ((U.core X).inner y x) = (U.core X).inner x y :=
  (U.core X).conj_inner_symm x y

/-- **The inner products are linear in the second argument**, the first argument of the
pairing `(·,·)` of the source. -/
theorem inner_smul_right (U : V.Unitary D) (X : Labeled Λ) (a : ℂ) (x y : V.obj X) :
    (U.core X).inner x (a • y) = a * (U.core X).inner x y :=
  letI := U.core X
  InnerProductSpace.Core.inner_smul_right x y

/-- **The inner products are definite**: a vector is zero exactly when its inner product with
itself is zero. -/
theorem inner_self_eq_zero_iff (U : V.Unitary D) (X : Labeled Λ) (x : V.obj X) :
    (U.core X).inner x x = 0 ↔ x = 0 :=
  letI := U.core X
  ⟨(U.core X).definite x, fun h => h ▸ InnerProductSpace.Core.inner_zero_left (0 : V.obj X)⟩

/-- **The adjoint of the map of a morphism is the map of the inverse morphism**: morphisms act
by unitary maps. -/
theorem inner_map_left (U : V.Unitary D) {X Y : Labeled Λ} (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : g ≫ f = 𝟙 Y) (x : V.obj X) (y : V.obj Y) :
    (U.core Y).inner (V.map f x) y = (U.core X).inner x (V.map g y) := by
  have h := U.inner_map f x (V.map g y)
  rw [← ConcreteCategory.comp_apply, ← V.map_comp, hgf, V.map_id, ConcreteCategory.id_apply] at h
  exact h

/-- **The summands of a glueing are orthogonal**: when for every label `μ` the component of
`x` or the component of `y` at `μ` vanishes, `x` and `y` are orthogonal in the space of the
glued surface. -/
theorem inner_glue_eq_zero (U : V.Unitary D) {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (x y : V.obj (Labeled.mk S' l))
    (h : ∀ μ, V.glueIso G l x μ = 0 ∨ V.glueIso G l y μ = 0) :
    (U.core (Labeled.mk S' l)).inner x y = 0 := by
  rw [U.inner_glue G l x y]
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  let _ := U.core (Labeled.mk S (G.label l μ))
  rcases h μ with h | h
  · rw [h]
    exact InnerProductSpace.Core.inner_zero_left _
  · rw [h]
    exact InnerProductSpace.Core.inner_zero_right _

/-- **The factorization isomorphism is isometric on each summand**: the vectors of the space
of the glued surface with the one summands `z` and `w` at the label `μ` have the inner product
of `z` and `w` in the space of the surface with the labels `(μ, μ̂, l)`. -/
theorem inner_glueIso_symm_of [DecidableEq Λ] (U : V.Unitary D) {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ)
    (z w : V.obj (Labeled.mk S (G.label l μ))) :
    (U.core (Labeled.mk S' l)).inner
        ((V.glueIso G l).symm (DirectSum.of (fun μ => V.obj (Labeled.mk S (G.label l μ))) μ z))
        ((V.glueIso G l).symm
          (DirectSum.of (fun μ => V.obj (Labeled.mk S (G.label l μ))) μ w)) =
      (U.core (Labeled.mk S (G.label l μ))).inner z w := by
  rw [U.inner_glue G l, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    finsum_eq_single _ μ fun ν hν => ?_]
  · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · let _ := U.core (Labeled.mk S (G.label l ν))
    rw [DirectSum.of_eq_of_ne _ _ _ hν]
    exact InnerProductSpace.Core.inner_zero_left _

/-- **Without a duality the fifth condition is empty**: the inner products of a unitary
structure of a modular functor taken with a duality form a unitary structure of the modular
functor taken without. -/
theorem exists_unitary_none_core_eq (U : V.Unitary D) :
    ∃ U' : V.Unitary none, U'.core = U.core :=
  ⟨{ core := U.core
     inner_map := U.inner_map
     inner_sum := U.inner_sum
     inner_glue := U.inner_glue
     compatible := fun _ hD => absurd hD (Option.not_mem_none _) }, rfl⟩

/-- **With a duality the fifth condition is the commutation of the square of the source**,
`R⁻¹ ∘ D = E ∘ R`: the inner products of a unitary structure of `V` taken without a duality
form a unitary structure of `V` taken with the duality `D'` exactly when, for every vector `v`
of `V(Σ, λ)`, with `f = R v` the functional `(·, v)`, the functional `D v`, which is `⟨v, ·⟩`,
is `R (E f)`, the functional `(·, E f)`, where `E`, the inverse of `w ↦ ⟨·, w⟩`, is the inverse
of the isomorphism of the perfect pairing. -/
theorem exists_unitary_some_core_eq_iff (U : V.Unitary none) (D' : V.Duality) :
    (∃ U' : V.Unitary (some D'), U'.core = U.core) ↔
      ∀ (X : Labeled Λ) (v : V.obj X) (f : Module.Dual ℂ (V.obj X)),
        (∀ u : V.obj X, f u = (U.core X).inner v u) → ∀ t : V.obj X.reverse,
          D'.pairing X v t = (U.core X.reverse).inner
            ((haveI := D'.isPerfPair X; (D'.pairing X).flip.toPerfPair).symm f) t := by
  constructor
  · rintro ⟨U', hU'⟩ X v f hf t
    have := D'.isPerfPair X
    rw [← hU'] at hf ⊢
    exact U'.compatible D' rfl X v _
      (fun u => by rw [LinearMap.apply_toPerfPair_flip, hf u]) t
  · intro h
    refine ⟨{ core := U.core
              inner_map := U.inner_map
              inner_sum := U.inner_sum
              inner_glue := U.inner_glue
              compatible := ?_ }, rfl⟩
    intro D'' hD X v w hw t
    obtain rfl : D' = D'' := Option.some.inj hD
    have := D'.isPerfPair X
    have h1 := h X v ((D'.pairing X).flip w) (fun u => (hw u).symm) t
    have h2 : (D'.pairing X).flip.toPerfPair.symm ((D'.pairing X).flip w) = w :=
      (D'.pairing X).flip.toPerfPair.symm_apply_apply w
    rw [h2] at h1
    exact h1

/-- **Compatibility with a duality makes the identification of `V(Σ, λ)` with `V(−Σ, λ̂)`
isometric**: when `w₁`, `w₂` in `V(−Σ, λ̂)` represent through the duality the functionals
`(·, v₁)`, `(·, v₂)` of the inner product of `V(Σ, λ)`, the inner product of `w₁` and `w₂` is
the one of `v₂` and `v₁`. -/
theorem inner_reverse_eq_inner {D' : V.Duality} (U : V.Unitary (some D'))
    (X : Labeled Λ) (v₁ v₂ : V.obj X) (w₁ w₂ : V.obj X.reverse)
    (h₁ : ∀ u : V.obj X, (U.core X).inner v₁ u = D'.pairing X u w₁)
    (h₂ : ∀ u : V.obj X, (U.core X).inner v₂ u = D'.pairing X u w₂) :
    (U.core X.reverse).inner w₁ w₂ = (U.core X).inner v₂ v₁ :=
  (U.compatible D' rfl X v₁ w₁ h₁ w₂).symm.trans (h₂ v₁).symm

end Unitary

section UnitaryExample

attribute [local instance] unitLabelSet

/-- **The unitary structure of the modular functor of rank one with its duality**: the inner
product of `V(Σ, λ) = ℂ` is the inner product `conj x * y` of `ℂ`; the square of the fifth
condition commutes for the multiplication of `ℂ`. -/
def rankOneUnitary : rankOne.Unitary (some rankOneDuality) where
  core _ := (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ)
  inner_map _ _ _ := rfl
  inner_sum _ _ x₁ y₁ x₂ y₂ := ComplexLine.inner_lid_tmul x₁ y₁ x₂ y₂
  inner_glue _ _ x y := ComplexLine.inner_eq_finsum_lid_symm x y
  compatible D' hD _ v w h t := by
    obtain rfl : rankOneDuality = D' := Option.some.inj hD
    exact ComplexLine.mul_eq_inner_of_inner_eq_mul v w h t

/-- **The inner product of the unitary structure of rank one is the inner product of `ℂ`.** -/
theorem rankOneUnitary_inner_apply (X : Labeled Unit) (x y : ℂ) :
    (rankOneUnitary.core X).inner (show rankOne.obj X from x) (show rankOne.obj X from y) =
      conj x * y :=
  ComplexLine.toCore_inner x y

/-- **A unitary modular functor with duality exists**: a modular functor on the label set with
one label, taken with a duality, has a unitary structure. -/
theorem exists_unitary :
    ∃ (V : ModularFunctor Unit) (D : V.Duality), Nonempty (V.Unitary (some D)) :=
  ⟨rankOne, rankOneDuality, ⟨rankOneUnitary⟩⟩

/-- **On the modular functor of rank one the inner products of a unitary structure multiply
under disjoint union**: the value `(1, 1)` of a disjoint union is the product of the values of
the two surfaces. -/
theorem inner_sum_unit {D : Option rankOne.Duality} (U : rankOne.Unitary D)
    (X Y : Labeled Unit) :
    (U.core (X.sum Y)).inner (unit (X.sum Y)) (unit (X.sum Y)) =
      (U.core X).inner (unit X) (unit X) * (U.core Y).inner (unit Y) (unit Y) := by
  have h := U.inner_sum X Y (unit X) (unit X) (unit Y) (unit Y)
  have h1 : (rankOne.unionIso X Y).symm (unit X ⊗ₜ[ℂ] unit Y) = unit (X.sum Y) :=
    (rankOne_unionIso_symm_tmul X Y 1 1).trans (mul_one (1 : ℂ))
  rw [h1] at h
  exact h

/-- **On the modular functor of rank one isomorphic surfaces have the same inner product**:
the value `(1, 1)` is the same for the source and the target of a morphism. -/
theorem inner_unit_eq_of_hom {D : Option rankOne.Duality} (U : rankOne.Unitary D)
    {X Y : Labeled Unit} (f : X ⟶ Y) :
    (U.core Y).inner (unit Y) (unit Y) = (U.core X).inner (unit X) (unit X) :=
  U.inner_map f (unit X) (unit X)

/-- **On the modular functor of rank one glueing keeps the inner product**: the value `(1, 1)` of a
glued surface is the value of the surface, without a factor. -/
theorem inner_glue_unit {D : Option rankOne.Duality} (U : rankOne.Unitary D) {S S' : MarkedSurface}
    {p q : S.points} {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Unit) (m : S.points → Unit) :
    (U.core (Labeled.mk S' l)).inner (unit _) (unit _) =
      (U.core (Labeled.mk S m)).inner (unit _) (unit _) := by
  obtain rfl : m = G.label l () := Subsingleton.elim _ _
  have h := U.inner_glue G l (unit _) (unit _)
  rw [finsum_unique] at h
  have h1 : rankOne.glueIso G l (unit _) () = unit _ := rankOne_glueIso_apply G l 1 ()
  rwa [show (default : Unit) = () from rfl, h1] at h

/-- **The inner product of `ℂ` with a factor `2` is not a unitary structure**: no unitary
structure of the modular functor of rank one, even taken without a duality, has the value
`(1, 1) = 2` on every surface; such inner products are Hermitian and invariant but not
multiplicative under disjoint union. -/
theorem not_exists_unitary_two :
    ¬ ∃ U : rankOne.Unitary none, ∀ X : Labeled Unit, (U.core X).inner (unit X) (unit X) = 2 := by
  rintro ⟨U, h⟩
  have h1 := inner_sum_unit U (Labeled.mk MarkedSurface.empty fun p =>
    absurd p.2 (Finset.notMem_empty _)) (Labeled.mk MarkedSurface.empty fun p =>
    absurd p.2 (Finset.notMem_empty _))
  rw [h, h] at h1
  norm_num at h1

/-- **The inner product of `ℂ` with a factor `2` for every marked point is not a unitary
structure**, even taken without a duality: such inner products are invariant and multiplicative
under disjoint union, but the sphere with its two poles for marked points would have the value
`4`, and the torus glued from it the value `1`. -/
theorem not_exists_unitary_pow_card :
    ¬ ∃ U : rankOne.Unitary none, ∀ X : Labeled Unit,
      (U.core X).inner (unit X) (unit X) = 2 ^ X.toMarkedSurface.points.card := by
  rintro ⟨U, h⟩
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  have h1 := inner_glue_unit U (SphereTorus.torusGlueing 0 ∅ r ∅ (fun _ => planeRay 0) rfl
    (fun y => by simp) fun y hy => absurd hy (by simp)) (fun _ => ()) fun _ => ()
  have h2 : (2 : ℂ) ^ 0 = 2 ^ (SphereTorus.markedPoleSphere 0 ∅ r).points.card :=
    (h _).symm.trans (h1.trans (h _))
  rw [card_points_markedPoleSphere r] at h2
  norm_num at h2

/-- **On the modular functor of rank one the fifth condition is one equation for each
surface**: the inner products of a unitary structure taken without a duality form a unitary
structure with the duality `D'` exactly when, on every surface, the square of the absolute
value of `⟨1, 1⟩` is the product of the values `(1, 1)` of the surface and of its orientation
reversal. -/
theorem exists_unitary_some_core_eq_iff_unit (U : rankOne.Unitary none) (D' : rankOne.Duality) :
    (∃ U' : rankOne.Unitary (some D'), U'.core = U.core) ↔ ∀ X : Labeled Unit,
      D'.pairing X (unit X) (unit X.reverse) * conj (D'.pairing X (unit X) (unit X.reverse)) =
        (U.core X).inner (unit X) (unit X) *
          (U.core X.reverse).inner (unit X.reverse) (unit X.reverse) := by
  constructor
  · rintro ⟨U', hU'⟩ X
    rw [← hU']
    exact (ComplexLine.square_iff (U'.core X) (U'.core X.reverse) (D'.pairing X)
      (pairing_unit_ne_zero D' X)).1 (U'.compatible D' rfl X)
  · intro h
    refine ⟨{ core := U.core
              inner_map := U.inner_map
              inner_sum := U.inner_sum
              inner_glue := U.inner_glue
              compatible := ?_ }, rfl⟩
    intro D'' hD X
    obtain rfl : D' = D'' := Option.some.inj hD
    exact (ComplexLine.square_iff (U.core X) (U.core X.reverse) (D'.pairing X)
      (pairing_unit_ne_zero D' X)).2 (h X)

/-- **With the duality of multiplication the inner products of a surface and of its
orientation reversal are inverse to each other**: for a unitary structure of the modular
functor of rank one taken with this duality, the product of the values `(1, 1)` of a surface
and of its orientation reversal is `1`. -/
theorem inner_unit_mul_inner_unit_reverse (U : rankOne.Unitary (some rankOneDuality))
    (X : Labeled Unit) :
    (U.core X).inner (unit X) (unit X) *
      (U.core X.reverse).inner (unit X.reverse) (unit X.reverse) = 1 := by
  have h : rankOneDuality.pairing X (unit X) (unit X.reverse) = 1 :=
    (rankOneDuality_pairing_apply X 1 1).trans (mul_one (1 : ℂ))
  have h1 : rankOneDuality.pairing X (unit X) (unit X.reverse) *
      conj (rankOneDuality.pairing X (unit X) (unit X.reverse)) =
        (U.core X).inner (unit X) (unit X) *
          (U.core X.reverse).inner (unit X.reverse) (unit X.reverse) :=
    (ComplexLine.square_iff (U.core X) (U.core X.reverse) (rankOneDuality.pairing X)
      (pairing_unit_ne_zero rankOneDuality X)).1 (U.compatible rankOneDuality rfl X)
  rw [h, map_one, mul_one] at h1
  exact h1.symm

end UnitaryExample

end BordismB.ModularFunctorSanity

end
