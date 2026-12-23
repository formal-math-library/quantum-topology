/-
Topological quantum field theories as rules for closed manifolds and bordisms.
-/
import Canon.Lemmas.Checks.BordismCategory.Category

/-!
# Theories, unpacked

Carqueville and Runkel define a topological quantum field theory as a symmetric monoidal functor on
the bordism category, and then spell out in five points what this means for closed manifolds and
bordisms.  This file proves that the theories `BordismB.TQFT` are exactly the rules which satisfy
the five points, for bordisms with parametrised boundary and no collars.

## Main definitions

* `Checks.UnpackedTheory m D`: the rules of the source, with values in `D`.
* `Checks.UnpackedTheory.ofTQFT Z`: the rules given by the theory `Z`.

## Main results

* `Checks.UnpackedTheory.bijective_ofTQFT`: theories and rules are the same.
-/

open BordismB CategoryTheory Function MonoidalCategory

universe v u

noncomputable section

namespace Checks

/-- **A theory as the source unpacks it**, points (i)–(v) of Section 2.2, with values in a symmetric
monoidal category `D` in place of the vector spaces. -/
structure UnpackedTheory (m : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] where
  /-- (i) The state space of a closed manifold. -/
  space : ClosedOrientedManifold m → D
  /-- (ii) The map of a bordism. -/
  map {M N : ClosedOrientedManifold m} : UncollaredBordism M N → (space M ⟶ space N)
  /-- Equivalent bordisms have the same map. -/
  map_congr {M N : ClosedOrientedManifold m} {V V' : UncollaredBordism M N} :
    V.Equivalent V' → map V = map V'
  /-- (iii) The state space of the empty manifold is the unit object. -/
  emptyIso : 𝟙_ D ≅ space (ClosedOrientedManifold.empty m)
  /-- (iii) The state space of a disjoint union is the tensor product. -/
  sumIso (M N : ClosedOrientedManifold m) : space M ⊗ space N ≅ space (M.sum N)
  /-- (iii) The map of a disjoint union is the tensor product. -/
  map_sum {M N M' N' : ClosedOrientedManifold m} {V : UncollaredBordism M N}
    {V' : UncollaredBordism M' N'} {X : UncollaredBordism (M.sum M') (N.sum N')} :
    V.IsDisjointUnion V' X →
      (map V ⊗ₘ map V') ≫ (sumIso N N').hom = (sumIso M M').hom ≫ map X
  /-- (iii) Compatibility with the associativity of the tensor product. -/
  map_assoc {M N P : ClosedOrientedManifold m}
    {V : UncollaredBordism ((M.sum N).sum P) (M.sum (N.sum P))} :
    V.IsCylinder (ClosedOrientedManifold.sumAssoc M N P) →
      (sumIso M N).hom ▷ space P ≫ (sumIso (M.sum N) P).hom ≫ map V =
        (α_ _ _ _).hom ≫ space M ◁ (sumIso N P).hom ≫ (sumIso M (N.sum P)).hom
  /-- (iii) Compatibility with the left unit. -/
  map_emptySum {M : ClosedOrientedManifold m}
    {V : UncollaredBordism ((ClosedOrientedManifold.empty m).sum M) M} :
    V.IsCylinder (ClosedOrientedManifold.emptySum M) →
      emptyIso.hom ▷ space M ≫ (sumIso _ M).hom ≫ map V = (λ_ _).hom
  /-- (iii) Compatibility with the right unit. -/
  map_sumEmpty {M : ClosedOrientedManifold m}
    {V : UncollaredBordism (M.sum (ClosedOrientedManifold.empty m)) M} :
    V.IsCylinder (ClosedOrientedManifold.sumEmpty M) →
      space M ◁ emptyIso.hom ≫ (sumIso M _).hom ≫ map V = (ρ_ _).hom
  /-- (iii) Compatibility with the braidings. -/
  map_sumComm {M N : ClosedOrientedManifold m} {V : UncollaredBordism (M.sum N) (N.sum M)} :
    V.IsCylinder (ClosedOrientedManifold.sumComm M N) →
      (sumIso M N).hom ≫ map V = (β_ _ _).hom ≫ (sumIso N M).hom
  /-- (iv) The map of a cylinder `M × [0, 1]` is the identity. -/
  map_cylinder {M : ClosedOrientedManifold m} {V : UncollaredBordism M M} :
    V.IsCylinder (Diffeomorph.refl _ M.carrier _) → map V = 𝟙 _
  /-- (v) Gluing of bordisms is composition of maps. -/
  map_gluing {M N P : ClosedOrientedManifold m} {V₁ : UncollaredBordism M N}
    {V₂ : UncollaredBordism N P} {X : UncollaredBordism M P} {j₁ : C(V₁.carrier, X.carrier)}
    {j₂ : C(V₂.carrier, X.carrier)} : V₁.IsGluing V₂ X j₁ j₂ → map X = map V₁ ≫ map V₂

namespace UnpackedTheory

open UncollaredBordism

variable {m : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The rules given by a theory. -/
def ofTQFT (Z : TQFT m D) : UnpackedTheory m D where
  space := Z.obj
  map V := Z.map V.toHom
  map_congr h := congrArg _ (toHom_eq_toHom_iff.2 h)
  emptyIso := Functor.Monoidal.εIso Z.toFunctor
  sumIso := Functor.Monoidal.μIso Z.toFunctor
  map_sum h := by
    rw [← toHom_tensor_toHom_eq_iff.2 h]
    exact Functor.LaxMonoidal.μ_natural _ _ _
  map_assoc h := by
    rw [(toHom_eq_ofDiffeo_iff (ClosedOrientedManifold.preserves_sumAssoc _ _ _)).2 h]
    exact Functor.LaxMonoidal.associativity _ _ _ _
  map_emptySum h := by
    rw [(toHom_eq_ofDiffeo_iff (ClosedOrientedManifold.preserves_emptySum _)).2 h]
    exact (Functor.LaxMonoidal.left_unitality _ _).symm
  map_sumEmpty h := by
    rw [(toHom_eq_ofDiffeo_iff (ClosedOrientedManifold.preserves_sumEmpty _)).2 h]
    exact (Functor.LaxMonoidal.right_unitality _ _).symm
  map_sumComm h := by
    rw [toHom_eq_braiding_iff.2 h]
    exact Functor.LaxBraided.braided _ _
  map_cylinder h := by
    rw [toHom_eq_id_iff.2 h]
    exact Z.map_id _
  map_gluing h := by
    rw [← toHom_comp_toHom_eq_iff.2 ⟨_, _, h⟩]
    exact Z.map_comp _ _

variable (T : UnpackedTheory m D)

/-- A bordism which represents a given morphism. -/
def rep {M N : ClosedOrientedManifold m} (f : M ⟶ N) : UncollaredBordism M N :=
  surjInv surjective_toHom f

/-- The chosen bordism represents the morphism. -/
theorem toHom_rep {M N : ClosedOrientedManifold m} (f : M ⟶ N) : (rep f).toHom = f :=
  surjInv_eq _ f

/-- The functor of the rules `T`. -/
def functor : ClosedOrientedManifold m ⥤ D where
  obj := T.space
  map f := T.map (rep f)
  map_id _ := T.map_cylinder (toHom_eq_id_iff.1 (toHom_rep _))
  map_comp f g := by
    obtain ⟨j₁, j₂, h⟩ := (toHom_comp_toHom_eq_iff (V₁ := rep f) (V₂ := rep g)
      (X := rep (f ≫ g))).1 (by rw [toHom_rep, toHom_rep, toHom_rep])
    exact T.map_gluing h

/-- The functor of the rules `T` takes disjoint unions to tensor products. -/
theorem functor_map_tensor {M N M' N' : ClosedOrientedManifold m} (f : M ⟶ N) (g : M' ⟶ N') :
    (T.functor.map f ⊗ₘ T.functor.map g) ≫ (T.sumIso N N').hom =
      (T.sumIso M M').hom ≫ T.functor.map (f ⊗ₘ g) :=
  T.map_sum (toHom_tensor_toHom_eq_iff.1 (by rw [toHom_rep, toHom_rep]; exact (toHom_rep _).symm))

/-- The functor of the rules `T` is symmetric monoidal. -/
@[reducible]
def laxBraided : T.functor.LaxBraided where
  ε := T.emptyIso.hom
  μ M N := (T.sumIso M N).hom
  μ_natural_left f M := by
    have h := T.functor_map_tensor f (𝟙 M)
    rw [T.functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h
  μ_natural_right M f := by
    have h := T.functor_map_tensor (𝟙 M) f
    rw [T.functor.map_id, id_tensorHom, id_tensorHom] at h
    exact h
  associativity M N P := T.map_assoc ((toHom_eq_ofDiffeo_iff
    (ClosedOrientedManifold.preserves_sumAssoc M N P)).1 (toHom_rep _))
  left_unitality M := (T.map_emptySum ((toHom_eq_ofDiffeo_iff
    (ClosedOrientedManifold.preserves_emptySum M)).1 (toHom_rep _))).symm
  right_unitality M := (T.map_sumEmpty ((toHom_eq_ofDiffeo_iff
    (ClosedOrientedManifold.preserves_sumEmpty M)).1 (toHom_rep _))).symm
  braided _ _ := T.map_sumComm (toHom_eq_braiding_iff.1 (toHom_rep _))

/-- The theory of the rules `T`. -/
def toTQFT : TQFT m D :=
  letI := T.laxBraided
  { toFunctor := T.functor
    isIso_ε := inferInstanceAs (IsIso T.emptyIso.hom)
    isIso_μ := fun M N => inferInstanceAs (IsIso (T.sumIso M N).hom) }

/-- **Theories are the rules of the source.** -/
theorem bijective_ofTQFT : Bijective (ofTQFT : TQFT m D → UnpackedTheory m D) := by
  constructor
  · intro Z Z' h
    obtain @⟨⟨obj, map, _, _⟩, @⟨l, _⟩, _, _⟩ := Z
    obtain @⟨⟨obj', map', _, _⟩, @⟨l', _⟩, _, _⟩ := Z'
    obtain rfl : obj = obj' := congrArg UnpackedTheory.space h
    simp only [ofTQFT, mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain rfl : @map = @map' := by
      funext M N f
      obtain ⟨V, rfl⟩ := surjective_toHom f
      exact congrFun (congrFun (congrFun h₁ M) N) V
    obtain rfl : l = l' := Functor.LaxMonoidal.ext (congrArg Iso.hom h₂)
      (funext fun M => funext fun N => congrArg Iso.hom (congrFun (congrFun h₃ M) N))
    rfl
  · intro T
    refine ⟨T.toTQFT, ?_⟩
    have h : ∀ {M N} (V : UncollaredBordism M N), T.map (rep V.toHom) = T.map V := fun V =>
      T.map_congr (toHom_eq_toHom_iff.1 (toHom_rep _))
    cases T
    simp only [ofTQFT, toTQFT, functor, mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun M => funext fun N => funext fun V => h V, Iso.ext rfl,
      funext fun M => funext fun N => Iso.ext rfl⟩

end UnpackedTheory

end Checks
