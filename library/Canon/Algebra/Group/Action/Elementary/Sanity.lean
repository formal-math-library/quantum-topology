import Canon.Algebra.Group.Action.Elementary
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Data.Fintype.Perm

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Equiv

namespace GroupActionElementarySanity

universe v u

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Degenerate case of `nt-def-group-action`: the trivial group object `𝟙_ C` acts on every object
in at most one way (by the left unitor). Fails for a notion of action that drops the unit diagram,
under which every endomorphism of `X` would be an action of the trivial group.
Catalogue: nt-def-group-action. -/
theorem subsingleton_modObj_tensorUnit (X : C) : Subsingleton (ModObj (𝟙_ C) X) := by
  refine ⟨fun a b => ModObj.ext a b ?_⟩
  have ha := ModObj.one_smul (self := a) X
  have hb := ModObj.one_smul (self := b) X
  simp at ha hb
  rw [ha, hb]

attribute [local instance] ModObj.trivialAction in
/-- Degenerate case of `nt-def-equivariant-map`: between objects carrying the trivial action
(structure map `snd`), every morphism is equivariant. Fails for a notion of equivariance that asks
more than Poonen's square (an isomorphism, a monomorphism) or whiskers on the wrong factor.
Catalogue: nt-def-equivariant-map. -/
theorem isModHom_trivialAction (M : C) [MonObj M] {X Y : C} (f : X ⟶ Y) : IsModHom M f :=
  ⟨show snd M X ≫ f = M ◁ f ≫ snd M Y by simp⟩

/-- Degenerate cases of `nt-def-group-homomorphism`: the morphism to the trivial group object and
the identity are homomorphisms of group objects. Fails for a notion demanding injectivity or
invertibility of the underlying morphism. Catalogue: nt-def-group-homomorphism. -/
theorem isMonHom_toUnit_and_id (G : C) [GrpObj G] : IsMonHom (toUnit G) ∧ IsMonHom (𝟙 G) :=
  ⟨inferInstance, inferInstance⟩

/-- Characterisation of `nt-def-group-homomorphism`: between group objects, a morphism compatible
with the multiplications is a homomorphism (unitality is automatic). Fails for a notion requiring
a condition not implied by multiplicativity, or comparing `μ ≫ f` with the braided (anti-)product.
Catalogue: nt-def-group-homomorphism. -/
theorem isMonHom_of_mul_hom {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    (h : μ ≫ f = (f ⊗ₘ f) ≫ μ) : IsMonHom f := by
  have key : ∀ {Z : C} (a b : Z ⟶ G), (a * b) ≫ f = (a ≫ f) * (b ≫ f) := by
    intro Z a b
    simp only [Hom.mul_def, Category.assoc, h, lift_map_assoc]
  have h1 : ((1 : 𝟙_ C ⟶ G) ≫ f) * ((1 : 𝟙_ C ⟶ G) ≫ f) = ((1 : 𝟙_ C ⟶ G) ≫ f) * 1 := by
    rw [_root_.mul_one, ← key, _root_.mul_one]
  refine ⟨?_, h⟩
  simpa [Hom.one_def] using mul_left_cancel h1

end General

section Types

/-- Characterisation of `nt-def-group-action` in `C = Type u`: the structure map of a `ModObj`,
read on elements, is a left action for the monoid structure of `M`: `1 • x = x` and
`(m * n) • x = m • (n • x)`. Fails for a right action posing as a left one (the order of `m`, `n`
reversed) or a notion without the unit diagram. Catalogue: nt-def-group-action. -/
theorem modObj_type_smul {M X : Type u} [MonObj M] [ModObj M X] :
    (∀ x : X, γ[M, X] ((1, x) : M × X) = x) ∧
      ∀ (m n : M) (x : X), γ[M, X] ((m * n, x) : M × X) =
        γ[M, X] ((m, γ[M, X] ((n, x) : M × X)) : M × X) :=
  ⟨fun x => ConcreteCategory.congr_hom (CC := fun X ↦ X) (ModObj.one_smul (M := M) X)
      ((PUnit.unit, x) : PUnit × X),
    fun m n x => ConcreteCategory.congr_hom (CC := fun X ↦ X) (ModObj.mul_smul (M := M) X)
      (((m, n), x) : (M × M) × X)⟩

/-- Characterisation of `nt-def-equivariant-map` in `C = Type u`: `IsModHom M f` holds iff
`f (m • x) = m • f x` for all elements. Fails for a notion twisted by an inverse, comparing the
wrong composites, or weaker than Poonen's square. Catalogue: nt-def-equivariant-map. -/
theorem isModHom_type_iff {M X Y : Type u} [MonObj M] [ModObj M X] [ModObj M Y] (f : X ⟶ Y) :
    IsModHom M f ↔ ∀ (m : M) (x : X), f (γ[M, X] ((m, x) : M × X)) =
      γ[M, Y] ((m, f x) : M × Y) := by
  constructor
  · intro h m x
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X) h.smul_hom ((m, x) : M × X)
  · intro h
    exact ⟨by ext ⟨m, x⟩; exact h m x⟩

/-- Characterisation of `nt-def-group-homomorphism` in `C = Type u`: for group objects in sets,
`IsMonHom f` holds iff `f (a * b) = f a * f b` (the set-level `nt-def-group-homomorphism-3`).
Fails for an anti-homomorphism notion (`f (a * b) = f b * f a`) or one with extra conditions.
Catalogue: nt-def-group-homomorphism. -/
theorem isMonHom_type_iff {G H : Type u} [GrpObj G] [GrpObj H] (f : G ⟶ H) :
    IsMonHom f ↔ ∀ a b : G, f (a * b) = f a * f b := by
  constructor
  · intro h a b
    exact ConcreteCategory.congr_hom (CC := fun X ↦ X) h.mul_hom ((a, b) : G × G)
  · intro h
    exact isMonHom_of_mul_hom f (by ext ⟨a, b⟩; exact h a b)

end Types

section Sets

/-- Degenerate case of `nt-def-group-action`: the empty set carries exactly one action of every
group. Fails for a notion of `G`-set requiring a nonempty (or transitive) carrier.
Catalogue: nt-def-group-action. -/
theorem mulAction_empty (G : Type*) [Group G] :
    Nonempty (MulAction G Empty) ∧ Subsingleton (MulAction G Empty) :=
  ⟨⟨{ smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }⟩,
    ⟨fun _ _ => MulAction.ext (funext fun _ => funext fun x => x.elim)⟩⟩

/-- Non-instance of `nt-def-group-action`: right multiplication `g • x = x * g` on the
non-abelian group `S₃` is not a left action. Fails for a notion whose associativity diagram has
the factors in the other order, or that omits associativity. Catalogue: nt-def-group-action. -/
theorem not_mulAction_mul_right :
    ¬ ∃ inst : MulAction (Perm (Fin 3)) (Perm (Fin 3)), inst.toSMul = ⟨fun g x => x * g⟩ := by
  rintro ⟨inst, h⟩
  have key := inst.mul_smul (swap 0 1) (swap 1 2) 1
  rw [h] at key
  exact absurd key (by decide)

/-- Non-instance of `nt-def-equivariant-map`: for `S₃` acting on itself by left multiplication,
the constant map to `1` is not equivariant. Fails for a vacuous or pointwise-weakened notion of
equivariance (e.g. one tested only at `g = 1`). Catalogue: nt-def-equivariant-map. -/
theorem not_exists_mulActionHom_const_one :
    ¬ ∃ f : Perm (Fin 3) →[Perm (Fin 3)] Perm (Fin 3), ∀ x, f x = 1 := by
  rintro ⟨f, hf⟩
  have key := map_smul f (swap 0 1 : Perm (Fin 3)) 1
  simp only [hf, smul_eq_mul] at key
  exact absurd key (by decide)

end Sets

end GroupActionElementarySanity
