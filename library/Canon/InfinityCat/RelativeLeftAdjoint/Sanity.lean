import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.InfinityCat.Adjunction.Sanity
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for relative left adjoints

* Over a point the notion is that of a left adjoint, and the identity is left adjoint to itself
  relative to every map.
* Between nerves of preorders over a preorder it is a Galois connection compatible with the
  projections; collapsing an interval inside `{0, 1, 2}` is an example.
* An adjunction over the base whose unit is not vertical does not count, and neither does one
  between maps that do not commute with the projections.
-/

namespace InfinityCat.RelativeLeftAdjointSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

/-- Over a point a relative left adjoint is a left adjoint. -/
theorem isRelativeLeftAdjoint_point_iff {C D : SSet.QCat.{u}} (F : C ⟶ D) (G : D ⟶ C) :
    IsRelativeLeftAdjoint (stdSimplex.isTerminalObj₀.from C.obj)
        (stdSimplex.isTerminalObj₀.from D.obj) G F ↔ Nonempty (Adjunction F G) :=
  ⟨fun ⟨_, _, a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨stdSimplex.isTerminalObj₀.hom_ext _ _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, a, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- The identity is left adjoint to itself relative to every map. -/
theorem isRelativeLeftAdjoint_id {C : SSet.QCat.{u}} {S : SSet.{u}} (p : C.obj ⟶ S) :
    IsRelativeLeftAdjoint p p (𝟙 C) (𝟙 C) :=
  ⟨Category.id_comp p, Category.id_comp p, AdjunctionSanity.refl C, rfl⟩

/-- For preorders over a preorder a relative left adjoint is a Galois connection compatible with
the projections. -/
theorem isRelativeLeftAdjoint_preorder_iff {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
    (π : P →o R) (θ : Q →o R) (l : P →o Q) (r : Q →o P) :
    IsRelativeLeftAdjoint (C := nerveQCat P) (D := nerveQCat Q) (nerveMap π.monotone.functor)
        (nerveMap θ.monotone.functor) (nerveQCatMap r.monotone.functor)
        (nerveQCatMap l.monotone.functor) ↔
      GaloisConnection l r ∧ (∀ y, π (r y) = θ y) ∧ ∀ x, θ (l x) = π x := by
  have ext₀ : ∀ {A B : Type u} [Preorder A] [Preorder B] (f g : A →o B),
      nerveMap f.monotone.functor = nerveMap g.monotone.functor ↔ ∀ a, f a = g a :=
    fun {A} {B} _ _ f g => ⟨fun h a => congrArg
        (fun φ : nerve A ⟶ nerve B => nerveEquiv (φ.app (Opposite.op ⦋0⦌)
          (show (nerve A) _⦋0⦌ from nerveEquiv.symm a))) h,
      fun h => SSet.nerve_hom_ext_of_vertices fun z => ComposableArrows.ext₀ (h (nerveEquiv z))⟩
  constructor
  · rintro ⟨hG, hF, adj, -⟩
    exact ⟨(AdjunctionSanity.nonempty_adjunction_iff_galoisConnection l r).1 ⟨adj⟩,
      (ext₀ (π.comp r) θ).1 hG, (ext₀ (θ.comp l) π).1 hF⟩
  · rintro ⟨gc, hr, hl⟩
    obtain ⟨adj⟩ := (AdjunctionSanity.nonempty_adjunction_iff_galoisConnection l r).2 gc
    refine ⟨(ext₀ (π.comp r) θ).2 hr, (ext₀ (θ.comp l) π).2 hl, adj, ?_⟩
    refine SSet.nerve_hom_ext_of_vertices fun ⟨x, t⟩ => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact congrArg (fun φ => ((nerveMap π.monotone.functor).app _ (φ.app _ x))) adj.ι₀_unit
    · refine (congrArg (fun φ => ((nerveMap π.monotone.functor).app _ (φ.app _ x)))
        adj.ι₁_unit).trans (ComposableArrows.ext₀ ?_)
      exact (hr _).trans (hl (nerveEquiv x))

/-- The map `{0, 1, 2} → {0, 1}` collapsing `0` and `1`. -/
def collapse : Fin 3 →o Fin 2 := ⟨![0, 0, 1], by decide⟩

/-- The section `0 ↦ 1`, `1 ↦ 2` of the collapse. -/
def upper : Fin 2 →o Fin 3 := ⟨![1, 2], by decide⟩

/-- The collapse is left adjoint to its upper section relative to the interval; the unit at `0`
is not invertible. -/
theorem isRelativeLeftAdjoint_collapse :
    IsRelativeLeftAdjoint (C := nerveQCat (Fin 3)) (D := nerveQCat (Fin 2))
      (nerveMap collapse.monotone.functor)
      (nerveMap (OrderHom.id : Fin 2 →o Fin 2).monotone.functor)
      (nerveQCatMap upper.monotone.functor) (nerveQCatMap collapse.monotone.functor) :=
  (isRelativeLeftAdjoint_preorder_iff _ _ _ _).2
    ⟨show ∀ a b, collapse a ≤ b ↔ a ≤ upper b by decide, by decide, fun _ => rfl⟩

/-- The functor from the codiscrete category on two objects to a group with two elements that
sends the arrows between different objects to the non-trivial element. -/
def parity : Codiscrete Bool ⥤ SingleObj (Equiv.Perm Bool) where
  obj _ := SingleObj.star _
  map {a b} _ := if a.as = b.as then (1 : Equiv.Perm Bool) else Equiv.swap true false
  map_id a := if_pos rfl
  map_comp {a b c} _ _ := by
    change _ = (if b.as = c.as then (1 : Equiv.Perm Bool) else Equiv.swap true false) *
      (if a.as = b.as then (1 : Equiv.Perm Bool) else Equiv.swap true false)
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    cases a <;> cases b <;> cases c <;> simp

/-- The functor that exchanges the two objects. -/
def flip : Codiscrete Bool ⥤ Codiscrete Bool :=
  Codiscrete.functor fun a => !a.as

/-- Exchanging the two objects is left adjoint to the identity and commutes with the parity, but
it is not a left adjoint relative to the parity: the unit lies over the non-trivial element. -/
theorem not_isRelativeLeftAdjoint_flip :
    ¬ IsRelativeLeftAdjoint (C := nerveQCat (Codiscrete Bool)) (D := nerveQCat (Codiscrete Bool))
      (nerveMap parity) (nerveMap parity) (nerveQCatMap (𝟭 _)) (nerveQCatMap flip) := by
  rintro ⟨-, -, adj, h⟩
  obtain ⟨a, hu, -⟩ := AdjunctionSanity.exists_adjunction_unit_counit adj
  have e := congrArg
    (fun φ => SSet.yonedaEquiv (lift (const (nerveEquiv.symm (Codiscrete.mk true))) (𝟙 Δ[1]) ≫ φ)) h
  rw [show adj.unit = nerveHomotopy a.unit from hu] at e
  have l : SSet.yonedaEquiv (lift (const (nerveEquiv.symm (Codiscrete.mk true))) (𝟙 Δ[1]) ≫
      nerveHomotopy a.unit ≫ nerveMap parity) =
        ComposableArrows.mk₁ (parity.map (a.unit.app (Codiscrete.mk true))) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    exact nerveMap_app_mk₁ parity _
  have r := component_fst_comp (nerveMap parity) (nerveEquiv.symm (Codiscrete.mk true))
  have e' := l.symm.trans (e.trans r)
  have e₁ := congrArg
    (fun c : ComposableArrows (SingleObj (Equiv.Perm Bool)) 1 => (c.hom : Equiv.Perm Bool)) e'
  have e₂ : (Equiv.swap true false : Equiv.Perm Bool) = 1 := e₁
  simpa using congrArg (fun m : Equiv.Perm Bool => m true) e₂

/-- Exchanging the two objects is nevertheless left adjoint to the identity and commutes with
the parity. -/
theorem nonempty_adjunction_flip :
    Nonempty (Adjunction (nerveQCatMap flip) (nerveQCatMap (𝟭 (Codiscrete Bool)))) ∧
      nerveMap flip ≫ nerveMap parity = nerveMap parity := by
  refine ⟨⟨AdjunctionSanity.ofAdjunction (Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => ⟨⟩ }, counit := { app := fun _ => ⟨⟩ } })⟩, ?_⟩
  refine SSet.nerve_hom_ext_of_edges fun z => ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (if _ = _ then (1 : Equiv.Perm Bool) else Equiv.swap true false) = if _ = _ then _ else _
  exact if_congr Bool.not_inj_iff rfl rfl

/-- A left adjoint between maps to the base that do not commute with the right adjoint does not
count. -/
theorem not_isRelativeLeftAdjoint_projection :
    ¬ IsRelativeLeftAdjoint (C := nerveQCat PUnit.{1}) (D := nerveQCat (Codiscrete Bool))
      (nerveMap ((Functor.const PUnit.{1}).obj (Codiscrete.mk false)))
      (nerveMap (𝟭 (Codiscrete Bool)))
      (nerveQCatMap ((Functor.const (Codiscrete Bool)).obj PUnit.unit))
      (nerveQCatMap ((Functor.const PUnit.{1}).obj (Codiscrete.mk false))) := by
  rintro ⟨h, -⟩
  have e := congrArg
    (fun φ : nerve (Codiscrete Bool) ⟶ nerve (Codiscrete Bool) =>
      Codiscrete.as (nerveEquiv (φ.app (Opposite.op ⦋0⦌)
        (show (nerve (Codiscrete Bool)) _⦋0⦌ from nerveEquiv.symm (Codiscrete.mk true))))) h
  exact Bool.false_ne_true e

end InfinityCat.RelativeLeftAdjointSanity
