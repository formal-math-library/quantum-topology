import Canon.AlgebraicTopology.SimplicialCategory.HomotopyHypothesis
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.PUnit

universe u

open CategoryTheory Topology Topology.Homotopy unitInterval

namespace TopCat

/-- The empty space is an `n`-type for every `n`. -/
theorem isNType_empty (n : ℕ∞) : IsNType n (TopCat.of PEmpty.{u + 1}) :=
  fun _ _ x => x.elim

/-- The one-point space is an `n`-type for every `n`. -/
theorem isNType_punit (n : ℕ∞) : IsNType n (TopCat.of PUnit.{u + 1}) := fun k _ x =>
  ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin k) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin k) x) a b fun _ _ =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- The discrete two-point space is a `0`-type: `π₀` (two points) is not constrained, only the
`πₖ` with `k ≥ 1`. -/
theorem isNType_zero_bool : IsNType 0 (TopCat.of Bool) := by
  intro k hk x
  have hk' : 0 < k := by exact_mod_cast hk
  have key : ∀ p : Ω^ (Fin k) Bool x, p = GenLoop.const := fun p => by
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    have h0 : (fun _ => 0 : I^Fin k) ∈ Cube.boundary (Fin k) := ⟨⟨0, hk'⟩, Or.inl rfl⟩
    exact (PreconnectedSpace.constant inferInstance p.1.continuous).trans (p.2 _ h0)
  exact ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin k) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin k) x) a b fun p q => by rw [key p, key q]⟩

/-- Every space is a `⊤`-type (an `∞`-groupoid imposes no truncation). -/
theorem isNType_top (X : TopCat.{u}) : IsNType ⊤ X :=
  fun _ hk => absurd hk (not_lt.2 le_top)

/-- Identities of `n`-types are weak equivalences. -/
theorem NType.weakEquivalences_id (n : ℕ∞) (X : NType.{u} n) :
    NType.weakEquivalences n (𝟙 X) := by
  change (ContinuousMap.id X.obj).IsWeakHomotopyEquiv
  refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩, fun k x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
  · induction a
    induction b
    exact hab
  · induction a
    rfl
  · revert hab
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin k) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin k) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin k) x) a fun _ => rfl

/-- The map from the empty `n`-type to the point is not a weak equivalence (it is not surjective
on `π₀`), although both are `n`-types with all `πₖ`, `k ≥ 1`, trivial at every basepoint. -/
theorem NType.not_weakEquivalences_empty_punit (n : ℕ∞) :
    ¬ NType.weakEquivalences n (ObjectProperty.homMk (X := ⟨TopCat.of PEmpty.{u + 1},
      isNType_empty n⟩) (Y := ⟨TopCat.of PUnit.{u + 1}, isNType_punit n⟩)
      (TopCat.ofHom ⟨fun x => x.elim, continuous_of_discreteTopology⟩)) := fun h =>
  (h.1.2 (.mk PUnit.unit)).elim fun a _ => (ZerothHomotopy.mk_surjective a).elim fun x _ => x.elim

end TopCat

namespace CategoryTheory.MorphismProperty

/-- An equivalence of categories is a homotopy equivalence of the relative categories whose weak
equivalences are the isomorphisms. -/
theorem homotopyEquivalent_isomorphisms {C D : Type*} [Category C] [Category D] (e : C ≌ D) :
    (isomorphisms C).HomotopyEquivalent (isomorphisms D) :=
  ⟨e.functor, e.inverse, fun _ _ f (_ : IsIso f) => (inferInstance : IsIso (e.functor.map f)),
    fun _ _ f (_ : IsIso f) => (inferInstance : IsIso (e.inverse.map f)),
    .rel _ _ ⟨e.unitIso.inv, fun X => (inferInstance : IsIso (e.unitIso.inv.app X))⟩,
    .rel _ _ ⟨e.counitIso.hom, fun Y => (inferInstance : IsIso (e.counitIso.hom.app Y))⟩⟩

/-- The one-object and the two-object discrete categories (weak equivalences the isomorphisms) are
not homotopy equivalent, although `PUnit → Bool → PUnit` is the identity. -/
theorem not_homotopyEquivalent_punit_bool :
    ¬ (isomorphisms (Discrete PUnit.{1})).HomotopyEquivalent (isomorphisms (Discrete Bool)) := by
  rintro ⟨F, G, -, -, -, h⟩
  have inv : ∀ G₁ G₂ : Discrete Bool ⥤ Discrete Bool,
      Relation.EqvGen (fun G₁ G₂ : Discrete Bool ⥤ Discrete Bool ↦
        ∃ α : G₁ ⟶ G₂, ∀ Y, isomorphisms _ (α.app Y)) G₁ G₂ → ∀ b, G₁.obj b = G₂.obj b := by
    intro G₁ G₂ hG
    induction hG with
    | rel _ _ h => obtain ⟨α, -⟩ := h; exact fun b => Discrete.ext (Discrete.eq_of_hom (α.app b))
    | refl => exact fun _ => rfl
    | symm _ _ _ ih => exact fun b => (ih b).symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact fun b => (ih₁ b).trans (ih₂ b)
  have ht := inv _ _ h ⟨true⟩
  have hf := inv _ _ h ⟨false⟩
  have : G.obj ⟨true⟩ = G.obj ⟨false⟩ := Discrete.ext (Subsingleton.elim _ _)
  simp only [Functor.comp_obj, Functor.id_obj, this] at ht
  exact Bool.noConfusion (congrArg Discrete.as (ht.symm.trans hf))

end CategoryTheory.MorphismProperty

namespace CategoryTheory

/-- A weak homotopy equivalence `X → Y` has `X` empty exactly when `Y` is. -/
private theorem isEmpty_iff_of_isWeakHomotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) : IsEmpty X ↔ IsEmpty Y :=
  ⟨fun _ => ⟨fun y => (hf.1.2 (.mk y)).elim fun a _ =>
      (ZerothHomotopy.mk_surjective a).elim fun x _ => isEmptyElim x⟩,
    fun _ => ⟨fun x => isEmptyElim (f x)⟩⟩

/-- The `n`-types with the weak homotopy equivalences satisfy the homotopy hypothesis. -/
theorem homotopyHypothesis_nType (n : ℕ∞) :
    HomotopyHypothesis.{u} n (TopCat.NType.weakEquivalences.{u} n) :=
  ⟨𝟭 _, 𝟭 _, fun _ _ _ h => h, fun _ _ _ h => h, .refl _, .refl _⟩

/-- `TopCat` itself, with the weak homotopy equivalences, satisfies the homotopy hypothesis for
`n = ⊤`: every space is a `⊤`-type, so the inclusion of the `⊤`-types into `TopCat` and the
corestriction of the identity are mutually inverse relative functors. -/
theorem homotopyHypothesis_top_topCat :
    HomotopyHypothesis.{u} ⊤
      (fun _ _ f ↦ (TopCat.Hom.hom f).IsWeakHomotopyEquiv : MorphismProperty TopCat.{u}) :=
  ⟨ObjectProperty.lift _ (𝟭 _) TopCat.isNType_top, ObjectProperty.ι _,
    fun _ _ _ h => h, fun _ _ _ h => h, .refl _, .refl _⟩

/-- The one-object category with every map a weak equivalence is not a model of `n`-groupoids:
the empty space and the point are both `n`-types and are not weakly equivalent. -/
theorem not_homotopyHypothesis_punit (n : ℕ∞) :
    ¬ HomotopyHypothesis.{u} n (⊤ : MorphismProperty (Discrete PUnit.{1})) := by
  rintro ⟨F, G, -, -, -, h⟩
  let N := TopCat.NType.{u} n
  have inv : ∀ F₁ F₂ : N ⥤ N, Relation.EqvGen (fun F₁ F₂ : N ⥤ N ↦ ∃ α : F₁ ⟶ F₂,
      ∀ X, TopCat.NType.weakEquivalences n (α.app X)) F₁ F₂ →
      ∀ X, (IsEmpty (F₁.obj X).obj ↔ IsEmpty (F₂.obj X).obj) := by
    intro F₁ F₂ hF
    induction hF with
    | rel _ _ h => obtain ⟨α, hα⟩ := h; exact fun X => isEmpty_iff_of_isWeakHomotopyEquiv (hα X)
    | refl => exact fun _ => Iff.rfl
    | symm _ _ _ ih => exact fun X => (ih X).symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact fun X => (ih₁ X).trans (ih₂ X)
  let e : N := ⟨TopCat.of PEmpty.{u + 1}, TopCat.isNType_empty n⟩
  let p : N := ⟨TopCat.of PUnit.{u + 1}, TopCat.isNType_punit n⟩
  have he := inv _ _ h e
  have hp := inv _ _ h p
  have : G.obj e = G.obj p := Discrete.ext (Subsingleton.elim _ _)
  simp only [Functor.comp_obj, Functor.id_obj, this] at he
  exact (hp.1 (he.2 (inferInstanceAs (IsEmpty PEmpty.{u + 1})))).false PUnit.unit

end CategoryTheory

namespace CategoryTheory.MorphismProperty

open Limits

/-- The walking cospan, every map a weak equivalence, is homotopy equivalent to the point: the
composite through the point is the constant functor at the apex, joined to the identity by the
transformation `𝟭 ⟶ const one` read backwards in the zigzag.
Catalogue: qt-def-homotopy-hypothesis-2. -/
theorem homotopyEquivalent_top_walkingCospan_punit :
    (⊤ : MorphismProperty WalkingCospan).HomotopyEquivalent
      (⊤ : MorphismProperty (Discrete PUnit.{1})) :=
  ⟨(Functor.const _).obj ⟨PUnit.unit⟩, (Functor.const _).obj WalkingCospan.one,
    fun _ _ _ _ => top_apply _, fun _ _ _ _ => top_apply _,
    .symm _ _ (.rel _ _ ⟨{
      app := fun
        | none => 𝟙 _
        | some j => WidePullbackShape.Hom.term j
      naturality := fun _ _ _ => Subsingleton.elim _ _ }, fun _ => top_apply _⟩),
    .rel _ _ ⟨(Functor.punitExt _ _).hom, fun _ => top_apply _⟩⟩

/-- The walking span, every map a weak equivalence, is homotopy equivalent to the point: the
composite through the point is the constant functor at the source, joined to the identity by the
transformation `const zero ⟶ 𝟭` read forwards in the zigzag.
Catalogue: qt-def-homotopy-hypothesis-2. -/
theorem homotopyEquivalent_top_walkingSpan_punit :
    (⊤ : MorphismProperty WalkingSpan).HomotopyEquivalent
      (⊤ : MorphismProperty (Discrete PUnit.{1})) :=
  ⟨(Functor.const _).obj ⟨PUnit.unit⟩, (Functor.const _).obj WalkingSpan.zero,
    fun _ _ _ _ => top_apply _, fun _ _ _ _ => top_apply _,
    .rel _ _ ⟨{
      app := fun
        | none => 𝟙 _
        | some j => WidePushoutShape.Hom.init j
      naturality := fun _ _ _ => Subsingleton.elim _ _ }, fun _ => top_apply _⟩,
    .rel _ _ ⟨(Functor.punitExt _ _).hom, fun _ => top_apply _⟩⟩

end CategoryTheory.MorphismProperty
