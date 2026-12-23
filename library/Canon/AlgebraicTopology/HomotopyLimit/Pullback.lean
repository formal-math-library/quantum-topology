import Canon.CategoryTheory.Enriched.Limits.Weighted
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup


universe w u v u₁ v₁ u₂

open CategoryTheory Limits MonoidalCategory unitInterval Topology.Homotopy

namespace ContinuousMap

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

abbrev MappingPathSpace (p : C(E, B)) : Type (max u v) :=
  {x : E × C(I, B) // x.2 0 = p x.1}

def MappingPathSpace.fst (p : C(E, B)) : C(p.MappingPathSpace, E) :=
  ⟨fun x ↦ x.1.1, continuous_fst.comp continuous_subtype_val⟩

def MappingPathSpace.homotopy (p : C(E, B)) : C(p.MappingPathSpace × I, B) :=
  ⟨fun x ↦ x.1.1.2 x.2, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

def MappingPathSpace.lift (p : C(E, B)) {Y : Type u₁} [TopologicalSpace Y] (f : C(Y, E))
    (h : C(Y × I, B)) (hh : ∀ y, h (y, 0) = p (f y)) : C(Y, p.MappingPathSpace) :=
  ⟨fun y ↦ ⟨(f y, h.curry y), hh y⟩, (f.continuous.prodMk h.curry.continuous).subtype_mk _⟩

variable {X : Type u} {Y : Type v} {Z : Type u₁} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

abbrev HomotopyPullback (p : C(Y, X)) (q : C(Z, X)) : Type (max u v u₁) :=
  {x : C(I, X) × Y × Z // x.1 0 = p x.2.1 ∧ x.1 1 = q x.2.2}

end ContinuousMap

namespace Cube

def jBoundary (n : ℕ) : Set (Fin (n + 1) → I) :=
  {y | y 0 = 1 ∨ ∃ i, i ≠ 0 ∧ (y i = 0 ∨ y i = 1)}

end Cube

section RelGenLoop

variable {X : Type u} [TopologicalSpace X]

def RelGenLoop (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x₀ : X) :
    Set C(Fin (n + 1) → I, X) :=
  {f | Set.MapsTo f (Cube.boundary _) A ∧ Set.MapsTo f (Cube.jBoundary n) {x₀}}

def RelGenLoop.Homotopic {n : ℕ} {A : Set X} {x₀ : X} (f g : RelGenLoop n X A x₀) : Prop :=
  f.1.HomotopicWith g.1 (· ∈ RelGenLoop n X A x₀)

def RelGenLoop.map {B : Type v} [TopologicalSpace B] {n : ℕ} (p : C(X, B)) {b : B} {e : X}
    (f : RelGenLoop n X (p ⁻¹' {b}) e) : Ω^ (Fin (n + 1)) B b :=
  ⟨p.comp f.1, fun _ hy ↦ f.2.1 hy⟩

end RelGenLoop

namespace ContinuousMap

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

def IsQuasiFibration (p : C(E, B)) : Prop :=
  Function.Surjective p ∧
  (∀ (e : E) (b : B), Joined (p e) b → ∃ e', p e' = b ∧ Joined e e') ∧
  ∀ (e : E) (n : ℕ),
    (∀ γ : Ω^ (Fin (n + 1)) B (p e), ∃ f : RelGenLoop n E (p ⁻¹' {p e}) e,
      GenLoop.Homotopic (RelGenLoop.map p f) γ) ∧
    ∀ f g : RelGenLoop n E (p ⁻¹' {p e}) e,
      GenLoop.Homotopic (RelGenLoop.map p f) (RelGenLoop.map p g) → RelGenLoop.Homotopic f g

def IsDistinguished (p : C(E, B)) (U : Set B) : Prop :=
  (p.restrictPreimage U).IsQuasiFibration

end ContinuousMap

namespace CategoryTheory.Enriched

variable {M : Type u₂} [Category.{v₁} M] [EnrichedOrdinaryCategory TopCat.{w} M]

noncomputable def pathEval {Y P : M} (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (t : I) : P ⟶ Y :=
  (eHomEquiv TopCat.{w}).symm (TopCat.ofHom (ContinuousMap.const _ (ULift.up t)) ≫ ε)

noncomputable abbrev mappingPathSpace {X Y P : M} (f : X ⟶ Y)
    (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (_hε : IsCotensor (TopCat.of (ULift.{w} I)) Y P ε) [HasPullback f (pathEval ε 0)] : M :=
  pullback f (pathEval ε 0)

noncomputable abbrev mappingPathSpaceFst {X Y P : M} (f : X ⟶ Y)
    (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (hε : IsCotensor (TopCat.of (ULift.{w} I)) Y P ε) [HasPullback f (pathEval ε 0)] :
    mappingPathSpace f ε hε ⟶ X :=
  pullback.fst f (pathEval ε 0)

noncomputable abbrev mappingPathSpaceSnd {X Y P : M} (f : X ⟶ Y)
    (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (hε : IsCotensor (TopCat.of (ULift.{w} I)) Y P ε) [HasPullback f (pathEval ε 0)] :
    mappingPathSpace f ε hε ⟶ P :=
  pullback.snd f (pathEval ε 0)

end CategoryTheory.Enriched
