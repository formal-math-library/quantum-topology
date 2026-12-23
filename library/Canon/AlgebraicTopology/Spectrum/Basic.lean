import Canon.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u v

open CategoryTheory OnePoint Module Topology Topology.Homotopy

namespace CoordinateFree

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

class IsUniverse : Prop where
  rank_eq_aleph0 : Module.rank ℝ U = Cardinal.aleph0

structure IndexingSet where
  carrier : Set (Submodule ℝ U)
  finiteDimensional_of_mem : ∀ V ∈ carrier, FiniteDimensional ℝ V
  exists_le : ∀ W : Submodule ℝ U, FiniteDimensional ℝ W → ∃ V ∈ carrier, W ≤ V

variable {U}

namespace IndexingSet

instance : CoeSort (IndexingSet U) (Type u) := ⟨fun A => A.carrier⟩

def univ : IndexingSet U where
  carrier := {V | FiniteDimensional ℝ V}
  finiteDimensional_of_mem _ h := h
  exists_le W h := ⟨W, h, le_rfl⟩

end IndexingSet

variable (A : IndexingSet U)

structure Prespectrum where
  space : A → Type v
  [topologicalSpace : ∀ V, TopologicalSpace (space V)]
  base : ∀ V, space V
  structureMap : ∀ V W : A, V.1 ≤ W.1 → C(space V × OnePoint ↥(W.1 ⊓ V.1ᗮ), space W)
  structureMap_base : ∀ V W h a, structureMap V W h (base V, a) = base W
  structureMap_infty : ∀ V W h x, structureMap V W h (x, ∞) = base W
  structureMap_self : ∀ V x, structureMap V V le_rfl (x, OnePoint.some 0) = x
  structureMap_trans : ∀ (V₁ V₂ V₃ : A) (h₁₂ : V₁.1 ≤ V₂.1)
    (h₂₃ : V₂.1 ≤ V₃.1) x
    (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₃.1 ⊓ V₂.1ᗮ)),
    structureMap V₂ V₃ h₂₃
        (structureMap V₁ V₂ h₁₂ (x, OnePoint.some a), OnePoint.some b) =
      structureMap V₁ V₃ (h₁₂.trans h₂₃) (x, OnePoint.some ⟨a + b,
        add_mem (h₂₃ a.2.1) b.2.1, add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩)

namespace Prespectrum

attribute [instance] topologicalSpace

variable {A}

@[ext]
structure Hom (X Y : Prespectrum.{u, v} A) where
  map : ∀ V, C(X.space V, Y.space V)
  map_base : ∀ V, map V (X.base V) = Y.base V
  map_structureMap : ∀ V W h p,
    map W (X.structureMap V W h p) = Y.structureMap V W h (map V p.1, p.2)

instance : Category (Prespectrum.{u, v} A) where
  Hom := Hom
  id _ := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ _ => rfl⟩
  comp f g := ⟨fun V => (g.map V).comp (f.map V),
    fun V => by simp only [ContinuousMap.comp_apply, f.map_base, g.map_base],
    fun V W h p => by
      simp only [ContinuousMap.comp_apply, f.map_structureMap, g.map_structureMap]⟩

instance (X Y : Prespectrum.{u, v} A) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f : Hom X Y => fun V => f.map V) inferInstance

def constHom (X Y : Prespectrum.{u, v} A) : X ⟶ Y :=
  ⟨fun V => .const _ (Y.base V), fun _ => rfl,
    fun V W h p => (Y.structureMap_base V W h p.2).symm⟩

def adjointStructureMap (X : Prespectrum.{u, v} A) (V W : A) (h : V.1 ≤ W.1) :
    X.space V → ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) :=
  fun x => ⟨(X.structureMap V W h).curry x, X.structureMap_infty V W h x⟩

def IsSpectrum : ObjectProperty (Prespectrum.{u, v} A) := fun X =>
  ∀ V W (h : V.1 ≤ W.1), IsHomeomorph (X.adjointStructureMap V W h)

def Hom.mapHomotopyGroup {X Y : Prespectrum.{u, v} A} (f : X ⟶ Y) (V : A) (N : Type*)
    (x : X.space V) (y : Y.space V) (hxy : f.map V x = y) :
    HomotopyGroup N (X.space V) x → HomotopyGroup N (Y.space V) y :=
  Quotient.map' (s₁ := GenLoop.Homotopic.setoid N x) (s₂ := GenLoop.Homotopic.setoid N y)
    (fun p => ⟨(f.map V).comp p.1, fun t ht => (congrArg (f.map V) (p.2 t ht)).trans hxy⟩)
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (f.map V)⟩)

end Prespectrum

abbrev Spectrum := (Prespectrum.IsSpectrum (A := A)).FullSubcategory

namespace Spectrum

variable {A}

instance (X Y : Spectrum A) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f => f.hom) inferInstance

def homotopyGroup (X : Spectrum A) (n : ℤ) (V : A) (_h : 0 ≤ n + finrank ℝ V.1) : Type _ :=
  HomotopyGroup (Fin (n + finrank ℝ V.1).toNat) (X.obj.space V) (X.obj.base V)

noncomputable instance instGroupHomotopyGroup (X : Spectrum A) (n : ℤ) (V : A)
    (h : 0 ≤ n + finrank ℝ V.1) [hn : Fact (1 ≤ n + finrank ℝ V.1)] :
    Group (X.homotopyGroup n V h) :=
  have : Nonempty (Fin (n + finrank ℝ V.1).toNat) := ⟨⟨0, by have := hn.out; omega⟩⟩
  inferInstanceAs (Group (HomotopyGroup _ _ _))

noncomputable instance instCommGroupHomotopyGroup (X : Spectrum A) (n : ℤ) (V : A)
    (h : 0 ≤ n + finrank ℝ V.1) [hn : Fact (2 ≤ n + finrank ℝ V.1)] :
    CommGroup (X.homotopyGroup n V h) :=
  have : Nontrivial (Fin (n + finrank ℝ V.1).toNat) :=
    Fin.nontrivial_iff_two_le.2 (by have := hn.out; omega)
  { instGroupHomotopyGroup X n V h (hn := ⟨by have := hn.out; omega⟩) with
    mul_comm := (HomotopyGroup.commGroup (N := Fin (n + finrank ℝ V.1).toNat)
      (X := X.obj.space V) (x := X.obj.base V)).mul_comm }

def homotopyGroupMap {X Y : Spectrum A} (f : X ⟶ Y) (n : ℤ) (V : A)
    (h : 0 ≤ n + finrank ℝ V.1) : X.homotopyGroup n V h → Y.homotopyGroup n V h :=
  Prespectrum.Hom.mapHomotopyGroup f.hom V _ _ _ (f.hom.map_base V)

def IsWeakEquivalence {X Y : Spectrum A} (f : X ⟶ Y) : Prop :=
  ∀ (V : A) (k : ℕ) (x : X.obj.space V),
    Function.Bijective (Prespectrum.Hom.mapHomotopyGroup f.hom V (Fin k) x _ rfl)

end Spectrum

end CoordinateFree
