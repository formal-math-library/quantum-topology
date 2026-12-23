import Canon.Lemmas.ComplementaryLemmas.FibrationsOver
import Canon.Topology.Category.DeltaGenerated.ModelCategory
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Discrete spaces over a diagram are local

Maps to an object that is local for a class of morphisms are the same in a category and in its
localisation. Levelwise discrete spaces are local for levelwise weak homotopy equivalences.
-/

universe u

open CategoryTheory
open scoped DeltaGenerated.modelCategoryQuillen

namespace ComplementaryLemmas

/-- Maps to a local object are the same in a category and in its localisation. -/
theorem bijective_map_of_isLocal {T : Type*} [Category* T] (W : MorphismProperty T) {Z : T}
    (hZ : W.isLocal Z) (X : T) :
    Function.Bijective fun f : X ⟶ Z => W.Q.map f := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · have hW : W.IsInvertedBy (yoneda.obj Z).rightOp := fun _ _ w hw =>
      have : IsIso ((yoneda.obj Z).map w.op) := (isIso_iff_bijective _).2 (hZ w hw)
      inferInstanceAs (IsIso ((yoneda.obj Z).map w.op).op)
    have h := AreEqualizedByLocalization.map_eq_of_isInvertedBy h _ hW
    simpa using ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) (𝟙 Z)
  · let P : MorphismProperty W.Localization := fun A B φ =>
      ∀ g : B.as.obj ⟶ Z, ∃ g' : A.as.obj ⟶ Z, φ ≫ W.Q.map g = W.Q.map g'
    have : P.IsStableUnderComposition := ⟨fun φ ψ hφ hψ g => by
      obtain ⟨g', h⟩ := hψ g
      obtain ⟨g'', h'⟩ := hφ g'
      exact ⟨g'', (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) h).trans h')⟩⟩
    have : P = ⊤ := Localization.Construction.morphismProperty_eq_top P
      (fun _ _ f g => ⟨f ≫ g, (W.Q.map_comp f g).symm⟩) fun _ _ w hw g => by
        obtain ⟨g', rfl⟩ := (hZ w hw).2 g
        exact ⟨g', (Iso.inv_comp_eq _).2 (W.Q.map_comp w g')⟩
    obtain ⟨g, h⟩ := (this ▸ trivial : P φ) (𝟙 Z)
    exact ⟨g, h.symm.trans ((congrArg (φ ≫ ·) (W.Q.map_id Z)).trans (Category.comp_id φ))⟩

/-- A map from a locally path-connected space is continuous if it is constant along paths. -/
theorem continuous_of_joined {X Y : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace Y] {f : X → Y} (h : ∀ {x y}, Joined x y → f x = f y) : Continuous f := by
  refine continuous_def.2 fun s _ => isOpen_iff_mem_nhds.2 fun x (hx : f x ∈ s) => ?_
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
  rwa [Set.mem_preimage, ← h hy]

variable {J : Type*} [Category* J] {C : J ⥤ DeltaGenerated.{u}} [∀ j, DiscreteTopology (C.obj j)]

/-- Levelwise discrete spaces over `C` are local for levelwise weak homotopy equivalences. -/
theorem isLocal_of_discrete (E : FibrationsOver C) [∀ j, DiscreteTopology (E.obj.left.obj j)] :
    (FibrationsOver.weakEquivalences C).isLocal E := by
  intro D D' f hf
  have eq_of_joined {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
      (h : Joined x y) : x = y := by
    obtain ⟨γ⟩ := h
    exact γ.source.symm.trans
      ((PreconnectedSpace.constant inferInstance γ.continuous).trans γ.target)
  have surj (j) (y : D'.obj.left.obj j) : ∃ x : D.obj.left.obj j,
      Joined ((f.hom.left.app j).hom.hom x) y := by
    obtain ⟨x, hx⟩ := (hf j).1.2 (ZerothHomotopy.mk y)
    induction x using ZerothHomotopy.rec with
    | mk x => exact ⟨x, Quotient.exact hx⟩
  have inj (j) {x x' : D.obj.left.obj j}
      (h : Joined ((f.hom.left.app j).hom.hom x) ((f.hom.left.app j).hom.hom x')) : Joined x x' :=
    Quotient.exact ((hf j).1.1 (a₁ := ZerothHomotopy.mk x) (a₂ := ZerothHomotopy.mk x')
      (Quotient.sound h))
  refine ⟨fun g g' h => ?_, fun g => ?_⟩
  · ext j y
    obtain ⟨x, hx⟩ := surj j y
    exact (eq_of_joined (hx.map (g.hom.left.app j).hom.hom.continuous)).symm.trans
      ((congrArg (fun g => (g.hom.left.app j).hom.hom x) h).trans
        (eq_of_joined (hx.map (g'.hom.left.app j).hom.hom.continuous)))
  choose r hr using surj
  have key (j) {x : D.obj.left.obj j} {y} (h : Joined ((f.hom.left.app j).hom.hom x) y) :
      (g.hom.left.app j).hom.hom x = (g.hom.left.app j).hom.hom (r j y) :=
    eq_of_joined ((inj j (h.trans (hr j y).symm)).map (g.hom.left.app j).hom.hom.continuous)
  refine ⟨ObjectProperty.homMk (Over.homMk
    { app j := ObjectProperty.homMk (TopCat.ofHom
        ⟨fun y => (g.hom.left.app j).hom.hom (r j y),
          continuous_of_joined fun h => key j ((hr j _).trans h)⟩)
      naturality j j' a := ?_ } ?_), ?_⟩
  · ext y
    refine (key j' (x := (D.obj.left.map a).hom.hom (r j y)) ?_).symm.trans
      (congrArg (fun g => g.hom.hom (r j y)) (g.hom.left.naturality a))
    exact congrArg (fun g => g.hom.hom (r j y)) (f.hom.left.naturality a) ▸
      (hr j y).map (D'.obj.left.map a).hom.hom.continuous
  · ext j y
    exact (congrArg (fun g => (g.app j).hom.hom (r j y)) ((Over.w g.hom).trans
      (Over.w f.hom).symm)).trans
        (eq_of_joined ((hr j y).map (D'.obj.hom.app j).hom.hom.continuous))
  · ext j x
    exact (key j (.refl _)).symm

end ComplementaryLemmas
