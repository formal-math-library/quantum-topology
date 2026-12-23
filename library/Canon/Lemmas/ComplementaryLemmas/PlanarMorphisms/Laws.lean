/-
The two laws of a planar algebra for the morphisms of the cobordism categories, morphism by
morphism.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Planar

/-!
# The two laws of a planar algebra, morphism by morphism

The natural isomorphisms by which the radial diagrams act as identities and the operations of planar
arc diagrams are associative consist of one renaming of loops for every smoothing, or for every
family of smoothings.  Here the two laws are written out for morphisms.

## Main results

* `ComplementaryLemmas.PlanarMorphisms.exists_iso_radial`: the radial diagrams act as identities.
* `ComplementaryLemmas.PlanarMorphisms.exists_iso_subst`: the operations are associative.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ}

/-- A radial diagram acts as the identity, up to one renaming of loops for every smoothing. -/
theorem exists_iso_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) :
    ∃ a : ∀ X : Cob3l k, (D.toArcDiagram.smoothing fun _ => X.smoothing).Iso X.smoothing,
      ∀ {X Y : Cob3l k} (f : X ⟶ Y), D.toArcDiagram.coblMap D.planar (fun _ => f) ≫
        (renameLoops (a Y)).hom = (renameLoops (a X)).hom ≫ f := by
  refine ⟨fun X => (congrIso hD fun _ => X.smoothing).trans (ArcDiagram.radialIso X.smoothing),
    fun {X Y} f => ?_⟩
  have h := (planarRadialNatIso D hD).hom.naturality f
  rw [← Iso.app_hom, ← Iso.app_hom, planarRadialNatIso_app, planarRadialNatIso_app] at h
  exact h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {κ : ι → Type} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The operation of a diagram that is obtained by placing diagrams into the holes of a diagram is
the composite of their operations, up to one renaming of loops for every family of smoothings. -/
theorem exists_iso_subst {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F) :
    ∃ a : ∀ X : ∀ i j, Cob3l (ls i j),
        (F.toArcDiagram.smoothing fun c => (X (τ.symm c).1 (τ.symm c).2).smoothing).Iso
          (D.toArcDiagram.smoothing fun i => (E i).toArcDiagram.smoothing fun j =>
            (X i j).smoothing),
      ∀ {X Y : ∀ i j, Cob3l (ls i j)} (f : ∀ i j, X i j ⟶ Y i j),
        F.toArcDiagram.coblMap F.planar (fun c => f (τ.symm c).1 (τ.symm c).2) ≫
            (renameLoops (a Y)).hom =
          (renameLoops (a X)).hom ≫ D.toArcDiagram.coblMap D.planar fun i =>
            (E i).toArcDiagram.coblMap (E i).planar (f i) := by
  let O (X : ∀ i j, Cob3l (ls i j)) (x : Σ i, κ i) := (X x.1 x.2).smoothing
  refine ⟨fun X => (congrIso h.toArcDiagram_eq fun c => O X (τ.symm c)).trans
    ((ArcDiagram.reindexIso τ (D.toArcDiagram.subst fun i => (E i).toArcDiagram) (O X)).trans
      (substIso D.toArcDiagram D.planar (fun i => (E i).toArcDiagram) (fun i => (E i).planar)
        (O X)).symm), fun {X Y} f => ?_⟩
  have h' := (planarSubstNatIso h).hom.naturality (X := fun x => X x.1 x.2)
    (Y := fun x => Y x.1 x.2) fun x => f x.1 x.2
  rw [← Iso.app_hom, ← Iso.app_hom, planarSubstNatIso_app, planarSubstNatIso_app] at h'
  exact h'

end ComplementaryLemmas.PlanarMorphisms
