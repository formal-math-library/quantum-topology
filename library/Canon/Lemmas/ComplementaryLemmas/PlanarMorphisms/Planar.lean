/-
The planar algebra of the morphisms of the cobordism categories: the two laws for planar arc
diagrams, up to the names of loops.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.WiringAlgebra

/-!
# The two laws of a planar algebra, for the morphisms themselves

A planar arc diagram acts on the morphisms of the categories `Cob3l k` by the functor of its wiring
diagram.  The radial diagrams act as identities, and if `F` is the diagram obtained by placing
diagrams `E i` into the holes of `D`, the operation of `F` is the operation of `D` applied to the
results of the operations of the `E i`.  Both laws hold for all morphisms at once through cylinders
that rename the loops of smoothings and keep their arcs.

## Main results

* `ComplementaryLemmas.PlanarMorphisms.planarRadialNatIso`: the radial diagrams act as identities.
* `ComplementaryLemmas.PlanarMorphisms.planarSubstNatIso`: the operations are associative.
* `ComplementaryLemmas.PlanarMorphisms.planarRadialNatIso_app`,
  `ComplementaryLemmas.PlanarMorphisms.planarSubstNatIso_app`: the isomorphisms are renamings of loops.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- Equal wiring diagrams compose smoothings to the same smoothing. -/
def congrIso {A B : ArcDiagram ι ks k} (h : A = B) (O : ∀ i, Smoothing (ks i)) :
    (A.smoothing O).Iso (B.smoothing O) :=
  h ▸ Smoothing.Iso.refl (A.smoothing O)

/-- Equal wiring diagrams have the same operation. -/
noncomputable def congrNatIso {A B : ArcDiagram ι ks k} (h : A = B) (hA : A.IsDrawable)
    (hB : B.IsDrawable) : A.coblOp hA ≅ B.coblOp hB :=
  NatIso.ofComponents (fun X => renameLoops (congrIso h fun i => (X i).smoothing)) fun {X Y} f => by
    subst h
    change (A.coblOp hA).map f ≫ (renameLoops (Smoothing.Iso.refl _)).hom =
      (renameLoops (Smoothing.Iso.refl _)).hom ≫ (A.coblOp hA).map f
    rw [renameLoops_refl, renameLoops_refl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The radial diagrams act as identities** on the morphisms of `Cob3l k`. -/
noncomputable def planarRadialNatIso (R : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hR : R.toArcDiagram = ArcDiagram.radial k) :
    Functor.pi' (fun _ : Fin 1 => 𝟭 (Cob3l k)) ⋙ R.toArcDiagram.coblOp R.planar ≅ 𝟭 (Cob3l k) :=
  Functor.isoWhiskerLeft _ (congrNatIso hR R.planar (hR ▸ R.planar)) ≪≫ radialNatIso (hR ▸ R.planar)

/-- The isomorphism of the unit law renames loops and keeps the arcs. -/
theorem planarRadialNatIso_app (R : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hR : R.toArcDiagram = ArcDiagram.radial k) (X : Cob3l k) :
    (planarRadialNatIso R hR).app X = renameLoops
      ((congrIso hR fun _ => X.smoothing).trans (ArcDiagram.radialIso X.smoothing)) :=
  (renameLoops_trans _ _).symm

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- **The operations of planar arc diagrams on morphisms are associative**: if `F` is the diagram
obtained by placing the diagrams `E i` into the holes of `D`, the operation of `F` is the operation
of `D` applied to the results of the operations of the `E i`. -/
noncomputable def planarSubstNatIso {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F) :
    Functor.pi' (fun c => Pi.eval (fun x : Σ i, κ i => Cob3l (ls x.1 x.2)) (τ.symm c)) ⋙
        F.toArcDiagram.coblOp F.planar ≅
      D.toArcDiagram.coblNested D.planar (fun i => (E i).toArcDiagram) fun i => (E i).planar :=
  Functor.isoWhiskerLeft _
      (congrNatIso h.toArcDiagram_eq F.planar (h.toArcDiagram_eq ▸ F.planar)) ≪≫
    reindexNatIso τ (D.toArcDiagram.subst fun i => (E i).toArcDiagram)
      (D.planar.subst fun i => (E i).planar) (h.toArcDiagram_eq ▸ F.planar) ≪≫
    (substNatIso D.toArcDiagram D.planar (fun i => (E i).toArcDiagram) (fun i => (E i).planar)
      (D.planar.subst fun i => (E i).planar)).symm

/-- The isomorphism of the law of associativity renames loops and keeps the arcs. -/
theorem planarSubstNatIso_app {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F)
    (X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) :
    (planarSubstNatIso h).app X = renameLoops
      ((congrIso h.toArcDiagram_eq fun c => (X (τ.symm c)).smoothing).trans
        ((ArcDiagram.reindexIso τ (D.toArcDiagram.subst fun i => (E i).toArcDiagram)
          fun x => (X x).smoothing).trans
          (substIso D.toArcDiagram D.planar (fun i => (E i).toArcDiagram) (fun i => (E i).planar)
            fun x => (X x).smoothing).symm)) := by
  rw [renameLoops_trans, renameLoops_trans, renameLoops_symm]
  rfl

end ComplementaryLemmas.PlanarMorphisms
