/-
Morphisms between the smoothings of records that are put together.
-/
import Canon.Lemmas.BarNatan.Assembly.Assoc
import Canon.Lemmas.BarNatan.Assembly.StateCurves
import Canon.Lemmas.BarNatan.RenamingCoherence
import Canon.Lemmas.BarNatan.Union.DisjointHom

/-!
# Morphisms between the smoothings of records put together

An oriented planar arc diagram composes a morphism between smoothings of two records put together
from morphisms between the smoothings of the records in its holes.  Composing in two stages is
composing by the diagram with the inner diagrams placed into its holes.

## Main definitions and results

* `BarNatan.ArcDiagram.smoothingHom`: composed smoothings on morphisms.
* `BarNatan.OrientedPlanarArcCode.Assembly.entry`: the morphism composed from morphisms between the
  smoothings of the records in the holes.
* `BarNatan.OrientedPlanarArcCode.Assembly.entry_comp_entry`: it respects composition.
* `BarNatan.OrientedPlanarArcCode.Assembly.entry_assoc`: composing in two stages.
-/

open CategoryTheory

namespace BarNatan

/-- The product cobordism of a renaming of the loops, as a morphism. -/
noncomputable abbrev Smoothing.Iso.hom {k : ℕ} {O O' : Smoothing k} (φ : O.Iso O') :
    Cob3l.of O ⟶ Cob3l.of O' :=
  Cob3l.homMk (Cobordism.ofIso φ)

namespace Smoothing.Iso

variable {k : ℕ} {O O' O'' : Smoothing k}

theorem hom_comp_hom (φ : O.Iso O') (ψ : O'.Iso O'') : φ.hom ≫ ψ.hom = (φ.trans ψ).hom :=
  (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk (Cobordism.ofIso_trans φ ψ))

theorem hom_comp_symm_hom (φ : O.Iso O') : φ.hom ≫ φ.symm.hom = 𝟙 _ :=
  (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk (Cobordism.ofIso_comp_ofIso_symm φ))

theorem eq_of_comp_hom_eq (φ : O.Iso O') {X : Cob3l k} {f g : X ⟶ Cob3l.of O}
    (h : f ≫ φ.hom = g ≫ φ.hom) : f = g := by
  rw [← Category.comp_id f, ← φ.hom_comp_symm_hom, ← Category.assoc, h, Category.assoc,
    φ.hom_comp_symm_hom, Category.comp_id]

theorem symm_hom_comp_hom (φ : O.Iso O') : φ.symm.hom ≫ φ.hom = 𝟙 _ :=
  (Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk (Cobordism.ofIso_symm_comp_ofIso φ))

end Smoothing.Iso

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι] (D : ArcDiagram ι ks k)
  (hD : D.IsDrawable) {O O' O'' : ∀ i, Smoothing (ks i)}

/-- The morphism between composed smoothings that `D` composes from morphisms in its holes. -/
noncomputable def smoothingHom (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i)) :
    Cob3l.of (D.smoothing O) ⟶ Cob3l.of (D.smoothing O') :=
  D.coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i)) f

theorem smoothingHom_comp (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i))
    (g : ∀ i, Cob3l.of (O' i) ⟶ Cob3l.of (O'' i)) :
    D.smoothingHom hD (fun i => f i ≫ g i) = D.smoothingHom hD f ≫ D.smoothingHom hD g :=
  D.coblMap_comp hD f g

theorem smoothingHom_hom (φ : ∀ i, (O i).Iso (O' i)) :
    D.smoothingHom hD (fun i => (φ i).hom) = (D.mapIso φ).hom :=
  (D.coblMap_homMk hD _).trans (congrArg Cob3l.homMk (D.map_ofIso hD φ))

theorem smoothingHom_eq_zero (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i)) (i : ι) (h : f i = 0) :
    D.smoothingHom hD f = 0 :=
  (D.isSlotAdditive_coblOp hD).map_eq_zero _ i h

theorem smoothingHom_zsmul (c : ι → ℤ) (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i)) :
    D.smoothingHom hD (fun i => c i • f i) = (∏ i, c i) • D.smoothingHom hD f :=
  (D.isSlotAdditive_coblOp hD).map_zsmul c f

end ArcDiagram

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s}

namespace Assembly

variable {V V' V'' : ∀ i, OrientedTangleDiagram (ss i)} {U U' U'' : OrientedTangleDiagram s}
  (A : D.Assembly V U) (A' : D.Assembly V' U') (A'' : D.Assembly V'' U'')
  {a : U.State} {a' : U'.State} {a'' : U''.State} {b : ∀ i, (V i).State} {b' : ∀ i, (V' i).State}
  {b'' : ∀ i, (V'' i).State} (h : ∀ x, a (A.cross x) = b x.1 x.2)
  (h' : ∀ x, a' (A'.cross x) = b' x.1 x.2) (h'' : ∀ x, a'' (A''.cross x) = b'' x.1 x.2)

/-- The morphism between smoothings of two records put together that `D` composes from morphisms
between the smoothings of the records in its holes. -/
noncomputable def entry (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) :
    Cob3l.of (U.smoothing a) ⟶ Cob3l.of (U'.smoothing a') :=
  (A.stateIso h).hom ≫ D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar f ≫
    (A'.stateIso h').symm.hom

theorem entry_comp_hom (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) :
    A.entry A' h h' f ≫ (A'.stateIso h').hom =
      (A.stateIso h).hom ≫ D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar f := by
  unfold entry
  rw [Category.assoc, Category.assoc, Smoothing.Iso.symm_hom_comp_hom, Category.comp_id]

theorem eq_entry {f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶ Cob3l.of ((V' i).smoothing (b' i))}
    {g : Cob3l.of (U.smoothing a) ⟶ Cob3l.of (U'.smoothing a')}
    (hg : g ≫ (A'.stateIso h').hom =
      (A.stateIso h).hom ≫ D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar f) :
    g = A.entry A' h h' f := by
  unfold entry
  rw [← Category.assoc, ← hg, Category.assoc, Smoothing.Iso.hom_comp_symm_hom, Category.comp_id]

theorem entry_comp_entry (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i)))
    (g : ∀ i, Cob3l.of ((V' i).smoothing (b' i)) ⟶ Cob3l.of ((V'' i).smoothing (b'' i))) :
    A.entry A' h h' f ≫ A'.entry A'' h' h'' g = A.entry A'' h h'' fun i => f i ≫ g i := by
  refine A.eq_entry A'' h h'' ?_
  rw [Category.assoc, entry_comp_hom, ← Category.assoc, entry_comp_hom, Category.assoc,
    smoothingHom_comp]

theorem entry_zsmul (c : ι → ℤ) (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) :
    A.entry A' h h' (fun i => c i • f i) = (∏ i, c i) • A.entry A' h h' f := by
  unfold entry
  rw [smoothingHom_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

end Assembly

section Assoc

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {P P' : ∀ x : Σ i, κ i, OrientedTangleDiagram (ts x.1 x.2)}
  {V V' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
  (A : D.Assembly V U) (B : ∀ i, (E i).Assembly (fun j => P ⟨i, j⟩) (V i))
  (A' : D.Assembly V' U') (B' : ∀ i, (E i).Assembly (fun j => P' ⟨i, j⟩) (V' i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι') {a : U.State} {a' : U'.State}
  {v : ∀ i, (V i).State} {v' : ∀ i, (V' i).State} {b : ∀ x, (P x).State} {b' : ∀ x, (P' x).State}
  (hA : ∀ x, a (A.cross x) = v x.1 x.2) (hA' : ∀ x, a' (A'.cross x) = v' x.1 x.2)
  (hB : ∀ i x, v i ((B i).cross x) = b ⟨i, x.1⟩ x.2)
  (hB' : ∀ i x, v' i ((B' i).cross x) = b' ⟨i, x.1⟩ x.2)

/-- The renaming of the loops from a smoothing composed by the diagram with the `E i` placed into
the holes of `D` to the smoothing composed in two stages. -/
noncomputable abbrev substRenaming (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))
    (O : ∀ x : Σ i, κ i, Smoothing (ts x.1 x.2).length) :
    ((substCode D E τ).toArcDiagram.smoothing fun c => O (τ.symm c)).Iso
      (D.toArcDiagram.smoothing fun i => (E i).toArcDiagram.smoothing fun j => O ⟨i, j⟩) :=
  D.toArcDiagram.nestRenaming (fun i => (E i).toArcDiagram) τ
    (PlanarArcCode.substLoopEquiv D.toPlanarArcCode fun i => (E i).toPlanarArcCode).symm
    D.toPlanarArcCode.planar (fun i => (E i).toPlanarArcCode.planar) O

include hA hB in
theorem Assembly.assoc_cross_eq (x : Σ c, Fin (P (τ.symm c)).numCrossings) :
    a ((A.assoc B τ).cross x) = b (τ.symm x.1) x.2 :=
  (hA _).trans (hB _ _)

/-- The two ways to compose a smoothing of a record put together in two stages agree. -/
theorem Assembly.assoc_stateIso :
    ((A.assoc B τ).stateIso (A.assoc_cross_eq B τ hA hB)).trans
        (substRenaming τ D E fun x => (P x).smoothing (b x)) =
      (A.stateIso hA).trans (D.toArcDiagram.mapIso fun i => (B i).stateIso (hB i)) := by
  refine A.iso_ext (fun c => ?_) fun i c => ?_
  · rw [Smoothing.Iso.curve_trans, Smoothing.Iso.curve_trans, A.stateIso_outer,
      ← A.assoc_outer_outer B τ, (A.assoc B τ).stateIso_outer]
    exact (D.toArcDiagram.nestRenaming_outer _ τ _ _ _ _ c).trans
      (D.toArcDiagram.mapIso_outer _ _ c).symm
  · rw [Smoothing.Iso.curve_trans, Smoothing.Iso.curve_trans, A.stateIso_inner]
    refine Eq.trans ?_ (D.toArcDiagram.mapIso_inner _ _ i _).symm
    rcases (B i).isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨j, c⟩, rfl⟩
    · rw [(B i).stateIso_outer, ← A.assoc_outer_inner B τ, (A.assoc B τ).stateIso_outer]
      exact D.toArcDiagram.nestRenaming_middle (fun i => (E i).toArcDiagram) τ _ _ _
        (fun x => (P x).smoothing (b x)) i c
    · rw [(B i).stateIso_inner]
      have key : ∀ (x : Σ i, κ i) (c : (P x).Strand),
          (substRenaming τ D E fun x => (P x).smoothing (b x)).curve
            (((A.assoc B τ).stateIso (A.assoc_cross_eq B τ hA hB)).curve
              (U.stateCurve a (A.inner ⟨x.1, (B x.1).inner ⟨x.2, c⟩⟩))) =
          (D.toArcDiagram.smoothingJoint D.toPlanarArcCode.planar _).inner
            ⟨x.1, (partJoint (E x.1) fun j => b ⟨x.1, j⟩).inner
              ⟨x.2, (P x).stateCurve (b x) c⟩⟩ := by
        intro x c
        obtain ⟨y, rfl⟩ := τ.symm.surjective x
        exact (congrArg _ ((A.assoc B τ).stateIso_inner _ y c)).trans
          (D.toArcDiagram.nestRenaming_inner _ τ _ _ _ _ y _)
      exact key ⟨i, j⟩ c

theorem smoothingHom_comp_substRenaming {O O' : ∀ x : Σ i, κ i, Smoothing (ts x.1 x.2).length}
    (f : ∀ x, Cob3l.of (O x) ⟶ Cob3l.of (O' x)) :
    (substCode D E τ).toArcDiagram.smoothingHom (substCode D E τ).toPlanarArcCode.planar
        (fun c => f (τ.symm c)) ≫ (substRenaming τ D E O').hom =
      (substRenaming τ D E O).hom ≫ D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar fun i =>
        (E i).toArcDiagram.smoothingHom (E i).toPlanarArcCode.planar fun j => f ⟨i, j⟩ :=
  D.toArcDiagram.coblMap_comp_nestRenaming (fun i => (E i).toArcDiagram) τ _ _ _ f

/-- **Composing in two stages** is composing by the diagram with the inner diagrams placed into its
holes. -/
theorem Assembly.entry_assoc
    (f : ∀ x, Cob3l.of ((P x).smoothing (b x)) ⟶ Cob3l.of ((P' x).smoothing (b' x))) :
    A.entry A' hA hA' (fun i => (B i).entry (B' i) (hB i) (hB' i) fun j => f ⟨i, j⟩) =
      (A.assoc B τ).entry (A'.assoc B' τ) (A.assoc_cross_eq B τ hA hB)
        (A'.assoc_cross_eq B' τ hA' hB') fun c => f (τ.symm c) := by
  refine eq_entry _ _ _ _
    ((substRenaming τ D E fun x => (P' x).smoothing (b' x)).eq_of_comp_hom_eq ?_)
  rw [Category.assoc, Category.assoc, Smoothing.Iso.hom_comp_hom, A'.assoc_stateIso B' τ hA' hB',
    smoothingHom_comp_substRenaming, ← Category.assoc (Smoothing.Iso.hom _),
    Smoothing.Iso.hom_comp_hom, A.assoc_stateIso B τ hA hB, ← Smoothing.Iso.hom_comp_hom,
    ← Smoothing.Iso.hom_comp_hom, ← Category.assoc, entry_comp_hom, Category.assoc, Category.assoc,
    ← smoothingHom_hom D.toArcDiagram D.toPlanarArcCode.planar,
    ← smoothingHom_hom D.toArcDiagram D.toPlanarArcCode.planar, ← smoothingHom_comp,
    ← smoothingHom_comp]
  simp only [entry_comp_hom]

end Assoc

end OrientedPlanarArcCode

end BarNatan
