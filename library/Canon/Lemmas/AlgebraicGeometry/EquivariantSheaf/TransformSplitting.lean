/-
Splittings of transforms from splittings of convolutions.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition

/-!
# Splittings of transforms from splittings of convolutions

Since the transform of a convolution is the composite of the transforms, naturally in both kernels,
a morphism of kernels that is split after convolution with a kernel on either side has a transform
that is split after composition with the transform of that kernel.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isSplitEpi_whiskerLeft_fourierMukai`,
  `isSplitMono_whiskerLeft_fourierMukai`
* `AlgebraicGeometry.GradedRingDiagram.isSplitEpi_whiskerRight_fourierMukai`,
  `isSplitMono_whiskerRight_fourierMukai`
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The components at the values of a functor of a split epimorphism after it are split. -/
theorem isSplitEpi_app_obj {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D)
    {F F' : D ⥤ E} (f : F ⟶ F') [IsSplitEpi (Functor.whiskerLeft Φ f)] (A : C) :
    IsSplitEpi (f.app (Φ.obj A)) :=
  inferInstanceAs (IsSplitEpi (((evaluation _ _).obj A).map (Functor.whiskerLeft Φ f)))

/-- The images of the components of a split epimorphism before a functor are split. -/
theorem isSplitEpi_map_app {C D E : Type*} [Category C] [Category D] [Category E] {F F' : C ⥤ D}
    (f : F ⟶ F') (Φ : D ⥤ E) [IsSplitEpi (Functor.whiskerRight f Φ)] (A : C) :
    IsSplitEpi (Φ.map (f.app A)) :=
  inferInstanceAs (IsSplitEpi (((evaluation _ _).obj A).map (Functor.whiskerRight f Φ)))

/-- The components at the values of a functor of a split monomorphism after it are split. -/
theorem isSplitMono_app_obj {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D)
    {F F' : D ⥤ E} (f : F ⟶ F') [IsSplitMono (Functor.whiskerLeft Φ f)] (A : C) :
    IsSplitMono (f.app (Φ.obj A)) :=
  inferInstanceAs (IsSplitMono (((evaluation _ _).obj A).map (Functor.whiskerLeft Φ f)))

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {κ : Type} [LinearOrder κ]
  [Fintype κ] [Nonempty κ] {R : Type} [Preorder R]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Y : GradedRingDiagram {t : Finset κ // t.Nonempty}} {Z : GradedRingDiagram R}

section Left

variable {S S' : DerivedCategory (Y.prod Z).Modules} (f : S ⟶ S')
  (G : DerivedCategory (X.prod Y).Modules)

/-- The transform of a morphism after a transform, by the transform of the convolution. -/
theorem whiskerLeft_fourierMukai_eq :
    Functor.whiskerLeft ((fourierMukai X Y).obj G) ((fourierMukai Y Z).map f) =
      (fourierMukaiConvolutionObjIso X Y Z S G).inv ≫
        (fourierMukai X Z).map (((convolution X Y Z).map f).app G) ≫
          (fourierMukaiConvolutionObjIso X Y Z S' G).hom :=
  (Iso.eq_inv_comp _).2 (fourierMukaiConvolutionObjIso_naturality_left X Y Z f G).symm

/-- A morphism split mono after a kernel has transform split mono after its transform. -/
theorem isSplitMono_whiskerLeft_fourierMukai
    [IsSplitMono (((convolution X Y Z).map f).app G)] :
    IsSplitMono (Functor.whiskerLeft ((fourierMukai X Y).obj G) ((fourierMukai Y Z).map f)) := by
  rw [whiskerLeft_fourierMukai_eq]
  infer_instance

/-- A morphism split epi after a kernel has transform split epi after its transform. -/
theorem isSplitEpi_whiskerLeft_fourierMukai
    [IsSplitEpi (((convolution X Y Z).map f).app G)] :
    IsSplitEpi (Functor.whiskerLeft ((fourierMukai X Y).obj G) ((fourierMukai Y Z).map f)) := by
  rw [whiskerLeft_fourierMukai_eq]
  infer_instance

end Left

section Right

variable {G G' : DerivedCategory (X.prod Y).Modules} (g : G ⟶ G')
  (S : DerivedCategory (Y.prod Z).Modules)

/-- The transform of a morphism before a transform, by the transform of the convolution. -/
theorem whiskerRight_fourierMukai_eq :
    Functor.whiskerRight ((fourierMukai X Y).map g) ((fourierMukai Y Z).obj S) =
      (fourierMukaiConvolutionObjIso X Y Z S G).inv ≫
        (fourierMukai X Z).map (((convolution X Y Z).obj S).map g) ≫
          (fourierMukaiConvolutionObjIso X Y Z S G').hom :=
  (Iso.eq_inv_comp _).2 (fourierMukaiConvolutionObjIso_naturality_right X Y Z S g).symm

/-- A morphism split mono before a kernel has transform split mono before its transform. -/
theorem isSplitMono_whiskerRight_fourierMukai
    [IsSplitMono (((convolution X Y Z).obj S).map g)] :
    IsSplitMono (Functor.whiskerRight ((fourierMukai X Y).map g) ((fourierMukai Y Z).obj S)) := by
  rw [whiskerRight_fourierMukai_eq]
  infer_instance

/-- A morphism split epi before a kernel has transform split epi before its transform. -/
theorem isSplitEpi_whiskerRight_fourierMukai
    [IsSplitEpi (((convolution X Y Z).obj S).map g)] :
    IsSplitEpi (Functor.whiskerRight ((fourierMukai X Y).map g) ((fourierMukai Y Z).obj S)) := by
  rw [whiskerRight_fourierMukai_eq]
  infer_instance

end Right

end AlgebraicGeometry.GradedRingDiagram

end
