/-
Tests for Fourier–Mukai transforms and convolution on bounded derived categories.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.KernelTransform
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward.Sanity
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftTwist
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.KernelConvolutions
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.ProjectiveLineVariety
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LineBundleCoherent

/-!
# Tests for Fourier–Mukai transforms between bounded derived categories

The transform and the convolution are the functors of complexes of modules of the same name on
bounded complexes with coherent cohomology.  A twist or a shift of the kernel twists or shifts the
functor, and the kernel zero gives the functor zero.  The diagonals of the varieties `Y_n` are the
kernels of the identity, and the kernel `𝒪(k)` from the projective line to the point sends the
structure sheaf to the cohomology of `𝒪(k)`.  The transform of a convolution is the composite of the
transforms, and convolution is associative.
-/

noncomputable section

namespace FurtherTheory.EquivariantSheaf.KernelTransformSanity

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Pretriangulated

open FurtherNotions.CautisKamnitzer ZeroObject

variable {ι κ P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] [Preorder P] [Preorder Q]

section Transform

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothVariety Y]

/-- The transform as a functor of complexes of modules. -/
theorem nonempty_transform_toModules_iso (K : BoundedDerived (X.prod Y)) :
    Nonempty (transform K ⋙ toModules Y ≅
      toModules X ⋙ (fourierMukai X Y).obj ((toModules (X.prod Y)).obj K)) :=
  ⟨transformToModules K⟩

/-- A twist of the kernel is a twist of the transform. -/
theorem nonempty_transform_twist_iso (K : BoundedDerived (X.prod Y)) (k : ℤ)
    (F : BoundedDerived X) : Nonempty ((transform ((twist k).obj K)).obj F ≅
      (twist k).obj ((transform K).obj F)) :=
  ⟨(toModules Y).preimageIso <| (transformToModules _).app F ≪≫
    ((fourierMukai X Y).mapIso ((twistToModules k).app K)).app _ ≪≫
    (derivedPushforwardSnd X Y).mapIso (((derivedTensorTwistRightIso (X.prod Y) (-k)).app
      ((derivedPullback (Map.fst X Y)).obj ((toModules X).obj F))).app _) ≪≫
    (derivedTwistPushforwardSndIso (-k) X Y).app _ ≪≫
    (Y.derivedTwist (-k)).mapIso ((transformToModules K).app F).symm ≪≫
    ((twistToModules k).app _).symm⟩

/-- A shift of the kernel is a shift of the transform. -/
theorem nonempty_transform_shift_iso (K : BoundedDerived (X.prod Y)) (n : ℤ)
    (F : BoundedDerived X) : Nonempty ((transform (K⟦n⟧)).obj F ≅ ((transform K).obj F)⟦n⟧) :=
  ⟨(toModules Y).preimageIso <| (transformToModules _).app F ≪≫
    ((fourierMukai X Y).mapIso (((toModules _).commShiftIso n).app K)).app _ ≪≫
    ((((derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj
      ((toModules X).obj F)) ⋙ derivedPushforwardSnd X Y).commShiftIso n).app _) ≪≫
    (shiftFunctor _ n).mapIso ((transformToModules K).app F).symm ≪≫
    (((toModules Y).commShiftIso n).app _).symm⟩

/-- The transform of the zero kernel vanishes. -/
theorem isZero_transform_zero : IsZero (transform (0 : BoundedDerived (X.prod Y))) :=
  isZero_transform (isZero_zero _)

/-- The transform of the structure sheaf is the pushforward of the kernel. -/
def transformStructureSheafIso (K : BoundedDerived (X.prod Y)) :
    (toModules Y).obj ((transform K).obj (structureSheaf X)) ≅
      (derivedPushforwardSnd X Y).obj ((toModules (X.prod Y)).obj K) :=
  (toModules Y).mapIso ((pullback (Map.snd X Y)).rightAdjoint.mapIso
    ((tensor K).mapIso (pullbackUnitIso (Map.fst X Y)) ≪≫ tensorSymmIso _ K ≪≫
      tensorUnitIso.app K)) ≪≫ (rightAdjointToModules X Y).app K

end Transform

section ProjectiveLine

open ProjectiveLine PushforwardSanity

/-- The line bundle `O(k)` on the projective line as a kernel from the line to the point. -/
abbrev lineKernel (k : ℤ) : BoundedDerived (projectiveLine.prod point) :=
  ofSheaf (lineBundle k) (isCoherent_lineBundle k) 0 0

/-- The line is covered by two charts, so there is no cohomology from the degree two on. -/
theorem isZero_pushCohomology_of_two_le (M : (projectiveLine.prod point).Modules) {i : ℤ}
    (hi : 2 ≤ i) : IsZero (pushCohomology M i) := by
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  obtain ⟨e⟩ := pushCohomology_iso M q
  refine (ShortComplex.isZero_homology_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2
    (FinsetComplex.hom_ext _ fun s hs => ?_))).of_iso e
  have := s.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- **The transform of the structure sheaf of the projective line by `𝒪(k)`** is the cohomology of
`𝒪(k)`: the weights `0, …, k` in the degree zero and `k + 1, …, -1` in the degree one. -/
theorem nontrivial_transform_lineKernel_iff (k i j : ℤ) :
    Nontrivial (weightPart ((transform (lineKernel k)).obj (structureSheaf projectiveLine)) i
      (⟨PUnit.unit, j⟩ : point.Site)) ↔ i = 0 ∧ 0 ≤ j ∧ j ≤ k ∨ i = 1 ∧ k < j ∧ j < 0 := by
  obtain ⟨e⟩ := nonempty_weightPart_iso (transformStructureSheafIso (lineKernel k) ≪≫
    (derivedPushforwardSnd projectiveLine point).mapIso (ofSheafZeroIso _ _ 0)) i
      (⟨PUnit.unit, j⟩ : point.Site)
  refine e.toLinearEquiv.toEquiv.nontrivial_congr.trans ?_
  have key (h : IsZero (pushCohomology (lineBundle k) i)) :
      ¬ Nontrivial ((pushCohomology (lineBundle k) i).obj.obj (⟨PUnit.unit, j⟩ : point.Site)) :=
    not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero
      ((Linear.RightModule.valueAt ℂ (⟨PUnit.unit, j⟩ : point.Site)).map_isZero h))
  rcases lt_or_ge i 0 with hi | hi
  · exact iff_of_false (key (isZero_pushCohomology_of_neg _ hi)) (by omega)
  rcases lt_or_ge i 2 with hi' | hi'
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (nontrivial_pushforward_zero_iff k j).trans (by omega)
    · exact (nontrivial_pushforward_one_iff k j).trans (by omega)
  · exact iff_of_false (key (isZero_pushCohomology_of_two_le _ hi')) (by omega)

end ProjectiveLine

section Convolution

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram Q} [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z]

/-- The convolution as a functor of complexes of modules. -/
theorem nonempty_convolve_toModules_iso (L : BoundedDerived (Y.prod Z)) :
    Nonempty (convolve L ⋙ toModules (X.prod Z) ≅
      toModules (X.prod Y) ⋙ (convolution X Y Z).obj ((toModules (Y.prod Z)).obj L)) :=
  ⟨convolveToModules L⟩

/-- A twist of the kernel is a twist of the convolution. -/
theorem nonempty_convolve_twist_iso (L : BoundedDerived (Y.prod Z)) (k : ℤ)
    (K : BoundedDerived (X.prod Y)) : Nonempty ((convolve ((twist k).obj L)).obj K ≅
      (twist k).obj ((convolve L).obj K)) :=
  ⟨(toModules _).preimageIso <| (convolveToModules _).app K ≪≫
    ((convolution X Y Z).mapIso ((twistToModules k).app L)).app _ ≪≫
    ((convolutionTwistLeftIso X Y Z (-k)).app _).app _ ≪≫
    ((X.prod Z).derivedTwist (-k)).mapIso ((convolveToModules L).app K).symm ≪≫
    ((twistToModules k).app _).symm⟩

/-- A shift of the kernel is a shift of the convolution. -/
theorem nonempty_convolve_shift_iso (L : BoundedDerived (Y.prod Z)) (n : ℤ)
    (K : BoundedDerived (X.prod Y)) :
    Nonempty ((convolve (L⟦n⟧)).obj K ≅ ((convolve L).obj K)⟦n⟧) :=
  ⟨(toModules _).preimageIso <| (convolveToModules _).app K ≪≫
    ((convolution X Y Z).mapIso (((toModules _).commShiftIso n).app L)).app _ ≪≫
    (((convolution X Y Z).flip.obj _).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso ((convolveToModules L).app K).symm ≪≫
    (((toModules _).commShiftIso n).app _).symm⟩

/-- The convolution with the zero kernel vanishes. -/
theorem isZero_convolve_zero :
    IsZero (convolve (X := X) (0 : BoundedDerived (Y.prod Z))) :=
  isZero_convolve (isZero_zero _)

end Convolution

section Composition

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Y : GradedRingDiagram {s : Finset κ // s.Nonempty}} {Z : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothProjective Y] [IsSmoothVariety Z]

/-- **The transform of the convolution `L * K` is that of `K` followed by that of `L`.** -/
theorem nonempty_transform_convolve_iso (K : BoundedDerived (X.prod Y))
    (L : BoundedDerived (Y.prod Z)) :
    Nonempty (transform ((convolve L).obj K) ≅ transform K ⋙ transform L) :=
  ⟨transformConvolveIso K L⟩

/-- **Convolution is associative.** -/
theorem nonempty_convolve_convolve_iso {W : GradedRingDiagram P} [IsSmoothVariety W]
    (K : BoundedDerived (W.prod X)) (L : BoundedDerived (X.prod Y))
    (M : BoundedDerived (Y.prod Z)) :
    Nonempty ((convolve M).obj ((convolve L).obj K) ≅ (convolve ((convolve M).obj L)).obj K) :=
  ⟨convolveAssocIso K L M⟩

end Composition

section Diagonal

variable {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **The diagonal is the kernel of the identity.** -/
theorem nonempty_transform_diagonal_iso : Nonempty (transform (diagonal hb d w) ≅ 𝟭 _) :=
  ⟨transformDiagonalIso hb d w⟩

/-- **Convolution with the diagonal is the identity.** -/
theorem nonempty_convolve_diagonal_iso : Nonempty (convolve
    (X := CautisKamnitzer.chartDiagram hc d w) (diagonal hb d w) ≅ 𝟭 _) :=
  ⟨convolveDiagonalIso hb hc d w⟩

end Diagonal

end FurtherTheory.EquivariantSheaf.KernelTransformSanity

end
