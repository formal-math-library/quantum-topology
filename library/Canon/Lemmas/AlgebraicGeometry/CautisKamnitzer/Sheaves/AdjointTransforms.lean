/-
The transforms of the kernels of a cap and of the shifted cups adjoint to it.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Amplitude.Cap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Amplitude.Cup
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.FlatCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointObjects
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftTwist

/-!
# The transforms of the kernels of a cap and of the shifted cups adjoint to it

The transform of a cap sends a sheaf to a sheaf, that of `U[-1]{1}` a sheaf in degree `n` to degrees
`n` to `n + 2` and that of `U[1]{-1}` to degrees `n - 2` to `n`; flat sheaves, which cover all
coherent ones, miss the lowest of these degrees.

## Main definitions and results

* `CautisKamnitzer.kernelTransformCompIso`: the transform of a composite kernel.
* `CautisKamnitzer.nonempty_fourierMukai_shiftTwist_diagonal_iso`
* `CautisKamnitzer.isZero_homology_fourierMukai_capKernel`,
  `CautisKamnitzer.isZero_homology_fourierMukai_rightAdjointKernel`,
  `CautisKamnitzer.isZero_homology_fourierMukai_leftAdjointKernel`
* `CautisKamnitzer.exists_cover_rightAdjointKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram AlgebraicGeometry.GradedRingDiagram

open KernelCalculus.StatementNotions (obj_eq_of_functorValue_eq)

open DerivedCategory (homologyFunctor singleFunctor)

namespace CautisKamnitzer

attribute [local instance] wordOrder

/-- The transform of a kernel isomorphic to `K[s]{m}` has no cohomology in a degree if that of `K`
has none in the moved degree. -/
theorem isZero_homology_fourierMukai_of_shiftTwist {ι : Type} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] {P : Type} [Preorder P] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram P} {K K' : DerivedCategory (X.prod Y).Modules} {s m j k : ℤ}
    (e : K' ≅ (shiftTwist _ s m).obj K) (h : s + j = k) {A : DerivedCategory X.Modules}
    (hA : IsZero ((homologyFunctor Y.Modules k).obj (((fourierMukai X Y).obj K).obj A))) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj K').obj A)) :=
  (isZero_homology_shiftTwist h hA).of_iso ((homologyFunctor Y.Modules j).mapIso
    (((fourierMukai X Y).mapIso e).app A ≪≫ fourierMukaiShiftTwistAppIso X Y K s m A))

/-- The same for a sheaf in degree zero, with the objects given up to equality. -/
theorem isZero_homology_fourierMukai_of_eq {ι : Type} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] {P : Type} [Preorder P] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram P} {M : (X.prod Y).Modules} {K K' : DerivedCategory (X.prod Y).Modules}
    {s m j k : ℤ} {A A' : DerivedCategory X.Modules}
    (hA : IsZero ((homologyFunctor Y.Modules k).obj
      (((fourierMukai X Y).obj (shiftedSheaf M 0 0)).obj A)))
    (hK : K = (singleFunctor (X.prod Y).Modules 0).obj M) (hAA' : A = A')
    (e : K' ≅ (shiftTwist _ s m).obj K) (h : s + j = k) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj K').obj A')) := by
  subst hK hAA'
  obtain ⟨f⟩ := nonempty_shiftedSheaf_zero_iso M
  exact isZero_homology_fourierMukai_of_shiftTwist (e ≪≫ (shiftTwist _ _ _).mapIso f.symm) h hA

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- **The transform of a composite kernel is the composite of the transforms**, on bounded coherent
objects. -/
def kernelTransformCompIso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
        (fourierMukai (chartDiagram ha 2 w) (chartDiagram hc 2 w)).obj (kernelComp K L) ≅
      (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
        (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj L ⋙
          (fourierMukai (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj K :=
  eqToIso (congrArg (fun T => (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
      (fourierMukai (chartDiagram ha 2 w) (chartDiagram hc 2 w)).obj T) (kernelComp_eq K L)) ≪≫
    Functor.isoWhiskerLeft _ (fourierMukaiConvolutionObjIso _ _ _ K L)

/-- **The transform of `O_Δ[s]{m}` shifts and twists bounded coherent objects.** -/
theorem nonempty_fourierMukai_shiftTwist_diagonal_iso {a : ℕ} (ha : a ≤ N) (s m : ℤ)
    (A : DerivedCategory (chartDiagram ha 2 w).Modules) (hA : isBoundedCoherent _ A) :
    Nonempty (((fourierMukai (chartDiagram ha 2 w) (chartDiagram ha 2 w)).obj
        ((shiftTwist _ s m).obj ((singleFunctor _ 0).obj (diagonalSheaf ha 2 w)))).obj A ≅
      (((chartDiagram ha 2 w).derivedTwist m).obj A)⟦s⟧) :=
  ⟨fourierMukaiShiftTwistAppIso _ _ _ s m A ≪≫
    (shiftTwist _ s m).mapIso ((fourierMukaiDiagonalSheafIso ha 2 w).app ⟨A, hA⟩) ≪≫
    (((chartDiagram ha 2 w).derivedTwist m).commShiftIso s).app A⟩

variable {n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The kernel of the right adjoint of a cap is bounded coherent. -/
theorem isBoundedCoherent_rightAdjointKernel :
    isBoundedCoherent _ (rightAdjointKernel w hn hn' i) :=
  isBoundedCoherent_derivedTwist
    (isBoundedCoherent_shift (isBoundedCoherent_cupKernel w hn hn' i) _) _

/-- The kernel of the left adjoint of a cap is bounded coherent. -/
theorem isBoundedCoherent_leftAdjointKernel :
    isBoundedCoherent _ (leftAdjointKernel w hn hn' i) :=
  isBoundedCoherent_derivedTwist
    (isBoundedCoherent_shift (isBoundedCoherent_cupKernel w hn hn' i) _) _

/-- The transform of a cap keeps bounded coherent objects. -/
theorem isBoundedCoherent_fourierMukai_capKernel
    (A : DerivedCategory (chartDiagram hn' 2 w).Modules)
    (hA : isBoundedCoherent _ A) :
    isBoundedCoherent _ (((fourierMukai (chartDiagram hn' 2 w) (chartDiagram hn 2 w)).obj
      (capKernel w hn' hn i)).obj A) :=
  isBoundedCoherent_fourierMukai hn' 2 w (isPolynomialLocalization_chartDiagram hn 2 w)
    (isBoundedCoherent_capKernel w hn' hn i) hA

/-- The transform of a kernel from `Y_{n+2}` to `Y_n` keeps bounded coherent objects. -/
theorem isBoundedCoherent_fourierMukai_of_kernel
    {K : DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn' 2 w)).Modules}
    (hK : isBoundedCoherent _ K) (B : DerivedCategory (chartDiagram hn 2 w).Modules)
    (hB : isBoundedCoherent _ B) :
    isBoundedCoherent _ (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj K).obj
      B) :=
  isBoundedCoherent_fourierMukai hn 2 w (isPolynomialLocalization_chartDiagram hn' 2 w) hK hB

/-- **The transform of a cap sends sheaves to sheaves.** -/
theorem isZero_homology_fourierMukai_capKernel (M : (chartDiagram hn' 2 w).Modules)
    (hM : IsCoherent M) (k j : ℤ) (hj : j ≠ k) :
    IsZero ((homologyFunctor (chartDiagram hn 2 w).Modules j).obj
      (((fourierMukai (chartDiagram hn' 2 w) (chartDiagram hn 2 w)).obj
        (capKernel w hn' hn i)).obj ((singleFunctor _ k).obj M))) := by
  exact isZero_homology_fourierMukai_of_eq
    (isZero_homology_fourierMukai_capSheaf hn' hn 2 w i M hM hj) (K := capObject hn hn' 2 w i)
    (obj_eq_of_functorValue_eq rfl) (obj_eq_of_functorValue_eq rfl)
    (capKernelIso w hn hn' i) (zero_add j)

/-- The transform of a shifted and twisted cup has no cohomology in a degree if that of the sheaf
of the cup has none in the moved degree. -/
theorem isZero_homology_fourierMukai_shiftTwist_cupKernel {s m j k : ℤ} (h : s + j = k)
    {A : DerivedCategory (chartDiagram hn 2 w).Modules}
    (hA : IsZero ((homologyFunctor (chartDiagram hn' 2 w).Modules k).obj
      (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
        (shiftedSheaf (cupSheaf hn' 2 w hn i) 0 0)).obj A))) :
    IsZero ((homologyFunctor (chartDiagram hn' 2 w).Modules j).obj
      (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
        ((shiftTwist _ s m).obj (cupKernel w hn hn' i))).obj A)) := by
  obtain ⟨e⟩ := nonempty_shiftedSheaf_zero_iso (cupSheaf hn' 2 w hn i)
  exact isZero_homology_fourierMukai_of_shiftTwist
    (shiftTwistCupKernelIso w hn hn' i rfl ≪≫ (shiftTwist _ _ _).mapIso e.symm) h hA

/-- **The transform of `U[-1]{1}` has amplitude `[0, 2]`.** -/
theorem isZero_homology_fourierMukai_rightAdjointKernel (M : (chartDiagram hn 2 w).Modules)
    (hM : IsCoherent M) (k j : ℤ) (hj : j < k ∨ k + 2 < j) :
    IsZero ((homologyFunctor (chartDiagram hn' 2 w).Modules j).obj
      (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
        (rightAdjointKernel w hn hn' i)).obj ((singleFunctor _ k).obj M))) :=
  isZero_homology_fourierMukai_shiftTwist_cupKernel w hn hn' i rfl
    (isZero_homology_fourierMukai_cupSheaf hn' hn 2 w i M hM (by omega))

/-- **The transform of `U[1]{-1}` has amplitude `[-2, 0]`.** -/
theorem isZero_homology_fourierMukai_leftAdjointKernel (M : (chartDiagram hn 2 w).Modules)
    (hM : IsCoherent M) (k j : ℤ) (hj : j < k - 2 ∨ k < j) :
    IsZero ((homologyFunctor (chartDiagram hn' 2 w).Modules j).obj
      (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
        (leftAdjointKernel w hn hn' i)).obj ((singleFunctor _ k).obj M))) :=
  isZero_homology_fourierMukai_shiftTwist_cupKernel w hn hn' i rfl
    (isZero_homology_fourierMukai_cupSheaf hn' hn 2 w i M hM (by omega))

/-- **Coherent sheaves are quotients of ones that `U[-1]{1}` moves to degrees one and two.** -/
theorem exists_cover_rightAdjointKernel (M : (chartDiagram hn 2 w).Modules) (hM : IsCoherent M) :
    ∃ (L : (chartDiagram hn 2 w).Modules) (f : L ⟶ M), IsCoherent L ∧ Epi f ∧
      ∀ k : ℤ, IsZero ((homologyFunctor (chartDiagram hn' 2 w).Modules k).obj
        (((fourierMukai (chartDiagram hn 2 w) (chartDiagram hn' 2 w)).obj
          (rightAdjointKernel w hn hn' i)).obj ((singleFunctor _ k).obj L))) := by
  obtain ⟨L, f, ⟨hL, hflat⟩, hf⟩ := exists_flat_cover hM
  exact ⟨L, f, hL, hf, fun k => isZero_homology_fourierMukai_shiftTwist_cupKernel w hn hn' i rfl
    (isZero_homology_fourierMukai_cupSheaf_of_flat hn' hn 2 w i L hL hflat (by omega))⟩

end CautisKamnitzer

end
