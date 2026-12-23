/-
The two kinks of a crossing on a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CurlConvolution
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelAssociativity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelForms
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ShiftTwistHomology

/-!
# The two kinks of a crossing on a cap

Since `Q` is the cap followed by the cup and the cup followed by the cap has the twisted diagonal in
degree minus one and the diagonal in degree one, `Q` on the cap has twists of the cap in these two
degrees.  The triangles of a crossing and the degrees of its two sheaves on the cap then identify
`O_Z` on the cap with `C[1]{-d}` and the twisted sheaf with `C[-1]{d}`.  So the kernels of the
crossings of types 3 and 4 absorb the cap below them.

## Main results

* `CautisKamnitzer.homology_capComponent_conv_capObject`
* `CautisKamnitzer.nonempty_crossingSheaf_conv_capObject_iso`,
  `CautisKamnitzer.nonempty_twistedCrossing_conv_capObject_iso`
* `CautisKamnitzer.nonempty_crossingKernel_conv_capKernel_iso`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  AlgebraicGeometry.GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram
  DerivedCategory

namespace CautisKamnitzer

open KernelCalculus

open Chain

section OneDegree

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- A sheaf in degree `j`, twisted, is its shift by `-j` and twist. -/
def singleTwistShiftIso (M : X.Modules) (j m : ℤ) :
    (singleFunctor X.Modules j).obj ((X.twist m).obj M) ≅
      (X.shiftTwist (-j) m).obj ((singleFunctor X.Modules 0).obj M) :=
  ((derivedTwistSingleIso X m j).app M).symm ≪≫ derivedTwistSingleShiftIso X M j m

/-- **An object with cohomology in one degree only**, there a twist of a sheaf, is a shift and twist
of the sheaf. -/
theorem nonempty_iso_shiftTwist_of_homology {K : DerivedCategory X.Modules} {M : X.Modules}
    {j m : ℤ} (hz : ∀ k, k ≠ j → IsZero ((homologyFunctor X.Modules k).obj K))
    (h : Nonempty ((homologyFunctor X.Modules j).obj K ≅ (X.twist m).obj M)) :
    Nonempty (K ≅ (X.shiftTwist (-j) m).obj ((singleFunctor X.Modules 0).obj M)) := by
  have : K.IsGE j := (isGE_iff K j).2 fun k hk => hz k hk.ne
  have : K.IsLE j := (isLE_iff K j).2 fun k hk => hz k hk.ne'
  obtain ⟨e⟩ := nonempty_iso_single_homology K j
  exact ⟨e ≪≫ (singleFunctor X.Modules j).mapIso h.some ≪≫ singleTwistShiftIso M j m⟩

/-- A shifted and twisted sheaf has no cohomology in other degrees. -/
theorem isZero_homology_shiftTwist_single (M : X.Modules) {j m k : ℤ} (hk : k ≠ j) :
    IsZero ((homologyFunctor X.Modules k).obj
      ((X.shiftTwist (-j) m).obj ((singleFunctor X.Modules 0).obj M))) := by
  refine isZero_homology_shiftTwist rfl ?_
  rcases hk.lt_or_gt with h | h
  · exact isZero_of_isGE _ 0 _ (show -j + k < 0 by omega)
  · exact isZero_of_isLE _ 0 _ (show 0 < -j + k by omega)

/-- The cohomology of a shifted and twisted sheaf. -/
def homologyShiftTwistSingleIso (M : X.Modules) (j m : ℤ) :
    (homologyFunctor X.Modules j).obj
        ((X.shiftTwist (-j) m).obj ((singleFunctor X.Modules 0).obj M)) ≅ (X.twist m).obj M :=
  (homologyShiftTwistIso (-j) m j 0 (by omega)).app _ ≪≫
    (X.twist m).mapIso ((singleFunctorCompHomologyFunctorIso X.Modules 0).app M)

end OneDegree

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The sheaf of the cap is coherent, in degree zero. -/
theorem isBoundedCoherent_capObject : isBoundedCoherent _ (capObject hn hn' d w i) :=
  isBoundedCoherent_singleFunctor (isCoherent_capSheaf hn' d w hn i) 0

/-- The diagonal of the longer chains fixes the cap. -/
theorem nonempty_diagonal_conv_capObject :
    Nonempty (kernelComp (inDegreeZero hn d w (diagonalSheaf hn d w)) (capObject hn hn' d w i) ≅
      capObject hn hn' d w i) := by
  let := wordOrder (n + 2)
  exact (congrArg (fun K => Nonempty (kernelComp K (capObject hn hn' d w i) ≅
    capObject hn hn' d w i)) (inDegreeZero_eq hn d w _)).mpr
      ⟨(convolutionDiagonalSheafRightIso hn d w (chartDiagram hn' d w)).app
        ⟨capObject hn hn' d w i, isBoundedCoherent_capObject hn hn' d w i⟩⟩

/-- The diagonal of the shorter chains fixes the cap. -/
theorem nonempty_capObject_conv_diagonal :
    Nonempty (kernelComp (capObject hn hn' d w i)
        ((singleFunctor _ 0).obj (diagonalSheaf hn' d w)) ≅ capObject hn hn' d w i) := by
  let := wordOrder n
  exact ⟨(convolutionDiagonalSheafLeftIso hn' d w (chartDiagram hn d w)).app
    ⟨capObject hn hn' d w i, isBoundedCoherent_capObject hn hn' d w i⟩⟩

include hn in
/-- The diagonal of the shorter chains is not zero, as the cap is not. -/
theorem not_isZero_diagonalSheaf : ¬ IsZero (diagonalSheaf hn' d w) := fun h => by
  obtain ⟨e⟩ := nonempty_capObject_conv_diagonal hn hn' d w (0 : Fin (n + 1))
  exact not_isZero_capObject (nonempty_capObject_conv_cupObject hn hn' d w 0)
    ((((kernelConvolution hn' hn' hn d w).obj _).map_isZero
      ((singleFunctor _ 0).map_isZero h)).of_iso e.symm)

/-- The cap after a twist of the diagonal in one degree. -/
theorem nonempty_capObject_conv_single (j m : ℤ) :
    Nonempty (kernelComp (capObject hn hn' d w i)
        ((singleFunctor _ j).obj ((((chartDiagram hn' d w).prod (chartDiagram hn' d w)).twist m).obj
          (diagonalSheaf hn' d w))) ≅
      (shiftTwist _ (-j) m).obj (capObject hn hn' d w i)) := by
  obtain ⟨e⟩ := nonempty_capObject_conv_diagonal hn hn' d w i
  exact ⟨((kernelConvolution hn' hn' hn d w).obj _).mapIso (singleTwistShiftIso _ j m) ≪≫
    kernelShiftTwistRightIso hn' hn' hn d w (-j) m _ _ ≪≫ (shiftTwist _ (-j) m).mapIso e⟩

/-- The cohomology of the cup after the cap at the same place. -/
theorem homology_cup_conv_cap :
    Nonempty ((homologyFunctor _ (-1)).obj
        (kernelComp (cupObject hn hn' d w i) (capObject hn hn' d w i)) ≅
        (((chartDiagram hn' d w).prod (chartDiagram hn' d w)).twist (-d)).obj
          (diagonalSheaf hn' d w)) ∧
      Nonempty ((homologyFunctor _ 1).obj
        (kernelComp (cupObject hn hn' d w i) (capObject hn hn' d w i)) ≅ diagonalSheaf hn' d w) ∧
      ∀ k : ℤ, k ≠ -1 → k ≠ 1 → IsZero ((homologyFunctor _ k).obj
        (kernelComp (cupObject hn hn' d w i) (capObject hn hn' d w i))) := by
  let := wordOrder (n + 2)
  have h : kernelComp (cupObject hn hn' d w i) (capObject hn hn' d w i) =
      cupCapConvolution hn hn' d w i := (kernelComp_eq _ _).trans
    (congr (congrArg (fun G => Functor.obj G)
        (congr rfl ((cupObject_eq hn hn' d w i).trans (congr rfl rfl))))
      ((capObject_eq hn hn' d w i).trans (congr rfl rfl)))
  exact h.symm ▸ homology_cupCapConvolution hn hn' d w i

/-- **`Q` on the cap** has the cap twisted by `-d` in degree minus one, the cap in degree one and no
other cohomology. -/
theorem homology_capComponent_conv_capObject :
    Nonempty ((homologyFunctor _ (-1)).obj
        (kernelComp (inDegreeZero hn d w (capComponentSheaf hn d w i)) (capObject hn hn' d w i)) ≅
          (((chartDiagram hn' d w).prod (chartDiagram hn d w)).twist (-d)).obj
            (capSheaf hn' d w hn i)) ∧
      Nonempty ((homologyFunctor _ 1).obj
        (kernelComp (inDegreeZero hn d w (capComponentSheaf hn d w i)) (capObject hn hn' d w i)) ≅
          capSheaf hn' d w hn i) ∧
      ∀ k : ℤ, k ≠ -1 → k ≠ 1 → IsZero ((homologyFunctor _ k).obj
        (kernelComp (inDegreeZero hn d w (capComponentSheaf hn d w i))
          (capObject hn hn' d w i))) := by
  obtain ⟨⟨a⟩, ⟨b⟩, hz⟩ := homology_cup_conv_cap hn hn' d w i
  obtain ⟨T, hT, h₂, ⟨e₁⟩, ⟨e₃⟩⟩ := exists_triangle_of_two_degrees
    (kernelComp (cupObject hn hn' d w i) (capObject hn hn' d w i))
    (show (-1 : ℤ) < 1 by omega) hz
  let G := (kernelConvolution hn' hn' hn d w).obj (capObject hn hn' d w i)
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn hn' d w i
  obtain ⟨as⟩ := nonempty_kernelComp_assoc (capObject hn hn' d w i) (cupObject hn hn' d w i)
    (capObject hn hn' d w i)
  let e₂ : kernelComp (inDegreeZero hn d w (capComponentSheaf hn d w i))
      (capObject hn hn' d w i) ≅ G.obj T.obj₂ :=
    ((kernelConvolution hn' hn hn d w).mapIso
        (((shiftTwistZeroIso _).app _).symm ≪≫ q.symm)).app _ ≪≫ as ≪≫
      G.mapIso (eqToIso h₂.symm)
  obtain ⟨c₁⟩ := nonempty_capObject_conv_single hn hn' d w i (-1) (-d)
  obtain ⟨c₃⟩ := nonempty_capObject_conv_single hn hn' d w i 1 0
  let f₁ : G.obj T.obj₁ ≅ (shiftTwist _ (-(-1)) (-d)).obj (capObject hn hn' d w i) :=
    G.mapIso (e₁ ≪≫ (singleFunctor _ (-1)).mapIso a) ≪≫ c₁
  let f₃ : G.obj T.obj₃ ≅ (shiftTwist _ (-1) 0).obj (capObject hn hn' d w i) :=
    G.mapIso (e₃ ≪≫ (singleFunctor _ 1).mapIso (b ≪≫ (twistZeroIso _).symm)) ≪≫ c₃
  have hT' := G.map_distinguished _ hT
  have z₁ {k : ℤ} (hk : k ≠ -1) : IsZero ((homologyFunctor _ k).obj (G.obj T.obj₁)) :=
    (isZero_homology_shiftTwist_single _ hk).of_iso ((homologyFunctor _ k).mapIso f₁)
  have z₃ {k : ℤ} (hk : k ≠ 1) : IsZero ((homologyFunctor _ k).obj (G.obj T.obj₃)) :=
    (isZero_homology_shiftTwist_single _ hk).of_iso ((homologyFunctor _ k).mapIso f₃)
  obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero hT' (z₃ (k := -1) (by omega)) (z₃ (by omega))
  obtain ⟨v⟩ := nonempty_homology_iso₃_of_isZero hT' (z₁ (k := 1) (by omega)) (z₁ (by omega))
  refine ⟨⟨(homologyFunctor _ (-1)).mapIso e₂ ≪≫ u.symm ≪≫
      (homologyFunctor _ (-1)).mapIso f₁ ≪≫ homologyShiftTwistSingleIso _ (-1) (-d)⟩,
    ⟨(homologyFunctor _ 1).mapIso e₂ ≪≫ v ≪≫ (homologyFunctor _ 1).mapIso f₃ ≪≫
      homologyShiftTwistSingleIso _ 1 0 ≪≫ twistZeroIso _⟩, fun k h h' => ?_⟩
  exact ((HomologySequence.exact₂ _ hT' k).isZero_X₂ ((z₁ h).eq_of_src _ _)
    ((z₃ h').eq_of_tgt _ _)).of_iso ((homologyFunctor _ k).mapIso e₂)

/-- The diagonal on the cap has cohomology in degree zero only. -/
theorem isZero_homology_diagonal_conv_capObject {k : ℤ} (hk : k ≠ 0) :
    IsZero ((homologyFunctor _ k).obj
      (kernelComp (inDegreeZero hn d w (diagonalSheaf hn d w)) (capObject hn hn' d w i))) := by
  obtain ⟨e⟩ := nonempty_diagonal_conv_capObject hn hn' d w i
  refine IsZero.of_iso ?_ ((homologyFunctor _ k).mapIso e)
  rcases hk.lt_or_gt with h | h
  · exact isZero_of_isGE _ 0 k h
  · exact isZero_of_isLE _ 0 k h

/-- **The kink of the kernel `O_Z`**: on the cap it is `C[1]{-d}`. -/
theorem nonempty_crossingSheaf_conv_capObject_iso :
    Nonempty (kernelComp (inDegreeZero hn d w (crossingSheaf d w hn i))
        (capObject hn hn' d w i) ≅
      (shiftTwist _ 1 (-d)).obj (capObject hn hn' d w i)) := by
  obtain ⟨j, p, δ, hT⟩ := exists_distTriang_crossing hn d w i
  let F := (kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i)
  obtain ⟨⟨a⟩, -, -⟩ := homology_capComponent_conv_capObject hn hn' d w i
  obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero (F.map_distinguished _ hT) (n := -1)
    (isZero_homology_diagonal_conv_capObject hn hn' d w i (by omega))
    (isZero_homology_diagonal_conv_capObject hn hn' d w i (by omega))
  exact nonempty_iso_shiftTwist_of_homology (j := -1)
    (fun k hk => isZero_homology_crossingSheaf_conv_capObject hn hn' d w i hk)
    ⟨u.symm ≪≫ a⟩

/-- **The kink of the twisted kernel**: on the cap it is `C[-1]{d}`. -/
theorem nonempty_twistedCrossing_conv_capObject_iso :
    Nonempty (kernelComp (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
        (capObject hn hn' d w i) ≅
      (shiftTwist _ (-1) d).obj (capObject hn hn' d w i)) := by
  obtain ⟨ι, π, δ, hT⟩ := exists_distTriang_twistedCrossing hn d w i
  let F := (kernelConvolution hn' hn hn d w).flip.obj (capObject hn hn' d w i)
  obtain ⟨-, ⟨b⟩, hz⟩ := homology_capComponent_conv_capObject hn hn' d w i
  have hd := fun k (hk : k ≠ 0) => isZero_homology_diagonal_conv_capObject hn hn' d w i hk
  have hQ (k : ℤ) : Nonempty ((homologyFunctor _ k).obj
      (kernelComp (inDegreeZero hn d w (normalisedCapComponent hn d w i))
        (capObject hn hn' d w i)) ≅
      (((chartDiagram hn' d w).prod (chartDiagram hn d w)).twist d).obj ((homologyFunctor _ k).obj
        (kernelComp (inDegreeZero hn d w (capComponentSheaf hn d w i))
          (capObject hn hn' d w i)))) := by
    have h : inDegreeZero hn d w (normalisedCapComponent hn d w i) = (singleFunctor _ 0).obj
        ((((chartDiagram hn d w).prod (chartDiagram hn d w)).twist d).obj
          (capComponentSheaf hn d w i)) := (inDegreeZero_eq hn d w _).trans (congr rfl rfl)
    rw [h, inDegreeZero_eq]
    exact nonempty_homology_kernelComp_twist_iso d (capComponentSheaf hn d w i)
      (capObject hn hn' d w i) k
  refine nonempty_iso_shiftTwist_of_homology (j := 1) (fun k hk => ?_) ?_
  · rcases hk.lt_or_gt with h | h
    · exact isZero_homology_normalisedTwistedCrossing_conv_capObject hn hn' d w i h
    · refine (HomologySequence.exact₂ _ (F.map_distinguished _ hT) k).isZero_X₂
        ((hd k (by omega)).eq_of_src _ _) (IsZero.eq_of_tgt ?_ _ _)
      exact ((((chartDiagram hn' d w).prod (chartDiagram hn d w)).twist d).map_isZero
        (hz k (by omega) (by omega))).of_iso (hQ k).some
  · obtain ⟨u⟩ := nonempty_homology_iso₃_of_isZero (F.map_distinguished _ hT) (n := 1)
      (hd 1 (by omega)) (hd (1 + 1) (by omega))
    exact ⟨u ≪≫ (hQ 1).some ≪≫ (GradedRingDiagram.twist _ d).mapIso b⟩

/-- **The crossings of types 3 and 4 absorb the cap below them.** -/
theorem nonempty_crossingKernel_conv_capKernel_iso (w : Fin 2 → ℤ) (l : Fin 4)
    (hl : l = 2 ∨ l = 3) :
    Nonempty (kernelComp (crossingKernel w hn l i) (capKernel w hn' hn i) ≅
      capKernel w hn' hn i) := by
  have key {s m : ℤ} {K : DerivedCategory (crossingProduct hn 2 w).Modules}
      (e : crossingKernel w hn l i ≅ (shiftTwist _ s m).obj K)
      (hK : Nonempty (kernelComp K (capObject hn hn' 2 w i) ≅
        (shiftTwist _ (-s) (-m)).obj (capObject hn hn' 2 w i))) :
      Nonempty (kernelComp (crossingKernel w hn l i) (capKernel w hn' hn i) ≅
        capKernel w hn' hn i) :=
    ⟨((kernelConvolution hn' hn hn 2 w).mapIso e).app _ ≪≫
      ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' i) ≪≫
      kernelShiftTwistLeftIso hn' hn hn 2 w s m K _ ≪≫
      (shiftTwist _ s m).mapIso (kernelShiftTwistRightIso hn' hn hn 2 w 0 _ K _) ≪≫
      (shiftTwistAddIso _ (zero_add s) rfl).app _ ≪≫ (shiftTwist _ s _).mapIso hK.some ≪≫
      (shiftTwistAddIso _ (neg_add_cancel s)
        (show -m + (-(i.val : ℤ) + m) = -(i.val : ℤ) by omega)).app _ ≪≫
      (capKernelIso w hn hn' i).symm⟩
  rcases hl with rfl | rfl
  · exact key (crossingKernelTwoIso w hn i)
      (nonempty_crossingSheaf_conv_capObject_iso hn hn' 2 w i)
  · exact key (crossingKernelThreeIso w hn i)
      (nonempty_twistedCrossing_conv_capObject_iso hn hn' 2 w i)

end CautisKamnitzer

end
