import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.Top
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.WeylGroup
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for the transfers
-/

namespace ComplementaryLemmas.TransferMapsSanity

open CategoryTheory OrthogonalGSpectrum OrthogonalSpectrum.ShiftBuild
open scoped Manifold ContDiff

section Involution

variable {K : Type} [Group K] [TopologicalSpace K] [LocallyCompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)

/-- The involution `-1` of `S^V` fixes the origin. -/
theorem sphereOrigin_comp_sphereNeg (Y : OrthogonalGSpectrum.{0} K) :
    (sphereOrigin ρ hρ).app Y ≫ (sphereNeg ρ hρ).app Y = (sphereOrigin ρ hρ).app Y :=
  gSpectrumHom_ext fun n y => congrArg (fun v : Fin m → ℝ =>
    (Quot.mk _ (y, (v : OnePoint (Fin m → ℝ))) : SmashLevel Y.obj.V m n)) neg_zero

/-- The involution `-1` of `S^V` is its own inverse. -/
theorem sphereNeg_comp_sphereNeg (Y : OrthogonalGSpectrum.{0} K) :
    (sphereNeg ρ hρ).app Y ≫ (sphereNeg ρ hρ).app Y = 𝟙 _ :=
  gSpectrumHom_ext fun n => Quot.ind fun ⟨y, v⟩ => congrArg (fun v : OnePoint (Fin m → ℝ) =>
    (Quot.mk _ (y, v) : SmashLevel Y.obj.V m n)) (by
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (neg_neg v))

end Involution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [CompactSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : CoordinateFree.GUniverse G U}

section Inverse

variable {H : Subgroup G} [CompactSpace H] (D : TransferData I 𝒰 H) (k : ℤ)
  (Y : OrthogonalGSpectrum.{0} H) [IsIso ((D.wirthmuller k).app Y)]

/-- The external transfer is inverse to the Wirthmüller map followed by the involution of `S^L`. -/
theorem wirthmuller_comp_externalTransfer : (D.wirthmuller k).app Y ≫
    (subgroupHomotopyGroup 𝒰 H k).map ((sphereNeg D.ρ D.continuous_ρ).app Y) ≫
      D.externalTransfer k Y = 𝟙 _ := by
  rw [TransferData.externalTransfer, ← Functor.map_comp_assoc, sphereNeg_comp_sphereNeg,
    CategoryTheory.Functor.map_id, Category.id_comp, IsIso.hom_inv_id]

end Inverse

section Top

instance : CompactSpace (⊤ : Subgroup G) := isCompact_iff_compactSpace.1 isCompact_univ

variable (X : OrthogonalGSpectrum.{0} G)

/-- The map `x ↦ [1, x]` from `X` to `G ⋉_G X`. -/
noncomputable def inducedTop : X ⟶ (induction ⊤).obj ((restrict (⊤ : Subgroup G)).obj X) :=
  let Y := (restrict (⊤ : Subgroup G)).obj X
  ObjectProperty.homMk
    ⟨{ f _ x := inductionMk (Y := Y) 1 x
       continuous_f n := (isQuotientMap_inductionMk (Y := Y) n).continuous.comp
         (continuous_const.prodMk continuous_id)
       f_base _ := rfl
       f_act _ _ _ := rfl
       f_σ _ _ _ _ _ _ := rfl },
     fun g => spectrumHom_ext fun _ x => (inductionMk_mul (Y := Y) 1 ⟨g, trivial⟩ x).symm.trans
       (congrArg (inductionMk (Y := Y) · x) ((one_mul g).trans (mul_one g).symm))⟩

theorem inducedTop_comp_counit :
    inducedTop X ≫ (inductionAdjunction (⊤ : Subgroup G)).counit.app X = 𝟙 X :=
  gSpectrumHom_ext fun _ x => one_smul G x

variable (D : TransferData I 𝒰 (⊤ : Subgroup G)) (k : ℤ)

theorem inducedTop_comp_collapse : (restrict ⊤).map (inducedTop X) ≫
    (collapse D.slice D.continuous_ρ).app ((restrict ⊤).obj X) =
      (sphereOrigin D.ρ D.continuous_ρ).app ((restrict ⊤).obj X) :=
  gSpectrumHom_ext fun n x => by
    have h := collapseLevel_tube D.slice ((restrict ⊤).obj X) (n := n) (l := 0) (by simp) 1 x
    rw [D.slice.s_zero, Subgroup.coe_one, mul_one, one_smul] at h
    exact h.trans (congrArg (fun v : Fin D.dim → ℝ => SmashProduct.mk (X.obj.V.base n)
      (.infty : OnePoint (Fin D.dim → ℝ)) x v) (smul_zero _))

/-- The transfer from `G` to `G` itself is the identity. -/
theorem restriction_comp_transfer [IsIso ((D.wirthmuller k).app ((restrict ⊤).obj X))] :
    (restriction 𝒰 ⊤ k).app X ≫ D.transfer k X = 𝟙 _ := by
  have h : (restriction 𝒰 ⊤ k).app X ≫ (subgroupHomotopyGroup 𝒰 ⊤ k).map
      ((sphereOrigin D.ρ D.continuous_ρ).app ((restrict ⊤).obj X)) =
        (homotopyGroup 𝒰 k).map (inducedTop X) ≫ (D.wirthmuller k).app ((restrict ⊤).obj X) := by
    rw [← inducedTop_comp_collapse, Functor.map_comp]
    exact ((restriction 𝒰 ⊤ k).naturality_assoc (inducedTop X) _).symm
  rw [TransferData.transfer, TransferData.dimensionShiftingTransfer, TransferData.externalTransfer,
    Category.assoc, ← Functor.map_comp_assoc, sphereOrigin_comp_sphereNeg, reassoc_of% h,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp, inducedTop_comp_counit,
    CategoryTheory.Functor.map_id]

/-- The transfer from `G` to `G` is the identity: the Wirthmüller map is an isomorphism there. -/
theorem exists_transfer_top (hD : D.dim = 0) :
    ∃ _ : IsIso ((D.wirthmuller k).app ((restrict ⊤).obj X)),
      (restriction 𝒰 ⊤ k).app X ≫ D.transfer k X = 𝟙 _ :=
  have := TransferMaps.isIso_wirthmuller_top D hD k ((restrict ⊤).obj X)
  ⟨this, restriction_comp_transfer X D k⟩

end Top

section Circle

variable {𝒱 : CoordinateFree.GUniverse Circle U}

/-- The Wirthmüller isomorphism for the finite subgroups of the circle: the transfers from these
subgroups exist. -/
theorem exists_isIso_wirthmuller (h : 𝒱.IsComplete) (s : ℕ+) :
    ∃ D : TransferData (𝓡 1) 𝒱 (powMonoidHom (s : ℕ) : Circle →* Circle).ker,
      ∀ k Y, IsIso ((D.wirthmuller k).app Y) :=
  ⟨TransferMaps.circleData s h, TransferMaps.isIso_wirthmuller_circleData s h⟩

/-- There are no transfers in a universe on which the circle acts trivially. -/
theorem isEmpty_transferData (h : 𝒱.IsTrivial) (H : Subgroup Circle) :
    IsEmpty (TransferData (𝓡 1) 𝒱 H) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨f, hf⟩ := D.complete ℂ rotation fun v => continuous_subtype_val.mul continuous_const
  have h1 := f.injective ((hf (Circle.exp Real.pi) 1).trans (h _ (f 1)))
  simp only [rotation_apply, Circle.coe_exp, Complex.exp_pi_mul_I, mul_one] at h1
  norm_num at h1

/-- The transfers from the finite subgroups of the circle to the circle vanish. -/
theorem transfer_eq_zero_of_fixed {H : Subgroup Circle} [CompactSpace H]
    (D : TransferData (𝓡 1) 𝒱 H) (hD : D.dim = 1) (hρ : D.ρ = 1) (k : ℤ)
    (X : OrthogonalGSpectrum.{0} Circle) [IsIso ((D.wirthmuller k).app ((restrict H).obj X))] :
    D.transfer k X = 0 :=
  TransferMaps.transfer_eq_zero D (v := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ⟨0, hD.symm ▸ one_pos⟩))
    (fun h => by rw [hρ]; exact Matrix.one_mulVec _) k X

end Circle

end ComplementaryLemmas.TransferMapsSanity
