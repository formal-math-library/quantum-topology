import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointWeight
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators

/-!
# Normalised determinants over the point against one line bundle

Over the point, no line bundle trivialises both the normalised determinant of a representation on
which a rational point has determinant one and that of one on which its determinant is another.

## Main results

* `ClassicalLanglands.Bun.not_nonempty_iso_normalisedDet_point`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace WithConv ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y]

/-- An invertible module on a one-point scheme has a generating global section. -/
theorem IsInvertible.exists_isGenerator_top {M : Y.Modules} (hM : M.IsInvertible) :
    ∃ e : Γ(M, ⊤), IsGenerator M e := by
  obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator (Classical.arbitrary Y)
  obtain rfl := ClassicalLanglands.Bun.eq_top_of_mem hx
  exact ⟨e, he⟩

/-- An endomorphism of an invertible module on a one-point scheme is a multiplication. -/
theorem IsInvertible.exists_eq_scale {M : Y.Modules} (hM : M.IsInvertible) (φ : M ⟶ M) :
    ∃ c : Γ(Y, ⊤), φ = scale M c := by
  obtain ⟨e, he⟩ := hM.exists_isGenerator_top
  obtain ⟨c, hc⟩ := (he ⊤ le_rfl).2 (φ.app ⊤ e)
  refine ⟨c, hom_ext_of_generators (ι := PUnit.{1}) (V := fun _ => (⊤ : Y.Opens))
    (e := fun _ => e) iSup_const (fun _ => he) fun _ => ?_⟩
  refine hc.symm.trans ?_
  rw [scale_app]
  exact congrArg₂ (· • ·)
    (ConcreteCategory.congr_hom (Y.presheaf.map_id (Opposite.op (⊤ : Y.Opens))) c).symm
    (res_self _)

/-- On a one-point scheme an invertible factor can be cancelled from tensor products of maps. -/
theorem eq_of_tensorMap_eq {A B A' B' : Y.Modules} (hA : A.IsInvertible) (hB : B.IsInvertible)
    {a a' : A' ⟶ A} (ha : IsIso a) {b : B' ⟶ B} (hb : IsIso b)
    (h : tensorMap a' b = tensorMap a b) : a' = a := by
  have := tensorMap_isIso a b ha hb
  obtain ⟨c, hc⟩ := hA.exists_eq_scale (inv a ≫ a')
  have ea : a' = a ≫ scale A c := by rw [← hc, IsIso.hom_inv_id_assoc]
  have hs : scale (tensorObj A B) c = 𝟙 (tensorObj A B) := by
    rw [← cancel_epi (tensorMap a b), Category.comp_id]
    refine Eq.trans ?_ h
    rw [ea]
    conv_rhs => rw [← Category.comp_id b, tensorMap_comp]
    rw [← mul_one c, ← tensorMap_scale, scale_one B, mul_one]
  obtain ⟨U, hx, e, he⟩ := (hA.tensorObj hB).exists_frame (Classical.arbitrary Y)
  obtain rfl := ClassicalLanglands.Bun.eq_top_of_mem hx
  rw [ea, ClassicalLanglands.Bun.eq_one_of_scale_eq_id he hs, scale_one, Category.comp_id]

/-- On a one-point scheme an invertible first factor can be cancelled from tensor products. -/
theorem eq_of_tensorMap_eq_left {A B A' B' : Y.Modules} (hA : A.IsInvertible)
    (hB : B.IsInvertible) {a : A' ⟶ A} (ha : IsIso a) {b b' : B' ⟶ B} (hb : IsIso b)
    (h : tensorMap a b' = tensorMap a b) : b' = b := by
  have := tensorMap_isIso a b ha hb
  obtain ⟨c, hc⟩ := hB.exists_eq_scale (inv b ≫ b')
  have eb : b' = b ≫ scale B c := by rw [← hc, IsIso.hom_inv_id_assoc]
  have hs : scale (tensorObj A B) c = 𝟙 (tensorObj A B) := by
    rw [← cancel_epi (tensorMap a b), Category.comp_id]
    refine Eq.trans ?_ h
    rw [eb]
    conv_rhs => rw [← Category.comp_id a, tensorMap_comp]
    rw [← one_mul c, ← tensorMap_scale, scale_one A, one_mul]
  obtain ⟨U, hx, e, he⟩ := (hA.tensorObj hB).exists_frame (Classical.arbitrary Y)
  obtain rfl := ClassicalLanglands.Bun.eq_top_of_mem hx
  rw [eb, ClassicalLanglands.Bun.eq_one_of_scale_eq_id he hs, scale_one, Category.comp_id]

omit [Subsingleton Y] [Nonempty Y] in
/-- A module of rank one is invertible. -/
theorem IsLocallyFreeOfRank.isInvertible {M : Y.Modules} (hM : IsLocallyFreeOfRank 1 M) :
    M.IsInvertible :=
  isInvertible_of_frames fun x => by
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM x
    refine ⟨U, hx, e 0, ?_⟩
    rwa [show (fun _ : Fin 1 => e 0) = e from funext fun i => congrArg e (Subsingleton.elim _ _)]

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

instance : Nonempty (pointBase k).left := inferInstanceAs (Nonempty (PrimeSpectrum k))

/-- No line bundle trivialises both the normalised determinant of a representation on which a
rational point has determinant one and that of one on which it has another. -/
theorem not_nonempty_iso_normalisedDet_point
    {M : StackModule (Bun.toBase (C := pointCurve k)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))} (hM : M.IsLineBundle)
    (V W : FDComod.{u, u} k H) (g : WithConv (H →ₐ[k] k))
    (hV : LinearMap.det (pointOp V g) ≠ 1) (hW : LinearMap.det (pointOp W g) = 1)
    (eV : Nonempty (M.tensor (normalisedDet V (pointModule k)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))) :
    ¬ Nonempty (M.tensor (normalisedDet W (pointModule k)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) := by
  rintro ⟨αW⟩
  obtain ⟨αV⟩ := eV
  let y := pointFamily k H
  have : Subsingleton ((Bun.toBase (C := pointCurve k)).obj y).left :=
    inferInstanceAs (Subsingleton (pointBase k).left)
  have : Nonempty ((Bun.toBase (C := pointCurve k)).obj y).left :=
    inferInstanceAs (Nonempty (pointBase k).left)
  have hMy : (M.obj y).IsInvertible := (hM.isLocallyFree y).isInvertible
  have cancel : ∀ (N : StackModule (Bun.toBase (C := pointCurve k)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
      (_ : (N.obj y).IsInvertible),
      (M.tensor N ≅ StackModule.const _ (Scheme.Modules.structureModule
        (Spec (CommRingCat.of k)))) →
      Scheme.Modules.tensorMap (M.map (translate g)) (N.map (translate g)) =
        Scheme.Modules.tensorMap (M.map (𝟙 y)) (N.map (𝟙 y)) := by
    intro N hN α
    have hc : IsIso (α.hom.app y) := (StackModule.isoApp α y).isIso_hom
    have h : (M.tensor N).map (translate g) = (M.tensor N).map (𝟙 y) :=
      (cancel_mono (α.hom.app y)).1
        ((α.hom.naturality (translate g)).symm.trans (α.hom.naturality (𝟙 y)))
    have := hMy.isVectorBundle.isIso_tensorPullback
      (Bun.toBase.map (translate g)).left hN.isVectorBundle
    exact (cancel_epi (Scheme.Modules.tensorPullback (Bun.toBase.map (translate g)).left
      (M.obj y) (N.obj y))).1 h
  have hM₁ : M.map (translate g) = M.map (𝟙 y) := by
    have hN := isInvertible_normalisedDet_point (isLocallyFreeOfRank_pointModule k) W
      (pointFamily k H)
    have h := cancel _ hN αW
    rw [normalisedDet_map_translate_eq W g hW] at h
    exact Scheme.Modules.eq_of_tensorMap_eq hMy hN (M.isIso_map _) (StackModule.isIso_map _ _) h
  have hN := isInvertible_normalisedDet_point (isLocallyFreeOfRank_pointModule k) V (pointFamily k H)
  have h := cancel _ hN αV
  rw [hM₁] at h
  exact normalisedDet_map_translate_ne V g hV
    (Scheme.Modules.eq_of_tensorMap_eq_left hMy hN (M.isIso_map _) (StackModule.isIso_map _ _) h)

end ClassicalLanglands.Bun

end
