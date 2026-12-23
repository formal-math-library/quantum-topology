import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree

/-!
# Locally free subsheaves of the structure sheaf of a curve

A locally free subsheaf of the structure sheaf has rank at most one, and on a smooth projective
curve over an algebraically closed field its determinant has degree at most zero.

## Main results

* `ClassicalLanglands.CurveBridge.rank_le_one_of_mono`.
* `ClassicalLanglands.CurveBridge.hasLineDegree_det_nonpos_of_mono`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Module Scheme.Modules

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {F : X.Modules} {r : ℕ}
  (i : F ⟶ structureModule X) [Mono i]

/-- The structure sheaf has frames. -/
theorem hasFrames_structureModule {X : Scheme.{u}} : HasFrames (structureModule X) := fun _ ↦
  ⟨⊤, trivial, 1, _, isFrame_one⟩

/-- A monomorphism to the structure sheaf is injective on generic fibres. -/
theorem fibreMap_injective_of_mono : Function.Injective (fibreMap i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [fibreMap_toFibre] at hv
  have hs : i.app U s = 0 :=
    toFibre_injective hasFrames_structureModule U (hv.trans (map_zero _).symm)
  rw [app_injective_of_mono i U (hs.trans (map_zero _).symm), map_zero]

include i in
/-- A locally free subsheaf of the structure sheaf has rank at most one. -/
theorem rank_le_one_of_mono (hF : IsLocallyFreeOfRank r F) : r ≤ 1 := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hF (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have := Module.Finite.of_basis (isFrame_one (X := X)).fibreBasis
  have h := LinearMap.finrank_le_finrank_of_injective (fibreMap_injective_of_mono i)
  rwa [finrank_eq_card_basis he.fibreBasis,
    finrank_eq_card_basis (isFrame_one (X := X)).fibreBasis, Fintype.card_fin, Fintype.card_fin]
    at h

variable {k : Type u} [Field k] [IsAlgClosed k]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

include i in
/-- **A locally free subsheaf of the structure sheaf of a curve has degree at most zero.** -/
theorem hasLineDegree_det_nonpos_of_mono (hF : IsLocallyFreeOfRank r F) {d : ℤ}
    (hd : (Scheme.Modules.det F r).HasLineDegree f d) : d ≤ 0 := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨_, _, -, hd⟩ := hd
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hF (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  let s : Γ(Scheme.Modules.det F r, U) := wedge (exteriorPower.ιMulti Γ(X, U) r e)
  have hts : (Scheme.Modules.det F r).IsTrivializingSection s := he.det.isTrivializingSection_single
  have hs : s ≠ 0 := fun h ↦ one_ne_zero (α := Γ(X, U)) ((hts U le_rfl).1 (show
    (1 : Γ(X, U)) • (Scheme.Modules.det F r).presheaf.map (homOfLE le_rfl).op s =
      (0 : Γ(X, U)) • (Scheme.Modules.det F r).presheaf.map (homOfLE le_rfl).op s by
    rw [h, map_zero, smul_zero, smul_zero]))
  rw [← hd U s hs, sectionDegree_eq_finsum_place f]
  have hone : ∀ x : X, Scheme.ord (1 : X.functionField) x = 0 := fun x ↦ by
    have := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField))
      (one_ne_zero (α := X.functionField))
    rw [one_mul] at this
    omega
  -- the order of the section in a frame at a point
  have key : ∀ (x : X) (V : X.Opens) [Nonempty V] (e' : Fin r → Γ(F, V)) (he' : IsFrame F e'),
      x ∈ V → (Scheme.Modules.det F r).orderAt s x =
        Scheme.ord (he'.fibreBasis.det he.fibreBasis) x := fun x V _ e' he' hxV ↦
    orderAt_eq_ord (hasFrames_det hF) he'.det.isTrivializingSection_single hxV
      (he'.fibreBasis.isUnit_det he.fibreBasis).ne_zero (toFibre_wedge_frame he' he)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (rank_le_one_of_mono i hF) with rfl | rfl
  · refine le_of_eq (finsum_eq_zero_of_forall_eq_zero fun P ↦ ?_)
    obtain ⟨V, hxV, e', he'⟩ := exists_frame_fin hF ((placeEquiv f).symm P : X)
    have : Nonempty V := ⟨⟨_, hxV⟩⟩
    rw [key _ V e' he' hxV, Basis.det_apply, Matrix.det_fin_zero, hone]
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let z : GenericFibre F →ₗ[X.functionField] X.functionField :=
    (isFrame_one (X := X)).fibreBasis.coord 0 ∘ₗ fibreMap i
  have hzinj : ∀ v, z v = 0 → v = 0 := fun v hv ↦ fibreMap_injective_of_mono i <| by
    rw [map_zero, ← (isFrame_one (X := X)).fibreBasis.sum_repr (fibreMap i v), Fin.sum_univ_one]
    exact (congrArg (· • _) hv).trans (zero_smul _ _)
  have hz : ∀ {V : X.Opens} [Nonempty V] (t : Γ(F, V)),
      z (toFibre F V t) = X.germToFunctionField V (show Γ(X, V) from i.app V t) := by
    intro V _ t
    obtain ⟨a, ha⟩ := ((isFrame_one (X := X)) V le_top).2 (i.app V t)
    have h1 : toFibre (structureModule X) V (i.app V t) =
        X.germToFunctionField V (a 0) • (isFrame_one (X := X)).fibreBasis 0 := by
      rw [IsFrame.fibreBasis_apply, ← ha, IsFrame.toFibre_frameMap le_top, Fin.sum_univ_one]
    have h2 : (show Γ(X, V) from i.app V t) = a 0 := by
      rw [← ha]
      simp [frameMap]
      exact (congrArg (a 0 * ·) (map_one (X.presheaf.map (homOfLE le_top).op).hom)).trans
        (mul_one _)
    rw [h2]
    change (isFrame_one (X := X)).fibreBasis.repr (fibreMap i (toFibre F V t)) 0 = _
    rw [fibreMap_toFibre, h1, _root_.map_smul, Basis.repr_self]
    simp
  let c := z (he.fibreBasis 0)
  have hc : c ≠ 0 := fun h ↦ he.fibreBasis.ne_zero 0 (hzinj _ h)
  have hle : ∀ P : Place k X.functionField,
      (Scheme.Modules.det F 1).orderAt s ((placeEquiv f).symm P : X) ≤ CurveField.ord P c := by
    intro P
    obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
    rw [Equiv.symm_apply_apply]
    obtain ⟨V, hxV, e', he'⟩ := exists_frame_fin hF (y : X)
    have : Nonempty V := ⟨⟨_, hxV⟩⟩
    let a : X.functionField := he'.fibreBasis.repr (he.fibreBasis 0) 0
    have hdet : he'.fibreBasis.det he.fibreBasis = a := by
      rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
    have hmul : c = a * z (he'.fibreBasis 0) := by
      change z (he.fibreBasis 0) = _
      conv_lhs => rw [← he'.fibreBasis.sum_repr (he.fibreBasis 0), Fin.sum_univ_one, _root_.map_smul]
      rfl
    have ha : a ≠ 0 := fun h ↦ hc (by rw [hmul, h, zero_mul])
    have hb : z (he'.fibreBasis 0) ≠ 0 := fun h ↦ he'.fibreBasis.ne_zero 0 (hzinj _ h)
    rw [key _ V e' he' hxV, hdet, ord_toPlace f y a, hmul]
    have hreg : 0 ≤ Scheme.ord (z (he'.fibreBasis 0)) (y : X) := by
      rw [IsFrame.fibreBasis_apply, hz]
      let g : Γ(X, V) := i.app V (e' 0)
      have hg : g ≠ 0 := fun h ↦ hb (by
        rw [IsFrame.fibreBasis_apply, hz]
        exact (congrArg _ h).trans (map_zero _))
      have := Scheme.ord_le_smul hxV hg (1 : X.functionField)
      rwa [hone, Algebra.smul_def, mul_one] at this
    rw [ord_toPlace f y] at hreg
    exact (le_add_of_nonneg_right hreg).trans (CurveField.ord_mul _ ha hb).ge
  have hfin : (Function.support fun P : Place k X.functionField ↦
      (Scheme.Modules.det F 1).orderAt s ((placeEquiv f).symm P : X)).Finite := by
    refine (((finite_compl_of_nonempty f U ⟨_, hx⟩).preimage
      (f := (Subtype.val : closedPoints X → X)) Subtype.val_injective.injOn).image
        (placeEquiv f)).subset fun P hP ↦ ⟨(placeEquiv f).symm P, ⟨trivial, fun hy ↦ hP ?_⟩,
          Equiv.apply_symm_apply _ _⟩
    show (Scheme.Modules.det F 1).orderAt s ((placeEquiv f).symm P : X) = 0
    rw [key _ U e he hy, Basis.det_self, hone]
  have hfin' : (Function.support fun P : Place k X.functionField ↦ CurveField.ord P c).Finite :=
    CurveField.finite_setOf_ord_ne_zero c
  rw [← CurveField.finsum_ord_eq_zero k c, finsum_eq_sum_of_support_subset _
      (s := (hfin.union hfin').toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := (hfin.union hfin').toFinset) (by simp)]
  exact Finset.sum_le_sum fun P _ ↦ hle P

end ClassicalLanglands.CurveBridge
