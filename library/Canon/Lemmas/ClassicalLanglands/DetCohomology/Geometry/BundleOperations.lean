import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.RingTheory.BaseChangeMapExterior

/-!
# Tensor products, duals and exterior powers of vector bundles on affine opens

These operations preserve vector bundles, and over an affine open their sections are the tensor
product, the dual and the exterior power of the modules of sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.tensorObj`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.dual`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.det`.
* `AlgebraicGeometry.Scheme.Modules.bijective_tmulLinear`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.bijective_wedge`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.bijective_functionalsEval`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TensorProduct Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} {M : X.Modules} {ι : Type*} [Fintype ι] {U : X.Opens} {e : ι → Γ(M, U)}

/-- A frame gives a frame of each exterior power. -/
theorem IsFrame.exteriorPower {n : ℕ} {e : Fin n → Γ(M, U)} (he : IsFrame M e) (r : ℕ) :
    IsFrame (Scheme.Modules.det M r) fun t : Set.powersetCard (Fin n) r =>
      Scheme.Modules.wedge (_root_.exteriorPower.ιMulti_family Γ(X, U) r e t) := by
  refine isFrame_toSheafify
    (P := _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r)
    (e := fun t => _root_.exteriorPower.ιMulti_family Γ(X, U) r e t) fun V h => ?_
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp
    ((he.basis h).exteriorPower r).equivFun.symm.bijective
  refine Eq.trans (Basis.equivFun_symm_apply _ a) ?_
  refine Finset.sum_congr rfl fun t _ => congrArg (a t • ·) ?_
  refine (_root_.exteriorPower.basis_apply Γ(X, V) r (he.basis h) t).trans ?_
  refine Eq.trans ?_ (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val r
    (homOfLE h).op (e ∘ _)).symm
  exact congrArg (fun m => _root_.exteriorPower.ιMulti Γ(X, V) r m)
    (funext fun j => he.basis_apply h _)

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A module with finite frames around every point is a vector bundle. -/
theorem isVectorBundle_of_finite_frames (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (ι : Type)
      (_ : Fintype ι) (e : ι → Γ(M, U)), IsFrame M e) : M.IsVectorBundle :=
  isVectorBundle_of_frames fun x => by
    obtain ⟨U, hxU, ι, _, e, he⟩ := h x
    exact ⟨U, hxU, _, _, IsFrame.reindex he (Fintype.equivFin ι).symm⟩

/-- The tensor product of vector bundles is a vector bundle. -/
theorem IsVectorBundle.tensorObj (hM : M.IsVectorBundle) (hN : N.IsVectorBundle) :
    (Scheme.Modules.tensorObj M N).IsVectorBundle := by
  refine isVectorBundle_of_finite_frames fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM x
  obtain ⟨V, hxV, m, e', he'⟩ := exists_frame_of_isVectorBundle hN x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, _, inferInstance, _,
    (he.restrict inf_le_left).tmul (he'.restrict inf_le_right)⟩

/-- The dual of a vector bundle is a vector bundle. -/
theorem IsVectorBundle.dual (hM : M.IsVectorBundle) :
    (Scheme.Modules.dual M).IsVectorBundle := by
  refine isVectorBundle_of_finite_frames fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM x
  exact ⟨U, hxU, _, inferInstance, _, he.isFrame_dualFrame⟩

/-- The exterior powers of a vector bundle are vector bundles. -/
theorem IsVectorBundle.det (hM : M.IsVectorBundle) (r : ℕ) :
    (Scheme.Modules.det M r).IsVectorBundle := by
  refine isVectorBundle_of_finite_frames fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM x
  exact ⟨U, hxU, _, inferInstance, _, he.exteriorPower r⟩

/-- Over an affine open the sections of a tensor product of quasi-coherent modules are the tensor
product of the sections. -/
theorem bijective_tmulLinear [M.IsQuasicoherent] [N.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Bijective (tmulLinear M N U) := by
  refine (congrArg Function.Bijective (funext fun p => ?_)).mpr
    (bijective_tensorProductSection M N hU)
  exact toSheafify_app_eq (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val) U p

/-- The presheaf of exterior powers of the sections of a vector bundle localizes on affine
opens. -/
theorem IsVectorBundle.isLocalizingPresheaf_exteriorPower (hM : M.IsVectorBundle) (r : ℕ) :
    IsLocalizingPresheaf (_root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r) :=
  fun U hU f => by
    have := hM.isQuasicoherent
    have := hM.moduleFinite hU
    have := hM.projective hU
    refine (isBaseChangeMap_res_basicOpen M hU f).exteriorPower (fun a x => ?_) fun m => ?_
    · exact (_root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r).map_smul _ a x
    · exact _root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val r _ m

/-- Over an affine open the sections of an exterior power of a vector bundle are the exterior
power of the sections. -/
theorem IsVectorBundle.bijective_wedge (hM : M.IsVectorBundle) (r : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Bijective (wedge (M := M) (r := r) (U := U)) := by
  refine (congrArg Function.Bijective (funext fun p => ?_)).mpr
    (bijective_sheafificationSection (hM.isLocalizingPresheaf_exteriorPower r) hU)
  exact toSheafify_app_eq (_root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r) U p

/-- The value of a functional over `U` at the sections over `U`. -/
def functionalsEval (M : X.Modules) (U : X.Opens) :
    functionals M U →ₗ[Γ(X, U)] Module.Dual Γ(X, U) Γ(M, U) where
  toFun φ := φ.1 ⟨U, le_rfl⟩
  map_add' _ _ := rfl
  map_smul' r φ := LinearMap.ext fun m => by
    change resRing le_rfl r * φ.1 ⟨U, le_rfl⟩ m = r * φ.1 ⟨U, le_rfl⟩ m
    congr 1
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r

/-- The value of a restricted functional. -/
theorem functionalsEval_restrict {U V : X.Opens} (h : V ≤ U) (φ : functionals M U)
    (m : Γ(M, U)) :
    functionalsEval M V (restrictFunctionals h φ) (M.res h m) =
      resRing h (functionalsEval M U φ m) :=
  (φ.2 U V le_rfl h m).symm

/-- A functional over an open with a frame is determined freely by its values there. -/
theorem bijective_functionalsEval_of_isFrame {ι : Type*} [Fintype ι] {U : X.Opens}
    {e : ι → Γ(M, U)} (he : IsFrame M e) : Function.Bijective (functionalsEval M U) := by
  classical
  refine ⟨fun φ ψ h => Subtype.ext <| funext fun W => (he.basis W.2).ext fun j => ?_, fun ψ => ?_⟩
  · rw [he.basis_apply, ← φ.2 U W.1 le_rfl W.2, ← ψ.2 U W.1 le_rfl W.2]
    exact congrArg (resRing W.2) (LinearMap.congr_fun h (e j))
  · refine ⟨∑ i, ψ (e i) • he.dualFrame i, (he.basis le_rfl).ext fun j => ?_⟩
    have hj : he.basis le_rfl j = e j := (he.basis_apply le_rfl j).trans
      (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) (e j))
    rw [hj, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
    · rw [LinearMap.map_smul, LinearMap.smul_apply, ← hj, he.basis_apply]
      change _ * (he.dualFrame j).1 ⟨U, le_rfl⟩ _ = _
      rw [he.dualFrame_apply, if_pos rfl, mul_one]
    · rw [LinearMap.map_smul, LinearMap.smul_apply, ← hj, he.basis_apply]
      change _ * (he.dualFrame i).1 ⟨U, le_rfl⟩ _ = _
      rw [he.dualFrame_apply, if_neg (Ne.symm hi), mul_zero]

/-- Over an affine open the dual of a vector bundle has as sections the dual of the sections. -/
theorem IsVectorBundle.bijective_functionalsEval (hM : M.IsVectorBundle) {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Bijective (functionalsEval M U) := by
  have := hM.isQuasicoherent
  -- a basic open on which there is a frame
  let T := {g : Γ(X, U) // ∃ (V : X.Opens) (_ : X.basicOpen g ≤ V) (n : ℕ) (e : Fin n → Γ(M, V)),
    IsFrame M e}
  let W : T → X.Opens := fun g => X.basicOpen g.1
  have hWU : ∀ g, W g ≤ U := fun g => X.basicOpen_le g.1
  have hcov : U ≤ ⨆ g, W g := fun z hz => by
    obtain ⟨V, hzV, n, e, he⟩ := exists_frame_of_isVectorBundle hM z
    obtain ⟨g, hgV, hzg⟩ := hU.exists_basicOpen_le ⟨z, hzV⟩ hz
    exact Opens.mem_iSup.mpr ⟨⟨g, V, hgV, n, e, he⟩, hzg⟩
  have hbij : ∀ g, Function.Bijective (functionalsEval M (W g)) := fun g => by
    obtain ⟨V, h, n, e, he⟩ := g.2
    exact bijective_functionalsEval_of_isFrame (he.restrict h)
  -- a functional on a frame open is determined by the sections over `U`
  have hinj : ∀ g (V : X.Opens) (hVg : V ≤ W g) (_ : IsAffineOpen V)
      (φ φ' : functionals M V), (∀ m, functionalsEval M V φ (M.res (hVg.trans (hWU g)) m) =
        functionalsEval M V φ' (M.res (hVg.trans (hWU g)) m)) → φ = φ' := by
    intro g V hVg hV φ φ' h
    obtain ⟨V', hV', n, e, he⟩ := g.2
    refine (bijective_functionalsEval_of_isFrame (he.restrict (hVg.trans hV'))).1 ?_
    exact ((isBaseChangeMap_res M hU hV (hVg.trans (hWU g))).hom_ext h :)
  have hlift : ∀ (ψ : Module.Dual Γ(X, U) Γ(M, U)) g, ∃ φ : functionals M (W g),
      ∀ m, functionalsEval M (W g) φ (M.res (hWU g) m) = resRing (hWU g) (ψ m) := fun ψ g => by
    obtain ⟨w, hw, -⟩ := (isBaseChangeMap_res M hU (hU.basicOpen g.1) (hWU g)).existsUnique
      Γ(X, W g) ((resRing (hWU g)).toAddMonoidHom.comp ψ.toAddMonoidHom) fun r m => by
        change resRing _ (ψ (r • m)) = resRing _ r * resRing _ (ψ m)
        rw [LinearMap.map_smul, smul_eq_mul, map_mul]
    obtain ⟨φ, hφ⟩ := (hbij g).2 w
    exact ⟨φ, fun m => (LinearMap.congr_fun hφ _).trans (hw m)⟩
  let F : TopCat.Sheaf Ab.{u} X := ⟨_, (Scheme.Modules.dual M).isSheaf⟩
  refine ⟨fun φ φ' h => ?_, fun ψ => ?_⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' F W U (fun g => homOfLE (hWU g)) hcov φ φ' fun g => ?_
    exact hinj g (W g) le_rfl (hU.basicOpen g.1) (restrictFunctionals (hWU g) φ)
      (restrictFunctionals (hWU g) φ') fun m => by
      rw [functionalsEval_restrict, functionalsEval_restrict, h]
  · choose φ hφ using hlift ψ
    have hc : ∀ g g' : T, restrictFunctionals (inf_le_left : W g ⊓ W g' ≤ W g) (φ g) =
        restrictFunctionals (inf_le_right : W g ⊓ W g' ≤ W g') (φ g') := fun g g' => by
      have haff : IsAffineOpen (W g ⊓ W g') := by
        rw [show W g ⊓ W g' = X.basicOpen (g.1 * g'.1) from (X.basicOpen_mul _ _).symm]
        exact hU.basicOpen _
      refine hinj g _ inf_le_left haff _ _ fun m => ?_
      conv_lhs => rw [← res_res (hWU g) inf_le_left m, functionalsEval_restrict, hφ,
        resRing_resRing]
      rw [← res_res (hWU g') inf_le_right m, functionalsEval_restrict, hφ, resRing_resRing]
    let φ' : ∀ g, F.obj.obj (op (W g)) := φ
    obtain ⟨Φ, hΦ, -⟩ := F.existsUnique_gluing' W U (fun g => homOfLE (hWU g)) hcov φ'
      fun g g' => hc g g'
    refine ⟨Φ, LinearMap.ext fun m => ?_⟩
    let O : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
    refine O.eq_of_locally_eq' W U (fun g => homOfLE (hWU g)) hcov _ _ fun g => ?_
    have hΦg : restrictFunctionals (hWU g) (Φ : functionals M U) = φ g := hΦ g
    exact (functionalsEval_restrict (hWU g) Φ m).symm.trans
      ((congrArg (fun χ => functionalsEval M (W g) χ (M.res (hWU g) m)) hΦg).trans (hφ g m))

end AlgebraicGeometry.Scheme.Modules
