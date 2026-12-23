import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle

/-!
# Frames on pullbacks, and vector bundles from frames

A module with frames around every point is a vector bundle. The pullback of a frame is a frame, so
pullbacks of vector bundles are vector bundles.

## Main results

* `ClassicalLanglands.CurveBridge.isFrame_of_isBasis`: a frame may be tested on a basis of opens.
* `ClassicalLanglands.CurveBridge.IsFrame.pullback`.
* `AlgebraicGeometry.Scheme.Modules.isVectorBundle_of_frames`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.pullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}

/-- The images of a basis form a basis of a base change. -/
theorem bijective_sum_smul {ι : Type} [Fintype ι] (hu : φ.IsBaseChangeMap u) {e : ι → M}
    (he : Function.Bijective fun a : ι → R => ∑ i, a i • e i) :
    Function.Bijective fun a : ι → S => ∑ i, a i • u (e i) := by
  classical
  let E : (ι → R) ≃ₗ[R] M := LinearEquiv.ofBijective (Fintype.linearCombination R e) <| by
    rwa [show ⇑(Fintype.linearCombination R e) = fun a : ι → R => ∑ i, a i • e i from
      funext fun a => Fintype.linearCombination_apply R e a]
  let c : M →+ (ι → S) :=
    { toFun := fun x i => φ (E.symm x i)
      map_zero' := funext fun i => by simp
      map_add' := fun x y => funext fun i => by simp }
  have hce : ∀ i, c (e i) = Pi.single i 1 := fun i => by
    have hEi : E.symm (e i) = Pi.single i 1 := E.injective (by simp [E])
    funext j
    change φ (E.symm (e i) j) = _
    rw [hEi]
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hc : φ.IsBaseChangeMap c :=
    ⟨fun r x => funext fun i => by simp [c], fun P _ _ v hv => by
    refine ⟨Fintype.linearCombination S fun i => v (e i), fun x => ?_,
      fun w hw => LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
    · conv_rhs => rw [← E.apply_symm_apply x]
      simp only [E, LinearEquiv.ofBijective_apply, Fintype.linearCombination_apply, map_sum, hv]
      rfl
    · have := hw (e i)
      rw [hce] at this
      simpa using this⟩
  obtain ⟨f, hf⟩ := hc.exists_linearEquiv hu
  have hfun : (fun a : ι → S => ∑ i, a i • u (e i)) = f := by
    funext a
    conv_rhs => rw [pi_eq_sum_univ' a]
    simp [map_sum, ← hf, hce]
  rw [hfun]
  exact f.bijective

end RingHom.IsBaseChangeMap

namespace ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- Combinations commute with restriction. -/
theorem res_frameMap (M : X.Modules) {ι : Type*} [Fintype ι] {U V W : X.Opens} (e : ι → Γ(M, U))
    (h : V ≤ U) (h' : W ≤ V) (a : ι → Γ(X, V)) :
    M.res h' (frameMap M e h a) =
      frameMap M e (h'.trans h) fun i => X.presheaf.map (homOfLE h').op (a i) := by
  simp only [frameMap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Scheme.Modules.res_smul h' (a i) _).trans
    (congrArg _ (Scheme.Modules.res_res h h' (e i)))

/-- A frame may be tested on a basis of the opens inside `U`. -/
theorem isFrame_of_isBasis {M : X.Modules} {ι : Type*} [Fintype ι] {U : X.Opens}
    {e : ι → Γ(M, U)}
    (h : ∀ x ∈ U, ∀ W : X.Opens, x ∈ W → ∃ (V : X.Opens) (hV : V ≤ U),
      x ∈ V ∧ V ≤ W ∧ Function.Bijective (frameMap M e hV)) :
    IsFrame M e := by
  have inj : ∀ (V : X.Opens) (hV : V ≤ U), Function.Injective (frameMap M e hV) :=
    fun V hV a b hab => funext fun i => TopCat.Presheaf.section_ext
      ⟨X.presheaf, X.IsSheaf⟩ V _ _ fun x hx => by
      obtain ⟨W, hWU, hxW, hWV, hW⟩ := h x (hV hx) V hx
      have h₁ := congrArg (M.res hWV) hab
      rw [res_frameMap, res_frameMap] at h₁
      have h₂ := congrArg (X.presheaf.germ W x hxW) (congrFun (hW.1 h₁) i)
      rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h₂
  refine fun V hV => ⟨inj V hV, fun s => ?_⟩
  choose W hWU hxW hWV hW using fun x : V => h x.1 (hV x.2) V x.2
  choose a ha using fun x => (hW x).2 (M.res (hWV x) s)
  let O : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
  have hglue : ∀ i, ∃ c : Γ(X, V), ∀ x, X.presheaf.map (homOfLE (hWV x)).op c = a x i := fun i => by
    obtain ⟨c, hc, -⟩ := O.existsUnique_gluing' W V (fun x => homOfLE (hWV x))
      (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) (fun x => a x i) fun x y => by
      refine congrFun (inj (W x ⊓ W y) (inf_le_left.trans (hWU x))
        (((res_frameMap M e (hWU x) inf_le_left (a x)).symm.trans ?_).trans
          (res_frameMap M e (hWU y) inf_le_right (a y)))) i
      rw [ha, ha, Scheme.Modules.res_res, Scheme.Modules.res_res]
    exact ⟨c, hc⟩
  choose c hc using hglue
  refine ⟨c, TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ V _ _ fun x hx => ?_⟩
  have h₁ : M.res (hWV ⟨x, hx⟩) (frameMap M e hV c) = M.res (hWV ⟨x, hx⟩) s := by
    rw [res_frameMap, funext fun i => hc i ⟨x, hx⟩]
    exact ha ⟨x, hx⟩
  have h₂ := congrArg (M.presheaf.germ (W ⟨x, hx⟩) x (hxW ⟨x, hx⟩)) h₁
  rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h₂

/-- The pullback of a frame of a quasi-coherent module is a frame. -/
theorem IsFrame.pullback (g : X ⟶ Y) {M : Y.Modules} [M.IsQuasicoherent] {ι : Type} [Fintype ι]
    {U : Y.Opens} {e : ι → Γ(M, U)} (he : IsFrame M e) :
    IsFrame ((Scheme.Modules.pullback g).obj M)
      fun i => Scheme.Modules.pullbackSectionHom g M (V := g ⁻¹ᵁ U) le_rfl (e i) := by
  refine isFrame_of_isBasis fun x hx W hxW => ?_
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ g ⁻¹ᵁ U' ⊓ W from ⟨hxU', hxW⟩)
      (g ⁻¹ᵁ U' ⊓ W).2
  have hVU' : V ≤ g ⁻¹ᵁ U' := fun y hy => (hVle hy).1
  have hU'le : U' ≤ U := hU'U
  refine ⟨V, hVU'.trans (g.preimage_mono hU'le), hxV, fun y hy => (hVle hy).2, ?_⟩
  have := (Scheme.Modules.isBaseChangeMap_pullbackSection g M hU' hV hVU').bijective_sum_smul
    (e := fun i => M.res hU'le (e i)) (he U' hU'le)
  convert this using 1
  funext a
  refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_
  exact (Scheme.Modules.res_pullbackSection M le_rfl _ (e i)).trans
    (Scheme.Modules.pullbackSection_res M hVU' hU'le (e i)).symm

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- A frame trivializes the restriction of the module to its open. -/
theorem exists_generatingSections_of_isFrame {M : X.Modules} {n : ℕ} {U : X.Opens} {e : Fin n → Γ(M, U)}
    (he : IsFrame M e) :
    ∃ σ : (SheafOfModules.over M U).GeneratingSections, IsIso σ.π ∧ Finite σ.I := by
  let N := SheafOfModules.over M U
  let s : ULift.{u} (Fin n) → N.sections := fun j =>
    PresheafOfModules.sectionsMk (fun W => (M.res (leOfHom W.unop.hom) (e j.down) :))
      fun W W' f => res_res (leOfHom W.unop.hom) (leOfHom f.unop.left) (e j.down)
  let φ := N.freeHomEquiv.symm s
  have hbij : ∀ W : (Over U)ᵒᵖ, Function.Bijective (φ.val.app W).hom := fun W => by
    have h₁ := bijective_sum_app_of_isIso
      (𝟙 (SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n)))) W.unop
    have h₂ : Function.Bijective fun a : ULift.{u} (Fin n) → Γ(X, W.unop.left) =>
        ∑ j, a j • M.res (leOfHom W.unop.hom) (e j.down) := by
      convert ((he W.unop.left (leOfHom W.unop.hom)).comp
        (Equiv.arrowCongr (Equiv.ulift (α := Fin n)) (Equiv.refl Γ(X, W.unop.left))).bijective)
        using 1
      funext a
      exact Fintype.sum_equiv Equiv.ulift _ _ fun j => rfl
    refine (Function.Bijective.of_comp_iff _ h₁).mp ?_
    refine (congrArg Function.Bijective (funext fun a => ?_)).mpr h₂
    refine (map_sum (φ.val.app W).hom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    have h3 : ((SheafOfModules.ιFree j ≫ φ).val.app W).hom (1 : Γ(X, W.unop.left)) =
        M.res (leOfHom W.unop.hom) (e j.down) :=
      congrArg (fun t : N.sections => t.val W) (congrFun (N.freeHomEquiv.apply_symm_apply s) j)
    rw [← h3]
    exact (congrArg _ (mul_one (show Γ(X, W.unop.left) from a j)).symm).trans
      (((SheafOfModules.ιFree j ≫ φ).val.app W).hom.map_smul (a j) (1 : Γ(X, W.unop.left)))
  have : IsIso φ := by
    have (W : (Over U)ᵒᵖ) : IsIso (φ.val.app W) := (ConcreteCategory.isIso_iff_bijective _).2 (hbij W)
    have : IsIso φ.val := (PresheafOfModules.isoMk (fun W => asIso (φ.val.app W))
      fun _ _ f => φ.val.naturality f).isIso_hom
    have : IsIso ((SheafOfModules.forget _).map φ) := this
    exact isIso_of_reflects_iso φ (SheafOfModules.forget _)
  have : Epi φ := inferInstance
  exact ⟨⟨_, s, this⟩, ‹IsIso φ›, inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩

/-- A module with frames around every point is a vector bundle. -/
theorem isVectorBundle_of_frames {M : X.Modules}
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (e : Fin n → Γ(M, U)), IsFrame M e) :
    M.IsVectorBundle := by
  choose U hxU n e he using h
  choose σ hσ hfin using fun x => exists_generatingSections_of_isFrame (he x)
  have hcov : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff (T := X) U).2 (top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
  let q : SheafOfModules.LocalGeneratorsData.{u} M :=
    { I := X, X := U, coversTop := hcov, generators := σ }
  exact ⟨q, { isIso := hσ }, { isFiniteType := fun x => { finite := hfin x } }⟩

/-- The pullback of a vector bundle is a vector bundle. -/
theorem IsVectorBundle.pullback (g : X ⟶ Y) {M : Y.Modules} (hM : M.IsVectorBundle) :
    ((Scheme.Modules.pullback g).obj M).IsVectorBundle := by
  have := hM.isQuasicoherent
  refine isVectorBundle_of_frames fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM (g x)
  exact ⟨g ⁻¹ᵁ U, hxU, n, _, he.pullback g⟩

end AlgebraicGeometry.Scheme.Modules
