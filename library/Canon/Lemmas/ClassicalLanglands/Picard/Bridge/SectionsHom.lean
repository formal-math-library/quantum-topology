import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization

/-!
# Maps of modules given by sections over affine opens

If the sections of `M` over the basic opens of an affine open `U` are localisations of `Γ(M, U)`,
then a linear map `Γ(M, U) → Γ(N, U)` has a unique extension to the opens inside `U`. Hence a
morphism out of such a module is given by compatible linear maps on two affine opens covering the
scheme and on their affine intersection.

## Main results

* `Scheme.Modules.hom_ext_of_sup_eq_top`: morphisms agreeing on the sections over two such opens
  are equal.
* `Scheme.Modules.exists_hom_of_sup_eq_top`: compatible linear maps come from a morphism.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

private lemma pow_res_inj {U D : X.Opens} (hD : D ≤ U) {f : Γ(X, U)} (hf : D ≤ X.basicOpen f)
    (n : ℕ) {a b : Γ(N, D)}
    (h : X.presheaf.map (homOfLE hD).op f ^ n • a = X.presheaf.map (homOfLE hD).op f ^ n • b) :
    a = b := by
  have hu : IsUnit (X.presheaf.map (homOfLE hD).op f) := by
    have h1 := (RingedSpace.isUnit_res_basicOpen X.toRingedSpace f).map
      (X.presheaf.map (homOfLE hf).op).hom
    convert! h1 using 1
    exact (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (X.basicOpen_le f)).op
      (homOfLE hf).op) f)
  exact ((hu.pow n).smul_left_cancel).1 h

/-- A section `y` of `N` is the image of a section `x` of `M` under a map of sections over `U`
when it is so after inverting every function on `U` whose basic open lies in the given open. -/
def IsImage {U : X.Opens} (φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) {W : X.Opens} (x : Γ(M, W))
    (y : Γ(N, W)) : Prop :=
  ∀ (f : Γ(X, U)) (hfW : X.basicOpen f ≤ W), ∃ (n : ℕ) (t : Γ(M, U)),
    M.res (X.basicOpen_le f) t =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • M.res hfW x ∧
      N.res (X.basicOpen_le f) (φ t) =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • N.res hfW y

section

variable {U : X.Opens} {φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)}

/-- On the sections over `U` the images are the values of the map. -/
theorem isImage_res {W : X.Opens} (hW : W ≤ U) (t : Γ(M, U)) :
    IsImage φ (M.res hW t) (N.res hW (φ t)) := fun f hfW ↦
  ⟨0, t, by rw [pow_zero, one_smul, res_res], by rw [pow_zero, one_smul, res_res]⟩

theorem IsImage.res {W W' : X.Opens} {x : Γ(M, W)} {y : Γ(N, W)} (h : IsImage φ x y)
    (hW : W' ≤ W) : IsImage φ (M.res hW x) (N.res hW y) := fun f hf ↦ by
  obtain ⟨n, t, ht, hy⟩ := h f (hf.trans hW)
  exact ⟨n, t, by rw [ht, res_res], by rw [hy, res_res]⟩

theorem IsImage.add {W : X.Opens} {x x' : Γ(M, W)} {y y' : Γ(N, W)} (h : IsImage φ x y)
    (h' : IsImage φ x' y') : IsImage φ (x + x') (y + y') := fun f hf ↦ by
  obtain ⟨n, t, ht, hy⟩ := h f hf
  obtain ⟨m, s, hs, hy'⟩ := h' f hf
  refine ⟨n + m, f ^ m • t + f ^ n • s, ?_, ?_⟩
  · simp only [Modules.res, map_add] at ht hs ⊢
    rw [M.map_smul, M.map_smul, ht, hs, map_pow, map_pow, smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm m n, ← smul_add]
  · rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [Modules.res, map_add] at hy hy' ⊢
    rw [N.map_smul, N.map_smul, hy, hy', map_pow, map_pow, smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm m n, ← smul_add]

theorem IsImage.smul (hU : IsAffineOpen U) {W : X.Opens} {x : Γ(M, W)} {y : Γ(N, W)}
    (h : IsImage φ x y) (r : Γ(X, W)) : IsImage φ (r • x) (r • y) := fun f hf ↦ by
  obtain ⟨n, t, ht, hy⟩ := h f hf
  let := hU.isLocalization_basicOpen f
  obtain ⟨m, a, hma⟩ := IsLocalization.Away.surj f (X.presheaf.map (homOfLE hf).op r)
  refine ⟨n + m, a • t, ?_, ?_⟩
  · rw [res_smul, res_smul, ht, smul_smul, smul_smul, pow_add, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    rw [mul_comm]
    exact hma.symm
  · rw [LinearMap.map_smul, res_smul, res_smul, hy, smul_smul, smul_smul, pow_add, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    rw [mul_comm]
    exact hma.symm

/-- A section has at most one image. -/
theorem IsImage.unique (hU : IsAffineOpen U) (hM : M.IsLocalizingOn U) {W : X.Opens} (hW : W ≤ U)
    {x : Γ(M, W)} {y y' : Γ(N, W)} (h : IsImage φ x y) (h' : IsImage φ x y') : y = y' := by
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun p hp ↦ ?_
  obtain ⟨f, hfW, hpf⟩ := hU.exists_basicOpen_le ⟨p, hp⟩ (hW hp)
  refine ⟨X.basicOpen f, hfW, hpf, ?_⟩
  obtain ⟨n, t, ht, hy⟩ := h f hfW
  obtain ⟨m, s, hs, hy'⟩ := h' f hfW
  obtain ⟨l, hl⟩ := hM.exists_torsion f (f ^ m • t - f ^ n • s) (by
    simp only [Modules.res, map_sub] at ht hs ⊢
    rw [M.map_smul, M.map_smul, ht, hs, map_pow, map_pow, smul_smul, smul_smul, ← pow_add,
      ← pow_add, add_comm, sub_self])
  have hl' := congr(N.res (X.basicOpen_le f) (φ $hl))
  simp only [smul_sub, smul_smul, ← pow_add, map_sub, LinearMap.map_smul, map_zero, Modules.res,
    N.map_smul, map_pow, sub_eq_zero] at hl' hy hy'
  rw [hy, hy', smul_smul, smul_smul, ← pow_add, ← pow_add, add_assoc, add_assoc, add_comm m n]
    at hl'
  exact pow_res_inj _ le_rfl _ hl'

/-- Every section has an image. -/
theorem exists_isImage (hU : IsAffineOpen U) (hM : M.IsLocalizingOn U) {W : X.Opens} (hW : W ≤ U)
    (x : Γ(M, W)) : ∃ y : Γ(N, W), IsImage φ x y := by
  let ι := {f : Γ(X, U) // X.basicOpen f ≤ W}
  choose n t ht using fun f : ι ↦ hM.exists_lift f.1 (M.res f.2 x)
  have hu : ∀ f : ι, IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f.1)).op f.1 ^ n f) := fun f ↦
    (RingedSpace.isUnit_res_basicOpen X.toRingedSpace f.1).pow _
  let z : ∀ f : ι, Γ(N, X.basicOpen f.1) := fun f ↦
    (↑(hu f).unit⁻¹ : Γ(X, X.basicOpen f.1)) • N.res (X.basicOpen_le f.1) (φ (t f))
  have hz : ∀ f : ι, IsImage φ (M.res f.2 x) (z f) := fun f g hg ↦ by
    have hgW : X.basicOpen g ≤ W := hg.trans f.2
    obtain ⟨m, s, hs⟩ := hM.exists_lift g (M.res hgW x)
    refine ⟨m, s, by rw [hs, res_res], ?_⟩
    obtain ⟨l, hl⟩ := hM.exists_torsion g (f.1 ^ n f • s - g ^ m • t f) (by
      have e := congr(M.res hg $(ht f))
      simp only [Modules.res, map_sub, M.map_smul, ← Functor.map_comp_apply, ← op_comp,
        homOfLE_comp, map_pow] at e hs ⊢
      rw [hs, e, smul_smul, smul_smul, mul_comm, sub_self])
    have hl' := congr(N.res (X.basicOpen_le g) (φ $hl))
    simp only [smul_sub, map_sub, LinearMap.map_smul, map_zero, Modules.res, N.map_smul,
      map_pow, sub_eq_zero] at hl'
    have hl'' := pow_res_inj _ le_rfl _ hl'
    have hzf : X.presheaf.map (homOfLE (X.basicOpen_le f.1)).op f.1 ^ n f • z f =
        N.res (X.basicOpen_le f.1) (φ (t f)) := by
      rw [smul_smul, (hu f).mul_val_inv, one_smul]
    have e := congr(N.res hg $hzf)
    simp only [Modules.res, N.map_smul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp,
      map_pow] at e
    refine pow_res_inj (f := f.1) (X.basicOpen_le g) hg (n f) ?_
    rw [hl'', smul_comm, ← e]
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (fun f : ι ↦ X.basicOpen f.1) W (fun f ↦ homOfLE f.2)
    (fun p hp ↦ by
      obtain ⟨f, hfW, hpf⟩ := hU.exists_basicOpen_le ⟨p, hp⟩ (hW hp)
      exact Opens.mem_iSup.2 ⟨⟨f, hfW⟩, hpf⟩)
    z fun f g ↦ IsImage.unique hU hM (inf_le_left.trans (X.basicOpen_le f.1))
      ((hz f).res inf_le_left) (by
        have h' := (hz g).res (inf_le_right : X.basicOpen f.1 ⊓ X.basicOpen g.1 ≤ _)
        rw [res_res] at h' ⊢
        exact h')
  refine ⟨y, fun f hf ↦ ?_⟩
  obtain ⟨m, s, hs, hy'⟩ := hz ⟨f, hf⟩ f le_rfl
  rw [res_res] at hs
  refine ⟨m, s, hs, ?_⟩
  rw [hy', res_self]
  exact congrArg _ (hy ⟨f, hf⟩).symm

end

/-- Two morphisms agreeing on the sections over an affine open on which the source localises agree
on the smaller opens. -/
theorem app_eq_of_app_eq {U : X.Opens} (hU : IsAffineOpen U) (hM : M.IsLocalizingOn U)
    {α β : M ⟶ N} (h : ∀ t, α.app U t = β.app U t) {W : X.Opens} (hW : W ≤ U) (x : Γ(M, W)) :
    α.app W x = β.app W x := by
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := α.app U, map_add' := map_add _, map_smul' := fun r t ↦ α.app_smul r t }
  have key : ∀ γ : M ⟶ N, (∀ t, γ.app U t = φ t) → IsImage φ x (γ.app W x) := fun γ hγ f hf ↦ by
    obtain ⟨n, t, ht⟩ := hM.exists_lift f (M.res hf x)
    refine ⟨n, t, ht, ?_⟩
    have nat : ∀ {V V' : X.Opens} (i : V' ≤ V) (z : Γ(M, V)),
        N.res i (γ.app V z) = γ.app V' (M.res i z) := fun i z ↦
      (ConcreteCategory.congr_hom (γ.mapPresheaf.naturality (homOfLE i).op) z).symm
    rw [← hγ, nat, ht, γ.app_smul, ← nat]
  exact IsImage.unique hU hM hW (key α fun _ ↦ rfl) (key β fun t ↦ (h t).symm)

/-- Morphisms agreeing on the sections over two affine opens covering the scheme are equal. -/
theorem hom_ext_of_sup_eq_top {U₀ U₁ : X.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hM₀ : M.IsLocalizingOn U₀) (hM₁ : M.IsLocalizingOn U₁) (hsup : U₀ ⊔ U₁ = ⊤) {α β : M ⟶ N}
    (e₀ : ∀ t, α.app U₀ t = β.app U₀ t) (e₁ : ∀ t, α.app U₁ t = β.app U₁ t) : α = β := by
  refine Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.ext fun x ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq₂ (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (homOfLE inf_le_left : W ⊓ U₀ ⟶ W) (homOfLE inf_le_left : W ⊓ U₁ ⟶ W)
    (by rw [← inf_sup_left, hsup, inf_top_eq]) _ _ ?_ ?_
  · refine ((ConcreteCategory.congr_hom (α.mapPresheaf.naturality _) x).symm.trans ?_).trans
      (ConcreteCategory.congr_hom (β.mapPresheaf.naturality _) x)
    exact app_eq_of_app_eq h₀ hM₀ e₀ inf_le_right _
  · refine ((ConcreteCategory.congr_hom (α.mapPresheaf.naturality _) x).symm.trans ?_).trans
      (ConcreteCategory.congr_hom (β.mapPresheaf.naturality _) x)
    exact app_eq_of_app_eq h₁ hM₁ e₁ inf_le_right _

/-- Linear maps on the sections over two affine opens covering the scheme and over their affine
intersection, commuting with restriction, come from a morphism. -/
theorem exists_hom_of_sup_eq_top {U₀ U₁ : X.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h : IsAffineOpen (U₀ ⊓ U₁)) (hM₀ : M.IsLocalizingOn U₀) (hM₁ : M.IsLocalizingOn U₁)
    (hM : M.IsLocalizingOn (U₀ ⊓ U₁)) (hsup : U₀ ⊔ U₁ = ⊤)
    (φ₀ : Γ(M, U₀) →ₗ[Γ(X, U₀)] Γ(N, U₀)) (φ₁ : Γ(M, U₁) →ₗ[Γ(X, U₁)] Γ(N, U₁))
    (φ : Γ(M, U₀ ⊓ U₁) →ₗ[Γ(X, U₀ ⊓ U₁)] Γ(N, U₀ ⊓ U₁))
    (hφ₀ : ∀ t, φ (M.res inf_le_left t) = N.res inf_le_left (φ₀ t))
    (hφ₁ : ∀ t, φ (M.res inf_le_right t) = N.res inf_le_right (φ₁ t)) :
    ∃ α : M ⟶ N, (∀ t, α.app U₀ t = φ₀ t) ∧ (∀ t, α.app U₁ t = φ₁ t) ∧
      ∀ t, α.app (U₀ ⊓ U₁) t = φ t := by
  choose y₀ hy₀ using fun (W : X.Opens) (hW : W ≤ U₀) ↦ exists_isImage (φ := φ₀) h₀ hM₀ hW
  choose y₁ hy₁ using fun (W : X.Opens) (hW : W ≤ U₁) ↦ exists_isImage (φ := φ₁) h₁ hM₁ hW
  have toφ : ∀ {V : X.Opens} (e : U₀ ⊓ U₁ ≤ V) (ψ : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)),
      IsAffineOpen V → M.IsLocalizingOn V → (∀ t, φ (M.res e t) = N.res e (ψ t)) →
      ∀ {W : X.Opens} {x : Γ(M, W)} {y : Γ(N, W)}, W ≤ U₀ ⊓ U₁ → IsImage ψ x y →
        IsImage φ x y := by
    intro V e ψ hV hMV hψ W x y hW hxy
    obtain ⟨y', hy'⟩ := exists_isImage (φ := φ) h hM hW x
    suffices IsImage ψ x y' by rwa [hxy.unique hV hMV (hW.trans e) this]
    intro f hf
    obtain ⟨n, t, ht, -⟩ := hxy f hf
    refine ⟨n, t, ht, ?_⟩
    have hfU : X.basicOpen f ≤ U₀ ⊓ U₁ := hf.trans hW
    have key := IsImage.unique h hM hfU (isImage_res (φ := φ) hfU (M.res e t)) <| by
      have := (hy'.res hf).smul h (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n)
      rwa [← ht, ← res_res e hfU] at this
    rwa [hψ, res_res] at key
  have compat : ∀ (W : X.Opens) (x : Γ(M, W)),
      N.res (inf_le_left : (W ⊓ U₀) ⊓ (W ⊓ U₁) ≤ W ⊓ U₀)
          (y₀ _ inf_le_right (M.res inf_le_left x)) =
        N.res inf_le_right (y₁ _ inf_le_right (M.res inf_le_left x)) := fun W x ↦ by
    have hle : (W ⊓ U₀) ⊓ (W ⊓ U₁) ≤ U₀ ⊓ U₁ := inf_le_inf inf_le_right inf_le_right
    refine IsImage.unique h hM hle
      (toφ inf_le_left φ₀ h₀ hM₀ hφ₀ hle ((hy₀ _ _ _).res inf_le_left)) ?_
    simpa only [res_res] using
      toφ inf_le_right φ₁ h₁ hM₁ hφ₁ hle
        ((hy₁ (W ⊓ U₁) inf_le_right (M.res inf_le_left x)).res inf_le_right)
  let O : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  have cover : ∀ W : X.Opens, W ≤ (W ⊓ U₀) ⊔ (W ⊓ U₁) := fun W ↦ by
    rw [← inf_sup_left, hsup, inf_top_eq]
  have glue : ∀ (W : X.Opens) (x : Γ(M, W)), ∃ y : Γ(N, W),
      N.res inf_le_left y = y₀ _ inf_le_right (M.res (inf_le_left : W ⊓ U₀ ≤ W) x) ∧
      N.res inf_le_left y = y₁ _ inf_le_right (M.res (inf_le_left : W ⊓ U₁ ≤ W) x) := by
    intro W x
    obtain ⟨y, hy⟩ := O.existsUnique_gluing' (![W ⊓ U₀, W ⊓ U₁] : Fin 2 → X.Opens) W
      (fun i ↦ homOfLE (by fin_cases i <;> exact inf_le_left))
      ((cover W).trans (sup_le (le_iSup (![W ⊓ U₀, W ⊓ U₁] : Fin 2 → X.Opens) 0)
        (le_iSup (![W ⊓ U₀, W ⊓ U₁] : Fin 2 → X.Opens) 1)))
      (fun i ↦ match i with
        | 0 => y₀ _ inf_le_right (M.res inf_le_left x)
        | 1 => y₁ _ inf_le_right (M.res inf_le_left x))
      (fun i j ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact compat W x
        · have := congr(N.res (inf_comm (W ⊓ U₁) (W ⊓ U₀)).le $(compat W x))
          rw [res_res, res_res] at this
          exact this.symm
        · rfl)
    exact ⟨y, hy.1 0, hy.1 1⟩
  choose y hy using glue
  have main : ∀ {W : X.Opens} (x : Γ(M, W)) (z : Γ(N, W)),
      IsImage φ₀ (M.res (inf_le_left : W ⊓ U₀ ≤ W) x) (N.res inf_le_left z) →
      IsImage φ₁ (M.res (inf_le_left : W ⊓ U₁ ≤ W) x) (N.res inf_le_left z) → y W x = z := by
    intro W x z z₀ z₁
    refine O.eq_of_locally_eq₂ (homOfLE inf_le_left : W ⊓ U₀ ⟶ W)
      (homOfLE inf_le_left : W ⊓ U₁ ⟶ W) (cover W) _ _ ?_ ?_
    · exact ((hy W x).1.trans ((hy₀ _ _ _).unique h₀ hM₀ inf_le_right z₀))
    · exact ((hy W x).2.trans ((hy₁ _ _ _).unique h₁ hM₁ inf_le_right z₁))
  have im₀ : ∀ {W : X.Opens} (x : Γ(M, W)),
      IsImage φ₀ (M.res (inf_le_left : W ⊓ U₀ ≤ W) x) (N.res inf_le_left (y W x)) := fun x ↦ by
    rw [(hy _ x).1]; exact hy₀ _ _ _
  have im₁ : ∀ {W : X.Opens} (x : Γ(M, W)),
      IsImage φ₁ (M.res (inf_le_left : W ⊓ U₁ ≤ W) x) (N.res inf_le_left (y W x)) := fun x ↦ by
    rw [(hy _ x).2]; exact hy₁ _ _ _
  let α : M ⟶ N :=
    ⟨{ app := fun W ↦ ModuleCat.ofHom (X := M.val.obj W) (Y := N.val.obj W)
        { toFun := fun x : Γ(M, W.unop) ↦ (show Γ(N, W.unop) from y W.unop x)
          map_add' := fun x x' : Γ(M, W.unop) ↦ main _ _
            (by convert! (im₀ x).add (im₀ x') using 1 <;> exact map_add _ _ _)
            (by convert! (im₁ x).add (im₁ x') using 1 <;> exact map_add _ _ _)
          map_smul' := fun (r : Γ(X, W.unop)) (x : Γ(M, W.unop)) ↦ main _ _
            (by convert! (im₀ x).smul h₀ _ using 1 <;> exact res_smul _ _ _)
            (by convert! (im₁ x).smul h₁ _ using 1 <;> exact res_smul _ _ _) }
       naturality := fun {W V} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun (x : Γ(M, W.unop)) ↦ by
        refine main (W := V.unop) (M.res i.unop.le x) (N.res i.unop.le (y W.unop x)) ?_ ?_
        · simpa only [res_res] using (im₀ x).res (inf_le_inf_right U₀ i.unop.le)
        · simpa only [res_res] using (im₁ x).res (inf_le_inf_right U₁ i.unop.le) }⟩
  refine ⟨α, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine IsImage.unique h₀ hM₀ le_rfl (x := M.res le_rfl t) (φ := φ₀) ?_ (isImage_res le_rfl t)
      |>.trans (res_self _)
    show IsImage _ _ (y _ t)
    simpa only [res_res, res_self] using (im₀ (W := U₀) t).res (le_inf le_rfl le_rfl)
  · refine IsImage.unique h₁ hM₁ le_rfl (x := M.res le_rfl t) (φ := φ₁) ?_ (isImage_res le_rfl t)
      |>.trans (res_self _)
    show IsImage _ _ (y _ t)
    simpa only [res_res, res_self] using (im₁ (W := U₁) t).res (le_inf le_rfl le_rfl)
  · refine IsImage.unique h hM le_rfl (x := M.res le_rfl t) (φ := φ) ?_ (isImage_res le_rfl t)
      |>.trans (res_self _)
    have := toφ inf_le_left φ₀ h₀ hM₀ hφ₀ le_rfl
      ((im₀ (W := U₀ ⊓ U₁) t).res (le_inf le_rfl inf_le_left))
    show IsImage _ _ (y _ t)
    simpa only [res_res, res_self] using this

end AlgebraicGeometry.Scheme.Modules
