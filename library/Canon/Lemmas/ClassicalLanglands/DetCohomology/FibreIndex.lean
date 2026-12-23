import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The Euler characteristic of the fibres of a family is locally constant

Let `E` be a vector bundle on `X × S`, for a curve `X` over any field that is covered by two affine
charts.  Near every point of `S` the direct image of `E` is given by a complex of two finite free
modules, and stays so after every change of the base.  So near a point all fibres of `E` have the
same Euler characteristic: the difference of the ranks.

## Main results

* `DetCohomology.index_eq_of_quasiIso`: the index of a map does not change under maps that are
  bijective on kernels and cokernels.
* `AlgebraicGeometry.DetCohomology.exists_index_near`: the Euler characteristic near a point.
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace DetCohomology

section Index

variable {K F₀ F₁ M₀ M₁ : Type*} [Field K] [AddCommGroup F₀] [AddCommGroup F₁] [AddCommGroup M₀]
  [AddCommGroup M₁] [Module K F₀] [Module K F₁] [Module K M₀] [Module K M₁]

/-- The index of a linear map does not change under maps that are bijective on its kernel and its
cokernel. -/
theorem index_eq_of_quasiIso {δ : F₀ →ₗ[K] F₁} {D : M₀ →ₗ[K] M₁} (φ₀ : F₀ →ₗ[K] M₀)
    (φ₁ : F₁ →ₗ[K] M₁) (comm : ∀ x, D (φ₀ x) = φ₁ (δ x))
    (inj₀ : ∀ x, δ x = 0 → φ₀ x = 0 → x = 0) (surj₀ : ∀ m, D m = 0 → ∃ x, δ x = 0 ∧ φ₀ x = m)
    (inj₁ : ∀ y m, φ₁ y = D m → ∃ x, δ x = y) (surj₁ : ∀ m, ∃ y n, m = φ₁ y + D n) :
    D.index = δ.index := by
  have e₀ : Function.Bijective (φ₀.restrict (p := LinearMap.ker δ) (q := LinearMap.ker D)
      fun x hx => (comm x).trans ((congrArg φ₁ hx).trans (map_zero φ₁))) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (inj₀ x x.2 ?_), fun m => ?_⟩
    · exact congrArg Subtype.val hx
    · obtain ⟨x, hx, hm⟩ := surj₀ m m.2
      exact ⟨⟨x, hx⟩, Subtype.ext hm⟩
  have hle : LinearMap.range δ ≤ (LinearMap.range D).comap φ₁ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ₀ x, comm x⟩
  have e₁ : Function.Bijective ((LinearMap.range δ).mapQ (LinearMap.range D) φ₁ hle) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun m => ?_⟩
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
      obtain ⟨x, hx⟩ := inj₁ y m hm.symm
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, hx⟩
    · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      obtain ⟨y, n, rfl⟩ := surj₁ m
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      refine (Submodule.mapQ_apply _ _ _ _).trans ((Submodule.Quotient.eq _).2 ⟨-n, ?_⟩)
      rw [map_neg]
      abel
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    ← (LinearEquiv.ofBijective _ e₀).finrank_eq, ← (LinearEquiv.ofBijective _ e₁).finrank_eq]

end Index

/-- A map of modules over a ring that is a field has the index of each complex of finite free
modules that is quasi-isomorphic to it. -/
theorem Approx.IsQuis.index_eq {K R : Type u} [Field K] [CommRing R] (θ : K ≃+* R)
    {N₀ N₁ : Type v} [AddCommGroup N₀] [AddCommGroup N₁] [Module R N₀] [Module R N₁]
    {δ : N₀ →ₗ[R] N₁} {a : Approx δ} (ha : a.IsQuis) {M₀ M₁ : Type*} [AddCommGroup M₀]
    [AddCommGroup M₁] [Module K M₀] [Module K M₁] (D : M₀ →ₗ[K] M₁) (e₀ : N₀ ≃+ M₀)
    (e₁ : N₁ ≃+ M₁) (h₀ : ∀ c x, e₀ (θ c • x) = c • e₀ x) (h₁ : ∀ c x, e₁ (θ c • x) = c • e₁ x)
    (h : ∀ x, D (e₀ x) = e₁ (δ x)) : D.index = a.cx.rk₀ - a.cx.rk₁ := by
  let : Algebra K R := θ.toRingHom.toAlgebra
  have hθ : Module.finrank K R = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap K R) θ.bijective).finrank_eq.symm.trans
      (Module.finrank_self K)
  have : Module.Finite K R := .of_surjective (Algebra.linearMap K R) θ.surjective
  let φ₀ : (Fin a.cx.rk₀ → R) →ₗ[K] M₀ :=
    { toFun := fun x => e₀ (a.ψ₀ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => (congrArg e₀ (a.ψ₀.map_smul (θ c) x)).trans (h₀ c _) }
  let φ₁ : (Fin a.cx.rk₁ → R) →ₗ[K] M₁ :=
    { toFun := fun x => e₁ (a.ψ₁ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => (congrArg e₁ (a.ψ₁.map_smul (θ c) x)).trans (h₁ c _) }
  rw [index_eq_of_quasiIso (δ := (toLin' a.cx.d).restrictScalars K) φ₀ φ₁
    (fun x => (h _).trans (congrArg e₁ (a.comm x)))
    (fun x hx hx' => ha.inj₀ x hx (e₀.map_eq_zero_iff.1 hx')) (fun m hm => ?_) (fun y m hm => ?_)
    fun m => ?_, LinearMap.index_eq_of_finiteDimensional]
  · simp [Module.finrank_pi_fintype, hθ]
  · obtain ⟨x, hx, hxm⟩ := ha.surj₀ (e₀.symm m) (e₁.map_eq_zero_iff.1
      ((h _).symm.trans ((congrArg D (e₀.apply_symm_apply m)).trans hm)))
    exact ⟨x, hx, (congrArg e₀ hxm).trans (e₀.apply_symm_apply m)⟩
  · refine ha.inj₁ y (e₀.symm m) (e₁.injective ?_)
    rw [← h, e₀.apply_symm_apply]
    exact hm
  · obtain ⟨y, n, hy⟩ := ha.surj₁ (e₁.symm m)
    refine ⟨y, e₀ n, ?_⟩
    rw [h, ← e₁.apply_symm_apply m, hy, map_add]
    rfl

end DetCohomology

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology
open Scheme.Modules (sectionsModuleOver twoCechDiff)
open ClassicalLanglands.Picard (TwoChartCover)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

section FieldPoint

variable {K : Type u} [Field K] {b : Spec (.of K) ⟶ Spec (.of k)}
  {E : (Total f (Over.mk b)).Modules}

/-- A frame of the direct image over a point with values in a field gives the Euler
characteristic. -/
theorem Frame.IsQuasiIso.index_eq [IsSeparated f] [E.IsQuasicoherent]
    {a : Frame E (⊤ : (Over.mk b).left.Opens)} (ha : a.IsQuasiIso) {U₀ U₁ : X.affineOpens}
    (hcov : U₀.1 ⊔ U₁.1 = ⊤) :
    letI := sectionsModuleOver (pullback.snd f b) E
    (twoCechDiff (pullback.snd f b) E (box f (Over.mk b) U₀.1 ⊤) (box f (Over.mk b) U₁.1 ⊤)).index =
      a.rank₀ - a.rank₁ := by
  let := sectionsModuleOver (pullback.snd f b) E
  have hV : IsAffineOpen (⊤ : (Over.mk b).left.Opens) := isAffineOpen_top (Spec (.of K))
  have hq := ha.isQuis_approx.push (isQuis_toPair hV U₀ U₁ hcov)
  have e := box_inf (f := f) (S := Over.mk b) (V := ⊤) U₀.1 U₁.1
  let θ : K ≃+* Γ((Over.mk b).left, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hθ (U : X.Opens) (W : (Total f (Over.mk b)).Opens) (hW : W ≤ box f (Over.mk b) U ⊤) (c : K)
      (x : Γ(E, box f (Over.mk b) U ⊤)) : resSec E hW (θ c • x) =
        Scheme.Modules.baseToSections (pullback.snd f b) W c • resSec E hW x := by
    refine (E.map_smul (homOfLE hW) _ _).trans (congrArg (· • _) ?_)
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (pullback.snd f b) le_top
      (homOfLE hW).op) ((Scheme.ΓSpecIso (.of K)).inv c)
  have hres (U : X.Opens) (c : K) (x : Γ(E, box f (Over.mk b) U ⊤)) : θ c • x =
      Scheme.Modules.baseToSections (pullback.snd f b) (box f (Over.mk b) U ⊤) c • x := rfl
  exact hq.index_eq θ
    (twoCechDiff (pullback.snd f b) E (box f (Over.mk b) U₀.1 ⊤) (box f (Over.mk b) U₁.1 ⊤))
    (AddEquiv.refl _)
    { toFun := fun x => -resSec E e.ge x
      invFun := fun x => -resSec E e.le x
      left_inv := fun x => by
        change -resSec E e.le (-resSec E e.ge x) = x
        rw [map_neg, neg_neg, resSec_resSec]
        exact ConcreteCategory.congr_hom (E.presheaf.map_id _) x
      right_inv := fun x => by
        change -resSec E e.ge (-resSec E e.le x) = x
        rw [map_neg, neg_neg, resSec_resSec]
        exact ConcreteCategory.congr_hom (E.presheaf.map_id _) x
      map_add' := fun x y => by rw [map_add, neg_add] }
    (fun c x => Prod.ext (hres _ c x.1) (hres _ c x.2))
    (fun c x => (congrArg Neg.neg (hθ _ _ e.ge c x)).trans (smul_neg _ _).symm)
    fun x => by
      change E.res inf_le_left x.1 - E.res inf_le_right x.2 = -resSec E e.ge
        (resSec E (box_mono inf_le_right le_rfl) x.2 - resSec E (box_mono inf_le_left le_rfl) x.1)
      rw [map_sub, resSec_resSec, resSec_resSec, neg_sub]

end FieldPoint

/-- **The Euler characteristics of the fibres of a vector bundle agree near every point.** -/
theorem exists_index_near [IsIntegral X] [IsSeparated f] (C : TwoChartCover f)
    {S : Over (Spec (.of k))} {E : (Total f S).Modules} (hE : E.IsVectorBundle) (x : S.left) :
    ∃ (W : S.left.Opens) (c : ℤ), x ∈ W ∧ ∀ (K : Type u) [Field K]
      (b : Spec (.of K) ⟶ Spec (.of k)) (s : Over.mk b ⟶ S), ⊤ ≤ s.left ⁻¹ᵁ W →
        letI := sectionsModuleOver (pullback.snd f b)
          ((Scheme.Modules.pullback (totalMap f s)).obj E)
        (twoCechDiff (pullback.snd f b) ((Scheme.Modules.pullback (totalMap f s)).obj E)
          (box f (Over.mk b) C.U₀ ⊤) (box f (Over.mk b) C.U₁ ⊤)).index = c := by
  obtain ⟨W, hx, ⟨a⟩⟩ := exists_resolution_nhds C hE x
  refine ⟨W.1, a.rank₀ - a.rank₁, hx, fun K _ b s h => ?_⟩
  have := (Scheme.Modules.IsVectorBundle.pullback (totalMap f s) hE).isQuasicoherent
  exact (isQuasiIso_pullback_resolution C hE s W a ⟨⊤, isAffineOpen_top (Spec (.of K))⟩ h).index_eq
    (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩) (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) C.sup_eq_top

end AlgebraicGeometry.DetCohomology

end
