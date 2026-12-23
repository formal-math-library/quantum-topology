import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorProduct
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.KaehlerKernel

/-!
# Functions on the first neighbourhood over an affine open

Over an affine open of a separated scheme over a field, the functions on the first neighbourhood
of the diagonal that vanish on the diagonal are the differentials, the differential of a function
being the difference of its inverse images along the second and the first projection.

## Main results

* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.exists_kaehlerSections`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct TopologicalSpace
open ClassicalLanglands.CurveBridge (constants)

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSeparated f]

omit [IsSeparated f] in
/-- The constants come from the one open of the base. -/
theorem constants_eq_appLE (W : X.Opens) :
    constants f W = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top).hom :=
  rfl

/-- The two projections have the same points. -/
theorem preimage_fst_eq_snd (n : ℕ) (W : X.Opens) :
    fst f n ⁻¹ᵁ W = snd f n ⁻¹ᵁ W := by
  have : IsSeparated (Over.mk f).hom := ‹IsSeparated f›
  have hs : Surjective (diag f n) := surjective_diag (Over.mk f) n
  ext x
  obtain ⟨y, rfl⟩ := hs.surj x
  have h₁ : fst f n (diag f n y) = y := by
    rw [← Scheme.Hom.comp_apply, diag_fst]
    rfl
  have h₂ : snd f n (diag f n y) = y := by
    rw [← Scheme.Hom.comp_apply, diag_snd]
    rfl
  change fst f n (diag f n y) ∈ W ↔ snd f n (diag f n y) ∈ W
  rw [h₁, h₂]

/-- The open of the square over an affine open. -/
abbrev squareOpen (W : X.Opens) : (pullback f f).Opens :=
  pullback.fst f f ⁻¹ᵁ W ⊓ pullback.snd f f ⁻¹ᵁ W

omit [IsSeparated f] in
/-- The square of an affine open is affine. -/
theorem isAffineOpen_squareOpen {W : X.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen (squareOpen f W) :=
  Scheme.Modules.isAffineOpen_inf_preimage_of_isPullback (IsPullback.of_hasPullback f f) hW hW
    (isAffineOpen_top _) le_top le_top

omit [IsSeparated f] in
/-- The functions on the square of an affine open are the tensor square of its functions. -/
theorem exists_squareSections {W : X.Opens} (hW : IsAffineOpen W) :
    letI := (constants f W).toAlgebra
    ∃ e : Γ(X, W) ⊗[k] Γ(X, W) →+* Γ(pullback f f, squareOpen f W), Function.Bijective e ∧
      (∀ x, e (x ⊗ₜ 1) = (pullback.fst f f).appLE W (squareOpen f W) inf_le_left x) ∧
      ∀ x, e (1 ⊗ₜ x) = (pullback.snd f f).appLE W (squareOpen f W) inf_le_right x := by
  let _ := (constants f W).toAlgebra
  let i := (Scheme.ΓSpecIso (CommRingCat.of k)).symm
  have hpo : IsPushout (CommRingCat.ofHom (algebraMap k Γ(X, W)))
      (CommRingCat.ofHom (algebraMap k Γ(X, W)))
      ((pullback.fst f f).appLE W (squareOpen f W) inf_le_left)
      ((pullback.snd f f).appLE W (squareOpen f W) inf_le_right) :=
    (Scheme.Modules.isPushout_inf_preimage_of_isPullback (IsPullback.of_hasPullback f f) hW hW
      (isAffineOpen_top _) le_top le_top).of_iso i.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by ext x; exact congrArg _ (i.inv_hom_id_apply x).symm)
      (by ext x; exact congrArg _ (i.inv_hom_id_apply x).symm) rfl rfl
  let hT := CommRingCat.isPushout_tensorProduct k Γ(X, W) Γ(X, W)
  refine ⟨(hT.isoIsPushout _ _ hpo).hom.hom, ConcreteCategory.bijective_of_isIso _,
    fun x => ?_, fun x => ?_⟩
  · exact ConcreteCategory.congr_hom (IsPushout.inl_isoIsPushout_hom _ _ hT hpo) x
  · exact ConcreteCategory.congr_hom (IsPushout.inr_isoIsPushout_hom _ _ hT hpo) x

omit [IsSeparated f] in
/-- The diagonal restricts to an affine open from its square. -/
theorem eq_diagonal_preimage (W : X.Opens) : W = pullback.diagonal f ⁻¹ᵁ squareOpen f W := by
  rw [show pullback.diagonal f ⁻¹ᵁ squareOpen f W =
    (pullback.diagonal f ≫ pullback.fst f f) ⁻¹ᵁ W ⊓
      (pullback.diagonal f ≫ pullback.snd f f) ⁻¹ᵁ W from rfl,
    pullback.diagonal_fst, pullback.diagonal_snd]
  exact (inf_idem W).symm

/-- The ideal of the neighbourhood in the square is the square of that of the diagonal. -/
theorem ker_app_ι {W : X.Opens} (hW : IsAffineOpen W) :
    RingHom.ker ((ι f 1).app (squareOpen f W)).hom = RingHom.ker
      ((pullback.diagonal f).appLE (squareOpen f W) W (eq_diagonal_preimage f W).le).hom ^ 2 := by
  have hQ := isAffineOpen_squareOpen f hW
  have hr : RingHom.ker ((ι f 1).app (squareOpen f W)).hom =
      (pullback.diagonal f).ker.ideal ⟨_, hQ⟩ ^ 2 := by
    rw [← Scheme.Hom.ker_apply (ι f 1) ⟨_, hQ⟩, ker_ι, IdealSheafData.ideal_pow]
    rfl
  rw [hr, Scheme.Hom.ker_apply]
  congr 1
  have : IsIso (X.presheaf.map (homOfLE (eq_diagonal_preimage f W).le).op) := by
    rw [show homOfLE (eq_diagonal_preimage f W).le = eqToHom (eq_diagonal_preimage f W) from rfl]
    infer_instance
  ext x
  simp only [RingHom.mem_ker, Scheme.Hom.appLE]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (homOfLE (eq_diagonal_preimage f W).le).op)).1).symm

omit [IsSeparated f] in
/-- A map equal to the identity restricts to the identity on sections. -/
theorem appLE_eq_id {W : X.Opens} {g : X ⟶ X} (h : W ≤ g ⁻¹ᵁ W) (hg : g = 𝟙 X) :
    g.appLE W W h = 𝟙 _ := by
  subst hg
  exact (Category.id_comp _).trans (X.presheaf.map_id _)

omit [IsSeparated f] in
/-- The diagonal after the first projection, on sections. -/
theorem diagonal_appLE_fst (W : X.Opens) (x : Γ(X, W)) :
    (pullback.diagonal f).appLE (squareOpen f W) W (eq_diagonal_preimage f W).le
      ((pullback.fst f f).appLE W (squareOpen f W) inf_le_left x) = x := by
  rw [← CategoryTheory.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE, appLE_eq_id _ (pullback.diagonal_fst f)]
  rfl

omit [IsSeparated f] in
/-- The diagonal after the second projection, on sections. -/
theorem diagonal_appLE_snd (W : X.Opens) (x : Γ(X, W)) :
    (pullback.diagonal f).appLE (squareOpen f W) W (eq_diagonal_preimage f W).le
      ((pullback.snd f f).appLE W (squareOpen f W) inf_le_right x) = x := by
  rw [← CategoryTheory.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE, appLE_eq_id _ (pullback.diagonal_snd f)]
  rfl

omit [IsSeparated f] in
/-- Sections of a composite, the second map taken on a whole preimage. -/
theorem app_comp_appLE_of_eq {A B C : Scheme.{u}} {g : A ⟶ B} {h : B ⟶ C} {m : A ⟶ C}
    (e : g ≫ h = m) (Q : C.Opens) (W : A.Opens) (h₀ : W ≤ g ⁻¹ᵁ h ⁻¹ᵁ Q) (h₁ : W ≤ m ⁻¹ᵁ Q) :
    h.app Q ≫ g.appLE _ W h₀ = m.appLE Q W h₁ := by
  subst e
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

omit [IsSeparated f] in
/-- Sections of a composite, the first map taken on a whole preimage. -/
theorem appLE_comp_app_of_eq {A B C : Scheme.{u}} {g : A ⟶ B} {h : B ⟶ C} {m : A ⟶ C}
    (e : g ≫ h = m) (W : C.Opens) (Q : B.Opens) (h₀ : Q ≤ h ⁻¹ᵁ W) (h₁ : g ⁻¹ᵁ Q ≤ m ⁻¹ᵁ W) :
    h.appLE W Q h₀ ≫ g.app Q = m.appLE W (g ⁻¹ᵁ Q) h₁ := by
  subst e
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

/-- **The functions of the first neighbourhood over an affine open that vanish on the diagonal
are the differentials.** -/
theorem exists_kaehlerSections {W : X.Opens} (hW : IsAffineOpen W)
    (U : (diagonalNeighbourhood f 1).Opens) (hU : U = fst f 1 ⁻¹ᵁ W)
    (h₁ : U ≤ snd f 1 ⁻¹ᵁ W) (h₀ : W ≤ diag f 1 ⁻¹ᵁ U) :
    letI := (constants f W).toAlgebra
    ∃ θ : Ω[Γ(X, W)⁄k] →+ Γ(diagonalNeighbourhood f 1, U), Function.Injective θ ∧
      (∀ ω, (diag f 1).appLE U W h₀ (θ ω) = 0) ∧
      (∀ x, (diag f 1).appLE U W h₀ x = 0 → ∃ ω, θ ω = x) ∧
      (∀ x y, (diag f 1).appLE U W h₀ x = 0 → (diag f 1).appLE U W h₀ y = 0 → x * y = 0) ∧
      (∀ (b : Γ(X, W)) (ω : Ω[Γ(X, W)⁄k]),
        θ (b • ω) = (fst f 1).appLE W U hU.le b * θ ω) ∧
      ∀ b : Γ(X, W), θ (KaehlerDifferential.D k Γ(X, W) b) =
        (snd f 1).appLE W U h₁ b - (fst f 1).appLE W U hU.le b := by
  let _ := (constants f W).toAlgebra
  have hι : U = ι f 1 ⁻¹ᵁ squareOpen f W := by
    rw [hU, show ι f 1 ⁻¹ᵁ squareOpen f W = fst f 1 ⁻¹ᵁ W ⊓ snd f 1 ⁻¹ᵁ W from rfl,
      ← preimage_fst_eq_snd, inf_idem]
  subst hι
  obtain ⟨e, he, hel, her⟩ := exists_squareSections f hW
  let r := (ι f 1).app (squareOpen f W)
  let d := (pullback.diagonal f).appLE (squareOpen f W) W (eq_diagonal_preimage f W).le
  have hd : ∀ x, d (e x) = Algebra.TensorProduct.lmul' (S := Γ(X, W)) k x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul y z =>
      rw [← mul_one y, ← one_mul z, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul,
        map_mul, hel, her, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]
      exact congrArg₂ (· * ·) (diagonal_appLE_fst f W y) (diagonal_appLE_snd f W z)
  have hker : RingHom.ker (r.hom.comp e) = KaehlerDifferential.ideal k Γ(X, W) ^ 2 := by
    have hJ : (RingHom.ker d.hom).comap e = KaehlerDifferential.ideal k Γ(X, W) := by
      ext x
      exact iff_of_eq (congrArg (· = 0) (hd x))
    rw [← hJ, ← RingHom.comap_ker, ker_app_ι f hW]
    conv_lhs => rw [← Ideal.map_comap_of_surjective e he.2 (RingHom.ker d.hom)]
    rw [← Ideal.map_pow, Ideal.comap_map_of_bijective e he]
  have hδ : ∀ x, ((diag f 1).appLE _ W h₀).hom (r.hom.comp e x) =
      Algebra.TensorProduct.lmul' (S := Γ(X, W)) k x := fun x => by
    rw [← hd x]
    exact ConcreteCategory.congr_hom (app_comp_appLE_of_eq (diag_ι f 1)
      (squareOpen f W) W h₀ (eq_diagonal_preimage f W).le) (e x)
  obtain ⟨θ, hi, h0, hs, hsq, hsmul, hD⟩ := KaehlerDifferential.exists_kernelHom (r.hom.comp e)
    (((ι f 1).app_surjective _ (isAffineOpen_squareOpen f hW)).comp he.2) hker
    ((diag f 1).appLE _ W h₀).hom hδ
  have hfst : ∀ x, r.hom.comp e (x ⊗ₜ 1) = (fst f 1).appLE W _ hU.le x := fun x => by
    rw [RingHom.comp_apply, hel]
    exact ConcreteCategory.congr_hom (appLE_comp_app_of_eq (g := ι f 1)
      (h := pullback.fst f f) (m := fst f 1) rfl W (squareOpen f W) inf_le_left hU.le) x
  have hsnd : ∀ x, r.hom.comp e (1 ⊗ₜ x) = (snd f 1).appLE W _ h₁ x := fun x => by
    rw [RingHom.comp_apply, her]
    exact ConcreteCategory.congr_hom (appLE_comp_app_of_eq (g := ι f 1)
      (h := pullback.snd f f) (m := snd f 1) rfl W (squareOpen f W) inf_le_right h₁) x
  exact ⟨θ, hi, h0, hs, hsq, fun x ω => (hsmul x ω).trans (congrArg (· * θ ω) (hfst x)),
    fun x => (hD x).trans (by rw [hfst, hsnd])⟩

end AlgebraicGeometry.Scheme.diagonalNeighbourhood

end
