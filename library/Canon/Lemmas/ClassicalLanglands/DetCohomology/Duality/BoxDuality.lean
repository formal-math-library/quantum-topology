import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxExtend
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Extension

/-!
# The duality of functions and forms on products of affine opens

Let the functions and the sections of a module `ω` on two affine charts of `X` and on their
overlap be dual by a form that depends only on the product. Then over every affine open `V` of
`S` the functions on the boxes over `V` and the sections of the pullback of `ω` are dual in the
same way, by the extension of that form.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_boxDuality`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry.DetCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens}

/-- The functions on a box as an algebra over the functions on its base. -/
instance algebraBox (U : X.Opens) (V : S.left.Opens) :
    Algebra Γ(S.left, V) Γ(Total f S, box f S U V) :=
  ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)).hom.toAlgebra

/-- The two actions of the functions on the base on sections agree. -/
instance isScalarTower_box (E : (Total f S).Modules) (U : X.Opens) (V : S.left.Opens) :
    IsScalarTower Γ(S.left, V) Γ(Total f S, box f S U V) Γ(E, box f S U V) :=
  .of_algebraMap_smul fun _ _ => rfl

/-- Restriction of functions from `U × V` to `U' × V`. -/
def resFunBox {U U' : X.Opens} (h : U' ≤ U) :
    Γ(Total f S, box f S U V) →ₐ[Γ(S.left, V)] Γ(Total f S, box f S U' V) where
  toRingHom := ((Total f S).presheaf.map (homOfLE (box_mono (f := f) (S := S) h le_rfl)).op).hom
  commutes' r := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (pullback.snd f S.hom) (box_le_preimage U V)
      (homOfLE (box_mono (f := f) (S := S) h le_rfl)).op) r

/-- Multiplication by an invertible function, linear over the base. -/
def unitEquiv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {M : Type*} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] (u : Aˣ) : M ≃ₗ[R] M :=
  (LinearEquiv.smulOfUnit u).restrictScalars R

/-- Restriction from the curve commutes with restriction on boxes, for functions. -/
theorem resFunBox_appLE_fst {U U' : X.Opens} (h : U' ≤ U) (a : Γ(X, U)) :
    resFunBox (f := f) (S := S) (V := V) h ((pullback.fst f S.hom).appLE U (box f S U V)
        (box_le_preimage_fst U V) a) =
      (pullback.fst f S.hom).appLE U' (box f S U' V) (box_le_preimage_fst U' V)
        (X.presheaf.map (homOfLE h).op a) :=
  (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (pullback.fst f S.hom) (box_le_preimage_fst U V)
      (homOfLE (box_mono (f := f) (S := S) h le_rfl)).op) a).trans
    (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (pullback.fst f S.hom)
      (box_le_preimage_fst U' V) (homOfLE h).op) a).symm

variable (ω : X.Modules)

/-- Restriction from the curve commutes with restriction on boxes, for forms. -/
theorem resBox_pullbackFst {U U' : X.Opens} (h : U' ≤ U) (m : Γ(ω, U)) :
    resBox h (pullbackFst (f := f) (S := S) ω U V m) =
      pullbackFst ω U' V (Scheme.Modules.res ω h m) :=
  (Scheme.Modules.res_pullbackSection ω _ _ m).trans
    (Scheme.Modules.pullbackSection_res ω (box_le_preimage_fst U' V) _ m).symm

variable [ω.IsQuasicoherent] [∀ U : X.Opens, Algebra k Γ(X, U)]
  [∀ U : X.Opens, Module k Γ(ω, U)] [∀ U : X.Opens, IsScalarTower k Γ(X, U) Γ(ω, U)]

/-- **Duality of functions and forms on boxes.** -/
theorem exists_boxDuality (hA : ∀ U : X.Opens, algebraMap k Γ(X, U) = constants f U)
    {U₀ U₁ : X.Opens} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    (hU : IsAffineOpen (U₀ ⊓ U₁)) (hV : IsAffineOpen V) (u : Γ(X, U₀ ⊓ U₁)ˣ)
    {i₀ : Γ(X, U₀) →ₐ[k] Γ(X, U₀ ⊓ U₁)} {i₁ : Γ(X, U₁) →ₐ[k] Γ(X, U₀ ⊓ U₁)}
    {w₀ : Γ(ω, U₀) →ₗ[k] Γ(ω, U₀ ⊓ U₁)} {w₁ : Γ(ω, U₁) →ₗ[k] Γ(ω, U₀ ⊓ U₁)}
    (hi₀ : ∀ a, i₀ a = X.presheaf.map (homOfLE inf_le_left).op a)
    (hi₁ : ∀ a, i₁ a = X.presheaf.map (homOfLE inf_le_right).op a)
    (hw₀ : ∀ a, w₀ a = Scheme.Modules.res ω inf_le_left a)
    (hw₁ : ∀ a, w₁ a = Scheme.Modules.res ω inf_le_right a)
    (P₀ : ChartDuality (unitEquiv (R := k) (M := Γ(X, U₀ ⊓ U₁)) u) i₀.toLinearMap i₁.toLinearMap
      w₀ w₁)
    (hP₀ : ∀ a w, P₀.B a w = P₀.B 1 (a • w)) {n n₁ : ℕ}
    {F : LaurentFrame (unitEquiv (R := k) (M := Γ(X, U₀ ⊓ U₁)) u) n}
    (hF : F.IsAdapted i₀.toLinearMap)
    {F₁ : LaurentFrame (unitEquiv (R := k) (M := Γ(X, U₀ ⊓ U₁)) u).symm n₁}
    (hF₁ : F₁.IsAdapted i₁.toLinearMap) :
    ∃ P : ChartDuality
      (unitEquiv (R := Γ(S.left, V)) (M := Γ(Total f S, box f S (U₀ ⊓ U₁) V))
        (Units.map ((pullback.fst f S.hom).appLE (U₀ ⊓ U₁) (box f S (U₀ ⊓ U₁) V)
          (box_le_preimage_fst _ V)).hom.toMonoidHom u))
      (resFunBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).toLinearMap
      (resFunBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).toLinearMap
      (resBox (E := (Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω)
        (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
      (resBox (E := (Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω)
        (inf_le_right : U₀ ⊓ U₁ ≤ U₁)),
      (∀ a w, P.B a w = P.B 1 (a • w)) ∧ ∀ a w,
        P.B ((pullback.fst f S.hom).appLE (U₀ ⊓ U₁) (box f S (U₀ ⊓ U₁) V)
            (box_le_preimage_fst _ V) a) (pullbackFst ω (U₀ ⊓ U₁) V w) =
          constants S.hom V (P₀.B a w) := by
  let _ : Algebra k Γ(S.left, V) := (constants S.hom V).toAlgebra
  let _ : ∀ U : X.Opens, Module k Γ(Total f S, box f S U V) := fun U =>
    Module.compHom _ (constants S.hom V)
  let _ : ∀ U : X.Opens,
      Module k Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω, box f S U V) := fun U =>
    Module.compHom _ (constants S.hom V)
  have _ : ∀ U : X.Opens, IsScalarTower k Γ(S.left, V) Γ(Total f S, box f S U V) := fun U =>
    .of_algebraMap_smul fun _ _ => rfl
  have _ : ∀ U : X.Opens, IsScalarTower k Γ(S.left, V)
      Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω, box f S U V) := fun U =>
    .of_algebraMap_smul fun _ _ => rfl
  have hfun : ∀ {U : X.Opens}, IsAffineOpen U → (constants S.hom V).IsBaseChangeMap
      ((pullback.fst f S.hom).appLE U (box f S U V)
        (box_le_preimage_fst U V)).hom.toAddMonoidHom := fun hW => by
    convert isBaseChangeMap_appLE_fst (f := f) (S := S) hW hV using 1
    · exact Module.ext' _ _ fun c a => by
        rw [Algebra.smul_def, hA]
        rfl
    · exact Module.ext' _ _ fun c a => Algebra.smul_def c a
  have hsec : ∀ {U : X.Opens}, IsAffineOpen U →
      (constants S.hom V).IsBaseChangeMap (pullbackFst (f := f) (S := S) ω U V) := fun {W} hW => by
    convert isBaseChangeMap_pullbackSection_fst (f := f) (S := S) ω hW hV using 1
    exact Module.ext' _ _ fun c a => by
      rw [← algebraMap_smul Γ(X, W) c a, hA]
      rfl
  let linFun (U : X.Opens) (hW : IsAffineOpen U) :
      Γ(X, U) →ₗ[k] Γ(Total f S, box f S U V) :=
    { ((pullback.fst f S.hom).appLE U (box f S U V)
        (box_le_preimage_fst U V)).hom.toAddMonoidHom with
      map_smul' := (hfun hW).map_smul }
  let linSec (U : X.Opens) (hW : IsAffineOpen U) :
      Γ(ω, U) →ₗ[k] Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω, box f S U V) :=
    { pullbackFst ω U V with map_smul' := (hsec hW).map_smul }
  have bF : ∀ {U : X.Opens} (hW : IsAffineOpen U), IsBaseChange Γ(S.left, V) (linFun U hW) :=
    fun hW => RingHom.IsBaseChangeMap.isBaseChange rfl _ (fun _ => rfl) (hfun hW)
  have bS : ∀ {U : X.Opens} (hW : IsAffineOpen U), IsBaseChange Γ(S.left, V) (linSec U hW) :=
    fun hW => RingHom.IsBaseChangeMap.isBaseChange rfl _ (fun _ => rfl) (hsec hW)
  obtain ⟨P, hP⟩ := P₀.exists_extension (S := Γ(S.left, V))
    (t' := unitEquiv (R := Γ(S.left, V)) (M := Γ(Total f S, box f S (U₀ ⊓ U₁) V))
      (Units.map ((pullback.fst f S.hom).appLE (U₀ ⊓ U₁) (box f S (U₀ ⊓ U₁) V)
        (box_le_preimage_fst _ V)).hom.toMonoidHom u))
    (κ := (resFunBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).toLinearMap)
    (κ' := (resFunBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).toLinearMap)
    (i := resBox (E := (Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω)
      (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
    (i' := resBox (E := (Scheme.Modules.pullback (pullback.fst f S.hom)).obj ω)
      (inf_le_right : U₀ ⊓ U₁ ≤ U₁))
    hF hF₁ (bF hU) (bS hU) (bF hU₀) (bS hU₀) (bF hU₁) (bS hU₁)
    (fun a => map_mul ((pullback.fst f S.hom).appLE (U₀ ⊓ U₁) (box f S (U₀ ⊓ U₁) V)
      (box_le_preimage_fst _ V)).hom (u : Γ(X, U₀ ⊓ U₁)) a)
    (fun a => by
      show (pullback.fst f S.hom).appLE _ _ _ (i₀ a) = _
      rw [hi₀]
      exact (resFunBox_appLE_fst inf_le_left a).symm)
    (fun a => by
      show (pullback.fst f S.hom).appLE _ _ _ (i₁ a) = _
      rw [hi₁]
      exact (resFunBox_appLE_fst inf_le_right a).symm)
    (fun a => by
      show pullbackFst ω _ _ (w₀ a) = _
      rw [hw₀]
      exact (resBox_pullbackFst ω inf_le_left a).symm)
    (fun a => by
      show pullbackFst ω _ _ (w₁ a) = _
      rw [hw₁]
      exact (resBox_pullbackFst ω inf_le_right a).symm)
  refine ⟨P, fun a w => ?_, hP⟩
  induction w using (bS hU).inductionOn with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [smul_comm a c x, LinearMap.map_smul, LinearMap.map_smul, hx]
  | tmul w =>
    induction a using (bF hU).inductionOn with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_smul, map_add]
    | smul c x hx => rw [LinearMap.map_smul, LinearMap.smul_apply, hx, smul_assoc, LinearMap.map_smul]
    | tmul a =>
      have h1 : linFun _ hU 1 = 1 := map_one ((pullback.fst f S.hom).appLE (U₀ ⊓ U₁)
        (box f S (U₀ ⊓ U₁) V) (box_le_preimage_fst _ V)).hom
      have hm : linFun _ hU a • linSec _ hU w = linSec _ hU (a • w) :=
        (Scheme.Modules.pullbackSection_smul ω (box_le_preimage_fst _ V) a w).symm
      rw [hm, ← h1, hP, hP, hP₀]

end AlgebraicGeometry.DetCohomology

end
