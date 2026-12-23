import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointValues
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Pullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Equivariant structures from representations

Let an affine group scheme `G` over `ℂ` act on `X`, and let the points `t` of `G` act on the
sections of a quasi-coherent module `E` over affine opens that `G` preserves, semilinearly and
regularly in `t`. These actions come from an isomorphism `σ^* E ≅ pr₂^* E` on `G × X`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isBaseChangeMap`
* `AlgebraicGeometry.Scheme.Modules.exists_iso_actionAtPoint`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open MatrixFactorization ComplementaryLemmas

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The shear -/

section Shear

variable {S : Scheme} {G X : Over S} [GrpObj G] [ModObj G X]

variable (G X) in
/-- The automorphism `(g, x) ↦ (g, g x)`. -/
def shear : G ⊗ X ≅ G ⊗ X where
  hom := lift (fst G X) (fst G X • snd G X)
  inv := lift (fst G X) ((fst G X)⁻¹ • snd G X)
  hom_inv_id := by
    rw [comp_lift, ModObj.comp_smul, lift_snd, GrpObj.comp_inv, lift_fst, inv_smul_smul,
      lift_fst_snd]
  inv_hom_id := by
    rw [comp_lift, ModObj.comp_smul, lift_snd, lift_fst, smul_inv_smul, lift_fst_snd]

theorem shear_snd : (shear G X).hom ≫ snd G X = γ[G, X] := by
  refine (lift_snd (fst G X) (fst G X • snd G X)).trans ?_
  rw [Hom.smul_def, lift_fst_snd, Category.id_comp]

theorem pointSection_shear (g : 𝟙_ (Over S) ⟶ G) :
    pointSection X g ≫ (shear G X).hom = (pointSection X g ≫ γ[G, X]) ≫ pointSection X g := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [shear]
  · rw [Category.assoc, shear_snd, Category.assoc, pointSection_snd, Category.comp_id]

theorem isIso_appLE {X Y : Scheme} (f : X ⟶ Y) [IsIso f] {U : Y.Opens} {V : X.Opens}
    (h : f ⁻¹ᵁ U = V) : IsIso (f.appLE U V h.ge) := by
  subst h
  rw [Scheme.Hom.appLE_eq_app]
  infer_instance

variable {V : X.left.Opens} (hW : IsStableOpen G X V)

include hW in
theorem le_preimage_pointSection_smul (g : 𝟙_ (Over S) ⟶ G) :
    V ≤ (pointSection X g ≫ γ[G, X]).left ⁻¹ᵁ V := by
  rw [Over.comp_left, Scheme.Hom.comp_preimage, hW]
  exact le_preimage_pointSection g V

include hW in
theorem preimage_shear : (shear G X).hom.left ⁻¹ᵁ (snd G X).left ⁻¹ᵁ V = (snd G X).left ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, shear_snd, hW]

/-- The shear on functions. -/
def shearFunctions :
    Γ((G ⊗ X).left, (snd G X).left ⁻¹ᵁ V) ≃+* Γ((G ⊗ X).left, (snd G X).left ⁻¹ᵁ V) :=
  have := isIso_appLE (shear G X).hom.left (preimage_shear hW)
  (asIso ((shear G X).hom.left.appLE _ _ (preimage_shear hW).ge)).commRingCatIsoToRingEquiv

theorem shearFunctions_appLE (a : Γ(X.left, V)) : shearFunctions hW
    ((snd G X).left.appLE V _ le_rfl a) = (γ[G, X] : G ⊗ X ⟶ X).left.appLE V _ hW.ge a := by
  have e : (snd G X).left.appLE V _ le_rfl ≫
      (shear G X).hom.left.appLE _ _ (preimage_shear hW).ge =
        (γ[G, X] : G ⊗ X ⟶ X).left.appLE V _ hW.ge := by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [← Over.comp_left, shear_snd]
  exact ConcreteCategory.congr_hom e a

/-- The value of a sheared function at a point of `G`. -/
theorem appLE_pointSection_shearFunctions (g : 𝟙_ (Over S) ⟶ G)
    (b : Γ((G ⊗ X).left, (snd G X).left ⁻¹ᵁ V)) :
    (pointSection X g).left.appLE _ V (le_preimage_pointSection g V) (shearFunctions hW b) =
      (pointSection X g ≫ γ[G, X]).left.appLE V V (le_preimage_pointSection_smul hW g)
        ((pointSection X g).left.appLE _ V (le_preimage_pointSection g V) b) := by
  have e : (shear G X).hom.left.appLE _ _ (preimage_shear hW).ge ≫
      (pointSection X g).left.appLE _ V (le_preimage_pointSection g V) =
        (pointSection X g).left.appLE _ V (le_preimage_pointSection g V) ≫
          (pointSection X g ≫ γ[G, X]).left.appLE V V (le_preimage_pointSection_smul hW g) := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [← Over.comp_left, pointSection_shear]
  exact ConcreteCategory.congr_hom e b

end Shear

/-! ### The isomorphism of a representation -/

/-- Values are compatible with restriction. -/
theorem valueAtSection_res {X Y : Scheme} (E : X.Modules) {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X)
    {V V' : Y.Opens} {U U' : X.Opens} (hV : U ≤ s ⁻¹ᵁ V) (hV' : U' ≤ s ⁻¹ᵁ V') (hU : U' ≤ U)
    (h : V' ≤ V) (z : Γ((pullback p).obj E, V)) :
    valueAtSection E e hV' (((pullback p).obj E).res h z) = E.res hU (valueAtSection E e hV z) := by
  rw [valueAtSection_apply, valueAtSection_apply, pullbackAlong_apply, pullbackAlong_apply,
    pullbackSection_res, ← res_pullbackSection _ hV hU, QuasicoherentCharts.app_res,
    QuasicoherentCharts.app_res, QuasicoherentCharts.app_res]

variable {G X : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G X] (E : X.left.Modules)
  {T : Type} [Group T] {pt : T → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)}
  {R : Subalgebra ℂ (T → ℂ)} (e : Γ(G.left, ⊤) ≃+* R) (he : ∀ h t, (e h).1 t = pointValue (pt t) h)

section Single

variable {V : X.left.Opens} (hW : IsStableOpen G X V)
  [Module ℂ Γ(E, V)] (hc : ∀ (c : ℂ) (m : Γ(E, V)), c • m = constants V c • m)
  {ρ : Representation ℂ T Γ(E, V)} (hρ : ∀ m, (fun t => ρ t m) ∈ regularMaps R Γ(E, V))
  (hρ' : ∀ m, (fun t => ρ t⁻¹ m) ∈ regularMaps R Γ(E, V))
  (hsmul : ∀ t (a : Γ(X.left, V)) m, ρ t⁻¹ (a • m) =
    (pointSection X (pt t) ≫ γ[G, X]).left.appLE V V (le_preimage_pointSection_smul hW _) a •
      ρ t⁻¹ m)

include he hc hρ hρ' hsmul in
/-- The regular maps `t ↦ t⁻¹ m` are the sections of a base change along the action. -/
theorem exists_isBaseChangeMap [IsAffine G.left] [E.IsQuasicoherent] (hV : IsAffineOpen V) :
    ∃ δ : Γ(E, V) →+ Γ((pullback (snd G X).left).obj E, (snd G X).left ⁻¹ᵁ V),
      (∀ t m, valueAtSection E (pointSection_left_snd X (pt t)) (le_preimage_pointSection (pt t) V)
        (δ m) = ρ t⁻¹ m) ∧
      ((γ[G, X] : G ⊗ X ⟶ X).left.appLE V ((snd G X).left ⁻¹ᵁ V) hW.ge).hom.IsBaseChangeMap δ := by
  have hP := hasValues_valueAtSection E e he hc hV
  obtain ⟨S, hS⟩ := hP.exists_addEquiv (u := fun t => ρ t⁻¹) (v := fun t => ρ t) hρ' hρ
    (fun t m => ρ.inv_self_apply t m) (fun t m => ρ.self_inv_apply t m)
  refine ⟨S.toAddMonoidHom.comp (pullbackSectionHom (snd G X).left E le_rfl), fun t m => ?_, ?_⟩
  · refine (hS t _).trans (congrArg (ρ t⁻¹) ?_)
    exact (valueAtSection_pullbackSection E _ _ _ le_rfl _).trans (res_self _)
  · refine (isBaseChangeMap_pullbackSection (snd G X).left E hV
      (closure_range_appLE_fst_snd hV).1 le_rfl).of_addEquiv (.refl _)
      (shearFunctions hW) (fun a => (shearFunctions_appLE hW a).symm) (.refl _) S (fun _ _ => rfl)
      (fun b z => hP.ext fun t => ?_) fun _ => rfl
    rw [hS, valueAtSection_smul, hsmul, valueAtSection_smul]
    exact (congrArg₂ (· • ·) (appLE_pointSection_shearFunctions hW (pt t) b) (hS t z)).symm

end Single

variable {κ : Type} [Preorder κ] {V : κ → X.left.Opens} (hV : ∀ k, IsAffineOpen (V k))
  (hcov : ∀ x, ∃ k, x ∈ V k) (hmono : ∀ {k l}, k ≤ l → V l ≤ V k)
  (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q) (hW : ∀ k, IsStableOpen G X (V k))
  [hM : ∀ k, Module ℂ Γ(E, V k)] (hc : ∀ k (c : ℂ) (m : Γ(E, V k)), c • m = constants (V k) c • m)
  {ρ : ∀ k, Representation ℂ T Γ(E, V k)}
  (hρ : ∀ k m, (fun t => ρ k t m) ∈ regularMaps R Γ(E, V k))
  (hρ' : ∀ k m, (fun t => ρ k t⁻¹ m) ∈ regularMaps R Γ(E, V k))
  (hsmul : ∀ k t (a : Γ(X.left, V k)) m, ρ k t⁻¹ (a • m) =
    (pointSection X (pt t) ≫ γ[G, X]).left.appLE _ _ (le_preimage_pointSection_smul (hW k) _) a •
      ρ k t⁻¹ m)
  (hres : ∀ {k l} (h : k ≤ l) t m, ρ l t (E.res (hmono h) m) = E.res (hmono h) (ρ k t m))

include he hV hcov hinf hc hρ hρ' hsmul hres in
/-- **Actions on the sections over charts come from an isomorphism** `σ^* E ≅ pr₂^* E`. -/
theorem exists_iso_actionAtPoint [IsAffine G.left] [hE : E.IsQuasicoherent] :
    ∃ φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ≅ (pullback (snd G X).left).obj E,
      ∀ k t m, actionAtPoint φ.hom (hW k) (pt t) m = ρ k t⁻¹ m := by
  choose δ hδ hδ' using fun k =>
    exists_isBaseChangeMap E e he (hW k) (hc k) (hρ k) (hρ' k) (hsmul k) (hV k)
  have : ((pullback (snd G X).left).obj E).IsQuasicoherent := isQuasicoherent_pullback_obj _ E
  obtain ⟨φ, hφ⟩ := QuasicoherentCharts.exists_pullback_iso (γ[G, X] : G ⊗ X ⟶ X).left hV hcov
    (W := fun k => (snd G X).left ⁻¹ᵁ V k) (fun k => (hW k).symm) hmono hinf
    (fun k => (closure_range_appLE_fst_snd (hV k)).1) δ hδ' fun {k l} h h' m => by
      refine (hasValues_valueAtSection E e he (hc l) (hV l)).ext fun t => ?_
      rw [hδ, valueAtSection_res E _ (le_preimage_pointSection (pt t) (V k)) _ (hmono h), hδ,
        hres h]
  exact ⟨φ, fun k t m => (congrArg _ (hφ k m)).trans (hδ k t m)⟩

end AlgebraicGeometry.Scheme.Modules
