/-
Functions on the product of a scheme with an affine scheme over a field.
-/
import Canon.ClassicalLanglands.AssociatedBundle
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Basic

/-!
# Functions on a product with an affine scheme

For a scheme `Z` over a field `k` and a `k`-algebra `R`, the functions on `W × Spec R` over an
affine open `W` are the tensor product of those on `W` and `R`. An injective map of algebras
`μ : R → C` therefore gives an injective map of functions from `W × Spec R` to `W × Spec C`, for
every open `W`.

## Main results

* `ClassicalLanglands.productSectionsMap`: the map out of the tensor product.
* `ClassicalLanglands.bijective_productSectionsMap`: it is bijective over affine opens.
* `ClassicalLanglands.injective_overMap_changeFactor`: injectivity for an injective `μ`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

/-- The global functions of spectra are natural in the algebra. -/
lemma toSpecSections_map {k : Type u} [CommRing k] {R C : Type u} [CommRing R] [Algebra k R]
    [CommRing C] [Algebra k C] (μ : R →ₐ[k] C) (h : Spec.map (CommRingCat.ofHom μ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Spec.map (CommRingCat.ofHom (algebraMap k C))) (r : R) :
    overMap (Spec.map (CommRingCat.ofHom μ.toRingHom)) h (W := ⊤) (W' := ⊤) le_rfl
        (toSpecSections R r) = toSpecSections C (μ r) := by
  have e : (Spec.map (CommRingCat.ofHom μ.toRingHom)).appLE ⊤ ⊤ le_rfl =
      (Spec.map (CommRingCat.ofHom μ.toRingHom)).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
  have n := congrArg (fun φ ↦ φ.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom μ.toRingHom))
  refine Eq.trans ?_ n.symm
  exact congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) e

variable {k : Type u} [Field k] {Z : Scheme.{u}} (z : Z ⟶ Spec (.of k))
  {R C : Type u} [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]

/-- Functions on `W` and on `Spec R` multiplied on `W × Spec R`. -/
def productSectionsMap (R : Type u) [CommRing R] [Algebra k R] (W : Z.Opens) :
    overSections z W ⊗[k] R →ₐ[k]
      overSections (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ≫ z)
        (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⁻¹ᵁ W) :=
  Algebra.TensorProduct.productMap (overMap (pullback.fst _ _) rfl le_rfl)
    ((overMap (pullback.snd _ _) pullback.condition.symm le_top).comp (toSpecSections R))

/-- Over an affine open the functions on the product are the tensor product. -/
theorem bijective_productSectionsMap (W : Z.Opens) (hW : IsAffineOpen W) :
    Function.Bijective (productSectionsMap z R W) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let p := pullback.fst z s
  let q := pullback.snd z s
  let A := overSections z W
  let T := overSections (p ≫ z) (p ⁻¹ᵁ W)
  have hUY : p ⁻¹ᵁ W = p ⁻¹ᵁ W ⊓ q ⁻¹ᵁ ⊤ := (inf_top_eq _).symm
  have h := (isIso_pushoutSection_iff (IsPullback.of_hasPullback z s) (US := ⊤) (UT := ⊤)
    (UX := W) le_top le_top hUY).1 (isIso_pushoutSection_of_isAffineOpen _ _ _ _
      (isAffineOpen_top _) (isAffineOpen_top _) hW)
  let eR : (CommRingCat.of R) ≅ Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm
  let ek : (CommRingCat.of k) ≅ Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm
  have h' : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom (algebraMap k R))
      (p.appLE W (p ⁻¹ᵁ W) le_rfl) (eR.hom ≫ q.appLE ⊤ (p ⁻¹ᵁ W) le_top) := by
    refine h.of_iso ek.symm (Iso.refl _) eR.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Iso.inv_hom_id_assoc ek _).symm
    · have hn : CommRingCat.ofHom (algebraMap k R) ≫ eR.hom = ek.hom ≫ s.appLE ⊤ ⊤ le_top := by
        rw [show s.appLE ⊤ ⊤ le_top = s.appTop by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl]
        exact Scheme.ΓSpecIso_inv_naturality _
      change s.appLE ⊤ ⊤ le_top ≫ eR.inv = ek.inv ≫ CommRingCat.ofHom (algebraMap k R)
      rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Iso.inv_hom_id_assoc eR _).symm
  let e := (CommRingCat.isPushout_tensorProduct k A R).isoIsPushout _ _ h'
  have he : (CommRingCat.ofHom (productSectionsMap z R W).toRingHom :
      CommRingCat.of (A ⊗[k] R) ⟶ CommRingCat.of T) = e.hom := by
    apply (CommRingCat.isPushout_tensorProduct k A R).hom_ext
    · refine Eq.trans ?_ ((CommRingCat.isPushout_tensorProduct k A R).inl_isoIsPushout_hom _ _ h').symm
      exact CommRingCat.hom_ext (RingHom.ext fun a ↦
        Algebra.TensorProduct.productMap_left_apply _ _ a)
    · refine Eq.trans ?_ ((CommRingCat.isPushout_tensorProduct k A R).inr_isoIsPushout_hom _ _ h').symm
      exact CommRingCat.hom_ext (RingHom.ext fun b ↦
        Algebra.TensorProduct.productMap_right_apply _ _ b)
  have hb := ConcreteCategory.bijective_of_isIso e.hom
  rw [← he] at hb
  exact hb

variable (μ : R →ₐ[k] C)

/-- The map `Z × Spec C ⟶ Z × Spec R` of a map of algebras `R → C`. -/
def changeFactor : pullback z (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⟶
    pullback z (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom μ.toRingHom)) (𝟙 _) (by simp) (by
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext μ.comp_algebraMap.symm)

@[reassoc (attr := simp)]
lemma changeFactor_fst : changeFactor z μ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
lemma changeFactor_snd : changeFactor z μ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom μ.toRingHom) :=
  pullback.lift_snd _ _ _

lemma changeFactor_preimage_le (W : Z.Opens) :
    pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k C))) ⁻¹ᵁ W ≤
      changeFactor z μ ⁻¹ᵁ
        (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, changeFactor_fst]

/-- Pullback of functions along `W × Spec C → W × Spec R`. -/
def changeFactorMap (W : Z.Opens) :=
  overMap (changeFactor z μ)
    (z := pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ≫ z)
    (changeFactor_fst_assoc z μ z) (changeFactor_preimage_le z μ W)

lemma changeFactorMap_productSectionsMap (W : Z.Opens) (x : overSections z W ⊗[k] R) :
    changeFactorMap z μ W (productSectionsMap z R W x) =
      productSectionsMap z C W (Algebra.TensorProduct.map (AlgHom.id k _) μ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    simp only [productSectionsMap, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.productMap_apply_tmul, map_mul, changeFactorMap, AlgHom.comp_apply]
    congr 1
    · rw [overMap_comp]
      exact overMap_congr (changeFactor_fst z μ) _ rfl _ _ a
    · rw [← toSpecSections_map μ (by
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext μ.comp_algebraMap)) r]
      exact overMap_square _ _ _ _ _ _ _ _ (changeFactor_snd z μ) _ _ _ _ _

/-- Restriction of functions on the product to the preimage of a smaller open. -/
abbrev productRestrict (R : Type u) [CommRing R] [Algebra k R] {W W' : Z.Opens} (h : W' ≤ W) :=
  overMap (z := pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ≫ z)
    (W := pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⁻¹ᵁ W)
    (W' := pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⁻¹ᵁ W')
    (𝟙 _) (Category.id_comp _) fun _ hx ↦ h hx

lemma changeFactorMap_res {W W' : Z.Opens} (h : W' ≤ W) (x) :
    changeFactorMap z μ W' (productRestrict z R h x) =
      productRestrict z C h (changeFactorMap z μ W x) :=
  overMap_square _ _ _ _ _ _ _ _ (by rw [Category.comp_id, Category.id_comp]) _ _ _ _ x

/-- An injective map of algebras gives an injective map of functions on the products. -/
theorem injective_overMap_changeFactor (hμ : Function.Injective μ) (W : Z.Opens) :
    Function.Injective (changeFactorMap z μ W) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let p := pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  refine TopCat.Sheaf.eq_of_locally_eq'
    (pullback z (Spec.map (CommRingCat.ofHom (algebraMap k R)))).sheaf
    (fun V : {V : Z.Opens // IsAffineOpen V ∧ V ≤ W} ↦ p ⁻¹ᵁ V.1) (p ⁻¹ᵁ W)
    (fun V ↦ homOfLE fun _ hy ↦ V.2.2 hy) (fun y hy ↦ ?_) x 0 fun V ↦ ?_
  · obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hle⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (show p y ∈ (W : Set Z) from hy) W.isOpen
    exact Opens.mem_iSup.2 ⟨⟨V, hV, hle⟩, hyV⟩
  · refine Eq.trans ?_ (map_zero _).symm
    refine (overMap_res (z := p ≫ z) (W := p ⁻¹ᵁ W) (W' := p ⁻¹ᵁ V.1)
      (fun _ hy ↦ V.2.2 hy) x).symm.trans ?_
    obtain ⟨t, ht⟩ := (bijective_productSectionsMap z (R := R) V.1 V.2.1).2
      (productRestrict z R V.2.2 x)
    have h0 : changeFactorMap z μ V.1 (productSectionsMap z R V.1 t) = 0 := by
      rw [ht, changeFactorMap_res, hx, map_zero]
    rw [changeFactorMap_productSectionsMap] at h0
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k (overSections z V.1)) μ) :=
      Module.Flat.lTensor_preserves_injective_linearMap μ.toLinearMap hμ
    have ht0 : t = 0 := hinj (((bijective_productSectionsMap z (R := C) V.1 V.2.1).1
      (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact ht.symm.trans ((congrArg (productSectionsMap z R V.1) ht0).trans (map_zero _))

end ClassicalLanglands
