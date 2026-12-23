/-
Bundles associated with torsors are quasi-coherent.
-/
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Mathlib.RingTheory.Flat.Stability

/-!
# Associated bundles are quasi-coherent

Let `π : P ⟶ Y` be affine with an action of an affine group over `Y`. Over an affine open `U` of
`Y` the functions on the preimages in `P` and in `P × G` commute with inverting a function of `U`,
so the equivariant functions with values in a representation do, and the associated bundle is
quasi-coherent. This applies to torsors under affine groups.

## Main results

* `ClassicalLanglands.isQuasicoherent_associatedBundle`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.BunG

variable {k A B V : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [AddCommGroup V] [Module k V] (r : A →ₐ[k] B) (g : A)

/-- Extending scalars to a module is semilinear. -/
theorem rTensor_algHom_smul (a : A) (x : A ⊗[k] V) :
    r.toLinearMap.rTensor V (a • x) = r a • r.toLinearMap.rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- If every element of `B` times a power of `g` comes from `A`, so does every tensor. -/
theorem exists_rTensor_eq_pow_smul (hr : ∀ b, ∃ (n : ℕ) (a : A), r a = r g ^ n * b)
    (s : B ⊗[k] V) : ∃ (n : ℕ) (t : A ⊗[k] V), r.toLinearMap.rTensor V t = r g ^ n • s := by
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul b v =>
    obtain ⟨n, a, ha⟩ := hr b
    exact ⟨n, a ⊗ₜ v, by simp [ha, TensorProduct.smul_tmul']⟩
  | add x y hx hy =>
    obtain ⟨n, t, ht⟩ := hx
    obtain ⟨m, t', ht'⟩ := hy
    refine ⟨n + m, g ^ m • t + g ^ n • t', ?_⟩
    rw [map_add, rTensor_algHom_smul, rTensor_algHom_smul, ht, ht', smul_smul, smul_smul, map_pow, map_pow,
      smul_add, ← pow_add, ← pow_add, add_comm m n]

/-- If the kernel of `r` is killed by powers of `g`, so is its extension to a flat module. -/
theorem exists_pow_smul_eq_zero_of_rTensor [Module.Flat k V]
    (hr : ∀ a, r a = 0 → ∃ n : ℕ, g ^ n * a = 0) (t : A ⊗[k] V)
    (ht : r.toLinearMap.rTensor V t = 0) : ∃ n : ℕ, g ^ n • t = 0 := by
  obtain ⟨z, rfl⟩ := (Module.Flat.rTensor_exact V
    (LinearMap.exact_subtype_ker_map r.toLinearMap) t).1 ht
  clear ht
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a v =>
    obtain ⟨n, hn⟩ := hr a a.2
    exact ⟨n, by simp [TensorProduct.smul_tmul', hn]⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [map_add, smul_add, pow_add, mul_smul, mul_smul, hn,
      smul_comm (g ^ m) (g ^ n), hm, smul_zero, smul_zero, add_zero]

end ClassicalLanglands.BunG

namespace ClassicalLanglands

/-- Restriction of functions from an affine open to a basic open is a localisation. -/
theorem overMap_id_localizing {k : Type u} [CommRing k] {Z : Scheme.{u}}
    (z : Z ⟶ Spec (.of k)) {W W' : Z.Opens} (hW : IsAffineOpen W) (G : Γ(Z, W))
    (hG : W' = Z.basicOpen G) (e : W' ≤ (𝟙 Z : Z ⟶ Z) ⁻¹ᵁ W) :
    (∀ b, ∃ (n : ℕ) (a : overSections z W), overMap (𝟙 Z) (Category.id_comp z) e a =
      overMap (𝟙 Z) (Category.id_comp z) e (show overSections z W from G) ^ n * b) ∧
    ∀ a, overMap (𝟙 Z) (Category.id_comp z) e a = 0 →
      ∃ n : ℕ, (show overSections z W from G) ^ n * a = 0 := by
  subst hG
  have := hW.isLocalization_basicOpen G
  refine ⟨fun b ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj G (show Γ(Z, Z.basicOpen G) from b)
    exact ⟨n, (show overSections z W from a), (overMap_res e _).trans
      ((ha.symm.trans (mul_comm _ _)).trans (congrArg (fun x ↦ x ^ n * b)
        (overMap_res e (show overSections z W from G)).symm))⟩
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Γ(Z, Z.basicOpen G)) G
      (show algebraMap Γ(Z, W) Γ(Z, Z.basicOpen G) (show Γ(Z, W) from a) =
        algebraMap _ _ 0 from ((overMap_res e a).symm.trans ha).trans (map_zero _).symm)
    exact ⟨n, hn.trans (mul_zero _)⟩

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) (V : FDComod.{u, u} k H)

/-- **Associated bundles are quasi-coherent**, for an affine morphism with an action of an affine
group over the base. -/
theorem isQuasicoherent_associatedBundle [IsAffineHom π] :
    (associatedBundle f π α hα V).IsQuasicoherent := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn _).2 fun U hU ↦ ?_
  have hspec : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))) := inferInstance
  let q := pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  have hP : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have : IsAffineHom q :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback _ _).flip
      hspec
  have hPG : IsAffineOpen (q ⁻¹ᵁ (π ⁻¹ᵁ U)) := hP.preimage q
  have hle (g : Γ(Y, U)) : Y.basicOpen g ≤ U := Y.basicOpen_le g
  -- both restrictions invert the pullback of `g`
  have htot (g : Γ(Y, U)) := overMap_id_localizing (π ≫ f) hP ((π.app U).hom g)
    (Scheme.preimage_basicOpen π g) (fun x hx ↦ hle g hx)
  have hqapp (g : Γ(Y, U)) : projMap (H := H) f π U ((π.app U).hom g) =
      (q.app (π ⁻¹ᵁ U)).hom ((π.app U).hom g) :=
    (congrArg (fun φ ↦ φ.hom ((π.app U).hom g)) q.app_eq_appLE).symm
  have hprod (g : Γ(Y, U)) := overMap_id_localizing (q ≫ π ≫ f) hPG
    ((q.app (π ⁻¹ᵁ U)).hom ((π.app U).hom g))
    ((congrArg (q ⁻¹ᵁ ·) (Scheme.preimage_basicOpen π g)).trans (Scheme.preimage_basicOpen q _))
    (fun x hx ↦ hle g hx)
  refine ⟨fun g s ↦ ?_, fun g t ht ↦ ?_⟩
  · let G : totalSections f π U := (π.app U).hom g
    let s' : equivariantSections f π α hα V (Y.basicOpen g) := s
    obtain ⟨n, t₀, ht₀⟩ := BunG.exists_rTensor_eq_pow_smul (totalRes f π (hle g)) G
      (htot g).1 s'.1
    have hG : totalRes f π (hle g) G =
        (π.app (Y.basicOpen g)).hom ((Y.presheaf.map (homOfLE (hle g)).op).hom g) :=
      totalRes_app f π (hle g) g
    let gD : Γ(Y, Y.basicOpen g) := (Y.presheaf.map (homOfLE (hle g)).op).hom g
    have hGn : totalRes f π (hle g) G ^ n • s'.1 = (gD ^ n • s').1 := by
      rw [hG, Submodule.coe_smul, smul_total, map_pow]
      rfl
    have hdiff : (productRes f π (hle g)).toLinearMap.rTensor V
        (constTwist f π V U t₀ - actTwist f π α hα V U t₀) = 0 := by
      rw [map_sub, ← constTwist_res, ← actTwist_res, ht₀, hGn, sub_eq_zero]
      exact (gD ^ n • s').2
    obtain ⟨m, hm⟩ := BunG.exists_pow_smul_eq_zero_of_rTensor _ _ (hprod g).2 _ hdiff
    have hmem : G ^ m • t₀ ∈ equivariantSections f π α hα V U := by
      show constTwist f π V U _ = actTwist f π α hα V U _
      have hG' : actMap f π α hα U G = projMap (H := H) f π U G := actMap_app f π α hα U g
      rw [constTwist_smul, actTwist_smul, map_pow, map_pow, hG', ← sub_eq_zero,
        show projMap (H := H) f π U G = _ from hqapp g]
      exact (smul_sub _ _ _).symm.trans hm
    refine ⟨m + n, (⟨G ^ m • t₀, hmem⟩ : equivariantSections f π α hα V U), Subtype.ext ?_⟩
    change (totalRes f π (hle g)).toLinearMap.rTensor V (G ^ m • t₀) =
      (gD ^ (m + n) • s').1
    rw [BunG.rTensor_algHom_smul, ht₀, map_pow, smul_smul, ← pow_add, hG, Submodule.coe_smul,
      smul_total, map_pow]
    rfl
  · let t' : equivariantSections f π α hα V U := t
    obtain ⟨n, hn⟩ := BunG.exists_pow_smul_eq_zero_of_rTensor (totalRes f π (hle g)) _
      (htot g).2 t'.1 (congrArg Subtype.val ht)
    refine ⟨n, Subtype.ext ?_⟩
    change (g ^ n • t').1 = 0
    rw [Submodule.coe_smul, smul_total, map_pow]
    exact hn

end ClassicalLanglands

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The bundle associated with a torsor and a representation is quasi-coherent. -/
theorem isQuasicoherent_associatedBundle (V : FDComod.{u, u} k H) :
    (P.associatedBundle V).IsQuasicoherent :=
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have : IsAffineHom P.proj.left := P.isAffineHom_proj
  ClassicalLanglands.isQuasicoherent_associatedBundle _ _ _ _ V

end AlgebraicGeometry.SchemeTorsor
