import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.DualExactness
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.LocalizedTorsion
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.ProductFibre
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Universal
import Canon.Lemmas.ClassicalLanglands.Mukai.PoincareKernel
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Local classification of families trivial at a point

Let `(B, P)` be a family of bundles in `Pic⁰` of an abelian variety `A` of dimension `g`, indexed
by an abelian variety `B` of the same dimension, additive and trivial only at the origin, and `L` a
rigidified family on `A × T` trivial at a rational point `t`. Near `(0, t)` the locus where
`P ⊗ L⁻¹` is trivial is flat over `T` and is the graph of a morphism of the local scheme at `t` to
`B`, along which `P` pulls back to `L`.

## Main results

* `AlgebraicGeometry.exists_rigidifiedLineBundle_lineClass_eq`.
* `AlgebraicGeometry.exists_flat_ideal_along_eq_one`.
* `AlgebraicGeometry.exists_lift_along_eq_of_trivial_point`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits IsLocalRing

open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A B S T : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The class of a rigidified family is trivial along the section. -/
theorem RigidifiedLineBundle.along_sectionAlong_lineClass (L : RigidifiedLineBundle η[A] S) :
    along (sectionAlong η[A] S) L.lineClass = 1 :=
  mk_eq_one_iff.2 ⟨L.rigidification⟩

/-- A class trivial along the section is that of a rigidified family. -/
theorem exists_rigidifiedLineBundle_lineClass_eq (c : (A ⊗ S).left.LineClass)
    (hc : along (sectionAlong η[A] S) c = 1) :
    ∃ L : RigidifiedLineBundle η[A] S, L.lineClass = c := by
  obtain ⟨M, hM, rfl⟩ := mk_surjective c
  exact ⟨⟨⟨M, hM⟩, (mk_eq_one_iff.1 hc).some⟩, rfl⟩

/-- The section commutes with the change of parameters, on classes. -/
theorem RigidifiedLineBundle.along_sectionAlong_along (L : RigidifiedLineBundle η[A] S) (f : T ⟶ S) :
    along (sectionAlong η[A] T) (along (A ◁ f) L.lineClass) = 1 := by
  rw [along_along, show sectionAlong η[A] T ≫ A ◁ f = f ≫ sectionAlong η[A] S from
    Over.OverMorphism.ext (sectionAlong_naturality η[A] f), ← along_along,
    L.along_sectionAlong_lineClass, along_one]

/-- The bundle of a point is trivial if and only if the class at the point is. -/
theorem nonempty_pointBundle_iso_unit_iff_along_eq_one
    (L : RigidifiedLineBundle η[A] S) (y : 𝟙_ _ ⟶ S) :
    Nonempty (pointBundle L y ≅ SheafOfModules.unit A.left.ringCatSheaf) ↔
      along (A ◁ y) L.lineClass = 1 :=
  (nonempty_pointBundle_iso_unit_iff y).trans mk_eq_one_iff.symm

/-- Families with equal classes at two points have isomorphic bundles there. -/
theorem nonempty_pointBundle_iso_of_along_eq
    (L : RigidifiedLineBundle η[A] S) (M : RigidifiedLineBundle η[A] T) {y : 𝟙_ _ ⟶ S}
    {z : 𝟙_ _ ⟶ T} (h : along (A ◁ y) L.lineClass = along (A ◁ z) M.lineClass) :
    Nonempty (pointBundle L y ≅ pointBundle M z) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.1 h
  exact ⟨(Scheme.Modules.pullback _).mapIso e⟩

/-- Two rational points of an affine scheme with the same ideal are equal. -/
theorem retraction_eq_of_ker_le {C : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ C}
    {ψ ψ' : C ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _) (hψ' : φ ≫ ψ' = 𝟙 _)
    (h : RingHom.ker ψ.hom ≤ RingHom.ker ψ'.hom) : ψ' = ψ := by
  ext c
  have hc : c - φ (ψ c) ∈ RingHom.ker ψ'.hom := h (RingHom.mem_ker.2 (by
    rw [map_sub]
    exact sub_eq_zero.2 (congr($(hψ) (ψ c))).symm))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hc
  exact hc.trans congr($(hψ') (ψ c))

variable [IsAlgClosed k] [IsAbelianVariety A]

set_option maxHeartbeats 1000000 in
-- the local rings are slow to unify
/-- For a family on an affine scheme `Spec R` of finite type, trivial at a rational point `m` and
without cohomology at the other points of a closed subscheme `V(J)` whose local ring at `m` is
regular of dimension `g`, the family is trivial on a closed subscheme of the local scheme at `m`
flat over the parameters. -/
theorem exists_flat_ideal_along_eq_one {R : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ R}
    (hφ : φ.hom.FiniteType) (N : RigidifiedLineBundle η[A] (Over.mk (Spec.map φ)))
    {g : ℕ} (hg : topologicalKrullDim A.left = g)
    {ψ : R ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _)
    [(RingHom.ker ψ.hom).IsMaximal]
    (h₀ : along (A ◁ retractionPoint ψ hψ) N.lineClass = 1)
    {J : Ideal R} (hJ : J ≤ RingHom.ker ψ.hom)
    (hvan : ∀ (ψ' : R ⟶ CommRingCat.of k) (hψ' : φ ≫ ψ' = 𝟙 _), J ≤ RingHom.ker ψ'.hom →
      ψ' ≠ ψ → ∀ (i : ℕ) (α : openCohomology (⊤ : A.left.Opens)
        (pointBundle N (retractionPoint ψ' hψ')) i), α = 0)
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [Algebra C (Localization.AtPrime (RingHom.ker ψ.hom))]
    [IsLocalHom (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom)))]
    [Module.Flat C (Localization.AtPrime (RingHom.ker ψ.hom))]
    (hJC : (maximalIdeal C).map (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom))) =
      J.map (algebraMap R (Localization.AtPrime (RingHom.ker ψ.hom))))
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker ψ.hom) ⧸
      (maximalIdeal C).map (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom))))]
    (hdim : ringKrullDim (Localization.AtPrime (RingHom.ker ψ.hom) ⧸
      (maximalIdeal C).map (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom)))) = g) :
    ∃ I : Ideal (Localization.AtPrime (RingHom.ker ψ.hom)),
      I ≤ maximalIdeal _ ∧ Module.Flat C (Localization.AtPrime (RingHom.ker ψ.hom) ⧸ I) ∧
      along (A ◁ (Over.homMk (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.AtPrime (RingHom.ker ψ.hom) ⧸ I)))) (by simp) :
        Over.mk (Spec.map (φ ≫ CommRingCat.ofHom
          (algebraMap R (Localization.AtPrime (RingHom.ker ψ.hom) ⧸ I)))) ⟶
        Over.mk (Spec.map φ))) N.lineClass = 1 := by
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  let f : (A ⊗ Over.mk (Spec.map φ)).left ⟶ Spec R := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have : CompactSpace (A ⊗ Over.mk (Spec.map φ)).left :=
    QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨c, U, haff, hU⟩ := (A ⊗ Over.mk (Spec.map φ)).left.exists_finite_affine_cover
  obtain ⟨K, q, _, _, hK, _⟩ := exists_perfect_model_of_abelianVariety N (𝟙 _) hφ hg hU haff
  have hflat (i : ℤ) : Module.Flat R (K.X i) := by have := (hK i).2; infer_instance
  have := fun i ↦ (hK i).1
  have := fun i ↦ (hK i).2
  have h₀' : Nonempty (pointBundle N (retractionPoint ψ hψ ≫ 𝟙 _) ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    rwa [Category.comp_id, nonempty_pointBundle_iso_unit_iff_along_eq_one]
  obtain ⟨x₀, hx₀, hdx₀, hline⟩ :=
    exists_generator_of_trivial_point N (𝟙 _) hU haff q g hflat hψ h₀'
  have hd : ∀ i j l : ℤ, i + 1 = j → j + 1 = l → ∀ x, (K.d j l).hom ((K.d i j).hom x) = 0 :=
    fun i j l _ _ x ↦ ConcreteCategory.congr_hom (K.d_comp_d i j l) x
  have hneg : ∀ i, i < 0 → Subsingleton (K.X i) := fun i hi ↦
    ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE 0 i hi)
  have hpos : ∀ i, (g : ℤ) < i → Subsingleton (K.X i) := fun i hi ↦
    ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE g i hi)
  have hex : ∀ q' : Ideal R, q'.IsMaximal → J ≤ q' → q' ≠ (RingHom.ker ψ.hom) → ∀ i j l, i + 1 = j → j + 1 = l →
      ∀ z, (K.d j l).hom z ∈ q' • (⊤ : Submodule R (K.X l)) →
        z ∈ LinearMap.range (K.d i j).hom ⊔ q' • (⊤ : Submodule R (K.X j)) := by
    intro q' hq' hJq hne i j l hij hjl z hz
    obtain ⟨ψ', hψ', rfl⟩ := exists_retraction_of_isMaximal hφ q'
    refine mem_range_sup_smul_of_forall_openCohomology_eq_zero N (𝟙 _) hU haff q g hflat hψ'
      (fun n α ↦ ?_) hij hjl z hz
    revert α
    rw [Category.comp_id]
    exact hvan ψ' hψ' hJq (fun h ↦ hne (by rw [h])) n
  let O := Localization.AtPrime (RingHom.ker ψ.hom)
  obtain ⟨I, x, hI, hIflat, hx, hdx⟩ := CochainFamily.exists_flat_ideal_cocycle (C := C) (O := O)
    (fun i j ↦ LocalizedModule.map (RingHom.ker ψ.hom).primeCompl (K.d i j).hom)
    (fun _ _ _ ↦ CochainFamily.localizedMap_localizedMap_apply_eq_zero _ hd _) (g := g)
    (fun i hi ↦ have := hneg i hi; CochainFamily.subsingleton_localizedModule (C := fun i ↦ ↑(K.X i)) _ i)
    (fun i hi ↦ have := hpos i hi; CochainFamily.subsingleton_localizedModule (C := fun i ↦ ↑(K.X i)) _ i) hdim
    (fun r hr i j l hij hjl z hz ↦ by
      rw [hJC] at hz ⊢
      exact CochainFamily.exists_pow_smul_mem_range_sup_localizedMap _ hd hpos J hJ hex r hr i j l
        hij hjl z hz)
    (x₀ := LocalizedModule.mk x₀ 1)
    (fun h ↦ hx₀ (LocalizedModule.mem_smul_top_of_mk_mem_maximalIdeal h))
    (by
      rw [LocalizedModule.map_apply_mk]
      exact LocalizedModule.mk_mem_maximalIdeal_smul_top 1 hdx₀)
    (fun y hy ↦ by
      induction y using LocalizedModule.induction_on with
      | _ y s =>
        rw [LocalizedModule.map_apply_mk] at hy
        obtain ⟨a, ha⟩ := hline y (LocalizedModule.mem_smul_top_of_mk_mem_maximalIdeal hy)
        refine ⟨Localization.mk a s, ?_⟩
        rw [LocalizedModule.mk_smul_mk, _root_.mul_one]
        have := LocalizedModule.mk_mem_maximalIdeal_smul_top s ha
        simpa only [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_sub] using this)
  refine ⟨I, hI, hIflat, ?_⟩
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    rw [LocalizedModule.map_apply_mk] at hdx
    obtain ⟨u, hu, hux⟩ := LocalizedModule.exists_smul_mem_of_mk_mem_smul_top hdx
    let R' : CommRingCat.{u} := CommRingCat.of (O ⧸ I)
    have : Nontrivial R' := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal O).ne_top hI)
    have : IsLocalRing R' := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    let lift : O →+* k := IsLocalization.lift (M := (RingHom.ker ψ.hom).primeCompl) (g := ψ.hom)
      fun s ↦ isUnit_iff_ne_zero.2 fun h ↦ s.2 (RingHom.mem_ker.2 h)
    have hlift : ∀ a, lift (algebraMap R O a) = ψ.hom a := fun a ↦ IsLocalization.lift_eq _ a
    have hker : maximalIdeal O ≤ RingHom.ker lift := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := (RingHom.ker ψ.hom)), Ideal.map_le_iff_le_comap]
      exact fun a ha ↦ RingHom.mem_ker.2 ((hlift a).trans (RingHom.mem_ker.1 ha))
    let ρ : R ⟶ R' := CommRingCat.ofHom (algebraMap R (O ⧸ I))
    let ψ' : R' ⟶ CommRingCat.of k := CommRingCat.ofHom
      (Ideal.Quotient.lift I lift fun a ha ↦ RingHom.mem_ker.1 (hker (hI ha)))
    have hρψ : ρ ≫ ψ' = ψ := CommRingCat.hom_ext (RingHom.ext hlift)
    have h := nonempty_bundle_iso_unit_of_cocycle_mod N (𝟙 _) hU haff q g hflat hψ ρ ψ' hρψ h₀'
      (J := I.comap (algebraMap R O))
      (fun a ha ↦ RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 ha)) (x := u • x)
      (fun h ↦ hx (by
        obtain ⟨v, w, hw, hvw⟩ := ‹(RingHom.ker ψ.hom).IsMaximal›.exists_inv hu
        refine LocalizedModule.mk_mem_maximalIdeal_smul_top s ?_
        rw [← one_smul R x, ← hvw, add_smul, mul_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ v h)
          (Submodule.smul_mem_smul hw trivial)))
      (by rw [show (K.d 0 1) (u • x) = u • (K.d 0 1) x from (K.d 0 1).hom.map_smul u x]; exact hux)
    rw [Category.comp_id] at h
    exact mk_eq_one_iff.2 h

variable [CharZero k] [GrpObj B] [IsAbelianVariety B] {P : RigidifiedLineBundle η[A] B}

set_option maxHeartbeats 2000000 in
-- the rings of the product are slow to unify
/-- **The local lifting**: a rigidified family trivial at a rational point is, over the local
scheme at the point, induced by a morphism to `B`. -/
theorem exists_lift_along_eq_of_trivial_point (hpic : HasPicZeroFibres P.bundle.1)
    (hT : P.IsTensorLaw) (hzero : ∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1)
    {g : ℕ} (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
    {C : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ C} (hφ : φ.hom.FiniteType)
    (L : RigidifiedLineBundle η[A] (Over.mk (Spec.map φ)))
    {ψ : C ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _) [(RingHom.ker ψ.hom).IsMaximal]
    (hL : along (A ◁ retractionPoint ψ hψ) L.lineClass = 1) :
    ∃ f : Over.mk (Spec.map (φ ≫ CommRingCat.ofHom
        (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom))))) ⟶ B,
      along (A ◁ f) P.lineClass =
        along (A ◁ (Over.homMk (Spec.map (CommRingCat.ofHom
          (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom))))) (by simp) :
            _ ⟶ Over.mk (Spec.map φ))) L.lineClass := by
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have := IsAbelianVariety.smooth B
  have := IsAbelianVariety.isIntegral B
  -- an affine neighbourhood of the origin
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : B.left.Opens))
    (x := (η[B]).left z) trivial
  have hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W := fun z' _ ↦ by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [Subsingleton.elim z' z]
    exact hzW
  let R₀ := Γ(B.left, W)
  let φ₀ : CommRingCat.of k ⟶ R₀ := affineOpenStructureMap B.hom W
  let ψ₀ : R₀ ⟶ CommRingCat.of k := originRetraction hWe
  have hψ₀ : φ₀ ≫ ψ₀ = 𝟙 _ := originRetraction_comp hW hWe
  let b₀ : Over.mk (Spec.map φ₀) ⟶ B := affineOpenPoint hW
  have hb₀ : retractionPoint ψ₀ hψ₀ ≫ b₀ = 1 :=
    Over.OverMorphism.ext ((originRetraction_comp_fromSpec hW hWe).trans
      (congrArg Over.Hom.left (MonObj.one_eq_one B)))
  -- the product with the parameters
  let : Algebra k C := φ.hom.toAlgebra
  let : Algebra k R₀ := φ₀.hom.toAlgebra
  have : Algebra.FiniteType k C := hφ
  have : Algebra.FiniteType k R₀ := finiteType_affineOpenStructureMap B.hom hW
  let R : CommRingCat.{u} := CommRingCat.of (C ⊗[k] R₀)
  let i₁ : R₀ ⟶ R :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R₀ →ₐ[k] C ⊗[k] R₀).toRingHom
  let i₂ : C ⟶ R := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let φR : CommRingCat.of k ⟶ R := φ ≫ i₂
  have hi₁ : φ₀ ≫ i₁ = φR := CommRingCat.hom_ext (RingHom.ext fun a ↦
    (Algebra.TensorProduct.includeRight : R₀ →ₐ[k] C ⊗[k] R₀).commutes a)
  have hφR : φR.hom.FiniteType :=
    (RingHom.finiteType_algebraMap.2
      (inferInstance : Algebra.FiniteType C (C ⊗[k] R₀))).comp hφ
  let ψc : C →ₐ[k] k := ⟨ψ.hom, fun a ↦ congr($(hψ) a)⟩
  let π : R ⟶ R₀ := CommRingCat.ofHom (Algebra.TensorProduct.toFibre ψc).toRingHom
  have hi₁π : i₁ ≫ π = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun r ↦ by
    change Algebra.TensorProduct.toFibre ψc (1 ⊗ₜ r) = r
    rw [Algebra.TensorProduct.toFibre_tmul, map_one, one_smul])
  have hi₂π : i₂ ≫ π = ψ ≫ φ₀ := CommRingCat.hom_ext (RingHom.ext fun c ↦ by
    change Algebra.TensorProduct.toFibre ψc (c ⊗ₜ 1) = φ₀ (ψ c)
    rw [Algebra.TensorProduct.toFibre_tmul, Algebra.smul_def, _root_.mul_one]
    rfl)
  let ψR : R ⟶ CommRingCat.of k := π ≫ ψ₀
  have hψR : φR ≫ ψR = 𝟙 _ := by
    simp only [φR, ψR, Category.assoc, reassoc_of% hi₂π, hψ₀, Category.comp_id, hψ]
  have hψ₀surj : Function.Surjective ψ₀.hom := fun a ↦ ⟨φ₀ a, congr($(hψ₀) a)⟩
  have : (RingHom.ker ψ₀.hom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hψ₀surj
  have : (RingHom.ker ψR.hom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨φR a, congr($(hψR) a)⟩
  let Y := Over.mk (Spec.map φR)
  let pB₀ : Y ⟶ Over.mk (Spec.map φ₀) :=
    Over.homMk (Spec.map i₁) (by simp [Y, ← Spec.map_comp, hi₁])
  let pB : Y ⟶ B := pB₀ ≫ b₀
  let pT : Y ⟶ Over.mk (Spec.map φ) := Over.homMk (Spec.map i₂) (by simp [Y, φR])
  obtain ⟨N, hN⟩ := exists_rigidifiedLineBundle_lineClass_eq
    (along (A ◁ pB) P.lineClass / along (A ◁ pT) L.lineClass) (by
      rw [along_div, P.along_sectionAlong_along, L.along_sectionAlong_along, div_one])
  have hNalong : ∀ {Z : Over (Spec (CommRingCat.of k))} (h : Z ⟶ Y),
      along (A ◁ h) N.lineClass =
        along (A ◁ (h ≫ pB)) P.lineClass / along (A ◁ (h ≫ pT)) L.lineClass := fun h ↦ by
    rw [hN, along_div, along_along, along_along, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]
  -- the points over the given one
  let J : Ideal R := (RingHom.ker ψ.hom).map i₂.hom
  have hπker : RingHom.ker π.hom = J := Algebra.TensorProduct.ker_toFibre ψc
  have hJ : J ≤ RingHom.ker ψR.hom := hπker ▸ fun a ha ↦ RingHom.mem_ker.2 (by
    change ψ₀ (π a) = 0
    rw [RingHom.mem_ker.1 ha, map_zero])
  have hpT : ∀ (ψ' : R ⟶ CommRingCat.of k) (hψ' : φR ≫ ψ' = 𝟙 _), J ≤ RingHom.ker ψ'.hom →
      i₂ ≫ ψ' = ψ := fun ψ' hψ' h ↦ retraction_eq_of_ker_le hψ (by rwa [← Category.assoc])
    fun c hc ↦ h (Ideal.mem_map_of_mem i₂.hom hc)
  have hpT' : ∀ (ψ' : R ⟶ CommRingCat.of k) (hψ' : φR ≫ ψ' = 𝟙 _), J ≤ RingHom.ker ψ'.hom →
      retractionPoint ψ' hψ' ≫ pT = retractionPoint ψ hψ := fun ψ' hψ' h ↦
    Over.OverMorphism.ext (by simp [pT, retractionPoint, ← Spec.map_comp, hpT ψ' hψ' h])
  have hpB : retractionPoint ψR hψR ≫ pB = 1 := by
    rw [← hb₀, ← Category.assoc]
    congr 1
    exact Over.OverMorphism.ext (by
      simp [pB₀, retractionPoint, ← Spec.map_comp, ψR, reassoc_of% hi₁π])
  have h₀ : along (A ◁ retractionPoint ψR hψR) N.lineClass = 1 := by
    rw [hNalong, hpB, hT.along_whiskerLeft_one, hpT' ψR hψR hJ, hL, div_one]
  have hvan : ∀ (ψ' : R ⟶ CommRingCat.of k) (hψ' : φR ≫ ψ' = 𝟙 _), J ≤ RingHom.ker ψ'.hom →
      ψ' ≠ ψR → ∀ (i : ℕ) (α : openCohomology (⊤ : A.left.Opens)
        (pointBundle N (retractionPoint ψ' hψ')) i), α = 0 := by
    intro ψ' hψ' hJ' hne i α
    obtain ⟨e⟩ := nonempty_pointBundle_iso_of_along_eq N P (y := retractionPoint ψ' hψ')
      (z := retractionPoint ψ' hψ' ≫ pB) (by rw [hNalong, hpT' ψ' hψ' hJ', hL, div_one])
    have := IsAbelianVariety.isIntegral A
    have hy : retractionPoint ψ' hψ' ≫ pB ≠ 1 := by
      rw [← hb₀, ← Category.assoc]
      intro h
      have h' : i₁ ≫ ψ' = ψ₀ := Spec.map_injective (by
        simpa [pB₀, retractionPoint] using congrArg Over.Hom.left ((cancel_mono b₀).1 h))
      refine hne (CommRingCat.hom_ext (Algebra.TensorProduct.ringHom_ext ?_ ?_))
      · have := hpT ψ' hψ' hJ'
        exact congrArg CommRingCat.Hom.hom (this.trans (hpT ψR hψR hJ).symm)
      · have h'' : i₁ ≫ ψ' = i₁ ≫ ψR := by simp only [ψR, h', reassoc_of% hi₁π]
        exact congrArg CommRingCat.Hom.hom h''
    have h := forall_openCohomology_pointBundle_eq_zero hpic (fun h ↦ hy (hzero _
      ((nonempty_pointBundle_iso_unit_iff_along_eq_one P _).1 h))) i
      (α.comp (Abelian.Ext.mk₀ e.hom) (add_zero i))
    have h' := congrArg (fun β ↦ β.comp (Abelian.Ext.mk₀ e.inv) (add_zero i)) h
    simpa using h'
  -- the local rings
  let p := RingHom.ker ψ.hom
  let m := RingHom.ker ψR.hom
  have hpm : p = m.comap i₂.hom := by
    refine SetLike.ext fun c ↦ ?_
    change ψ c = 0 ↔ ψR (i₂ c) = 0
    rw [← congr($(hpT ψR hψR hJ) c)]
    rfl
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime m) :=
    (Localization.localRingHom p m i₂.hom hpm).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime m)) :=
    Localization.isLocalHom_localRingHom p m i₂.hom hpm
  have : IsScalarTower C (Localization.AtPrime p) (Localization.AtPrime m) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      (Localization.localRingHom_to_map p m i₂.hom hpm c).symm
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime m) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (Localization.AtPrime m)).2 inferInstance
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hJC : (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap _ (Localization.AtPrime m)) = J.map (algebraMap R (Localization.AtPrime m)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    rfl
  obtain ⟨e₀⟩ : Nonempty ((Localization.AtPrime m ⧸ (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap _ (Localization.AtPrime m))) ≃+*
        Localization.AtPrime (RingHom.ker ψ₀.hom)) := by
    obtain ⟨e⟩ := IsLocalization.AtPrime.nonempty_quotient_map_ker_ringEquiv π.hom
      (Algebra.TensorProduct.toFibre_surjective ψc) (RingHom.ker ψ₀.hom)
    exact ⟨(Ideal.quotEquivOfEq (hJC.trans (by rw [← hπker]; rfl))).trans e⟩
  have := isRegularLocalRing_localization_atPrime B.hom hW (RingHom.ker ψ₀.hom)
  have : IsRegularLocalRing (Localization.AtPrime m ⧸ (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap _ (Localization.AtPrime m))) := IsRegularLocalRing.of_ringEquiv e₀.symm
  obtain ⟨I, hI, hflat, htriv⟩ := exists_flat_ideal_along_eq_one hφR N hg hψR h₀ hJ hvan hJC
    ((ringKrullDim_eq_of_ringEquiv e₀).trans
      ((ringKrullDim_localization_atPrime_eq B.hom hW _).trans hB))
  -- the closed subscheme is a graph
  let D := Localization.AtPrime m ⧸ I
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top hI)
  have : IsLocalRing D :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap (Localization.AtPrime p) D) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk I) (algebraMap _ (Localization.AtPrime m))
  let ρ : R ⟶ CommRingCat.of D := CommRingCat.ofHom (algebraMap R D)
  let ιp : C ⟶ CommRingCat.of (Localization.AtPrime p) :=
    CommRingCat.ofHom (algebraMap C (Localization.AtPrime p))
  let κ : CommRingCat.of (Localization.AtPrime p) ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (algebraMap (Localization.AtPrime p) D)
  have hκ : i₂ ≫ ρ = ιp ≫ κ := CommRingCat.hom_ext (RingHom.ext fun c ↦
    congrArg (Ideal.Quotient.mk I) (IsScalarTower.algebraMap_apply C (Localization.AtPrime p)
      (Localization.AtPrime m) c))
  let t : Over.mk (Spec.map (φR ≫ ρ)) ⟶ Y := Over.homMk (Spec.map ρ) (by simp [Y])
  have ht : along (A ◁ (t ≫ pB)) P.lineClass = along (A ◁ (t ≫ pT)) L.lineClass := by
    rw [← div_eq_one, ← hNalong]
    exact htriv
  let e₁ : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[Localization.AtPrime p] D) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let e₂ : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[Localization.AtPrime p] D) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      D →ₐ[Localization.AtPrime p] D ⊗[Localization.AtPrime p] D).toRingHom
  have he : κ ≫ e₁ = κ ≫ e₂ := CommRingCat.hom_ext (RingHom.ext fun c ↦
    ((Algebra.TensorProduct.includeRight :
      D →ₐ[Localization.AtPrime p] D ⊗[Localization.AtPrime p] D).commutes c).symm)
  have heC : i₂ ≫ ρ ≫ e₁ = i₂ ≫ ρ ≫ e₂ := by
    rw [reassoc_of% hκ, reassoc_of% hκ, he]
  let Z₂ := Over.mk (Spec.map (φR ≫ ρ ≫ e₁))
  let h₁ : Z₂ ⟶ Over.mk (Spec.map (φR ≫ ρ)) :=
    Over.homMk (Spec.map e₁) (by simp [Z₂])
  let h₂ : Z₂ ⟶ Over.mk (Spec.map (φR ≫ ρ)) := Over.homMk (Spec.map e₂) (by
    simp only [Z₂, Over.mk_hom, ← Spec.map_comp, φR, Category.assoc, heC])
  have hpTeq : h₁ ≫ t ≫ pT = h₂ ≫ t ≫ pT := Over.OverMorphism.ext (by
    simp only [h₁, h₂, t, pT, Over.comp_left, Over.homMk_left, ← Spec.map_comp, Category.assoc,
      heC])
  have htt : ∀ {Z : Over (Spec (CommRingCat.of k))} (h : Z ⟶ Over.mk (Spec.map (φR ≫ ρ))),
      along (A ◁ (h ≫ t ≫ pB)) P.lineClass = along (A ◁ (h ≫ t ≫ pT)) L.lineClass := fun h ↦ by
    rw [MonoidalCategory.whiskerLeft_comp A h (t ≫ pB),
      MonoidalCategory.whiskerLeft_comp A h (t ≫ pT), ← along_along, ht, along_along]
  have hpBeq : h₁ ≫ t ≫ pB = h₂ ≫ t ≫ pB :=
    hT.eq_of_along_eq hzero (by rw [htt, htt, hpTeq])
  have heB : i₁ ≫ ρ ≫ e₁ = i₁ ≫ ρ ≫ e₂ := Spec.map_injective (by
    have h : h₁ ≫ t ≫ pB₀ = h₂ ≫ t ≫ pB₀ := (cancel_mono b₀).1 (by
      simpa only [pB, Category.assoc] using hpBeq)
    simpa [h₁, h₂, t, pB₀, Spec.map_comp] using congrArg Over.Hom.left h)
  have heR : ρ ≫ e₁ = ρ ≫ e₂ := CommRingCat.hom_ext (Algebra.TensorProduct.ringHom_ext
    (congrArg CommRingCat.Hom.hom heC) (congrArg CommRingCat.Hom.hom heB))
  have hbij : Function.Bijective (algebraMap (Localization.AtPrime p) D) :=
    ClassicalLanglands.Flatness.bijective_algebraMap_of_tmul_one_eq fun d ↦ by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      have h := IsLocalization.ringHom_ext m.primeCompl
        (j := e₁.hom.comp (Ideal.Quotient.mk I)) (k := e₂.hom.comp (Ideal.Quotient.mk I))
        (congrArg CommRingCat.Hom.hom heR)
      exact congr($h d)
  have : IsIso κ := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have hj : (φR ≫ ρ) ≫ inv κ = φ ≫ ιp := by
    simp only [φR, Category.assoc, reassoc_of% hκ, IsIso.hom_inv_id, Category.comp_id]
  let j : Over.mk (Spec.map (φ ≫ ιp)) ⟶ Over.mk (Spec.map (φR ≫ ρ)) :=
    Over.homMk (Spec.map (inv κ)) (by simp only [Over.mk_hom, ← Spec.map_comp, hj])
  refine ⟨j ≫ t ≫ pB, ?_⟩
  rw [htt]
  congr 3
  exact Over.OverMorphism.ext (by
    simp only [j, t, pT, Over.comp_left, Over.homMk_left, ← Spec.map_comp, Category.assoc, hκ,
      IsIso.hom_inv_id, Category.comp_id]
    rfl)

end AlgebraicGeometry
