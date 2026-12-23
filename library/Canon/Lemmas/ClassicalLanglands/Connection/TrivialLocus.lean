import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Flat
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ZeroCycles
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.KernelLocusComplex

/-!
# The locus where a family of line bundles is trivial, near a point

Let `M` be a line bundle on a scheme `X` proper over a Noetherian local ring `R`, flat over `R`,
trivial on the closed fibre, and let the closed fibre have only constant functions. There is a
proper ideal `I` such that `M` is trivial over `R ⧸ I`, and a local `R`-algebra with the residue
field of `R` over which `M` is trivial kills `I`. This is the local form of the seesaw theorem.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_trivialLocus`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec R} {M : X.Modules} {ι : Type}
  [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}

/-- Elements of degree zero with equal components are equal. -/
theorem cechCoord_injective {x y : (cechModuleComplex f U M).X 0}
    (h : ∀ a, cechCoord f U M a x = cechCoord f U M a y) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_cechFaceCoord f U M 0 _ fun s hs => ?_)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
  have h' : cechCoord f U M a (x - y) = 0 := by rw [map_sub, h a, sub_self]
  have h'' := congrArg (M.res (le_of_eq (by simp) : ({a} : Finset ι).inf U ≤ U a)) h'
  change M.res _ (M.res _ _) = M.res _ 0 at h''
  rw [res_res, res_self] at h''
  exact h''.trans (map_zero (M.presheaf.map _).hom)

omit [LinearOrder ι] [Fintype ι] in
/-- The preimages of a cover form a cover. -/
theorem iSup_preimageCover {X' : Scheme.{u}} (g : X' ⟶ X) (hU : ⨆ a, U a = ⊤) :
    ⨆ a, preimageCover g U a = ⊤ := by
  rw [← g.preimage_iSup, hU]
  exact g.preimage_top

variable {S S' : CommRingCat.{u}} [Algebra R S] [Algebra R S'] {X' X'' : Scheme.{u}}
  {f' : X' ⟶ Spec S} {f'' : X'' ⟶ Spec S'} {g : X' ⟶ X} {h : X'' ⟶ X'}

/-- Components of degree zero terms are compatible with a second base change. -/
theorem cechCoord_baseChange_comp (π : S →ₐ[R] S')
    (hh : h ≫ f' = f'' ≫ Spec.map (CommRingCat.ofHom π.toRingHom))
    {Θ : S ⊗[R] (cechModuleComplex f U M).X 0 ≃+
      (cechModuleComplex f' (preimageCover g U) ((pullback g).obj M)).X 0}
    (hΘ : ∀ (s : S) x a, cechCoord f' (preimageCover g U) ((pullback g).obj M) a (Θ (s ⊗ₜ x)) =
      baseToSections f' (g ⁻¹ᵁ U a) s • pullbackSectionHom g M le_rfl (cechCoord f U M a x))
    {Θ' : S' ⊗[R] (cechModuleComplex f U M).X 0 ≃+
      (cechModuleComplex f'' (preimageCover (h ≫ g) U) ((pullback (h ≫ g)).obj M)).X 0}
    (hΘ' : ∀ (s : S') x a,
      cechCoord f'' (preimageCover (h ≫ g) U) ((pullback (h ≫ g)).obj M) a (Θ' (s ⊗ₜ x)) =
        baseToSections f'' ((h ≫ g) ⁻¹ᵁ U a) s •
          pullbackSectionHom (h ≫ g) M le_rfl (cechCoord f U M a x))
    (w : S ⊗[R] (cechModuleComplex f U M).X 0) (a : ι) :
    cechCoord f'' (preimageCover (h ≫ g) U) ((pullback (h ≫ g)).obj M) a
        (Θ' (LinearMap.rTensor _ π.toLinearMap w)) =
      ((pullbackComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ U a)
        (pullbackSectionHom h ((pullback g).obj M)
          (show (h ≫ g) ⁻¹ᵁ U a ≤ h ⁻¹ᵁ (g ⁻¹ᵁ U a) from le_rfl)
          (cechCoord f' (preimageCover g U) ((pullback g).obj M) a (Θ w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul s x =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hΘ', hΘ, pullbackSection_smul,
      Hom.app_smul, pullbackComp_hom_pullbackSection]
    congr 1
    rw [baseToSections_eq_appLE, baseToSections_eq_appLE, ← ConcreteCategory.comp_apply,
      Category.assoc, Scheme.Hom.appLE_comp_appLE]
    simp only [hh]
    have e : CommRingCat.ofHom π.toRingHom ≫ (Scheme.ΓSpecIso S').inv =
        (Scheme.ΓSpecIso S).inv ≫ (Spec.map (CommRingCat.ofHom π.toRingHom)).appTop :=
      Scheme.ΓSpecIso_inv_naturality _
    change (CommRingCat.ofHom π.toRingHom ≫ (Scheme.ΓSpecIso S').inv ≫ f''.appLE ⊤ _ _).hom s = _
    rw [reassoc_of% e, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]

omit [LinearOrder ι] [Fintype ι] in
/-- On a scheme proper over a local ring, a section that generates on the closed fibre generates. -/
theorem isGenerator_of_pullback_fibre [IsLocalRing S] [IsProper f'] {L : X'.Modules}
    (hL : L.IsInvertible) {K : CommRingCat.{u}} (hK : IsField K) {π : S ⟶ K}
    {f₀ : X'' ⟶ Spec K} (H : IsPullback h f₀ f' (Spec.map π)) (hπ : Function.Surjective π)
    {z : Γ(L, ⊤)}
    (hz : IsGenerator ((pullback h).obj L)
      (pullbackSectionHom h L (show (⊤ : X''.Opens) ≤ h ⁻¹ᵁ ⊤ from le_rfl) z)) :
    IsGenerator L z := by
  refine isGenerator_of_locally fun y => ?_
  let O : Set X' := {y | ∃ W : X'.Opens, y ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) z)}
  have hO : IsOpen O := isOpen_iff_forall_mem_open.2 fun y ⟨W, hy, hW⟩ =>
    ⟨W, fun y' hy' => ⟨W, hy', hW⟩, W.2, hy⟩
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
  suffices hall : O = Set.univ from hall.ge (Set.mem_univ y)
  by_contra hne'
  obtain ⟨y', hy', hclosed⟩ := IsClosed.exists_closed_singleton hO.isClosed_compl
    (Set.nonempty_compl.2 hne')
  refine hy' ?_
  have hclosedImage : IsClosed {f' y'} := by
    simpa using f'.isClosedMap _ hclosed
  have hrange : f' y' ∈ Set.range (Spec.map π) := by
    let := hK.toField
    refine ⟨IsLocalRing.closedPoint K, ?_⟩
    have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (f' y')).1 hclosedImage
    refine PrimeSpectrum.ext ?_
    rw [IsLocalRing.eq_maximalIdeal hmax]
    exact IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π.hom hπ)
  obtain ⟨y₀, hy₀⟩ : y' ∈ Set.range h := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 H.isoPullback.hom.surjective, Set.image_univ, Scheme.Pullback.range_fst]
    exact hrange
  obtain ⟨W, hW, hWgen⟩ := exists_isGenerator_res_of_pullback hL h hz y₀
  exact ⟨W, hy₀ ▸ hW, hWgen⟩

variable [IsLocalRing R] [IsNoetherianRing R] [IsProper f]

/-- Near a point over which a family of line bundles is trivial, the locus where it is trivial is
cut out by an ideal. -/
theorem exists_trivialLocus (hM : M.IsInvertible) (hflat : IsFlatOverSpec f M)
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField R))} {g₀ : X₀ ⟶ X}
    (H₀ : IsPullback g₀ f₀ f
      (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))))
    (htriv : Nonempty ((pullback g₀).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf))
    (hconst : Function.Bijective (baseToSections f₀ ⊤)) :
    ∃ I : Ideal R, I ≤ IsLocalRing.maximalIdeal R ∧
      (∀ (X' : Scheme.{u}) (f' : X' ⟶ Spec (.of (R ⧸ I))) (g : X' ⟶ X),
        IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))) →
          Nonempty ((pullback g).obj M ≅ SheafOfModules.unit X'.ringCatSheaf)) ∧
      ∀ (S : CommRingCat.{u}) [Algebra R S] (X' : Scheme.{u}) (f' : X' ⟶ Spec S) (g : X' ⟶ X),
        IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
          Function.Injective (baseToSections f' ⊤) →
            Nonempty ((pullback g).obj M ≅ SheafOfModules.unit X'.ringCatSheaf) →
              I ≤ RingHom.ker (algebraMap R S) := by
  classical
  let κ : CommRingCat.{u} := .of (IsLocalRing.ResidueField R)
  have : X.IsSeparated := Scheme.Modules.isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := hM.isQuasicoherent
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  -- a finite affine cover
  choose V hV hxV hVle using fun x : X =>
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => (V x : Set X))
    fun x => (V x).2.mem_nhds (hxV x)
  let U : Fin t.card → X.Opens := fun a => V (t.equivFin.symm a)
  have haff : ∀ a, IsAffineOpen (U a) := fun a => hV _
  have hU : ⨆ a, U a = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [U] using hxy⟩
  let C := cechModuleComplex f U M
  have hfinC : ∀ i, Module.Finite R (C.homology i) := fun i => by
    have hco : coherent M := ⟨inferInstance, fun W hW =>
      have := hM.invertible_sections hW
      inferInstance⟩
    have hfin := (isExactClass_hasFiniteCech f haff).of_coherent
      (fun η ↦ exists_isTestModule_hasFiniteCech f hU haff η) hco
    obtain ⟨q, rfl⟩ | hi := em (∃ q : ℕ, (q : ℤ) = i)
    · have := hfin q
      exact Module.Finite.equiv (cechModuleComplexHomologyIso f M q).symm.toLinearEquiv
    · have : Subsingleton (C.homology i) := ModuleCat.subsingleton_of_isZero
        ((FinsetComplex.complex (cechModuleSystem f U M)).extend_exactAt
          ComplexShape.embeddingUpNat i fun q hq ↦ hi ⟨q, hq⟩).isZero_homology
      infer_instance
  -- the closed fibre: one cycle, a generator
  obtain ⟨Θ₀, hd₀, hΘ₀⟩ := exists_cechCoord_baseChange (S := κ) M H₀ haff
  let M₀ := (pullback g₀).obj M
  obtain ⟨e₀⟩ := htriv
  let z₀ : Γ(M₀, ⊤) := e₀.inv.app ⊤ (1 : Γ(X₀, ⊤))
  have hz₀ : IsGenerator M₀ z₀ := isGenerator_of_iso_unit e₀
  obtain ⟨x₀, hx₀, hx₀z⟩ := exists_cycle_of_section f₀ (preimageCover g₀ U) M₀ z₀
  let v := Θ₀.symm x₀
  have hv : ∀ a, cechCoord f₀ (preimageCover g₀ U) M₀ a (Θ₀ v) = M₀.res le_top z₀ := fun a => by
    rw [Θ₀.apply_symm_apply]
    exact hx₀z a
  have hscal : ∀ (c : κ) w a, cechCoord f₀ (preimageCover g₀ U) M₀ a (Θ₀ (c • w)) =
      baseToSections f₀ (g₀ ⁻¹ᵁ U a) c • cechCoord f₀ (preimageCover g₀ U) M₀ a (Θ₀ w) := by
    intro c w a
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
    | tmul s x => rw [smul_tmul', hΘ₀, hΘ₀, smul_eq_mul, map_mul, mul_smul]
  have hne : ∀ z : Γ(M₀, ⊤), IsGenerator M₀ z → z ≠ 0 := fun z hz hz0 => by
    have h01 : (0 : Γ(X₀, ⊤)) = 1 := (hz ⊤ le_rfl).1 (by simp [hz0, Modules.res])
    exact zero_ne_one (hconst.1 ((map_zero (baseToSections f₀ ⊤).hom).trans
      (h01.trans (map_one (baseToSections f₀ ⊤).hom).symm)))
  have hloc : ∀ z z' : Γ(M₀, ⊤), (∀ a, M₀.res (le_top : g₀ ⁻¹ᵁ U a ≤ ⊤) z = M₀.res le_top z') →
      z = z' := fun z z' he =>
    TopCat.Sheaf.eq_of_locally_eq' ⟨M₀.presheaf, M₀.isSheaf⟩ (preimageCover g₀ U) ⊤
      (fun _ => homOfLE le_top) (iSup_preimageCover g₀ hU).ge z z' he
  have hv0 : v ≠ 0 := fun h0 => hne z₀ hz₀ (hloc _ _ fun a => by
    rw [← hv a, h0, map_zero, map_zero]
    exact (map_zero (M₀.presheaf.map _).hom).symm)
  have hdv : (C.d 0 1).hom.baseChange κ v = 0 := (hd₀ v).2 (by
    rw [Θ₀.apply_symm_apply]
    exact hx₀)
  have hker : ∀ w, (C.d 0 1).hom.baseChange κ w = 0 → ∃ c : κ, w = c • v := fun w hw => by
    obtain ⟨z, hz⟩ := exists_section_of_cycle f₀ (preimageCover g₀ U) M₀
      (iSup_preimageCover g₀ hU) (Θ₀ w) ((hd₀ w).1 hw)
    obtain ⟨r, hr⟩ := (hz₀ ⊤ le_rfl).2 z
    obtain ⟨c, rfl⟩ := hconst.2 r
    refine ⟨c, Θ₀.injective (cechCoord_injective fun a => ?_)⟩
    rw [hscal, hv, ← hz a, ← hr, res_self, res_smul, baseToSections_res]
  obtain ⟨I, hIm, ⟨x, hx, hx0⟩, hI⟩ :=
    C.exists_kernelLocus (Fintype.card (Fin t.card)) (flat_cechModuleComplex f hflat haff) hfinC
      hv0 hdv hker
  refine ⟨I, hIm, fun X' f' g H => ?_, fun S _ X' f' g H hinj hS a ha => ?_⟩
  · let π : R ⧸ I →ₐ[R] κ := Ideal.Quotient.factorₐ R hIm
    have hπ : CommRingCat.ofHom (algebraMap R (R ⧸ I)) ≫ CommRingCat.ofHom π.toRingHom =
        CommRingCat.ofHom (algebraMap R κ) := CommRingCat.hom_ext π.comp_algebraMap
    obtain ⟨h₀, hg₀, hh⟩ : ∃ h₀ : X₀ ⟶ X',
        h₀ ≫ g = g₀ ∧ h₀ ≫ f' = f₀ ≫ Spec.map (CommRingCat.ofHom π.toRingHom) :=
      ⟨H.lift g₀ (f₀ ≫ Spec.map (CommRingCat.ofHom π.toRingHom))
        (by rw [Category.assoc, ← Spec.map_comp, hπ, H₀.w]), H.lift_fst _ _ _, H.lift_snd _ _ _⟩
    subst hg₀
    obtain ⟨Θ, hd, hΘ⟩ := exists_cechCoord_baseChange (S := .of (R ⧸ I)) M H haff
    obtain ⟨z, hz⟩ := exists_section_of_cycle f' (preimageCover g U) _ (iSup_preimageCover g hU)
      (Θ (1 ⊗ₜ x)) ((hd _).1 (by rw [LinearMap.baseChange_tmul]; exact hx))
    obtain ⟨c, hc⟩ := hker (1 ⊗ₜ x) (by
      have h' := congrArg (LinearMap.rTensor (C.X 1) π.toLinearMap) hx
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_zero] at h'
      rw [LinearMap.baseChange_tmul]
      exact h')
    have hc0 : c ≠ 0 := fun h0 => hx0 (by rw [h0, zero_smul] at hc; exact hc)
    let z' := ((pullbackComp h₀ g).hom.app M).app ⊤ (pullbackSectionHom h₀ ((pullback g).obj M)
      (show (⊤ : X₀.Opens) ≤ h₀ ⁻¹ᵁ ⊤ from le_rfl) z)
    have hz' : z' = baseToSections f₀ ⊤ c • z₀ := hloc _ _ fun a => by
      rw [res_smul, baseToSections_res, ← hv a, ← hscal, ← hc]
      have h' := cechCoord_baseChange_comp (S := .of (R ⧸ I)) (S' := κ) π hh hΘ hΘ₀ (1 ⊗ₜ x) a
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h'
      rw [h', ← hz a, pullbackSection_res, ← res_pullbackSection _ _ (le_top :
        (h₀ ≫ g) ⁻¹ᵁ U a ≤ ⊤)]
      exact res_app ((pullbackComp h₀ g).hom.app M) _ _
    have hgen : IsGenerator ((pullback h₀).obj ((pullback g).obj M)) (pullbackSectionHom h₀
        ((pullback g).obj M) (show (⊤ : X₀.Opens) ≤ h₀ ⁻¹ᵁ ⊤ from le_rfl) z) := by
      obtain ⟨e, he⟩ := hz₀.exists_iso_unit
      have hu : IsUnit (baseToSections f₀ ⊤ c) := (isUnit_iff_ne_zero.2 hc0).map _
      intro W hW
      have hbij : Function.Bijective fun r : Γ(X₀, W) => r • M₀.res hW z' := by
        have hfun : ∀ r : Γ(X₀, W), r • M₀.res hW z' =
            (r * X₀.presheaf.map (homOfLE hW).op (baseToSections f₀ ⊤ c)) • M₀.res hW z₀ :=
          fun r => by rw [hz', res_smul, mul_smul]
        exact (congrArg Function.Bijective (funext hfun)).mpr
          ((hz₀ W hW).comp (IsUnit.isUnit_iff_mulRight_bijective.1 (hu.map _)))
      let ψ := (pullbackComp h₀ g).hom.app M
      have : IsIso (ψ.app W) := Hom.isIso_iff_isIso_app.1 inferInstance W
      refine
        (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso (ψ.app W)) _).1 ?_
      refine (congrArg Function.Bijective (funext fun r => ?_)).mp hbij
      exact (congrArg (r • ·) (res_app ψ hW _)).trans (ψ.app_smul r _).symm
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun hI' =>
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (hI' ▸ hIm))
    have : IsLocalRing (R ⧸ I) :=
      .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
    have hsq : IsPullback h₀ f₀ f' (Spec.map (CommRingCat.ofHom π.toRingHom)) :=
      IsPullback.of_right (by rw [← Spec.map_comp, hπ]; exact H₀) hh H
    have hgenz : IsGenerator ((pullback g).obj M) z :=
      isGenerator_of_pullback_fibre (hM.pullback g) (Field.toIsField _) hsq (fun c => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        exact ⟨Ideal.Quotient.mk I r, rfl⟩) hgen
    obtain ⟨e, -⟩ := hgenz.exists_iso_unit
    exact ⟨e⟩
  · obtain ⟨Θ, hd, hΘ⟩ := exists_cechCoord_baseChange M H haff
    obtain ⟨e⟩ := hS
    let z := e.inv.app ⊤ (1 : Γ(X', ⊤))
    obtain ⟨y, hy, hyz⟩ := exists_cycle_of_section f' (preimageCover g U) _ z
    have hsmul : ∀ (c : S) w b, cechCoord f' (preimageCover g U) _ b (Θ (c • w)) =
        baseToSections f' (g ⁻¹ᵁ U b) c • cechCoord f' (preimageCover g U) _ b (Θ w) := by
      intro c w b
      induction w using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
      | tmul s x => rw [smul_tmul', hΘ, hΘ, smul_eq_mul, map_mul, mul_smul]
    have hax : a • Θ.symm y = 0 :=
      hI S (Θ.symm y) ((hd _).2 (by rw [Θ.apply_symm_apply]; exact hy)) a ha
    have hz0 : baseToSections f' ⊤ (algebraMap R S a) • z = 0 :=
      TopCat.Sheaf.eq_of_locally_eq' ⟨((pullback g).obj M).presheaf, ((pullback g).obj M).isSheaf⟩
        (preimageCover g U) ⊤ (fun _ => homOfLE le_top) (iSup_preimageCover g hU).ge _ _ fun b => by
          refine Eq.trans ?_ (map_zero (((pullback g).obj M).presheaf.map _).hom).symm
          change ((pullback g).obj M).res (le_top : g ⁻¹ᵁ U b ≤ ⊤) _ = 0
          rw [res_smul, baseToSections_res, ← hyz b, ← Θ.apply_symm_apply y, ← hsmul,
            algebraMap_smul, hax, map_zero, map_zero]
    rw [RingHom.mem_ker]
    refine hinj (((isGenerator_of_iso_unit e) ⊤ le_rfl).1 ?_)
    dsimp only
    rw [res_self, hz0, map_zero, zero_smul]

end AlgebraicGeometry.Scheme.Modules
