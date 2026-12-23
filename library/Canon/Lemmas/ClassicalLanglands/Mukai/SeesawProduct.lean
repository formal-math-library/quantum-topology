import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.Seesaw
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The seesaw theorem over any reduced base

Let `q : Z ⟶ S` have a section. A line bundle on `Z` trivial along the section is trivial as soon
as it is trivial over every affine open of `S` and the functions over these are those of the open:
the trivialisations normalised along the section glue. For a product of a proper integral scheme
over an algebraically closed field with a reduced scheme locally of finite type, it is enough that
the line bundle be trivial on the slices over the rational points.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_locally`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_forall_isAffineOpen`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_forall_slice`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z S : Scheme.{u}}

/-- **Gluing normalised trivialisations**: an invertible module trivial along a section of
`q : Z ⟶ S` and with a generator over a neighbourhood of each point of `S`, the functions over
affine opens being those of the open, is trivial. -/
theorem nonempty_iso_unit_of_locally (q : Z ⟶ S) (e : S ⟶ Z) (he : e ≫ q = 𝟙 S)
    {M : Z.Modules} (hM : M.IsInvertible)
    (τ : (pullback e).obj M ≅ SheafOfModules.unit S.ringCatSheaf)
    (hconst : ∀ W : S.Opens, IsAffineOpen W → Function.Bijective (q.app W))
    (hgen : ∀ x : S, ∃ W : S.Opens, x ∈ W ∧ ∃ s : Γ(M, q ⁻¹ᵁ W), IsGenerator M s) :
    Nonempty (M ≅ SheafOfModules.unit Z.ringCatSheaf) := by
  let t : Γ((pullback e).obj M, ⊤) := τ.inv.app ⊤ (1 : Γ(S, ⊤))
  have ht : IsGenerator ((pullback e).obj M) t := isGenerator_of_iso_unit τ
  have hle : ∀ W : S.Opens, W ≤ e ⁻¹ᵁ (q ⁻¹ᵁ W) := fun W ↦ by
    rw [← Scheme.Hom.comp_preimage, he]; exact le_rfl
  have hqe : ∀ (W : S.Opens) (a : Γ(S, W)), e.appLE (q ⁻¹ᵁ W) W (hle W) (q.app W a) = a :=
    fun W a ↦ by
      rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
      simp only [he]
      exact (ConcreteCategory.congr_hom ((𝟙 S : S ⟶ S).appLE_eq_app (U := W)) a).trans rfl
  -- the generators with the given value
  let Good : S.Opens → Prop := fun W ↦
    IsAffineOpen W ∧ ∃ s : Γ(M, q ⁻¹ᵁ W), IsGenerator M s
  have hbasis : ∀ (x : S) (V : S.Opens), x ∈ V → ∃ W, Good W ∧ x ∈ W ∧ W ≤ V := fun x V hxV ↦ by
    obtain ⟨U, hxU, s, hs⟩ := hgen x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U ⊓ V from ⟨hxU, hxV⟩) (U ⊓ V).2
    exact ⟨W, ⟨hW, _, hs.res (q.preimage_mono fun y hy ↦ (hWU hy).1)⟩, hxW, fun y hy ↦ (hWU hy).2⟩
  have hnorm : ∀ W : S.Opens, Good W → ∃ s : Γ(M, q ⁻¹ᵁ W), IsGenerator M s ∧
      pullbackSectionHom e M (hle W) s = ((pullback e).obj M).res le_top t := fun W hW ↦ by
    obtain ⟨s₀, hs₀⟩ := hW.2
    obtain ⟨a, ha⟩ := ((hs₀.pullbackSection_of_le e hM.isQuasicoherent (hle W)) W le_rfl).2
      (((pullback e).obj M).res le_top t)
    obtain ⟨b, hb⟩ := (ht W le_top).2 (pullbackSectionHom e M (hle W) s₀)
    simp only [res_self] at ha
    dsimp only at hb
    have hab : b * a = 1 := ((hs₀.pullbackSection_of_le e hM.isQuasicoherent (hle W)) W le_rfl).1 (by
      simp only [res_self, mul_smul, one_smul, ha, hb])
    refine ⟨q.app W a • s₀, fun V hV ↦ ?_, by rw [pullbackSection_smul, hqe, ha]⟩
    have hu : IsUnit (Z.presheaf.map (homOfLE hV).op (q.app W a)) :=
      ((IsUnit.of_mul_eq_one b ((mul_comm a b).trans hab)).map (q.app W).hom).map _
    simp only [res_smul, smul_smul]
    exact (hs₀ V hV).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)
  choose s hs hval using hnorm
  -- they are unique
  have huniq : ∀ (W : S.Opens) (hW : Good W) (s' : Γ(M, q ⁻¹ᵁ W)),
      pullbackSectionHom e M (hle W) s' = ((pullback e).obj M).res le_top t → s' = s W hW := by
    intro W hW s' h'
    obtain ⟨c, rfl⟩ := (hs W hW (q ⁻¹ᵁ W) le_rfl).2 s'
    obtain ⟨b, rfl⟩ := (hconst W hW.1).2 c
    simp only [res_self] at h' ⊢
    rw [pullbackSection_smul, hqe, hval] at h'
    obtain rfl : b = 1 := (ht W le_top).1 (h'.trans (one_smul Γ(S, W) _).symm)
    rw [map_one, one_smul]
  have hres : ∀ (W W' : S.Opens) (hW : Good W) (hW' : Good W') (h : W' ≤ W),
      M.res (q.preimage_mono h) (s W hW) = s W' hW' := fun W W' hW hW' h ↦ by
    refine huniq W' hW' _ ?_
    rw [pullbackSection_res, ← res_pullbackSection M (hle W) h, hval, res_res]
  -- and glue
  let ι := {W : S.Opens // Good W}
  let D : ι → Z.Opens := fun W ↦ q ⁻¹ᵁ W.1
  let F : TopCat.Sheaf Ab.{u} Z := ⟨M.presheaf, M.isSheaf⟩
  have hcov : (⊤ : Z.Opens) ≤ ⨆ W, D W := fun z _ ↦ by
    obtain ⟨W, hW, hzW, -⟩ := hbasis (q z) ⊤ trivial
    exact Opens.mem_iSup.2 ⟨⟨W, hW⟩, hzW⟩
  obtain ⟨σ, hσ, -⟩ := F.existsUnique_gluing' D ⊤ (fun _ ↦ homOfLE le_top) hcov
    (fun W ↦ s W.1 W.2) fun W W' ↦ by
      let E : {V : ι // V.1 ≤ W.1 ⊓ W'.1} → Z.Opens := fun V ↦ D V.1
      have hE : ∀ V : {V : ι // V.1 ≤ W.1 ⊓ W'.1}, E V ≤ D W ⊓ D W' := fun V ↦
        le_inf (q.preimage_mono (V.2.trans inf_le_left))
          (q.preimage_mono (V.2.trans inf_le_right))
      refine F.eq_of_locally_eq' E _ (fun V ↦ homOfLE (hE V)) (fun z hz ↦ ?_) _ _ fun V ↦ ?_
      · obtain ⟨V, hV, hzV, hVW⟩ := hbasis (q z) (W.1 ⊓ W'.1) hz
        exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, hVW⟩, hzV⟩
      · change M.res (hE V) (M.res inf_le_left (s W.1 W.2)) =
          M.res (hE V) (M.res inf_le_right (s W'.1 W'.2))
        rw [res_res, res_res]
        exact (hres _ _ W.2 V.1.2 (V.2.trans inf_le_left)).trans
          (hres _ _ W'.2 V.1.2 (V.2.trans inf_le_right)).symm
  refine nonempty_iso_unit_of_forall_isGenerator σ fun z ↦ ?_
  obtain ⟨W, hzW⟩ := Opens.mem_iSup.1 (hcov (Set.mem_univ z))
  exact ⟨D W, hzW, (congrArg (IsGenerator M) (hσ W)).mpr (hs W.1 W.2)⟩

/-- An invertible module trivial along a section and with a generator over every affine open,
over which the functions are those of the open, is trivial. -/
theorem nonempty_iso_unit_of_forall_isAffineOpen (q : Z ⟶ S) (e : S ⟶ Z) (he : e ≫ q = 𝟙 S)
    {M : Z.Modules} (hM : M.IsInvertible)
    (τ : (pullback e).obj M ≅ SheafOfModules.unit S.ringCatSheaf)
    (hconst : ∀ W : S.Opens, IsAffineOpen W → Function.Bijective (q.app W))
    (hgen : ∀ W : S.Opens, IsAffineOpen W → ∃ s : Γ(M, q ⁻¹ᵁ W), IsGenerator M s) :
    Nonempty (M ≅ SheafOfModules.unit Z.ringCatSheaf) :=
  nonempty_iso_unit_of_locally q e he hM τ hconst fun x ↦ by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨W, hxW, hgen W hW⟩

/-- A trivialisation of the pullback along an open immersion gives a generator over its image. -/
theorem exists_isGenerator_of_pullback_iso_unit (j : X ⟶ Z) [IsOpenImmersion j] {M : Z.Modules}
    (θ : (pullback j).obj M ≅ SheafOfModules.unit X.ringCatSheaf) :
    ∃ s : Γ(M, j.opensRange), IsGenerator M s := by
  have htop : (⊤ : X.Opens) ≤ j ⁻¹ᵁ j.opensRange := fun x _ ↦ ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := (bijective_pullbackSection_of_isOpenImmersion j M htop
    j.image_top_eq_opensRange).2 (θ.inv.app ⊤ (1 : Γ(X, ⊤)))
  refine ⟨s, fun V hV ↦ ?_⟩
  have hjV : j ''ᵁ (j ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hV]
  have hM' := bijective_pullbackSection_of_isOpenImmersion j M (le_refl (j ⁻¹ᵁ V)) hjV
  have hring : Function.Bijective (j.appLE V (j ⁻¹ᵁ V) le_rfl) := by
    have := j.appIso (j ⁻¹ᵁ V)
    rw [← Scheme.Hom.app_eq_appLE]
    have : IsIso (j.app V) := j.isIso_app V hV
    exact ConcreteCategory.bijective_of_isIso _
  refine (hM'.of_comp_iff' _).1 ?_
  have h1 := ((isGenerator_of_iso_unit θ) (j ⁻¹ᵁ V) le_top).comp hring
  convert h1 using 1
  funext r
  simp only [Function.comp_apply]
  rw [pullbackSection_smul, pullbackSection_res, ← hs, res_pullbackSection]

/-- The rational point below a homomorphism onto a field from an algebra of finite type over an
algebraically closed field. -/
theorem bijective_comp_of_surjective {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    {A : Type u} [CommRing A] {ι : k →+* A} (hι : ι.FiniteType) {φ : A →+* K}
    (hφ : Function.Surjective φ) : Function.Bijective (φ.comp ι) := by
  let := (φ.comp ι).toAlgebra
  have : Algebra.FiniteType k K := (RingHom.FiniteType.of_surjective φ hφ).comp hι
  have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- **The seesaw theorem for a product**: on the product of a proper integral scheme over an
algebraically closed field with a reduced scheme locally of finite type, a line bundle trivial
along a section and on the slices over rational points is trivial. -/
theorem nonempty_iso_unit_of_forall_slice {k : Type u} [Field k] [IsAlgClosed k]
    {f : X ⟶ Spec (.of k)} [IsProper f] [IsIntegral X] {c : S ⟶ Spec (.of k)}
    [LocallyOfFiniteType c] [_root_.AlgebraicGeometry.IsReduced S] {p : Z ⟶ X} {q : Z ⟶ S}
    (H : IsPullback p q f c) (e : S ⟶ Z) (he : e ≫ q = 𝟙 S) {M : Z.Modules} (hM : M.IsInvertible)
    (τ : (pullback e).obj M ≅ SheafOfModules.unit S.ringCatSheaf)
    (hslice : ∀ b : Spec (.of k) ⟶ S, b ≫ c = 𝟙 _ → ∀ j : X ⟶ Z, j ≫ p = 𝟙 X → j ≫ q = f ≫ b →
      Nonempty ((pullback j).obj M ≅ SheafOfModules.unit X.ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit Z.ringCatSheaf) := by
  have hf := bijective_appTop_of_universallyClosed f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hW : ∀ W : S.Opens, ∀ hW : IsAffineOpen W,
      let w := hW.fromSpec
      let f' := pullback.snd q w
      Function.Bijective f'.appTop ∧
        Nonempty ((Modules.pullback (pullback.fst q w)).obj M ≅
          SheafOfModules.unit (Limits.pullback q w).ringCatSheaf) := fun W hW ↦ by
    intro w f'
    have HW : IsPullback (pullback.fst q w ≫ p) f' f (w ≫ c) :=
      (IsPullback.of_hasPullback q w).paste_horiz H
    have : Flat f' := MorphismProperty.of_isPullback HW inferInstance
    have : IsProper f' := MorphismProperty.of_isPullback HW inferInstance
    refine ⟨bijective_appTop_snd HW hf, ?_⟩
    have hι : ((Scheme.ΓSpecIso (.of k)).inv ≫ c.appLE ⊤ W le_top).hom.FiniteType :=
      (c.finiteType_appLE (isAffineOpen_top _) hW le_top).comp
        (RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
    let ι := (Scheme.ΓSpecIso (.of k)).inv ≫ c.appLE ⊤ W le_top
    have hwc : w ≫ c = Spec.map ι := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top _) hW le_top, Spec.map_comp,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    let := ι.hom.toAlgebra
    have : Algebra.FiniteType k Γ(S, W) := hι
    have : IsNoetherianRing Γ(S, W) := Algebra.FiniteType.isNoetherianRing k _
    have : IsJacobsonRing Γ(S, W) := isJacobsonRing_of_finiteType (A := k)
    let eW : Spec Γ(S, W) ⟶ Limits.pullback q w :=
      pullback.lift (w ≫ e) (𝟙 _) (by simp [he])
    have heW : eW ≫ pullback.fst q w = w ≫ e := pullback.lift_fst _ _ _
    refine nonempty_iso_unit_of_forall_fibre (f := f') (hM.pullback _) eW (pullback.lift_snd _ _ _)
      ((pullbackComp eW _).app M ≪≫ (pullbackCongr heW).app M ≪≫ ((pullbackComp w e).app M).symm ≪≫
        (Modules.pullback w).mapIso τ ≪≫ pullbackUnitIso w) ?_
    intro K _ φ hφ X' f'' g HX'
    have HX := HX'.paste_horiz HW
    let ψ : CommRingCat.of k ⟶ .of K := ι ≫ φ
    have hψ : IsIso ψ := (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_comp_of_surjective hι hφ)
    have hcb : Spec.map φ ≫ w ≫ c = Spec.map ψ := by rw [hwc, ← Spec.map_comp]
    rw [hcb] at HX
    let u : X' ⟶ X := g ≫ pullback.fst q w ≫ p
    have : IsIso u := MorphismProperty.of_isPullback
      (P := MorphismProperty.isomorphisms Scheme) HX.flip (inferInstanceAs (IsIso (Spec.map ψ)))
    refine ⟨?_, ?_⟩
    · convert (bijective_appTop_snd HX hf).comp
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv) using 1
      funext a
      simp [baseToSections]
    let b : Spec (.of k) ⟶ S := inv (Spec.map ψ) ≫ Spec.map φ ≫ w
    have hb : b ≫ c = 𝟙 _ := by simp [b, hcb]
    let j : X ⟶ Z := H.lift (𝟙 X) (f ≫ b) (by simp [hb])
    have hj : g ≫ pullback.fst q w = u ≫ j := H.hom_ext (by simp [u, j]) (by
      rw [Category.assoc, pullback.condition, Category.assoc, H.lift_snd, ← Category.assoc u,
        HX.w, Category.assoc]
      simp [b, ← HX'.w_assoc, f'])
    obtain ⟨θ⟩ := hslice b hb j (H.lift_fst _ _ _) (H.lift_snd _ _ _)
    exact ⟨(pullbackComp g _).app M ≪≫ (pullbackCongr hj).app M ≪≫
      ((pullbackComp u j).app M).symm ≪≫ (Modules.pullback u).mapIso θ ≪≫ pullbackUnitIso u⟩
  refine nonempty_iso_unit_of_forall_isAffineOpen q e he hM τ (fun W hW' ↦ ?_) fun W hW' ↦ ?_
  · obtain ⟨hbij, -⟩ := hW W hW'
    -- the functions on the preimage of an open and on an open subscheme with that image
    have hiso : ∀ {P Q : Scheme.{u}} (j : P ⟶ Q) [IsOpenImmersion j] (V : Q.Opens)
        (hV : V = j.opensRange) (h : (⊤ : P.Opens) ≤ j ⁻¹ᵁ V),
        Function.Bijective (j.appLE V ⊤ h) := by
      intro P Q j _ V hV h
      have : IsIso (j.app V) := j.isIso_app V hV.le
      have : IsIso (P.presheaf.map (homOfLE h).op) := by
        have : IsIso (homOfLE h).op := by
          have e : (⊤ : P.Opens) = j ⁻¹ᵁ V := le_antisymm h le_top
          rw [show (homOfLE h).op = (eqToHom e).op from rfl]
          infer_instance
        infer_instance
      rw [Scheme.Hom.appLE]
      exact ConcreteCategory.bijective_of_isIso _
    let w := hW'.fromSpec
    let j := pullback.fst q w
    have hrange : q ⁻¹ᵁ W = j.opensRange := by
      rw [Scheme.Hom.opensRange_pullbackFst, hW'.opensRange_fromSpec]
    have hjtop : (⊤ : (Limits.pullback q w).Opens) ≤ j ⁻¹ᵁ q ⁻¹ᵁ W := fun x _ ↦ by
      rw [hrange]; exact ⟨x, rfl⟩
    have hwtop : (⊤ : (Spec Γ(S, W)).Opens) ≤ w ⁻¹ᵁ W := by simp [w]
    have hcomm : q.app W ≫ j.appLE _ ⊤ hjtop =
        w.appLE W ⊤ hwtop ≫ (pullback.snd q w).appTop := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [j, pullback.condition]
      rfl
    refine ((hiso j _ hrange hjtop).of_comp_iff' _).1 ?_
    have h := hbij.comp (hiso w W hW'.opensRange_fromSpec.symm hwtop)
    convert h using 1
    funext a
    exact ConcreteCategory.congr_hom hcomm a
  · obtain ⟨-, ⟨θ⟩⟩ := hW W hW'
    obtain ⟨s, hs⟩ := exists_isGenerator_of_pullback_iso_unit (pullback.fst q hW'.fromSpec) θ
    have hrange : (pullback.fst q hW'.fromSpec).opensRange = q ⁻¹ᵁ W := by
      rw [Scheme.Hom.opensRange_pullbackFst, hW'.opensRange_fromSpec]
    exact ⟨M.res hrange.ge s, hs.res hrange.ge⟩

end AlgebraicGeometry.Scheme.Modules
