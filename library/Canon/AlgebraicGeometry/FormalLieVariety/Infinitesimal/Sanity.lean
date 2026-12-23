import Canon.AlgebraicGeometry.FormalLieVariety.Infinitesimal
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.DualNumber

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme

/-- The ideal sheaf of the empty ideal is zero (`ι : V(0) → Y` is an isomorphism). -/
theorem IdealSheafData.isZero_idealModule_bot (X : Scheme.{u}) :
    IsZero (⊥ : X.IdealSheafData).idealModule := by
  have h : Mono ((SheafOfModules.forget _).map (SheafOfModules.unitToPushforwardObjUnit
      (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom)) :=
    PresheafOfModules.mono_of_injective fun U _ _ hab =>
      (ConcreteCategory.bijective_of_isIso ((⊥ : X.IdealSheafData).subschemeι.app U.unop)).1 hab
  have hm : Mono (SheafOfModules.unitToPushforwardObjUnit
      (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom) :=
    (SheafOfModules.forget _).mono_of_mono_map h
  exact isZero_kernel_of_mono (SheafOfModules.unitToPushforwardObjUnit
    (⊥ : X.IdealSheafData).subschemeι.toRingCatSheafHom)

/-- Degenerate case: the conormal sheaf of the identity embedding `X → X` is zero. -/
theorem Hom.isZero_conormalSheaf_id (X : Scheme.{u}) : IsZero (Hom.conormalSheaf (𝟙 X)) := by
  unfold Hom.conormalSheaf
  rw [Hom.ker_eq_bot_of_isIso]
  exact Functor.map_isZero _ (IdealSheafData.isZero_idealModule_bot X)

/-- The conormal sheaf of the closed subscheme cut out by `I` is `ι^*` of the ideal sheaf of `I`
itself (`ker ι = I`). -/
theorem Hom.conormalSheaf_subschemeι {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    I.subschemeι.conormalSheaf = (Modules.pullback I.subschemeι).obj I.idealModule := by
  unfold Hom.conormalSheaf
  rw [IdealSheafData.ker_subschemeι]

/-- `ι_I(x) = 0` on `U` iff `x` lies in `I` on every affine open `V ⊆ U`: the sections of the ideal
sheaf `ℐ_I = ker(O_Y → ι_* O_Z)` are the local sections of `I`. -/
theorem IdealSheafData.subschemeι_app_eq_zero_iff {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (x : Γ(Y, U)) : I.subschemeι.app U x = 0 ↔
      ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
        Y.presheaf.map (homOfLE h).op x ∈ I.ideal V := by
  have key : ∀ {V : Y.Opens} (h : V ≤ U), I.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
      I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono h)).op
        (I.subschemeι.app U x) := fun h => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  constructor
  · intro hx V h
    rw [← I.ker_subschemeι_app V, RingHom.mem_ker, key, hx, map_zero]
  · intro hx
    refine TopCat.Presheaf.section_ext I.subscheme.sheaf _ _ _ fun z hz => ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
    replace hVU : V ≤ U := hVU
    have h0 : I.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
      rw [← RingHom.mem_ker, I.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
    rw [key] at h0
    change I.subscheme.presheaf.germ _ z hz _ = I.subscheme.presheaf.germ _ z hz 0
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (I.subschemeι.preimage_mono hVU)) z hzV, h0]
    simp

/-- Affine-sections characterisation: over an affine open `U`, the sections of the ideal sheaf
`IdealSheafData.idealModule I ⊆ O_Y` are exactly `I(U) ⊆ Γ(Y, U)`. -/
theorem IdealSheafData.range_idealModule_app {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Set.range ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      I.subschemeι.toRingCatSheafHom)).val.app (op U.1)) = (I.ideal U : Set Γ(Y, U)) := by
  let f := SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
  let G := SheafOfModules.evaluation Y.ringCatSheaf (op U.1)
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    have hx : I.subschemeι.app U ((kernel.ι f).val.app (op U.1) s) = 0 :=
      congrArg (fun g => g.val.app (op U.1) s) (kernel.condition f)
    have h2 : (kernel.ι f).val.app (op U.1) s ∈ RingHom.ker (I.subschemeι.app U).hom := hx
    rw [I.ker_subschemeι_app U] at h2
    exact h2
  · intro hx
    have h2 : x ∈ RingHom.ker (I.subschemeι.app U).hom := by
      rw [I.ker_subschemeι_app U]; exact hx
    have hx' : x ∈ LinearMap.ker (G.map f).hom := h2
    refine ⟨(PreservesKernel.iso G f).inv ((ModuleCat.kernelIsoKer (G.map f)).inv ⟨x, hx'⟩), ?_⟩
    have h1 := ConcreteCategory.congr_hom (PreservesKernel.iso_inv_ι G f)
      ((ModuleCat.kernelIsoKer (G.map f)).inv ⟨x, hx'⟩)
    have h2 := ConcreteCategory.congr_hom (ModuleCat.kernelIsoKer_inv_kernel_ι (G.map f))
      ⟨x, hx'⟩
    exact h1.trans h2

/-- `Inf^0_X(Y)` is the closed subscheme cut out by `ℐ` itself. -/
theorem Hom.infinitesimalNeighborhood_zero {X Y : Scheme.{u}} (i : X ⟶ Y) :
    i.infinitesimalNeighborhood 0 = i.ker.subscheme :=
  congrArg IdealSheafData.subscheme (IdealSheafData.ext (by simp))

/-- `X = V(ℐ)` embeds in `Inf^n_X(Y)` over `Y`. -/
theorem Hom.exists_toInfinitesimalNeighborhood {X Y : Scheme.{u}} (i : X ⟶ Y) (n : ℕ) :
    ∃ j : i.ker.subscheme ⟶ i.infinitesimalNeighborhood n,
      j ≫ i.infinitesimalNeighborhoodι n = i.ker.subschemeι := by
  have h : i.ker ^ (n + 1) ≤ i.ker := IdealSheafData.le_def.mpr fun U => by
    rw [IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_self n.succ_ne_zero
  exact ⟨IdealSheafData.inclusion h, IdealSheafData.inclusion_subschemeι h⟩

/-- `gr_1(Y) = ω_i`. -/
theorem Hom.gradedPiece_one {X Y : Scheme.{u}} (i : X ⟶ Y) :
    i.gradedPiece 1 = i.conormalSheaf := by
  have h : i.ker ^ 1 = i.ker := IdealSheafData.ext (by simp)
  unfold Hom.gradedPiece Hom.conormalSheaf
  rw [h]

/-- Degenerate case: for the identity embedding, `gr_k = 0` for `k ≥ 1`. -/
theorem Hom.isZero_gradedPiece_id (X : Scheme.{u}) (k : ℕ) :
    IsZero (Hom.gradedPiece (𝟙 X) (k + 1)) := by
  have h : Hom.ker (𝟙 X) ^ (k + 1) = ⊥ := by
    rw [Hom.ker_eq_bot_of_isIso]
    exact zero_pow k.succ_ne_zero
  unfold Hom.gradedPiece
  rw [h]
  exact Functor.map_isZero _ (IdealSheafData.isZero_idealModule_bot X)

/-- `Z ⊆ Inf^n_Z(Y)`. -/
theorem _root_.CategoryTheory.Subfunctor.le_infinitesimalNeighborhood {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} (Z : Subfunctor Y) (n : ℕ) :
    Z ≤ Z.infinitesimalNeighborhood n := by
  intro U a ha
  simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨U, a, ?_, Subfunctor.mem_ofSection_obj a⟩
  refine (Scheme.fpqcTopology.over S).superset_covering ?_
    ((Scheme.fpqcTopology.over S).top_mem _)
  intro V f _
  exact ⟨V, 𝟙 V, f, ⟨⊥, zero_pow n.succ_ne_zero, Z.map _ ha⟩, Category.id_comp f⟩

/-- A covering sieve of `fpqcTopology.over S` on `U` is jointly surjective onto `U`. -/
theorem exists_mem_range_of_mem_fpqcTopology_over {S : Scheme.{u}} {U : Over S} {R : Sieve U}
    (hR : R ∈ Scheme.fpqcTopology.over S U) (x : U.left) :
    ∃ (V : Over S) (f : V ⟶ U), R f ∧ x ∈ Set.range f.left := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  have h : Sieve.overEquiv U R ∈ grothendieckTopology @Flat U.left :=
    Precoverage.toGrothendieck_mono propQCPrecoverage_le_precoverage _ hR
  obtain ⟨𝒰, h𝒰⟩ := (mem_grothendieckTopology_iff (P := @AlgebraicGeometry.Flat)).mp h
  have := instJointlySurjectivePrecoverage (P := @AlgebraicGeometry.Flat)
  have hj := h𝒰 _ _ (Presieve.ofArrows.mk (𝒰.idx x))
  rw [Sieve.overEquiv_iff] at hj
  exact ⟨_, _, hj, 𝒰.covers x⟩

/-- `Inf^n ⊆ Inf^{n+1}`: an ideal with `J^{n+1} = 0` has `J^{n+2} = 0`. -/
theorem _root_.CategoryTheory.Subfunctor.infinitesimalNeighborhood_le_succ {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} (Z : Subfunctor Y) (n : ℕ) :
    Z.infinitesimalNeighborhood n ≤ Z.infinitesimalNeighborhood (n + 1) := by
  unfold Subfunctor.infinitesimalNeighborhood
  refine iSup_le fun U => iSup_le fun a => iSup_le fun h => ?_
  refine le_iSup_of_le U (le_iSup_of_le a (le_iSup_of_le ?_ le_rfl))
  refine GrothendieckTopology.superset_covering _ (Sieve.generate_mono ?_) h
  rintro V f ⟨J, hJ, hm⟩
  exact ⟨J, by rw [pow_succ, hJ, Scheme.IdealSheafData.bot_mul], hm⟩

/-- Discriminating: `Inf^n(∅) = ∅` over every `U` with nonempty `U.left` (the constant `⊤`, which
also contains `Z`, fails this), since the empty sieve covers no nonempty scheme. -/
theorem _root_.CategoryTheory.Subfunctor.infinitesimalNeighborhood_bot_obj {S : Scheme.{u}}
    {Y : (Over S)ᵒᵖ ⥤ Type u} (n : ℕ) (U : (Over S)ᵒᵖ) [Nonempty U.unop.left] :
    ((⊥ : Subfunctor Y).infinitesimalNeighborhood n).obj U = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
  simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
  obtain ⟨U', a', hcov, g, -⟩ := ha
  obtain ⟨x⟩ := ‹Nonempty U.unop.left›
  obtain ⟨V, f, hf, -⟩ := exists_mem_range_of_mem_fpqcTopology_over hcov (g.unop.left x)
  obtain ⟨W, h, k, ⟨J, -, hJ⟩, -⟩ := hf
  exact hJ

/-- `S` itself, with `e = 𝟙`, is ind-infinitesimal. -/
theorem isIndInfinitesimal_self (S : Scheme.{u}) :
    IsIndInfinitesimal (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) := by
  intro U a
  have ha : a ∈ (⨆ n, (Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
      n).obj U := by
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨0, Subfunctor.le_infinitesimalNeighborhood _ 0 U ⟨a, rfl⟩⟩
  have h1 : (⨆ n, (Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
      n).sieveOfSection a (𝟙 U.unop) := by
    show (yoneda.obj (Over.mk (𝟙 S))).map (𝟙 U.unop).op a ∈ _
    rw [op_id, CategoryTheory.Functor.map_id]
    exact ha
  rw [Sieve.id_mem_iff_eq_top.mp h1]
  exact (Scheme.fpqcTopology.over S).top_mem _

/-- Over `S ⊔ S` with the section `inl`, every section of `Inf^n_S` lands in `inl`,
because `V(J) → V` is surjective for nilpotent `J`. -/
theorem range_left_subset_of_mem_infinitesimalNeighborhood_coprod {S : Scheme.{u}} (n : ℕ)
    {U : (Over S)ᵒᵖ} {a : U.unop ⟶ Over.mk (coprod.desc (𝟙 S) (𝟙 S))}
    (ha : a ∈ ((Subfunctor.range (yoneda.map (Over.homMk coprod.inl (coprod.inl_desc _ _) :
        Over.mk (𝟙 S) ⟶ Over.mk (coprod.desc (𝟙 S) (𝟙 S))))).infinitesimalNeighborhood n).obj U) :
    Set.range a.left ⊆ Set.range (coprod.inl : S ⟶ S ⨿ S) := by
  simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
  obtain ⟨U', a', hcov, g, rfl⟩ := ha
  rintro _ ⟨y, rfl⟩
  obtain ⟨V, f, ⟨W, h, k, ⟨J, hJ, c, hc⟩, rfl⟩, ⟨z, hz⟩⟩ :=
    exists_mem_range_of_mem_fpqcTopology_over hcov (g.unop.left y)
  obtain ⟨w, hw⟩ : h.left z ∈ Set.range J.subschemeι := by
    rw [IdealSheafData.range_subschemeι, ← IdealSheafData.support_pow_succ J n, hJ]
    trivial
  refine ⟨c.left w, ?_⟩
  have hc' : (coprod.inl : S ⟶ S ⨿ S) (c.left w) = a'.left (k.left (J.subschemeι w)) :=
    congrArg (fun t : _ ⟶ Over.mk (coprod.desc (𝟙 S) (𝟙 S)) => t.left w) hc
  have hz' : k.left (h.left z) = g.unop.left y := hz
  have hg : (g.unop ≫ a').left y = a'.left (g.unop.left y) := rfl
  rw [hc', hw, hz']
  exact hg.symm

/-- Non-instance: over nonempty `S`, `S ⊔ S` with the section `inl` is not ind-infinitesimal (the
`inr` copy lies in no `Inf^n_S`). -/
theorem not_isIndInfinitesimal_coprod {S : Scheme.{u}} [Nonempty S] :
    ¬ IsIndInfinitesimal (yoneda.map (Over.homMk coprod.inl (coprod.inl_desc _ _) :
        Over.mk (𝟙 S) ⟶ Over.mk (coprod.desc (𝟙 S) (𝟙 S)))) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨V, f, hf, y, -⟩ := exists_mem_range_of_mem_fpqcTopology_over
    (h (op (Over.mk (𝟙 S))) (Over.homMk coprod.inr (coprod.inr_desc _ _))) x
  change _ ∈ (⨆ n, _ : Subfunctor _).obj _ at hf
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hf
  obtain ⟨n, hn⟩ := hf
  obtain ⟨w, hw⟩ := range_left_subset_of_mem_infinitesimalNeighborhood_coprod n hn ⟨y, rfl⟩
  exact inl_ne_inr (X := S) (Y := S) w (f.left y) hw

/-- For `X = S`, `e = 𝟙`, each `Inf^n_S(S)` is represented by `S` itself. -/
def selfRepresentableBy (S : Scheme.{u}) (n : ℕ) :
    ((Subfunctor.range (𝟙 (yoneda.obj (Over.mk (𝟙 S))))).infinitesimalNeighborhood
      n).toFunctor.RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv :=
    { toFun := fun f => ⟨f, Subfunctor.le_infinitesimalNeighborhood _ n _ ⟨f, rfl⟩⟩
      invFun := fun a => a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_comp := fun _ _ => rfl

/-- Degenerate case: for `X = S` with `e = 𝟙`, `ω_e = 0`. -/
theorem isZero_conormalSheafOfSection_self (S : Scheme.{u}) :
    IsZero (conormalSheafOfSection (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) (selfRepresentableBy S 1)
      (𝟙 _) rfl) :=
  Hom.isZero_conormalSheaf_id S

theorem conormalSheafOfSection_eq_of_point {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : Over S}
    (r : ((Subfunctor.range e).infinitesimalNeighborhood 1).toFunctor.RepresentableBy T)
    (s s' : Over.mk (𝟙 S) ⟶ T) (hs : (r.homEquiv s).1 = e.app _ (𝟙 _))
    (hs' : (r.homEquiv s').1 = e.app _ (𝟙 _)) :
    s = s' ∧ conormalSheafOfSection e r s hs = conormalSheafOfSection e r s' hs' := by
  obtain rfl : s = s' := r.homEquiv.injective (Subtype.ext (hs.trans hs'.symm))
  exact ⟨rfl, rfl⟩

/-- Invariance of the conormal sheaf under an isomorphism of the source: `ω_{φ ≫ g} ≅ φ^* ω_g`
(`ker (φ ≫ g) = ker g` and `(φ ≫ g)^* ≅ φ^* g^*`). -/
theorem Hom.conormalSheaf_comp_of_isIso {S X Y : Scheme.{u}} (φ : S ⟶ X) [IsIso φ]
    (g : X ⟶ Y) :
    Nonempty ((φ ≫ g).conormalSheaf ≅ (Modules.pullback φ).obj g.conormalSheaf) := by
  unfold Hom.conormalSheaf
  rw [Hom.ker_comp_of_isIso]
  exact ⟨((Modules.pullbackComp φ g).app _).symm⟩

/-- `gr_1(X) = ω_e` for a sheaf with a section whose infinitesimal neighbourhoods are
representable. -/
theorem gradedPieceOfSection_one {S : Scheme.{u}} {Y : (Over S)ᵒᵖ ⥤ Type u}
    (e : yoneda.obj (Over.mk (𝟙 S)) ⟶ Y) {T : ℕ → Over S}
    (r : ∀ n, ((Subfunctor.range e).infinitesimalNeighborhood n).toFunctor.RepresentableBy (T n))
    (s : ∀ n, Over.mk (𝟙 S) ⟶ T n) (h : ∀ n, ((r n).homEquiv (s n)).1 = e.app _ (𝟙 _)) :
    gradedPieceOfSection e r s h 1 = conormalSheafOfSection e (r 1) (s 1) (h 1) :=
  Hom.gradedPiece_one _

/-- Degenerate case: for `X = S` with `e = 𝟙`, `gr_k(X) = 0` for `k ≥ 1`. -/
theorem isZero_gradedPieceOfSection_self (S : Scheme.{u}) (k : ℕ) :
    IsZero (gradedPieceOfSection (𝟙 (yoneda.obj (Over.mk (𝟙 S)))) (selfRepresentableBy S)
      (fun _ => 𝟙 _) (fun _ => rfl) (k + 1)) :=
  Hom.isZero_gradedPiece_id S k

/-- Degenerate case: `V(0) = X`. -/
theorem Modules.TotalSpace.exists_isIso_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (hF : IsZero F) : ∃ V : F.TotalSpace, IsIso V.π :=
  ⟨{ scheme := X
     π := 𝟙 X
     isAffineHom := inferInstance
     homEquiv := fun t =>
       { toFun := fun _ => hF.to_ _
         invFun := fun _ => ⟨t, Category.comp_id t⟩
         left_inv := fun v => Subtype.ext (by simpa using v.2.symm)
         right_inv := fun _ => hF.eq_of_src _ _ }
     homEquiv_comp := fun _ _ _ => hF.eq_of_src _ _ }, IsIso.id X⟩

/-- Points of `V(F)` are maps out of `F`, not sections of `F`: if `M` has no nonzero `R`-linear
forms (e.g. `M = ℤ/2`, `R = ℤ`), the identity of `Spec R` lifts uniquely to `V(M~)`. -/
theorem Modules.TotalSpace.existsUnique_section_tilde {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) [Subsingleton (M →ₗ[R] R)] (V : (tilde M).TotalSpace) :
    ∃! v : Spec R ⟶ V.scheme, v ≫ V.π = 𝟙 _ := by
  have e2 : (tilde M ⟶ (Modules.pushforward (𝟙 (Spec R))).obj (SheafOfModules.unit _)) ≃
      (M →ₗ[R] R) :=
    ((Iso.refl _).homCongr ((Modules.pushforwardId _).app _ ≪≫ tildeSelf.symm)).trans
      (((tilde.fullyFaithfulFunctor (R := R)).homEquiv (X := M)
        (Y := ModuleCat.of R R)).symm.trans ModuleCat.homEquiv)
  have : Subsingleton {v : Spec R ⟶ V.scheme // v ≫ V.π = 𝟙 _} :=
    ((V.homEquiv (𝟙 _)).trans e2).subsingleton
  obtain ⟨v, hv⟩ := (V.homEquiv (𝟙 _)).symm 0
  exact ⟨v, hv, fun w hw => congrArg Subtype.val
    (Subsingleton.elim (⟨w, hw⟩ : {v : Spec R ⟶ V.scheme // v ≫ V.π = 𝟙 _}) ⟨v, hv⟩)⟩

/-- The first-order thickening `Spec R[ε] → Spec R` as an object over `Spec R`. -/
noncomputable abbrev dualOver (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))))

/-- Its zero section `ε ↦ 0`, as a point of the presheaf it represents. -/
noncomputable def dualZero (R : Type u) [CommRing R]
    (w : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) = 𝟙 (Spec (.of R))) :
    yoneda.obj (Over.mk (𝟙 (Spec (.of R)))) ⟶ yoneda.obj (dualOver R) :=
  yoneda.map (Over.homMk (V := dualOver R)
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) (by simpa using w))

end AlgebraicGeometry.Scheme
