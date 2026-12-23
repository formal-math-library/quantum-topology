import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Chart
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The quotient of a scheme by a finite group

A finite group acting on a scheme covered by stable affine opens has a quotient: an affine morphism
that is invariant and whose structure sheaf is the sheaf of invariant sections. It is glued from
the spectra of invariant sections.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient`: the characterisation of the quotient.
* `AlgebraicGeometry.Scheme.exists_isInvariantQuotient`: existence.
* `AlgebraicGeometry.Scheme.exists_isStableOpen_isAffineOpen`: on a separated scheme a point whose
  orbit lies in an affine open has a stable affine neighbourhood.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {G : Type*} [Group G] (σ : G →* Aut X)

theorem isStableOpen_preimage {q : X ⟶ Y} (hq : ∀ g : G, (σ g).hom ≫ q = q) (W : Y.Opens) :
    IsStableOpen σ (q ⁻¹ᵁ W) := fun g x hx => by
  change q ((σ g).hom x) ∈ W
  rwa [← Scheme.Hom.comp_apply, hq g]

/-- A quotient by a group action: an invariant affine morphism whose structure sheaf is the sheaf
of invariant sections. -/
structure IsInvariantQuotient (q : X ⟶ Y) : Prop where
  comp_eq : ∀ g : G, (σ g).hom ≫ q = q
  isAffineHom : IsAffineHom q
  injective_app : ∀ W : Y.Opens, Function.Injective (q.app W)
  exists_app_eq : ∀ W : Y.Opens, ∀ s ∈ (isStableOpen_preimage σ comp_eq W).invariantSections,
    ∃ t, q.app W t = s

/-- An invariant affine morphism is the quotient if its sections are the invariant sections on each
member of a basis of opens. -/
theorem isInvariantQuotient_of_basis {q : X ⟶ Y} (hinv : ∀ g : G, (σ g).hom ≫ q = q)
    (haff : IsAffineHom q) (P : Y.Opens → Prop)
    (hbasis : ∀ W : Y.Opens, ∀ y ∈ W, ∃ V, P V ∧ y ∈ V ∧ V ≤ W)
    (hinj : ∀ V, P V → Function.Injective (q.app V))
    (hsurj : ∀ V, P V → ∀ s ∈ (isStableOpen_preimage σ hinv V).invariantSections,
      ∃ t, q.app V t = s) :
    IsInvariantQuotient σ q := by
  have hcov (W : Y.Opens) : W ≤ ⨆ V : {V : Y.Opens // P V ∧ V ≤ W}, V.1 := fun y hy => by
    obtain ⟨V, hV, hyV, hVW⟩ := hbasis W y hy
    exact Opens.mem_iSup.2 ⟨⟨V, hV, hVW⟩, hyV⟩
  have hnat (W V : Y.Opens) (hVW : V ≤ W) (t : Γ(Y, W)) :
      q.app V (Y.presheaf.map (homOfLE hVW).op t) =
        X.presheaf.map (homOfLE (q.preimage_mono hVW)).op (q.app W t) := by
    simp only [← CommRingCat.comp_apply, Scheme.Hom.naturality]
    rfl
  have hinj' (W : Y.Opens) : Function.Injective (q.app W) := fun a b h =>
    Y.sheaf.eq_of_locally_eq' (fun V : {V : Y.Opens // P V ∧ V ≤ W} => V.1) W
      (fun V => homOfLE V.2.2) (hcov W) a b fun V => hinj V.1 V.2.1
        ((hnat W V.1 V.2.2 a).trans ((congrArg _ h).trans (hnat W V.1 V.2.2 b).symm))
  refine ⟨hinv, haff, hinj', fun W s hs => ?_⟩
  let I := {V : Y.Opens // P V ∧ V ≤ W}
  choose t ht using fun V : I => hsurj V.1 V.2.1 _
    (IsStableOpen.res_mem_invariantSections (isStableOpen_preimage σ hinv W)
      (isStableOpen_preimage σ hinv V.1) (q.preimage_mono V.2.2) hs)
  have ht' (V : I) (Z : Y.Opens) (hZ : Z ≤ V.1) :
      q.app Z (Y.presheaf.map (homOfLE hZ).op (t V)) =
        X.presheaf.map (homOfLE (q.preimage_mono (hZ.trans V.2.2))).op s := by
    rw [hnat, ht V, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨a, ha, -⟩ := Y.sheaf.existsUnique_gluing' (fun V : I => V.1) W (fun V => homOfLE V.2.2)
    (hcov W) t (fun U V => hinj' _ ((ht' U _ inf_le_left).trans (ht' V _ inf_le_right).symm))
  refine ⟨a, X.sheaf.eq_of_locally_eq' (fun V : I => q ⁻¹ᵁ V.1) (q ⁻¹ᵁ W)
    (fun V => homOfLE (q.preimage_mono V.2.2)) ((q.preimage_mono (hcov W)).trans
      (q.preimage_iSup _).le) _ _ fun V => ?_⟩
  exact (hnat W V.1 V.2.2 a).symm.trans ((congrArg _ (ha V)).trans (ht V))

/-- The stable affine opens of an action. -/
abbrev StableAffineOpens : Type u := {U : X.Opens // IsStableOpen σ U ∧ IsAffineOpen U}

/-- The spectra of invariant sections on stable affine opens. -/
noncomputable abbrev invariantSpecDiagram : StableAffineOpens σ ⥤ Scheme.{u} where
  obj U := Spec (.of U.2.1.invariantSections)
  map {U V} f := U.2.1.invariantSpecMap V.2.1 (leOfHom f)
  map_id U := by
    refine Eq.trans ?_ (Spec.map_id _)
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => Subtype.ext ?_))
    simp
  map_comp {U V W} f g := by
    rw [IsStableOpen.invariantSpecMap, IsStableOpen.invariantSpecMap,
      IsStableOpen.invariantSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => Subtype.ext ?_))
    simp [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]

variable [Finite G]

instance {U V : StableAffineOpens σ} (f : U ⟶ V) :
    IsOpenImmersion ((invariantSpecDiagram σ).map f) :=
  IsStableOpen.isOpenImmersion_invariantSpecMap U.2.1 U.2.2 V.2.1 V.2.2 (leOfHom f)

variable {σ}

theorem IsStableOpen.exists_stableAffineOpen_le {U V : X.Opens} (hU : IsStableOpen σ U)
    (hUa : IsAffineOpen U) (hV : IsStableOpen σ V) {x : X} (hxU : x ∈ U) (hxV : x ∈ V) :
    ∃ W : StableAffineOpens σ, x ∈ W.1 ∧ W.1 ≤ U ∧ W.1 ≤ V := by
  obtain ⟨f, hf, hxf, hfV⟩ := hU.exists_invariant_basicOpen_le hUa hV hxU hxV
  exact ⟨⟨X.basicOpen f, hU.basicOpen hf, hUa.basicOpen f⟩, hxf, X.basicOpen_le f, hfV⟩

instance : (invariantSpecDiagram σ ⋙ Scheme.forget).IsLocallyDirected where
  cond {U V W} fi fj p q h := by
    obtain ⟨x, rfl⟩ := U.2.1.toInvariantSpec_surjective U.2.2 p
    obtain ⟨y, rfl⟩ := V.2.1.toInvariantSpec_surjective V.2.2 q
    change U.2.1.invariantSpecMap W.2.1 (leOfHom fi) (U.2.1.toInvariantSpec x) =
      V.2.1.invariantSpecMap W.2.1 (leOfHom fj) (V.2.1.toInvariantSpec y) at h
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      ← IsStableOpen.homOfLE_toInvariantSpec, ← IsStableOpen.homOfLE_toInvariantSpec] at h
    obtain ⟨g, hg⟩ := (W.2.1.toInvariantSpec_eq_iff W.2.2 _ _).1 h
    have hg' : (σ g).hom x.1 = y.1 := (congrArg (σ g).hom
      (Scheme.homOfLE_apply (leOfHom fi) x)).symm.trans
        (hg.trans (Scheme.homOfLE_apply (leOfHom fj) y))
    have hyU : y.1 ∈ U.1 := hg' ▸ U.2.1 g x.2
    obtain ⟨Z, hyZ, hZU, hZV⟩ := U.2.1.exists_stableAffineOpen_le U.2.2 V.2.1 hyU y.2
    refine ⟨Z, homOfLE hZU, homOfLE hZV, Z.2.1.toInvariantSpec ⟨y.1, hyZ⟩, ?_, ?_⟩
    · change Z.2.1.invariantSpecMap U.2.1 hZU (Z.2.1.toInvariantSpec _) = U.2.1.toInvariantSpec x
      refine (congrArg (fun φ : Z.1.toScheme ⟶ _ => φ ⟨y.1, hyZ⟩)
        (IsStableOpen.homOfLE_toInvariantSpec Z.2.1 U.2.1 hZU)).symm.trans ?_
      exact ((U.2.1.toInvariantSpec_eq_iff U.2.2 x _).2
        ⟨g, hg'.trans (Scheme.homOfLE_apply hZU ⟨y.1, hyZ⟩).symm⟩).symm
    · change Z.2.1.invariantSpecMap V.2.1 hZV (Z.2.1.toInvariantSpec _) = V.2.1.toInvariantSpec y
      refine (congrArg (fun φ : Z.1.toScheme ⟶ _ => φ ⟨y.1, hyZ⟩)
        (IsStableOpen.homOfLE_toInvariantSpec Z.2.1 V.2.1 hZV)).symm.trans ?_
      exact congrArg V.2.1.toInvariantSpec (Subtype.ext (Scheme.homOfLE_apply hZV ⟨y.1, hyZ⟩))

/-- The map from a stable affine open to the glued spectra of invariant sections. -/
noncomputable def toGlued (U : StableAffineOpens σ) :
    U.1.toScheme ⟶ colimit (invariantSpecDiagram σ) :=
  U.2.1.toInvariantSpec ≫ colimit.ι (invariantSpecDiagram σ) U

theorem homOfLE_toGlued {U V : StableAffineOpens σ} (hle : U.1 ≤ V.1) :
    X.homOfLE hle ≫ toGlued V = toGlued U := by
  refine (IsStableOpen.homOfLE_toInvariantSpec_assoc U.2.1 V.2.1 hle _).trans ?_
  exact congrArg (fun φ => U.2.1.toInvariantSpec ≫ φ)
    (colimit.w (invariantSpecDiagram σ) (homOfLE hle))

/-- The sections of the glued spectra on a chart are the invariant sections. -/
theorem bijective_appLE_opensRange {U : StableAffineOpens σ} {q : X ⟶ colimit (invariantSpecDiagram σ)}
    (hq : U.1.ι ≫ q = toGlued U)
    (e : U.1 ≤ q ⁻¹ᵁ (colimit.ι (invariantSpecDiagram σ) U).opensRange) :
    Function.Injective (q.appLE _ U.1 e) ∧
      ∀ s ∈ U.2.1.invariantSections, ∃ t, q.appLE _ U.1 e t = s := by
  let ι := colimit.ι (invariantSpecDiagram σ) U
  let a := ι.appLE ι.opensRange ⊤ (fun p _ => ⟨p, rfl⟩) ≫ (Scheme.ΓSpecIso _).hom
  have : ∀ W, W = ι ''ᵁ ⊤ → ∀ e', IsIso (ι.appLE W ⊤ e') := by
    rintro W rfl e'
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  have := this ι.opensRange ι.image_top_eq_opensRange.symm (fun p _ => ⟨p, rfl⟩)
  have e₁ : (⊤ : U.1.toScheme.Opens) ≤ U.2.1.toInvariantSpec ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have e₂ : (⊤ : U.1.toScheme.Opens) ≤ U.1.ι ⁻¹ᵁ U.1 := U.1.ι_preimage_self.ge
  have key : q.appLE _ U.1 e = a ≫ CommRingCat.ofHom U.2.1.invariantSections.subtype := by
    have hπ : U.2.1.toInvariantSpec.appLE ⊤ ⊤ e₁ =
        (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom U.2.1.invariantSections.subtype ≫
          U.1.topIso.inv := by
      have happ : U.2.1.toInvariantSpec.appLE ⊤ ⊤ e₁ = U.2.1.toInvariantSpec.appTop :=
        (congrArg (U.2.1.toInvariantSpec.app ⊤ ≫ ·) (U.1.toScheme.presheaf.map_id _)).trans
          (Category.comp_id _)
      rw [happ, IsStableOpen.toInvariantSpec, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
        Scheme.ΓSpecIso_naturality_assoc]
    have hι : U.1.topIso.inv = U.1.ι.appLE U.1 ⊤ e₂ := by
      rw [Scheme.Opens.ι_appLE]
      rfl
    rw [← cancel_mono U.1.topIso.inv]
    simp only [a, Category.assoc, ← hπ]
    rw [hι]
    refine (Scheme.Hom.appLE_comp_appLE ..).trans (Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE ..).symm)
    congr 1
  have hbij : Function.Bijective a := ConcreteCategory.bijective_of_isIso a
  rw [key]
  refine ⟨fun x y h => hbij.1 (Subtype.ext h), fun s hs => ?_⟩
  obtain ⟨t, ht⟩ := hbij.2 ⟨s, hs⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- A finite group acting on a scheme covered by stable affine opens has a quotient. -/
theorem exists_isInvariantQuotient
    (hcover : ∀ x : X, ∃ U : X.Opens, IsStableOpen σ U ∧ IsAffineOpen U ∧ x ∈ U) :
    ∃ (Y : Scheme.{u}) (q : X ⟶ Y), IsInvariantQuotient σ q := by
  let F := invariantSpecDiagram σ
  have hcov : IsOpenCover fun U : StableAffineOpens σ => U.1 := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hUa, hx⟩ := hcover x
    exact Opens.mem_iSup.2 ⟨⟨U, hU, hUa⟩, hx⟩
  let 𝒰 := X.openCoverOfIsOpenCover _ hcov
  have hcomp (U V : StableAffineOpens σ) :
      pullback.fst U.1.ι V.1.ι ≫ toGlued U = pullback.snd U.1.ι V.1.ι ≫ toGlued V := by
    refine Scheme.hom_ext_of_forall _ _ fun z => ?_
    let r := pullback.fst U.1.ι V.1.ι ≫ U.1.ι
    have hrV : r z ∈ V.1 := by
      rw [show r = pullback.snd U.1.ι V.1.ι ≫ V.1.ι from pullback.condition]
      exact (pullback.snd U.1.ι V.1.ι z).2
    obtain ⟨W, hzW, hWU, hWV⟩ := U.2.1.exists_stableAffineOpen_le U.2.2 V.2.1
      (pullback.fst U.1.ι V.1.ι z).2 hrV
    refine ⟨r ⁻¹ᵁ W.1, hzW, ?_⟩
    have h₁ : (r ⁻¹ᵁ W.1).ι ≫ pullback.fst U.1.ι V.1.ι = r ∣_ W.1 ≫ X.homOfLE hWU := by
      rw [← cancel_mono U.1.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι]
    have h₂ : (r ⁻¹ᵁ W.1).ι ≫ pullback.snd U.1.ι V.1.ι = r ∣_ W.1 ≫ X.homOfLE hWV := by
      rw [← cancel_mono V.1.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι, ← pullback.condition]
    rw [reassoc_of% h₁, reassoc_of% h₂, homOfLE_toGlued, homOfLE_toGlued]
  let q : X ⟶ colimit F := 𝒰.glueMorphisms toGlued hcomp
  have hq (U : StableAffineOpens σ) : U.1.ι ≫ q = toGlued U :=
    Scheme.Cover.ι_glueMorphisms 𝒰 toGlued hcomp U
  have hq' (U : StableAffineOpens σ) (x : U.1) :
      q x = colimit.ι F U (U.2.1.toInvariantSpec x) :=
    congrArg (fun φ : U.1.toScheme ⟶ colimit F => φ x) (hq U)
  have hinv (g : G) : (σ g).hom ≫ q = q := by
    have key (U : StableAffineOpens σ) : U.1.ι ≫ (σ g).hom ≫ q = U.1.ι ≫ q := by
      rw [← Scheme.Hom.resLE_comp_ι_assoc _ (U.2.1 g), hq]
      exact IsStableOpen.resLE_toInvariantSpec_assoc U.2.1 g _
    exact 𝒰.hom_ext _ _ key
  have hpre (U : StableAffineOpens σ) : q ⁻¹ᵁ (colimit.ι F U).opensRange = U.1 := by
    refine le_antisymm ?_ fun (x : X) hx => ⟨_, (hq' U ⟨x, hx⟩).symm⟩
    rintro x ⟨p, hp⟩
    obtain ⟨y, rfl⟩ := U.2.1.toInvariantSpec_surjective U.2.2 p
    obtain ⟨V, hV⟩ := Opens.mem_iSup.1 (hcov ▸ Opens.mem_top x : x ∈ ⨆ U : StableAffineOpens σ, U.1)
    rw [hq' V ⟨x, hV⟩] at hp
    obtain ⟨W, fU, fV, w, hwU, hwV⟩ := (IsLocallyDirected.ι_eq_ι_iff F).1 hp
    obtain ⟨z, rfl⟩ := W.2.1.toInvariantSpec_surjective W.2.2 w
    change W.2.1.invariantSpecMap V.2.1 (leOfHom fV) (W.2.1.toInvariantSpec z) = _ at hwV
    rw [← Scheme.Hom.comp_apply, ← IsStableOpen.homOfLE_toInvariantSpec] at hwV
    obtain ⟨g, hg⟩ := (V.2.1.toInvariantSpec_eq_iff V.2.2 _ _).1 hwV
    have hg' : (σ g).hom z.1 = x :=
      (congrArg (σ g).hom (Scheme.homOfLE_apply (leOfHom fV) z)).symm.trans hg
    exact hg' ▸ U.2.1 g (leOfHom fU z.2)
  -- the chart of a stable affine open inside the preimage of an open
  have hbase (W : (colimit F).Opens) (x : X) (hx : q x ∈ W) :
      ∃ U : StableAffineOpens σ, x ∈ U.1 ∧ U.1 ≤ q ⁻¹ᵁ W ∧ (colimit.ι F U).opensRange ≤ W := by
    obtain ⟨U, hU, hUa, hxU⟩ := hcover x
    obtain ⟨V, hxV, -, hVW⟩ :=
      hU.exists_stableAffineOpen_le hUa (isStableOpen_preimage σ hinv W) hxU hx
    refine ⟨V, hxV, hVW, ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := V.2.1.toInvariantSpec_surjective V.2.2 p
    rw [← hq' V y]
    exact hVW y.2
  have hsurj (y : ↑(colimit F)) : ∃ x, q x = y := by
    obtain ⟨U, p, rfl⟩ := IsLocallyDirected.ι_jointly_surjective F y
    obtain ⟨x, rfl⟩ := U.2.1.toInvariantSpec_surjective U.2.2 p
    exact ⟨x.1, hq' U x⟩
  have hchart (U : StableAffineOpens σ) := bijective_appLE_opensRange (hq U) (hpre U).ge
  refine ⟨_, q, isInvariantQuotient_of_basis σ hinv ?_
    (fun V => ∃ U : StableAffineOpens σ, V = (colimit.ι F U).opensRange) (fun W y hy => ?_) ?_ ?_⟩
  · refine isAffineHom_of_forall_exists_isAffineOpen q fun y => ?_
    obtain ⟨U, p, rfl⟩ := IsLocallyDirected.ι_jointly_surjective F y
    have : IsAffine (F.obj U) := isAffine_Spec _
    exact ⟨(colimit.ι F U).opensRange, ⟨p, rfl⟩, isAffineOpen_opensRange (colimit.ι F U),
      (hpre U).symm ▸ U.2.2⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨U, hxU, -, hU⟩ := hbase W x hy
    exact ⟨_, ⟨U, rfl⟩, ⟨_, (hq' U ⟨x, hxU⟩).symm⟩, hU⟩
  · rintro _ ⟨U, rfl⟩ a b h
    refine (hchart U).1 ?_
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact congrArg _ h
  · rintro _ ⟨U, rfl⟩ s hs
    obtain ⟨t, ht⟩ := (hchart U).2 _
      (IsStableOpen.res_mem_invariantSections _ U.2.1 (hpre U).ge hs)
    refine ⟨t, (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (hpre U).symm).op)).1 ?_⟩
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply] at ht
    exact ht

/-- The intersection of the translates of an open is stable. -/
theorem IsStableOpen.iInf_preimage (U : X.Opens) :
    IsStableOpen σ (⨅ g : G, (σ g).hom ⁻¹ᵁ U) := by
  intro h x hx
  simp only [Scheme.Hom.coe_preimage, ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter,
    Set.mem_preimage] at hx ⊢
  intro g
  rw [← Scheme.Hom.comp_apply, ← hom_map_mul]
  exact hx (g * h)

/-- On a separated scheme a point whose orbit lies in an affine open has a stable affine
neighbourhood. -/
theorem exists_isStableOpen_isAffineOpen [X.IsSeparated] {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : ∀ g : G, (σ g).hom x ∈ U) :
    ∃ V : X.Opens, IsStableOpen σ V ∧ IsAffineOpen V ∧ x ∈ V := by
  refine ⟨_, IsStableOpen.iInf_preimage U, IsAffineOpen.iInf fun g => ?_, ?_⟩
  · have : IsIso (σ g).hom := (σ g).isIso_hom
    exact hU.preimage_of_isIso _
  · simpa only [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter, Scheme.Hom.coe_preimage,
      Set.mem_preimage] using hx

end AlgebraicGeometry.Scheme
