import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.ClassicalLanglands.StackLineBundle.Witnesses.Torsor
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.FurtherNotions.StackPullback
import Canon.Lemmas.FurtherNotions.StackSections.Functions
import Canon.Lemmas.FurtherNotions.StackSections.Point

/-!
# Tests for global sections and descended modules

A stack with a universal object has the sections of the module at this object, and equivalent stacks
have the same sections. On the stack of trivial torsors of a group the sections are the invariants,
so the sign character has none but zero. Sections restrict along maps of stacks and are carried
along by maps of modules.

The inverse image of a module on a scheme `X` gives this module back at the universal point of `X`
exactly if it is quasi-coherent; for the module of the origin of the line, the fibre at `a` is zero
exactly if `a ≠ 0`. Inverse images compose along maps of stacks and of schemes and are functorial in
the module.

The functions on the plane are identified with those on the plane without the origin; for the line
this fails. Sections on the base are identified with those on the stack of trivial torsors exactly
if the group fixes them, and over a single point with themselves exactly if no two agree there.
-/

noncomputable section

universe u v v' w w' t

open CategoryTheory Limits ZeroObject

namespace AlgebraicGeometry.StackSectionsSanity

open FurtherNotions.StackSections StackTorsor
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {Z : Type w'}
  [Category.{v'} Z]

section Sections

variable (L : StackModule π)

/-- On a stack with a universal object, a section of the module at this object extends to exactly
one global section. -/
theorem existsUnique_section_of_isTerminal {t : Y} (ht : IsTerminal t) (s : Γ(L.obj t, ⊤)) :
    ∃! σ, σ ∈ L.sections ∧ σ t = s :=
  FurtherNotions.StackSections.existsUnique_section_of_isTerminal L ht s

/-- Global sections restrict along a map of stacks. -/
theorem restrict_mem_sections (F : Z ⥤ Y) {σ : ∀ y, Γ(L.obj y, ⊤)} (hσ : σ ∈ L.sections) :
    (fun z => σ (F.obj z)) ∈ (L.pullback F).sections :=
  fun _ _ f => hσ _ _ (F.map f)

variable {L} in
/-- A map of modules takes global sections to global sections. -/
theorem hom_mem_sections {L' : StackModule π} (φ : L ⟶ L') {σ : ∀ y, Γ(L.obj y, ⊤)}
    (hσ : σ ∈ L.sections) : (fun y => (φ.app y).app ⊤ (σ y)) ∈ L'.sections :=
  FurtherNotions.StackSections.hom_mem_sections φ hσ

/-- Global sections do not change under an equivalence of stacks. -/
theorem existsUnique_section_of_essSurj (F : Z ⥤ Y) [F.Full] [F.EssSurj]
    {τ : ∀ z, Γ((L.pullback F).obj z, ⊤)} (hτ : τ ∈ (L.pullback F).sections) :
    ∃! σ, σ ∈ L.sections ∧ ∀ z, σ (F.obj z) = τ z :=
  FurtherNotions.StackSections.existsUnique_section_of_essSurj L F hτ

/-- The sections of a module on the base are global sections of the constant module, linearly over
the functions on the base. -/
theorem exists_linearMap_const (M : B.Modules) [M.IsQuasicoherent] :
    ∃ f : Γ(M, ⊤) →ₗ[Γ(B, ⊤)] (StackModule.const π M).sections,
      ∀ s y, (f s).1 y = pullbackSec (π.obj y).hom M ⊤ s :=
  ⟨{ toFun s := ⟨fun y => pullbackSec (π.obj y).hom M ⊤ s, fun _ _ f => const_map_pullbackSec π f s⟩
     map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
     map_smul' r s := Subtype.ext (funext fun y => pullbackSec_smul (π.obj y).hom M ⊤ r s) },
    fun _ _ => rfl⟩

end Sections

section Torsor

variable {G : Type t} [Group G] {M : B.Modules} [M.IsQuasicoherent] (ρ : G → (M ⟶ M))
  (h₁ : ρ 1 = 𝟙 M) (hρ : ∀ g g', ρ (g * g') = ρ g ≫ ρ g')

variable {ρ h₁ hρ} in
/-- On the stack of trivial torsors the global sections are the invariant sections. -/
theorem mem_sections_torsorModule_iff {σ : ∀ y, Γ((torsorModule ρ h₁ hρ).obj y, ⊤)} :
    σ ∈ (torsorModule ρ h₁ hρ).sections ↔
      ∃ s : Γ(M, ⊤), (∀ g, (ρ g).app ⊤ s = s) ∧ ∀ y, σ y = pullbackSec y.1.hom M ⊤ s := by
  refine ⟨fun hσ => ?_, fun ⟨s, hs, h⟩ a b f => ?_⟩
  · let p : TrivialTorsor B G := (Over.mk (𝟙 B), SingleObj.star G)
    have hp : Function.Bijective (pullbackSec (𝟙 B) M ⊤) := bijective_pullbackSec_id rfl M
    obtain ⟨s, hs⟩ := hp.2 (σ p)
    have key : ∀ (y : TrivialTorsor B G) (g : G),
        σ y = pullbackSec y.1.hom M ⊤ ((ρ g).app ⊤ s) := fun y g => by
      let f : y ⟶ p := (Over.homMk y.1.hom (Category.comp_id _), g)
      refine (hσ y p f).symm.trans (Eq.trans ?_ (torsorModule_map_pullbackSec ρ h₁ hρ f s))
      exact congrArg (fun x => ((torsorModule ρ h₁ hρ).map f).app ⊤ (pullbackSec f.1.left _ ⊤ x))
        hs.symm
    have hρs : ∀ g, (ρ g).app ⊤ s = s := fun g => hp.1 ((key p g).symm.trans hs.symm)
    exact ⟨s, hρs, fun y => (key y 1).trans (congrArg _ (hρs 1))⟩
  · rw [h, h]
    exact (torsorModule_map_pullbackSec ρ h₁ hρ f s).trans (congrArg _ (hs _))

/-- The schemes over `B`, with the trivial torsors on them. -/
abbrev atlas (B : Scheme.{u}) (G : Type t) [Group G] : Over B ⥤ TrivialTorsor B G :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (SingleObj.star G))

/-- The structure maps of the schemes over `B`. -/
abbrev atlasMap (B : Scheme.{u}) (G : Type t) [Group G] (z : Over B) :
    (atlas B G ⋙ base B G).obj z ⟶ Over.mk (𝟙 B) :=
  Over.homMk z.hom

theorem atlasMap_w {a b : Over B} (f : a ⟶ b) :
    (atlas B G ⋙ base B G).map f ≫ atlasMap B G b = atlasMap B G a :=
  Over.OverMorphism.ext (Over.w f)

theorem pullbackSec_mem_sections_atlas (s : Γ(M, ⊤)) : (fun z : Over B => pullbackSec z.hom M ⊤ s) ∈
    ((torsorModule ρ h₁ hρ).pullback (atlas B G)).sections := fun a b f => by
  have h := torsorModule_map_pullbackSec ρ h₁ hρ ((atlas B G).map f) s
  have e : (ρ ((atlas B G).map f).2).app ⊤ s = s := by
    change (ρ 1).app ⊤ s = s
    rw [h₁]
    rfl
  rw [e] at h
  exact h

theorem existsUnique_atlas
    {τ : ∀ z, Γ((StackModule.ofQuasicoherent (atlasMap B G) atlasMap_w M).obj z, ⊤)}
    (hτ : τ ∈ (StackModule.ofQuasicoherent (atlasMap B G) atlasMap_w M).sections) :
    ∃! s : Γ(M, ⊤), ∀ z, pullbackSec (atlasMap B G z).left M ⊤ s = τ z := by
  have h : Function.Bijective (pullbackSec (atlasMap B G (Over.mk (𝟙 B))).left M ⊤) :=
    bijective_pullbackSec_id rfl M
  exact existsUnique_pullbackSec (π := atlas B G ⋙ base B G) (q := atlasMap B G)
    (hq := atlasMap_w) Over.mkIdTerminal h hτ

/-- The sections of `M` are identified with those on the stack of trivial torsors exactly if the
group fixes them. -/
theorem identifiesSections_atlas_iff
    {i : StackModule.ofScheme (atlasMap B G) atlasMap_w M ≅
      (torsorModule ρ h₁ hρ).pullback (atlas B G)} :
    (torsorModule ρ h₁ hρ).IdentifiesSections (atlas B G) (atlasMap B G) atlasMap_w M i ↔
      ∀ g (s : Γ(M, ⊤)), (ρ g).app ⊤ s = s := by
  have hp : Function.Bijective (pullbackSec (𝟙 B) M ⊤) := bijective_pullbackSec_id rfl M
  have h0 := StackModule.identifiesSections_iff_identifiesQuasicoherent (i := i)
  refine h0.trans ((identifiesQuasicoherent_iff fun _ => existsUnique_atlas).trans
    ⟨fun h g s => ?_, fun h τ hτ => ?_⟩)
  · obtain ⟨σ, ⟨hσ, hs⟩, -⟩ := h _ (pullbackSec_mem_sections_atlas ρ h₁ hρ s)
    obtain ⟨s', hs', e⟩ := mem_sections_torsorModule_iff.1 hσ
    have e1 := e ((atlas B G).obj (Over.mk (𝟙 B)))
    have e2 : pullbackSec (𝟙 B) M ⊤ s' = pullbackSec (𝟙 B) M ⊤ s :=
      e1.symm.trans (hs (Over.mk (𝟙 B)))
    rw [← hp.1 e2]
    exact hs' g
  · obtain ⟨s, hs⟩ := hp.2 (τ (Over.mk (𝟙 B)))
    refine ⟨fun y => pullbackSec y.1.hom M ⊤ s, ⟨mem_sections_torsorModule_iff.2
      ⟨s, fun g => h g s, fun _ => rfl⟩, congrFun ?_⟩, fun σ hσ => funext fun y => ?_⟩
    · have h2 := existsUnique_section_of_isTerminal ((torsorModule ρ h₁ hρ).pullback (atlas B G))
        (Over.mkIdTerminal (X := B)) (τ (Over.mk (𝟙 B)))
      exact h2.unique ⟨pullbackSec_mem_sections_atlas ρ h₁ hρ s, hs⟩ ⟨hτ, rfl⟩
    · obtain ⟨s', -, e⟩ := mem_sections_torsorModule_iff.1 hσ.1
      have e1 := e ((atlas B G).obj (Over.mk (𝟙 B)))
      have e2 : pullbackSec (𝟙 B) M ⊤ s = pullbackSec (𝟙 B) M ⊤ s' :=
        hs.trans ((hσ.2 (Over.mk (𝟙 B))).symm.trans e1)
      rw [e, ← hp.1 e2]

end Torsor

section Sign

/-- The group `{1, -1}` acts on each module by signs. -/
abbrev sign (M : B.Modules) (g : ℤˣ) : M ⟶ M := (g : ℤ) • 𝟙 M

theorem sign_one (M : B.Modules) : sign M 1 = 𝟙 M := one_smul _ _

theorem sign_mul (M : B.Modules) (g g' : ℤˣ) : sign M (g * g') = sign M g ≫ sign M g' := by
  rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul]
  rfl

/-- The sign character has no global section but zero, unless `2 = 0`. -/
theorem sections_sign_eq_bot (k : Type u) [Field k] [NeZero (2 : k)] :
    (torsorModule (sign (structureModule (Spec (CommRingCat.of k)))) (sign_one _)
      (sign_mul _)).sections = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun σ hσ => ?_
  obtain ⟨(s : Γ(Spec (CommRingCat.of k), ⊤)), hs, e⟩ := mem_sections_torsorModule_iff.1 hσ
  have h1 : -s = s := by
    refine Eq.trans ?_ (hs (-1))
    rw [show sign (structureModule (Spec (CommRingCat.of k))) (-1) = -𝟙 _ by
      rw [sign, Units.val_neg, Units.val_one, neg_smul, one_smul]]
    rfl
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).hom s = 0 := by
    have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      ((two_mul s).trans (neg_eq_iff_add_eq_zero.1 h1))
    rw [map_mul, map_ofNat, map_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (NeZero.ne (2 : k))
  have h4 : s = 0 :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
      (h2.trans (map_zero _).symm)
  subst h4
  exact funext fun y => (e y).trans (map_zero _)

end Sign

section Line

open Polynomial

variable (k : Type u) [Field k]

/-- The line over `k`. -/
abbrev line : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (C : k →+* k[X])))

/-- The point of the line with coordinate `a`. -/
abbrev point (a : k) : Over (line k) :=
  Over.mk (Y := Over.mk (𝟙 _)) (Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom a)))
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (by ext; simp)).trans (Spec.map_id _))))

/-- The module `k[X]/(X)` of the origin. -/
abbrev origin : (line k).left.Modules :=
  tilde (ModuleCat.of k[X] (k[X] ⧸ (Ideal.span {X} : Ideal k[X])))

instance : (origin k).IsQuasicoherent :=
  have key (M : (Spec (CommRingCat.of k[X])).Modules) [h : M.IsQuasicoherent] :
    (show (line k).left.Modules from M).IsQuasicoherent := h
  key (tilde (ModuleCat.of k[X] (k[X] ⧸ (Ideal.span {X} : Ideal k[X]))))

/-- The fibre at `a` of the module of the origin is zero exactly if `a ≠ 0`. -/
theorem subsingleton_fibre_iff (a : k) :
    Subsingleton Γ((StackModule.ofQuasicoherent (π := Over.forget (line k)) (fun y => y.hom)
      (fun f => Over.w f) (origin k)).obj (point k a), ⊤) ↔ a ≠ 0 := by
  have h := FurtherNotions.StackPullback.subsingleton_pullback_tilde_iff
    (CommRingCat.ofHom (evalRingHom a)) (Ideal.span {X} : Ideal k[X])
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h
  exact h.trans (by simp)

end Line

section OfScheme

variable {X : Over B} (M : X.left.Modules)

/-- A section on the scheme gives a global section on the stack. -/
theorem pullbackSec_mem_sections [M.IsQuasicoherent] (q : ∀ y, π.obj y ⟶ X)
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (s : Γ(M, ⊤)) :
    (fun y => pullbackSec (q y).left M ⊤ s) ∈ (StackModule.ofQuasicoherent q hq M).sections :=
  FurtherNotions.StackSections.pullbackSec_mem_sections q hq M s

/-- Along a map `F` to the stack, the inverse image of `M` along `q` becomes that along `q ∘ F`. -/
theorem exists_pullback_ofScheme_iso (F : Z ⥤ Y) (q : ∀ y, π.obj y ⟶ X)
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) :
    ∃ i : (StackModule.ofScheme q hq M).pullback F ≅
        StackModule.ofScheme (π := F ⋙ π) (fun z => q (F.obj z)) (fun f => hq (F.map f)) M,
      ∀ z, i.hom.app z = 𝟙 ((StackModule.ofScheme q hq M).obj (F.obj z)) :=
  ⟨StackModule.isoMk (fun _ => Iso.refl _) fun _ =>
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm), fun _ => rfl⟩

/-- The inverse image along a composite `Y ⟶ X' ⟶ X` is that of the inverse image on `X'`. -/
theorem nonempty_ofScheme_comp_iso {X' : Over B} [M.IsQuasicoherent] (q : ∀ y, π.obj y ⟶ X')
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (g : X' ⟶ X) :
    Nonempty (StackModule.ofScheme (fun y => q y ≫ g)
        (fun f => by rw [← Category.assoc, hq]) M ≅
      StackModule.ofScheme q hq ((Scheme.Modules.pullback g.left).obj M)) := by
  rw [StackModule.ofScheme_eq, StackModule.ofScheme_eq]
  exact ⟨FurtherNotions.StackPullback.ofQuasicoherentCompIso q hq g _ _ (fun _ => rfl) M⟩

/-- A map of quasi-coherent modules on the scheme has an inverse image on the stack, which is its
inverse image at each point; so inverse images are functorial. -/
theorem exists_hom_ofQuasicoherent {N : X.left.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (q : ∀ y, π.obj y ⟶ X) (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (φ : M ⟶ N) :
    ∃ ψ : StackModule.ofQuasicoherent q hq M ⟶ StackModule.ofQuasicoherent q hq N,
      ∀ y, ψ.app y = (Scheme.Modules.pullback (q y).left).map φ := by
  refine ⟨⟨fun y => (Scheme.Modules.pullback (q y).left).map φ, fun {a b} f => ?_⟩, fun _ => rfl⟩
  have h₁ := (pullbackComp (π.map f).left (q b).left).hom.naturality φ
  have h₂ := (pullbackCongr (StackModule.left_map_comp @hq f)).hom.naturality φ
  exact ((reassoc_of% h₁) _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The inverse image of a module on the base is the constant module. -/
theorem ofScheme_base (N : B.Modules) [N.IsQuasicoherent] :
    StackModule.ofScheme (X := Over.mk (𝟙 B)) (fun y => Over.homMk (π.obj y).hom)
      (fun f => Over.OverMorphism.ext (Over.w (π.map f))) N = StackModule.const π N :=
  StackModule.ofScheme_eq _ _ _

/-- The module on the stack of points of `X` that is given by a module on `X`. -/
abbrev pointsModule : StackModule (Over.forget X) :=
  StackModule.ofScheme (fun y => y.hom) (fun f => Over.w f) M

/-- Its value at the universal point is the module on `X` exactly if that is quasi-coherent. -/
theorem nonempty_universal_iso_iff :
    Nonempty ((pointsModule M).obj (Over.mk (𝟙 X)) ≅ M) ↔ M.IsQuasicoherent := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => ?_⟩
  · have : (show X.left.Modules from (pointsModule M).obj (Over.mk (𝟙 X))).IsQuasicoherent :=
      (pointsModule M).isQuasicoherent _
    exact isQuasicoherent_of_iso e
  · exact ⟨(pullbackId X.left).app M.orZero ≪≫ eqToIso M.orZero_eq⟩

/-- It is a line bundle exactly if the module on `X` is. -/
theorem isLineBundle_pointsModule_iff [h : M.IsQuasicoherent] :
    (pointsModule M).IsLineBundle ↔ IsLocallyFreeOfRank 1 M :=
  ⟨fun hM => IsLocallyFreeOfRank.of_iso (hM.isLocallyFree (Over.mk (𝟙 X)))
    ((nonempty_universal_iso_iff M).2 h).some, StatementNotions.isLineBundle_ofScheme _⟩

end OfScheme

section IdentifiesSections

/-- Over the empty stack sections are identified only if there are none but zero. -/
theorem identifiesSections_empty_iff {L : StackModule π} {M : B.Modules} [M.IsQuasicoherent]
    {i : StackModule.ofScheme (π := Functor.empty Y ⋙ π) (X := Over.mk (𝟙 B)) (fun z => z.as.elim)
      (fun {a} _ _ => a.as.elim) M ≅ L.pullback (Functor.empty.{0} Y)} :
    L.IdentifiesSections (Functor.empty Y) (X := Over.mk (𝟙 B)) (fun z => z.as.elim)
      (fun {a} _ _ => a.as.elim) M i ↔
      Subsingleton L.sections ∧ Subsingleton Γ(M, ⊤) := by
  refine StackModule.identifiesSections_iff_identifiesQuasicoherent.trans
    ⟨fun h => ⟨⟨fun σ τ => Subtype.ext ?_⟩, ⟨fun s t => ?_⟩⟩,
      fun ⟨_, _⟩ => ⟨fun σ _ => ?_, fun s => ?_⟩⟩
  · exact (h.2 0).unique ⟨σ.2, fun z => z.as.elim⟩ ⟨τ.2, fun z => z.as.elim⟩
  · exact (h.1 0 L.sections.zero_mem).unique (fun z => z.as.elim) fun z => z.as.elim
  · exact ⟨0, fun z => z.as.elim, fun t _ => Subsingleton.elim t 0⟩
  · exact ⟨0, ⟨L.sections.zero_mem, fun z => z.as.elim⟩, fun τ hτ =>
      congrArg Subtype.val (Subsingleton.elim (⟨τ, hτ.1⟩ : L.sections) 0)⟩

variable {L : StackModule π} {F : Z ⥤ Y} {X : Over B} {q : ∀ z, (F ⋙ π).obj z ⟶ X}
  {hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a} {M : X.left.Modules}
  {i : StackModule.ofScheme q hq M ≅ L.pullback F}

/-- If sections are identified, a global section is determined by its values on `Z`. -/
theorem eq_of_identifiesSections (h : L.IdentifiesSections F q hq M i)
    {σ τ : ∀ y, Γ(L.obj y, ⊤)} (hσ : σ ∈ L.sections) (hτ : τ ∈ L.sections)
    (e : ∀ z, σ (F.obj z) = τ (F.obj z)) : σ = τ := by
  obtain ⟨s, hs, -⟩ := h.1 σ hσ
  exact (h.2 s).unique ⟨hσ, hs⟩ ⟨hτ, fun z => (hs z).trans (e z)⟩

/-- If sections are identified, the two spaces of sections are isomorphic. -/
theorem exists_addEquiv [M.IsQuasicoherent] {i : StackModule.ofQuasicoherent q hq M ≅ L.pullback F}
    (h : L.IdentifiesQuasicoherent F q hq M i) :
    ∃ e : L.sections ≃+ Γ(M, ⊤), ∀ σ z,
      (i.hom.app z).app ⊤ (pullbackSec (q z).left M ⊤ (e σ)) = σ.1 (F.obj z) := by
  choose f hf using fun σ : L.sections => (h.1 σ.1 σ.2).exists
  have hf_add : ∀ σ τ, f (σ + τ) = f σ + f τ := fun σ τ =>
    (h.1 _ (σ + τ).2).unique (hf (σ + τ)) fun z =>
      (congrArg ((i.hom.app z).app ⊤) (map_add (pullbackSec (q z).left M ⊤) _ _)).trans
        ((map_add ((i.hom.app z).app ⊤).hom _ _).trans (congrArg₂ (· + ·) (hf σ z) (hf τ z)))
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' f hf_add)
    ⟨fun σ τ (e : f σ = f τ) => Subtype.ext ?_, fun s => ?_⟩, hf⟩
  · exact (h.2 (f τ)).unique ⟨σ.2, fun z => by rw [← hf, e]⟩ ⟨τ.2, hf τ⟩
  · obtain ⟨σ, ⟨hσ, e⟩, -⟩ := h.2 s
    exact ⟨⟨σ, hσ⟩, (h.1 σ hσ).unique (hf ⟨σ, hσ⟩) e⟩

theorem exists_identifiesSections_iff [M.IsQuasicoherent] :
    (∃ i, L.IdentifiesSections F q hq M i) ↔ ∃ i, L.IdentifiesQuasicoherent F q hq M i := by
  refine ⟨fun ⟨_, h⟩ => ⟨_, StackModule.identifiesSections_iff_identifiesQuasicoherent.1 h⟩,
    fun ⟨i, h⟩ => ⟨eqToIso (StackModule.ofScheme_eq _ _ _) ≪≫ i,
      StackModule.identifiesSections_iff_identifiesQuasicoherent.2 ?_⟩⟩
  rwa [← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans]

/-- Over a single point `y` of `X` with values in a scheme, the sections of `M` are identified with
themselves exactly if no two of them agree at `y`. -/
theorem exists_identifiesSections_point_iff {X : Over B} (M : X.left.Modules) [M.IsQuasicoherent]
    (y : Over X) :
    (∃ i, (pointsModule M).IdentifiesSections ((Functor.const (Discrete PUnit.{1})).obj y)
      (fun _ => y.hom) (fun _ => Category.id_comp _) M i) ↔
      Function.Injective (pullbackSec y.hom.left M ⊤) := by
  have key {L : StackModule (Over.forget X)}
      (h : L = StackModule.ofQuasicoherent (fun z => z.hom) (fun f => Over.w f) M) :
      (∃ i, L.IdentifiesSections ((Functor.const (Discrete PUnit.{1})).obj y)
        (fun _ => y.hom) (fun _ => Category.id_comp _) M i) ↔
        Function.Injective (pullbackSec y.hom.left M ⊤) := by
    subst h
    exact exists_identifiesSections_iff.trans (exists_identifiesQuasicoherent_point_iff y M)
  exact key (StackModule.ofScheme_eq _ _ _)

end IdentifiesSections

section Functions

/-- The functions on `B` are identified with those on the scheme `U` over `B`. -/
abbrev SameFunctions {U B : Scheme.{u}} (g : U ⟶ B) : Prop :=
  ∃ i, (StackModule.const (𝟭 (Over B)) (structureModule B)).IdentifiesSections (Over.map g)
    (X := Over.mk g) (fun z => Over.homMk z.hom) (fun f => Over.OverMorphism.ext (Over.w f))
    (structureModule U) i

/-- This holds exactly if each function on `U` is the inverse image of exactly one function on
`B`. -/
theorem sameFunctions_iff {U B : Scheme.{u}} (g : U ⟶ B) :
    SameFunctions g ↔ Function.Bijective g.appTop :=
  exists_identifiesSections_iff.trans (exists_identifiesQuasicoherent_iff g)

/-- The functions on the plane are identified with those on the plane without the origin. -/
theorem sameFunctions_plane (k : Type u) [Field k] :
    SameFunctions (PlaneMinusOrigin.punctured k).ι :=
  (sameFunctions_iff _).2
    (PlaneMinusOrigin.res_punctured_bijective k _ (PlaneMinusOrigin.punctured k).ι_image_top)

open Polynomial in
/-- The functions on the line are not identified with those on the line without the origin. -/
theorem not_sameFunctions_line (k : Type u) [Field k] :
    ¬ SameFunctions (Spec.map (CommRingCat.ofHom (toLaurent (R := k)))) := fun h => by
  have h1 := (ConcreteCategory.isIso_iff_bijective _).2 ((sameFunctions_iff _).1 h)
  have h2 : IsIso ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (toLaurent (R := k))) := by
    rw [← Scheme.ΓSpecIso_naturality]
    infer_instance
  have h3 := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).hom
    (CommRingCat.ofHom (toLaurent (R := k)))
  obtain ⟨p, hp⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h3).2 (LaurentPolynomial.T (-1))
  have h4 : toLaurent (p * X) = toLaurent (1 : k[X]) := by
    rw [map_mul, toLaurent_X, map_one]
    exact (congrArg (· * LaurentPolynomial.T 1) hp).trans (by rw [← LaurentPolynomial.T_add]; simp)
  exact not_isUnit_X (IsUnit.of_mul_eq_one_right p (toLaurent_injective h4))

end Functions

end AlgebraicGeometry.StackSectionsSanity

end
