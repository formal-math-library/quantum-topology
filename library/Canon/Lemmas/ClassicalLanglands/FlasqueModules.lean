import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Mathlib.Topology.Sheaves.Flasque

/-!
# Flasque sheaves of modules compute derived global sections

Injective sheaves of modules are flasque. Flasque sheaves of modules form a class adapted to
the global sections functor, so bounded below complexes of flasque sheaves compute `RΓ`.
-/

universe w w' u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The underlying abelian sheaf of an `O_X`-module. -/
noncomputable abbrev toAbSheaf : X.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  SheafOfModules.toSheaf X.ringCatSheaf

instance toAbSheaf_additive : (toAbSheaf (X := X)).Additive :=
  inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive

instance toAbSheaf_preservesFiniteLimits : PreservesFiniteLimits (toAbSheaf (X := X)) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf))

/-- The underlying abelian sheaf of an epimorphism of sheaves of modules is an epimorphism. -/
theorem epi_toSheaf_map {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (g : M ⟶ N) [hg : Epi g] :
    Epi ((SheafOfModules.toSheaf R).map g) := by
  let α := 𝟙 R.obj
  let a := _root_.PresheafOfModules.sheafification α
  let adj := _root_.PresheafOfModules.sheafificationAdjunction α
  let g' := (SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).map g
  have hc := adj.counit.naturality g
  have hM : IsIso (adj.counit.app M) := NatIso.isIso_app_of_isIso (α := adj.counit) M
  have hN : IsIso (adj.counit.app N) := NatIso.isIso_app_of_isIso (α := adj.counit) N
  have h1 : Epi (a.map g') := by
    have : a.map g' = adj.counit.app M ≫ g ≫ inv (adj.counit.app N) := by
      rw [← Category.assoc, IsIso.eq_comp_inv]
      exact hc
    rw [this]
    infer_instance
  let S := a ⋙ SheafOfModules.toSheaf R
  have hS : PreservesFiniteColimits S :=
    preservesFiniteColimits_of_natIso
      (_root_.PresheafOfModules.sheafificationCompToSheaf α).symm
  have h3 : IsZero (cokernel (S.map g')) := by
    have h2 : IsZero (cokernel (a.map g')) := isZero_cokernel_of_epi _
    exact ((SheafOfModules.toSheaf R).map_isZero
      (h2.of_iso (PreservesCokernel.iso a g'))).of_iso (PreservesCokernel.iso S g').symm
  have h4 : Epi (S.map g') := Preadditive.epi_of_isZero_cokernel _ h3
  have h := congr_arg (SheafOfModules.toSheaf R).map hc
  simp only [Functor.map_comp] at h
  have h5 : Epi (S.map g' ≫ (SheafOfModules.toSheaf R).map (adj.counit.app N)) :=
    CategoryTheory.epi_comp' h4 inferInstance
  exact @CategoryTheory.epi_of_epi_fac _ _ _ _ _ _ _ _ h5 h.symm

/-- The underlying abelian sheaves of a short exact sequence of `O_X`-modules form a short exact
sequence. -/
theorem shortExact_map_toAbSheaf {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (toAbSheaf (X := X))).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono (toAbSheaf.map S.f))
      epi_g := epi_toSheaf_map X.ringCatSheaf S.g (hg := hS.epi_g) }

/-- An `O_X`-module is flasque if its restriction maps are surjective. -/
def IsFlasque (M : X.Modules) : Prop :=
  ∀ ⦃U V : X.Opens⦄ (h : V ≤ U), Function.Surjective (M.presheaf.map (homOfLE h).op)

/-- A flasque `O_X`-module has a flasque underlying abelian sheaf. -/
theorem IsFlasque.isFlasque_toAbSheaf {M : X.Modules} (h : M.IsFlasque) :
    TopCat.Sheaf.IsFlasque (toAbSheaf.obj M) where
  epi i := (AddCommGrpCat.epi_iff_surjective _).2 (h i.unop.le)

/-- An `O_X`-module with flasque underlying abelian sheaf is flasque. -/
theorem IsFlasque.of_toAbSheaf {M : X.Modules}
    (h : TopCat.Sheaf.IsFlasque (toAbSheaf.obj M)) : M.IsFlasque :=
  fun _ _ hVU ↦ (AddCommGrpCat.epi_iff_surjective _).1 (h.epi (homOfLE hVU).op)

/-- Over a thin site, injective sheaves of modules have surjective restriction maps. -/
theorem surjective_map_of_injective {C : Type u} [SmallCategory C] [Quiver.IsThin C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (I : SheafOfModules.{u} R) [hI : Injective I]
    {U V : C} (i : V ⟶ U) : Function.Surjective (I.val.map i.op) := by
  intro s
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let P := (_root_.PresheafOfModules.restrictScalars (𝟙 R.obj)).obj I.val
  let j := (_root_.PresheafOfModules.free R.obj).map (yoneda.map i)
  have hj : Mono j := _root_.PresheafOfModules.mono_of_injective fun W ↦
    Finsupp.mapDomain_injective fun (a b : W.unop ⟶ V) _ ↦ Subsingleton.elim a b
  have hj' : Mono ((_root_.PresheafOfModules.sheafification (𝟙 R.obj)).map j) :=
    (_root_.PresheafOfModules.sheafification (𝟙 R.obj)).map_mono j
  let σ : _ ⟶ P := (_root_.PresheafOfModules.freeYonedaEquiv (M := P) (X := V)).symm s
  obtain ⟨b, hb⟩ := hI.factors ((adj.homEquiv _ _).symm σ)
    ((_root_.PresheafOfModules.sheafification (𝟙 R.obj)).map j)
  let m : _ ⟶ P := adj.homEquiv _ _ b
  refine ⟨_root_.PresheafOfModules.freeYonedaEquiv (M := P) m, ?_⟩
  have h1 : j ≫ m = σ := by
    refine (adj.homEquiv_naturality_left j b).symm.trans ?_
    rw [hb]
    exact Equiv.apply_symm_apply _ _
  have h2 : _root_.PresheafOfModules.freeYonedaEquiv (M := P) (j ≫ m) = s :=
    (congrArg _ h1).trans (Equiv.apply_symm_apply _ _)
  refine Eq.trans ?_ h2
  refine (yonedaEquiv_naturality (_root_.PresheafOfModules.freeHomEquiv m) i).trans ?_
  change yonedaEquiv _ = yonedaEquiv (_root_.PresheafOfModules.freeHomEquiv (j ≫ m))
  refine congrArg yonedaEquiv ?_
  have h3 := ((_root_.PresheafOfModules.freeAdjunction _).homEquiv_naturality_left
    (yoneda.map i) m).symm
  simp only [_root_.PresheafOfModules.freeAdjunction_homEquiv] at h3
  exact h3

/-- Injective `O_X`-modules are flasque. -/
theorem isFlasque_of_injective (I : X.Modules) [hI : Injective I] : I.IsFlasque :=
  fun _ _ h ↦ @surjective_map_of_injective _ _ _ _ X.ringCatSheaf _ _ I hI _ _ (homOfLE h)

variable {A : CommRingCat.{u}} (f : X ⟶ Spec A)

instance sectionsFunctor_preservesFiniteLimits : PreservesFiniteLimits (sectionsFunctor f) := by
  have : (moduleSpecΓFunctor (R := A) : (Spec A).Modules ⥤ ModuleCat.{u} A).IsRightAdjoint :=
    (tilde.adjunction (R := A)).isRightAdjoint
  unfold sectionsFunctor
  infer_instance

/-- Flasque sheaves of modules form a class adapted to the global sections functor. -/
theorem isAcyclicClass_isFlasque :
    (sectionsFunctor f).IsAcyclicClass (fun M : X.Modules ↦ M.IsFlasque) where
  of_isZero {M} hM U V h s := by
    refine ⟨0, ?_⟩
    have h1 : (𝟙 M : M ⟶ M).app V s = (0 : M ⟶ M).app V s := by rw [hM.eq_of_src (𝟙 M) 0]
    simpa using h1.symm
  of_injective M _ := isFlasque_of_injective M
  of_iso {M N} e hM U V h s := by
    obtain ⟨t, ht⟩ := hM h (e.inv.app V s)
    refine ⟨e.hom.app U t, ?_⟩
    have := ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE h).op) t
    refine this.symm.trans ?_
    change e.hom.app V (M.presheaf.map _ t) = s
    rw [ht]
    change (e.inv ≫ e.hom).app V s = s
    simp
  biprod {M N} hM hN U V h s := by
    obtain ⟨x, hx⟩ := hM h ((biprod.fst : M ⊞ N ⟶ M).app V s)
    obtain ⟨y, hy⟩ := hN h ((biprod.snd : M ⊞ N ⟶ N).app V s)
    refine ⟨(biprod.inl : M ⟶ M ⊞ N).app U x + (biprod.inr : N ⟶ M ⊞ N).app U y, ?_⟩
    have h1 := ConcreteCategory.congr_hom
      ((biprod.inl : M ⟶ M ⊞ N).mapPresheaf.naturality (homOfLE h).op) x
    have h2 := ConcreteCategory.congr_hom
      ((biprod.inr : N ⟶ M ⊞ N).mapPresheaf.naturality (homOfLE h).op) y
    rw [map_add]
    refine (congrArg₂ (· + ·) h1.symm h2.symm).trans ?_
    change (biprod.inl : M ⟶ M ⊞ N).app V (M.presheaf.map _ x) +
      (biprod.inr : N ⟶ M ⊞ N).app V (N.presheaf.map _ y) = s
    rw [hx, hy]
    change ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N)).app V s = s
    rw [biprod.total]
    simp
  epi_map {S} hS h := by
    have hS' := shortExact_map_toAbSheaf hS
    have : TopCat.Sheaf.IsFlasque (S.map toAbSheaf).X₁ := h.isFlasque_toAbSheaf
    exact (ModuleCat.epi_iff_surjective _).2 ((AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact hS' (U := ⊤)))
  of_shortExact {S} hS h₁ h₂ := by
    have hS' := shortExact_map_toAbSheaf hS
    have : TopCat.Sheaf.IsFlasque (S.map toAbSheaf).X₁ := h₁.isFlasque_toAbSheaf
    have : TopCat.Sheaf.IsFlasque (S.map toAbSheaf).X₂ := h₂.isFlasque_toAbSheaf
    exact .of_toAbSheaf (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS')

end AlgebraicGeometry.Scheme.Modules
