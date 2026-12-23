import Canon.Lemmas.Algebra.Homology.KFlatLine
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BoundedCoherent
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ComplexHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# Operations that keep bounded coherent cohomology

On locally Noetherian schemes, flat inverse image, tensoring with a line bundle and proper direct
image keep complexes of quasi-coherent modules with finitely presented cohomology sheaves, all but
finitely many of them zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.boundedCoherent_pullback`: flat inverse image.
* `AlgebraicGeometry.Scheme.Modules.boundedCoherent_tensorComplex_line`,
  `AlgebraicGeometry.Scheme.Modules.boundedCoherent_line_tensorComplex`: line bundles.
* `AlgebraicGeometry.Scheme.Modules.boundedCoherent_pushforward`: proper direct image.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

section Pullback

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [Flat f] [IsLocallyNoetherian X]

/-- A flat inverse image of a complex with bounded coherent cohomology has it. -/
theorem boundedCoherent_pullback (K : CochainComplex Y.Modules ℤ)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) (K.X n))
    (hfp : ∀ n, SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf) (K.homology n))
    (hs : ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n)) :
    (∀ n, SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf)
        ((((pullback f).mapHomologicalComplex (.up ℤ)).obj K).homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s,
        IsZero ((((pullback f).mapHomologicalComplex (.up ℤ)).obj K).homology n) := by
  have := preservesHomology_qcPullback f
  let e (n : ℤ) : (((pullback f).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
      (pullback f).obj (K.homology n) :=
    ((((qcPullback f).mapHomologicalComplex (.up ℤ)).obj
        (Scheme.liftQuasicoherent K hK)).sc n).mapHomologyIso (qcProp X).ι ≪≫
      (qcProp X).ι.mapIso (((Scheme.liftQuasicoherent K hK).sc n).mapHomologyIso (qcPullback f)) ≪≫
      (pullback f).mapIso (homologyLiftIso K hK n)
  refine ⟨fun n ↦ ?_, hs.imp fun s h n hn ↦ ?_⟩
  · have := hfp n
    exact isFinitePresentation_of_coherent (coherent.prop_of_iso (e n).symm
      (coherent_pullback f
        ⟨isQuasicoherent_homology K hK n, hasFiniteSections_of_isFinitePresentation _⟩))
  · have : (pullback f).Additive :=
      (pullbackPushforwardAdjunction f).left_adjoint_additive
    exact ((pullback f).map_isZero (h n hn)).of_iso (e n)

end Pullback

section Tensor

variable {G K : CochainComplex X.Modules ℤ} (hG : Scheme.isKFlatQuasicoherent X G)
  (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
  {m : ℤ} (hG₀ : ∀ p : ℤ, p ≠ m → IsZero (G.homology p)) {L : X.Modules} (hL : L.IsInvertible)
  (eG : G.homology m ≅ L)

include hG hK hG₀ hL eG in
/-- Near every point, tensoring on either side with a complex having a line bundle as its only
cohomology sheaf, in degree `m`, moves the sections of the cohomology up by `m`. -/
theorem exists_affine_homology_tensorComplex_iso (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∀ n,
      Nonempty ((openModuleSections V).obj ((tensorComplex G K).homology (n + m)) ≅
        (openModuleSections V).obj (K.homology n)) ∧
      Nonempty ((openModuleSections V).obj ((tensorComplex K G).homology (n + m)) ≅
        (openModuleSections V).obj (K.homology n)) := by
  obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
  refine ⟨V, hV, hxV, fun n ↦ ?_⟩
  let c : (sectionsComplex G V).homology m ≅ 𝟙_ (ModuleCat.{u} Γ(X, V)) :=
    homologySectionsIso G hG.1 hV m ≪≫ (openModuleSections V).mapIso eG ≪≫
      (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton Γ(X, V) Γ(L, V) (L.res hVU e)) (he V hVU)).symm.toModuleIso
  have h0 (p : ℤ) (hp : p ≠ m) : IsZero ((sectionsComplex G V).homology p) :=
    ((openModuleSections V).map_isZero (hG₀ p hp)).of_iso (homologySectionsIso G hG.1 hV p)
  have := isIso_tensorComparison hV hG.1 hK
  have := isIso_tensorComparison hV hK hG.1
  obtain ⟨l⟩ := (hG.2 V hV).nonempty_homology_tensor_shift_iso h0 c (sectionsComplex K V) n
  obtain ⟨r⟩ := (hG.2 V hV).nonempty_homology_tensor_right_shift_iso h0 c (sectionsComplex K V) n
  exact ⟨⟨(homologySectionsIso _ (isQuasicoherent_tensorComplex hG.1 hK) hV (n + m)).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ (n + m)).mapIso (asIso (tensorComparison V G K)).symm ≪≫
        l ≪≫ homologySectionsIso K hK hV n⟩,
    ⟨(homologySectionsIso _ (isQuasicoherent_tensorComplex hK hG.1) hV (n + m)).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ (n + m)).mapIso (asIso (tensorComparison V K G)).symm ≪≫
        r ≪≫ homologySectionsIso K hK hV n⟩⟩

/-- A module that near every point has the sections of a coherent one is coherent. -/
theorem coherent_of_locally_iso {M N : X.Modules} [M.IsQuasicoherent] (hN : N.HasFiniteSections)
    (h : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      Nonempty ((openModuleSections V).obj M ≅ (openModuleSections V).obj N)) :
    coherent M := by
  choose V hV hx e using h
  refine ⟨‹_›, hasFiniteSections_of_iSup_eq_top V hV
    (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) fun x ↦ ?_⟩
  have : Module.Finite Γ(X, V x) ((openModuleSections (V x)).obj N) := hN (V x) (hV x)
  obtain ⟨i⟩ := e x
  exact Module.Finite.equiv i.toLinearEquiv.symm

/-- A module that near every point has the sections of a zero one is zero. -/
theorem isZero_of_locally_iso {M N : X.Modules} [M.IsQuasicoherent] (hN : IsZero N)
    (h : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      Nonempty ((openModuleSections V).obj M ≅ (openModuleSections V).obj N)) :
    IsZero M := by
  choose V hV hx e using h
  refine isZero_of_affine_cover V hV (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)
    fun x ↦ ?_
  obtain ⟨i⟩ := e x
  have : Subsingleton Γ(M, V x) :=
    ModuleCat.subsingleton_of_isZero (((openModuleSections (V x)).map_isZero hN).of_iso i)
  exact fun _ ↦ Subsingleton.elim _ _

variable [IsLocallyNoetherian X]
  (hfp : ∀ n, SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) (K.homology n))
  (hs : ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n))

include hG hK hG₀ hL eG hfp hs in
/-- Tensoring on the left with a line bundle in any degree keeps bounded coherent cohomology. -/
theorem boundedCoherent_line_tensorComplex :
    (∀ n, SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf)
        ((tensorComplex G K).homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((tensorComplex G K).homology n) := by
  have hq := isQuasicoherent_homology _ (isQuasicoherent_tensorComplex hG.1 hK)
  refine ⟨fun n ↦ ?_, hs.elim fun s h ↦ ⟨s.image (· + m), fun n hn ↦ ?_⟩⟩
  · have := hq n
    have := hfp (n - m)
    refine isFinitePresentation_of_coherent (coherent_of_locally_iso
      (hasFiniteSections_of_isFinitePresentation (K.homology (n - m))) fun x ↦
        (exists_affine_homology_tensorComplex_iso hG hK hG₀ hL eG x).imp fun V h ↦
          ⟨h.1, h.2.1, ?_⟩)
    have e := (h.2.2 (n - m)).1
    rwa [sub_add_cancel] at e
  · have := hq n
    refine isZero_of_locally_iso (h (n - m) fun hm ↦ hn (Finset.mem_image.2 ⟨_, hm, by simp⟩))
      fun x ↦ (exists_affine_homology_tensorComplex_iso hG hK hG₀ hL eG x).imp fun V h ↦
        ⟨h.1, h.2.1, ?_⟩
    have e := (h.2.2 (n - m)).1
    rwa [sub_add_cancel] at e

include hG hK hG₀ hL eG hfp hs in
/-- Tensoring on the right with a line bundle in any degree keeps bounded coherent cohomology. -/
theorem boundedCoherent_tensorComplex_line :
    (∀ n, SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf)
        ((tensorComplex K G).homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((tensorComplex K G).homology n) := by
  have hq := isQuasicoherent_homology _ (isQuasicoherent_tensorComplex hK hG.1)
  refine ⟨fun n ↦ ?_, hs.elim fun s h ↦ ⟨s.image (· + m), fun n hn ↦ ?_⟩⟩
  · have := hq n
    have := hfp (n - m)
    refine isFinitePresentation_of_coherent (coherent_of_locally_iso
      (hasFiniteSections_of_isFinitePresentation (K.homology (n - m))) fun x ↦
        (exists_affine_homology_tensorComplex_iso hG hK hG₀ hL eG x).imp fun V h ↦
          ⟨h.1, h.2.1, ?_⟩)
    have e := (h.2.2 (n - m)).2
    rwa [sub_add_cancel] at e
  · have := hq n
    refine isZero_of_locally_iso (h (n - m) fun hm ↦ hn (Finset.mem_image.2 ⟨_, hm, by simp⟩))
      fun x ↦ (exists_affine_homology_tensorComplex_iso hG hK hG₀ hL eG x).imp fun V h ↦
        ⟨h.1, h.2.1, ?_⟩
    have e := (h.2.2 (n - m)).2
    rwa [sub_add_cancel] at e

end Tensor

section Pushforward

variable (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y] [QuasiCompact f] [QuasiSeparated f]
  {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W)) (hU : ⨆ i, U i = ⊤)

include hUf hU in
/-- A proper direct image, computed by the Čech resolution, of a complex with bounded coherent
cohomology has it. -/
theorem boundedCoherent_pushforward (K : CochainComplex X.Modules ℤ)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hfp : ∀ n, SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) (K.homology n))
    (hs : ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.homology n)) :
    let T := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj
      (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
        ((cechFunctor U).obj (Scheme.liftQuasicoherent K hK)))
    (∀ n, SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf) (T.homology n)) ∧
      ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (T.homology n) := by
  intro T
  obtain ⟨s, hs⟩ := hs
  obtain ⟨a, b, ha, hb⟩ := exists_bounds_of_finset K hK s hs
  refine ⟨fun n ↦ isFinitePresentation_homology_map_cechFunctor f U hUf hU (a := a) (b := b) _
    (fun p ↦ have := hfp p; coherent_homology_lift K hK p) n,
    Finset.Ico a (b + Fintype.card ι), fun n hn ↦ ?_⟩
  have hn' : n < a ∨ b + Fintype.card ι ≤ n := by
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    exact hn
  exact ((qcProp Y).ι.map_isZero (isZero_homology_map_cechFunctor f U hUf
    (Scheme.liftQuasicoherent K hK) hn')).of_iso
      ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
        ((cechFunctor U).obj (Scheme.liftQuasicoherent K hK))).sc n |>.mapHomologyIso (qcProp Y).ι)

end Pushforward

end AlgebraicGeometry.Scheme.Modules
