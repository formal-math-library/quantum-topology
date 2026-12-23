import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SupportedBaseChange

/-!
# Base change of Čech resolutions

For a cartesian square of schemes and a cover `U` of the source of `f` that is affine over the
base, the base change map `g^* f_* ⟶ f'_* g'^*` is invertible on Čech resolutions, and the inverse
image of a Čech resolution is adapted to the direct image along `f'` for the cover `g'^{-1} U`.
No flatness is needed on this level.

## Main results

* `Scheme.Modules.isIso_qcBaseChangeMap_cechFunctor`
* `Scheme.Modules.quasiIso_map_cechUnit_pullback_cechFunctor`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- A morphism from an open is affine if the open meets preimages of affine opens in affine
opens. -/
lemma isAffineHom_ι_comp (f : X ⟶ Y) (D : X.Opens)
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W)) :
    IsAffineHom (D.ι ≫ f) := by
  refine ⟨fun W hW ↦ ?_⟩
  rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι,
    image_preimage_ι]
  exact hD W hW

/-- Over a base change, the preimage of an open affine over the base is affine over the base. -/
lemma isAffineOpen_preimage_inf_of_isPullback (H : IsPullback f' g' g f) (D : X.Opens)
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W)) (W' : Y'.Opens)
    (hW' : IsAffineOpen W') : IsAffineOpen (g' ⁻¹ᵁ D ⊓ f' ⁻¹ᵁ W') := by
  have := isAffineHom_ι_comp f D hD
  have : IsAffineHom ((g' ⁻¹ᵁ D).ι ≫ f') := MorphismProperty.of_isPullback
    ((isPullback_morphismRestrict g' D).paste_vert H.flip) inferInstance
  have h := hW'.preimage ((g' ⁻¹ᵁ D).ι ≫ f')
  rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (g' ⁻¹ᵁ D).ι,
    image_preimage_ι] at h

/-- A module supported in `D` is supported in every larger open. -/
lemma bijective_res_inf_of_le {M : X.Modules} {D D' : X.Opens} (h : D ≤ D')
    (hM : ∀ V : X.Opens, Function.Bijective (M.res (inf_le_left : V ⊓ D ≤ V))) (V : X.Opens) :
    Function.Bijective (M.res (inf_le_left : V ⊓ D' ≤ V)) := by
  have h₁ : V ⊓ D ≤ V ⊓ D' ⊓ D := le_inf (inf_le_inf_left V h) inf_le_right
  have h₂ : V ⊓ D' ⊓ D ≤ V ⊓ D := inf_le_inf_right D inf_le_left
  have e : M.res (inf_le_left : V ⊓ D ≤ V) =
      M.res h₁ ∘ M.res (inf_le_left : V ⊓ D' ⊓ D ≤ V ⊓ D') ∘ M.res inf_le_left :=
    funext fun x ↦ ((res_res _ _ _).trans (res_res _ _ _)).symm
  have hb : Function.Bijective (M.res h₁) :=
    ⟨res_injective_of_le h₁ h₂, fun y ↦ ⟨M.res h₂ y, (res_res _ _ _).trans (res_self y)⟩⟩
  have hV := hM V
  rw [e, hb.of_comp_iff' , (hM (V ⊓ D')).of_comp_iff'] at hV
  exact hV

variable {ι : Type} [LinearOrder ι] (U : ι → X.Opens)

omit [LinearOrder ι] in
/-- Intersections of preimages are preimages of intersections. -/
lemma preimage_finsetInf (g' : X' ⟶ X) (s : Finset ι) :
    g' ⁻¹ᵁ s.inf U = s.inf fun i ↦ g' ⁻¹ᵁ U i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.inf_cons, Scheme.Hom.preimage_inf, ih]

omit [LinearOrder ι] in
/-- Preimages of a family with quasi-compact inclusions of intersections form such a family. -/
lemma quasiCompact_finsetInf_preimage_ι (g' : X' ⟶ X) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
    (s : Finset ι) : QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι := by
  rw [← preimage_finsetInf]
  exact MorphismProperty.of_isPullback (isPullback_morphismRestrict g' (s.inf U))
    (inferInstance : QuasiCompact (s.inf U).ι)

section Map

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']

variable (f g f' g') in
/-- The base change map on quasi-coherent modules. -/
def qcBaseChangeMap (w : g' ≫ f = f' ≫ g) :
    qcPushforward f ⋙ qcPullback g ⟶ qcPullback g' ⋙ qcPushforward f' where
  app M := (qcProp Y').homMk ((pushforwardBaseChangeMap f g f' g' w).app M.obj)
  naturality _ _ φ := InducedCategory.hom_ext ((pushforwardBaseChangeMap f g f' g' w).naturality φ.hom)

variable [Fintype ι] [∀ s : Finset ι, QuasiCompact (s.inf U).ι]

/-- **Base change on Čech resolutions**: the base change map is invertible. -/
theorem isIso_qcBaseChangeMap_cechFunctor (H : IsPullback f' g' g f)
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    IsIso ((NatTrans.mapHomologicalComplex (qcBaseChangeMap f g f' g' H.w.symm) (.up ℤ)).app
      ((cechFunctor U).obj K)) := by
  let β := qcBaseChangeMap f g f' g' H.w.symm
  let G := (qcCechComplexSystem U).obj K
  let Φ := qcPushforward f ⋙ qcPullback g
  let Ψ := qcPullback g' ⋙ qcPushforward f'
  have (n : ℤ) : IsIso (((NatTrans.mapHomologicalComplex β (.up ℤ)).app
      ((cechFunctor U).obj K)).f n) := by
    let T : ↥(AlternatingCech.nonemptyFamily ι) → (qcProp X).FullSubcategory :=
      fun s ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))
    change IsIso (β.app (∏ᶜ T))
    have hs (s : ↥(AlternatingCech.nonemptyFamily ι)) : IsIso (β.app (T s)) := by
      have hne := AlternatingCech.mem_nonemptyFamily.1 s.2
      obtain ⟨j, hj⟩ := hne
      have := hUi s.1 ⟨j, hj⟩
      let M := (K.X (n + 1 - (s.1.card : ℤ))).obj
      have : (extendOpen (s.1.inf U) M).IsQuasicoherent := isQuasicoherent_extendOpen _ _
      have := isIso_pushforwardBaseChangeMap_app_of_supported H (extendOpen (s.1.inf U) M)
        (s.1.inf U) (bijective_res_of_iso_pushforward (Iso.refl _))
        (bijective_res_pullback_extendOpen g' _ M)
        (fun V hV ↦ by rw [inf_comm]; exact hUf s.1 ⟨j, hj⟩ V hV)
        (fun V' hV' ↦ by
          rw [inf_comm]
          exact isAffineOpen_preimage_inf_of_isPullback H _ (hUf s.1 ⟨j, hj⟩) V' hV')
      have : IsIso ((qcProp Y').ι.map (β.app (T s))) := this
      exact isIso_of_fully_faithful (qcProp Y').ι _
    have e : β.app (∏ᶜ T) ≫ piComparison Ψ T =
        piComparison Φ T ≫ Limits.Pi.map fun s ↦ β.app (T s) := by
      refine Pi.hom_ext _ _ fun s ↦ ?_
      rw [Category.assoc, piComparison_comp_π]
      erw [Category.assoc, Pi.map_π]
      rw [← Category.assoc]
      erw [piComparison_comp_π]
      exact (β.naturality (Pi.π T s)).symm
    have : IsIso (β.app (∏ᶜ T) ≫ piComparison Ψ T) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (piComparison Ψ T)
  exact HomologicalComplex.Hom.isIso_of_components _

omit [QuasiCompact f] [QuasiSeparated f] in
/-- **Inverse images of Čech resolutions are adapted** to direct images, for the inverse image of
the cover. -/
theorem quasiIso_map_cechUnit_pullback_cechFunctor
    [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso (((qcPushforward f').mapHomologicalComplex (.up ℤ)).map
      ((cechUnit fun i ↦ g' ⁻¹ᵁ U i).app
        (((qcPullback g').mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj K)))) := by
  refine quasiIso_of_affineSections (fun _ : Unit ↦ (⊤ : Y'.Opens)) ciSup_const _ fun W _ _ ↦ ?_
  let Θ := (affineSections (f' ⁻¹ᵁ W)).mapHomologicalComplex (.up ℤ)
  let U' : ι → X'.Opens := fun i ↦ g' ⁻¹ᵁ U i
  let G := (qcCechComplexSystem U).obj K ⋙ (qcPullback g').mapHomologicalComplex (.up ℤ)
  let hu := AlternatingCech.isUpperFamily_nonemptyFamily ι
  have hG : QuasiIso (Θ.map ((cechUnit U').app (AlternatingCech.total G hu))) := by
    refine quasiIso_sections_cechUnit_total U' hu G (fun s hs ↦ ?_) _
    obtain ⟨j, hj⟩ := AlternatingCech.mem_nonemptyFamily.1 hs
    refine ⟨j, fun n V ↦ ?_⟩
    have := hUi s ⟨j, hj⟩
    have hle : g' ⁻¹ᵁ s.inf U ≤ g' ⁻¹ᵁ U j := g'.preimage_mono (Finset.inf_le hj)
    exact bijective_res_inf_of_le hle
      (bijective_res_pullback_extendOpen g' (s.inf U) (K.X n).obj) V
  let e := AlternatingCech.mapTotalIso (qcPullback g') hu ((qcCechComplexSystem U).obj K)
  have h := congrArg Θ.map ((cechUnit U').naturality e.hom)
  rw [Functor.id_map, Θ.map_comp, Θ.map_comp] at h
  change QuasiIso (Θ.map ((cechUnit U').app _))
  have hc : QuasiIso (Θ.map ((cechUnit U').app
      (((qcPullback g').mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj K))) ≫
        Θ.map ((cechFunctor U').map e.hom)) :=
    h ▸ (inferInstance : QuasiIso (Θ.map e.hom ≫
      Θ.map ((cechUnit U').app (AlternatingCech.total G hu))))
  have := hc
  exact quasiIso_of_comp_right _ (Θ.map ((cechFunctor U').map e.hom))

end Map

end AlgebraicGeometry.Scheme.Modules
