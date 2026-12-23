import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet

/-!
# Base change of determinants of cohomology along the identity

The base change map of determinants of cohomology along the identity is the identity.

## Main statements

* `AlgebraicGeometry.DetCohomology.isDetBaseChange_id`.
* `AlgebraicGeometry.DetCohomology.isLocallyFreeOfRank_detCohomology`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Identifications of inverse images along equal maps compose. -/
theorem pullbackCongr_trans {g g' g'' : X ⟶ Y} (h : g = g') (h' : g' = g'') (M : Y.Modules) :
    (pullbackCongr h).app M ≪≫ (pullbackCongr h').app M = (pullbackCongr (h.trans h')).app M := by
  subst h h'
  ext1
  exact Category.id_comp _

/-- An identification of inverse images along a map and itself is the identity. -/
theorem pullbackCongr_self {g : X ⟶ Y} (h : g = g) (M : Y.Modules) :
    (pullbackCongr h).app M = Iso.refl ((pullback g).obj M) :=
  Iso.ext rfl

/-- The transpose of a map out of a pullback sends a section to the image of its pullback. -/
theorem homEquiv_app (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (β : (pullback g).obj M ⟶ N) (U : Y.Opens) (x : Γ(M, U)) :
    (((pullbackPushforwardAdjunction g).homEquiv _ _) β).app U x =
      β.app (g ⁻¹ᵁ U) (pullbackSectionHom g M le_rfl x) :=
  congrArg (β.app (g ⁻¹ᵁ U)) (res_self _).symm

private theorem comp_app_section {L M N : Y.Modules} (φ : L ⟶ M) (ψ : M ⟶ N) (U : Y.Opens)
    (x : Γ(L, U)) : (φ ≫ ψ).app U x = ψ.app U (φ.app U x) :=
  rfl

/-- A section pulled back along a map equal to the identity is its restriction. -/
private theorem pullbackIdCongrIso_hom_pullbackSection {g : Y ⟶ Y} (e : g = 𝟙 Y) (M : Y.Modules)
    {A B : Y.Opens} (h : B ≤ g ⁻¹ᵁ A) (hle : B ≤ A) (m : Γ(M, A)) :
    (pullbackIdCongrIso e M).hom.app B (pullbackSectionHom g M h m) = M.res hle m :=
  (congrArg (fun φ => φ.app B (pullbackSectionHom g M h m)) (pullbackIdCongrIso_hom e M)).trans <|
    (comp_app_section ((pullbackCongr e).hom.app M) ((pullbackId Y).hom.app M) B
      (pullbackSectionHom g M h m)).trans <|
    (congrArg (((pullbackId Y).hom.app M).app B) (pullbackCongr_hom_pullbackSection _ e M h m)).trans
      (pullbackId_hom_pullbackSection M hle m)

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' S'' : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- A section pulled back along the identity of the base is its restriction. -/
theorem totalIdIso_hom_pullbackSection {A B : (Total f S).Opens}
    (h : B ≤ totalMap f (𝟙 S) ⁻¹ᵁ A) (hle : B ≤ A) (m : Γ(E, A)) :
    (totalIdIso f (𝟙 S) rfl E).hom.app B
        (Scheme.Modules.pullbackSectionHom (totalMap f (𝟙 S)) E h m) = E.res hle m :=
  Scheme.Modules.pullbackIdCongrIso_hom_pullbackSection (totalMap_id f rfl) E h hle m

/-- The cochains of a frame that is pulled back and then mapped. -/
private theorem Frame.map_pullback_gen₀ (φ : S' ⟶ S) {F : (Total f S').Modules}
    (ψ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ F) {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (a : Frame E V) (i : Fin a.rank₀) (U : X.affineOpens) :
    ((a.pullback φ h).map ψ).gen₀ i U = ψ.app (box f S' U.1 V')
      (Scheme.Modules.pullbackSectionHom (totalMap f φ) E (box_le_preimage_totalMap φ U.1 h)
        (a.gen₀ i U)) :=
  rfl

private theorem Frame.map_pullback_gen₁ (φ : S' ⟶ S) {F : (Total f S').Modules}
    (ψ : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ F) {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (a : Frame E V) (j : Fin a.rank₁) (U U' : X.affineOpens) :
    ((a.pullback φ h).map ψ).gen₁ j U U' = ψ.app (box f S' (U.1 ⊓ U'.1) V')
      (Scheme.Modules.pullbackSectionHom (totalMap f φ) E
        (box_le_preimage_totalMap φ (U.1 ⊓ U'.1) h) (a.gen₁ j U U')) :=
  rfl

/-- A frame pulled back along the identity is its restriction. -/
theorem Frame.pullback_id {V V' : S.left.Opens} (h : V' ≤ V) (a : Frame E V) :
    (a.pullback (𝟙 S) h).map (totalIdIso f (𝟙 S) rfl E).hom = a.restrict h := by
  refine Frame.ext rfl rfl (heq_of_eq ?_) (heq_of_eq (funext fun i => funext fun U => ?_))
    (heq_of_eq (funext fun j => funext₂ fun U U' => ?_))
  · show a.d.map ((𝟙 S : S ⟶ S).left.appLE V V' h).hom = a.d.map (resFun h)
    exact congrArg (fun r => a.d.map r.hom) (Scheme.Modules.id_appLE h)
  · exact (Frame.map_pullback_gen₀ (𝟙 S) _ h a i U).trans
      (totalIdIso_hom_pullbackSection (box_le_preimage_totalMap (𝟙 S) U.1 h)
        (box_mono le_rfl h) (a.gen₀ i U))
  · exact (Frame.map_pullback_gen₁ (𝟙 S) _ h a j U U').trans
      (totalIdIso_hom_pullbackSection (box_le_preimage_totalMap (𝟙 S) (U.1 ⊓ U'.1) h)
        (box_mono le_rfl h) (a.gen₁ j U U'))

variable (E) in
/-- The base change map along the identity is the identity. -/
theorem isDetBaseChange_id :
    IsDetBaseChange (𝟙 S) E ((Scheme.Modules.pullbackId S.left).hom.app (detCohomology f S E) ≫
      detCohomologyMap (totalIdIso f (𝟙 S) rfl E).symm) := by
  intro U ω V hV V' h a b δ hd
  rw [Scheme.Modules.homEquiv_app]
  show value ((detCohomologyMap _).app _ (((Scheme.Modules.pullbackId S.left).hom.app _).app _
    (Scheme.Modules.pullbackSectionHom (𝟙 S.left) _ _ ω))) V' _ b = _
  refine (congrArg (fun z => value ((detCohomologyMap _).app _ z) V' _ b)
    (Scheme.Modules.pullbackId_hom_pullbackSection (detCohomology f S E) le_rfl ω)).trans ?_
  rw [Scheme.Modules.res_self]
  have hd' := hd.map (totalIdIso f (𝟙 S) rfl E).hom
  erw [Frame.pullback_id h] at hd'
  let W : sections E U := ω
  refine (W.2.2 V' (h.trans hV) (a.restrict h) (b.map (totalIdIso f (𝟙 S) rfl E)) δ hd').trans ?_
  refine congrArg (δ * ·) ((W.2.1 V V' hV h a).symm.trans ?_)
  exact (ConcreteCategory.congr_hom (Scheme.Modules.id_appLE (Y := S.left) h) _).symm

/-- The two identifications of the pullback along a composite are inverse to each other. -/
theorem pullbackTotalIso_trans_totalCompIso (φ : S'' ⟶ S') (ψ : S' ⟶ S)
    (E : (Total f S).Modules) :
    pullbackTotalIso E φ ψ ≪≫ totalCompIso f φ ψ (φ ≫ ψ) rfl E = Iso.refl _ := by
  rw [pullbackTotalIso, Scheme.Modules.pullbackCompCongrIso, totalCompIso, Iso.trans_assoc,
    ← Iso.trans_assoc ((Scheme.Modules.pullbackCongr _).app E),
    Scheme.Modules.pullbackCongr_trans, Scheme.Modules.pullbackCongr_self, Iso.refl_trans,
    Iso.self_symm_id]

/-- A locally free generator in every neighbourhood makes `D(E)` locally free of rank one. -/
theorem isLocallyFreeOfRank_detCohomology
    (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V)) :
    Scheme.Modules.IsLocallyFreeOfRank 1 (detCohomology f S E) :=
  Scheme.Modules.isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨V, hV, ⟨b⟩⟩ := hE x
    refine ⟨V.1, fun _ => show Γ(detCohomology f S E, V.1) from generator b le_rfl, hV,
      fun W hW => ?_⟩
    have h := (isGenerator_generator b W hW).comp
      (Equiv.funUnique (Fin 1) Γ(S.left, W)).bijective
    simpa [Function.comp_def, Scheme.Modules.res] using h

end DetCohomology

end AlgebraicGeometry
