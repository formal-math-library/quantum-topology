import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Canon.Lemmas.Spectrum.ContinuousSpectrification
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

noncomputable section

namespace CoordinateFree.SpectrificationSanity

open CategoryTheory OnePoint Topology

universe u

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Every map from a prespectrum to a spectrum factors once through its spectrification. -/
theorem hom_existsUnique (D : Prespectrum.{u, u} A) (Z : Spectrum.{u, u} A) (g : D ⟶ Z.obj) :
    ∃! f : (spectrificationFunctor A).obj D ⟶ Z,
      (spectrificationAdjunction A).unit.app D ≫ f.hom = g := by
  refine ⟨((spectrificationAdjunction A).homEquiv D Z).symm g, ?_, fun f hf => ?_⟩
  · exact ((spectrificationAdjunction A).homEquiv D Z).apply_symm_apply g
  · exact ((spectrificationAdjunction A).homEquiv D Z).eq_symm_apply.2 hf

/-- The maps induced on spectrifications commute with the units. -/
theorem unit_naturality {D D' : Prespectrum.{u, u} A} (f : D ⟶ D') :
    f ≫ (spectrificationAdjunction A).unit.app D' =
      (spectrificationAdjunction A).unit.app D ≫ ((spectrificationFunctor A).map f).hom :=
  (spectrificationAdjunction A).unit.naturality f

/-- A spectrum is its own spectrification: `L` is a reflection. -/
theorem isIso_unit_of_spectrum (Z : Spectrum.{u, u} A) :
    IsIso ((spectrificationAdjunction A).unit.app Z.obj) :=
  (spectrificationAdjunction A).isIso_unit_app_of_iso
    (Iso.refl ((Prespectrum.IsSpectrum (A := A)).ι.obj Z))

/-- The spectrification of a spectrum is isomorphic to it. -/
theorem nonempty_iso_of_spectrum (Z : Spectrum.{u, u} A) :
    Nonempty ((spectrificationFunctor A).obj Z.obj ≅ Z) :=
  have := isIso_unit_of_spectrum Z
  ⟨(ObjectProperty.isoMk _ (asIso ((spectrificationAdjunction A).unit.app Z.obj))).symm⟩

/-- A prespectrum that is not a spectrum differs from its spectrification. -/
theorem not_isIso_unit_of_not_isSpectrum (D : Prespectrum.{u, u} A) (hD : ¬ D.IsSpectrum) :
    ¬ IsIso ((spectrificationAdjunction A).unit.app D) := by
  intro h
  refine hD fun V W hVW => ?_
  let η := (spectrificationAdjunction A).unit.app D
  let e := fun T => (inv η).map T
  have hl : ∀ T x, e T (η.map T x) = x := fun T x =>
    congrArg (fun q : D ⟶ D => q.map T x) (IsIso.hom_inv_id η)
  have hr : ∀ T x, η.map T (e T x) = x := fun T x =>
    congrArg (fun q : ((spectrificationFunctor A).obj D).obj ⟶ _ => q.map T x)
      (IsIso.inv_hom_id η)
  let h₁ : ∀ T, D.space T ≃ₜ ((spectrificationFunctor A).obj D).obj.space T := fun T =>
    { toFun := η.map T, invFun := e T, left_inv := hl T, right_inv := hr T
      continuous_toFun := (η.map T).continuous, continuous_invFun := (e T).continuous }
  let L := ((spectrificationFunctor A).obj D).property V W hVW
  let post : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (((spectrificationFunctor A).obj D).obj.base W) ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (D.base W) :=
    { toFun := fun φ => ⟨(e W).comp φ.1, (congrArg (e W) φ.2).trans ((inv η).map_base W)⟩
      invFun := fun φ => ⟨(η.map W).comp φ.1, (congrArg (η.map W) φ.2).trans (η.map_base W)⟩
      left_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => hr W _)
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => hl W _)
      continuous_toFun :=
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _ }
  refine Eq.subst (motive := IsHomeomorph) ?_
    (post.isHomeomorph.comp (L.comp (h₁ V).isHomeomorph))
  funext x
  refine Subtype.ext (ContinuousMap.ext fun a => ?_)
  exact (congrArg (e W) (η.map_structureMap V W hVW (x, a)).symm).trans (hl W _)

/-- The constant prespectrum on the indiscrete two-point space. -/
def twoPoint (A : IndexingSet U) : Prespectrum.{u, u} A :=
  letI : TopologicalSpace (ULift.{u} Bool) := ⊤
  { space := fun _ => ULift.{u} Bool
    base := fun _ => ⟨false⟩
    structureMap := fun _ _ _ => ⟨fun p => p.2.elim ⟨false⟩ fun _ => p.1, continuous_top⟩
    structureMap_base := fun _ _ _ a => by cases a <;> rfl
    structureMap_infty := fun _ _ _ _ => rfl
    structureMap_self := fun _ _ => rfl
    structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }

/-- The two-point prespectrum maps onto the constant functions of the cofree spectrum. -/
def constants (A : IndexingSet U) : twoPoint A ⟶ (Models.cofreeSpectrum A).obj where
  map _ := ⟨fun x _ => x.down, continuous_top⟩
  map_base _ := rfl
  map_structureMap _ _ _ p := by obtain ⟨x, a⟩ := p; cases a <;> rfl

/-- Spectrification does not collapse the two-point prespectrum: its two points stay apart at
every level. -/
theorem unit_twoPoint_ne (V : A) :
    ((spectrificationAdjunction A).unit.app (twoPoint A)).map V ⟨true⟩ ≠
      ((spectrificationFunctor A).obj (twoPoint A)).obj.base V := by
  intro h
  obtain ⟨f, hf, -⟩ := hom_existsUnique (twoPoint A) (Models.cofreeSpectrum A) (constants A)
  have h₁ := congrArg (fun q : twoPoint A ⟶ (Models.cofreeSpectrum A).obj => q.map V ⟨true⟩) hf
  have : (constants A).map V ⟨true⟩ = (Models.cofreeSpectrum A).obj.base V :=
    h₁.symm.trans ((congrArg (f.hom.map V) h).trans (f.hom.map_base V))
  exact Bool.noConfusion (congrFun this 0)

/-- Over `ℝ` the two-point prespectrum is not a spectrum, so spectrification changes it. -/
theorem twoPoint_not_isSpectrum :
    ¬ Prespectrum.IsSpectrum (twoPoint (IndexingSet.univ : IndexingSet ℝ)) := by
  intro h
  classical
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ ℝ) := inferInstance
  have htop : FiniteDimensional ℝ (⊤ : Submodule ℝ ℝ) := inferInstance
  let one : ↥((⊤ : Submodule ℝ ℝ) ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) := ⟨1, trivial, by simp⟩
  let s : OnePoint ↥((⊤ : Submodule ℝ ℝ) ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) → ULift.{0} Bool :=
    fun a => ⟨decide (a = OnePoint.some one)⟩
  obtain ⟨x, hx⟩ := (h ⟨⊥, hbot⟩ ⟨⊤, htop⟩ bot_le).surjective
    ⟨⟨s, continuous_top⟩, ULift.ext _ _ (decide_eq_false (OnePoint.infty_ne_coe one))⟩
  have h₁ := congrArg (fun φ => (φ.1 (OnePoint.some one)).down) hx
  have h₀ := congrArg (fun φ => (φ.1 (OnePoint.some 0)).down) hx
  have h₁' : x.down = true := h₁.trans (decide_eq_true rfl)
  have h₀' : x.down = false := h₀.trans (decide_eq_false fun he =>
    zero_ne_one (congrArg Subtype.val (OnePoint.coe_injective he)))
  exact Bool.noConfusion (h₁'.symm.trans h₀')

/-- The two-point prespectrum over `ℝ` is changed by spectrification. -/
theorem twoPoint_unit_not_isIso :
    ¬ IsIso ((spectrificationAdjunction (IndexingSet.univ : IndexingSet ℝ)).unit.app
      (twoPoint IndexingSet.univ)) :=
  not_isIso_unit_of_not_isSpectrum _ twoPoint_not_isSpectrum

/-- The sphere prespectrum `W ↦ S^W`, the suspension prespectrum of `S⁰`. -/
def sphere (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  space W := OnePoint ↥(W.1 ⊓ (⊥ : Submodule ℝ U)ᗮ)
  base _ := ∞
  structureMap V W h := join (complementAdd bot_le h)
  structureMap_base V W h a := join_infty_left _ a
  structureMap_infty V W h x := join_infty_right _ x
  structureMap_self V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_zero x.1))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    join_assoc _ _ (complementAdd h₁₂ h₂₃) _ (fun _ _ _ => Subtype.ext (add_assoc _ _ _)) x
      (OnePoint.some a) (OnePoint.some b)

/-- The spaces of the sphere prespectrum are compact Hausdorff, so compactly generated. -/
theorem sphere_space_compact_t2 (W : (IndexingSet.univ : IndexingSet U)) :
    CompactSpace ((sphere U).space W) ∧ T2Space ((sphere U).space W) :=
  ⟨inferInstanceAs (CompactSpace (OnePoint _)), inferInstanceAs (T2Space (OnePoint _))⟩

/-- The value on the sphere prespectrum: maps out of its spectrification into a spectrum `Z` are
the points of `Z` at `0`, by evaluation at the non-base point of `S⁰`. -/
theorem sphere_value (Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :
    Function.Bijective fun f : (spectrificationFunctor IndexingSet.univ).obj (sphere U) ⟶ Z =>
      ((spectrificationAdjunction IndexingSet.univ).homEquiv _ Z f).map
        ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩ (OnePoint.some 0) := by
  let O : (IndexingSet.univ : IndexingSet U) :=
    ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩
  let e : (sphere U ⟶ Z.obj) ≃ Z.obj.space O :=
    { toFun := fun g => g.map O (OnePoint.some 0)
      invFun := fun z =>
        { map := fun W => (Z.obj.structureMap O W bot_le).comp
            ((ContinuousMap.const _ z).prodMk (ContinuousMap.id _))
          map_base := fun W => Z.obj.structureMap_infty O W bot_le z
          map_structureMap := fun V W h p =>
            (Z.obj.structureMap_join O V W bot_le h z p.1 p.2).symm }
      left_inv := fun g => Prespectrum.Hom.ext <| funext fun W => ContinuousMap.ext fun c => by
        refine (g.map_structureMap O W bot_le (OnePoint.some 0, c)).symm.trans ?_
        refine congrArg (g.map W) ?_
        induction c using OnePoint.rec with
        | infty => rfl
        | coe c => exact congrArg OnePoint.some (Subtype.ext (zero_add c.1))
      right_inv := fun z => Z.obj.structureMap_self O z }
  exact (((spectrificationAdjunction IndexingSet.univ).homEquiv (sphere U) Z).trans e).bijective

/-- The spectrification of the sphere prespectrum over `ℝ^∞` is non-trivial: it has distinct maps to
the cofree spectrum. -/
theorem sphere_spectrification_nontrivial :
    IsUniverse Models.RealInfty ∧
      Nontrivial ((spectrificationFunctor IndexingSet.univ).obj (sphere Models.RealInfty) ⟶
        Models.cofreeSpectrum IndexingSet.univ) := by
  refine ⟨Models.isUniverse_realInfty, ?_⟩
  obtain ⟨f, hf⟩ := (sphere_value (Models.cofreeSpectrum
    (IndexingSet.univ : IndexingSet Models.RealInfty))).surjective
    (Models.origin _ _)
  obtain ⟨g, hg⟩ := (sphere_value (Models.cofreeSpectrum
    (IndexingSet.univ : IndexingSet Models.RealInfty))).surjective
    ((Models.cofreeSpectrum IndexingSet.univ).obj.base _)
  exact ⟨f, g, fun h => Models.origin_ne_base _ _ (by subst h; exact hf.symm.trans hg)⟩

/-- The sphere prespectrum over `ℝ` is not a spectrum: the reflection of `S¹` is no loop coming
from `S⁰`. -/
theorem sphere_not_isSpectrum : ¬ (sphere ℝ).IsSpectrum := by
  intro h
  let O : (IndexingSet.univ : IndexingSet ℝ) :=
    ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ ℝ) from inferInstance⟩
  let W : (IndexingSet.univ : IndexingSet ℝ) :=
    ⟨⊤, show FiniteDimensional ℝ (⊤ : Submodule ℝ ℝ) from inferInstance⟩
  let n : C(OnePoint ↥(W.1 ⊓ O.1ᗮ), (sphere ℝ).space W) :=
    ⟨(Homeomorph.neg ↥(W.1 ⊓ O.1ᗮ)).onePointCongr, Homeomorph.continuous _⟩
  obtain ⟨x, hx⟩ := (h O W bot_le).surjective ⟨n, rfl⟩
  let one : ↥(W.1 ⊓ O.1ᗮ) := ⟨1, trivial, by simp [O]⟩
  have h₁ := congrArg (fun φ => φ.1 (OnePoint.some one)) hx
  revert h₁
  induction x using OnePoint.rec with
  | infty => exact fun h₁ => OnePoint.infty_ne_coe _ h₁
  | coe x =>
    intro h₁
    have hx0 : x.1 = 0 := by simpa [O] using x.2.1
    have h₂ : x.1 + 1 = -1 := congrArg Subtype.val (OnePoint.coe_injective h₁)
    norm_num [hx0] at h₂

/-- Spectrification changes the sphere prespectrum over `ℝ`. -/
theorem sphere_unit_not_isIso :
    ¬ IsIso ((spectrificationAdjunction (IndexingSet.univ : IndexingSet ℝ)).unit.app (sphere ℝ)) :=
  not_isIso_unit_of_not_isSpectrum _ sphere_not_isSpectrum

/-! ### Continuity, colimits and smash products -/

/-- **Spectrification is continuous:** it carries a continuous family of maps of prespectra to a
continuous family of maps of spectra. -/
theorem continuous_map {D D' : Prespectrum.{u, u} A} [∀ V, CompactlyGeneratedSpace (D.space V)]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {f : K → (D ⟶ D')}
    (hf : Continuous f) : Continuous fun k => (spectrificationFunctor A).map (f k) :=
  continuous_map_spectrification hf

/-- **Colimits of spectra:** the colimit of a diagram of spectra is the spectrification of the
colimit of the prespectra. -/
theorem exists_isColimit {J : Type*} [Category J] {F : J ⥤ Spectrum.{u, u} A}
    {c : Limits.Cocone (F ⋙ (Prespectrum.IsSpectrum (A := A)).ι)} (hc : Limits.IsColimit c) :
    ∃ t : Limits.Cocone F, Nonempty (Limits.IsColimit t) ∧
      t.pt = (spectrificationFunctor A).obj c.pt :=
  nonempty_isColimit_spectrification hc

/-- **Smash products with a space:** that of `K₊` with the spectrification of `D` is universal for
the maps out of the prespectrum `K₊ ∧ D` into spectra, so it is the spectrification of that
prespectrum. -/
theorem existsUnique_of_tensor (K : Type u) [TopologicalSpace K] [LocallyCompactSpace K]
    (D : Prespectrum.{u, u} A) (T : Tensor.{u, u, u, u} K ((spectrificationFunctor A).obj D))
    (Z : Spectrum.{u, u} A) (g : TensorHom K D Z.obj) :
    ∃! f : T.spectrum ⟶ Z, ∀ V k x, f.hom.map V
      (T.unit.map V (k, ((spectrificationAdjunction A).unit.app D).map V x)) = g.map V (k, x) :=
  existsUnique_of_tensor_spectrification K D T Z g

end CoordinateFree.SpectrificationSanity

end
