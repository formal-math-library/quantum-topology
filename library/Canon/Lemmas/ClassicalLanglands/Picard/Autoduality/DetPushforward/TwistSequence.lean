import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModule
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# A line bundle twisted down along a closed subscheme

For a closed immersion `i : Z → Y` with invertible ideal sheaf `I` and a line bundle `M` on `Y`,
multiplication `M ⊗ I → M` and the restriction `M → i_* i^* M` form a short exact sequence.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.twistSequence`.
* `AlgebraicGeometry.Scheme.Modules.shortExact_twistSequence`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge (IsFrame)

namespace AlgebraicGeometry.Scheme.Modules

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y) (M : Y.Modules)

/-- Multiplication of sections by the functions of the ideal sheaf. -/
def twistHom : tensorObj M (idealModule i) ⟶ M :=
  tensorMap (𝟙 M) (idealModuleι i) ≫ (tensorSwap M (structureModule Y)).hom ≫ tensorUnitHom M

/-- The function of a section of the ideal sheaf. -/
abbrev idealFun {U : Y.Opens} (a : Γ(idealModule i, U)) : Γ(Y, U) :=
  (idealModuleι i).app U a

theorem app_idealFun {U : Y.Opens} (a : Γ(idealModule i, U)) : i.app U (idealFun i a) = 0 :=
  (mem_range_idealModuleι_app i _).1 ⟨a, rfl⟩

/-- The value of `twistHom` on a product of sections. -/
theorem twistHom_tmul {U : Y.Opens} (m : Γ(M, U)) (a : Γ(idealModule i, U)) :
    (twistHom i M).app U (tmul m a) = idealFun i a • m := by
  show (tensorUnitHom M).app U ((tensorSwapHom M (structureModule Y)).app U
    ((tensorMap (𝟙 M) (idealModuleι i)).app U (tmul m a))) = _
  refine (congrArg (fun t => (tensorUnitHom M).app U ((tensorSwapHom M (structureModule Y)).app U t))
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) (idealModuleι i) m a)).trans ?_
  exact (congrArg ((tensorUnitHom M).app U) (tensorSwapHom_tmul _ _)).trans (tensorUnitHom_tmul _ _)

/-- Products of sections by functions vanishing on `Z` vanish on `Z`. -/
theorem twistHom_comp_unit :
    twistHom i M ≫ (pullbackPushforwardAdjunction i).unit.app M = 0 :=
  tensorObj_hom_ext fun U m a => by
    show pullbackSec i M U ((twistHom i M).app U (tmul m a)) = 0
    rw [twistHom_tmul, pullbackSec_smul, app_idealFun, zero_smul]

/-- The sequence `M ⊗ I → M → i_* i^* M`. -/
@[reducible]
def twistSequence : ShortComplex Y.Modules where
  X₁ := tensorObj M (idealModule i)
  X₂ := M
  X₃ := (pushforward i).obj ((pullback i).obj M)
  f := twistHom i M
  g := (pullbackPushforwardAdjunction i).unit.app M
  zero := twistHom_comp_unit i M

variable {i M}

/-- Near every point both `M` and the ideal sheaf have generators on one open, whose product
generates the twist. -/
theorem exists_isGenerator_twist (hM : M.IsInvertible) (hI : (idealModule i).IsInvertible)
    (x : Y) : ∃ (V : Y.Opens) (_ : x ∈ V) (e : Γ(M, V)) (a : Γ(idealModule i, V)),
      IsGenerator M e ∧ IsGenerator (idealModule i) a ∧
        IsGenerator (tensorObj M (idealModule i)) (tmul e a) := by
  obtain ⟨U, hxU, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨U', hxU', a, ha⟩ := hI.exists_isGenerator x
  refine ⟨U ⊓ U', ⟨hxU, hxU'⟩, _, _, he.res inf_le_left, ha.res inf_le_right, ?_⟩
  refine isGenerator_iff_isFrame.2 ?_
  exact ClassicalLanglands.CurveBridge.IsFrame.reindex ((isGenerator_iff_isFrame.1 (he.res inf_le_left)).tmul
    (isGenerator_iff_isFrame.1 (ha.res inf_le_right))) (finProdFinEquiv (m := 1) (n := 1)).symm

/-- Multiplication by the ideal sheaf is injective on sections. -/
theorem twistHom_app_injective (hM : M.IsInvertible) (hI : (idealModule i).IsInvertible)
    (U : Y.Opens) : Function.Injective ((twistHom i M).app U) := by
  refine (injective_iff_map_eq_zero ((twistHom i M).app U).hom).2 fun z hz => ?_
  refine eq_of_nhds_res_eq fun x hx => ?_
  obtain ⟨V, hxV, e, a, he, ha, hea⟩ := exists_isGenerator_twist hM hI x
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  obtain ⟨r, hr⟩ := (hea (U ⊓ V) inf_le_right).2
    ((tensorObj M (idealModule i)).res (inf_le_left : U ⊓ V ≤ U) z)
  dsimp only at hr
  rw [← hr, show (tensorObj M (idealModule i)).res (inf_le_left : U ⊓ V ≤ U) 0 = 0 from map_zero
    ((tensorObj M (idealModule i)).presheaf.map (homOfLE inf_le_left).op).hom]
  have h : (twistHom i M).app (U ⊓ V) (r • (tensorObj M (idealModule i)).res inf_le_right (tmul e a))
      = 0 := by
    rw [hr, ← res_app, show (twistHom i M).app U z = 0 from hz]
    exact map_zero (M.presheaf.map (homOfLE inf_le_left).op).hom
  rw [Hom.app_smul, ← res_app, twistHom_tmul, res_smul, smul_smul] at h
  have h0 : r • (idealModule i).res (inf_le_right : U ⊓ V ≤ V) a = 0 := by
    refine idealModuleι_app_injective i _ ?_
    refine (Hom.app_smul (idealModuleι i) r _).trans (Eq.trans ?_ (map_zero _).symm)
    refine (congrArg (fun c : Γ(Y, U ⊓ V) => r * c)
      (res_app (idealModuleι i) inf_le_right a).symm).trans ?_
    exact (he _ inf_le_right).1 (h.trans (zero_smul Γ(Y, U ⊓ V) _).symm)
  rw [show r = 0 from (ha _ inf_le_right).1 (h0.trans (zero_smul Γ(Y, U ⊓ V) _).symm), zero_smul]

/-- A section vanishing on `Z` is, near every point, a multiple of a function of the ideal
sheaf. -/
theorem exists_twistHom_app_eq (hM : M.IsInvertible) (hI : (idealModule i).IsInvertible)
    {U : Y.Opens} (s : Γ(M, U)) (hs : pullbackSec i M U s = 0) :
    ∃ z, (twistHom i M).app U z = s := by
  have := hM.isQuasicoherent
  choose V hxV e a he ha hea using exists_isGenerator_twist hM hI
  have key : ∀ x : U, ∃ z, (twistHom i M).app (U ⊓ V x.1) z =
      M.res (inf_le_left : U ⊓ V x.1 ≤ U) s := fun x => by
    obtain ⟨r, hr⟩ := (he x.1 (U ⊓ V x.1) inf_le_right).2
      (M.res (inf_le_left : U ⊓ V x.1 ≤ U) s)
    dsimp only at hr
    have hgen : IsGenerator ((pullback i).obj M)
        (pullbackSec i M _ (M.res (inf_le_right : U ⊓ V x.1 ≤ V x.1) (e x.1))) :=
      isGenerator_iff_isFrame.2
        (isFrame_pullbackSec i (isGenerator_iff_isFrame.1 ((he x.1).res inf_le_right)))
    have h0 : i.app _ r = 0 := by
      refine (hgen _ le_rfl).1 ?_
      simp only [res_self, zero_smul]
      rw [← pullbackSec_smul, hr]
      exact (res_pullbackSec i M inf_le_left s).symm.trans
        ((congrArg _ hs).trans (map_zero _))
    obtain ⟨y, hy⟩ := (mem_range_idealModuleι_app i r).2 h0
    refine ⟨tmul (M.res inf_le_right (e x.1)) y, ?_⟩
    rw [twistHom_tmul, ← hr]
    exact congrArg (fun c : Γ(Y, U ⊓ V x.1) => c • M.res inf_le_right (e x.1)) hy
  choose z hz using key
  obtain ⟨z₀, hz₀, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨(tensorObj M (idealModule i)).presheaf, (tensorObj M (idealModule i)).isSheaf⟩
    (fun x : U => U ⊓ V x.1) U (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxV x⟩) z (fun p q => by
      refine twistHom_app_injective hM hI _ ?_
      change (twistHom i M).app _ ((tensorObj M (idealModule i)).res _ _) =
        (twistHom i M).app _ ((tensorObj M (idealModule i)).res _ _)
      rw [← res_app, ← res_app, hz, hz, res_res, res_res])
  refine ⟨z₀, eq_of_nhds_res_eq fun x hx => ⟨U ⊓ V x, inf_le_left, ⟨hx, hxV x⟩, ?_⟩⟩
  rw [res_app, show (tensorObj M (idealModule i)).res _ z₀ = _ from hz₀ ⟨x, hx⟩]
  exact hz ⟨x, hx⟩

/-- Twisting a line bundle down along a closed immersion with invertible ideal sheaf gives a
short exact sequence. -/
theorem shortExact_twistSequence [IsClosedImmersion i] (hM : M.IsInvertible)
    (hI : (idealModule i).IsInvertible) : (twistSequence i M).ShortExact := by
  have := hM.isQuasicoherent
  refine SheafOfModules.shortExact_of_sections (twistSequence i M)
    (fun U => twistHom_app_injective hM hI U.unop)
    (fun U s hs => exists_twistHom_app_eq hM hI (U := U.unop) s hs) fun U s x hx => ?_
  obtain ⟨V, hxV, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨W, hW, hxW, hWUV⟩ := Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨hx, hxV⟩)
  refine ⟨W, hWUV.trans inf_le_left, hxW, ?_⟩
  have hgen : IsGenerator ((pullback i).obj M)
      (pullbackSec i M W (M.res (hWUV.trans inf_le_right) e)) :=
    isGenerator_iff_isFrame.2
      (isFrame_pullbackSec i (isGenerator_iff_isFrame.1 (he.res (hWUV.trans inf_le_right))))
  obtain ⟨c, hc⟩ := (hgen _ le_rfl).2
    (((pullback i).obj M).res (i.preimage_mono (hWUV.trans inf_le_left)) s)
  obtain ⟨r, rfl⟩ := i.app_surjective W hW c
  refine ⟨r • M.res (hWUV.trans inf_le_right) e, ?_⟩
  simp only [res_self] at hc
  exact (pullbackSec_smul i M W r _).trans hc

end AlgebraicGeometry.Scheme.Modules
