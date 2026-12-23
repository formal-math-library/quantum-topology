import Canon.ClassicalLanglands.VectorBundle.DualDet
import Canon.ClassicalLanglands.VectorBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# Tests of the dual and of the determinant

A functional on the structure sheaf is the multiplication by its value at `1`, so the structure
sheaf is its own dual; a module killed by a number that kills no function has dual zero; the global
sections of the dual are the maps to the structure sheaf, the dual is contravariant and a frame has
its dual frame; the determinant of a line is a line and its second exterior power is zero; the first
exterior power of a module is the module; the determinant of `O ⊕ O` is free on `e₁ ∧ e₂` and
transforms by the determinant of a matrix.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.DualDetSanity

open ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}}

local instance sectionsCommRing {Z : Scheme.{u}} (U : (Opens Z)ᵒᵖ) : CommRing (Z.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(Z, U.unop))

/-- A functional on the structure sheaf is given by its value at `1`, which is arbitrary. -/
theorem bijective_dual_unit_eval (U : X.Opens) :
    Function.Bijective fun φ : functionals (structureModule X) U =>
      φ.1 ⟨U, le_rfl⟩ (1 : Γ(X, U)) := by
  constructor
  · intro φ ψ h
    refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    have e : ∀ χ : functionals (structureModule X) U,
        χ.1 V m = (show Γ(X, V.1) from m) * resRing V.2 (χ.1 ⟨U, le_rfl⟩ (1 : Γ(X, U))) := fun χ => by
      have h1 : sectionRes (structureModule X) V.2 (1 : Γ(X, U)) =
          (1 : Γ(X, V.1)) := map_one (X.presheaf.map (homOfLE V.2).op).hom
      rw [χ.2 U V.1 le_rfl V.2 (1 : Γ(X, U)), h1]
      refine Eq.trans (congrArg (χ.1 V) ?_) ((χ.1 V).map_smul (show Γ(X, V.1) from m)
        (show Γ(structureModule X, V.1) from (1 : Γ(X, V.1))))
      exact (mul_one (show Γ(X, V.1) from m)).symm
    rw [e φ, e ψ, show φ.1 ⟨U, le_rfl⟩ (1 : Γ(X, U)) = ψ.1 ⟨U, le_rfl⟩ (1 : Γ(X, U)) from h]
  · intro r
    refine ⟨⟨fun V =>
      { toFun := fun m => resRing V.2 r * (show Γ(X, V.1) from m)
        map_add' := fun m m' => mul_add (resRing V.2 r) (show Γ(X, V.1) from m) (show Γ(X, V.1) from m')
        map_smul' := fun a m => mul_left_comm (resRing V.2 r) a (show Γ(X, V.1) from m) },
      fun V W hV h m => ?_⟩, ?_⟩
    · change resRing h (resRing hV r * (show Γ(X, V) from m)) = resRing _ r * _
      rw [map_mul, resRing_resRing]
      rfl
    · change resRing le_rfl r * 1 = r
      rw [mul_one]
      exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r

/-- Two functionals on the structure sheaf with the same value at `1` are equal. -/
theorem functional_eq_of_value_one :
    ∀ (X : Scheme.{0}) (φ ψ : functionals (SheafOfModules.unit X.ringCatSheaf) ⊤),
      φ.1 ⟨⊤, le_rfl⟩ (1 : Γ(X, ⊤)) = ψ.1 ⟨⊤, le_rfl⟩ (1 : Γ(X, ⊤)) → φ = ψ :=
  fun _ _ _ h => (bijective_dual_unit_eval ⊤).injective h

/-- The dual of the structure sheaf is the structure sheaf. -/
theorem dual_unit_iso : ∀ X : Scheme.{0},
    Nonempty (dual (SheafOfModules.unit X.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf) :=
  fun X =>
  let e : (dual (SheafOfModules.unit X.ringCatSheaf)).val ≅
      (SheafOfModules.unit X.ringCatSheaf).val :=
    _root_.PresheafOfModules.isoMk
      (fun U => (LinearEquiv.ofBijective (R := X.ringCatSheaf.obj.obj U)
        (M := (dual (SheafOfModules.unit X.ringCatSheaf)).val.obj U)
        (M₂ := (SheafOfModules.unit X.ringCatSheaf).val.obj U)
        { toFun := fun φ : functionals (structureModule X) U.unop =>
            φ.1 ⟨U.unop, le_rfl⟩ (1 : Γ(X, U.unop))
          map_add' := fun _ _ => rfl
          map_smul' := fun r _ => congrArg (· * _)
            (ConcreteCategory.congr_hom (X.presheaf.map_id U) r) }
        (bijective_dual_unit_eval U.unop)).toModuleIso)
      fun U V i => ModuleCat.hom_ext <| LinearMap.ext
        fun φ : functionals (structureModule X) U.unop =>
          (congrArg (φ.1 ⟨V.unop, i.unop.le⟩) (map_one (X.presheaf.map i).hom).symm).trans
            (φ.2 U.unop V.unop le_rfl i.unop.le (1 : Γ(X, U.unop))).symm
  ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso e⟩

/-- **A torsion module has dual zero**: if `c` kills the sections of `M` and no function, every
functional on `M` is zero. -/
theorem dual_eq_zero_of_killed :
    ∀ (X : Scheme.{0}) (M : X.Modules) (c : ℕ), (∀ (V : X.Opens) (x : Γ(M, V)), c • x = 0) →
      (∀ (V : X.Opens) (r : Γ(X, V)), c • r = 0 → r = 0) →
        ∀ (U : X.Opens) (s : Γ(dual M, U)), s = 0 := by
  intro X M c hM hc U (φ : functionals M U)
  refine Subtype.ext (funext fun V => LinearMap.ext fun m => hc _ _ ?_)
  rw [← map_nsmul, hM, map_zero]

/-- The free module of rank two has a dual of rank two and a determinant of rank one. -/
theorem exists_rank_two_dual_det (U : X.Opens) :
    ∃ (M : X.Modules) (d : Fin 2 → Γ(dual M, U)) (w : Γ(det M 2, U)),
      IsFrame (dual M) d ∧ IsFrame (det M 2) (fun _ : Fin 1 => w) :=
  let ⟨M, d, w, _, hd, hw, _⟩ := VectorBundleSanity.exists_rank_two U
  ⟨M, d, w, hd, hw⟩

/-- The determinant of a line is not zero. -/
theorem exists_det_one_ne_zero :
    ∃ s : Γ(det (SheafOfModules.unit (Spec (CommRingCat.of ℚ)).ringCatSheaf) 1, ⊤), s ≠ 0 :=
  ⟨_, VectorBundleSanity.frame_ne_zero (VectorBundleSanity.isFrame_det_one (X := VectorBundleSanity.specRat) ⊤)
    VectorBundleSanity.one_ne_zero_specRat⟩

/-- The second exterior power of a line is zero. -/
theorem det_two_line_eq_zero (U : X.Opens)
    (s : Γ(det (SheafOfModules.unit X.ringCatSheaf) 2, U)) : s = 0 :=
  VectorBundleSanity.det_line_two_eq_zero U s

/-- The structure sheaf has no alternating products of two functions. -/
theorem det_two_unit_eq_zero :
    ∀ (X : Scheme.{0}) (s : Γ(det (SheafOfModules.unit X.ringCatSheaf) 2, ⊤)), s = 0 :=
  fun _ s => det_two_line_eq_zero ⊤ s

/-- The global sections of the dual are the maps to the structure sheaf. -/
theorem dual_sections_equiv :
    ∀ (X : Scheme.{0}) (M : X.Modules),
      Nonempty (Γ(dual M, ⊤) ≃ (M ⟶ SheafOfModules.unit X.ringCatSheaf)) := fun X M =>
  ⟨{ toFun := fun φ : functionals M ⊤ =>
       ⟨{ app := fun V => ModuleCat.ofHom (X := M.val.obj V)
            (Y := (SheafOfModules.unit X.ringCatSheaf).val.obj V) (φ.1 ⟨V.unop, le_top⟩)
          naturality := fun {_ _} i => ModuleCat.hom_ext <| LinearMap.ext fun m =>
            (φ.2 _ _ le_top i.unop.le m).symm }⟩
     invFun := fun ψ => (⟨fun V =>
          { toFun := fun m => (show Γ(X, V.1) from ψ.app V.1 m)
            map_add' := fun m m' => map_add (ψ.app V.1).hom m m'
            map_smul' := fun r m => Hom.app_smul ψ r m },
        fun V W _ h m => (ConcreteCategory.congr_hom
          (ψ.mapPresheaf.naturality (homOfLE h).op) m).symm⟩ : functionals M ⊤)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The first exterior power of a module is the module. -/
theorem det_one_iso : ∀ (X : Scheme.{0}) (M : X.Modules), Nonempty (det M 1 ≅ M) := fun X M => by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 1 ≅ M.val :=
    _root_.PresheafOfModules.isoMk (fun U => ModuleCat.exteriorPower.iso₁ (M.val.obj U))
      fun U V i => ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m => by
          refine (congrArg (ModuleCat.exteriorPower.iso₁ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 1 i m)).trans
              ?_
          refine (ModuleCat.exteriorPower.iso₁_hom_apply _).trans ?_
          exact (congrArg (M.val.map i) (ModuleCat.exteriorPower.iso₁_hom_apply m)).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

/-- The exterior power of degree zero is the structure sheaf; so the zero module, of rank zero, has
the structure sheaf as its determinant. -/
theorem det_zero_iso : ∀ (X : Scheme.{0}) (M : X.Modules),
    Nonempty (det M 0 ≅ SheafOfModules.unit X.ringCatSheaf) := fun X M => by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 0 ≅
      (SheafOfModules.unit X.ringCatSheaf).val :=
    _root_.PresheafOfModules.isoMk (fun U => ModuleCat.exteriorPower.iso₀ (M.val.obj U))
      fun U V i => ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m => by
          refine (congrArg (ModuleCat.exteriorPower.iso₀ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 0 i m)).trans
              ?_
          refine (ModuleCat.exteriorPower.iso₀_hom_apply _).trans ?_
          refine Eq.trans ?_ (congrArg ((SheafOfModules.unit X.ringCatSheaf).val.map i)
            (ModuleCat.exteriorPower.iso₀_hom_apply m)).symm
          exact (map_one (X.presheaf.map i).hom).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit X.ringCatSheaf)⟩

/-- A frame has a dual frame, which takes the value one on its own member and zero elsewhere. -/
theorem exists_dual_frame {M : X.Modules} {U : X.Opens} {r : ℕ} {e : Fin r → Γ(M, U)}
    (he : IsFrame M e) :
    ∃ d : Fin r → functionals M U,
      IsFrame (dual M) (fun i => (show Γ(dual M, U) from d i)) ∧
        ∀ i j, (d i).1 ⟨U, le_rfl⟩ (e j) = if j = i then 1 else 0 :=
  ⟨he.dualFrame, he.isFrame_dualFrame, fun i j => by
    rw [← he.dualFrame_apply i j ⟨U, le_rfl⟩]
    exact congrArg _ (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) (e j)).symm⟩

/-- The dual is contravariant. -/
theorem dualMap_comp {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) :
    dualMap (φ ≫ ψ) = dualMap ψ ≫ dualMap φ :=
  rfl

/-- The free module of rank two. -/
abbrev freeTwo (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 2))

/-- The members of the standard frame of the free module of rank two. -/
abbrev freeGen (X : Scheme.{u}) (U : X.Opens) (i : Fin 2) :
    Γ(freeTwo X, U) :=
  Hom.app (SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up.{u} i) :
    structureModule X ⟶ _) U (1 : Γ(X, U))

theorem isFrame_freeGen (U : X.Opens) :
    IsFrame (freeTwo X)
      (freeGen X U) := by
  let M : X.Modules := freeTwo X
  let b (i : ULift.{u} (Fin 2)) : structureModule X ⟶ M :=
    SheafOfModules.ιFree (R := X.ringCatSheaf) i
  intro V h
  convert! (bijective_sum_app_of_isIso (𝟙 M) V).comp
    (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl Γ(X, V))).bijective using 1
  funext a
  refine Fintype.sum_equiv Equiv.ulift.symm _ _ fun i => ?_
  show a i • sectionRes M h ((b ⟨i⟩).app U _) = (b ⟨i⟩).app V (a i)
  have h1 : sectionRes M h ((b ⟨i⟩).app U (show Γ(structureModule X, U) from (1 : Γ(X, U)))) =
      (b ⟨i⟩).app V (show Γ(structureModule X, V) from (1 : Γ(X, V))) :=
    (ConcreteCategory.congr_hom ((b ⟨i⟩).mapPresheaf.naturality (homOfLE h).op) _).symm.trans
      (congrArg ((b ⟨i⟩).app V) (map_one (X.presheaf.map (homOfLE h).op).hom))
  exact (congrArg (fun z => a i • z) h1).trans ((Hom.app_smul (b ⟨i⟩) (a i) _).symm.trans
    (congrArg ((b ⟨i⟩).app V) (mul_one (a i))))

/-- **The determinant of `O ⊕ O` is free on `e₁ ∧ e₂`**. -/
theorem isFrame_det_free (U : X.Opens) :
    IsFrame (det (freeTwo X) 2)
      fun _ : Fin 1 => wedge (exteriorPower.ιMulti Γ(X, U) 2 (freeGen X U)) :=
  (isFrame_freeGen U).det

/-- **The transition law**: combinations of two sections with matrix `(a b; c d)` have the wedge
multiplied by `ad - bc`. -/
theorem wedge_combination {M : X.Modules} {U : X.Opens} (m n : Γ(M, U)) (a b c d : Γ(X, U)) :
    wedge (exteriorPower.ιMulti Γ(X, U) 2 ![a • m + b • n, c • m + d • n]) =
      (a * d - b * c) • wedge (exteriorPower.ιMulti Γ(X, U) 2 ![m, n]) := by
  rw [← LinearMap.map_smul]
  congr 1
  let f := exteriorPower.ιMulti Γ(X, U) 2 (M := Γ(M, U))
  have hl : ∀ (x : Γ(M, U)) (r s : Γ(X, U)),
      f ![r • m + s • n, x] = r • f ![m, x] + s • f ![n, x] := fun x r s => by
    rw [show ![r • m + s • n, x] = Matrix.vecCons (r • m + s • n) ![x] from rfl,
      f.map_vecCons_add, f.map_vecCons_smul, f.map_vecCons_smul]
  have hswap : ∀ x y : Γ(M, U), f ![y, x] = - f ![x, y] := fun x y => by
    refine (congrArg _ ?_).trans (f.map_swap ![x, y] (i := 0) (j := 1) (by decide))
    funext i; fin_cases i <;> rfl
  have hzero : ∀ x : Γ(M, U), f ![x, x] = 0 := fun x =>
    f.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  show f _ = _ • f ![m, n]
  rw [hl, hswap (c • m + d • n) m, hswap (c • m + d • n) n, hl, hl, hzero, hzero, hswap m n]
  module

/-- A map that multiplies the sections over `U` by `c` multiplies their `r`-fold wedges by `c ^ r`. -/
theorem detMap_wedge_of_smul {M : X.Modules} (φ : M ⟶ M) {U : X.Opens} (c : Γ(X, U))
    (hφ : ∀ m : Γ(M, U), φ.app U m = c • m) {r : ℕ} (m : Fin r → Γ(M, U)) :
    (detMap φ r).app U (wedge (exteriorPower.ιMulti Γ(X, U) r m)) =
      c ^ r • wedge (exteriorPower.ιMulti Γ(X, U) r m) := by
  have h := (_root_.PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).homEquiv_naturality_left
      (_root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) φ.val r) (𝟙 _)
  rw [Category.comp_id] at h
  refine (congrArg (fun ψ => ψ.app (op U) (exteriorPower.ιMulti Γ(X, U) r m)) h).trans ?_
  refine (congrArg wedge (ModuleCat.exteriorPower.map_mk (φ.val.app (op U)) m)).trans ?_
  show wedge (exteriorPower.ιMulti Γ(X, U) r fun j => φ.app U (m j)) =
    c ^ r • wedge (exteriorPower.ιMulti Γ(X, U) r m)
  rw [funext fun j => hφ (m j), ← LinearMap.map_smul]
  refine congrArg wedge ?_
  exact ((exteriorPower.ιMulti Γ(X, U) r (M := Γ(M, U))).toMultilinearMap.map_smul_univ
    (fun _ => c) m).trans (by simp)

/-- The determinant of a vector bundle of rank `r` is a line bundle. -/
theorem isLocallyFreeOfRank_one_det {M : X.Modules} {r : ℕ} (h : IsLocallyFreeOfRank r M) :
    IsLocallyFreeOfRank 1 (det M r) :=
  isLocallyFreeOfRank_of_frames fun x =>
    let ⟨U, hx, _, he⟩ := exists_frame_fin h x
    ⟨U, _, hx, he.det⟩

/-- The dual of a vector bundle of rank `r` is one of rank `r`. -/
theorem isLocallyFreeOfRank_dual {M : X.Modules} {r : ℕ} (h : IsLocallyFreeOfRank r M) :
    IsLocallyFreeOfRank r (dual M) :=
  isLocallyFreeOfRank_of_frames fun x =>
    let ⟨U, hx, _, he⟩ := exists_frame_fin h x
    ⟨U, _, hx, he.isFrame_dualFrame⟩

end AlgebraicGeometry.Scheme.Modules.DualDetSanity

end
