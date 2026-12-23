import Canon.AlgebraicGeometry.GIT.Stability
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

namespace Modules

private lemma pullbackIsoComp_pullbackCongr {W X Y : Scheme.{u}} (h : W ⟶ X) {f g : X ⟶ Y}
    (hfg : f = g) (M : Y.Modules) :
    pullbackIsoComp h ((pullbackCongr hfg).app M) =
      (pullbackCongr (congrArg (h ≫ ·) hfg)).app M := by
  subst hfg
  ext1
  simp [pullbackIsoComp, pullbackCongr]

private lemma pullbackCongr_app_trans {X Y : Scheme.{u}} {f g k : X ⟶ Y} (h₁ : f = g)
    (h₂ : g = k) (M : Y.Modules) :
    (pullbackCongr h₁).app M ≪≫ (pullbackCongr h₂).app M = (pullbackCongr (h₁.trans h₂)).app M := by
  subst h₁ h₂
  ext1
  simp [pullbackCongr]

private lemma pullbackIsoComp_cocycle_of_congr {W X Y : Scheme.{u}} (a b c : W ⟶ X)
    {σ τ : X ⟶ Y} (hστ : σ = τ) (h₁ : a ≫ σ = b ≫ σ) (h₂ : b ≫ τ = c ≫ σ) (h₃ : c ≫ τ = a ≫ τ)
    (M : Y.Modules) :
    pullbackIsoComp a ((pullbackCongr hστ).app M) =
      (pullbackCongr h₁).app M ≪≫ pullbackIsoComp b ((pullbackCongr hστ).app M) ≪≫
        (pullbackCongr h₂).app M ≪≫ pullbackIsoComp c ((pullbackCongr hστ).app M) ≪≫
        (pullbackCongr h₃).app M := by
  subst hστ
  simp only [pullbackIsoComp_pullbackCongr, pullbackCongr_app_trans]

/-- A section generating `L` everywhere (e.g. `1 ∈ Γ(𝒪_Z)`) is nowhere zero: `Z_{f ≠ 0} = Z`.
Catches `Z_{f ≠ 0}` read as the support of `f` (`f|_W ≠ 0`), which is empty for `L = 0`.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem nonvanishingLocus_eq_top_of_generates (L : Z.Modules) (f : Γ(L, ⊤))
    (h : ∀ W : Z.Opens, ∀ s : Γ(L, W), ∃ a : Γ(Z, W),
      s = a • L.presheaf.map (homOfLE le_top).op f) : nonvanishingLocus L f = ⊤ :=
  top_unique (le_sSup fun W _ s => h W s)

/-- Degenerate: the zero section vanishes wherever `L` has nonzero local sections: a point of
`Z_{0 ≠ 0}` has a neighbourhood on which every section of `L` is zero. Catches a locus
containing points where `f` vanishes (its complement, or all of `Z`).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem exists_eq_zero_of_mem_nonvanishingLocus_zero (L : Z.Modules) {x : Z}
    (hx : x ∈ nonvanishingLocus L 0) : ∃ V : Z.Opens, x ∈ V ∧ ∀ s : Γ(L, V), s = 0 := by
  rw [nonvanishingLocus, TopologicalSpace.Opens.mem_sSup] at hx
  obtain ⟨V, hV, hxV⟩ := hx
  refine ⟨V, hxV, fun s => ?_⟩
  obtain ⟨a, ha⟩ := hV V le_rfl s
  rw [ha]
  simp

end Modules

end AlgebraicGeometry.Scheme

section UnitTwist

set_option backward.isDefEq.respectTransparency.types false

open TopologicalSpace

namespace AlgebraicGeometry.GITStability

open Scheme.Modules

variable {X Y Z : Scheme.{u}}

instance finalOpensMap (f : X ⟶ Y) : (Opens.map f.base).Final :=
  Functor.final_of_exists_of_isFiltered _ (fun _ => ⟨⊤, ⟨homOfLE le_top⟩⟩)
    (fun {_ _} _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- `ε_f : f^* 𝒪_Y ⟶ 𝒪_X`, adjoint to `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X`. -/
noncomputable def pullbackUnit (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

instance (f : X ⟶ Y) : IsIso (pullbackUnit f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) _

theorem homEquiv_pullbackUnit (f : X ⟶ Y) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackUnit f) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

theorem pullbackComp_hom_pullbackUnit (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackComp f g).hom.app _ ≫ pullbackUnit (f ≫ g) =
      (Scheme.Modules.pullback f).map (pullbackUnit g) ≫ pullbackUnit f := by
  rw [← cancel_epi ((pullbackComp f g).inv.app _), ← Category.assoc, Iso.inv_hom_id_app,
    Category.id_comp]
  apply ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv, conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (pushforwardComp f g).hom.naturality]
  have h := ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)).homEquiv_unit _ _
      ((Scheme.Modules.pullback f).map (pullbackUnit g) ≫ pullbackUnit f)
  rw [Adjunction.comp_homEquiv] at h
  dsimp only [Equiv.trans_apply] at h
  rw [← Category.assoc]
  erw [← h]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit]
  rfl

theorem unit_hom_ext
    {φ ψ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf}
    (h : ∀ (U : (X.Opens)ᵒᵖ) (x : X.ringCatSheaf.obj.obj U),
      (φ.val.app U).hom x = (ψ.val.app U).hom x) : φ = ψ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext (h U)))

/-- The restriction `r|_U` of a global section. -/
noncomputable abbrev restrictTop (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) : X.ringCatSheaf.obj.obj U :=
  X.ringCatSheaf.obj.map (homOfLE le_top).op (r : X.ringCatSheaf.obj.obj (Opposite.op ⊤))

/-- Multiplication by a global section `r` on `𝒪_X`. -/
noncomputable def mulSection (r : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf where
  val :=
    { app U := ModuleCat.ofHom
        (Y := ModuleCat.of (X.ringCatSheaf.obj.obj U) (X.ringCatSheaf.obj.obj U))
        { toFun x := x * restrictTop r U
          map_add' x y := add_mul x y _
          map_smul' a x := mul_assoc a x _ }
      naturality {U V} i := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : X.ringCatSheaf.obj.obj U) => ?_)
        change X.ringCatSheaf.obj.map i x * restrictTop r V =
          X.ringCatSheaf.obj.map i (x * restrictTop r U)
        rw [map_mul, restrictTop, restrictTop, ← RingCat.comp_apply, ← Functor.map_comp]
        rfl }

theorem mulSection_app (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) (x : X.ringCatSheaf.obj.obj U) :
    ((mulSection r).val.app U).hom x = x * restrictTop r U :=
  rfl

theorem mulSection_mul (r s : Γ(X, ⊤)) :
    mulSection (r * s) = mulSection r ≫ mulSection s := by
  refine unit_hom_ext fun U x => ?_
  change x * restrictTop (r * s) U = x * restrictTop r U * restrictTop s U
  rw [mul_assoc]
  exact congrArg (x * ·) ((X.ringCatSheaf.obj.map (homOfLE le_top).op).hom.map_mul r s)

theorem mulSection_one : mulSection (1 : Γ(X, ⊤)) = 𝟙 _ := by
  refine unit_hom_ext fun U x => ?_
  change x * restrictTop 1 U = x
  rw [restrictTop]
  exact (congrArg (x * ·) ((X.ringCatSheaf.obj.map (homOfLE le_top).op).hom.map_one)).trans
    (mul_one x)

theorem mulSection_injective {r s : Γ(X, ⊤)} (h : mulSection r = mulSection s) : r = s := by
  have := congrArg (fun φ => ((φ : SheafOfModules.Hom _ _).val.app (Opposite.op ⊤)).hom
    (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤))) h
  simp only [mulSection_app, one_mul, restrictTop, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id] at this
  exact this

theorem pullback_map_mulSection (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (mulSection r) ≫ pullbackUnit f =
      pullbackUnit f ≫ mulSection (f.appTop r) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun (x : Y.ringCatSheaf.obj.obj U) => ?_))
  refine ((f.app U.unop).hom.map_mul x (restrictTop r U)).trans
    (congrArg (HMul.hMul ((f.app U.unop).hom x)) ?_)
  exact (CommRingCat.comp_apply _ _ r).symm.trans ((congrArg (fun g => g.hom r)
    (Scheme.Hom.naturality f (homOfLE (le_top : U.unop ≤ ⊤)).op)).trans
      (CommRingCat.comp_apply _ _ r))

/-- Multiplication by a global unit, as an automorphism of `𝒪_X`. -/
noncomputable def mulUnitIso (u : Γ(X, ⊤)ˣ) :
    SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf where
  hom := mulSection u
  inv := mulSection ↑u⁻¹
  hom_inv_id := by rw [← mulSection_mul, Units.mul_inv, mulSection_one]
  inv_hom_id := by rw [← mulSection_mul, Units.inv_mul, mulSection_one]

/-- The pullback `h^* u` of a global unit. -/
noncomputable abbrev pullUnit (h : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) : Γ(X, ⊤)ˣ :=
  Units.map (h.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤)) u

theorem pullUnit_pullUnit (h : X ⟶ Y) (k : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    pullUnit h (pullUnit k u) = pullUnit (h ≫ k) u := by
  ext
  simp only [pullUnit, Units.coe_map, MonoidHom.coe_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

/-- `f^* 𝒪 ≅ 𝒪 ≅ g^* 𝒪`, twisted by multiplication by the unit `u`. -/
noncomputable def unitTwist (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      (Scheme.Modules.pullback g).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  asIso (pullbackUnit f) ≪≫ mulUnitIso u ≪≫ (asIso (pullbackUnit g)).symm

theorem pullbackIsoComp_unitTwist (h : Z ⟶ X) (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) :
    pullbackIsoComp h (unitTwist f g u) = unitTwist (h ≫ f) (h ≫ g) (pullUnit h u) := by
  apply Iso.ext
  have hf := pullbackComp_hom_pullbackUnit h f
  have hg := pullbackComp_hom_pullbackUnit h g
  have hm := pullback_map_mulSection h (u : Γ(X, ⊤))
  rw [← cancel_mono (pullbackUnit (h ≫ g))]
  simp only [pullbackIsoComp, unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, asIso_hom, asIso_inv, Category.assoc, Functor.map_comp,
    IsIso.inv_hom_id, Category.comp_id, Functor.map_inv]
  have hf' : ((pullbackComp h f).app _).hom ≫ pullbackUnit (h ≫ f) =
      (Scheme.Modules.pullback h).map (pullbackUnit f) ≫ pullbackUnit h := hf
  have hg' : ((pullbackComp h g).app _).hom ≫ pullbackUnit (h ≫ g) =
      (Scheme.Modules.pullback h).map (pullbackUnit g) ≫ pullbackUnit h := hg
  rw [hg', IsIso.inv_hom_id_assoc, hm, ← reassoc_of% hf', Iso.inv_hom_id_assoc]
  rfl

theorem pullbackCongr_unit {f g : X ⟶ Y} (e : f = g) :
    (pullbackCongr e).app (SheafOfModules.unit Y.ringCatSheaf) = unitTwist f g 1 := by
  subst e
  apply Iso.ext
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, mulUnitIso,
    Units.val_one, mulSection_one]
  erw [Category.id_comp, IsIso.hom_inv_id]
  rfl

theorem unitTwist_trans (f g k : X ⟶ Y) (u v : Γ(X, ⊤)ˣ) :
    unitTwist f g u ≪≫ unitTwist g k v = unitTwist f k (u * v) := by
  apply Iso.ext
  simp only [unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id_assoc, Units.val_mul, mulSection_mul]
  rfl

theorem unitTwist_inj (f g : X ⟶ Y) {u v : Γ(X, ⊤)ˣ} :
    unitTwist f g u = unitTwist f g v ↔ u = v := by
  refine ⟨fun h => Units.ext (mulSection_injective ?_), fun h => h ▸ rfl⟩
  have h' := congrArg Iso.hom h
  simp only [unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    cancel_epi, cancel_mono] at h'
  exact h'

/-- The pulled-back local section `g^* s|_W`, for `W ≤ g⁻¹U`. -/
noncomputable abbrev pullSec (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (W : X.Opens)
    (h : W ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) : Γ((Scheme.Modules.pullback g).obj M, W) :=
  ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE h).op
    (((pullbackPushforwardAdjunction g).unit.app M).app U s)

/-- On pulled-back sections `ε_g` is `g^♯`: `ε_g(g^* s|_W) = (g^♯ s)|_W`. -/
theorem pullbackUnit_app_pullSec (g : X ⟶ Y) {U : Y.Opens} (W : X.Opens) (h : W ≤ g ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    (pullbackUnit g).app W (pullSec (M := SheafOfModules.unit Y.ringCatSheaf) g W h s) =
      X.presheaf.map (homOfLE h).op (g.app U s) := by
  have e := congrArg (fun φ => (SheafOfModules.Hom.val φ).app (Opposite.op U))
    (homEquiv_pullbackUnit g)
  have e' := congrArg (fun φ => φ.hom s) e
  simp only [Adjunction.homEquiv_unit] at e'
  have hn := (pullbackUnit g).val.naturality (homOfLE h).op
  have hn' := congrArg (fun φ => φ.hom
    (((pullbackPushforwardAdjunction g).unit.app _).app U s)) hn
  exact hn'.trans (congrArg (X.presheaf.map (homOfLE h).op) e')

end AlgebraicGeometry.GITStability

end UnitTwist

section UnitTwistMul

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.GITStability

open Scheme.Modules

variable {X Y : Scheme.{u}}

theorem unitTwist_hom_comp_pullbackUnit (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) :
    (unitTwist f g u).hom ≫ pullbackUnit g = pullbackUnit f ≫ mulSection u := by
  simp only [unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem pullbackUnit_app_unitTwist (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) (W : X.Opens)
    (x : Γ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf), W)) :
    (pullbackUnit g).app W ((unitTwist f g u).hom.app W x) =
      (show Γ(X, W) from (pullbackUnit f).app W x) * X.presheaf.map (homOfLE le_top).op u :=
  congrArg (fun φ => φ.app W x) (unitTwist_hom_comp_pullbackUnit f g u)

theorem pullbackUnit_app_injective (g : X ⟶ Y) (W : X.Opens) :
    Function.Injective ((pullbackUnit g).app W) := by
  intro x y h
  have key : ∀ z, (inv (pullbackUnit g)).app W ((pullbackUnit g).app W z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, IsIso.hom_inv_id, Hom.id_app]
    rfl
  rw [← key x, ← key y, h]

/-- The twisted linearizations are multiplicative on pulled-back sections of `𝒪`, over any open
`W` lying over `U` along `f` and over `V` along `g`. -/
theorem unitTwist_mul (f g : X ⟶ Y) (ua ub : Γ(X, ⊤)ˣ) {U V : Y.Opens} (W : X.Opens)
    (hU : W ≤ f ⁻¹ᵁ U) (hV : W ≤ g ⁻¹ᵁ V) (s t : Γ(Y, U)) (s' t' : Γ(Y, V)) (c d : Γ(X, W))
    (hs : (unitTwist f g ua).hom.app W
        (pullSec (M := SheafOfModules.unit Y.ringCatSheaf) f W hU s) =
      c • pullSec (M := SheafOfModules.unit Y.ringCatSheaf) g W hV s')
    (ht : (unitTwist f g ub).hom.app W
        (pullSec (M := SheafOfModules.unit Y.ringCatSheaf) f W hU t) =
      d • pullSec (M := SheafOfModules.unit Y.ringCatSheaf) g W hV t') :
    (unitTwist f g (ua * ub)).hom.app W
        (pullSec (M := SheafOfModules.unit Y.ringCatSheaf) f W hU (s * t)) =
      (c * d) • pullSec (M := SheafOfModules.unit Y.ringCatSheaf) g W hV (s' * t') := by
  apply pullbackUnit_app_injective g
  have hs' := congrArg ((pullbackUnit g).app _) hs
  have ht' := congrArg ((pullbackUnit g).app _) ht
  rw [pullbackUnit_app_unitTwist, pullbackUnit_app_pullSec, Hom.app_smul,
    pullbackUnit_app_pullSec] at hs' ht' ⊢
  change _ * _ = c * _ at hs'
  change _ * _ = d * _ at ht'
  change _ * _ = c * d * _
  simp only [map_mul, Units.val_mul] at hs' ht' ⊢
  linear_combination congrArg₂ (· * ·) hs' ht'

end AlgebraicGeometry.GITStability

end UnitTwistMul

section UnitLinearization

namespace AlgebraicGeometry.GITStability

open Scheme.Modules MonObj

theorem pullUnit_mul {X Y : Scheme.{u}} (h : X ⟶ Y) (v w : Γ(Y, ⊤)ˣ) :
    pullUnit h (v * w) = pullUnit h v * pullUnit h w :=
  map_mul (Units.map (h.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤))) v w

theorem pullUnit_inv {X Y : Scheme.{u}} (h : X ⟶ Y) (v : Γ(Y, ⊤)ˣ) :
    pullUnit h v⁻¹ = (pullUnit h v)⁻¹ :=
  map_inv (Units.map (h.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤))) v

theorem pullUnit_pow {X Y : Scheme.{u}} (h : X ⟶ Y) (v : Γ(Y, ⊤)ˣ) (n : ℕ) :
    pullUnit h (v ^ n) = pullUnit h v ^ n :=
  map_pow (Units.map (h.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤))) v n

variable {S : Scheme.{u}} (G Z : Over S) [GrpObj G] [ModObj G Z]

/-- `𝒪_Z` with all its powers `𝒪_Z`, the pairing the multiplication of `𝒪_Z`, and
`φ_n : σ^* 𝒪 ≅ 𝒪 ≅ pr₂^* 𝒪` multiplication by `u^n`, for a unit `u` of `G ×_S Z` satisfying the
character laws `(e × id)^* u = 1`, `(m × id)^* u = (id × σ)^* u · pr₂₃^* u`. -/
noncomputable def unitLinearization (u : Γ((G ⊗ Z).left, ⊤)ˣ)
    (hu : pullUnit ((λ_ Z).inv ≫ η[G] ▷ Z).left u = 1)
    (hc : pullUnit ((α_ G G Z).inv ≫ μ[G] ▷ Z).left u =
      pullUnit (G ◁ γ[G, Z]).left u * pullUnit (snd G (G ⊗ Z)).left u) :
    Linearization G Z where
  power _ := SheafOfModules.unit Z.left.ringCatSheaf
  locallyTrivial _ _ := ⟨⊤, True.intro, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  mul _ _ U := LinearMap.mul Γ(Z.left, U) Γ(Z.left, U)
  mul_map _ _ _ _ i s t := map_mul (Z.left.presheaf.map i.op).hom (@id Γ(Z.left, _) s) t
  mul_generates _ _ U s t hs ht W hW r := by
    obtain ⟨c₁, h₁⟩ := hs W hW r
    obtain ⟨c₂, h₂⟩ := ht W hW c₁
    refine ⟨c₂, ?_⟩
    change (@id Γ(Z.left, W) r) = c₂ * Z.left.presheaf.map (homOfLE hW).op
      ((@id Γ(Z.left, U) s) * (@id Γ(Z.left, U) t))
    change (@id Γ(Z.left, W) r) = c₁ * _ at h₁
    change c₁ = c₂ * _ at h₂
    rw [h₁, h₂, map_mul]
    change c₂ * Z.left.presheaf.map (homOfLE hW).op (@id Γ(Z.left, U) t) *
      Z.left.presheaf.map (homOfLE hW).op (@id Γ(Z.left, U) s) = _
    ring
  one := (1 : Γ(Z.left, ⊤))
  one_generates W r := ⟨r, by
    change (@id Γ(Z.left, W) r) =
      (@id Γ(Z.left, W) r) * Z.left.presheaf.map (homOfLE le_top).op 1
    rw [map_one]
    exact (_root_.mul_one _).symm⟩
  mul_one _ U t := by
    change (@id Γ(Z.left, U) t) * Z.left.presheaf.map (homOfLE le_top).op 1 = t
    rw [map_one]
    exact _root_.mul_one (@id Γ(Z.left, U) t)
  iso n := unitTwist _ _ (u ^ n)
  iso_unit n := by
    rw [pullbackIsoComp_unitTwist, pullbackCongr_unit, unitTwist_inj, pullUnit_pow, hu, one_pow]
  iso_cocycle n := by
    rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
      pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
      unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one, unitTwist_inj, pullUnit_pow, pullUnit_pow, pullUnit_pow, hc, mul_pow]
  iso_mul a b _ h _ _ W hU hV s t s' t' c d hs ht := by
    rw [pullbackIsoComp_unitTwist] at hs ht ⊢
    rw [pow_add, pullUnit_mul]
    exact unitTwist_mul _ _ _ _ W hU hV s t s' t' c d hs ht

/-- Sensitive to both laws: `𝒪_Z` with `φ_1 : σ^* 𝒪_Z ≅ 𝒪 ≅ pr₂^* 𝒪_Z` multiplication by a unit
`u` of `G ×_S Z` is part of a `Linearization` iff `u` is a character: `(e × id)^* u = 1` and
`(m × id)^* u = (id × σ)^* u · pr₂₃^* u`. Catches the cocycle law dropped or misordered.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem exists_linearization_unitTwist_iff (u : Γ((G ⊗ Z).left, ⊤)ˣ) :
    (∃ L : Linearization G Z, ∃ _ : L.power 1 = SheafOfModules.unit Z.left.ringCatSheaf,
      HEq (L.iso 1) (unitTwist (γ[G, Z] : G ⊗ Z ⟶ Z).left (snd G Z).left u)) ↔
    pullUnit ((λ_ Z).inv ≫ η[G] ▷ Z).left u = 1 ∧
      pullUnit ((α_ G G Z).inv ≫ μ[G] ▷ Z).left u =
        pullUnit (G ◁ γ[G, Z]).left u * pullUnit (snd G (G ⊗ Z)).left u := by
  constructor
  · rintro ⟨L, hL, hiso⟩
    have hu1 := L.iso_unit 1
    have hc1 := L.iso_cocycle 1
    revert hiso hu1 hc1
    generalize L.iso 1 = φ
    revert φ
    rw [hL]
    intro φ hiso hu1 hc1
    obtain rfl := eq_of_heq hiso
    rw [pullbackIsoComp_unitTwist, pullbackCongr_unit] at hu1
    rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
      pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
      unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one] at hc1
    exact ⟨(unitTwist_inj _ _).1 hu1, (unitTwist_inj _ _).1 hc1⟩
  · rintro ⟨hu, hc⟩
    exact ⟨unitLinearization G Z u hu hc, rfl, heq_of_eq (by
      simp only [unitLinearization, pow_one])⟩

/-- The coboundary `u(g, z) = f(g · z) / f(z)` of a unit `f` of `Z`. -/
noncomputable def coboundary (f : Γ(Z.left, ⊤)ˣ) : Γ((G ⊗ Z).left, ⊤)ˣ :=
  pullUnit (γ[G, Z] : G ⊗ Z ⟶ Z).left f * (pullUnit (snd G Z).left f)⁻¹

theorem coboundary_unit (f : Γ(Z.left, ⊤)ˣ) :
    pullUnit ((λ_ Z).inv ≫ η[G] ▷ Z).left (coboundary G Z f) = 1 := by
  rw [coboundary, pullUnit_mul, pullUnit_inv, pullUnit_pullUnit, pullUnit_pullUnit,
    unitSection_smul_left, mul_inv_cancel]

theorem coboundary_cocycle (f : Γ(Z.left, ⊤)ˣ) :
    pullUnit ((α_ G G Z).inv ≫ μ[G] ▷ Z).left (coboundary G Z f) =
      pullUnit (G ◁ γ[G, Z]).left (coboundary G Z f) *
        pullUnit (snd G (G ⊗ Z)).left (coboundary G Z f) := by
  simp only [coboundary, pullUnit_mul, pullUnit_inv, pullUnit_pullUnit]
  rw [mul_smul_left, whiskerLeft_smul_snd_left, snd_snd_left]
  group

/-- `𝒪_Z` linearized by the coboundary of a unit `f` of `Z`: `φ_n(σ^* 1) = (f(g·z)/f(z))^n`. -/
noncomputable def coboundaryLinearization (f : Γ(Z.left, ⊤)ˣ) : Linearization G Z :=
  unitLinearization G Z (coboundary G Z f) (coboundary_unit G Z f) (coboundary_cocycle G Z f)

end AlgebraicGeometry.GITStability

end UnitLinearization

namespace AlgebraicGeometry.Linearization

open MonObj

variable {S : Scheme.{u}} {G Z : Over S} [GrpObj G] [ModObj G Z] (L : Linearization G Z)

/-- Non-instance: if no nonzero section of any `L^{⊗n}` is fixed by the linearization (e.g.
`𝔾_m` acting on `𝔸¹` through a nontrivial character) and `L` has nonzero sections near `z`,
then `z` is not semistable. Catches invariance of `f` dropped, and `f(z) ≠ 0` dropped.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem not_isSemistablePoint_of_no_invariants (z : 𝟙_ (Over S) ⟶ Z) (p : (𝟙_ (Over S)).left)
    (h0 : ∀ (n : ℕ) (f : Γ(L.power n, ⊤)),
      (L.iso n).hom.app ⊤ (Scheme.Modules.pullbackSection (γ[G, Z] : G ⊗ Z ⟶ Z).left f) =
        Scheme.Modules.pullbackSection (snd G Z).left f → f = 0)
    (hL : ∀ (n : ℕ) (V : Z.left.Opens), z.left p ∈ V → ∃ s : Γ(L.power n, V), s ≠ 0) :
    ¬ L.IsSemistablePoint z := by
  intro hs
  have hx := hs (Set.mem_range_self p)
  simp only [semistableLocus, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨n, f, ⟨-, hf, -⟩, hz⟩ := hx
  obtain rfl := h0 n f hf
  obtain ⟨V, hxV, hV⟩ := Scheme.Modules.exists_eq_zero_of_mem_nonvanishingLocus_zero _ hz
  obtain ⟨s, hs⟩ := hL n V hxV
  exact hs (hV s)

/-- Non-instance: a point whose stabilizer over its residue field is infinite (e.g. a fixed point
of `𝔾_m`) is not properly stable. Catches the finite-stabilizer condition dropped.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem not_isProperlyStablePoint_of_not_isFinite (z : 𝟙_ (Over S) ⟶ Z)
    (p : (𝟙_ (Over S)).left)
    (h : ¬ IsFinite (pullback.snd (GIT.orbitGraph G
      (Over.homMk (Z.left.fromSpecResidueField (z.left p)) :
        Over.mk (Z.left.fromSpecResidueField (z.left p) ≫ Z.hom) ⟶ Z)).left
      (lift (Over.homMk (Z.left.fromSpecResidueField (z.left p)) :
        Over.mk (Z.left.fromSpecResidueField (z.left p) ≫ Z.hom) ⟶ Z) (𝟙 _)).left)) :
    ¬ L.IsProperlyStablePoint z :=
  fun hs => h (hs (Set.mem_range_self p)).2

/-- A properly stable point is semistable (`Z^s ⊂ Z^ss`). Catches a properly stable point
whose section `f` need not satisfy the semistability conditions (`n ≥ 1`, `Z_f` affine).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem IsProperlyStablePoint.isSemistablePoint {z : 𝟙_ (Over S) ⟶ Z}
    (h : L.IsProperlyStablePoint z) : L.IsSemistablePoint z := by
  intro x hx
  obtain ⟨⟨n, f, hn, hf, hxf, ha, -⟩, -⟩ := h hx
  simp only [semistableLocus, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
  exact ⟨n, f, ⟨hn, hf, ha⟩, hxf⟩

end AlgebraicGeometry.Linearization

namespace AlgebraicGeometry

open MonObj

variable {S : Scheme.{u}}

/-- The trivial action `γ = pr₂ : G ×_S Z ⟶ Z` of a monoid object `G` on `Z` over `S`. -/
noncomputable abbrev stabilityTrivialModObj (G Z : Over S) [MonObj G] : ModObj G Z where
  smul := snd G Z

section Trivial

attribute [local instance] stabilityTrivialModObj

variable (G Z : Over S)

/-- Under the trivial action the orbit map of `z` is constant, `g ↦ z`. Catches an orbit map
that is not `g ↦ g · z` (e.g. `z ↦ g · z` with the roles of `G` and `z` swapped).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem GIT.orbitMap_trivial [MonObj G] (z : 𝟙_ (Over S) ⟶ Z) : GIT.orbitMap G z = toUnit G ≫ z :=
  lift_snd _ _

/-- Under the trivial action the stabilizer `G ×_Z S` of an `S`-point is `G` itself. -/
noncomputable def stabilizerIsoOfTrivial [MonObj G] (z : 𝟙_ (Over S) ⟶ Z) :
    Arrow.mk (pullback.snd (GIT.orbitMap G z).left z.left) ≅ Arrow.mk G.hom := by
  have hG : (toUnit G).left = G.hom := by simp
  have h : IsPullback (𝟙 G.left) G.hom (GIT.orbitMap G z).left z.left := by
    have hz : z.left ≫ Z.hom = 𝟙 _ := by simp
    have : Mono z.left := mono_of_mono_fac hz
    have hm : IsPullback (𝟙 _) (𝟙 _) z.left z.left := IsPullback.of_isLimit
      (PullbackCone.IsLimit.mk rfl (fun s => s.fst) (fun _ => Category.comp_id _)
        (fun s => by simpa using (cancel_mono z.left).mp s.condition)
        (fun _ _ h _ => by simpa using h))
    rw [GIT.orbitMap_trivial, Over.comp_left, hG]
    simpa using (IsPullback.of_id_fst (f := G.hom)).paste_vert hm
  exact Arrow.isoMk h.isoPullback.symm (Iso.refl _) (by simp)

/-- Under the trivial action the stabilizer of an `S`-point is finite over `S` iff `G` is.
Catches a stabilizer that is not the pullback of the orbit map along `z` (e.g. the orbit
`pullback.fst`, or `G ×_S Z` itself).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem isFinite_stabilizer_iff_of_trivial [MonObj G] (z : 𝟙_ (Over S) ⟶ Z) :
    IsFinite (pullback.snd (GIT.orbitMap G z).left z.left) ↔ IsFinite G.hom :=
  haveI : MorphismProperty.RespectsIso @IsFinite.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  MorphismProperty.arrow_mk_iso_iff @IsFinite.{u} (stabilizerIsoOfTrivial G Z z)

/-- The trivially linearized structure sheaf: `L^{⊗n} = 𝒪_Z` with the multiplication of `𝒪_Z` as
pairing, `σ^* 𝒪_Z = pr₂^* 𝒪_Z`. -/
noncomputable def Linearization.trivial [GrpObj G] : Linearization G Z where
  power _ := SheafOfModules.unit Z.left.ringCatSheaf
  locallyTrivial _ _ := ⟨⊤, True.intro, ⟨Scheme.Modules.restrictUnitIso _⟩⟩
  mul := (GITStability.coboundaryLinearization G Z 1).mul
  mul_map := (GITStability.coboundaryLinearization G Z 1).mul_map
  mul_generates := (GITStability.coboundaryLinearization G Z 1).mul_generates
  one := (GITStability.coboundaryLinearization G Z 1).one
  one_generates := (GITStability.coboundaryLinearization G Z 1).one_generates
  mul_one := (GITStability.coboundaryLinearization G Z 1).mul_one
  iso _ := (Scheme.Modules.pullbackCongr rfl).app _
  iso_unit _ := Scheme.Modules.pullbackIsoComp_pullbackCongr _ _ _
  iso_cocycle _ := Scheme.Modules.pullbackIsoComp_cocycle_of_congr _ _ _ rfl _ _ _ _
  iso_mul _ _ _ h _ _ W hU hV s t s' t' c d hs ht := by
    have e := GITStability.pullbackCongr_unit (X := (G ⊗ Z).left)
      (f := (γ[G, Z] : G ⊗ Z ⟶ Z).left) (g := (snd G Z).left) rfl
    rw [e, GITStability.pullbackIsoComp_unitTwist] at hs ht ⊢
    have h := GITStability.unitTwist_mul _ _ _ _ W hU hV s t s' t' c d hs ht
    rwa [← GITStability.pullUnit_mul, _root_.mul_one] at h

variable {G Z}

/-- Under the trivial action and linearization every section of every `L^{⊗n}` is invariant.
Catches invariance read as vanishing (`σ^* f = 0`) or as `σ^* f` compared with `f` itself.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem Linearization.trivial_isInvariant [GrpObj G] {n : ℕ}
    (f : Γ((Linearization.trivial G Z).power n, ⊤)) :
    (Linearization.trivial G Z).IsInvariant f :=
  rfl

private lemma Linearization.nonvanishingLocus_trivial_one [GrpObj G] :
    Scheme.Modules.nonvanishingLocus ((Linearization.trivial G Z).power 1)
      (1 : Γ(Z.left, ⊤)) = ⊤ :=
  Scheme.Modules.nonvanishingLocus_eq_top_of_generates _ _ fun W (s : Γ(Z.left, W)) =>
    ⟨s, by
      refine (_root_.mul_one (M := Γ(Z.left, W)) s).symm.trans ?_
      exact congrArg (s * ·)
        (map_one (Z.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom).symm⟩

/-- Positive instance: for the trivial action on an affine `Z` with `L = 𝒪_Z` trivially
linearized, every `S`-point is semistable (`f = 1`, `Z_{f ≠ 0} = Z`). Catches a definition
admitting no semistable point (e.g. `Z_{f ≠ 0}` read as the zero locus of `f`).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem Linearization.trivial_isSemistablePoint [GrpObj G] [IsAffine Z.left]
    (z : 𝟙_ (Over S) ⟶ Z) : (Linearization.trivial G Z).IsSemistablePoint z := by
  intro x _
  simp only [Linearization.semistableLocus, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
  refine ⟨1, (1 : Γ(Z.left, ⊤)), ⟨one_pos, trivial_isInvariant _, ?_⟩, ?_⟩
  · rw [nonvanishingLocus_trivial_one]; exact isAffineOpen_top Z.left
  · rw [nonvanishingLocus_trivial_one]; trivial

/-- Under the trivial action the orbit map of a `T`-point `z` is `(g, t) ↦ (z(t), t)`. Catches an
orbit map that is not `(g, t) ↦ (g · z(t), t)`, e.g. one forgetting the `T`-coordinate.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem GITStability.orbitGraph_trivial [MonObj G] {T : Over S} (z : T ⟶ Z) :
    GIT.orbitGraph G z = lift (snd G T ≫ z) (snd G T) := by
  exact congrArg (lift · (snd G T)) (whiskerLeft_snd G z)

/-- Under the trivial action a properly stable point `x` has finite stabilizer `G ×_S κ(x)` over
`κ(x)` (the fibre of `(g, t) ↦ (x(t), t)` over the graph of `x`), whatever the linearization.
Catches the finite-stabilizer condition dropped, or placed on the orbit instead of the stabilizer.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem Linearization.isFinite_of_isProperlyStablePoint_trivial [GrpObj G]
    (L : Linearization G Z) {z : 𝟙_ (Over S) ⟶ Z} (p : (𝟙_ (Over S)).left)
    (h : L.IsProperlyStablePoint z) :
    IsFinite (pullback.snd
      (lift (snd G _ ≫ (Over.homMk (Z.left.fromSpecResidueField (z.left p)) :
        Over.mk (Z.left.fromSpecResidueField (z.left p) ≫ Z.hom) ⟶ Z)) (snd G _)).left
      (lift (Over.homMk (Z.left.fromSpecResidueField (z.left p)) :
        Over.mk (Z.left.fromSpecResidueField (z.left p) ≫ Z.hom) ⟶ Z) (𝟙 _)).left) := by
  rw [← GITStability.orbitGraph_trivial]
  exact (h (Set.mem_range_self p)).2

end Trivial

end AlgebraicGeometry

section InvariantMul

namespace AlgebraicGeometry.GITStability

open Scheme.Modules MonObj

variable {X Y : Scheme.{u}}

/-- `id^* φ = φ`, by the right unitality of the pullback pseudofunctor. -/
theorem pullbackIsoComp_id_hom {M : Y.Modules} {f g : X ⟶ Y}
    (φ : (Scheme.Modules.pullback f).obj M ≅ (Scheme.Modules.pullback g).obj M) :
    (pullbackIsoComp (𝟙 X) φ).hom = eqToHom (by simp) ≫ φ.hom ≫ eqToHom (by simp) := by
  have A1 : (Scheme.Modules.pullbackComp (𝟙 X) f).inv.app M ≫
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M) =
        eqToHom (by simp) := by
    simpa using congrArg (fun t => t.app M) (Scheme.Modules.pseudofunctor_right_unitality f)
  have A2 : (Scheme.Modules.pullbackComp (𝟙 X) g).inv.app M ≫
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) =
        eqToHom (by simp) := by
    simpa using congrArg (fun t => t.app M) (Scheme.Modules.pseudofunctor_right_unitality g)
  have nat := (Scheme.Modules.pullbackId X).hom.naturality φ.hom
  simp only [Functor.id_map] at nat
  have hX : (Scheme.Modules.pullbackComp (𝟙 X) f).inv.app M =
      eqToHom (by simp) ≫
        (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback f).obj M) := by
    rw [← cancel_mono
      ((Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M)), A1]
    simp
  have hT : (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app M =
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        eqToHom (by simp) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 X) g).inv.app M), reassoc_of% A2]
    simp
  simp only [pullbackIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Category.assoc, hX, hT, reassoc_of% nat, Iso.inv_hom_id_app_assoc]

/-- Over `p = p'`, `q = q'`, with `ψ'` equal to `ψ` up to `eqToHom`s: `ψ'` carries `p'^* x` to
`c q'^* y` on `O` iff `ψ` carries `p^* x` to `c q^* y` there. -/
theorem localSection_iso_iff {M : Y.Modules} {p p' q q' : X ⟶ Y} (hp : p = p')
    (hq : q = q') (ψ : (Scheme.Modules.pullback p).obj M ≅ (Scheme.Modules.pullback q).obj M)
    (ψ' : (Scheme.Modules.pullback p').obj M ≅ (Scheme.Modules.pullback q').obj M)
    (hψ : ψ'.hom = eqToHom (by rw [hp]) ≫ ψ.hom ≫ eqToHom (by rw [hq])) {U V : Y.Opens}
    (O : X.Opens) (hU : O ≤ p ⁻¹ᵁ U) (hU' : O ≤ p' ⁻¹ᵁ U) (hV : O ≤ q ⁻¹ᵁ V)
    (hV' : O ≤ q' ⁻¹ᵁ V) (x : Γ(M, U)) (y : Γ(M, V)) (c : Γ(X, O)) :
    ψ'.hom.app O (pullbackLocalSection p' O hU' x) = c • pullbackLocalSection q' O hV' y ↔
      ψ.hom.app O (pullbackLocalSection p O hU x) = c • pullbackLocalSection q O hV y := by
  subst hp hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hψ
  rw [hψ]

/-- The pairing of two `G`-invariant global sections is `G`-invariant (`iso_mul` at the identity
`T`-point). Catches the multiplicativity law `iso_mul` dropped.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem isInvariant_mul {S : Scheme.{u}} {G Z : Over S} [GrpObj G] [ModObj G Z]
    (L : Linearization G Z) {a b : ℕ} {f : Γ(L.power a, ⊤)} {g : Γ(L.power b, ⊤)}
    (hf : L.IsInvariant f) (hg : L.IsInvariant g) : L.IsInvariant (L.mul a b ⊤ f g) := by
  have key : ∀ (n : ℕ) (x : Γ(L.power n, ⊤)), L.IsInvariant x ↔
      (pullbackIsoComp (𝟙 (G ⊗ Z).left) (L.iso n)).hom.app ⊤
          (pullbackLocalSection (𝟙 (G ⊗ Z).left ≫ (γ[G, Z] : G ⊗ Z ⟶ Z).left) ⊤
            (Scheme.Hom.preimage_top _).ge x) =
        (1 : Γ((G ⊗ Z).left, ⊤)) • pullbackLocalSection (𝟙 (G ⊗ Z).left ≫ (snd G Z).left) ⊤
          (Scheme.Hom.preimage_top _).ge x := fun n x =>
    (by rw [one_smul]; exact Iff.rfl : L.IsInvariant x ↔ _).trans
      (localSection_iso_iff (Category.id_comp _).symm (Category.id_comp _).symm (L.iso n) _
        (pullbackIsoComp_id_hom _) ⊤ (Scheme.Hom.preimage_top _).ge
        (Scheme.Hom.preimage_top _).ge (Scheme.Hom.preimage_top _).ge
        (Scheme.Hom.preimage_top _).ge x x 1).symm
  refine (key (a + b) _).2 ?_
  have h := L.iso_mul a b (𝟙 (G ⊗ Z).left) ⊤ (Scheme.Hom.preimage_top _).ge
    (Scheme.Hom.preimage_top _).ge f g f g 1 1 ((key a f).1 hf) ((key b g).1 hg)
  rwa [_root_.mul_one] at h

end AlgebraicGeometry.GITStability

end InvariantMul

namespace AlgebraicGeometry.GITStability

/-- `𝔾_m = Spec ℚ[t, t⁻¹]` over `Spec ℚ`, a group object by Mathlib's Hopf-algebra instance. -/
noncomputable abbrev gmQ : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

/-- `𝔾_m` acting on itself by left translation, `σ = m`. -/
noncomputable instance gmQModObj : ModObj gmQ gmQ := ModObj.regular gmQ

/-- The coordinate `t`, a unit of `Γ(𝔾_m, 𝒪)`. -/
noncomputable def gmCoord : Γ(gmQ.left, ⊤)ˣ :=
  Units.map ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℚ))).inv.hom :
      LaurentPolynomial ℚ →+* Γ(gmQ.left, ⊤)).toMonoidHom
    (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit

/-- `𝔾_m` over `ℚ` acting on itself
by translation (a free, transitive action), with `L = 𝒪_{𝔾_m}` linearized by the character
`χ(g) = g` of weight one: `φ_n(σ^* 1) = (t(g z) / t(z))^n = g^n`, written as the coboundary of the
coordinate `t`. The structure maps are multiplication by the nonconstant unit `t(gz)/t(z)`, not
the canonical identification; `L^{⊗n} = 𝒪` with the multiplication of `𝒪` as pairing. -/
noncomputable def gmTranslationLinearization : Linearization gmQ gmQ :=
  coboundaryLinearization gmQ gmQ gmCoord

/-- `𝔸¹_ℚ = Spec ℚ[x]` over `Spec ℚ`. -/
noncomputable abbrev a1Q : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (Polynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

/-- `𝔸¹_ℚ` is affine. -/
instance a1Q_isAffine : IsAffine a1Q.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial ℚ))))

/-- `𝔾_m` acting trivially on `𝔸¹_ℚ`, `σ = pr₂`. -/
noncomputable instance gmA1TrivialModObj : ModObj gmQ a1Q := stabilityTrivialModObj gmQ a1Q

/-- For `𝔾_m` acting trivially on `𝔸¹_ℚ` with `𝒪_{𝔸¹}` trivially linearized, the
semistable locus is all of `𝔸¹_ℚ` (`f = 1` is invariant and nowhere vanishing). Catches a
semistable locus that is empty or a proper open here (e.g. `Z_{f ≠ 0}` read as the zero locus).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem gmA1_ssLocus : (Linearization.trivial gmQ a1Q).semistableLocus = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  simp only [Linearization.semistableLocus, TopologicalSpace.Opens.mem_iSup]
  refine ⟨1, (1 : Γ(a1Q.left, ⊤)), ⟨one_pos, Linearization.trivial_isInvariant _, ?_⟩, ?_⟩
  · rw [Linearization.nonvanishingLocus_trivial_one]; exact isAffineOpen_top _
  · rw [Linearization.nonvanishingLocus_trivial_one]; trivial

end AlgebraicGeometry.GITStability

namespace AlgebraicGeometry.GITStability

open MonObj

section TrivialT

attribute [local instance] stabilityTrivialModObj

variable {S : Scheme.{u}} (G : Over S) {Z : Over S}

/-- Under the trivial action the stabilizer of a `T`-point `z` (the fibre of the orbit map over
the graph of `z`) is finite over `T` iff `G ×_S T` is. Catches a stabilizer that is not the
fibre of `Ψ_z` over the graph (e.g. `pullback.fst`, or the fibre over `z` rather than its graph).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem isFinite_stabilizer_trivial_iff [MonObj G] {T : Over S} (z : T ⟶ Z) :
    IsFinite (pullback.snd (GIT.orbitGraph G z).left (lift z (𝟙 T)).left) ↔
      IsFinite (pullback.snd G.hom T.hom) := by
  have hm : (lift z (𝟙 T)).left ≫ (snd Z T).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd]; rfl
  have : Mono (lift z (𝟙 T)).left := mono_of_mono_fac hm
  have hmm : IsPullback (𝟙 _) (𝟙 _) (lift z (𝟙 T)).left (lift z (𝟙 T)).left :=
    IsPullback.of_isLimit
      (PullbackCone.IsLimit.mk rfl (fun s => s.fst) (fun _ => Category.comp_id _)
        (fun s => by simpa using (cancel_mono (lift z (𝟙 T)).left).mp s.condition)
        (fun _ _ h _ => by simpa using h))
  have h : IsPullback (𝟙 _) (snd G T).left (GIT.orbitGraph G z).left (lift z (𝟙 T)).left := by
    have e : GIT.orbitGraph G z = snd G T ≫ lift z (𝟙 T) := by
      rw [orbitGraph_trivial, comp_lift, Category.comp_id]
    rw [e, Over.comp_left]
    simpa using (IsPullback.of_id_fst (f := (snd G T).left)).paste_vert hmm
  have : MorphismProperty.RespectsIso @IsFinite.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.arrow_mk_iso_iff @IsFinite.{u}
    (Arrow.isoMk h.isoPullback.symm (Iso.refl _) (by
      rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]; exact h.isoPullback_inv_snd))

end TrivialT

end AlgebraicGeometry.GITStability

namespace AlgebraicGeometry.GITStability

open MonObj

section TrivialLocus

attribute [local instance] stabilityTrivialModObj

variable {S : Scheme.{u}} {G Z : Over S}

/-- Positive instance: a finite group scheme acting trivially on an affine `Z`, with `L = 𝒪_Z`
trivially linearized, has every point properly stable (`f = 1`; each orbit is the closed graph
of its point, each stabilizer `G ×_S κ(x)` is finite). Catches a definition admitting no properly
stable point, e.g. the stabilizer required to be trivial rather than finite.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem trivial_properlyStableLocus_eq_univ [GrpObj G] [IsAffine Z.left] [IsFinite G.hom] :
    (Linearization.trivial G Z).properlyStableLocus = Set.univ := by
  have key : ∀ {T : Over S} (z : T ⟶ Z), IsClosed (Set.range (GIT.orbitGraph G z).left) := by
    intro T z
    have e : GIT.orbitGraph G z = snd G T ≫ lift z (𝟙 T) := by
      rw [orbitGraph_trivial, comp_lift, Category.comp_id]
    have hm : (lift z (𝟙 T)).left ≫ (snd Z T).left = 𝟙 _ := by
      rw [← Over.comp_left, lift_snd]; rfl
    have : IsClosedImmersion ((lift z (𝟙 T)).left ≫ (snd Z T).left) := by
      rw [hm]; exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    have : IsSeparated (snd Z T).left := inferInstanceAs (IsSeparated (pullback.snd Z.hom T.hom))
    have : IsClosedImmersion (lift z (𝟙 T)).left := .of_comp _ (snd Z T).left
    have hs : (lift (toUnit T ≫ η[G]) (𝟙 T) ≫ snd G T).left = 𝟙 _ := by
      rw [lift_snd]; rfl
    rw [e, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr, Set.image_univ]
    · exact (lift z (𝟙 T)).left.isClosedEmbedding.isClosed_range
    · intro t
      exact ⟨(lift (toUnit T ≫ η[G]) (𝟙 T)).left t, by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]; rfl⟩
  refine Set.eq_univ_of_forall fun x => ⟨⟨1, (1 : Γ(Z.left, ⊤)), one_pos,
    Linearization.trivial_isInvariant _, ?_, ?_, fun y _ => ?_⟩, ?_⟩
  · rw [Linearization.nonvanishingLocus_trivial_one]; trivial
  · rw [Linearization.nonvanishingLocus_trivial_one]; exact isAffineOpen_top Z.left
  · rw [(key _).closure_eq]
    exact Set.inter_subset_left
  · exact (isFinite_stabilizer_trivial_iff G _).mpr inferInstance

/-- Positive instance: a finite group scheme acting trivially on an affine `Z`, with `L = 𝒪_Z`
trivially linearized, makes every `S`-point properly stable. Catches a definition admitting no
properly stable point, e.g. the stabilizer required to be trivial rather than finite.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem _root_.AlgebraicGeometry.Linearization.trivial_isProperlyStablePoint [GrpObj G]
    [IsAffine Z.left] (z : 𝟙_ (Over S) ⟶ Z) (hG : IsFinite G.hom) :
    (Linearization.trivial G Z).IsProperlyStablePoint z := by
  intro x _
  rw [GITStability.trivial_properlyStableLocus_eq_univ]
  trivial

end TrivialLocus

end AlgebraicGeometry.GITStability

namespace AlgebraicGeometry.GITStability

/-- `𝔾_m ×_ℚ Spec K ⟶ Spec K` is not finite for any field `K` over `ℚ` (the coordinate `t` is
not integral over `K`). Catches a `𝔾_m` that is finite over its base (e.g. a point or `μ_n`).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem not_isFinite_gmQ_pullback_snd (K : Type) [Field K]
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℚ)) :
    ¬ IsFinite (pullback.snd gmQ.hom g) := by
  intro hg
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  let _ : Algebra ℚ K := φ.hom.toAlgebra
  change IsFinite (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ))))
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))) at hg
  have : MorphismProperty.RespectsIso @IsFinite.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← pullbackSpecIso_hom_snd, MorphismProperty.cancel_left_of_respectsIso @IsFinite] at hg
  have hi := IsIntegralHom.SpecMap_iff.mp (inferInstance : IsIntegralHom (Spec.map
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℚ) (A := LaurentPolynomial ℚ)
      (B := K) : K →+* TensorProduct ℚ (LaurentPolynomial ℚ) K))))
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ⊗ₜ[ℚ] (1 : K))
  obtain ⟨p, hp, he⟩ := hi
  let ψ : TensorProduct ℚ (LaurentPolynomial ℚ) K →+* LaurentPolynomial K :=
    (AddMonoidAlgebra.scalarTensorEquiv ℚ (M := ℤ) K).toRingHom.comp
      (Algebra.TensorProduct.comm ℚ (LaurentPolynomial ℚ) K).toRingHom
  have hψ : ψ.comp (CommRingCat.Hom.hom (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := LaurentPolynomial ℚ)
        (B := K) : K →+* TensorProduct ℚ (LaurentPolynomial ℚ) K))) =
      LaurentPolynomial.C := by
    refine RingHom.ext fun k => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, ψ]
    simp [Algebra.smul_def]
  have hT : ψ ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ⊗ₜ[ℚ] (1 : K)) =
      LaurentPolynomial.T 1 := by
    simp only [ψ]
    simp only [RingHom.coe_comp, Function.comp_apply]
    simp
    exact (AddMonoidAlgebra.mapAlgHom_single _ _ _).trans (by simp)
  have h0 := congrArg ψ he
  rw [Polynomial.hom_eval₂, hψ, hT, map_zero] at h0
  have hL : Polynomial.toLaurent p = p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) := by
    have e := Polynomial.ringHom_ext (f := (Polynomial.toLaurent : Polynomial K →+* _))
      (g := Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1))
      (fun a => by simp) (by simp)
    exact congrArg (fun f : Polynomial K →+* LaurentPolynomial K => f p) e
  exact hp.ne_zero (Polynomial.toLaurent_injective (hL.trans h0 |>.trans (map_zero _).symm))

/-- For `𝔾_m` acting trivially on `𝔸¹_ℚ` with `𝒪_{𝔸¹}` trivially linearized, no point
is properly stable (every stabilizer is all of `𝔾_m ×_ℚ κ(x)`, not finite). Catches the
finite-stabilizer condition dropped, or a stabilizer that is not the fibre over the graph.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem gmA1_properlyStableLocus : (Linearization.trivial gmQ a1Q).properlyStableLocus = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx => not_isFinite_gmQ_pullback_snd
    (a1Q.left.residueField x) _ ((isFinite_stabilizer_trivial_iff gmQ _).mp hx.2)

end AlgebraicGeometry.GITStability

namespace AlgebraicGeometry.Linearization

open MonObj

variable {S : Scheme.{u}} {G Z : Over S} [GrpObj G] [ModObj G Z] (L : Linearization G Z)

/-- Non-instance, satisfiable form: if no nonzero section of `L^{⊗n}`, `n ≥ 1`, is invariant
(e.g. `𝔾_m` acting trivially on `𝔸¹`, `𝒪` linearized by the weight-one character) and `L^{⊗n}`,
`n ≥ 1`, has nonzero sections near `z`, then `z` is not semistable. Catches invariance of `f`
dropped, and `f(z) ≠ 0` dropped (each admissible `f` contributing all of `Z`).
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem not_isSemistablePoint_of_no_positive_invariants (z : 𝟙_ (Over S) ⟶ Z)
    (p : (𝟙_ (Over S)).left)
    (h0 : ∀ (n : ℕ) (f : Γ(L.power n, ⊤)), 0 < n → L.IsInvariant f → f = 0)
    (hL : ∀ (n : ℕ) (V : Z.left.Opens), 0 < n → z.left p ∈ V → ∃ s : Γ(L.power n, V), s ≠ 0) :
    ¬ L.IsSemistablePoint z := by
  intro hs
  have hx := hs (Set.mem_range_self p)
  simp only [semistableLocus, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨n, f, ⟨hn, hf, -⟩, hz⟩ := hx
  obtain rfl := h0 n f hn hf
  obtain ⟨V, hxV, hV⟩ := Scheme.Modules.exists_eq_zero_of_mem_nonvanishingLocus_zero _ hz
  obtain ⟨s, hs⟩ := hL n V hn hxV
  exact hs (hV s)

end AlgebraicGeometry.Linearization

namespace AlgebraicGeometry.GITStability

open Scheme.Modules MonObj TensorProduct

/-- `(f ≫ g)^* u = f^* g^* u` for a global unit `u`. -/
theorem wo_pullU_comp {X Y W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ W) (u : Γ(W, ⊤)ˣ) :
    pullUnit (f ≫ g) u = pullUnit f (pullUnit g u) := rfl

/-- `f^* 1 = 1`. -/
theorem wo_pullU_one {X Y : Scheme.{u}} (f : X ⟶ Y) : pullUnit f 1 = 1 := map_one _

/-- `f^* (u v) = f^* u · f^* v`. -/
theorem wo_pullU_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (u v : Γ(Y, ⊤)ˣ) :
    pullUnit f (u * v) = pullUnit f u * pullUnit f v := map_mul _ _ _

/-- `f^* (u ^ n) = (f^* u) ^ n`. -/
theorem wo_pullU_pow {X Y : Scheme.{u}} (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) (n : ℕ) :
    pullUnit f (u ^ n) = pullUnit f u ^ n := map_pow _ _ _

/-- `f^* g^* u = h^* u` for morphisms over `S` with `f ≫ g = h`. -/
theorem wo_pullU_over {S : Scheme.{u}} {X Y W : Over S} {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ W}
    (w : f ≫ g = h) (u : Γ(W.left, ⊤)ˣ) :
    pullUnit f.left (pullUnit g.left u) = pullUnit h.left u := by
  rw [← wo_pullU_comp, ← Over.comp_left, w]

/-- `ℚ[T, T⁻¹]`, the Hopf algebra of `𝔾_m`. -/
local notation "LQ" => LaurentPolynomial ℚ

/-- The unit of `Γ(Spec R, ⊤)` given by a unit of `R`. -/
noncomputable def woSpecUnit (R : CommRingCat.{0}) (v : Rˣ) : Γ(Spec R, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso R).inv.hom v

/-- `(Spec f)^*` of `woSpecUnit v` is `woSpecUnit (f v)`. -/
theorem wo_pullU_spec {R R' : CommRingCat.{0}} (f : R ⟶ R') (v : Rˣ) :
    pullUnit (Spec.map f) (woSpecUnit R v) = woSpecUnit R' (Units.map f.hom v) :=
  Units.ext (by
    change (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom v) =
      (Scheme.ΓSpecIso R').inv.hom (f.hom v)
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply])

open LaurentPolynomial in
/-- The coordinate `t` of `𝔾_m`, a unit of `ℚ[T, T⁻¹]`. -/
noncomputable def woTUnit : (LaurentPolynomial ℚ)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- The weight-one character `t : 𝔾_m → 𝔾_m`, as a unit of `Γ(𝔾_m, ⊤)`. -/
noncomputable def woT : Γ(gmQ.left, ⊤)ˣ := woSpecUnit _ woTUnit

/-- `e^* t = 1`. -/
theorem woT_one : pullUnit η[gmQ].left woT = 1 :=
  (wo_pullU_spec (CommRingCat.ofHom (Bialgebra.counitAlgHom ℚ LQ).toRingHom) woTUnit).trans
    (Units.ext (by
      change (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom
        (Bialgebra.counitAlgHom ℚ LQ (LaurentPolynomial.T 1)) = 1
      rw [Bialgebra.counitAlgHom_apply, LaurentPolynomial.counit_T, map_one]))

/-- `m^* t = pr₁^* t · pr₂^* t`. -/
theorem woT_mul : pullUnit μ[gmQ].left woT =
    pullUnit (fst gmQ gmQ).left woT * pullUnit (snd gmQ gmQ).left woT := by
  have key : pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℚ LQ).toRingHom)) 
        (woSpecUnit _ woTUnit) =
      pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
        (woSpecUnit _ woTUnit) *
      pullUnit ((pullbackSpecIso ℚ LQ LQ).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)))
        (woSpecUnit _ woTUnit) := by
    rw [wo_pullU_comp, wo_pullU_comp, wo_pullU_comp, ← map_mul, wo_pullU_spec, wo_pullU_spec,
      wo_pullU_spec,       woSpecUnit, woSpecUnit, woSpecUnit, ← map_mul]
    congr 1
    refine Units.ext ?_
    change (Scheme.ΓSpecIso (CommRingCat.of (LQ ⊗[ℚ] LQ))).inv.hom
        (Bialgebra.comulAlgHom ℚ _ (LaurentPolynomial.T 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of (LQ ⊗[ℚ] LQ))).inv.hom
        ((LaurentPolynomial.T 1 ⊗ₜ[ℚ] (1 : LQ)) *
          ((1 : LQ) ⊗ₜ[ℚ] LaurentPolynomial.T 1))
    rw [Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  rw [pullbackSpecIso_hom_fst, pullbackSpecIso_hom_snd] at key
  exact key

theorem gmCoord_eq_woT : gmCoord = woT := Units.ext rfl

/-- The weight-one character `t`, pulled back to `𝔾_m ×_ℚ 𝔸¹`. -/
noncomputable def gmA1Coord : Γ((gmQ ⊗ a1Q).left, ⊤)ˣ := pullUnit (fst gmQ a1Q).left gmCoord

theorem wo_unit_fst {S : Scheme.{u}} (G Z : Over S) [MonObj G] :
    ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ fst G Z = toUnit Z ≫ η[G] := by simp

theorem gmA1Coord_unit : pullUnit ((λ_ a1Q).inv ≫ η[gmQ] ▷ a1Q).left gmA1Coord = 1 := by
  rw [gmA1Coord, wo_pullU_over (wo_unit_fst gmQ a1Q), Over.comp_left,
    wo_pullU_comp, gmCoord_eq_woT, woT_one, wo_pullU_one]

theorem gmA1Coord_cocycle : pullUnit ((α_ gmQ gmQ a1Q).inv ≫ μ[gmQ] ▷ a1Q).left gmA1Coord =
    pullUnit (gmQ ◁ γ[gmQ, a1Q]).left gmA1Coord *
      pullUnit (snd gmQ (gmQ ⊗ a1Q)).left gmA1Coord := by
  have ha : (α_ gmQ gmQ a1Q).inv ≫ fst (gmQ ⊗ gmQ) a1Q = gmQ ◁ fst gmQ a1Q := by ext <;> simp
  rw [gmA1Coord, wo_pullU_over (h := gmQ ◁ fst gmQ a1Q ≫ μ[gmQ]) (by simp [reassoc_of% ha]),
    Over.comp_left, wo_pullU_comp, gmCoord_eq_woT, woT_mul, wo_pullU_mul,
    wo_pullU_over (h := fst gmQ (gmQ ⊗ a1Q)) (by simp),
    wo_pullU_over (h := snd gmQ (gmQ ⊗ a1Q) ≫ fst gmQ a1Q) (by simp),
    wo_pullU_over (h := fst gmQ (gmQ ⊗ a1Q)) (by simp)]
  rfl

/-- `𝒪_{𝔸¹_ℚ}` linearized for the trivial action of `𝔾_m` by the weight-one character `t`:
`φ_n` is multiplication by `pr₁^* t^n`. -/
noncomputable def gmA1WeightOne : Linearization gmQ a1Q :=
  unitLinearization gmQ a1Q gmA1Coord gmA1Coord_unit gmA1Coord_cocycle

theorem gmA1WeightOne_invariant (n : ℕ) (f : Γ(gmA1WeightOne.power n, ⊤))
    (hf : (gmA1WeightOne.iso n).hom.app ⊤
        (Scheme.Modules.pullbackSection (γ[gmQ, a1Q] : gmQ ⊗ a1Q ⟶ a1Q).left f) =
      Scheme.Modules.pullbackSection (snd gmQ a1Q).left f) :
    (snd gmQ a1Q).left.appTop.hom f * (gmA1Coord : Γ((gmQ ⊗ a1Q).left, ⊤)) ^ n =
      (snd gmQ a1Q).left.appTop.hom f := by
  have h := congrArg ((pullbackUnit (snd gmQ a1Q).left).app ⊤) hf
  change (pullbackUnit _).app ⊤ ((unitTwist (snd gmQ a1Q).left (snd gmQ a1Q).left
      (gmA1Coord ^ n)).hom.app ⊤ (pullSec (M := SheafOfModules.unit a1Q.left.ringCatSheaf)
        (snd gmQ a1Q).left ⊤ (Scheme.Hom.preimage_top _).ge f)) =
    (pullbackUnit _).app ⊤ (pullSec (M := SheafOfModules.unit a1Q.left.ringCatSheaf)
        (snd gmQ a1Q).left ⊤ (Scheme.Hom.preimage_top _).ge f) at h
  rw [pullbackUnit_app_unitTwist] at h
  dsimp only at h
  erw [pullbackUnit_app_pullSec] at h
  have e : ∀ x, (gmQ ⊗ a1Q).left.presheaf.map
      (homOfLE (Scheme.Hom.preimage_top (snd gmQ a1Q).left).ge).op x = x := fun x => by
    first
      | exact (congrArg (fun φ => φ.hom x) ((gmQ ⊗ a1Q).left.presheaf.map_id _)).trans rfl
      | (erw [CategoryTheory.Functor.map_id]; rfl)
      | simp
  have e2 : ∀ x, (gmQ ⊗ a1Q).left.presheaf.map
      (homOfLE (le_top : (⊤ : (gmQ ⊗ a1Q).left.Opens) ≤ ⊤)).op x = x := fun x => by
    first
      | exact (congrArg (fun φ => φ.hom x) ((gmQ ⊗ a1Q).left.presheaf.map_id _)).trans rfl
      | simp
  erw [e] at h
  erw [e2, Units.val_pow_eq_pow_val] at h
  exact h

/-- The `ℚ[x]`-point `t = 2` of `𝔾_m`. -/
noncomputable def gmA1Two : LaurentPolynomial ℚ →+* Polynomial ℚ :=
  LaurentPolynomial.eval₂ Polynomial.C
    (Units.map (Polynomial.C : ℚ →+* Polynomial ℚ).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))

/-- The section `x ↦ (2, x)` of `pr₂ : 𝔾_m ×_ℚ 𝔸¹ → 𝔸¹`. -/
noncomputable def gmA1TwoSection : a1Q ⟶ gmQ ⊗ a1Q :=
  lift (Over.homMk (Spec.map (CommRingCat.ofHom gmA1Two)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (LaurentPolynomial ℚ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat _ _)))) (𝟙 a1Q)

theorem gmA1TwoSection_fst : gmA1TwoSection.left ≫ (fst gmQ a1Q).left =
    Spec.map (CommRingCat.ofHom gmA1Two) := by
  rw [← Over.comp_left, gmA1TwoSection, lift_fst]
  rfl

theorem gmA1TwoSection_snd : gmA1TwoSection.left ≫ (snd gmQ a1Q).left = 𝟙 _ := by
  rw [← Over.comp_left, gmA1TwoSection, lift_snd]
  rfl

theorem gmA1_eq_zero (n : ℕ) (hn : 0 < n) (F : Γ(a1Q.left, ⊤))
    (h : (snd gmQ a1Q).left.appTop.hom F * (gmA1Coord : Γ((gmQ ⊗ a1Q).left, ⊤)) ^ n =
      (snd gmQ a1Q).left.appTop.hom F) : F = 0 := by
  have h := congrArg gmA1TwoSection.left.appTop.hom h
  rw [map_mul, map_pow] at h
  have h1 : gmA1TwoSection.left.appTop.hom ((snd gmQ a1Q).left.appTop.hom F) = F := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, gmA1TwoSection_snd]
    rfl
  have h2 : gmA1TwoSection.left.appTop.hom (gmA1Coord : Γ((gmQ ⊗ a1Q).left, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv.hom
        (gmA1Two (LaurentPolynomial.T 1)) := by
    change ((fst gmQ a1Q).left.appTop ≫ gmA1TwoSection.left.appTop).hom
      (gmCoord : Γ(gmQ.left, ⊤)) = _
    rw [← Scheme.Hom.comp_appTop, gmA1TwoSection_fst]
    change (Spec.map (CommRingCat.ofHom gmA1Two)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℚ))).inv.hom
        (LaurentPolynomial.T 1)) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl
  rw [h1, h2] at h
  have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).hom.hom h
  erw [map_mul, map_pow, Iso.inv_hom_id_apply] at h3
  have h4 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).hom.hom F = 0 := by
    have h5 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).hom.hom F *
        (gmA1Two (LaurentPolynomial.T 1) ^ n - 1) = 0 := by
      rw [mul_sub, _root_.mul_one, h3, sub_self]
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact h6
    · exfalso
      rw [gmA1Two, LaurentPolynomial.eval₂_T, zpow_one] at h6
      change Polynomial.C (2 : ℚ) ^ n - 1 = 0 at h6
      rw [← Polynomial.C_pow, ← Polynomial.C_1, ← Polynomial.C_sub, Polynomial.C_eq_zero,
        sub_eq_zero] at h6
      exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' h6
  have h7 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv.hom h4
  erw [Iso.hom_inv_id_apply, map_zero] at h7
  exact h7

/-- Non-instance, satisfiable: `𝔾_m` acting trivially on `𝔸¹_ℚ`, `𝒪` linearized by the
weight-one character `t`; an invariant `f` of `L^{⊗n}`, `n ≥ 1`, has `t^n f = f`, so `f = 0` and
nothing is semistable. Catches invariance of `f` dropped.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem gmA1WeightOne_ssLocus : gmA1WeightOne.semistableLocus = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  simp only [Linearization.semistableLocus, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨n, f, ⟨hn, hf, -⟩, hz⟩ := hx
  obtain rfl := gmA1_eq_zero n hn f (gmA1WeightOne_invariant n f hf)
  obtain ⟨V, hxV, hV⟩ := Scheme.Modules.exists_eq_zero_of_mem_nonvanishingLocus_zero _ hz
  have h1 := hV (show Γ(gmA1WeightOne.power n, V) from (1 : Γ(a1Q.left, V)))
  have h2 := congrArg (a1Q.left.presheaf.germ V x hxV).hom h1
  change a1Q.left.presheaf.germ V x hxV (1 : Γ(a1Q.left, V)) =
    a1Q.left.presheaf.germ V x hxV (0 : Γ(a1Q.left, V)) at h2
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end AlgebraicGeometry.GITStability

