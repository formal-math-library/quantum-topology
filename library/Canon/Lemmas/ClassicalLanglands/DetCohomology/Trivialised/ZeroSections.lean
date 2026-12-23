import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeMap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.Modules

/-!
# The determinant of cohomology of a module without sections

A module on `X × S` with no sections but `0`, such as any module when `X` is empty, has the empty
resolution over every affine open, and the values at it trivialise its determinant of
cohomology, compatibly with isomorphisms and with base change.

## Main definitions

* `AlgebraicGeometry.DetCohomology.zeroTriv`.
* `AlgebraicGeometry.DetCohomology.exists_baseChange_zeroTriv`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' : (Total f S).Modules}

/-- If `X` is empty, modules on `X × S` have no sections but `0`. -/
theorem subsingleton_sections_of_isEmpty [IsEmpty X] (M : (Total f S).Modules)
    (U : (Total f S).Opens) : Subsingleton Γ(M, U) :=
  ⟨fun x y => TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun i : PEmpty.{u + 1} => i.elim) U (fun i => i.elim)
    (fun z _ => isEmptyElim ((pullback.fst f S.hom) z)) x y fun i => i.elim⟩

/-- An additive group of cochains of degree zero of a module without sections is trivial. -/
theorem subsingleton_cochain₀ (hE : ∀ U, Subsingleton Γ(E, U)) (V : S.left.Opens) :
    Subsingleton (Cochain₀ E V) :=
  ⟨fun _ _ => funext fun _ => (hE _).elim _ _⟩

/-- An additive group of cochains of degree one of a module without sections is trivial. -/
theorem subsingleton_cochain₁ (hE : ∀ U, Subsingleton Γ(E, U)) (V : S.left.Opens) :
    Subsingleton (Cochain₁ E V) :=
  ⟨fun _ _ => funext₂ fun _ _ => (hE _).elim _ _⟩

/-- The frame of rank zero. -/
def emptyFrame (E : (Total f S).Modules) (V : S.left.Opens) : Frame E V :=
  ⟨0, 0, 0, Fin.elim0, Fin.elim0⟩

theorem emptyFrame_restrict {V W : S.left.Opens} (h : W ≤ V) :
    (emptyFrame E V).restrict h = emptyFrame E W :=
  Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun i => i.elim0)) (heq_of_eq (funext fun i => i.elim0))
    (heq_of_eq (funext fun i => i.elim0))

/-- The empty resolution of a module without sections. -/
def zeroResolution (hE : ∀ U, Subsingleton Γ(E, U)) (V : S.left.affineOpens) :
    Resolution E V where
  toFrame := emptyFrame E V.1
  isQuasiIso W h := by
    have := subsingleton_cochain₀ hE W.1
    have := subsingleton_cochain₁ hE W.1
    rw [emptyFrame_restrict]
    exact ⟨fun j => j.elim0, fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0,
      fun c _ => ⟨0, funext fun i => i.elim0, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨0, funext fun i => i.elim0⟩,
      fun s _ => ⟨0, 0, Subsingleton.elim _ _⟩⟩

theorem zeroResolution_restrict (hE : ∀ U, Subsingleton Γ(E, U)) {V W : S.left.affineOpens}
    (h : W.1 ≤ V.1) : (zeroResolution hE V).restrict h = zeroResolution hE W :=
  Resolution.ext rfl rfl (heq_of_eq (Matrix.ext fun i => i.elim0)) (heq_of_eq (funext fun i => i.elim0))
    (heq_of_eq (funext fun i => i.elim0))

theorem zeroResolution_map (hE : ∀ U, Subsingleton Γ(E, U))
    (hE' : ∀ U, Subsingleton Γ(E', U)) (e : E ≅ E') (V : S.left.affineOpens) :
    (zeroResolution hE' V).map e.symm = zeroResolution hE V :=
  Resolution.ext rfl rfl (heq_of_eq (Matrix.ext fun i => i.elim0)) (heq_of_eq (funext fun i => i.elim0))
    (heq_of_eq (funext fun i => i.elim0))

/-- A quasi-isomorphism from a frame to the Čech complex of a module without sections has an
invertible differential, so its pullback is one too. -/
theorem isQuasiIso_pullback_of_subsingleton (hE : ∀ U, Subsingleton Γ(E, U)) {φ : S' ⟶ S}
    (hE' : ∀ U, Subsingleton Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, U))
    {V : S.left.Opens} {a : Frame E V} (ha : a.IsQuasiIso) {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) : (a.pullback φ h).IsQuasiIso := by
  classical
  have := subsingleton_cochain₀ hE V
  have := subsingleton_cochain₁ hE V
  have := subsingleton_cochain₀ hE' V'
  have := subsingleton_cochain₁ hE' V'
  have hbij : Function.Bijective (Matrix.mulVecLin a.d) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
        ha.injective₀ x hx (Subsingleton.elim _ _),
      fun y => ha.injective₁ y 0 (Subsingleton.elim _ _)⟩
  let e := LinearEquiv.ofBijective _ hbij
  let ψ := (φ.left.appLE V V' h).hom
  have h₁ : (LinearMap.toMatrix' e.symm.toLinearMap).map ψ * a.d.map ψ = 1 := by
    refine Matrix.map_mul.symm.trans ?_
    rw [show a.d = LinearMap.toMatrix' e.toLinearMap from
      ((LinearMap.toMatrix'_toLin' a.d).symm.trans rfl), ← LinearMap.toMatrix'_comp,
      e.symm_comp, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : a.d.map ψ * (LinearMap.toMatrix' e.symm.toLinearMap).map ψ = 1 := by
    refine Matrix.map_mul.symm.trans ?_
    rw [show a.d = LinearMap.toMatrix' e.toLinearMap from
      ((LinearMap.toMatrix'_toLin' a.d).symm.trans rfl), ← LinearMap.toMatrix'_comp,
      e.comp_symm, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun j => fun U U' U'' => (hE' _).elim _ _, fun i => Subsingleton.elim _ _,
    fun x hx _ => ?_, fun c _ => ⟨0, Matrix.mulVec_zero _, Subsingleton.elim _ _⟩,
    fun y c _ => ⟨(LinearMap.toMatrix' e.symm.toLinearMap).map ψ *ᵥ y, ?_⟩,
    fun s _ => ⟨0, 0, Subsingleton.elim _ _⟩⟩
  · calc x = (1 : Matrix _ _ _) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = 0 := (congrArg (· *ᵥ x) h₁).symm.trans ((Matrix.mulVec_mulVec x _ _).symm.trans
          ((congrArg (_ *ᵥ ·) hx).trans (Matrix.mulVec_zero _)))
  · exact (Matrix.mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) h₂).trans (Matrix.one_mulVec y))

/-- The zero module has no sections but `0`. -/
theorem subsingleton_of_isZero {Y : Scheme.{u}} {M : Y.Modules} (hM : IsZero M) (U : Y.Opens) :
    Subsingleton Γ(M, U) :=
  subsingleton_of_forall_eq 0 fun s =>
    congrArg (fun φ : M ⟶ M => φ.app U s) ((IsZero.iff_id_eq_zero _).1 hM)

/-- Near every point of the base the direct image of the zero module has a resolution. -/
theorem exists_resolution_of_isZero (hE : IsZero E) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) := by
  obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ (⊤ : S.left.Opens) from trivial)
  exact ⟨⟨W, hW⟩, hxW, ⟨zeroResolution (subsingleton_of_isZero hE) _⟩⟩

/-- Pullbacks of resolutions of the zero module are resolutions. -/
theorem isQuasiIso_pullback_of_isZero (hE : IsZero E) (φ : S' ⟶ S) (V : S.left.affineOpens)
    (a : Resolution E V) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (a.toFrame.pullback φ h).IsQuasiIso :=
  isQuasiIso_pullback_of_subsingleton (subsingleton_of_isZero hE)
    (subsingleton_of_isZero (Functor.map_isZero _ hE)) a.isQuasiIso_self h

/-- The section with value `1` at the empty resolutions. -/
def zeroSection (hE : ∀ U, Subsingleton Γ(E, U)) (U : S.left.Opens) : sections E U :=
  ⟨fun p a => transition (zeroResolution hE p.1).res a.res,
    fun V W hV h a => by
      dsimp only
      rw [resFun_transition, zeroResolution_restrict],
    fun V hV a b δ hd => by
      dsimp only
      rw [eq_transition_of_isTransition a.isQuasiIso_self b.isQuasiIso_self hd, mul_comm,
        transition_mul]⟩

theorem zeroSection_zeroResolution (hE : ∀ U, Subsingleton Γ(E, U)) {U : S.left.Opens}
    {V : S.left.affineOpens} (hV : V.1 ≤ U) :
    (zeroSection hE U).1 ⟨V, hV⟩ (zeroResolution hE V) = 1 :=
  transition_self _

/-- Multiples of the section with value `1` at the empty resolutions. -/
def zeroHom (hE : ∀ U, Subsingleton Γ(E, U)) : structureModule S.left ⟶ detCohomology f S E :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := (structureModule S.left).val.obj U)
      (Y := (detCohomology f S E).val.obj U)
      { toFun := fun r : Γ(S.left, U.unop) => r • zeroSection hE U.unop
        map_add' := fun r r' => add_smul (R := Γ(S.left, U.unop)) (M := sections E U.unop) r r' _
        map_smul' := fun r r' => mul_smul (α := Γ(S.left, U.unop)) (β := sections E U.unop) r r' _ }
     naturality := fun {U U'} i => ModuleCat.hom_ext <| LinearMap.ext fun (r : Γ(S.left, U.unop)) =>
       Subtype.ext <| funext₂ fun p a => by
        show resFun p.2 (resFun i.unop.le r) * (zeroSection hE U'.unop).1 p a =
          resFun (p.2.trans i.unop.le) r *
            (zeroSection hE U.unop).1 ⟨p.1, p.2.trans i.unop.le⟩ a
        rw [resFun_resFun]
        rfl }⟩

theorem isIso_zeroHom (hE : ∀ U, Subsingleton Γ(E, U)) : IsIso (zeroHom hE) := by
  refine isIso_of_locally_bijective _ fun x => ?_
  obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ (⊤ : S.left.Opens) from trivial)
  refine ⟨W, hxW, fun V hV => ?_⟩
  convert! bijective_smul_generator (zeroResolution hE ⟨W, hW⟩) (V := V) hV using 1
  funext r
  let r₀ : Γ(S.left, V) := r
  show r₀ • zeroSection hE V = r₀ • generator (W := ⟨W, hW⟩) (zeroResolution hE ⟨W, hW⟩) hV
  refine congrArg (r₀ • ·) (Subtype.ext (funext₂ fun p a => ?_))
  show transition _ _ = transition ((zeroResolution hE ⟨W, hW⟩).restrict _).res _
  rw [zeroResolution_restrict]

/-- The determinant of cohomology of a module without sections is trivial. -/
def zeroTriv (hE : ∀ U, Subsingleton Γ(E, U)) : detCohomology f S E ≅ structureModule S.left :=
  haveI := isIso_zeroHom hE
  (asIso (zeroHom hE)).symm

/-- The trivialisation is the value at the empty resolutions. -/
theorem resFun_zeroTriv (hE : ∀ U, Subsingleton Γ(E, U)) {U : S.left.Opens}
    (ω : sections E U) {V : S.left.affineOpens} (hV : V.1 ≤ U) :
    resFun hV (show Γ(S.left, U) from (zeroTriv hE).hom.app U ω) =
      ω.1 ⟨V, hV⟩ (zeroResolution hE V) := by
  have h : (zeroHom hE).app U ((zeroTriv hE).hom.app U ω) = ω :=
    ConcreteCategory.congr_hom (congrArg (fun χ : detCohomology f S E ⟶ _ => χ.app U)
      (zeroTriv hE).hom_inv_id) ω
  conv_rhs => rw [← h]
  exact ((congrArg (_ * ·) (zeroSection_zeroResolution hE hV)).trans (mul_one _)).symm

/-- Sections with equal values at empty resolutions have equal trivialisations. -/
theorem zeroTriv_eq (hE : ∀ U, Subsingleton Γ(E, U)) {U : S.left.Opens} (ω : sections E U)
    (r : Γ(S.left, U))
    (h : ∀ (V : S.left.affineOpens) (hV : V.1 ≤ U),
      ω.1 ⟨V, hV⟩ (zeroResolution hE V) = resFun hV r) :
    (show Γ(S.left, U) from (zeroTriv hE).hom.app U ω) = r := by
  let O : TopCat.Sheaf CommRingCat.{u} S.left := ⟨S.left.presheaf, S.left.IsSheaf⟩
  refine O.eq_of_locally_eq' (fun p : {p : S.left.affineOpens // p.1 ≤ U} => p.1.1) U
    (fun p => homOfLE p.2) (fun x hx => ?_) _ _ fun p =>
      (resFun_zeroTriv hE ω p.2).trans (h p.1 p.2)
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hx
  exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hle⟩, hxW⟩

/-- The trivialisations commute with isomorphisms. -/
theorem detCohomologyMap_zeroTriv (hE : ∀ U, Subsingleton Γ(E, U))
    (hE' : ∀ U, Subsingleton Γ(E', U)) (e : E ≅ E') :
    detCohomologyMap e ≫ (zeroTriv hE').hom = (zeroTriv hE).hom := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext (ω : sections E U)
  refine zeroTriv_eq hE' (mapSections e U ω) _ fun V hV => ?_
  rw [resFun_zeroTriv hE ω hV]
  show ω.1 ⟨V, hV⟩ ((zeroResolution hE' V).map e.symm) = _
  rw [zeroResolution_map hE hE']

/-- The base change isomorphism, which carries trivialisation to trivialisation. -/
theorem exists_baseChange_zeroTriv (φ : S' ⟶ S) (hE : ∀ U, Subsingleton Γ(E, U))
    (hE' : ∀ U, Subsingleton Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, U)) :
    ∃ b : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ≅
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E),
      IsDetBaseChange φ E b.hom ∧ TrivCompat φ.left (zeroTriv hE) (zeroTriv hE') b.hom := by
  have hcov : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) :=
    fun x => by
      obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
        (show x ∈ (⊤ : S.left.Opens) from trivial)
      exact ⟨⟨W, hW⟩, hxW, ⟨zeroResolution hE _⟩⟩
  have hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso :=
    fun V a V' h => isQuasiIso_pullback_of_subsingleton hE hE' a.isQuasiIso_self h
  obtain ⟨β, hβ, -⟩ := existsUnique_isDetBaseChange hcov φ hp
  have := isIso_of_isDetBaseChange hcov φ hp hβ
  refine ⟨asIso β, hβ, trivCompat_of_app_pullbackSec φ.left fun U (ω : sections E U) => ?_⟩
  let O : TopCat.Sheaf CommRingCat.{u} S'.left := ⟨S'.left.presheaf, S'.left.IsSheaf⟩
  refine O.eq_of_locally_eq'
    (fun p : {p : S'.left.affineOpens × S.left.affineOpens //
      p.2.1 ≤ U ∧ p.1.1 ≤ φ.left ⁻¹ᵁ p.2.1} => p.1.1.1) (φ.left ⁻¹ᵁ U)
    (fun p => homOfLE (p.2.2.trans (φ.left.preimage_mono p.2.1))) (fun x hx => ?_) _ _ fun p => ?_
  · obtain ⟨V, hV, hxV, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (show φ.left x ∈ U from hx)
    obtain ⟨W, hW, hxW, hWle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
      (show x ∈ φ.left ⁻¹ᵁ V from hxV)
    exact Opens.mem_iSup.2 ⟨⟨(⟨W, hW⟩, ⟨V, hV⟩), hle, hWle⟩, hxW⟩
  obtain ⟨⟨V', V⟩, hV, h⟩ := p
  refine (resFun_zeroTriv hE'
    (show sections _ (φ.left ⁻¹ᵁ U) from β.app (φ.left ⁻¹ᵁ U)
      (pullbackSec φ.left (detCohomology f S E) U ω)) _).trans ?_
  have hd : IsTransition ((zeroResolution hE V).toFrame.pullback φ h)
      (zeroResolution hE' V').toFrame 1 := by
    refine ⟨0, 0, fun i => i.elim0, ⟨Matrix.ext fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      Matrix.ext fun i => i.elim0, rfl, 0, 0, Matrix.ext fun i => i.elim0, isUnit_one, ?_⟩
    simp [Matrix.coneBlock, zeroResolution, emptyFrame, Frame.pullback]
  have key := hβ U ω V hV V' h (zeroResolution hE V) (zeroResolution hE' V') 1 hd
  rw [one_mul] at key
  refine key.trans ?_
  show φ.left.appLE V.1 V'.1 h (ω.1 ⟨V, hV⟩ (zeroResolution hE V)) = _
  rw [← resFun_zeroTriv hE ω hV]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE φ.left h (homOfLE hV).op) _).trans
    (ConcreteCategory.congr_hom (show φ.left.appLE U V'.1 (h.trans (φ.left.preimage_mono hV)) =
      φ.left.app U ≫ S'.left.presheaf.map
        (homOfLE (h.trans (φ.left.preimage_mono hV))).op from rfl) _)

/-- A map of modules without sections is an isomorphism. -/
theorem isIso_of_subsingleton {Y : Scheme.{u}} {M N : Y.Modules} (u : M ⟶ N)
    (hM : ∀ U, Subsingleton Γ(M, U)) (hN : ∀ U, Subsingleton Γ(N, U)) : IsIso u :=
  isIso_of_locally_bijective u fun _ => ⟨⊤, trivial, fun V _ =>
    ⟨fun a b _ => (hM V).elim a b, fun _ => ⟨0, (hN V).elim _ _⟩⟩⟩

end AlgebraicGeometry.DetCohomology
