import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact

/-!
# Twisting modules by a transition cocycle

For opens `U j` of a scheme and functions `g j k` on the overlaps with `g j j = 1` and
`g j k * g k l = g j l`, the twist of a module is the module of the families of sections `f j` on
the `U j` with `f j = g j k • f k`; on each `U j` it is the module itself. The twist of the
structure sheaf is free of rank one on each `U j`. If the opens cover, a map out of it is a family
of sections `t j` with `t l = g j l • t j`.

## Main definitions and results

* `AlgebraicGeometry.TransitionCocycle.twistModule`: the twist of a module, with
  `AlgebraicGeometry.TransitionCocycle.twistMap` for maps.
* `AlgebraicGeometry.TransitionCocycle.module`: the twist of the structure sheaf.
* `AlgebraicGeometry.TransitionCocycle.shortExact_twist`: twisting is exact.
* `AlgebraicGeometry.TransitionCocycle.exists_hom`: a map with prescribed values on the generators.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

variable {Y : Scheme.{u}}

/-- The structure sheaf as a module. -/
abbrev functionsModule (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

/-- A section of the structure sheaf as a function. -/
abbrev toFunctions {W : Y.Opens} (x : Γ(functionsModule Y, W)) : Γ(Y, W) := x

theorem toFunctions_smul {W : Y.Opens} (r : Γ(Y, W)) (x : Γ(functionsModule Y, W)) :
    toFunctions (r • x) = r * toFunctions x :=
  rfl

theorem toFunctions_res {W W' : Y.Opens} (h : W' ≤ W) (x : Γ(functionsModule Y, W)) :
    toFunctions ((functionsModule Y).res h x) =
      Y.presheaf.map (homOfLE h).op (toFunctions x) :=
  rfl

instance isQuasicoherent_functionsModule : (functionsModule Y).IsQuasicoherent := by
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).mpr fun U hU ↦ ?_
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · let : Algebra Γ(Y, U) Γ(Y, Y.basicOpen f) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := hU.isLocalization_basicOpen f
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (toFunctions s)
    refine ⟨n, a, ?_⟩
    show Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op a =
      Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f ^ n * toFunctions s
    exact ha.symm.trans (mul_comm _ _)
  · let : Algebra Γ(Y, U) Γ(Y, Y.basicOpen f) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := hU.isLocalization_basicOpen f
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
      Γ(Y, Y.basicOpen f) (toFunctions t)).mp ht
    exact ⟨n, hn⟩

/-- Multiplication by a function on `D` of the extension of a module from `D`. -/
def smulOpen (D : Y.Opens) (M : Y.Modules) (r : Γ(Y, D)) : extendOpen D M ⟶ extendOpen D M :=
  homOfSections
    (fun W ↦ ((extendEquiv D M W).symm.toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom Γ(M, D ⊓ W)
        (Y.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op r))).comp
          (extendEquiv D M W).toAddMonoidHom)
    (fun {W V} h x ↦ by
      apply (extendEquiv D M V).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_res, AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply]
      rw [res_smul]
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp])
    (fun W a x ↦ by
      apply (extendEquiv D M W).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply]
      exact smul_comm _ _ _)

theorem extendEquiv_smulOpen {D : Y.Opens} {M : Y.Modules} (r : Γ(Y, D)) {W : Y.Opens}
    (x : Γ(extendOpen D M, W)) :
    extendEquiv D M W ((smulOpen D M r).app W x) =
      Y.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op r • extendEquiv D M W x :=
  (extendEquiv D M W).apply_symm_apply _

end Scheme.Modules

open Scheme.Modules

open Scheme.Modules

/-- Functions on the overlaps of a family of opens with the laws of transition functions. -/
structure TransitionCocycle {Y : Scheme.{u}} {ι : Type} (U : ι → Y.Opens) where
  /-- The transition function from the open `k` to the open `j`. -/
  g (j k : ι) : Γ(Y, U j ⊓ U k)
  /-- The transition from an open to itself is one. -/
  self (j : ι) : g j j = 1
  /-- Transitions compose. -/
  mul (j k l : ι) :
    Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ⊓ U l ≤ _)).op (g j k) *
        Y.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_right)).op (g k l) =
      Y.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_left)).op (g j l)

namespace TransitionCocycle

variable {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens} (C : TransitionCocycle U)

/-- The law of composition on any open inside the three opens. -/
theorem mul_res {W : Y.Opens} {j k l : ι} (hj : W ≤ U j) (hk : W ≤ U k) (hl : W ≤ U l) :
    Y.presheaf.map (homOfLE (le_inf hj hk)).op (C.g j k) *
        Y.presheaf.map (homOfLE (le_inf hk hl)).op (C.g k l) =
      Y.presheaf.map (homOfLE (le_inf hj hl)).op (C.g j l) := by
  have h := congrArg (Y.presheaf.map (homOfLE (le_inf (le_inf hj hk) hl)).op) (C.mul j k l)
  simpa only [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp] using h

variable (M : Y.Modules)

/-- The families of sections on the opens. -/
abbrev components (_C : TransitionCocycle U) (M : Y.Modules) (j : ULift.{u} ι) : Y.Modules :=
  extendOpen (U j.down) M

/-- The failure of a family to change by the transition functions from `k` to `j`. -/
def transition (j k : ι) : ∏ᶜ C.components M ⟶ extendOpen (U j ⊓ U k) M :=
  Pi.π (C.components M) ⟨k⟩ ≫ extendMap inf_le_right _ ≫ smulOpen _ _ (C.g j k) -
    Pi.π (C.components M) ⟨j⟩ ≫ extendMap inf_le_left _

/-- The targets of the conditions on a family. -/
abbrev conditions (_C : TransitionCocycle U) (M : Y.Modules) (p : ULift.{u} (ι × ι)) : Y.Modules :=
  extendOpen (U p.down.1 ⊓ U p.down.2) M

/-- The failures of a family to change by the transition functions. -/
def transitions : ∏ᶜ C.components M ⟶ ∏ᶜ C.conditions M :=
  Pi.lift fun p ↦ C.transition M p.down.1 p.down.2

/-- The twist of a module: the families changing by the transition functions. -/
abbrev twistModule : Y.Modules :=
  kernel (C.transitions M)

/-- The twist of the structure sheaf. -/
abbrev module : Y.Modules :=
  C.twistModule (functionsModule Y)

theorem transitions_π (p : ULift.{u} (ι × ι)) :
    C.transitions M ≫ Pi.π (C.conditions M) p = C.transition M p.down.1 p.down.2 := by
  simp [transitions]

variable {C M}

/-- The component on the open `j` of a section. -/
def coordinate {W : Y.Opens} (σ : Γ(C.twistModule M, W)) (j : ι) : Γ(M, U j ⊓ W) :=
  extendEquiv (U j) M W ((kernel.ι (C.transitions M) ≫ Pi.π (C.components M) ⟨j⟩).app W σ)

/-- A section is determined by its components. -/
theorem coordinate_ext {W : Y.Opens} {σ τ : Γ(C.twistModule M, W)}
    (h : ∀ j, coordinate σ j = coordinate τ j) : σ = τ := by
  apply app_injective_of_mono (kernel.ι (C.transitions M)) W
  apply (ConcreteCategory.bijective_of_isIso
    (PreservesProduct.iso (openSectionsFunctor W) (C.components M)).hom).injective
  apply (Concrete.productEquiv _).injective
  funext j
  rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
  refine (congr($(piComparison_comp_π (openSectionsFunctor W) (C.components M) j) _)).trans
    (Eq.trans ?_
      (congr($(piComparison_comp_π (openSectionsFunctor W) (C.components M) j) _)).symm)
  exact (extendEquiv (U j.down) M W).injective (h j.down)

theorem coordinate_res {W W' : Y.Opens} (hW : W' ≤ W) (σ : Γ(C.twistModule M, W)) (j : ι) :
    coordinate ((C.twistModule M).res hW σ) j =
      M.res (inf_le_inf_left (U j) hW) (coordinate σ j) := by
  rw [coordinate, ← res_app, extendEquiv_res]
  rfl

theorem coordinate_smul {W : Y.Opens} (r : Γ(Y, W)) (σ : Γ(C.twistModule M, W)) (j : ι) :
    coordinate (r • σ) j = Y.presheaf.map (homOfLE (inf_le_right : U j ⊓ W ≤ W)).op r •
      coordinate σ j := by
  rw [coordinate, Hom.app_smul, extendEquiv_smul]
  rfl

theorem coordinate_add {W : Y.Opens} (σ τ : Γ(C.twistModule M, W)) (j : ι) :
    coordinate (σ + τ) j = coordinate σ j + coordinate τ j := by
  simp only [coordinate, map_add]

theorem coordinate_zero {W : Y.Opens} (j : ι) :
    coordinate (0 : Γ(C.twistModule M, W)) j = 0 := by
  simp only [coordinate, map_zero]

/-- The value of a condition on a family. -/
theorem extendEquiv_transition {W : Y.Opens} (x : Γ(∏ᶜ C.components M, W)) (j k : ι) :
    extendEquiv (U j ⊓ U k) M W ((C.transition M j k).app W x) =
      Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ⊓ W ≤ U j ⊓ U k)).op (C.g j k) •
        M.res (inf_le_inf_right W inf_le_right)
          (extendEquiv (U k) M W ((Pi.π (C.components M) ⟨k⟩).app W x)) -
      M.res (inf_le_inf_right W inf_le_left)
        (extendEquiv (U j) M W ((Pi.π (C.components M) ⟨j⟩).app W x)) := by
  simp only [transition, Hom.sub_app, AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply,
    map_sub, Hom.comp_app, ConcreteCategory.comp_apply]
  rw [extendEquiv_smulOpen, extendEquiv_map, extendEquiv_map]

/-- The components of a section change by the transition functions. -/
theorem coordinate_transition {W : Y.Opens} (σ : Γ(C.twistModule M, W)) (j k : ι) :
    Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ⊓ W ≤ U j ⊓ U k)).op (C.g j k) •
        M.res (inf_le_inf_right W inf_le_right) (coordinate σ k) =
      M.res (inf_le_inf_right W inf_le_left) (coordinate σ j) := by
  have h : (C.transition M j k).app W ((kernel.ι (C.transitions M)).app W σ) = 0 := by
    have h0 : kernel.ι (C.transitions M) ≫ C.transition M j k = 0 := by
      have e : C.transitions M ≫ Pi.π (C.conditions M) ⟨(j, k)⟩ = C.transition M j k :=
        C.transitions_π M ⟨(j, k)⟩
      rw [← e, ← Category.assoc, kernel.condition, zero_comp]
    exact congr(($h0).app W σ)
  have h' := extendEquiv_transition ((kernel.ι (C.transitions M)).app W σ) j k
  rw [h, map_zero] at h'
  exact sub_eq_zero.mp h'.symm

/-- The transition of components on any open inside the domains. -/
theorem res_coordinate {W V : Y.Opens} (σ : Γ(C.twistModule M, W)) {j k : ι}
    (hj : V ≤ U j ⊓ W) (hk : V ≤ U k ⊓ W) :
    M.res hj (coordinate σ j) = Y.presheaf.map
      (homOfLE (le_inf (hj.trans inf_le_left) (hk.trans inf_le_left))).op (C.g j k) •
        M.res hk (coordinate σ k) := by
  have h := congrArg (M.res (le_inf (le_inf (hj.trans inf_le_left) (hk.trans inf_le_left))
    (hj.trans inf_le_right) : V ≤ U j ⊓ U k ⊓ W)) (coordinate_transition σ j k)
  simp only [res_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp] at h
  exact h.symm

/-- A family changing by the transition functions is the family of components of a section. -/
theorem exists_coordinate_eq {W : Y.Opens} (f : ∀ j, Γ(M, U j ⊓ W))
    (hf : ∀ j k, Y.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ⊓ W ≤ U j ⊓ U k)).op (C.g j k) •
        M.res (inf_le_inf_right W inf_le_right) (f k) =
      M.res (inf_le_inf_right W inf_le_left) (f j)) :
    ∃ σ : Γ(C.twistModule M, W), ∀ j, coordinate σ j = f j := by
  let x : Γ(∏ᶜ C.components M, W) :=
    (PreservesProduct.iso (openSectionsFunctor W) (C.components M)).inv
      ((Concrete.productEquiv _).symm fun j ↦ (extendEquiv (U j.down) M W).symm (f j.down))
  have hx (j : ι) : extendEquiv (U j) M W ((Pi.π (C.components M) ⟨j⟩).app W x) = f j := by
    have h : (Pi.π (C.components M) ⟨j⟩).app W x = (extendEquiv (U j) M W).symm (f j) := by
      refine Eq.trans
        (congr($(piComparison_comp_π (openSectionsFunctor W) (C.components M) ⟨j⟩) x)).symm ?_
      show Pi.π (fun j ↦ (openSectionsFunctor W).obj (C.components M j)) ⟨j⟩
        ((PreservesProduct.iso (openSectionsFunctor W) (C.components M)).hom
        ((PreservesProduct.iso (openSectionsFunctor W) (C.components M)).inv _)) = _
      rw [Iso.inv_hom_id_apply]
      exact Concrete.productEquiv_symm_apply_π _ _ _
    rw [h, AddEquiv.apply_symm_apply]
  have hzero : (C.transitions M).app W x = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      (PreservesProduct.iso (openSectionsFunctor W) (C.conditions M)).hom).injective
    apply (Concrete.productEquiv _).injective
    funext p
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply, map_zero, map_zero]
    refine (congr($(piComparison_comp_π (openSectionsFunctor W) (C.conditions M) p) _)).trans ?_
    show (C.transitions M ≫ Pi.π (C.conditions M) p).app W x = 0
    rw [C.transitions_π M p]
    apply (extendEquiv _ M W).injective
    rw [map_zero]
    refine (extendEquiv_transition x p.down.1 p.down.2).trans ?_
    rw [hx, hx, hf, sub_self]
  obtain ⟨σ, hσ⟩ := exists_app_eq_of_exact (S := ShortComplex.mk _ _ (kernel.condition
    (C.transitions M))) (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) W x hzero
  refine ⟨σ, fun j ↦ ?_⟩
  rw [coordinate, Hom.comp_app, ConcreteCategory.comp_apply,
    show (kernel.ι (C.transitions M)).app W σ = x from hσ]
  exact hx j

variable (C) in
/-- Inside `U j` the component `j` of a section may be prescribed. -/
theorem exists_res_coordinate_eq {W : Y.Opens} {j : ι} (hW : W ≤ U j) (x : Γ(M, W)) :
    ∃ σ : Γ(C.twistModule M, W), M.res (le_inf hW le_rfl) (coordinate σ j) = x ∧
      ∀ k, coordinate σ k = Y.presheaf.map (homOfLE (inf_le_inf_left (U k) hW)).op (C.g k j) •
        M.res inf_le_right x := by
  obtain ⟨σ, hσ⟩ := exists_coordinate_eq (C := C) (W := W)
    (fun k ↦ Y.presheaf.map (homOfLE (inf_le_inf_left (U k) hW)).op (C.g k j) •
      M.res inf_le_right x) fun i k ↦ by
    have h := C.mul_res (W := U i ⊓ U k ⊓ W) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans hW) (l := j)
    simp only [res_smul, smul_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp]
    exact congrArg (· • M.res inf_le_right x) h
  refine ⟨σ, ?_, hσ⟩
  rw [hσ, C.self, map_one, one_smul, res_res]
  exact res_self _

/-- Inside `U j` a section is determined by its component `j`. -/
theorem eq_of_res_coordinate_eq {W : Y.Opens} {j : ι} (hW : W ≤ U j)
    {σ τ : Γ(C.twistModule M, W)}
    (h : M.res (le_inf hW le_rfl) (coordinate σ j) = M.res (le_inf hW le_rfl) (coordinate τ j)) :
    σ = τ :=
  coordinate_ext fun k ↦ by
    have hk : U k ⊓ W ≤ U j ⊓ W := le_inf (inf_le_right.trans hW) inf_le_right
    rw [← res_self (coordinate σ k), ← res_self (coordinate τ k), res_coordinate σ le_rfl hk,
      res_coordinate τ le_rfl hk]
    have h' := congrArg (M.res (inf_le_right : U k ⊓ W ≤ W)) h
    rw [res_res, res_res] at h'
    exact congrArg (_ • ·) h'

section Map

variable {N : Y.Modules}

variable (C) in
/-- The conditions on families commute with maps of modules. -/
theorem transition_naturality (φ : M ⟶ N) (j k : ι) :
    Limits.Pi.map (fun i : ULift.{u} ι ↦ extendOpenMap (U i.down) φ) ≫ C.transition N j k =
      C.transition M j k ≫ extendOpenMap (U j ⊓ U k) φ := by
  refine extendOpen_hom_ext fun W x ↦ ?_
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    extendEquiv_transition, extendEquiv_extendOpenMap, extendEquiv_transition]
  have hπ (i : ι) : extendEquiv (U i) N W ((Pi.π (C.components N) ⟨i⟩).app W
      ((Limits.Pi.map fun i : ULift.{u} ι ↦ extendOpenMap (U i.down) φ).app W x)) =
        φ.app _ (extendEquiv (U i) M W ((Pi.π (C.components M) ⟨i⟩).app W x)) := by
    refine Eq.trans ?_ (extendEquiv_extendOpenMap (U i) φ _)
    congr 1
    exact congr(($(Pi.map_π (fun i : ULift.{u} ι ↦ extendOpenMap (U i.down) φ) ⟨i⟩)).app W x)
  rw [hπ, hπ, map_sub, Hom.app_smul, res_app, res_app]

/-- The twist of a map. -/
def twistMap (φ : M ⟶ N) : C.twistModule M ⟶ C.twistModule N :=
  kernel.map _ _ (Limits.Pi.map fun i : ULift.{u} ι ↦ extendOpenMap (U i.down) φ)
    (Limits.Pi.map fun p : ULift.{u} (ι × ι) ↦ extendOpenMap (U p.down.1 ⊓ U p.down.2) φ)
    (Limits.Pi.hom_ext _ _ fun p ↦ by
      rw [Category.assoc, Category.assoc, Pi.map_π, C.transitions_π N p,
        C.transition_naturality φ, ← Category.assoc, C.transitions_π M p])

theorem coordinate_twistMap (φ : M ⟶ N) {W : Y.Opens} (σ : Γ(C.twistModule M, W)) (j : ι) :
    coordinate ((C.twistMap φ).app W σ) j = φ.app _ (coordinate σ j) := by
  refine Eq.trans ?_ (extendEquiv_extendOpenMap (U j) φ _)
  rw [coordinate]
  congr 1
  have h : C.twistMap φ ≫ kernel.ι (C.transitions N) ≫ Pi.π (C.components N) ⟨j⟩ =
      (kernel.ι (C.transitions M) ≫ Pi.π (C.components M) ⟨j⟩) ≫ extendOpenMap (U j) φ := by
    rw [twistMap, kernel.lift_ι_assoc, Category.assoc, Pi.map_π, Category.assoc]
  exact congr(($h).app W σ)

/-- The twist of a short complex. -/
abbrev twistComplex (C : TransitionCocycle U) (S : ShortComplex Y.Modules) :
    ShortComplex Y.Modules :=
  ShortComplex.mk (C.twistMap S.f) (C.twistMap S.g) <| hom_ext _ _ fun W ↦ by
    ext σ
    refine coordinate_ext fun j ↦ ?_
    rw [Hom.comp_app, ConcreteCategory.comp_apply, coordinate_twistMap, coordinate_twistMap]
    refine (congr(($(S.zero)).app (U j ⊓ W) (coordinate σ j))).trans ?_
    exact (coordinate_zero j).symm

/-- Twisting is exact. -/
theorem shortExact_twist (hU : ⨆ j, U j = ⊤) {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (C.twistComplex S).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hinj (W : Y.Opens) : Function.Injective ((C.twistMap S.f).app W) := fun σ τ h ↦
    coordinate_ext fun j ↦ app_injective_of_mono S.f (U j ⊓ W) <| by
      rw [← coordinate_twistMap, ← coordinate_twistMap, h]
  refine { exact := exact_of_locally_exact _ fun W σ hσ x hx ↦ ?_, mono_f := ?_, epi_g := ?_ }
  · have hj (j : ι) : ∃ y, S.f.app (U j ⊓ W) y = coordinate σ j :=
      exists_app_eq_of_exact hS.exact _ _ <| by
        rw [← coordinate_twistMap, show (C.twistMap S.g).app W σ = 0 from hσ, coordinate_zero]
    choose y hy using hj
    obtain ⟨τ, hτ⟩ := exists_coordinate_eq (C := C) y fun j k ↦ app_injective_of_mono S.f _ <| by
      rw [Hom.app_smul, ← res_app, ← res_app, hy, hy, coordinate_transition]
    refine ⟨W, le_rfl, hx, τ, coordinate_ext fun j ↦ ?_⟩
    rw [coordinate_twistMap, hτ, hy, res_self]
  · refine Preadditive.mono_of_cancel_zero _ fun {P} ψ hψ ↦ hom_ext _ _ fun W ↦ ?_
    ext s
    exact hinj W ((congr(($hψ).app W s)).trans (map_zero _).symm)
  · refine epi_of_locally_surjective _ fun W σ x hx ↦ ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (show x ∈ (⊤ : Y.Opens) from trivial))
    obtain ⟨V, hV, hxV, y, hy⟩ := exists_app_eq_res_of_epi S.g (coordinate σ j) x ⟨hj, hx⟩
    obtain ⟨τ, hτ, -⟩ := C.exists_res_coordinate_eq (hV.trans inf_le_left) y
    refine ⟨V, hV.trans inf_le_right, hxV, τ, eq_of_res_coordinate_eq (hV.trans inf_le_left) ?_⟩
    rw [coordinate_twistMap, res_app, hτ, hy, coordinate_res, res_res]

end Map

/-- Twisting by a cocycle on a cover of finitely many opens keeps flasque modules flasque. -/
theorem isFlasque_twistModule [Finite ι] (hU : ⨆ j, U j = ⊤) (hM : M.IsFlasque) :
    (C.twistModule M).IsFlasque := by
  classical
  intro W W' hle σ
  let F : TopCat.Sheaf Ab Y := ⟨_, (C.twistModule M).isSheaf⟩
  have := Fintype.ofFinite ι
  -- extend step by step over the opens
  suffices key : ∀ s : Finset ι, ∃ τ : Γ(C.twistModule M, W' ⊔ (s.sup U ⊓ W)),
      (C.twistModule M).res le_sup_left τ = σ by
    obtain ⟨τ, hτ⟩ := key Finset.univ
    have hW : W ≤ W' ⊔ (Finset.univ.sup U ⊓ W) :=
      le_sup_of_le_right (le_inf ((le_top.trans hU.ge).trans (by simp [Finset.sup_univ_eq_iSup]))
        le_rfl)
    refine ⟨(C.twistModule M).res hW τ, ?_⟩
    show (C.twistModule M).res hle _ = σ
    rw [res_res, ← hτ]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : W' ⊔ ((∅ : Finset ι).sup U ⊓ W) ≤ W' := by simp
    exact ⟨(C.twistModule M).res he σ, (res_res _ _ σ).trans (res_self σ)⟩
  | insert j s hjs ih =>
    set A := W' ⊔ (s.sup U ⊓ W) with hA
    obtain ⟨τ, hτ⟩ := ih
    let B := U j ⊓ W
    obtain ⟨y, hy⟩ := hM (inf_le_right : A ⊓ B ≤ B)
      (M.res (le_inf (inf_le_right.trans inf_le_left) inf_le_left) (coordinate τ j))
    obtain ⟨υ, hυ, -⟩ := C.exists_res_coordinate_eq (inf_le_left : B ≤ U j) y
    have hagree : (C.twistModule M).res (inf_le_left : A ⊓ B ≤ A) τ =
        (C.twistModule M).res inf_le_right υ :=
      eq_of_res_coordinate_eq (inf_le_right.trans inf_le_left) <| by
        have h := congrArg (M.res (inf_le_right : A ⊓ B ≤ B)) hυ
        rw [res_res] at h
        rw [coordinate_res, coordinate_res, res_res, res_res, h]
        exact hy.symm
    obtain ⟨ρ, ⟨hρ, -⟩, -⟩ := exists_app_eq_glue A B τ υ hagree
    have hle' : W' ⊔ ((insert j s).sup U ⊓ W) ≤ A ⊔ B := by
      rw [Finset.sup_insert, inf_sup_right, hA]
      exact sup_le (le_sup_of_le_left le_sup_left)
        (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
    refine ⟨(C.twistModule M).res hle' ρ, ?_⟩
    rw [res_res, ← hτ, ← hρ, res_res]

variable (C)

theorem exists_generator (j : ι) : ∃ e : Γ(C.module, U j), ∀ k, coordinate e k = C.g k j :=
  exists_coordinate_eq (fun k ↦ (show Γ(functionsModule Y, U k ⊓ U j) from C.g k j))
    fun i k ↦ C.mul i k j

/-- The generator on the open `j`. -/
def generator (j : ι) : Γ(C.module, U j) :=
  (C.exists_generator j).choose

theorem coordinate_generator (j k : ι) : coordinate (C.generator j) k = C.g k j :=
  (C.exists_generator j).choose_spec k

/-- On each open the twist of the structure sheaf is free on the generator. -/
theorem bijective_smul_generator {W : Y.Opens} {j : ι} (hW : W ≤ U j) :
    Function.Bijective fun r : Γ(Y, W) ↦ r • C.module.res hW (C.generator j) := by
  have hc (r : Γ(Y, W)) : (functionsModule Y).res (le_inf hW le_rfl)
      (coordinate (r • C.module.res hW (C.generator j)) j) = r := by
    rw [coordinate_smul, coordinate_res, coordinate_generator, C.self, res_smul, res_res]
    show toFunctions (_ • _) = r
    rw [toFunctions_smul, toFunctions_res, map_one, mul_one, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, homOfLE_comp,
      show homOfLE ((le_inf hW le_rfl).trans inf_le_right) = 𝟙 W from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun r r' h ↦ ?_, fun σ ↦ ⟨_, eq_of_res_coordinate_eq hW (hc _)⟩⟩
  rw [← hc r, ← hc r', show r • C.module.res hW (C.generator j) = r' • _ from h]

/-- The generators change by the transition functions. -/
theorem res_generator {W : Y.Opens} {j l : ι} (hj : W ≤ U j) (hl : W ≤ U l) :
    C.module.res hl (C.generator l) =
      Y.presheaf.map (homOfLE (le_inf hj hl)).op (C.g j l) •
        C.module.res hj (C.generator j) := by
  refine eq_of_res_coordinate_eq hj ?_
  rw [coordinate_smul, coordinate_res, coordinate_res, coordinate_generator, coordinate_generator,
    C.self, res_smul, res_res, res_res]
  show toFunctions _ = toFunctions (_ • _)
  rw [toFunctions_smul, toFunctions_res, toFunctions_res, map_one, mul_one]
  simp only [toFunctions, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp]

/-- A section of the twist of the structure sheaf is its component times the generator. -/
theorem res_eq_coordinate_smul_generator {W : Y.Opens} (σ : Γ(C.module, W)) (j : ι) :
    C.module.res (inf_le_right : U j ⊓ W ≤ W) σ =
      toFunctions (coordinate σ j) • C.module.res inf_le_left (C.generator j) := by
  refine eq_of_res_coordinate_eq inf_le_left ?_
  rw [coordinate_smul, coordinate_res, coordinate_res, coordinate_generator, C.self, res_smul,
    res_res, res_res]
  show toFunctions _ = toFunctions (_ • _)
  rw [toFunctions_smul, toFunctions_res, toFunctions_res, map_one, mul_one]
  simp only [toFunctions, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp]

/-- Sections `t j` that change as the generators do are the values of a map on the generators,
when the opens cover. -/
theorem exists_hom (hU : ⨆ j, U j = ⊤) {M : Y.Modules} (t : ∀ j, Γ(M, U j))
    (ht : ∀ j l, M.res (inf_le_right : U j ⊓ U l ≤ U l) (t l) =
      C.g j l • M.res (inf_le_left : U j ⊓ U l ≤ U j) (t j)) :
    ∃ φ : C.module ⟶ M, ∀ j, φ.app (U j) (C.generator j) = t j := by
  let F : TopCat.Sheaf Ab Y := ⟨_, M.isSheaf⟩
  have hcov (W : Y.Opens) : W ≤ ⨆ j, U j ⊓ W := by
    rw [← iSup_inf_eq, hU, top_inf_eq]
  let val {W : Y.Opens} (σ : Γ(C.module, W)) (j : ι) : Γ(M, U j ⊓ W) :=
    toFunctions (coordinate σ j) • M.res inf_le_left (t j)
  have hval {W : Y.Opens} (σ : Γ(C.module, W)) (j l : ι) {V : Y.Opens} (hj : V ≤ U j ⊓ W)
      (hl : V ≤ U l ⊓ W) : M.res hj (val σ j) = M.res hl (val σ l) := by
    have hjl : V ≤ U j ⊓ U l := le_inf (hj.trans inf_le_left) (hl.trans inf_le_left)
    have hc := congrArg toFunctions (res_coordinate σ hj hl)
    rw [toFunctions_smul, toFunctions_res, toFunctions_res] at hc
    have htl : M.res (hl.trans inf_le_left) (t l) =
        Y.presheaf.map (homOfLE hjl).op (C.g j l) • M.res (hj.trans inf_le_left) (t j) := by
      rw [← res_res inf_le_right hjl, ht, res_smul, res_res]
    simp only [val, res_smul, res_res]
    rw [htl, hc, smul_smul, mul_comm]
  have hex {W : Y.Opens} (σ : Γ(C.module, W)) :
      ∃! s : Γ(M, W), ∀ j, M.res inf_le_right s = val σ j :=
    F.existsUnique_gluing' (fun j ↦ U j ⊓ W) W (fun j ↦ homOfLE inf_le_right) (hcov W) (val σ)
      fun j l ↦ hval σ j l inf_le_left inf_le_right
  choose s hs huniq using fun (W : Y.Opens) (σ : Γ(C.module, W)) ↦ hex σ
  let φ : C.module ⟶ M := homOfSections
    (fun W ↦ AddMonoidHom.mk' (s W) fun σ σ' ↦ (huniq W (σ + σ') _ fun j ↦ by
      simp only [map_add, hs, val, ← add_smul, coordinate_add]).symm)
    (fun {W V} h σ ↦ (huniq V (C.module.res h σ) _ fun j ↦ by
      show M.res inf_le_right (M.res h (s W σ)) = _
      rw [res_res, ← res_res inf_le_right (inf_le_inf_left (U j) h), hs]
      simp only [val, res_smul, res_res, coordinate_res, toFunctions_res]).symm)
    fun W r σ ↦ (huniq W (r • σ) _ fun j ↦ by
      show M.res inf_le_right (r • s W σ) = _
      rw [res_smul, hs]
      simp only [val, coordinate_smul, toFunctions_smul, mul_smul]).symm
  refine ⟨φ, fun j ↦ (huniq (U j) (C.generator j) _ fun l ↦ ?_).symm⟩
  show M.res inf_le_right (t j) = _
  simp only [val, coordinate_generator]
  exact ht l j

/-- Maps out of the twist of the structure sheaf agree if they agree on the generators. -/
theorem hom_ext_generator (hU : ⨆ j, U j = ⊤) {M : Y.Modules} {φ ψ : C.module ⟶ M}
    (h : ∀ j, φ.app (U j) (C.generator j) = ψ.app (U j) (C.generator j)) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext σ
  let F : TopCat.Sheaf Ab Y := ⟨_, M.isSheaf⟩
  refine F.eq_of_locally_eq' (fun j ↦ U j ⊓ W) W (fun j ↦ homOfLE inf_le_right) ?_ _ _ fun j ↦ ?_
  · rw [← iSup_inf_eq, hU, top_inf_eq]
  · show M.res inf_le_right (φ.app W σ) = M.res inf_le_right (ψ.app W σ)
    rw [res_app, res_app, C.res_eq_coordinate_smul_generator σ j, Hom.app_smul, Hom.app_smul,
      ← res_app, ← res_app, h]

/-- On a separated scheme the module of affine opens, finitely many, is quasi-coherent. -/
theorem isQuasicoherent_module [Y.IsSeparated] [Finite ι] (hU : ∀ j, IsAffineOpen (U j)) :
    C.module.IsQuasicoherent := by
  have haff {V : Y.Opens} (hV : IsAffineOpen V) : QuasiCompact V.ι := by
    have : IsAffine V := hV
    have : IsAffineHom V.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
      (W' := @IsSeparated) V.ι (terminal.from Y) inferInstance inferInstance
    infer_instance
  have (j : ULift.{u} ι) : (C.components (functionsModule Y) j).IsQuasicoherent :=
    have := haff (hU j.down)
    isQuasicoherent_extendOpen _ _
  have (p : ULift.{u} (ι × ι)) : (C.conditions (functionsModule Y) p).IsQuasicoherent :=
    have := haff ((hU p.down.1).inf (hU p.down.2))
    isQuasicoherent_extendOpen _ _
  have := isQuasicoherent_pi (C.components (functionsModule Y))
  have := isQuasicoherent_pi (C.conditions (functionsModule Y))
  exact isQuasicoherent_kernel (C.transitions (functionsModule Y))

/-- On each open the sections are finitely generated. -/
theorem finite_sections (j : ι) : Module.Finite Γ(Y, U j) Γ(C.module, U j) :=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton _ _ (C.module.res le_rfl (C.generator j)))
    (C.bijective_smul_generator le_rfl).2

end TransitionCocycle

end AlgebraicGeometry
