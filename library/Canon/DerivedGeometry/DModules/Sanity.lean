import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOffBoundary
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.SectionsHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.DerivedGeometry.OperatorsNotQuasicoherent
import Canon.Lemmas.DerivedGeometry.QuasicoherentColimits
import Canon.Lemmas.QuantumAffine.LogDerivation
import Canon.Lemmas.SatakeTheory.DModuleFoundations.Generation
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for quasi-coherent D-modules

A `D_X`-module is quasi-coherent when on affine opens its sections over `D(g)` are those over the
whole with `g` inverted. Direct sums, kernels and cokernels of quasi-coherent D-modules are
quasi-coherent, and so is `D_X` on a smooth scheme, but not the D-module of the functions on the
affine line supported in the punctured line.

On a smooth scheme over a field of characteristic zero maps of D-modules are the `O_X`-linear maps
that commute with the vector fields, so maps from `O_X` are the horizontal sections. On an affine
one they are the maps of global sections. On an irreducible one `O_X` is a simple object.
-/

namespace DerivedGeometry.DModuleTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- A `D_X`-module is quasi-coherent when on every affine open `U` its sections over `D(g)` are its
sections over `U` with `g` inverted. -/
theorem isQuasicoherentDModule_iff (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    isQuasicoherentDModule X M ↔ ∀ U : X.left.Opens, IsAffineOpen U → ∀ g : Γ(X.left, U),
      (∀ s : M.val.obj (op (X.left.basicOpen g)), ∃ (n : ℕ) (t : M.val.obj (op U)),
        M.val.map (homOfLE (X.left.basicOpen_le g)).op t = (show
          (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g)) from
            mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ n)) • s) ∧
      ∀ t : M.val.obj (op U), M.val.map (homOfLE (X.left.basicOpen_le g)).op t = 0 →
        ∃ n : ℕ,
          (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U (g ^ n)) • t = 0 :=
  (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn ((forgetAction X).obj M)).trans
    ⟨fun h U hU g => ⟨(h U hU).exists_lift g, (h U hU).exists_torsion g⟩,
      fun h U hU => ⟨fun g => (h U hU g).1, fun g => (h U hU g).2⟩⟩

/-- On an affine open a section of a D-module over `D(g)` extends after multiplication by a power of
`g`. -/
theorem exists_map_eq_pow_smul (M : DModule X) {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (s : Γ(DModule.toModules X M, X.left.basicOpen g)) :
    ∃ (n : ℕ) (t : Γ(DModule.toModules X M, U)),
      (DModule.toModules X M).presheaf.map (homOfLE (X.left.basicOpen_le g)).op t =
        restrictSections X (X.left.basicOpen_le g) g ^ n • s :=
  have : (DModule.toModules X M).IsQuasicoherent := M.property
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen hU).exists_lift g s

/-- On an affine open a section of a D-module that vanishes on `D(g)` is killed by a power of
`g`. -/
theorem exists_pow_smul_eq_zero (M : DModule X) {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (t : Γ(DModule.toModules X M, U))
    (ht : (DModule.toModules X M).presheaf.map (homOfLE (X.left.basicOpen_le g)).op t = 0) :
    ∃ n : ℕ, g ^ n • t = 0 :=
  have : (DModule.toModules X M).IsQuasicoherent := M.property
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen hU).exists_torsion g t ht

/-- Direct sums of quasi-coherent D-modules are quasi-coherent. -/
theorem isQuasicoherentDModule_sigma {J : Type u}
    (F : J → SheafOfModules.{u} (differentialOperatorSheaf X))
    (hF : ∀ j, isQuasicoherentDModule X (F j)) : isQuasicoherentDModule X (∐ F) :=
  have := isClosedUnderColimitsOfShape_isQuasicoherentDModule X (Discrete J)
  (isQuasicoherentDModule X).prop_colimit _ fun j => hF j.as

/-- Kernels and cokernels of maps of quasi-coherent D-modules are quasi-coherent. -/
theorem isQuasicoherentDModule_kernel_cokernel
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N) :
    isQuasicoherentDModule X (kernel f) ∧ isQuasicoherentDModule X (cokernel f) :=
  ⟨ClassicalLanglands.isQuasicoherentDModule_kernel f hM hN,
    ClassicalLanglands.isQuasicoherentDModule_cokernel f hM hN⟩

/-- Maps of D-modules are determined by the underlying maps of `O_X`-modules. -/
theorem faithful_forgetAction : (forgetAction X).Faithful :=
  have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
  Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))

/-- The underlying `O_X`-module of `DModule.structureSheaf` is `O_X`. -/
theorem structureSheaf_forget :
    Nonempty ((forgetAction X).obj (DModule.structureSheaf X).obj ≅
      SheafOfModules.unit X.left.ringCatSheaf) :=
  ⟨forgetActionStructureModuleIso X⟩

section Maps

/-- Multiplication by a function, as a section of `D_X`. -/
def scalar (U : X.left.Opens) : Γ(X.left, U) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
  mulOn X U

variable {X}

/-- A section `m` is killed by the differential operators that kill the function `1`. -/
def IsKilledLikeOne (M : DModule X) (m : M.obj.val.obj (op ⊤)) : Prop :=
  ∀ (U : X.left.Opens) (P : (differentialOperatorSheaf X).obj.obj (op U)),
    P.1 ⟨U, le_rfl⟩ 1 = 0 → P • M.obj.val.map (homOfLE (le_top : U ≤ ⊤)).op m = 0

/-- An operator acts on the multiples of such a section through its values on functions. -/
theorem IsKilledLikeOne.smul_smul {M : DModule X} {m : M.obj.val.obj (op ⊤)}
    (hm : IsKilledLikeOne M m) (U : X.left.Opens)
    (P : (differentialOperatorSheaf X).obj.obj (op U)) (a : Γ(X.left, U)) :
    P • scalar X U a • M.obj.val.map (homOfLE (le_top : U ≤ ⊤)).op m =
      scalar X U (P.1 ⟨U, le_rfl⟩ a) • M.obj.val.map (homOfLE (le_top : U ≤ ⊤)).op m := by
  rw [← mul_smul, ← sub_eq_zero, ← sub_smul]
  refine hm U _ ?_
  change P.1 ⟨U, le_rfl⟩ (restrictSections X le_rfl a * 1) -
    restrictSections X le_rfl (P.1 ⟨U, le_rfl⟩ a) * 1 = 0
  rw [mul_one, mul_one, restrictSections_self, restrictSections_self, sub_self]

/-- The map `a ↦ a • m` from `O_X` to a D-module with a section `m` that is killed by the operators
that kill the function `1`. -/
def multiplesHom (M : DModule X) (m : M.obj.val.obj (op ⊤)) (hm : IsKilledLikeOne M m) :
    DModule.structureSheaf X ⟶ M :=
  ObjectProperty.homMk ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun a : Γ(X.left, U.unop) =>
            scalar X U.unop a • M.obj.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op m
          map_zero' := (congrArg (· • _) (map_zero (scalar X U.unop))).trans (zero_smul _ _)
          map_add' := fun a b =>
            (congrArg (· • _) (map_add (scalar X U.unop) a b)).trans (add_smul _ _ _) }
      naturality := fun U V i => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : Γ(X.left, U.unop)) => ?_)
        have h : (differentialOperatorSheaf X).obj.map i (scalar X U.unop a) =
            scalar X V.unop (restrictSections X i.unop.le a) :=
          Subtype.ext (funext fun W => congrArg (Algebra.lsmul k k Γ(X.left, W.1))
            (restrictSections_restrictSections X i.unop.le W.2 a).symm)
        have h' : M.obj.val.map i (M.obj.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op m) =
            M.obj.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op m :=
          (ConcreteCategory.congr_hom
            (M.obj.val.presheaf.map_comp (homOfLE (le_top : U.unop ≤ ⊤)).op i) m).symm
        exact (congrArg₂ (fun (r : (differentialOperatorSheaf X).obj.obj V) (s : M.obj.val.obj V) =>
          r • s) h.symm h'.symm).trans ((M.obj.val.map i).hom.map_smul (scalar X U.unop a) _).symm }
    fun U P (a : Γ(X.left, U.unop)) => (hm.smul_smul U.unop P a).symm⟩

/-- Maps from `O_X` to a D-module are its sections that are killed by every differential operator
that kills the function `1`, so `O_X` is the quotient of `D_X` by these. -/
theorem isKilledLikeOne_iff_existsUnique_hom (M : DModule X) (m : M.obj.val.obj (op ⊤)) :
    IsKilledLikeOne M m ↔
      ∃! f : DModule.structureSheaf X ⟶ M, f.hom.val.app (op ⊤) (1 : Γ(X.left, ⊤)) = m := by
  have one (f : DModule.structureSheaf X ⟶ M) (U : X.left.Opens) :
      f.hom.val.app (op U) (1 : Γ(X.left, U)) = M.obj.val.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.hom.val.app (op ⊤) (1 : Γ(X.left, ⊤))) :=
    (congrArg (f.hom.val.app (op U)) (map_one (restrictSections X (le_top : U ≤ ⊤))).symm).trans
      (ConcreteCategory.congr_hom (f.hom.val.naturality (homOfLE (le_top : U ≤ ⊤)).op)
        (1 : Γ(X.left, ⊤)))
  constructor
  · intro hm
    have key (f : DModule.structureSheaf X ⟶ M)
        (hf : f.hom.val.app (op ⊤) (1 : Γ(X.left, ⊤)) = m) (U : X.left.Opens) (a : Γ(X.left, U)) :
        f.hom.val.app (op U) a =
          scalar X U a • M.obj.val.map (homOfLE (le_top : U ≤ ⊤)).op m := by
      have h : a = (scalar X U a).1 ⟨U, le_rfl⟩ 1 :=
        (restrictSections_self X U a).symm.trans (mul_one _).symm
      refine (congrArg (f.hom.val.app (op U)) h).trans
        (((f.hom.val.app (op U)).hom.map_smul (scalar X U a) (1 : Γ(X.left, U))).trans ?_)
      exact congrArg (scalar X U a • ·) ((one f U).trans (congrArg _ hf))
    have h1 : (multiplesHom M m hm).hom.val.app (op ⊤) (1 : Γ(X.left, ⊤)) = m :=
      (congrArg (· • _) (map_one (scalar X ⊤))).trans ((one_smul _ _).trans
        (ConcreteCategory.congr_hom (M.obj.val.presheaf.map_id (op ⊤)) m))
    refine ⟨multiplesHom M m hm, h1, fun f hf => ?_⟩
    refine ObjectProperty.hom_ext _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_))
    exact ModuleCat.hom_ext (LinearMap.ext fun a =>
      (key f hf U.unop a).trans (key _ h1 U.unop a).symm)
  · rintro ⟨f, rfl, -⟩ U P hP
    rw [← one f U]
    refine ((f.hom.val.app (op U)).hom.map_smul P (1 : Γ(X.left, U))).symm.trans ?_
    exact (congrArg (f.hom.val.app (op U)) hP).trans (map_zero _)

end Maps

section Smooth

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- `D_X` is a quasi-coherent D-module on a smooth scheme. -/
theorem isQuasicoherentDModule_unit :
    isQuasicoherentDModule X (SheafOfModules.unit (differentialOperatorSheaf X)) :=
  ClassicalLanglands.isQuasicoherentDModule_unit

variable {X}

/-- On a smooth scheme the maps from `O_X` to a D-module are its horizontal sections, those that the
vector fields kill. -/
theorem isHorizontalSection_iff_existsUnique_hom (M : DModule X) (m : M.obj.val.obj (op ⊤)) :
    ClassicalLanglands.IsHorizontalSection M.obj m ↔
      ∃! f : DModule.structureSheaf X ⟶ M, f.hom.val.app (op ⊤) (1 : Γ(X.left, ⊤)) = m := by
  rw [← isKilledLikeOne_iff_existsUnique_hom]
  refine ⟨fun hm U P hP => ?_, fun hm U θ => hm U θ.1 ?_⟩
  · have h := ClassicalLanglands.smul_smul_horizontal hm P 1
    rwa [map_one, one_smul, hP, map_zero, zero_smul] at h
  · simpa using θ.2 ⟨U, le_rfl⟩ 1 1

/-- On a smooth scheme the maps of D-modules are the `O_X`-linear maps that commute with the vector
fields, the operators that satisfy the Leibniz rule. -/
theorem existsUnique_hom_of_commute (M N : DModule X)
    (f : (forgetAction X).obj M.obj ⟶ (forgetAction X).obj N.obj)
    (hf : ∀ (U : X.left.Opens) (θ : (differentialOperatorSheaf X).obj.obj (op U)),
      (∀ (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)),
        θ.1 V (a * b) = a * θ.1 V b + b * θ.1 V a) →
      ∀ s : M.obj.val.obj (op U), f.app U (show M.obj.val.obj (op U) from θ • s) =
        θ • show N.obj.val.obj (op U) from f.app U s) :
    ∃! g : M ⟶ N, (forgetAction X).map g.hom = f := by
  obtain ⟨g, hg⟩ := ClassicalLanglands.exists_forgetAction_map_eq f fun U θ => hf U θ.1 θ.2
  have := faithful_forgetAction X
  exact ⟨ObjectProperty.homMk g, hg, fun g' hg' =>
    ObjectProperty.hom_ext _ ((forgetAction X).map_injective (hg'.trans hg.symm))⟩

/-- On a smooth affine scheme a map of D-modules is a `D(X)`-linear map of global sections. -/
theorem existsUnique_hom_of_isAffineOpen (hX : IsAffineOpen (⊤ : X.left.Opens)) (M N : DModule X)
    (φ : M.obj.val.obj (op ⊤) ⟶ N.obj.val.obj (op ⊤)) :
    ∃! f : M ⟶ N, f.hom.val.app (op ⊤) = φ := by
  obtain ⟨f, hf⟩ := ClassicalLanglands.exists_hom_app_eq_top hX M.property φ.hom
  refine ⟨ObjectProperty.homMk f, ModuleCat.hom_ext (LinearMap.ext hf), fun g hg => ?_⟩
  have : ((forgetAction X).obj M.obj).IsQuasicoherent := M.property
  have h := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M.obj) hX
  have e (t : M.obj.val.obj (op ⊤)) : g.hom.val.app (op ⊤) t = f.val.app (op ⊤) t :=
    (congrArg (fun ψ => ψ.hom t) hg).trans (hf t).symm
  have := faithful_forgetAction X
  exact ObjectProperty.hom_ext _ ((forgetAction X).map_injective
    (Scheme.Modules.hom_ext_of_sup_eq_top hX hX h h (sup_idem _) e e))

/-- On an affine open with coordinates the functions, if they form a domain, are a simple module
over the differential operators, as no ideal is stable under the vector fields. -/
theorem isSimpleModule_functions {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) [IsDomain Γ(X.left, U)] :
    letI := operatorAction X U
    IsSimpleModule ((differentialOperatorSheaf X).obj.obj (op U)) Γ(X.left, U) := by
  let := operatorAction X U
  have : Algebra.Smooth k Γ(X.left, U) := RingHom.smooth_algebraMap.1 ((RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _))
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  let I : Ideal Γ(X.left, U) :=
    { N.toAddSubmonoid with
      smul_mem' := fun a b hb => by
        have h := N.smul_mem (mulOn X U a) hb
        change restrictSections X le_rfl a * b ∈ N at h
        rwa [restrictSections_self] at h }
  rcases eq_or_ne I ⊥ with hI | hI
  · exact Or.inl ((Submodule.eq_bot_iff N).2 fun s hs => hI.le hs)
  have h : I = ⊤ := SatakeCategory.eq_top_of_derivation_mem I hI fun D a ha => by
    rw [c.derivation_eq_sum D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun i _ => I.smul_mem _ ?_
    have h := N.smul_mem ((differentialFrameOn X hU c).op i) ha
    change ((differentialFrameOn X hU c).op i).1 ⟨U, le_rfl⟩ a ∈ N at h
    rwa [differentialFrameOn_op_apply] at h
  exact Or.inr (eq_top_iff.2 fun s _ => h.ge (Submodule.mem_top (x := s)))

variable (X) in
/-- `O_X` is a simple D-module on an irreducible smooth scheme. -/
theorem simple_structureSheaf [IrreducibleSpace X.left] : Simple (DModule.structureSheaf X) := by
  have := Scheme.isDomain_stalk_of_smooth X.hom
  have : IsReduced X.left := isReduced_of_isReduced_stalk X.left
  have : IsIntegral X.left := isIntegral_of_irreducibleSpace_of_isReduced X.left
  choose U hxU hU n c using exists_isAffineOpen_coordinateSystem X
  have hnt (V : X.left.Opens) (hV : (V : Set X.left).Nonempty) :
      Nontrivial ((structureModule X).val.obj (op V)) :=
    have : Nonempty V := hV.to_subtype
    inferInstanceAs (Nontrivial Γ(X.left, V))
  refine (ClassicalLanglands.isSimpleDModule_of_cover (DModule.structureSheaf X).property (W := ⊤)
    U hU (fun _ => le_top) (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) (fun x _ => ?_)
    (fun x y _ _ => ⟨U x ⊓ U y, le_rfl, hnt _ (nonempty_preirreducible_inter (U x).isOpen
      (U y).isOpen ⟨x, hxU x⟩ ⟨y, hxU y⟩)⟩) ⟨Classical.arbitrary _, hnt _ ⟨_, hxU _⟩⟩
    fun N _ hN0 => ?_).2
  · have : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    have : IsDomain Γ(X.left, U x) := IsIntegral.component_integral (U x)
    exact isSimpleModule_functions (hU x) (c x).some
  · have hN : IsZero N := (IsZero.iff_id_eq_zero N).2 (SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun V => by
        ext s
        exact (hN0 V.unop le_top).elim _ _))
    exact ⟨fun f => hN.eq_of_src f 0, fun g => hN.eq_of_tgt g 0⟩

end Smooth

/-- A function on `U` is supported in `W` when it vanishes near every point of `U` outside `W`. -/
def IsSupportedIn (W : X.left.Opens) {U : X.left.Opens} (s : Γ(X.left, U)) : Prop :=
  ∀ x ∈ U, x ∉ W → ∃ V : X.left.Opens, x ∈ V ∧ ∃ h : V ≤ U, restrictSections X h s = 0

/-- The functions on `U` supported in `W`, stable under differential operators. -/
def supportedSubmodule (W U : X.left.Opens) :
    letI := operatorAction X U
    Submodule ((differentialOperatorSheaf X).obj.obj (op U)) Γ(X.left, U) :=
  letI := operatorAction X U
  { carrier := {s | IsSupportedIn X W s}
    add_mem' := fun {s t} hs ht x hx hW => by
      obtain ⟨V, hV, h, e⟩ := hs x hx hW
      obtain ⟨V', hV', h', e'⟩ := ht x hx hW
      refine ⟨V ⊓ V', ⟨hV, hV'⟩, inf_le_left.trans h, ?_⟩
      rw [map_add, ← restrictSections_restrictSections X h inf_le_left s,
        ← restrictSections_restrictSections X h' inf_le_right t, e, e']
      simp
    zero_mem' := fun x hx _ => ⟨U, hx, le_rfl, map_zero _⟩
    smul_mem' := fun P s hs x hx hW => by
      obtain ⟨V, hV, h, e⟩ := hs x hx hW
      refine ⟨V, hV, h, ?_⟩
      change restrictSections X h
        ((show differentialOperatorsOn X U from P).1 ⟨U, le_rfl⟩ s) = 0
      rw [(show differentialOperatorsOn X U from P).2.1 ⟨U, le_rfl⟩ ⟨V, h⟩ h, e, map_zero] }

/-- The sub-presheaf of `O_X` of the functions supported in `W`, a D-submodule. -/
def supportedPresheaf (W : X.left.Opens) :
    PresheafOfModules.{u} (differentialOperatorSheaf X).obj where
  obj U :=
    letI := operatorAction X U.unop
    ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) (supportedSubmodule X W U.unop)
  map {U V} i :=
    letI := operatorAction X U.unop
    letI := operatorAction X V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (ModuleCat.of ((differentialOperatorSheaf X).obj.obj V)
          (supportedSubmodule X W V.unop)))
      { toFun := fun s => ⟨restrictSections X i.unop.le s.1, fun x hx hW => by
          obtain ⟨T, hT, h, e⟩ := s.2 x (i.unop.le hx) hW
          refine ⟨T ⊓ V.unop, ⟨hT, hx⟩, inf_le_right, ?_⟩
          rw [restrictSections_restrictSections,
            ← restrictSections_restrictSections X h inf_le_left, e, map_zero]⟩
        map_add' := fun s t => Subtype.ext (map_add _ _ _)
        map_smul' := fun P s =>
          Subtype.ext (P.2.1 ⟨U.unop, le_rfl⟩ ⟨V.unop, i.unop.le⟩ i.unop.le s.1) }
  map_id U := by
    let := operatorAction X U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact restrictSections_self X U.unop s.1
  map_comp {U V T} f g := by
    let := operatorAction X U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact (restrictSections_restrictSections X f.unop.le g.unop.le s.1).symm

/-- The functions supported in `W`, as a sheaf of `D_X`-modules. -/
def supportedModule (W : X.left.Opens) : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := supportedPresheaf X W
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X.left.toTopCat)
      (supportedPresheaf X W).presheaf).2 fun ι U sf hsf => ?_
    obtain ⟨g, hg, huniq⟩ := X.left.sheaf.existsUnique_gluing U
      (fun i => Subtype.val (sf i : supportedSubmodule X W (U i)))
      (fun i j => congrArg Subtype.val (hsf i j))
    refine ⟨⟨g, fun x hx hW => ?_⟩, fun i => Subtype.ext (hg i),
      fun t ht => Subtype.ext (huniq t.1 fun i => congrArg Subtype.val (ht i))⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨V, hV, h, e⟩ := Subtype.property (sf i : supportedSubmodule X W (U i)) x hi hW
    refine ⟨V, hV, h.trans (le_iSup U i), ?_⟩
    exact ((restrictSections_restrictSections X (le_iSup U i) h g).symm.trans
      (congrArg (restrictSections X h) (hg i))).trans e

end

noncomputable section AffineLine

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open DifferentialOperatorSheafTests

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k]

/-- The punctured affine line. -/
abbrev puncturedLine : (specOver k k[X]).left.Opens :=
  (specOver k k[X]).left.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom X)

/-- The functions on the affine line supported in the punctured line form a `D`-module which is not
quasi-coherent: no power of `x` times the function `1` on the punctured line extends, as there are
no global sections. -/
theorem supportedModule_not_quasicoherent : ¬ isQuasicoherentDModule (specOver k k[X])
    (supportedModule (specOver k k[X]) (puncturedLine k)) := by
  intro h
  let p : PrimeSpectrum k[X] :=
    ⟨Ideal.span {(X : k[X])}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩
  have hW : puncturedLine k = PrimeSpectrum.basicOpen (X : k[X]) :=
    basicOpen_eq_of_affine (R := CommRingCat.of k[X]) X
  have hp : p ∉ puncturedLine k := by
    rw [hW]
    exact not_not.2 (Ideal.mem_span_singleton_self (X : k[X]))
  have hzero (s : supportedSubmodule (specOver k k[X]) (puncturedLine k) ⊤) : s = 0 := by
    obtain ⟨V, hpV, hV, e⟩ := s.2 p trivial hp
    have : Nonempty V := ⟨⟨p, hpV⟩⟩
    exact Subtype.ext (map_injective_of_isIntegral (Spec (CommRingCat.of k[X])) (homOfLE hV)
      (e.trans (map_zero (restrictSections (specOver k k[X]) hV)).symm))
  obtain ⟨n, t, ht⟩ := ((isQuasicoherentDModule_iff _ _).1 h ⊤
    (isAffineOpen_top (Spec (CommRingCat.of k[X])))
      ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom X)).1
    (show supportedSubmodule (specOver k k[X]) (puncturedLine k) (puncturedLine k) from
      ⟨1, fun x hx hx' => absurd hx hx'⟩)
  let q : puncturedLine k := ⟨⟨⊥, Ideal.isPrime_bot⟩, by
    rw [hW]
    exact fun h0 => X_ne_zero (Ideal.mem_bot.1 h0)⟩
  have : Nonempty (puncturedLine k) := ⟨q⟩
  have h0 : restrictSections (specOver k k[X]) le_rfl (restrictSections (specOver k k[X])
      ((specOver k k[X]).left.basicOpen_le _) _ ^ n) * 1 = restrictSections (specOver k k[X]) _ 0 :=
    (congrArg Subtype.val ((congrArg _ (hzero t)).symm.trans ht)).symm
  rw [restrictSections_self, mul_one, map_zero] at h0
  have : Nontrivial Γ((specOver k k[X]).left, puncturedLine k) :=
    Scheme.component_nontrivial (Spec (CommRingCat.of k[X])) (puncturedLine k)
  have hx : IsUnit (restrictSections (specOver k k[X]) ((specOver k k[X]).left.basicOpen_le _)
      ((Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom X)) :=
    (specOver k k[X]).left.toRingedSpace.isUnit_res_basicOpen _
  exact (hx.pow n).ne_zero h0

/-- `D_X` itself is not quasi-coherent on the affine line with nilpotent functions of unbounded
order at the origin: a vector field vanishes off the origin, but no power of the coordinate kills
it. -/
theorem unit_not_quasicoherent : ¬ isQuasicoherentDModule (specOver k (ThickLine k))
    (SheafOfModules.unit (differentialOperatorSheaf (specOver k (ThickLine k)))) := fun h => by
  obtain ⟨n, hn⟩ := ((isQuasicoherentDModule_iff _ _).1 h ⊤
    (isAffineOpen_top (Spec (CommRingCat.of (ThickLine k))))
      ((Scheme.ΓSpecIso (CommRingCat.of (ThickLine k))).inv.hom (thickCoordinate k))).2
    (derivationOperator (thickScaling k))
    (Internal.restrictOperators_thickScaling k
      (basicOpen_eq_of_affine (R := CommRingCat.of (ThickLine k)) (thickCoordinate k)).le)
  exact Internal.mulOn_pow_mul_thickScaling_ne_zero k n hn

/-- On the affine line `d/dx` acts on `O_X` by sending the function `x` to `1`. -/
theorem structureSheaf_derivative :
    (show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from
        derivationOperator (k := k) (A := k[X]) Polynomial.derivative') •
      (show (DModule.structureSheaf (specOver k k[X])).obj.val.obj (op ⊤) from
        (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom Polynomial.X) =
      (1 : Γ((specOver k k[X]).left, ⊤)) := by
  refine (derivationOperator_apply _ _).trans ?_
  simp

open LaurentPolynomial QuantumAffine in
/-- On the punctured line `t d/dt` acts on `O_X` by multiplying the function `tⁿ` by `n`. -/
theorem structureSheaf_euler (n : ℤ) :
    (show (differentialOperatorSheaf (specOver k k[T;T⁻¹])).obj.obj (op ⊤) from
        derivationOperator (logDerivation (Int.castAddHom k[T;T⁻¹]))) •
      (show (DModule.structureSheaf (specOver k k[T;T⁻¹])).obj.val.obj (op ⊤) from
        (Scheme.ΓSpecIso (CommRingCat.of k[T;T⁻¹])).inv.hom (T n)) =
      (Scheme.ΓSpecIso (CommRingCat.of k[T;T⁻¹])).inv.hom (n • T n) := by
  refine (derivationOperator_apply _ _).trans (congrArg _ ?_)
  rw [zsmul_eq_mul, mul_comm]
  exact logDerivation_single _ _ _

end AffineLine

end DerivedGeometry.DModuleTests
