import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.CurveBridge.PrincipalParts
import Canon.Lemmas.ClassicalLanglands.CurveBridge.TwoTermResolution
import Canon.Lemmas.ClassicalLanglands.FlasqueModules

/-!
# The first cohomology of a vector bundle on a curve as adele classes

On a smooth projective connected curve the constant sheaf of the generic fibre and the sheaf of
principal parts are flasque, so the first cohomology of a module `M` with frames is the cokernel
of `V → ⨁ₓ V / Mₓ`, that is the adeles modulo the bounded ones and the diagonal.

## Main definitions

* `CurveBridge.adeleParts`, `CurveBridge.adeleClass`, `CurveBridge.cohomologyOneEquiv`.

## Main results

* `CurveBridge.isFlasque_constantFamily`, `CurveBridge.isFlasque_partFamily`.
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

section

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (M : X.Modules)

/-- The constant sheaf of the generic fibre is flasque. -/
theorem isFlasque_constantFamily : (constantFamily M).sheaf.IsFlasque := by
  intro U V h (s : (constantFamily M).sections V)
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, Subtype.ext (funext fun x ↦ (hV.false x).elim)⟩
  obtain ⟨v, hv⟩ := exists_eq_of_mem_constantFamily M s
  exact ⟨(⟨fun _ ↦ v, fun _ _ ↦ rfl⟩ : (constantFamily M).sections U),
    Subtype.ext (funext fun x ↦ (hv x).symm)⟩

/-- The sheaf of principal parts is flasque. -/
theorem isFlasque_partFamily [NoetherianSpace X] : (partFamily M).sheaf.IsFlasque := by
  classical
  intro U V h (s : (partFamily M).sections V)
  let t : FamilySections (Part M) U := fun x ↦ if hx : x.1 ∈ V then s.1 ⟨x.1, hx⟩ else 0
  refine ⟨(⟨t, (s.2.image fun y : V ↦ (⟨y.1, h y.2⟩ : U)).subset fun x hx ↦ ?_⟩ :
    (partFamily M).sections U), Subtype.ext (funext fun x ↦ dif_pos x.2)⟩
  by_cases hxV : x.1 ∈ V
  · exact ⟨⟨x.1, hxV⟩, fun h0 ↦ hx ((dif_pos hxV).trans h0), rfl⟩
  · exact absurd (dif_neg hxV) hx

/-- The principal part at a point of a vector of the generic fibre. -/
abbrev toPart (x : X) (v : GenericFibre M) : Part M x :=
  Submodule.Quotient.mk v

/-- A vector has no principal part at a point exactly when it lies in the stalk. -/
theorem toPart_eq_zero_iff {x : X} {v : GenericFibre M} :
    toPart M x v = 0 ↔ v ∈ stalkSubgroup M x :=
  Submodule.Quotient.mk_eq_zero _

variable [NoetherianSpace X]

/-- The family of principal parts of vectors given at the closed points, almost all of which lie
in the stalks. -/
def closedPart (b : closedPoints X → GenericFibre M)
    (hb : {x : closedPoints X | b x ∉ stalkSubgroup M x.1}.Finite) : (partFamily M).sections ⊤ :=
  haveI := Classical.propDecidable
  ⟨fun x ↦ if hx : IsClosed ({x.1} : Set X) then toPart M x.1 (b ⟨x.1, hx⟩) else 0,
    (hb.image fun y : closedPoints X ↦ (⟨y.1, trivial⟩ : (⊤ : X.Opens))).subset fun x hx ↦ by
      by_cases hcl : IsClosed ({x.1} : Set X)
      · exact ⟨⟨x.1, hcl⟩, fun h ↦ hx ((dif_pos hcl).trans ((toPart_eq_zero_iff M).mpr h)), rfl⟩
      · exact absurd (dif_neg hcl) hx⟩

/-- The value of a family of principal parts at a closed point. -/
theorem closedPart_apply {b : closedPoints X → GenericFibre M} {hb} (x : closedPoints X) :
    (closedPart M b hb).1 ⟨x.1, trivial⟩ = toPart M x.1 (b x) :=
  dif_pos x.2

/-- The families of principal parts agree if they do at the closed points. -/
theorem partFamily_ext (hcl : ∀ x : X, x = genericPoint X ∨ IsClosed ({x} : Set X))
    {p q : (partFamily M).sections ⊤}
    (h : ∀ x : closedPoints X, p.1 ⟨x.1, trivial⟩ = q.1 ⟨x.1, trivial⟩) : p = q := by
  refine Subtype.ext <| funext fun x ↦ ?_
  obtain ⟨x, -⟩ := x
  rcases hcl x with rfl | hx
  · exact (eq_zero_part_genericPoint M _).trans (eq_zero_part_genericPoint M _).symm
  · exact h ⟨x, hx⟩

/-- Principal parts add. -/
theorem closedPart_add (hcl : ∀ x : X, x = genericPoint X ∨ IsClosed ({x} : Set X))
    {a b : closedPoints X → GenericFibre M} {ha hb hab} :
    closedPart M (fun x ↦ a x + b x) hab = closedPart M a ha + closedPart M b hb :=
  partFamily_ext M hcl fun x ↦ (closedPart_apply M x).trans
    (congrArg₂ (· + ·) (closedPart_apply M (b := a) x) (closedPart_apply M (b := b) x)).symm

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  [NoetherianSpace X] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] (M : X.Modules)

omit [NoetherianSpace X] in
include f in
/-- The complement of a non-empty open subset of the curve is finite. -/
theorem finite_compl : ∀ U : X.Opens, (U : Set X).Nonempty → (Set.univ \ (U : Set X)).Finite :=
  fun U hU ↦ finite_compl_of_nonempty f U hU

omit [IsAlgClosed k] [NoetherianSpace X] [AlgebraicGeometry.IsIntegral X]
  [IsSmoothProjectiveCurve f] in
/-- The constants act on global sections through the structure map. -/
theorem sectionsFunctor_smul_eq (F : X.Modules) (c : k) (s : Γ(F, ⊤)) :
    (c • (show (Scheme.Modules.sectionsFunctor f).obj F from s) :
        (Scheme.Modules.sectionsFunctor f).obj F) =
      (show (Scheme.Modules.sectionsFunctor f).obj F from
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c • s) :=
  rfl

omit [IsAlgClosed k] [NoetherianSpace X] [IsSmoothProjectiveCurve f] in
/-- The constants in the function field, through any local ring. -/
theorem algebraMap_germ_constants (x : X) (c : k) :
    letI := functionFieldAlgebra f
    algebraMap _ X.functionField (X.presheaf.germ ⊤ x trivial
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c)) = algebraMap k X.functionField c := by
  let _ := functionFieldAlgebra f
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  refine (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (Opens.mem_top x) _).trans ?_
  rw [← germToFunctionField_constants f ⊤ c]
  congr 1
  simp [constants]

omit [NoetherianSpace X] in
/-- The places at which an adele is outside the lattices give finitely many closed points. -/
theorem finite_poles (a : letI := functionFieldAlgebra f; Place k X.functionField → GenericFibre M)
    (ha : letI := functionFieldAlgebra f
      letI := fibreModule f M
      a ∈ CurveField.adeles (lattice f M)) :
    {x : closedPoints X | a (toPlace f x) ∉ stalkSubgroup M x.1}.Finite :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  ((CurveField.mem_adeles.mp ha).preimage (f := toPlace f)
    (toPlace_injective f).injOn).subset fun _ hx h ↦ hx ((mem_lattice_toPlace f).mp h)

/-- The principal parts of an adele. -/
def adeleParts :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    CurveField.adeles (lattice f M) →ₗ[k]
      (Scheme.Modules.sectionsFunctor f).obj (partFamily M).sheaf :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  { toFun a := show Γ((partFamily M).sheaf, ⊤) from
      closedPart M (fun x ↦ a.1 (toPlace f x)) (finite_poles f M a.1 a.2)
    map_add' a b := closedPart_add M (eq_genericPoint_or_isClosed f)
      (a := fun x ↦ a.1 (toPlace f x)) (b := fun x ↦ b.1 (toPlace f x))
    map_smul' c a := by
      refine Eq.trans ?_ (sectionsFunctor_smul_eq f (partFamily M).sheaf c
        (show Γ((partFamily M).sheaf, ⊤) from
          closedPart M (fun x ↦ a.1 (toPlace f x)) (finite_poles f M a.1 a.2))).symm
      refine partFamily_ext M (eq_genericPoint_or_isClosed f) fun x ↦ ?_
      refine (closedPart_apply M x).trans (Eq.trans ?_ (congrArg
        (X.presheaf.germ ⊤ x.1 trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c) • ·)
        (closedPart_apply M (b := fun x ↦ a.1 (toPlace f x)) (hb := finite_poles f M a.1 a.2) x)).symm)
      exact congrArg (fun t : X.functionField ↦ toPart M x.1 (t • a.1 (toPlace f x)))
        (algebraMap_germ_constants f x.1 c).symm }

/-- The principal part of an adele at a closed point. -/
theorem adeleParts_apply (x : closedPoints X) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    ∀ a : CurveField.adeles (lattice f M),
      (show (partFamily M).sections ⊤ from adeleParts f M a).1 ⟨x.1, trivial⟩ =
        toPart M x.1 (a.1 (toPlace f x)) := by
  intro a
  exact closedPart_apply M (b := fun x ↦ a.1 (toPlace f x)) (hb := finite_poles f M a.1 a.2) x

/-- Every family of principal parts comes from an adele. -/
theorem surjective_adeleParts : Function.Surjective (adeleParts f M) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  intro p
  let p' : (partFamily M).sections ⊤ := p
  choose v hv using fun P : Place k X.functionField ↦
    Submodule.mkQ_surjective (stalkSubmodule M ((placeEquiv f).symm P).1)
      (p'.1 ⟨((placeEquiv f).symm P).1, trivial⟩)
  have ha : (fun P ↦ (v P : GenericFibre M)) ∈ CurveField.adeles (lattice f M) := by
    refine (p'.2.preimage (f := fun P ↦ (⟨((placeEquiv f).symm P).1, trivial⟩ : (⊤ : X.Opens)))
      ?_).subset fun P hP h0 ↦ hP ((Submodule.Quotient.mk_eq_zero _).mp ((hv P).trans h0))
    intro P _ Q _ h
    exact (placeEquiv f).symm.injective (Subtype.ext (congrArg (fun y : (⊤ : X.Opens) ↦ y.1) h))
  refine ⟨⟨_, ha⟩, partFamily_ext M (eq_genericPoint_or_isClosed f) fun x ↦ ?_⟩
  refine (adeleParts_apply f M x ⟨_, ha⟩).trans ?_
  obtain ⟨P, rfl⟩ := (placeEquiv f).symm.surjective x
  change toPart M _ (v (placeEquiv f ((placeEquiv f).symm P))) = _
  rw [Equiv.apply_symm_apply]
  exact hv P

variable {M} (hM : HasFrames M)

/-- The resolution of a module with frames by generic values and principal parts. -/
def resolution : ShortComplex X.Modules :=
  ShortComplex.mk (toConstant M) (toParts M (finite_compl f))
    (toConstant_comp_toParts M (finite_compl f))

include hM in
/-- The resolution is exact. -/
theorem shortExact_resolution' : (resolution f (M := M)).ShortExact :=
  shortExact_resolution (finite_compl f) hM (eq_genericPoint_or_isClosed f)

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- The cohomology class of an adele. -/
def adeleClass :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    CurveField.adeles (lattice f M) →ₗ[k] Scheme.Modules.cohomologyModule f M 1 :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  haveI := Scheme.Modules.sectionsFunctor_additive f
  (Functor.twoTermConnecting (F := Scheme.Modules.sectionsFunctor f)
    (shortExact_resolution' f hM)).hom ∘ₗ adeleParts f M

/-- Every class is that of an adele. -/
theorem surjective_adeleClass : Function.Surjective (adeleClass f hM) := by
  have := Scheme.Modules.sectionsFunctor_additive f
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits f
  have := Functor.epi_twoTermConnecting (Scheme.Modules.isAcyclicClass_isFlasque f)
    (shortExact_resolution' f hM) (isFlasque_constantFamily M) (isFlasque_partFamily M)
  exact ((ModuleCat.epi_iff_surjective _).mp this).comp (surjective_adeleParts f M)

/-- The adeles without class are the bounded and the diagonal ones. -/
theorem ker_adeleClass :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    LinearMap.ker (adeleClass f hM) =
      (CurveField.principalPart (lattice f M)).comap (CurveField.adeles (lattice f M)).subtype := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := Scheme.Modules.sectionsFunctor_additive f
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits f
  have hex := Functor.exact_twoTermConnecting (Scheme.Modules.isAcyclicClass_isFlasque f)
    (shortExact_resolution' f hM) (isFlasque_constantFamily M) (isFlasque_partFamily M)
  refine Eq.trans (Eq.trans (LinearMap.ker_comp (adeleParts f M) _)
    (congrArg (Submodule.comap (adeleParts f M)) hex.moduleCat_range_eq_ker.symm)) ?_
  ext a
  simp only [Submodule.mem_comap, LinearMap.mem_range, Submodule.coe_subtype,
    CurveField.principalPart, Submodule.mem_sup]
  constructor
  · rintro ⟨c, hc⟩
    let c' : (constantFamily M).sections ⊤ := c
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    obtain ⟨v, hv⟩ := exists_eq_of_mem_constantFamily M c'
    refine ⟨a.1 - CurveField.diag k X.functionField (GenericFibre M) v,
      CurveField.mem_boundedAdeles.mpr fun P ↦ ?_, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := (placeEquiv f).surjective P
    have h : (show (partFamily M).sections ⊤ from
        ((toParts M (finite_compl f)).app ⊤ c')).1 ⟨x, trivial⟩ =
        (show (partFamily M).sections ⊤ from adeleParts f M a).1 ⟨x, trivial⟩ :=
      congrArg (fun q : (partFamily M).sections ⊤ ↦ q.1 ⟨x, trivial⟩) hc
    rw [adeleParts_apply f M ⟨x, hx⟩ a] at h
    have h' := (Submodule.Quotient.eq (stalkSubmodule M x)).mp h.symm
    refine (mem_lattice_toPlace f).mpr ?_
    change (a.1 (toPlace f ⟨x, hx⟩) - v : GenericFibre M) ∈ stalkSubgroup M x
    rw [← hv ⟨x, trivial⟩]
    exact h'
  · rintro ⟨b, hb, _, ⟨v, rfl⟩, hab⟩
    refine ⟨(⟨fun _ ↦ v, fun _ _ ↦ rfl⟩ : (constantFamily M).sections ⊤),
      partFamily_ext M (eq_genericPoint_or_isClosed f) fun ⟨x, hx⟩ ↦ ?_⟩
    · refine Eq.trans ?_ (adeleParts_apply f M ⟨x, hx⟩ a).symm
      refine (Submodule.Quotient.eq _).mpr ?_
      change (v - a.1 (toPlace f ⟨x, hx⟩) : GenericFibre M) ∈ stalkSubgroup M x
      rw [← hab]
      have h' := (mem_lattice_toPlace f (x := ⟨x, hx⟩)).mp
        (CurveField.mem_boundedAdeles.mp hb (toPlace f ⟨x, hx⟩))
      change (v - (b (toPlace f ⟨x, hx⟩) + v) : GenericFibre M) ∈ stalkSubgroup M x
      rw [sub_add_cancel_right]
      exact neg_mem h'

/-- The first cohomology of a module with frames is that of its lattice family. -/
def cohomologyOneEquiv :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    CurveField.H1 (lattice f M) ≃ₗ[k] Scheme.Modules.cohomologyModule f M 1 :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  (Submodule.quotEquivOfEq _ _ (ker_adeleClass f hM).symm).trans
    ((adeleClass f hM).quotKerEquivOfSurjective (surjective_adeleClass f hM))

end ClassicalLanglands.CurveBridge
