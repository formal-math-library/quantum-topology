/-
The resolution of a module with frames by generic values and principal parts.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FamilySheaf
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.NoetherianSpace

/-!
# Generic values and principal parts

Let `X` be an integral scheme with Noetherian space whose non-empty opens have finite complements,
and `M` a module with frames. Then `0 → M → V → ⨁ₓ V / Mₓ → 0` is exact, where `V` is the
constant sheaf of the generic fibre: the middle term consists of constant families of vectors, the
last one of finitely supported families of their classes modulo the stalks.

## Main definitions

* `CurveBridge.FibreAt`, `CurveBridge.Part`, `CurveBridge.constantFamily`,
  `CurveBridge.partFamily`, `CurveBridge.toConstant`, `CurveBridge.toParts`.

## Main results

* `CurveBridge.shortExact_resolution`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (M : X.Modules)

/-- The generic fibre as a module over the local ring at a point. -/
def FibreAt (_x : X) : Type u :=
  GenericFibre M

instance (x : X) : AddCommGroup (FibreAt M x) :=
  inferInstanceAs (AddCommGroup (GenericFibre M))

instance (x : X) : Module (X.presheaf.stalk x) (FibreAt M x) :=
  inferInstanceAs (Module (X.presheaf.stalk x)
    (RestrictScalars (X.presheaf.stalk x) X.functionField (GenericFibre M)))

/-- A family value at a point, as a vector of the generic fibre. -/
abbrev FibreAt.value {x : X} (v : FibreAt M x) : GenericFibre M :=
  v

/-- The stalk as a submodule of the generic fibre over the local ring. -/
def stalkSubmodule (x : X) : Submodule (X.presheaf.stalk x) (FibreAt M x) where
  toAddSubmonoid := (stalkSubgroup M x).toAddSubmonoid
  smul_mem' a _ hv := smul_mem_stalkSubgroup (M := M)
    (show algebraMap (X.presheaf.stalk x) X.functionField a ∈ _ from ⟨a, rfl⟩) hv

/-- The principal parts of vectors at a point. -/
abbrev Part (x : X) : Type u :=
  FibreAt M x ⧸ stalkSubmodule M x

/-- The principal part at the generic point is trivial. -/
theorem eq_zero_part_genericPoint (p : Part M (genericPoint X)) : p = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (stalkSubmodule M (genericPoint X)) p
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  obtain ⟨U, hU, s, hs⟩ := exists_toFibre_eq_of_fibre (M := M) v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact hs ▸ toFibre_mem_stalkSubgroup s hU

/-- The constant families: the constant sheaf of the generic fibre. -/
def constantFamily : LocalFamily (FibreAt M) where
  sections U :=
    { carrier := {s | ∀ x y : U, FibreAt.value M (s x) = FibreAt.value M (s y)}
      add_mem' hs ht x y := congrArg₂ (· + ·) (hs x y) (ht x y)
      zero_mem' _ _ := rfl
      smul_mem' a s hs x y := by
        have hx : genericPoint X ∈ U :=
          ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x.1, trivial, x.2⟩
        have : Nonempty U := ⟨⟨_, hx⟩⟩
        change algebraMap _ X.functionField (X.presheaf.germ U x.1 x.2 a) •
            FibreAt.value M (s x) =
          algebraMap _ X.functionField (X.presheaf.germ U y.1 y.2 a) • FibreAt.value M (s y)
        rw [Scheme.algebraMap_germ_eq_germToFunctionField, hs x y,
          Scheme.algebraMap_germ_eq_germToFunctionField] }
  res_mem h _ hs x y := hs ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩
  mem_of_local {U s} h x y := by
    obtain ⟨V, hV, hxV, hs⟩ := h x.1 x.2
    obtain ⟨W, hW, hyW, ht⟩ := h y.1 y.2
    have hη : ∀ {T : X.Opens} {z : X}, z ∈ T → genericPoint X ∈ T := fun {T z} hz ↦
      ((genericPoint_spec X).mem_open_set_iff T.isOpen).mpr ⟨z, trivial, hz⟩
    exact (hs ⟨x.1, hxV⟩ ⟨_, hη hxV⟩).trans (ht ⟨_, hη hyW⟩ ⟨y.1, hyW⟩)

/-- A non-empty constant family has one value. -/
theorem exists_eq_of_mem_constantFamily {U : X.Opens} [Nonempty U]
    (s : (constantFamily M).sections U) :
    ∃ v : GenericFibre M, ∀ x : U, FibreAt.value M (s.1 x) = v :=
  ⟨FibreAt.value M (s.1 ⟨_, genericPoint_mem U⟩), fun x ↦ s.2 x ⟨_, genericPoint_mem U⟩⟩

variable [NoetherianSpace X]

/-- The finitely supported families of principal parts. -/
def partFamily : LocalFamily (Part M) where
  sections U :=
    { carrier := {p | {x : U | p x ≠ 0}.Finite}
      add_mem' {p q} hp hq := (hp.union hq).subset fun x hx ↦ by
        by_contra h
        rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_ofPred_eq, not_not] at h
        exact hx (show p x + q x = 0 by rw [h.1, h.2, add_zero])
      zero_mem' := Set.finite_empty.subset fun x hx ↦ hx rfl
      smul_mem' a p hp := hp.subset fun x hx h ↦ hx
        (show X.presheaf.germ U x.1 x.2 a • p x = 0 by rw [h, smul_zero]) }
  res_mem {U V} h p hp := (hp.preimage (f := fun x : V ↦ (⟨x.1, h x.2⟩ : U))
    (fun a _ b _ hab ↦ Subtype.ext (congrArg (fun z : U ↦ z.1) hab))).subset fun _ hx ↦ hx
  mem_of_local {U p} h := by
    choose V hV hxV hp using fun x : U ↦ h x.1 x.2
    obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U : Set X)).elim_finite_subcover
      (fun x : U ↦ (V x : Set X)) (fun x ↦ (V x).isOpen)
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    refine (t.finite_toSet.biUnion fun i _ ↦
      (hp i).image fun y : V i ↦ (⟨y.1, hV i y.2⟩ : U)).subset fun x hx ↦ ?_
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, x.1 ∈ V i := by simpa using ht x.2
    exact Set.mem_biUnion hi ⟨⟨x.1, hxi⟩, hx, rfl⟩

/-- The map of a module to the constant sheaf of its generic fibre. -/
def toConstant : M ⟶ (constantFamily M).sheaf :=
  ⟨{  app U := ModuleCat.ofHom (R := Γ(X, U.unop)) (X := Γ(M, U.unop)) (Y := (constantFamily M).sections U.unop)
        { toFun s := ⟨fun x ↦
            haveI : Nonempty U.unop := ⟨x⟩
            toFibre M U.unop s, fun _ _ ↦ rfl⟩
          map_add' s t := Subtype.ext <| funext fun x ↦
            haveI : Nonempty U.unop := ⟨x⟩
            map_add (toFibre M U.unop) s t
          map_smul' a s := Subtype.ext <| funext fun x ↦ by
            have : Nonempty U.unop := ⟨x⟩
            change toFibre M U.unop (a • s) =
              algebraMap _ X.functionField (X.presheaf.germ U.unop x.1 x.2 a) •
                toFibre M U.unop s
            rw [Scheme.algebraMap_germ_eq_germToFunctionField]
            exact toFibre_smul a s }
      naturality {U V} i := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ Subtype.ext <|
        funext fun x ↦ by
          have : Nonempty V.unop := ⟨x⟩
          have : Nonempty U.unop := ⟨⟨x.1, i.unop.le x.2⟩⟩
          exact toFibre_res i.unop.le s }⟩

omit [NoetherianSpace X] in
/-- The value of the map to the constant sheaf. -/
theorem toConstant_app_apply {U : X.Opens} [Nonempty U] (s : Γ(M, U)) (x : U) :
    ((toConstant M).app U s : (constantFamily M).sections U).1 x = toFibre M U s :=
  rfl

variable {M}

omit [NoetherianSpace X] in
/-- A vector lies in almost every stalk. -/
theorem finite_setOf_notMem_stalkSubgroup {M : X.Modules}
    (hcof : ∀ U : X.Opens, (U : Set X).Nonempty → (Set.univ \ (U : Set X)).Finite)
    (v : GenericFibre M) : {x : X | v ∉ stalkSubgroup M x}.Finite := by
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact (hcof U ⟨_, hU⟩).subset fun x hx ↦
    ⟨trivial, fun hxU ↦ hx (toFibre_mem_stalkSubgroup s hxU)⟩

variable (M) (hcof : ∀ U : X.Opens, (U : Set X).Nonempty → (Set.univ \ (U : Set X)).Finite)

include hcof in
/-- The principal parts of a constant family have finite support. -/
theorem mkQ_mem_partFamily {U : X.Opens} (s : (constantFamily M).sections U) :
    (fun x : U ↦ (stalkSubmodule M x.1).mkQ (s.1 x) : FamilySections (Part M) U) ∈
      (partFamily M).sections U := by
  rcases isEmpty_or_nonempty U with hU | hU
  · exact Set.finite_empty.subset fun x _ ↦ (hU.false x).elim
  obtain ⟨v, hv⟩ := exists_eq_of_mem_constantFamily M s
  refine ((finite_setOf_notMem_stalkSubgroup hcof v).preimage
    (f := (Subtype.val : U → X)) Subtype.val_injective.injOn).subset fun x hx ↦ ?_
  intro h
  refine hx ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  change FibreAt.value M (s.1 x) ∈ stalkSubgroup M x.1
  rwa [hv x]

/-- The map to principal parts. -/
def toParts : (constantFamily M).sheaf ⟶ (partFamily M).sheaf :=
  ⟨{  app U := ModuleCat.ofHom (R := Γ(X, U.unop)) (X := (constantFamily M).sections U.unop) (Y := (partFamily M).sections U.unop)
        { toFun s := ⟨_, mkQ_mem_partFamily M hcof s⟩
          map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
          map_smul' a s := Subtype.ext <| funext fun x ↦
            LinearMap.map_smul (stalkSubmodule M x.1).mkQ
              (X.presheaf.germ U.unop x.1 x.2 a) (s.1 x) }
      naturality _ := rfl }⟩

/-- The value of the map to principal parts. -/
theorem toParts_app_apply {U : X.Opens} (s : (constantFamily M).sections U) (x : U) :
    ((toParts M hcof).app U s : (partFamily M).sections U).1 x =
      Submodule.Quotient.mk (s.1 x) :=
  rfl

/-- A section has no principal parts. -/
theorem toConstant_comp_toParts : toConstant M ≫ toParts M hcof = 0 :=
  Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext <|
    funext fun x ↦ by
      have : Nonempty U := ⟨x⟩
      exact (Submodule.Quotient.mk_eq_zero (stalkSubmodule M x.1)).mpr
        (toFibre_mem_stalkSubgroup s x.2)

variable {M} (hM : HasFrames M)

include hM in
omit [NoetherianSpace X] in
/-- A module with frames embeds in the constant sheaf of its generic fibre. -/
theorem injective_toConstant_app (U : X.Opens) :
    Function.Injective ((toConstant M).app U) := by
  intro s t h
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U s t fun x hx ↦ ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have heq := toFibre_injective hM U
    (congrArg (fun r : (constantFamily M).sections U ↦ FibreAt.value M (r.1 ⟨x, hx⟩)) h)
  rw [heq]

include hM in
omit [NoetherianSpace X] in
/-- The map to the constant sheaf is a monomorphism. -/
theorem mono_toConstant : Mono (toConstant M) where
  right_cancellation _ _ hgh := Scheme.Modules.hom_ext _ _ fun U ↦
    ConcreteCategory.hom_ext _ _ fun s ↦ injective_toConstant_app hM U
      (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) hgh)

include hM in
/-- A constant family without principal parts is a section. -/
theorem exists_toConstant_eq {U : X.Opens} (s : (constantFamily M).sections U)
    (hs : (toParts M hcof).app U s = 0) : ∃ t : Γ(M, U), (toConstant M).app U t = s := by
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ⟨0, Subtype.ext (funext fun x ↦ (hU.false x).elim)⟩
  obtain ⟨v, hv⟩ := exists_eq_of_mem_constantFamily M s
  obtain ⟨t, ht⟩ := exists_toFibre_eq hM U (v := v) fun x hx ↦ by
    have h := congrArg (fun r : (partFamily M).sections U ↦ r.1 ⟨x, hx⟩) hs
    have h' := (Submodule.Quotient.mk_eq_zero (stalkSubmodule M x)).mp h
    exact (hv ⟨x, hx⟩) ▸ h'
  exact ⟨t, Subtype.ext (funext fun x ↦ ht.trans (hv x).symm)⟩

/-- A section of the module with prescribed constant family, as a map. -/
def kernelLift {N : X.Modules} (g : N ⟶ (constantFamily M).sheaf)
    (hg : g ≫ toParts M hcof = 0) : N ⟶ M :=
  ⟨{  app U :=
        let ι := ((toConstant M).val.app U).hom
        let e := LinearEquiv.ofInjective ι (injective_toConstant_app hM U.unop)
        ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (g.val.app U).hom.codRestrict _ fun n ↦
          exists_toConstant_eq hcof hM _ (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U.unop n) hg))
      naturality {U V} i := ModuleCat.hom_ext <| LinearMap.ext fun n ↦ by
        apply injective_toConstant_app hM V.unop
        let ιU := ((toConstant M).val.app U).hom
        let ιV := ((toConstant M).val.app V).hom
        have h1 : ∀ (W : (Opens X)ᵒᵖ) (y : LinearMap.range ((toConstant M).val.app W).hom),
            ((toConstant M).val.app W).hom ((LinearEquiv.ofInjective
              ((toConstant M).val.app W).hom (injective_toConstant_app hM W.unop)).symm y) = y.1 :=
          fun W y ↦ LinearEquiv.ofInjective_symm_apply (f := ((toConstant M).val.app W).hom)
            (h := injective_toConstant_app hM W.unop) y
        refine (h1 V _).trans ?_
        refine (PresheafOfModules.naturality_apply g.val i n).trans ?_
        refine Eq.trans ?_ (PresheafOfModules.naturality_apply (toConstant M).val i _).symm
        exact congrArg _ (h1 U ⟨(g.val.app U).hom n, exists_toConstant_eq hcof hM _
          (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U.unop n) hg)⟩).symm }⟩

variable (hcl : ∀ x : X, x = genericPoint X ∨ IsClosed ({x} : Set X))

include hM hcof hcl in
/-- The resolution by generic values and principal parts is exact. -/
theorem shortExact_resolution :
    (ShortComplex.mk (toConstant M) (toParts M hcof) (toConstant_comp_toParts M hcof)).ShortExact
    where
  mono_f := mono_toConstant hM
  exact := by
    have := mono_toConstant hM
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun g hg ↦
      ⟨kernelLift hcof hM g hg, Scheme.Modules.hom_ext _ _ fun U ↦
        ConcreteCategory.hom_ext _ _ fun n ↦ ?_⟩)
    exact LinearEquiv.ofInjective_symm_apply
      (f := ((toConstant M).val.app (op U)).hom) (h := injective_toConstant_app hM U) _
  epi_g := ⟨fun g h hgh ↦ Scheme.Modules.hom_ext _ _ fun U ↦
    ConcreteCategory.hom_ext _ _ fun (p : (partFamily M).sections U) ↦ by
      rename_i T
      refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.isSheaf⟩ U _ _ fun x hx ↦ ?_
      -- near `x` the family is the principal part of one vector
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (stalkSubmodule M x) (p.1 ⟨x, hx⟩)
      let B : Set X := {y | ¬ y = x ∧ ¬ y = genericPoint X ∧
        ((v : GenericFibre M) ∉ stalkSubgroup M y ∨ ∃ hy : y ∈ U, p.1 ⟨y, hy⟩ ≠ 0)}
      have hB : B.Finite := by
        refine ((finite_setOf_notMem_stalkSubgroup hcof (M := M) v).union
          (p.2.image Subtype.val)).subset fun y hy ↦ hy.2.2.imp id ?_
        rintro ⟨hyU, hp⟩
        exact ⟨⟨y, hyU⟩, hp, rfl⟩
      have hBc : IsClosed B := by
        rw [← B.biUnion_of_singleton]
        exact hB.isClosed_biUnion fun y hy ↦ (hcl y).resolve_left hy.2.1
      let V : X.Opens := ⟨(U : Set X) ∩ Bᶜ, U.isOpen.inter hBc.isOpen_compl⟩
      have hxV : x ∈ V := ⟨hx, fun h ↦ h.1 rfl⟩
      have hVU : V ≤ U := fun y hy ↦ hy.1
      let c : (constantFamily M).sections V := ⟨fun _ ↦ v, fun _ _ ↦ rfl⟩
      have hc : ((toParts M hcof).app V c : (partFamily M).sections V) =
          (⟨p.1.res hVU, (partFamily M).res_mem hVU p.2⟩ : (partFamily M).sections V) := by
        refine Subtype.ext (funext fun y ↦ ?_)
        change (Submodule.Quotient.mk v : Part M y.1) = p.1 ⟨y.1, hVU y.2⟩
        obtain ⟨y, hy⟩ := y
        by_cases h1 : y = x
        · subst h1
          exact hv
        by_cases h2 : y = genericPoint X
        · subst h2
          rw [eq_zero_part_genericPoint M (Submodule.Quotient.mk v),
            eq_zero_part_genericPoint M (p.1 ⟨_, hVU hy⟩)]
        · have h3 : (v : GenericFibre M) ∈ stalkSubgroup M y :=
            not_not.mp fun h ↦ hy.2 ⟨h1, h2, Or.inl h⟩
          have h4 : p.1 ⟨y, hVU hy⟩ = 0 := not_not.mp fun h ↦ hy.2 ⟨h1, h2, Or.inr ⟨_, h⟩⟩
          rw [h4]
          exact (Submodule.Quotient.mk_eq_zero _).mpr h3
      have hgh' := congrArg
        (fun φ : (constantFamily M).sheaf ⟶ T ↦ Scheme.Modules.Hom.app φ V c) hgh
      change g.app V ((toParts M hcof).app V c) = h.app V ((toParts M hcof).app V c) at hgh'
      rw [hc, ← LocalFamily.sheaf_res (partFamily M) hVU p] at hgh'
      have hg' := ConcreteCategory.congr_hom (g.mapPresheaf.naturality (homOfLE hVU).op) p
      have hh' := ConcreteCategory.congr_hom (h.mapPresheaf.naturality (homOfLE hVU).op) p
      have heq := hg'.symm.trans (hgh'.trans hh')
      have hres : T.presheaf.germ V x hxV (T.presheaf.map (homOfLE hVU).op (g.app U p)) =
          T.presheaf.germ V x hxV (T.presheaf.map (homOfLE hVU).op (h.app U p)) :=
        congrArg _ heq
      rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hres⟩

end ClassicalLanglands.CurveBridge
