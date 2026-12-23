import Canon.Lemmas.Algebra.Homology.LeftResolutionAugmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedTensor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# The induced resolution on stalks

The stalk at a point is an exact functor from presheaves of modules to modules over the stalk of
the ring. Over a field `k` the stalk of an induced presheaf `R ⊗_k M` is projective, so the stalks
of the induced resolution of `M` form a projective resolution of the stalk of `M`.

## Main results

* `ClassicalLanglands.DerivedTensor.moduleStalk`, with `preservesHomology_moduleStalk`.
* `ClassicalLanglands.DerivedTensor.projective_moduleStalk_induced`.
* `ClassicalLanglands.DerivedTensor.stalkResolution`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.DerivedTensor

variable {Y : TopCat.{u}} (R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}) (y : Y)

/-- The stalk of the presheaf of rings. -/
abbrev ringStalk : RingCat.{u} := TopCat.Presheaf.stalk (C := RingCat.{u}) R y

/-- The germ of a section of the presheaf of rings. -/
def ringGerm (V : Opens Y) (hy : y ∈ V) : R.obj (op V) →+* ringStalk R y :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) R V y hy).hom

variable {R y}

lemma ringGerm_res {V V' : Opens Y} (h : V' ≤ V) (hy : y ∈ V') (r : R.obj (op V)) :
    ringGerm R y V' hy ((R.map (homOfLE h).op).hom r) = ringGerm R y V (h hy) r :=
  TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) R (homOfLE h) y hy r

/-- The additive map out of a stalk given by compatible maps out of the sections near the
point. -/
def stalkDesc {P : TopCat.Presheaf AddCommGrpCat.{u} Y} {A : Type u} [AddCommGroup A]
    (φ : ∀ V : Opens Y, y ∈ V → (P.obj (op V) →+ A))
    (hφ : ∀ (V V' : Opens Y) (hy : y ∈ V) (hy' : y ∈ V') (h : V' ≤ V) (s : P.obj (op V)),
      φ V' hy' (P.map (homOfLE h).op s) = φ V hy s) : P.stalk y →+ A :=
  (colimit.desc ((OpenNhds.inclusion y).op ⋙ P)
    { pt := AddCommGrpCat.of A
      ι :=
        { app := fun V => AddCommGrpCat.ofHom (φ V.unop.1 V.unop.2)
          naturality := fun V V' i => AddCommGrpCat.ext fun s =>
            hφ V.unop.1 V'.unop.1 V.unop.2 V'.unop.2
              ((OpenNhds.inclusion y).map i.unop).le s } }).hom

@[simp]
lemma stalkDesc_germ {P : TopCat.Presheaf AddCommGrpCat.{u} Y} {A : Type u} [AddCommGroup A]
    (φ : ∀ V : Opens Y, y ∈ V → (P.obj (op V) →+ A)) (hφ) (V : Opens Y) (hy : y ∈ V)
    (s : P.obj (op V)) : stalkDesc φ hφ (P.germ V y hy s) = φ V hy s := by
  unfold stalkDesc TopCat.Presheaf.germ
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ P) _ (op ⟨V, hy⟩)) s

lemma stalk_addHom_ext {P : TopCat.Presheaf AddCommGrpCat.{u} Y} {A : Type*} [AddCommGroup A]
    {φ ψ : P.stalk y →+ A}
    (h : ∀ (V : Opens Y) (hy : y ∈ V) (s : P.obj (op V)),
      φ (P.germ V y hy s) = ψ (P.germ V y hy s)) : φ = ψ := by
  ext t
  obtain ⟨V, hy, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P t
  exact h V hy s

/-- The stalk of a presheaf of modules. -/
abbrev stalkObj (M : PresheafOfModules.{u} R) (y : Y) : ModuleCat.{u} (ringStalk R y) :=
  ModuleCat.of _ ↑(TopCat.Presheaf.stalk M.presheaf y)

variable {M M' : PresheafOfModules.{u} R}

/-- The germ of a section of a presheaf of modules. -/
def moduleGerm (M : PresheafOfModules.{u} R) (V : Opens Y) (y : Y) (hy : y ∈ V) :
    M.obj (op V) →+ stalkObj M y :=
  (TopCat.Presheaf.germ M.presheaf V y hy).hom

lemma moduleGerm_res {V V' : Opens Y} (h : V' ≤ V) (hy : y ∈ V') (m : M.obj (op V)) :
    moduleGerm M V' y hy (M.map (homOfLE h).op m) = moduleGerm M V y (h hy) m :=
  TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE h) y hy m

lemma moduleGerm_smul {V : Opens Y} (hy : y ∈ V) (r : R.obj (op V)) (m : M.obj (op V)) :
    moduleGerm M V y hy (r • m) = ringGerm R y V hy r • moduleGerm M V y hy m :=
  PresheafOfModules.germ_ringCat_smul M y V hy r m

lemma exists_moduleGerm_eq (t : stalkObj M y) :
    ∃ (V : Opens Y) (hy : y ∈ V) (m : M.obj (op V)), moduleGerm M V y hy m = t :=
  TopCat.Presheaf.exists_germ_eq M.presheaf t

lemma exists_ringGerm_eq (r : ringStalk R y) :
    ∃ (V : Opens Y) (hy : y ∈ V) (s : R.obj (op V)), ringGerm R y V hy s = r :=
  TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) R r

/-- A scalar and an element of the stalk are germs of sections over one open. -/
lemma exists_germ_pair (r : ringStalk R y) (t : stalkObj M y) :
    ∃ (V : Opens Y) (hy : y ∈ V) (s : R.obj (op V)) (m : M.obj (op V)),
      ringGerm R y V hy s = r ∧ moduleGerm M V y hy m = t := by
  obtain ⟨V₁, h₁, s, rfl⟩ := exists_ringGerm_eq r
  obtain ⟨V₂, h₂, m, rfl⟩ := exists_moduleGerm_eq t
  exact ⟨V₁ ⊓ V₂, ⟨h₁, h₂⟩, _, _, ringGerm_res inf_le_left _ s,
    moduleGerm_res inf_le_right _ m⟩

/-- An element of the stalk vanishes if and only if it does so near the point. -/
lemma moduleGerm_eq_zero_iff {V : Opens Y} (hy : y ∈ V) (m : M.obj (op V)) :
    moduleGerm M V y hy m = 0 ↔
      ∃ (V' : Opens Y) (h : V' ≤ V), y ∈ V' ∧ M.map (homOfLE h).op m = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨V', hy', i, j, e⟩ := TopCat.Presheaf.germ_eq M.presheaf y hy hy m 0
      (h.trans (map_zero (moduleGerm M V y hy)).symm)
    exact ⟨V', i.le, hy', e.trans (map_zero _)⟩
  · rintro ⟨V', h, hy', e⟩
    exact (moduleGerm_res h hy' m).symm.trans
      ((congrArg (moduleGerm M V' y hy') e).trans (map_zero _))

variable (R y) in
/-- The stalk at a point, as a functor from presheaves of modules to modules over the stalk of the
ring. -/
def moduleStalk : PresheafOfModules.{u} R ⥤ ModuleCat.{u} (ringStalk R y) where
  obj M := stalkObj M y
  map {M M'} g := ModuleCat.ofHom
    { toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((PresheafOfModules.toPresheaf R).map g)
      map_add' := map_add _
      map_smul' := fun r t => by
        obtain ⟨V, hy, s, m, rfl, rfl⟩ := exists_germ_pair r t
        rw [RingHom.id_apply, ← moduleGerm_smul]
        refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := M.presheaf) V y hy
          ((PresheafOfModules.toPresheaf R).map g) (show M.obj (op V) from s • m)).trans ?_
        refine Eq.trans ?_ (congrArg (fun z : stalkObj M' y => ringGerm R y V hy s • z)
          (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := M.presheaf) V y hy
            ((PresheafOfModules.toPresheaf R).map g) m).symm)
        exact (congrArg (moduleGerm M' V y hy) ((g.app (op V)).hom.map_smul s m)).trans
          (moduleGerm_smul hy s _) }
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun t => ConcreteCategory.congr_hom
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).congr_map
      ((PresheafOfModules.toPresheaf R).map_id M)).trans
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map_id _)) t)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun t => ConcreteCategory.congr_hom
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).congr_map
      ((PresheafOfModules.toPresheaf R).map_comp g g')).trans
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map_comp _ _)) t)

lemma moduleStalk_map_germ (g : M ⟶ M') {V : Opens Y} (hy : y ∈ V) (m : M.obj (op V)) :
    (moduleStalk R y).map g (moduleGerm M V y hy m) =
      moduleGerm M' V y hy (g.app (op V) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (F := M.presheaf) V y hy
    ((PresheafOfModules.toPresheaf R).map g) m

instance : (moduleStalk R y).Additive where
  map_add {M M' g g'} := ModuleCat.hom_ext (LinearMap.ext fun t => by
    obtain ⟨V, hy, m, rfl⟩ := exists_moduleGerm_eq (M := M) t
    refine (moduleStalk_map_germ (g + g') hy m).trans ?_
    refine (map_add (moduleGerm M' V y hy) (g.app (op V) m) (g'.app (op V) m)).trans ?_
    exact congrArg₂ (· + ·) (moduleStalk_map_germ g hy m).symm
      (moduleStalk_map_germ g' hy m).symm)

/-- The stalk functor is exact. -/
theorem preservesHomology_moduleStalk : (moduleStalk R y).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun C hC => by
    rw [exact_iff_forall_function_exact] at hC
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun t => ⟨fun ht => ?_,
      ?_⟩
    · obtain ⟨V, hy, m, rfl⟩ := exists_moduleGerm_eq (M := C.X₂) t
      obtain ⟨V', h, hy', e⟩ :=
        (moduleGerm_eq_zero_iff hy _).1 ((moduleStalk_map_germ C.g hy m).symm.trans ht)
      rw [← PresheafOfModules.naturality_apply] at e
      obtain ⟨n, hn⟩ := (hC (op V') _).1 e
      exact ⟨moduleGerm C.X₁ V' y hy' n, (moduleStalk_map_germ C.f hy' n).trans
        ((congrArg (moduleGerm C.X₂ V' y hy') hn).trans (moduleGerm_res h hy' m))⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨V, hy, m, rfl⟩ := exists_moduleGerm_eq (M := C.X₁) t
      refine (congrArg ((moduleStalk R y).map C.g) (moduleStalk_map_germ C.f hy m)).trans ?_
      refine (moduleStalk_map_germ C.g hy _).trans ?_
      exact (congrArg (moduleGerm C.X₃ V y hy) ((hC (op V)).apply_apply_eq_zero m)).trans
        (map_zero _)

section Induced

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R)

/-- The scalars in the stalk of the ring. -/
def stalkScalar (y : Y) : k →+* ringStalk R y :=
  (ringGerm R y ⊤ trivial).comp (α.app (op ⊤)).hom

lemma ringGerm_scalar {V : Opens Y} (hy : y ∈ V) (c : k) :
    ringGerm R y V hy ((α.app (op V)).hom c) = stalkScalar α y c := by
  rw [← map_scalar α (homOfLE le_top) c, ringGerm_res]
  rfl

variable (M : PresheafOfModules.{u} R) {P : Type u} [AddCommGroup P] [Module (ringStalk R y) P]

/-- The map out of the sections of `R ⊗_k M` near `y` extending a map out of the stalk of `M` that
respects the scalars. -/
def inducedSectionLift (φ : stalkObj M y →+ P)
    (hφ : ∀ c t, φ (stalkScalar α y c • t) = stalkScalar α y c • φ t) (U : Opens Y) (hy : y ∈ U) :
    (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U →+ P :=
  ((scalarBimodule α).lift (M := (PresheafOfModules.restrictScalars α).obj M) (N := P)
    (ringGerm R y U hy)
    (fun V => AddMonoidHom.mk'
      (fun r : R.obj (op U) => (DistribSMul.toAddMonoidHom P (ringGerm R y U hy r)).comp
        (φ.comp (moduleGerm M V.1 y (V.2 hy))))
      fun r r' => AddMonoidHom.ext fun m =>
        (congrArg (· • φ (moduleGerm M V.1 y (V.2 hy) m)) (map_add _ r r')).trans (add_smul _ _ _))
    (fun V s r m => (congrArg (· • φ (moduleGerm M V.1 y (V.2 hy) m))
      (map_mul (ringGerm R y U hy) s r)).trans (mul_smul _ _ _))
    (fun V c r m => by
      change ringGerm R y U hy ((show R.obj (op U) from r) * (α.app (op U)).hom c) • φ _ =
        ringGerm R y U hy r •
          φ (moduleGerm M V.1 y (V.2 hy) ((α.app (op V.1)).hom c • (show M.obj (op V.1) from m)))
      rw [map_mul, mul_smul, ringGerm_scalar, ← hφ]
      exact congrArg (fun z => ringGerm R y U hy r • φ z)
        ((congrArg (· • moduleGerm M V.1 y (V.2 hy) m)
            (ringGerm_scalar α (show y ∈ V.1 from V.2 hy) c).symm).trans
          (moduleGerm_smul (M := M) (show y ∈ V.1 from V.2 hy) ((α.app (op V.1)).hom c) m).symm))
    (fun V V' j r m => congrArg (fun z => ringGerm R y U hy r • φ z)
      (moduleGerm_res (M := M) j.le (V'.2 hy) m).symm)).toAddMonoidHom

lemma inducedSectionLift_tmul (φ : stalkObj M y →+ P) (hφ) {U V : Opens Y} (hy : y ∈ U)
    (hV : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)) :
    inducedSectionLift α M φ hφ U hy (inducedTmul α M hV r m) =
      ringGerm R y U hy r • φ (moduleGerm M V y (hV hy) m) := by
  unfold inducedSectionLift inducedTmul
  rw [LinearMap.toAddMonoidHom_coe]
  exact RelativeBimodule.lift_tmul (scalarBimodule α) _ _ _ _ _ _ _ _

/-- The map out of the stalk of `R ⊗_k M` extending a map out of the stalk of `M` that respects
the scalars. -/
def inducedStalkLift (φ : stalkObj M y →+ P)
    (hφ : ∀ c t, φ (stalkScalar α y c • t) = stalkScalar α y c • φ t) :
    stalkObj ((induced α).obj M) y →+ P :=
  stalkDesc (P := ((induced α).obj M).presheaf) (inducedSectionLift α M φ hφ)
    fun U U' hy hy' h z => by
      refine DFunLike.congr_fun (inducedTmul_ext α
        (φ := (inducedSectionLift α M φ hφ U' hy').comp
          ((scalarBimodule α).restrict (homOfLE h)).toAddMonoidHom)
        (ψ := inducedSectionLift α M φ hφ U hy) fun V hV r m => ?_) z
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, restrict_inducedTmul,
        inducedSectionLift_tmul, inducedSectionLift_tmul]
      exact congrArg (· • φ (moduleGerm M V y (hV hy) m)) (ringGerm_res h hy' r)

lemma inducedStalkLift_germ (φ : stalkObj M y →+ P) (hφ) {U V : Opens Y} (hy : y ∈ U)
    (hV : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)) :
    inducedStalkLift α M φ hφ
        (moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m)) =
      ringGerm R y U hy r • φ (moduleGerm M V y (hV hy) m) :=
  (stalkDesc_germ (P := ((induced α).obj M).presheaf) _ _ U hy _).trans
    (inducedSectionLift_tmul α M φ hφ hy hV r m)

/-- Additive maps out of the stalk of `R ⊗_k M` agree if they do on the germs of the `r ⊗ m`. -/
lemma inducedStalk_ext {M : PresheafOfModules.{u} R} {A : Type*} [AddCommGroup A]
    {φ ψ : stalkObj ((induced α).obj M) y →+ A}
    (h : ∀ (U V : Opens Y) (hy : y ∈ U) (hV : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)),
      φ (moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m)) =
        ψ (moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m))) : φ = ψ :=
  stalk_addHom_ext fun U hy z => DFunLike.congr_fun (inducedTmul_ext α
    (φ := φ.comp (moduleGerm ((induced α).obj M) U y hy))
    (ψ := ψ.comp (moduleGerm ((induced α).obj M) U y hy))
    fun V hV r m => h U V hy hV r m) z

/-- The germ of `m ↦ 1 ⊗ m`. -/
def inducedStalkUnit :
    stalkObj M y →+ stalkObj ((induced α).obj M) y :=
  stalkDesc (P := M.presheaf)
    (fun V hy => (moduleGerm ((induced α).obj M) V y hy).comp
      (AddMonoidHom.mk' (fun m => inducedTmul α M (le_refl V) 1 m)
        fun m n => (scalarBimodule α).tmul_add
          (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, le_refl V⟩ (1 : R.obj (op V)) m n))
    fun V V' hy hy' h m => by
      refine Eq.trans ?_ (moduleGerm_res (M := (induced α).obj M) h hy' _)
      refine congrArg (moduleGerm ((induced α).obj M) V' y hy') ?_
      refine Eq.trans ?_ (restrict_inducedTmul α M (homOfLE h) (le_refl V) 1 m).symm
      rw [map_one]
      exact (scalarBimodule α).tmul_map (M := (PresheafOfModules.restrictScalars α).obj M)
        (⟨V, h⟩ : RelativeBimodule.Nhds (𝟙 Y) V') (V' := ⟨V', le_rfl⟩) (homOfLE h) (1 : R.obj (op V')) m

lemma inducedTmul_germ {U V : Opens Y} (hy : y ∈ U) (hV : U ≤ V)
    (r : R.obj (op U)) (m : M.obj (op V)) :
    moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m) =
      ringGerm R y U hy r • inducedStalkUnit α M (moduleGerm M V y (hV hy) m) := by
  rw [← moduleGerm_res (M := M) hV hy m,
    show inducedStalkUnit α M (moduleGerm M U y hy (M.map (homOfLE hV).op m)) =
      moduleGerm ((induced α).obj M) U y hy
        (inducedTmul α M (le_refl U) 1 (M.map (homOfLE hV).op m)) from
        stalkDesc_germ _ _ U hy _]
  refine Eq.trans ?_ (moduleGerm_smul (M := (induced α).obj M) hy r _)
  refine congrArg (moduleGerm ((induced α).obj M) U y hy) ?_
  refine Eq.trans ?_ ((scalarBimodule α).smul_tmul
    (M := (PresheafOfModules.restrictScalars α).obj M) ⟨U, le_refl U⟩ r (1 : R.obj (op U)) _).symm
  change _ = inducedTmul α M (le_refl U) (r * 1) (M.map (homOfLE hV).op m)
  rw [mul_one]
  exact ((scalarBimodule α).tmul_map (M := (PresheafOfModules.restrictScalars α).obj M)
    (⟨V, hV⟩ : RelativeBimodule.Nhds (𝟙 Y) U) (V' := ⟨U, le_rfl⟩) (homOfLE hV) r m).symm

lemma inducedStalkUnit_scalar (c : k) (t : stalkObj M y) :
    inducedStalkUnit α M (stalkScalar α y c • t) =
      stalkScalar α y c • inducedStalkUnit α M t := by
  obtain ⟨V, hy, m, rfl⟩ := exists_moduleGerm_eq t
  rw [← ringGerm_scalar α hy, ← moduleGerm_smul]
  refine Eq.trans ?_ (inducedTmul_germ α M hy (le_refl V) _ m)
  refine (stalkDesc_germ _ _ V hy _).trans (congrArg (moduleGerm ((induced α).obj M) V y hy) ?_)
  refine ((scalarBimodule α).act_tmul (M := (PresheafOfModules.restrictScalars α).obj M)
    ⟨V, le_refl V⟩ c (1 : R.obj (op V)) m).symm.trans ?_
  exact congrArg (fun r => inducedTmul α M (le_refl V) r m) (one_mul _)

/-- Over a field the stalks of an induced presheaf are projective. -/
theorem projective_moduleStalk_induced :
    Projective ((moduleStalk R y).obj ((induced α).obj M)) where
  factors {P Q} g e _ := by
    let := Module.compHom ↑(stalkObj M y) (stalkScalar α y)
    let := Module.compHom ↑P (stalkScalar α y)
    let := Module.compHom ↑Q (stalkScalar α y)
    let e' : P →ₗ[k] Q :=
      { toFun := e.hom, map_add' := map_add _, map_smul' := fun c p => e.hom.map_smul _ p }
    let g' : stalkObj M y →ₗ[k] Q :=
      { toFun := fun t => g.hom (inducedStalkUnit α M t)
        map_add' := fun t t' =>
          (congrArg g.hom (map_add (inducedStalkUnit α M) t t')).trans (g.hom.map_add _ _)
        map_smul' := fun c t => by
          refine (congrArg g.hom (inducedStalkUnit_scalar α M c t)).trans ?_
          exact g.hom.map_smul _ _ }
    obtain ⟨l, hl⟩ := Module.projective_lifting_property e' g'
      ((ModuleCat.epi_iff_surjective e).1 ‹_›)
    let L := inducedStalkLift α M l.toAddMonoidHom fun c t => l.map_smul c t
    have hL : ∀ (U V : Opens Y) (hy : y ∈ U) (hV : U ≤ V) (r : R.obj (op U)) (m : M.obj (op V)),
        L (moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m)) =
          ringGerm R y U hy r • l (moduleGerm M V y (hV hy) m) := fun U V hy hV r m =>
      inducedStalkLift_germ α M _ _ hy hV r m
    refine ⟨ModuleCat.ofHom
      { toFun := L
        map_add' := map_add L
        map_smul' := fun s z => ?_ }, ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
    · obtain ⟨U₁, h₁, s₁, rfl⟩ := exists_ringGerm_eq s
      refine DFunLike.congr_fun (inducedStalk_ext α
        (φ := L.comp (DistribSMul.toAddMonoidHom _ (ringGerm R y U₁ h₁ s₁)))
        (ψ := (DistribSMul.toAddMonoidHom ↑P (ringGerm R y U₁ h₁ s₁)).comp L)
        fun U V hy hV r m => ?_) z
      change L (ringGerm R y U₁ h₁ s₁ •
          moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m)) =
        ringGerm R y U₁ h₁ s₁ •
          L (moduleGerm ((induced α).obj M) U y hy (inducedTmul α M hV r m))
      rw [hL, inducedTmul_germ, smul_smul, ← ringGerm_res (R := R) inf_le_left
          (show y ∈ U₁ ⊓ U from ⟨h₁, hy⟩) s₁,
        ← ringGerm_res (R := R) inf_le_right (show y ∈ U₁ ⊓ U from ⟨h₁, hy⟩) r, ← map_mul,
        ← inducedTmul_germ α M (show y ∈ U₁ ⊓ U from ⟨h₁, hy⟩) (inf_le_right.trans hV), hL, map_mul,
        mul_smul]
    · refine DFunLike.congr_fun (inducedStalk_ext α
        (φ := e.hom.toAddMonoidHom.comp L) (ψ := g.hom.toAddMonoidHom)
        fun U V hy hV r m => ?_) z
      change e.hom (L _) = g.hom _
      rw [hL, inducedTmul_germ]
      refine (e.hom.map_smul _ _).trans (Eq.trans ?_ (g.hom.map_smul _ _).symm)
      exact congrArg (fun q : ↑Q => ringGerm R y U hy r • q)
        (LinearMap.congr_fun hl (moduleGerm M V y (hV hy) m))

/-- The terms of the induced resolution have projective stalks. -/
theorem projective_moduleStalk_resolution (n : ℕ) :
    Projective ((moduleStalk R y).obj (((inducedResolution α).chainComplex M).X n)) := by
  match n with
  | 0 => exact Projective.of_iso ((moduleStalk R y).mapIso
      ((inducedResolution α).chainComplexXZeroIso M).symm) (projective_moduleStalk_induced α _)
  | 1 => exact Projective.of_iso ((moduleStalk R y).mapIso
      ((inducedResolution α).chainComplexXOneIso M).symm) (projective_moduleStalk_induced α _)
  | n + 2 => exact Projective.of_iso ((moduleStalk R y).mapIso
      ((inducedResolution α).chainComplexXIso M n).symm) (projective_moduleStalk_induced α _)

/-- The stalk of the induced resolution of `M`, as a projective resolution of the stalk of `M`. -/
def stalkResolution (y : Y) :
    ProjectiveResolution ((moduleStalk R y).obj M) where
  complex := ((moduleStalk R y).mapHomologicalComplex _).obj ((inducedResolution α).chainComplex M)
  projective n := projective_moduleStalk_resolution α M n
  π := ((moduleStalk R y).mapHomologicalComplex _).map ((inducedResolution α).augmentationApp M) ≫
    (HomologicalComplex.singleMapHomologicalComplex (moduleStalk R y) (ComplexShape.down ℕ) 0).hom.app M
  quasiIso := by
    have := preservesHomology_moduleStalk (R := R) (y := y)
    have : QuasiIso ((inducedResolution α).augmentationApp M) :=
      (inducedResolution α).quasiIso_augmentation_app M
    infer_instance

end Induced

end ClassicalLanglands.DerivedTensor
