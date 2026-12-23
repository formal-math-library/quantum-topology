import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Restriction

/-!
# Maps out of a direct image along a closed embedding

Let `f : X ⟶ Y` be a closed embedding and `F` an `f⁻¹R`-module each of whose germs is killed by
finitely many sections of `R` generating the unit left ideal in the stalks off the image, as
the equations of a submanifold do on a module supported there. Then the maps from `f_*F` to an
`R`-module `M` are the maps from `F` to `f⁻¹M`: a section killed by the equations vanishes off
`X`.

## Main results

* `ClassicalLanglands.IsAnnihilated`: the hypothesis.
* `ClassicalLanglands.IsAnnihilated.homEquiv`: the bijection.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules Limits

namespace ClassicalLanglands

open DerivedTensor

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (F : SheafOfModules.{u} (inverseImageRing f R.obj))

/-- Every germ is killed by sections of `R` which generate the unit left ideal in the stalks off
the image of `f`. -/
def IsAnnihilated : Prop :=
  ∀ (x : X) (t : (stalkAb (inverseImageRing f R.obj) x).obj F),
    ∃ (W : Opens X) (V : Opens Y) (hW : W ≤ (Opens.map f).obj V) (hx : x ∈ W)
      (s : F.val.obj (op W)) (n : ℕ) (a : Fin n → R.obj.obj (op V)),
      stalkGerm F W x hx s = t ∧
      (∀ l, (show (inverseImageRing f R.obj).obj.obj (op W) from toGerms hW (a l)) • s = 0) ∧
      ∀ y (hy : y ∈ V), y ∉ Set.range f →
        Ideal.span (Set.range fun l => germHom R.obj y hy (a l)) = ⊤

variable (M : SheafOfModules.{u} R) in
lemma injective_inverseImageStalkValue (x : X) :
    Function.Injective (inverseImageStalkValue f M x) := fun t t' h => by
  obtain ⟨a, rfl⟩ := (bijective_inverseImageStalkMap f M x).2 t
  obtain ⟨b, rfl⟩ := (bijective_inverseImageStalkMap f M x).2 t'
  have e : ∀ c, inverseImageStalkValue f M x (inverseImageStalkMap f M x c) = c := fun c => by
    obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf c
    exact (congrArg _ (inverseImageStalkMap_germ f M x hV m)).trans
      (inverseImageStalkValue_germ f M x hV (moduleToGerms f M le_rfl m))
  exact congrArg _ ((e a).symm.trans (h.trans (e b)))

variable {F} {M : SheafOfModules.{u} R} (ψ : F ⟶ inverseImageModule f M)

/-- `m` is the extension by zero of the image of `s`: its germs on the image are those of the
image of `s` and it has none outside. -/
def IsExtensionByZero {V : Opens Y} (s : F.val.obj (op ((Opens.map f).obj V)))
    (m : M.val.obj (op V)) : Prop :=
  (∀ x (hx : f x ∈ V), moduleGerm M.val V (f x) hx m =
    (show germSubmodule f M ((Opens.map f).obj V) from ψ.val.app _ s).1 ⟨x, hx⟩) ∧
  ∀ y (hy : y ∈ V), y ∉ Set.range f → moduleGerm M.val V y hy m = 0

lemma eq_of_moduleGerm {V : Opens Y} {m m' : M.val.obj (op V)}
    (h : ∀ y (hy : y ∈ V), moduleGerm M.val V y hy m = moduleGerm M.val V y hy m') : m = m' :=
  TopCat.Presheaf.section_ext ((toSheaf _).obj M) V m m' h

lemma IsExtensionByZero.unique {V : Opens Y} {s : F.val.obj (op ((Opens.map f).obj V))}
    {m m' : M.val.obj (op V)} (h : IsExtensionByZero ψ s m) (h' : IsExtensionByZero ψ s m') :
    m = m' :=
  eq_of_moduleGerm fun y hy => by
    by_cases hf : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hf
      exact (h.1 x hy).trans (h'.1 x hy).symm
    · exact (h.2 y hy hf).trans (h'.2 y hy hf).symm

lemma IsExtensionByZero.res {V V' : Opens Y} (i : V' ≤ V)
    {s : F.val.obj (op ((Opens.map f).obj V))} {m : M.val.obj (op V)}
    (h : IsExtensionByZero ψ s m) :
    IsExtensionByZero ψ (F.val.presheaf.map ((Opens.map f).map (homOfLE i)).op s)
      (moduleSectionRestrict M i m) :=
  ⟨fun x hx => (moduleGerm_res i hx m).trans ((h.1 x (i hx)).trans
    (congrArg (fun t : germSubmodule f M ((Opens.map f).obj V') => t.1 ⟨x, hx⟩)
      (PresheafOfModules.naturality_apply ψ.val ((Opens.map f).map (homOfLE i)).op s)).symm),
    fun y hy hf => (moduleGerm_res i hy m).trans (h.2 y (i hy) hf)⟩

lemma IsExtensionByZero.add {V : Opens Y} {s s' : F.val.obj (op ((Opens.map f).obj V))}
    {m m' : M.val.obj (op V)} (h : IsExtensionByZero ψ s m) (h' : IsExtensionByZero ψ s' m') :
    IsExtensionByZero ψ (s + s') (m + m') :=
  ⟨fun x hx => by
    rw [map_add, h.1 x hx, h'.1 x hx]
    exact (congrArg (fun t : germSubmodule f M ((Opens.map f).obj V) => t.1 ⟨x, hx⟩)
      (map_add (ψ.val.app _).hom s s')).symm,
    fun y hy hf => by rw [map_add, h.2 y hy hf, h'.2 y hy hf, add_zero]⟩

lemma IsExtensionByZero.smul {V : Opens Y} {s : F.val.obj (op ((Opens.map f).obj V))}
    {m : M.val.obj (op V)} (h : IsExtensionByZero ψ s m) (r : R.obj.obj (op V)) :
    IsExtensionByZero ψ
      ((show (inverseImageRing f R.obj).obj.obj (op ((Opens.map f).obj V)) from
        toGerms le_rfl r) • s) (r • m) := by
  refine ⟨fun x hx => ?_, fun y hy hf => ?_⟩
  · refine (moduleGerm_smul hx r m).trans ?_
    rw [h.1 x hx]
    exact (congrArg (fun t : germSubmodule f M ((Opens.map f).obj V) => t.1 ⟨x, hx⟩)
      ((ψ.val.app (op ((Opens.map f).obj V))).hom.map_smul
        (show (inverseImageRing f R.obj).obj.obj (op ((Opens.map f).obj V)) from
          toGerms le_rfl r) s)).symm
  · refine (moduleGerm_smul hy r m).trans ?_
    rw [h.2 y hy hf]
    exact smul_zero _

variable (hF : IsAnnihilated F) (hf : Topology.IsClosedEmbedding f)
include hF hf

/-- Near every point the image of a section extends by zero. -/
lemma exists_isExtensionByZero_near {V : Opens Y} (s : F.val.obj (op ((Opens.map f).obj V))) {y : Y}
    (hy : y ∈ V) : ∃ (V' : Opens Y) (hV' : V' ≤ V) (m : M.val.obj (op V')), y ∈ V' ∧
      IsExtensionByZero ψ (F.val.presheaf.map ((Opens.map f).map (homOfLE hV')).op s) m := by
  by_cases hyf : y ∈ Set.range f
  swap
  · refine ⟨V ⊓ ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩, inf_le_left, 0, ⟨hy, hyf⟩,
      fun x hx => absurd (Set.mem_range_self x) hx.2, fun _ _ _ => map_zero _⟩
  obtain ⟨x, rfl⟩ := hyf
  obtain ⟨W, V₁, hW, hxW, s', n, a, hs', ha, hspan⟩ :=
    hF x (stalkGerm F ((Opens.map f).obj V) x hy s)
  obtain ⟨W₀, hxW₀, i, j, hij⟩ := TopCat.Presheaf.germ_eq F.val.presheaf
    (U := W) (V := (Opens.map f).obj V) x hxW hy s' s hs'
  let ψs : germSubmodule f M ((Opens.map f).obj V) := ψ.val.app _ s
  obtain ⟨W₁, V₂, m₀, hxW₁, hm₀⟩ := ψs.2 x hy
  -- the sections `a` kill the germ of `m₀` at `f x`
  have hkill : ∀ l, moduleGerm M.val V₂ (f x) (hm₀.2.1 hxW₁) m₀ ∈
      {t | germHom R.obj (f x) (hW hxW) (a l) • t = 0} := fun l => by
    change germHom R.obj (f x) (hW hxW) (a l) • _ = 0
    rw [← hm₀.2.2 x hxW₁]
    have e₁ : (show germSubmodule f M W₀ from ψ.val.app _ (F.val.presheaf.map i.op s')).1 ⟨x, hxW₀⟩
        = ψs.1 ⟨x, hy⟩ := by
      rw [show F.val.presheaf.map i.op s' = F.val.presheaf.map j.op s from hij]
      exact congrArg (fun t : germSubmodule f M W₀ => t.1 ⟨x, hxW₀⟩)
        (PresheafOfModules.naturality_apply ψ.val j.op s)
    have e₂ : (show germSubmodule f M W₀ from ψ.val.app _ (F.val.presheaf.map i.op s')).1 ⟨x, hxW₀⟩
        = (show germSubmodule f M W from ψ.val.app _ s').1 ⟨x, hxW⟩ :=
      congrArg (fun t : germSubmodule f M W₀ => t.1 ⟨x, hxW₀⟩)
        (PresheafOfModules.naturality_apply ψ.val i.op s')
    rw [show (ψs.1 ⟨x, hy⟩ = _) from e₁.symm.trans e₂]
    have e := ((ψ.val.app (op W)).hom.map_smul _ s').symm.trans
      ((congrArg (ψ.val.app (op W)).hom (ha l)).trans (map_zero _))
    exact congrArg (fun t : germSubmodule f M W => t.1 ⟨x, hxW⟩) e
  -- so they kill `m₀` near `f x`
  let V₃ : Opens Y := V ⊓ V₁ ⊓ V₂
  have hx₃ : f x ∈ V₃ := ⟨⟨hy, hW hxW⟩, hm₀.2.1 hxW₁⟩
  let m₁ := moduleSectionRestrict M (inf_le_right : V₃ ≤ V₂) m₀
  let a₁ : Fin n → R.obj.obj (op V₃) :=
    fun l => R.obj.map (homOfLE (inf_le_left.trans inf_le_right : V₃ ≤ V₁)).op (a l)
  have hev : ∀ᶠ z in nhds (f x), ∀ l : Fin n, ∀ hz : z ∈ V₃,
      moduleGerm M.val V₃ z hz (a₁ l • m₁) = 0 := by
    rw [Filter.eventually_all]
    intro l
    have h0 : moduleGerm M.val V₃ (f x) hx₃ (a₁ l • m₁) = 0 := by
      refine (moduleGerm_smul hx₃ _ _).trans (Eq.trans ?_ (hkill l))
      exact congrArg₂ (· • ·) (TopCat.Presheaf.germ_res_apply R.obj _ _ _ _)
        (moduleGerm_res _ hx₃ m₀)
    obtain ⟨V₄, hV₄, i₄, j₄, h₄⟩ := TopCat.Presheaf.germ_eq M.val.presheaf (U := V₃) (V := V₃)
      (f x) hx₃ hx₃ (a₁ l • m₁) 0 (h0.trans (map_zero _).symm)
    filter_upwards [V₄.isOpen.mem_nhds hV₄] with z hz hz₃
    refine (moduleGerm_res i₄.le hz _).symm.trans ?_
    exact (congrArg (moduleGerm M.val V₄ z hz) (h₄.trans (map_zero _))).trans (map_zero _)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev
  obtain ⟨P, hPo, hP⟩ := hf.isInducing.isOpen_iff.1 W₁.isOpen
  let V' : Opens Y := V₃ ⊓ ⟨O, hOo⟩ ⊓ ⟨P, hPo⟩
  have h₁ : V' ≤ V₃ := inf_le_left.trans inf_le_left
  refine ⟨V', h₁.trans (inf_le_left.trans inf_le_left), moduleSectionRestrict M h₁ m₁,
    ⟨⟨hx₃, hxO⟩, (Set.ext_iff.1 hP x).2 hxW₁⟩, fun x' hx' => ?_, fun z hz hzf => ?_⟩
  · have hxW' : x' ∈ W₁ := (Set.ext_iff.1 hP x').1 hx'.2
    refine (moduleGerm_res h₁ hx' m₁).trans ((moduleGerm_res _ (h₁ hx') m₀).trans ?_)
    refine (hm₀.2.2 x' hxW').symm.trans ?_
    exact (congrArg (fun t : germSubmodule f M ((Opens.map f).obj V') => t.1 ⟨x', hx'⟩)
      (PresheafOfModules.naturality_apply ψ.val _ s)).symm
  · refine (moduleGerm_res h₁ hz m₁).trans ?_
    refine one_smul (DerivedTensor.ringStalk R.obj z) (moduleGerm M.val V₃ z (h₁ hz) m₁)
      |>.symm.trans ?_
    have h1 : (1 : DerivedTensor.ringStalk R.obj z) ∈
        Ideal.span (Set.range fun l => germHom R.obj z (h₁ hz).1.2 (a l)) :=
      (Ideal.eq_top_iff_one _).1 (hspan z _ hzf)
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.toSpanSingleton
      (DerivedTensor.ringStalk R.obj z) (stalkObj M.val z)
        (moduleGerm M.val V₃ z (h₁ hz) m₁)))).2 ?_ h1
    rintro _ ⟨l, rfl⟩
    change germHom R.obj z (h₁ hz).1.2 (a l) • moduleGerm M.val V₃ z (h₁ hz) m₁ = 0
    refine Eq.trans ?_ (hO z hz.1.2 l (h₁ hz))
    refine Eq.trans ?_ (moduleGerm_smul (h₁ hz) _ _).symm
    exact congrArg (· • _) (TopCat.Presheaf.germ_res_apply R.obj
      (homOfLE (inf_le_left.trans inf_le_right : V₃ ≤ V₁)) z (h₁ hz) (a l)).symm

/-- The image of every section extends by zero. -/
lemma exists_isExtensionByZero {V : Opens Y} (s : F.val.obj (op ((Opens.map f).obj V))) :
    ∃ m : M.val.obj (op V), IsExtensionByZero ψ s m := by
  choose V' hV' m hmem hm using fun y : V => exists_isExtensionByZero_near ψ hF hf s y.2
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ((toSheaf _).obj M) V' V
    (fun y => homOfLE (hV' y)) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hmem _⟩) m fun y y' => by
      refine eq_of_moduleGerm fun z hz => ?_
      refine (moduleGerm_res (inf_le_left : V' y ⊓ V' y' ≤ V' y) hz (m y)).trans ?_
      refine Eq.trans ?_ (moduleGerm_res (inf_le_right : V' y ⊓ V' y' ≤ V' y') hz (m y')).symm
      by_cases hzf : z ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hzf
        refine ((hm y).1 x hz.1).trans (Eq.trans ?_ ((hm y').1 x hz.2).symm)
        let ψs : germSubmodule f M ((Opens.map f).obj V) := ψ.val.app _ s
        refine Eq.trans (b := ψs.1 ⟨x, hV' y hz.1⟩)
          (congrArg (fun t : germSubmodule f M ((Opens.map f).obj (V' y)) => t.1 ⟨x, hz.1⟩)
            (PresheafOfModules.naturality_apply ψ.val _ s)) ?_
        exact (congrArg (fun t : germSubmodule f M ((Opens.map f).obj (V' y')) => t.1 ⟨x, hz.2⟩)
          (PresheafOfModules.naturality_apply ψ.val _ s)).symm
      · exact ((hm y).2 z hz.1 hzf).trans ((hm y').2 z hz.2 hzf).symm
  refine ⟨t, fun x hx => ?_, fun y hy hyf => ?_⟩
  · refine (moduleGerm_res (hV' ⟨_, hx⟩) (hmem ⟨_, hx⟩) t).symm.trans ?_
    refine (congrArg (moduleGerm M.val (V' ⟨_, hx⟩) (f x) (hmem _)) (ht ⟨_, hx⟩)).trans ?_
    exact ((hm ⟨_, hx⟩).1 x (hmem _)).trans
      (congrArg (fun t : germSubmodule f M ((Opens.map f).obj (V' ⟨_, hx⟩)) => t.1 ⟨x, hmem _⟩)
        (PresheafOfModules.naturality_apply ψ.val _ s))
  · refine (moduleGerm_res (hV' ⟨_, hy⟩) (hmem ⟨_, hy⟩) t).symm.trans ?_
    exact (congrArg (moduleGerm M.val (V' ⟨_, hy⟩) y (hmem _)) (ht ⟨_, hy⟩)).trans
      ((hm ⟨_, hy⟩).2 y (hmem _) hyf)

/-- The map `f_*F ⟶ M` given by a map `F ⟶ f⁻¹M`: extension by zero. -/
def pushforwardDesc : (inverseImagePushforward f R).obj F ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s => (exists_isExtensionByZero ψ hF hf (V := V.unop) s).choose)
        fun s s' => ((exists_isExtensionByZero ψ hF hf (V := V.unop) (s + s')).choose_spec).unique ψ
          ((exists_isExtensionByZero ψ hF hf (V := V.unop) s).choose_spec.add ψ
            (exists_isExtensionByZero ψ hF hf (V := V.unop) s').choose_spec))
      naturality := fun V V' i => AddCommGrpCat.ext fun s =>
        (exists_isExtensionByZero ψ hF hf (V := V'.unop) _).choose_spec.unique ψ
          ((exists_isExtensionByZero ψ hF hf (V := V.unop) s).choose_spec.res ψ i.unop.le) }
    fun V r s => (exists_isExtensionByZero ψ hF hf (V := V.unop) _).choose_spec.unique ψ
      ((exists_isExtensionByZero ψ hF hf (V := V.unop) s).choose_spec.smul ψ r)⟩

lemma isExtensionByZero_pushforwardDesc {V : Opens Y}
    (s : F.val.obj (op ((Opens.map f).obj V))) :
    IsExtensionByZero ψ s ((pushforwardDesc ψ hF hf).val.app (op V) s) :=
  (exists_isExtensionByZero ψ hF hf s).choose_spec

omit hF hf in
/-- The map `F ⟶ f⁻¹M` of a map `f_*F ⟶ M`. -/
def pushforwardRestrict (hf : Topology.IsClosedEmbedding f)
    (φ : (inverseImagePushforward f R).obj F ⟶ M) : F ⟶ inverseImageModule f M :=
  have := isIso_inverseImageModulesAdjunction_counit F hf.isInducing
  inv ((inverseImageModulesAdjunction f R).counit.app F) ≫ (inverseImageModules f R).map φ

omit hF in
/-- On stalks `pushforwardRestrict φ` is `φ`. -/
lemma stalkAb_map_pushforwardRestrict (φ : (inverseImagePushforward f R).obj F ⟶ M) (x : X)
    (t : (stalkAb R (f x)).obj ((inverseImagePushforward f R).obj F)) :
    (stalkAb (inverseImageRing f R.obj) x).map (pushforwardRestrict hf φ)
        (pushforwardStalk f F x t) =
      inverseImageStalkMap f M x ((stalkAb R (f x)).map φ t) := by
  have := isIso_inverseImageModulesAdjunction_counit F hf.isInducing
  rw [← stalkAb_map_counit F x t]
  refine (ConcreteCategory.congr_hom (((stalkAb (inverseImageRing f R.obj) x).map_comp
    ((inverseImageModulesAdjunction f R).counit.app F) (pushforwardRestrict hf φ)).symm.trans
      (congrArg _ (IsIso.hom_inv_id_assoc _ _))) _).trans ?_
  exact (ConcreteCategory.congr_hom ((inverseImageModulesStalkIso f R x).hom.naturality φ) t).symm

lemma bijective_pushforwardRestrict :
    Function.Bijective (pushforwardRestrict (F := F) (M := M) hf) := by
  refine ⟨fun φ φ' h => hom_ext_stalkAb fun y => AddCommGrpCat.ext fun t => ?_,
    fun ψ => ⟨pushforwardDesc ψ hF hf, hom_ext_stalkAb fun x => AddCommGrpCat.ext fun t => ?_⟩⟩
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      refine (bijective_inverseImageStalkMap f M x).1 ?_
      rw [← stalkAb_map_pushforwardRestrict hf, ← stalkAb_map_pushforwardRestrict hf, h]
    · have : t = 0 := ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1
        (isZero_stalkAb_pushforward F hf.isClosed_range hy)) t
      rw [this, map_zero, map_zero]
  · obtain ⟨t, rfl⟩ := (bijective_pushforwardStalk F hf.isInducing x).2 t
    obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
    refine (stalkAb_map_pushforwardRestrict hf _ x _).trans ?_
    refine injective_inverseImageStalkValue M x ?_
    refine Eq.trans ?_ ((congrArg (fun t => inverseImageStalkValue f M x
      ((stalkAb (inverseImageRing f R.obj) x).map ψ t)) (pushforwardStalk_germ f F x hV s)).trans
      ((congrArg (inverseImageStalkValue f M x) (stalkAb_map_stalkGerm ψ _ x hV s)).trans
        (inverseImageStalkValue_germ f M x hV _))).symm
    refine (congrArg (fun t => inverseImageStalkValue f M x (inverseImageStalkMap f M x t))
      (stalkAb_map_stalkGerm (pushforwardDesc ψ hF hf) V (f x) hV s)).trans ?_
    refine (congrArg (inverseImageStalkValue f M x) (inverseImageStalkMap_germ f M x hV _)).trans ?_
    refine (inverseImageStalkValue_germ f M x hV _).trans ?_
    exact (isExtensionByZero_pushforwardDesc ψ hF hf s).1 x hV

variable (M) in
/-- **Maps out of the direct image of an annihilated module are maps into the inverse image.** -/
def IsAnnihilated.homEquiv : ((inverseImagePushforward f R).obj F ⟶ M) ≃
    (F ⟶ (inverseImageModules f R).obj M) :=
  Equiv.ofBijective _ (bijective_pushforwardRestrict (M := M) hF hf)

end ClassicalLanglands

end
