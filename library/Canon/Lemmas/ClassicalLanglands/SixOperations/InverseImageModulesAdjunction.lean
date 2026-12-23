import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModules

/-!
# Inverse image of modules is left adjoint to direct image

A map `M ⟶ f_* N` gives on germs at `f x` a map to the stalk of `N` at `x`, and so, applied to a
family of germs, a unique section of `N`.

* `ClassicalLanglands.inverseImageModulesAdjunction`: `f⁻¹ ⊣ f_*`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands

open DerivedTensor

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} (inverseImageRing f R.obj)}
  (g : M ⟶ (inverseImagePushforward f R).obj N)

/-- The value of a map to a direct image at a section, as a section of the sheaf itself. -/
def adjunctSection {V : Opens Y} : M.val.obj (op V) →+ N.val.obj (op ((Opens.map f).obj V)) :=
  (g.val.app (op V)).hom.toAddMonoidHom

lemma adjunctSection_res {V V' : Opens Y} (h : V' ≤ V) (m : M.val.obj (op V)) :
    N.val.presheaf.map ((Opens.map f).map (homOfLE h)).op (adjunctSection g m) =
      adjunctSection g (moduleSectionRestrict M h m) :=
  (PresheafOfModules.naturality_apply g.val (homOfLE h).op m).symm

/-- A map to a direct image on the germs at the image of a point. -/
def adjunctStalk (x : X) : stalkObj M.val (f x) →+ (stalkAb (inverseImageRing f R.obj) x).obj N :=
  stalkDesc (P := M.val.presheaf)
    (fun V hV => (stalkGerm N ((Opens.map f).obj V) x hV).comp (adjunctSection g))
    fun _ V' _ hV' h m => (congrArg (stalkGerm N ((Opens.map f).obj V') x hV')
      (adjunctSection_res g h m).symm).trans
        (TopCat.Presheaf.germ_res_apply N.val.presheaf ((Opens.map f).map (homOfLE h)) x hV' _)

lemma adjunctStalk_germ {V : Opens Y} (x : X) (hV : f x ∈ V) (m : M.val.obj (op V)) :
    adjunctStalk g x (moduleGerm M.val V (f x) hV m) =
      stalkGerm N ((Opens.map f).obj V) x hV (adjunctSection g m) :=
  stalkDesc_germ (P := M.val.presheaf) _ _ V hV m

lemma stalkGerm_ext {U : Opens X} {t t' : N.val.obj (op U)}
    (h : ∀ x (hx : x ∈ U), stalkGerm N U x hx t = stalkGerm N U x hx t') : t = t' :=
  TopCat.Presheaf.section_ext ((toSheaf _).obj N) U t t' h

lemma exists_adjunct {U : Opens X} (s : germSubmodule f M U) :
    ∃ t : N.val.obj (op U), ∀ x : U, stalkGerm N U x.1 x.2 t = adjunctStalk g x.1 (s.1 x) := by
  choose W V m hxW hm using fun x : U => s.2 x.1 x.2
  let loc (x : U) : N.val.obj (op (W x)) :=
    N.val.presheaf.map (homOfLE (hm x).2.1).op (adjunctSection g (m x))
  have hloc : ∀ (x : U) (y : X) (hy : y ∈ W x),
      stalkGerm N (W x) y hy (loc x) = adjunctStalk g y (s.1 ⟨y, (hm x).1 hy⟩) := fun x y hy => by
    refine Eq.trans ?_ ((congrArg (adjunctStalk g y) ((hm x).2.2 y hy)).trans
      (adjunctStalk_germ g y ((hm x).2.1 hy) (m x))).symm
    exact TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (hm x).2.1) y hy _
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ((toSheaf _).obj N) W U
    (fun x => homOfLE (hm x).1) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩) loc fun x x' =>
      stalkGerm_ext fun y hy => by
        refine (TopCat.Presheaf.germ_res_apply N.val.presheaf _ y hy _).trans ?_
        refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply N.val.presheaf _ y hy _).symm
        exact (hloc x y hy.1).trans (hloc x' y hy.2).symm
  refine ⟨t, fun y => ?_⟩
  refine (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (hm y).1) y.1
    (hxW y) t).symm.trans ?_
  exact (congrArg (stalkGerm N (W y) y.1 (hxW y)) (ht y)).trans (hloc y y.1 (hxW y))

/-- The section with the germs that a map to the direct image gives to a family. -/
def adjunctValue {U : Opens X} (s : germSubmodule f M U) : N.val.obj (op U) :=
  (exists_adjunct g s).choose

lemma stalkGerm_adjunctValue {U : Opens X} (s : germSubmodule f M U) (x : X) (hx : x ∈ U) :
    stalkGerm N U x hx (adjunctValue g s) = adjunctStalk g x (s.1 ⟨x, hx⟩) :=
  (exists_adjunct g s).choose_spec ⟨x, hx⟩

lemma adjunctValue_add {U : Opens X} (s t : germSubmodule f M U) :
    adjunctValue g (s + t) = adjunctValue g s + adjunctValue g t :=
  stalkGerm_ext fun x hx => (stalkGerm_adjunctValue g (s + t) x hx).trans
    ((map_add (adjunctStalk g x) (s.1 ⟨x, hx⟩) (t.1 ⟨x, hx⟩)).trans
      ((congrArg₂ (· + ·) (stalkGerm_adjunctValue g s x hx)
        (stalkGerm_adjunctValue g t x hx)).symm.trans (map_add (stalkGerm N U x hx) _ _).symm))

lemma adjunctValue_restrict {U U' : Opens X} (h : U' ≤ U) (s : germSubmodule f M U) :
    adjunctValue g (moduleGermRestrict f M h s) =
      N.val.presheaf.map (homOfLE h).op (adjunctValue g s) :=
  stalkGerm_ext fun x hx => (stalkGerm_adjunctValue g (moduleGermRestrict f M h s) x hx).trans
    ((stalkGerm_adjunctValue g s x (h hx)).symm.trans
      (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE h) x hx _).symm)

lemma adjunctValue_smul {U : Opens X} (r : germSubring f R.obj U) (s : germSubmodule f M U) :
    adjunctValue g (r • s) =
      (show (inverseImageRing f R.obj).obj.obj (op U) from r) • adjunctValue g s :=
  stalkGerm_ext fun x hx => by
    obtain ⟨W, V, a, hxW, ha⟩ := r.2 x hx
    obtain ⟨W', V', m, hxW', hm⟩ := s.2 x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans ha.2.1) (inf_le_right.trans hm.2.1)
    have hU : W ⊓ W' ≤ U := inf_le_left.trans ha.1
    have hy : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
    have ha' := ha.mono inf_le_left inf_le_left hle
    have hm' := hm.mono inf_le_right inf_le_right hle
    let a' : R.obj.obj (op (V ⊓ V')) := R.obj.map (homOfLE inf_le_left).op a
    let m' : M.val.obj (op (V ⊓ V')) := moduleSectionRestrict M inf_le_right m
    let b : germSubring f R.obj ((Opens.map f).obj (V ⊓ V')) := toGerms le_rfl a'
    have hr : germRestrict f R.obj hU r = germRestrict f R.obj hle b :=
      Subtype.ext (funext fun y => ha'.2.2 y.1 y.2)
    refine (stalkGerm_adjunctValue g (r • s) x hx).trans ?_
    refine (congrArg (adjunctStalk g x) ((congrArg₂ (· • ·) (ha'.2.2 x hy)
      (hm'.2.2 x hy)).trans (moduleGerm_smul (M := M.val) (hle hy) a' m').symm)).trans ?_
    refine (adjunctStalk_germ g x (hle hy) (a' • m')).trans ?_
    refine (congrArg (stalkGerm N ((Opens.map f).obj (V ⊓ V')) x (hle hy))
      ((g.val.app (op (V ⊓ V'))).hom.map_smul a' m')).trans ?_
    refine ((moduleGerm_smul (M := N.val) (hle hy) b (adjunctSection g m')).trans ?_).trans
      (moduleGerm_smul (M := N.val) hx r (adjunctValue g s)).symm
    refine congrArg₂ (· • ·) ?_ ?_
    · exact ((ringGerm_res hle hy b).symm.trans (congrArg _ hr.symm)).trans (ringGerm_res hU hy
        (show (inverseImageRing f R.obj).obj.obj (op U) from r))
    · exact (adjunctStalk_germ g x (hle hy) m').symm.trans
        ((congrArg (adjunctStalk g x) (hm'.2.2 x hy)).symm.trans
          (stalkGerm_adjunctValue g s x hx).symm)

/-- The map out of the inverse image given by a map to the direct image. -/
def inverseImageDesc : inverseImageModule f M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s : germSubmodule f M U.unop => adjunctValue g s) (adjunctValue_add g))
      naturality := fun _ _ i => AddCommGrpCat.ext fun (s : germSubmodule f M _) =>
        adjunctValue_restrict g i.unop.le s }
    fun _ r s => adjunctValue_smul g r s⟩

lemma stalkGerm_inverseImageDesc_app {U : Opens X} (s : germSubmodule f M U) (x : X) (hx : x ∈ U) :
    stalkGerm N U x hx ((inverseImageDesc g).val.app (op U) s) =
      adjunctStalk g x (s.1 ⟨x, hx⟩) :=
  stalkGerm_adjunctValue g s x hx

variable (f M) in
/-- The unit `M ⟶ f_* f⁻¹M`. -/
def inverseImageUnitModule : M ⟶ (inverseImagePushforward f R).obj (inverseImageModule f M) :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (moduleToGerms f M (U := (Opens.map f).obj V.unop) le_rfl)
      naturality := fun _ _ i => AddCommGrpCat.ext fun m => Subtype.ext (funext fun x =>
        moduleGerm_res i.unop.le x.2 m) }
    fun _ a m => Subtype.ext (funext fun x => moduleGerm_smul (M := M.val) x.2 a m)⟩

/-- Maps out of the inverse image are maps into the direct image. -/
def inverseImageHomEquiv :
    (inverseImageModule f M ⟶ N) ≃ (M ⟶ (inverseImagePushforward f R).obj N) where
  toFun h := inverseImageUnitModule f M ≫ (inverseImagePushforward f R).map h
  invFun := inverseImageDesc
  left_inv h := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun (s : germSubmodule f M U.unop) => stalkGerm_ext fun x hx => by
      obtain ⟨W, V, m, hxW, hm⟩ := s.2 x hx
      let g := inverseImageUnitModule f M ≫ (inverseImagePushforward f R).map h
      refine (stalkGerm_inverseImageDesc_app g s x hx).trans ?_
      refine (congrArg (adjunctStalk g x) (hm.2.2 x hxW)).trans ?_
      refine (adjunctStalk_germ g x (hm.2.1 hxW) m).trans ?_
      refine (stalkAb_map_stalkGerm h ((Opens.map f).obj V) x (hm.2.1 hxW)
        (moduleToGerms f M le_rfl m)).symm.trans ?_
      refine (congrArg _ ?_).trans (stalkAb_map_stalkGerm h U.unop x hx s)
      refine (TopCat.Presheaf.germ_res_apply (inverseImageModule f M).val.presheaf
        (homOfLE hm.2.1) x hxW _).symm.trans ?_
      refine (congrArg _ ?_).trans (TopCat.Presheaf.germ_res_apply
        (inverseImageModule f M).val.presheaf (homOfLE hm.1) x hxW s)
      exact Subtype.ext (funext fun y => (hm.2.2 y.1 y.2).symm)
  right_inv g := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun m => stalkGerm_ext fun x hx =>
      (stalkGerm_inverseImageDesc_app g (moduleToGerms f M le_rfl m) x hx).trans
        (adjunctStalk_germ g x hx m)

variable (f R) in
/-- **The inverse image of sheaves of modules is left adjoint to the direct image.** -/
def inverseImageModulesAdjunction : inverseImageModules f R ⊣ inverseImagePushforward f R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => inverseImageHomEquiv
      homEquiv_naturality_left_symm := fun {M' M N} a g => SheafOfModules.hom_ext <|
        PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
          LinearMap.ext fun (s : germSubmodule f M' U.unop) => stalkGerm_ext fun x hx => by
            obtain ⟨W, V, m, hxW, hm⟩ := s.2 x hx
            refine (stalkGerm_inverseImageDesc_app (a ≫ g) s x hx).trans ?_
            refine Eq.trans ?_ (stalkGerm_inverseImageDesc_app g
              ((inverseImageMap f a).val.app U s) x hx).symm
            refine (congrArg (adjunctStalk (a ≫ g) x) (hm.2.2 x hxW)).trans
              ((adjunctStalk_germ (a ≫ g) x (hm.2.1 hxW) m).trans ?_)
            refine (adjunctStalk_germ g x (hm.2.1 hxW) (a.val.app (op V) m)).symm.trans ?_
            exact congrArg (adjunctStalk g x)
              ((moduleStalk_map_germ a.val (hm.2.1 hxW) m).symm.trans
              (congrArg ((moduleStalk R.obj (f x)).map a.val) (hm.2.2 x hxW).symm))
      homEquiv_naturality_right := fun h b => (congrArg (inverseImageUnitModule f _ ≫ ·)
        ((inverseImagePushforward f R).map_comp h b)).trans (Category.assoc _ _ _).symm }

end ClassicalLanglands
