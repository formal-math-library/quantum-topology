/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The complex of sheaves of homomorphisms into a complex with two actions

Let `φ : R ⟶ E` and `ψ : S ⟶ E` be maps of sheaves of rings with commuting images.  For a complex
`K` of `R`-modules and a complex `I` of `E`-modules the `R`-linear cochains on an open `U` from
`K` to `I` form a complex of sheaves of `S`-modules in `U`, through `ψ`.

## Main definitions

* `ClassicalLanglands.SheafHomComplex.complex`: this complex.
* `ClassicalLanglands.SheafHomComplex.functor`: the complex as a contravariant functor of `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}}

section Restriction

variable {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Restriction from the direct image from an open to the one from a smaller open. -/
def directImageRestrict {U U' : Opens T} (h : U' ≤ U) :
    openDirectImage (R := R) U ⟶ openDirectImage U' where
  app M := ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (restrictSection M (inf_le_inf_right W.unop h))
      naturality := fun W W' g => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun (t : M.val.obj (op (U ⊓ W.unop))) => (restrictSection_restrictSection M _ _ t).trans
          (restrictSection_restrictSection M _ _ t).symm) }
    fun W r (t : M.val.obj (op (U ⊓ W.unop))) => by
      refine (PresheafOfModules.map_smul M.val (homOfLE (inf_le_inf_right W.unop h)).op _ t).trans ?_
      refine congrArg (· • _) ((ConcreteCategory.congr_hom (R.obj.map_comp _ _) r).symm.trans ?_)
      exact congrArg (fun i => R.obj.map i r) (Subsingleton.elim _ _)⟩
  naturality M N f := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => by
    ext t
    exact restrictSection_app f _ (show M.val.obj (op (U ⊓ W.unop)) from t))

theorem directImageRestrict_apply {U U' : Opens T} (h : U' ≤ U) (M : SheafOfModules.{u} R)
    (W : (Opens T)ᵒᵖ) (t : M.val.obj (op (U ⊓ W.unop))) :
    (((directImageRestrict h).app M).val.app W t : M.val.obj (op (U' ⊓ W.unop))) =
      restrictSection M (inf_le_inf_right W.unop h) t :=
  rfl

theorem directImageRestrict_refl (U : Opens T) :
    directImageRestrict (R := R) (le_refl U) = 𝟙 _ := by
  refine NatTrans.ext (funext fun M => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ?_))
  ext t
  exact restrictSection_self M (show M.val.obj (op (U ⊓ W.unop)) from t)

theorem directImageRestrict_trans {U U' U'' : Opens T} (h : U' ≤ U) (h' : U'' ≤ U') :
    directImageRestrict (R := R) h ≫ directImageRestrict h' = directImageRestrict (h'.trans h) := by
  refine NatTrans.ext (funext fun M => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ?_))
  ext t
  exact restrictSection_restrictSection M _ _ (show M.val.obj (op (U ⊓ W.unop)) from t)

/-- Maps to the direct images from the members of a cover which agree on intersections glue. -/
theorem existsUnique_glue {M N : SheafOfModules.{u} R} {ι : Type u} (U : ι → Opens T)
    (g : ∀ i, M ⟶ (openDirectImage (U i)).obj N)
    (hg : ∀ i j, g i ≫ (directImageRestrict (inf_le_left : U i ⊓ U j ≤ U i)).app N =
      g j ≫ (directImageRestrict (inf_le_right : U i ⊓ U j ≤ U j)).app N) :
    ∃! f : M ⟶ (openDirectImage (iSup U)).obj N,
      ∀ i, f ≫ (directImageRestrict (le_iSup U i)).app N = g i := by
  let F : TopCat.Sheaf AddCommGrpCat T := ⟨_, N.isSheaf⟩
  have key : ∀ (W : Opens T) (s : M.val.obj (op W)), ∃! t : N.val.obj (op (iSup U ⊓ W)),
      ∀ i, restrictSection N (inf_le_inf_right W (le_iSup U i)) t = (g i).val.app (op W) s := by
    intro W s
    refine F.existsUnique_gluing' (fun i => U i ⊓ W) (iSup U ⊓ W)
      (fun i => homOfLE (inf_le_inf_right W (le_iSup U i))) ?_
      (fun i => (g i).val.app (op W) s) fun i j => ?_
    · rw [← iSup_inf_eq]
    · have h : (U i ⊓ W) ⊓ (U j ⊓ W) ≤ (U i ⊓ U j) ⊓ W := by
        rintro x ⟨⟨hi, hW⟩, ⟨hj, -⟩⟩
        exact ⟨⟨hi, hj⟩, hW⟩
      let a : N.val.obj (op (U i ⊓ W)) := (g i).val.app (op W) s
      let b : N.val.obj (op (U j ⊓ W)) := (g j).val.app (op W) s
      have e : restrictSection N (inf_le_inf_right W (inf_le_left : U i ⊓ U j ≤ U i)) a =
          restrictSection N (inf_le_inf_right W (inf_le_right : U i ⊓ U j ≤ U j)) b :=
        congrArg (fun f : M ⟶ (openDirectImage (U i ⊓ U j)).obj N =>
          (f.val.app (op W) s : N.val.obj (op ((U i ⊓ U j) ⊓ W)))) (hg i j)
      exact ((restrictSection_restrictSection N h _ _).symm.trans
        (congrArg (restrictSection N h) e)).trans (restrictSection_restrictSection N h _ _)
  choose f hf huniq using key
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s : M.val.obj (op W.unop) => f W.unop s) fun (s s' : M.val.obj (op W.unop)) =>
          (huniq W.unop (s + s') (f W.unop s + f W.unop s') fun i =>
            ((restrictSection N _).map_add _ _).trans
              ((congrArg₂ (· + ·) (hf W.unop s i) (hf W.unop s' i)).trans
                (((g i).val.app W).hom.map_add s s').symm)).symm)
      naturality := fun W W' a => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => by
        refine (huniq W'.unop _ _ fun i => ?_).symm
        refine (restrictSection_restrictSection N _ _ _).trans ?_
        refine Eq.trans ?_ (restrictSection_app (g i) a.unop.le s).symm.symm
        exact ((congrArg (restrictSection N (inf_le_inf_left (U i) a.unop.le))
          (hf W.unop s i)).symm.trans (restrictSection_restrictSection N _ _ _)).symm) }
    fun W r s => (huniq W.unop _ _ fun i => by
      refine Eq.trans (?_ : _ = _) ((g i).val.app W |>.hom.map_smul r s).symm
      refine (((directImageRestrict (le_iSup U i)).app N).val.app W).hom.map_smul r _ |>.trans ?_
      exact congrArg (r • ·) (hf W.unop s i)).symm⟩, fun i => ?_, fun f' hf' => ?_⟩
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
    ext s
    exact hf W.unop s i
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
    ext s
    exact huniq W.unop s _ fun i =>
      congrArg (fun e : M ⟶ (openDirectImage (U i)).obj N =>
        (e.val.app W s : N.val.obj (op (U i ⊓ W.unop)))) (hf' i)

end Restriction

variable {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The direct image from `U` of the restriction of scalars of a complex. -/
def target (φ : R ⟶ E) (I : CochainComplex (SheafOfModules.{u} E) ℤ) (U : Opens T) :
    CochainComplex (SheafOfModules.{u} R) ℤ :=
  ((openDirectImage U).mapHomologicalComplex _).obj
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex _).obj I)

/-- Restriction to a smaller open. -/
def targetRestrict (φ : R ⟶ E) (I : CochainComplex (SheafOfModules.{u} E) ℤ) {U U' : Opens T}
    (h : U' ≤ U) : target φ I U ⟶ target φ I U' :=
  (NatTrans.mapHomologicalComplex (directImageRestrict h) _).app _

variable {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)

include hcomm in
theorem smul_comm_sections (N : SheafOfModules.{u} E) {V : Opens T} (r : R.obj.obj (op V))
    (s : S.obj.obj (op V)) (t : N.val.obj (op V)) :
    φ.hom.app (op V) r • ψ.hom.app (op V) s • t = ψ.hom.app (op V) s • φ.hom.app (op V) r • t := by
  rw [← mul_smul, ← mul_smul, hcomm]

theorem map_smul_action (N : SheafOfModules.{u} E) {V V' : Opens T} (i : V' ≤ V)
    (s : S.obj.obj (op V)) (t : N.val.obj (op V)) :
    restrictSection N i (ψ.hom.app (op V) s • t) =
      (ψ.hom.app (op V') (S.obj.map (homOfLE i).op s) • restrictSection N i t :
        N.val.obj (op V')) :=
  (PresheafOfModules.map_smul N.val (homOfLE i).op _ t).trans
    (congrArg (· • (show N.val.obj (op V') from restrictSection N i t))
      (ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE i).op) s).symm)

theorem map_map_operators {V V' V'' : Opens T} (h : V' ≤ V) (h' : V'' ≤ V')
    (s : S.obj.obj (op V)) :
    S.obj.map (homOfLE h').op (S.obj.map (homOfLE h).op s) =
      S.obj.map (homOfLE (h'.trans h)).op s :=
  (ConcreteCategory.congr_hom (S.obj.map_comp (homOfLE h).op (homOfLE h').op) s).symm

/-- The action of a section of `S` on sections over `U ⊓ W`. -/
def actionSections (N : SheafOfModules.{u} E) {U : Opens T} (P : S.obj.obj (op U)) (W : Opens T) :
    N.val.obj (op (U ⊓ W)) →+ N.val.obj (op (U ⊓ W)) :=
  AddMonoidHom.mk' (fun t => ψ.hom.app (op (U ⊓ W))
    (S.obj.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op P) • t) (smul_add _)

/-- The action of a section of `S` on the direct image of an `E`-module. -/
def actionHom (N : SheafOfModules.{u} E) (U : Opens T) (P : S.obj.obj (op U)) :
    (openDirectImage U).obj ((SheafOfModules.restrictScalars φ).obj N) ⟶
      (openDirectImage U).obj ((SheafOfModules.restrictScalars φ).obj N) :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (actionSections (ψ := ψ) N P W.unop)
      naturality := fun W W' g => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun (t : N.val.obj (op (U ⊓ W.unop))) => by
          refine Eq.trans ?_ (map_smul_action N (inf_le_inf_left U g.unop.le) _ t).symm
          exact congrArg (ψ.hom.app (op (U ⊓ W'.unop)) · •
            (show N.val.obj (op (U ⊓ W'.unop)) from
              restrictSection N (inf_le_inf_left U g.unop.le) t))
            (map_map_operators _ _ P).symm) }
    fun W r (t : N.val.obj (op (U ⊓ W.unop))) =>
      (smul_comm_sections hcomm N _ _ t).symm⟩

theorem actionHom_apply (N : SheafOfModules.{u} E) (U : Opens T) (P : S.obj.obj (op U))
    (W : (Opens T)ᵒᵖ) (t : N.val.obj (op (U ⊓ W.unop))) :
    (actionHom hcomm N U P).val.app W t =
      (ψ.hom.app _ (S.obj.map (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)).op P) • t :
        N.val.obj (op (U ⊓ W.unop))) :=
  rfl

variable (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The action of a section of `S` on the target complex. -/
def targetAction (U : Opens T) (P : S.obj.obj (op U)) : target φ I U ⟶ target φ I U where
  f q := actionHom hcomm (I.X q) U P
  comm' p q _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => by
    ext t
    exact (((I.d p q).val.app (op (U ⊓ W.unop))).hom.map_smul
      (ψ.hom.app (op (U ⊓ W.unop)) (S.obj.map (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)).op P))
      (show (I.X p).val.obj (op (U ⊓ W.unop)) from t)))

theorem targetAction_one (U : Opens T) : targetAction hcomm I U 1 = 𝟙 _ := by
  ext q : 1
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  ext t
  refine (actionHom_apply hcomm _ U 1 W t).trans ?_
  rw [map_one, map_one]
  exact one_smul (E.obj.obj (op (U ⊓ W.unop))) (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)

theorem targetAction_mul (U : Opens T) (P Q : S.obj.obj (op U)) :
    targetAction hcomm I U (P * Q) = targetAction hcomm I U Q ≫ targetAction hcomm I U P := by
  ext q : 1
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  ext t
  refine (actionHom_apply hcomm _ U (P * Q) W t).trans ?_
  rw [map_mul, map_mul]
  exact mul_smul (α := E.obj.obj (op (U ⊓ W.unop))) _ _
    (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)

theorem targetAction_add (U : Opens T) (P Q : S.obj.obj (op U)) :
    targetAction hcomm I U (P + Q) = targetAction hcomm I U P + targetAction hcomm I U Q := by
  ext q : 1
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  ext t
  refine (actionHom_apply hcomm _ U (P + Q) W t).trans ?_
  rw [map_add, map_add]
  exact add_smul (R := E.obj.obj (op (U ⊓ W.unop))) _ _
    (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)

theorem targetAction_restrict {U U' : Opens T} (h : U' ≤ U) (P : S.obj.obj (op U)) :
    targetAction hcomm I U P ≫ targetRestrict φ I h =
      targetRestrict φ I h ≫ targetAction hcomm I U' (S.obj.map (homOfLE h).op P) := by
  ext q : 1
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  ext t
  refine (map_smul_action (I.X q) (inf_le_inf_right W.unop h) _
    (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)).trans ?_
  exact congrArg (ψ.hom.app (op (U' ⊓ W.unop)) · •
    (show (I.X q).val.obj (op (U' ⊓ W.unop)) from
      restrictSection (I.X q) (inf_le_inf_right W.unop h) t))
    ((map_map_operators _ _ P).trans (map_map_operators _ _ P).symm)

section Cochains

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ)

/-- The `R`-linear cochains of degree `n` on `U`. -/
abbrev Sections (φ : R ⟶ E) (U : Opens T) : Type u :=
  HomComplex.Cochain K (target φ I U) n

/-- Restriction of cochains. -/
def restrictCochain {U U' : Opens T} (h : U' ≤ U) : Sections I K n φ U →+ Sections I K n φ U' :=
  AddMonoidHom.mk' (fun z => z.comp (HomComplex.Cochain.ofHom (targetRestrict φ I h)) (add_zero n))
    fun _ _ => HomComplex.Cochain.add_comp _ _ _ _

theorem restrictCochain_v {U U' : Opens T} (h : U' ≤ U) (z : Sections I K n φ U) (p q : ℤ)
    (hpq : p + n = q) :
    (restrictCochain I K n h z).v p q hpq = z.v p q hpq ≫ (targetRestrict φ I h).f q :=
  HomComplex.Cochain.comp_zero_cochain_v _ _ _ _ _

theorem targetRestrict_refl (U : Opens T) : targetRestrict φ I (le_refl U) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun q =>
    (congrArg (fun a => a.app ((SheafOfModules.restrictScalars φ).obj (I.X q)))
      (directImageRestrict_refl U))

theorem targetRestrict_trans {U U' U'' : Opens T} (h : U' ≤ U) (h' : U'' ≤ U') :
    targetRestrict φ I h ≫ targetRestrict φ I h' = targetRestrict φ I (h'.trans h) :=
  HomologicalComplex.hom_ext _ _ fun q =>
    (congrArg (fun a => a.app ((SheafOfModules.restrictScalars φ).obj (I.X q)))
      (directImageRestrict_trans h h'))

/-- The abelian presheaf of cochains. -/
def cochainPresheaf (φ : R ⟶ E) : (Opens T)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (Sections I K n φ U.unop)
  map i := AddCommGrpCat.ofHom (restrictCochain I K n i.unop.le)
  map_id U := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    HomComplex.Cochain.ext _ _ fun p q hpq =>
      (restrictCochain_v I K n _ z p q hpq).trans
        ((congrArg (fun a : target φ I U.unop ⟶ target φ I U.unop => z.v p q hpq ≫ a.f q)
          (targetRestrict_refl I U.unop)).trans (Category.comp_id _)))
  map_comp {U V W} i j := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
    HomComplex.Cochain.ext _ _ fun p q hpq => by
      refine (restrictCochain_v I K n _ z p q hpq).trans ?_
      refine Eq.trans ?_ (restrictCochain_v I K n j.unop.le
        (restrictCochain I K n i.unop.le z) p q hpq).symm
      rw [restrictCochain_v, Category.assoc, ← HomologicalComplex.comp_f, targetRestrict_trans])

/-- The module structure on cochains through the second action. -/
abbrev cochainModule (U : Opens T) : Module (S.obj.obj (op U)) (Sections I K n φ U) :=
  { smul := fun P z => z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U P)) (add_zero n)
    one_smul := fun z => by
      change z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U 1)) (add_zero n) = z
      rw [targetAction_one, HomComplex.Cochain.comp_id]
    mul_smul := fun P Q z => HomComplex.Cochain.ext _ _ fun p q hpq => by
      change (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U (P * Q))) _).v p q hpq =
        ((z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U Q)) (add_zero n)).comp
          (HomComplex.Cochain.ofHom (targetAction hcomm I U P)) _).v p q hpq
      simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
        targetAction_mul, HomologicalComplex.comp_f, Category.assoc]
    smul_zero := fun P => HomComplex.Cochain.zero_comp _ _
    smul_add := fun P z z' => HomComplex.Cochain.add_comp _ _ _ _
    add_smul := fun P Q z => by
      change z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U (P + Q))) (add_zero n) =
        z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U P)) (add_zero n) +
          z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U Q)) (add_zero n)
      rw [targetAction_add, HomComplex.Cochain.ofHom_add, HomComplex.Cochain.comp_add]
    zero_smul := fun z => by
      let e : S.obj.obj (op U) →+ (target φ I U ⟶ target φ I U) :=
        AddMonoidHom.mk' (targetAction hcomm I U) (targetAction_add hcomm I U)
      change z.comp (HomComplex.Cochain.ofHom (e 0)) (add_zero n) = 0
      rw [map_zero, HomComplex.Cochain.ofHom_zero, HomComplex.Cochain.comp_zero] }

/-- The presheaf of `S`-modules of cochains. -/
def cochainObj : PresheafOfModules.{u} S.obj :=
  letI : ∀ U : (Opens T)ᵒᵖ, Module (S.obj.obj U) ((cochainPresheaf I K n φ).obj U) := fun U =>
    cochainModule hcomm I K n U.unop
  PresheafOfModules.ofPresheaf (cochainPresheaf I K n φ) fun U V i P
      (z : Sections I K n φ U.unop) => HomComplex.Cochain.ext _ _ fun p q hpq => by
    change (restrictCochain I K n i.unop.le
        (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U.unop P)) (add_zero n))).v p q
          hpq =
      ((restrictCochain I K n i.unop.le z).comp (HomComplex.Cochain.ofHom
        (targetAction hcomm I V.unop (S.obj.map (homOfLE i.unop.le).op P))) (add_zero n)).v p q hpq
    simp only [restrictCochain_v, HomComplex.Cochain.comp_zero_cochain_v,
      HomComplex.Cochain.ofHom_v, Category.assoc, ← HomologicalComplex.comp_f,
      targetAction_restrict]

/-- Cochains form a sheaf. -/
theorem isSheaf_cochainObj :
    Presheaf.IsSheaf (Opens.grothendieckTopology T) (cochainObj hcomm I K n).presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (F := ((cochainObj hcomm I K n).presheaf : TopCat.Presheaf Ab.{u} T))).2 fun ι U sf hsf => ?_
  let z : ∀ i, Sections I K n φ (U i) := sf
  have hz : ∀ i j, restrictCochain I K n inf_le_left (z i) =
      restrictCochain I K n (inf_le_right : U i ⊓ U j ≤ U j) (z j) := hsf
  have key : ∀ (p q : ℤ) (hpq : p + n = q), ∃! f : K.X p ⟶ (target φ I (iSup U)).X q,
      ∀ i, f ≫ (targetRestrict φ I (le_iSup U i)).f q = (z i).v p q hpq := fun p q hpq =>
    existsUnique_glue U (fun i => (z i).v p q hpq) fun i j =>
      (restrictCochain_v I K n _ (z i) p q hpq).symm.trans
        ((congrArg (fun w => HomComplex.Cochain.v w p q hpq) (hz i j)).trans
          (restrictCochain_v I K n _ (z j) p q hpq))
  choose f hf huniq using key
  refine ⟨HomComplex.Cochain.mk f, fun i => ?_, fun w hw => ?_⟩
  · exact HomComplex.Cochain.ext _ _ fun p q hpq =>
      (restrictCochain_v I K n _ _ p q hpq).trans (hf p q hpq i)
  · exact HomComplex.Cochain.ext _ _ fun p q hpq => huniq p q hpq _ fun i =>
      (restrictCochain_v I K n _ w p q hpq).symm.trans
        (congrArg (fun w' : Sections I K n φ (U i) => w'.v p q hpq) (hw i))

/-- The sheaf of `S`-modules of cochains of degree `n`. -/
def cochainSheaf : SheafOfModules.{u} S :=
  ⟨cochainObj hcomm I K n, isSheaf_cochainObj hcomm I K n⟩

theorem δ_restrictCochain (m : ℤ) {U U' : Opens T} (h : U' ≤ U) (z : Sections I K n φ U) :
    HomComplex.δ n m (restrictCochain I K n h z) =
      restrictCochain I K m h (HomComplex.δ n m z) :=
  HomComplex.δ_comp_ofHom z (targetRestrict φ I h) m

/-- The differential. -/
def differential (m : ℤ) : cochainSheaf hcomm I K n ⟶ cochainSheaf hcomm I K m :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I K n φ U.unop => HomComplex.δ n m z) fun z z' => HomComplex.δ_add _ _ z z')
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I K n φ U.unop => δ_restrictCochain I K n m i.unop.le z) }
    fun U P (z : Sections I K n φ U.unop) =>
      HomComplex.δ_comp_ofHom z (targetAction hcomm I U.unop P) m⟩

/-- The complex of sheaves of `R`-linear homomorphisms from `K` to `I`, with its action of `S`. -/
def complex : CochainComplex (SheafOfModules.{u} S) ℤ where
  X n := cochainSheaf hcomm I K n
  d n m := differential hcomm I K n m
  shape n m h := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I K n φ U.unop => HomComplex.δ_shape n m h z))
  d_comp_d' n m l _ _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z : Sections I K n φ U.unop => HomComplex.δ_δ n m l z))

end Cochains

variable {K L : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- Composition with a map of complexes before a cochain. -/
def precomp (f : K ⟶ L) (n : ℤ) :
    cochainSheaf hcomm I L n ⟶ cochainSheaf hcomm I K n :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I L n φ U.unop =>
          (HomComplex.Cochain.ofHom f).comp z (zero_add n)) fun z z' =>
            HomComplex.Cochain.comp_add _ _ _ _)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I L n φ U.unop =>
          (HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain (HomComplex.Cochain.ofHom f) z
            (HomComplex.Cochain.ofHom (targetRestrict φ I i.unop.le)) (zero_add n)).symm) }
    fun U P (z : Sections I L n φ U.unop) =>
      (HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain (HomComplex.Cochain.ofHom f) z
        (HomComplex.Cochain.ofHom (targetAction hcomm I U.unop P)) (zero_add n)).symm⟩

/-- The complex is contravariant in the source. -/
def complexMap (f : K ⟶ L) : complex hcomm I L ⟶ complex hcomm I K where
  f n := precomp hcomm I f n
  comm' n m _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z : Sections I L n φ U.unop =>
      HomComplex.δ_ofHom_comp f z m))

/-- The complex of sheaves `Hom•_R(K, I)`, through the images of two maps of sheaves of rings
`φ : R → E` and `ψ : S → E` which commute: its sections over `U` in degree `n` are the `R`-linear
cochains of degree `n` from `K` to `I` on the opens inside `U`, with the differential of the Hom
complex and the action of `S` on `I`, as a contravariant functor of `K`.
See more: standard textbooks -/
def functor : (CochainComplex (SheafOfModules.{u} R) ℤ)ᵒᵖ ⥤
    CochainComplex (SheafOfModules.{u} S) ℤ where
  obj K := complex hcomm I K.unop
  map f := complexMap hcomm I f.unop
  map_id K := HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun z : Sections I K.unop n φ U.unop => HomComplex.Cochain.id_comp z))
  map_comp {K _ _} f g := HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun z : Sections I K.unop n φ U.unop =>
        (congrArg (fun w => w.comp z (zero_add n))
          (HomComplex.Cochain.ofHom_comp g.unop f.unop)).trans
            (HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _)))

end ClassicalLanglands.SheafHomComplex

end
