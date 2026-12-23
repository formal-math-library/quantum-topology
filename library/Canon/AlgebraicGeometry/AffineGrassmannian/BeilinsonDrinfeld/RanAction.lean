import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Canon.AlgebraicGeometry.RanSpace.Action

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

namespace Scheme.Torsor

variable {Z : Scheme.{u}} {𝒢 : Over Z} [GrpObj 𝒢]

/-- The action on `P ×_Y U`, `g · (e, u) = (g e, u)`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
instance baseChangeModObj {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) :
    ModObj 𝒢 (pullback P.proj j) where
  smul := pullback.lift ((𝒢 ◁ pullback.fst _ _) ≫ ModObj.smul (M := 𝒢) (X := P.tot))
    (snd _ _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, P.smul_proj, whiskerLeft_snd_assoc, pullback.condition])
  one_smul := by
    have h := ModObj.one_smul (M := 𝒢) P.tot
    simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionUnitIso] at h ⊢
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← whisker_exchange_assoc, h, leftUnitor_naturality]
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd_assoc, leftUnitor_hom]
  mul_smul := by
    have h := ModObj.mul_smul (M := 𝒢) P.tot
    simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionAssocIso,
      MonoidalCategory.selfLeftAction_actionHomRight] at h ⊢
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← whisker_exchange_assoc, h,
        associator_naturality_right_assoc]
      simp only [Category.assoc, pullback.lift_fst, ← whiskerLeft_comp_assoc]
    · simp only [MonoidalCategory.selfLeftAction_actionObj, Category.assoc, pullback.lift_snd,
        whiskerRight_snd_assoc, whiskerLeft_snd_assoc, associator_hom_snd_snd_assoc]

/-- The action on `P ×_Y U` covers the action on `P`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
lemma baseChange_smul_fst {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) :
    ModObj.smul (M := 𝒢) (X := pullback P.proj j) ≫ pullback.fst _ _ =
      (𝒢 ◁ pullback.fst _ _) ≫ ModObj.smul (M := 𝒢) (X := P.tot) := pullback.lift_fst _ _ _

/-- The action on `P ×_Y U` is over `U`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
lemma baseChange_smul_snd {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) :
    ModObj.smul (M := 𝒢) (X := pullback P.proj j) ≫ pullback.snd _ _ =
      snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _

/-- The underlying square of schemes of `P ×_Y U` is a pullback.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
lemma baseChange_isPullback_left {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) :
    IsPullback (pullback.fst P.proj j).left (pullback.snd P.proj j).left P.proj.left j.left :=
  (IsPullback.of_hasPullback P.proj j).map (Over.forget Z)

/-- The shear map `𝒢 × (P ×_Y U) → (P ×_Y U) ×_U (P ×_Y U)` is an isomorphism.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
lemma baseChange_isIso_act {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) :
    IsIso (pullback.lift (ModObj.smul (M := 𝒢) (X := pullback P.proj j))
      (snd 𝒢 (pullback P.proj j)) (baseChange_smul_snd P j)) := by
  have hA := P.isIso_act
  set A := pullback.lift (ModObj.smul (M := 𝒢) (X := P.tot)) (snd 𝒢 P.tot) P.smul_proj
  let m : pullback (pullback.snd P.proj j) (pullback.snd P.proj j) ⟶ pullback P.proj P.proj :=
    pullback.map _ _ _ _ (pullback.fst _ _) (pullback.fst _ _) j
      pullback.condition.symm pullback.condition.symm
  have hA1 : inv A ≫ ModObj.smul (M := 𝒢) (X := P.tot) = pullback.fst _ _ := by
    rw [IsIso.inv_comp_eq, pullback.lift_fst]
  have hA2 : inv A ≫ snd 𝒢 P.tot = pullback.snd _ _ := by
    rw [IsIso.inv_comp_eq, pullback.lift_snd]
  refine ⟨lift (m ≫ inv A ≫ fst _ _) (pullback.snd _ _), ?_, ?_⟩
  · have e : pullback.lift (ModObj.smul (M := 𝒢) (X := pullback P.proj j))
        (snd 𝒢 (pullback P.proj j)) (baseChange_smul_snd P j) ≫ m =
        (𝒢 ◁ pullback.fst _ _) ≫ A := by
      apply pullback.hom_ext
      · simp only [m, A, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          baseChange_smul_fst]
      · simp only [m, A, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          whiskerLeft_snd]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, reassoc_of% e, IsIso.hom_inv_id_assoc, whiskerLeft_fst,
        Category.id_comp]
    · rw [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · have e : lift (m ≫ inv A ≫ fst _ _) (pullback.snd _ _ ≫ pullback.fst P.proj j) =
        m ≫ inv A := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc]
      · rw [lift_snd, Category.assoc, hA2]
        simp only [m, pullback.lift_snd]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, baseChange_smul_fst, lift_whiskerLeft_assoc, e, Category.assoc, hA1]
        simp only [m, pullback.lift_fst]
      · rw [Category.assoc, baseChange_smul_snd, ← Category.assoc, lift_snd, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

/-- Base change of a `𝒢`-torsor `P → Y` along `j : U ⟶ Y`: the torsor `P ×_Y U → U`. Flatness,
surjectivity and local finite presentation pass along the pullback square.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; unprinted: the page
prints only a `G`-torsor on `X_R` and its restriction; base change in `R` is ours).
Catalogue: rt-def-ran-grassmannian. -/
abbrev baseChange {Y U : Over Z} (P : Scheme.Torsor 𝒢 Y) (j : U ⟶ Y) : Scheme.Torsor 𝒢 U where
  tot := pullback P.proj j
  proj := pullback.snd _ _
  smul_proj := baseChange_smul_snd P j
  isIso_act := baseChange_isIso_act P j
  flat := MorphismProperty.of_isPullback (baseChange_isPullback_left P j) P.flat
  surjective := MorphismProperty.of_isPullback (baseChange_isPullback_left P j) P.surjective
  locallyOfFinitePresentation :=
    MorphismProperty.of_isPullback (baseChange_isPullback_left P j) P.locallyOfFinitePresentation

end Scheme.Torsor

open Opposite AlgebraicGeometry.Prestack

variable {X B : Scheme.{u}} (p : X ⟶ B) [IsSeparated p] (𝒢 : Over X) [GrpObj 𝒢]

namespace RanGrassmannian

/-- `U_{g^* x} → U_x`, the restriction of `g ×_B id` to the complements of the graphs.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def domRestrict {S S' : AffineOver B} (g : S' ⟶ S) (x : (ranPoints p).obj (op S)) :
    (ratDomain ((ranPoints p).map g.op x)).toScheme ⟶ (ratDomain x).toScheme :=
  (ratRestrict p (Over.mk ((ratDomain x).ι ≫ pullback.fst S.hom p ≫ S.hom)) g
    ⟨x, 𝟙 _, Category.id_comp _⟩).2.1

/-- `domRestrict` is the restriction of `g ×_B id`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma domRestrict_ι {S S' : AffineOver B} (g : S' ⟶ S) (x : (ranPoints p).obj (op S)) :
    domRestrict p g x ≫ (ratDomain x).ι =
      (ratDomain ((ranPoints p).map g.op x)).ι ≫ ranBaseChange p g := by
  change ((ranBaseChange p g).resLE _ _ _ ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  exact Scheme.Hom.resLE_comp_ι _ _

variable {p 𝒢}

/-- Base change `g^* (x, P, t) = (g^* x, (g ×_B id)^* P, g^* t)` of a point of `Gr_{𝒢,Ran}`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
abbrev baseChange {S S' : AffineOver B} (g : S' ⟶ S) (a : RanGrassmannian p 𝒢 S) :
    RanGrassmannian p 𝒢 S' where
  pts := (ranPoints p).map g.op a.pts
  torsor := Scheme.Torsor.baseChange a.torsor (ranBaseChangeOver p g)
  triv := (Scheme.Torsor.baseChange_isPullback_left a.torsor (ranBaseChangeOver p g)).lift
    (domRestrict p g a.pts ≫ a.triv) (ratDomain _).ι (by
      rw [Category.assoc, a.triv_proj, domRestrict_ι]; rfl)
  triv_proj := IsPullback.lift_snd _ _ _ _

/-- The cartesian morphism `g^* a → a` over `g`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def baseChangeHom {S S' : AffineOver B} (g : S' ⟶ S) (a : RanGrassmannian p 𝒢 S) :
    RanGrassmannian.Hom p 𝒢 (baseChange g a) a where
  base := g
  tot := pullback.fst _ _
  isModHom := ⟨Scheme.Torsor.baseChange_smul_fst a.torsor (ranBaseChangeOver p g)⟩
  isPullback := IsPullback.of_hasPullback _ _
  pts_eq := rfl
  triv_comp := ⟨domRestrict p g a.pts, domRestrict_ι p g a.pts, IsPullback.lift_fst _ _ _ _⟩

variable (p 𝒢) in
/-- Isomorphism over the identity of the test object: the relation whose classes are the
elements of `grRan`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def IsoRel (S : AffineOver B) (a b : RanGrassmannian p 𝒢 S) : Prop :=
  ∃ f : RanGrassmannian.Hom p 𝒢 a b, f.base = 𝟙 S

/-- A morphism `c → b` over `g` identifies `c` with `g^* b`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def homToBaseChange {S S' : AffineOver B} {c : RanGrassmannian p 𝒢 S'}
    {b : RanGrassmannian p 𝒢 S} (f : RanGrassmannian.Hom p 𝒢 c b) :
    RanGrassmannian.Hom p 𝒢 c (baseChange f.base b) where
  base := 𝟙 S'
  tot := (IsPullback.of_hasPullback b.torsor.proj (ranBaseChangeOver p f.base)).lift f.tot
    c.torsor.proj f.isPullback.w
  isModHom := ⟨by
    apply pullback.hom_ext
    · have h : ModObj.smul (M := 𝒢) (X := c.torsor.tot) ≫ f.tot =
          (𝒢 ◁ f.tot) ≫ ModObj.smul (M := 𝒢) (X := b.torsor.tot) := IsModHom.smul_hom
      change _ = _ ≫ ModObj.smul (M := 𝒢) (X := pullback _ _) ≫ _
      rw [Category.assoc, IsPullback.lift_fst, h, Scheme.Torsor.baseChange_smul_fst]
      simp only [MonoidalCategory.selfLeftAction_actionHomRight, ← whiskerLeft_comp_assoc,
        IsPullback.lift_fst]
    · change _ = _ ≫ ModObj.smul (M := 𝒢) (X := pullback _ _) ≫ _
      rw [Category.assoc, IsPullback.lift_snd, c.torsor.smul_proj,
        Scheme.Torsor.baseChange_smul_snd]
      simp only [MonoidalCategory.selfLeftAction_actionHomRight, whiskerLeft_snd_assoc,
        IsPullback.lift_snd]⟩
  isPullback := by
    rw [ranBaseChangeOver_id]
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback b.torsor.proj
      (ranBaseChangeOver p f.base))
    · rw [IsPullback.lift_fst, Category.id_comp]; exact f.isPullback
    · rw [IsPullback.lift_snd, Category.comp_id]
  pts_eq := by
    rw [op_id, Functor.map_id_apply]; exact f.pts_eq
  triv_comp := by
    obtain ⟨h₀, e₀, e₀'⟩ := f.triv_comp
    have hle : ratDomain c.pts ≤ ratDomain (baseChange f.base b).pts := by
      rw [← f.pts_eq]
    refine ⟨Scheme.homOfLE _ hle, ?_, ?_⟩
    · rw [Scheme.homOfLE_ι, ranBaseChange_id, Category.comp_id]
    · apply (Scheme.Torsor.baseChange_isPullback_left b.torsor
        (ranBaseChangeOver p f.base)).hom_ext
      · rw [Category.assoc, ← Over.comp_left, IsPullback.lift_fst, e₀', Category.assoc]
        change _ = _ ≫ (IsPullback.lift _ _ _ _) ≫ _
        rw [IsPullback.lift_fst, ← Category.assoc]
        congr 1
        rw [← cancel_mono (ratDomain b.pts).ι, e₀, Category.assoc, domRestrict_ι,
          ← Category.assoc, Scheme.homOfLE_ι]
      · rw [Category.assoc, ← Over.comp_left, IsPullback.lift_snd, c.triv_proj]
        change _ = _ ≫ (IsPullback.lift _ _ _ _) ≫ _
        rw [IsPullback.lift_snd, Scheme.homOfLE_ι]

omit [IsSeparated p] in
/-- More points, smaller complement: `x ⊆ y → U_y ≤ U_x`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma ratDomain_anti {S : AffineOver B} {x y : (ranPoints p).obj (op S)} (h : x.1 ⊆ y.1) :
    ratDomain y ≤ ratDomain x := fun _ hq hq' =>
  hq (closure_mono (Set.biUnion_subset_biUnion_left h) hq')

/-- Restriction `(x, P, t) ↦ (y, P, t|_{U_y})` to `y ⊇ x`: the torsor is kept.
See more: zhu-intro-affine-grassmannians, p. 53, prose, display (unlabeled) (auxiliary; the printed
notion is the action map).
Catalogue: rt-def-ran-grassmannian. -/
def restrict {S : AffineOver B} (a : RanGrassmannian p 𝒢 S) (y : (ranPoints p).obj (op S))
    (h : a.pts.1 ⊆ y.1) : RanGrassmannian p 𝒢 S where
  pts := y
  torsor := a.torsor
  triv := Scheme.homOfLE _ (ratDomain_anti h) ≫ a.triv
  triv_proj := by rw [Category.assoc, a.triv_proj]; exact Scheme.homOfLE_ι _ _

/-- A morphism over `g` restricts to the enlarged points.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def restrictHom {S S' : AffineOver B} {a : RanGrassmannian p 𝒢 S'}
    {b : RanGrassmannian p 𝒢 S} (f : RanGrassmannian.Hom p 𝒢 a b) (y : (ranPoints p).obj (op S))
    (h : b.pts.1 ⊆ y.1) (h' : a.pts.1 ⊆ ((ranPoints p).map f.base.op y).1) :
    RanGrassmannian.Hom p 𝒢 (restrict a ((ranPoints p).map f.base.op y) h') (restrict b y h) where
  base := f.base
  tot := f.tot
  isModHom := f.isModHom
  isPullback := f.isPullback
  pts_eq := rfl
  triv_comp := by
    obtain ⟨h₀, e₀, e₀'⟩ := f.triv_comp
    refine ⟨domRestrict p f.base y, domRestrict_ι p f.base y, ?_⟩
    change (Scheme.homOfLE _ _ ≫ a.triv) ≫ _ = _ ≫ Scheme.homOfLE _ _ ≫ b.triv
    rw [Category.assoc, e₀', ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (ratDomain b.pts).ι, Category.assoc, e₀, Category.assoc,
      Scheme.homOfLE_ι, domRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

/-- `c` and `g^* b` have the same class when `c` maps to `b` over `g`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma mk_eq_mk_baseChange {S S' : AffineOver B} {c : RanGrassmannian p 𝒢 S'}
    {b : RanGrassmannian p 𝒢 S} (f : RanGrassmannian.Hom p 𝒢 c b) :
    Quot.mk (IsoRel p 𝒢 S') c = Quot.mk (IsoRel p 𝒢 S') (baseChange f.base b) :=
  Quot.sound ⟨homToBaseChange f, rfl⟩

/-- Isomorphic points have the same points of `Ran`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma pts_eq_of_iso {S : AffineOver B} {a b : RanGrassmannian p 𝒢 S}
    (f : RanGrassmannian.Hom p 𝒢 a b) (hf : f.base = 𝟙 S) : a.pts = b.pts := by
  have e := f.pts_eq
  rw [hf, op_id, Functor.map_id_apply] at e
  exact e.symm

/-- The class of a restriction depends only on the target points.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma mk_restrict_congr {S : AffineOver B} (a : RanGrassmannian p 𝒢 S)
    {y₁ y₂ : (ranPoints p).obj (op S)} (e : y₁ = y₂) (h₁ : a.pts.1 ⊆ y₁.1)
    (h₂ : a.pts.1 ⊆ y₂.1) :
    Quot.mk (IsoRel p 𝒢 S) (restrict a y₁ h₁) = Quot.mk (IsoRel p 𝒢 S) (restrict a y₂ h₂) := by
  subst e; rfl

/-- Restriction to the same points is the identity.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma restrict_self {S : AffineOver B} (a : RanGrassmannian p 𝒢 S) (h : a.pts.1 ⊆ a.pts.1) :
    restrict a a.pts h = a := by
  cases a
  simp only [restrict, RanGrassmannian.mk.injEq, heq_eq_eq, true_and]
  rw [Scheme.homOfLE_rfl, Category.id_comp]

/-- Restrictions compose.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma restrict_restrict {S : AffineOver B} (a : RanGrassmannian p 𝒢 S)
    (y z : (ranPoints p).obj (op S)) (h : a.pts.1 ⊆ y.1) (h' : y.1 ⊆ z.1) :
    restrict (restrict a y h) z h' = restrict a z (h.trans h') := by
  simp only [restrict, RanGrassmannian.mk.injEq, heq_eq_eq, true_and]
  rw [← Category.assoc]
  exact congrArg (· ≫ a.triv) (Scheme.homOfLE_homOfLE _ _ _)

variable (p 𝒢) in
/-- `Gr_{𝒢,Ran}` on isomorphism classes, as a prestack one universe up, functorial by base change.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2.
Catalogue: rt-def-ran-grassmannian. -/
def classes : (AffineOver B)ᵒᵖ ⥤ Type (u + 1) where
  obj S := Quot (IsoRel p 𝒢 (unop S))
  map g := TypeCat.ofHom (Quot.lift (fun a => Quot.mk _ (baseChange g.unop a)) (by
    rintro a b ⟨f, hf⟩
    have e := mk_eq_mk_baseChange ((baseChangeHom g.unop a).comp f)
    change _ = Quot.mk _ (baseChange (g.unop ≫ f.base) b) at e
    rw [hf, Category.comp_id] at e
    exact e))
  map_id S := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | _ a => ?_
    change Quot.mk _ (baseChange (𝟙 (unop S)) a) = Quot.mk _ a
    exact Quot.sound ⟨baseChangeHom (𝟙 (unop S)) a, rfl⟩
  map_comp f g := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | _ a => ?_
    change Quot.mk _ (baseChange (g.unop ≫ f.unop) a) =
      Quot.mk _ (baseChange g.unop (baseChange f.unop a))
    exact (mk_eq_mk_baseChange
      ((baseChangeHom g.unop (baseChange f.unop a)).comp (baseChangeHom f.unop a))).symm

/-- `y ↦ ULift.down '' y`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def downPts {S : AffineOver B}
    (y : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S))) :
    (ranPoints p).obj (op S) :=
  ⟨ULift.down '' y.1, y.2.1.image _, y.2.2.image _⟩

/-- `x ↦ ULift.up '' x`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
def upPts {S : AffineOver B} (x : (ranPoints p).obj (op S)) :
    RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S)) :=
  ⟨ULift.up '' x.1, x.2.1.image _, x.2.2.image _⟩

omit [IsSeparated p] in
/-- `upPts x ⊆ y → x ⊆ downPts y`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma subset_downPts {S : AffineOver B} {x : (ranPoints p).obj (op S)}
    {y : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S))}
    (h : (upPts x).1 ⊆ y.1) : x.1 ⊆ (downPts y).1 :=
  fun s hs => ⟨ULift.up s, h ⟨s, hs, rfl⟩, rfl⟩

omit [IsSeparated p] in
/-- `upPts ∘ downPts = id`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma upPts_downPts {S : AffineOver B}
    (y : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S))) :
    upPts (downPts y) = y :=
  Subtype.ext (Set.ext fun t => ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hs,
    fun ht => ⟨t.down, ⟨t, ht, rfl⟩, rfl⟩⟩)

omit [IsSeparated p] in
/-- `downPts ∘ upPts = id`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2 (auxiliary; the printed notion is
the Ran Grassmannian).
Catalogue: rt-def-ran-grassmannian. -/
lemma downPts_upPts {S : AffineOver B} (x : (ranPoints p).obj (op S)) :
    downPts (upPts x) = x :=
  Subtype.ext (Set.ext fun t => ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hs,
    fun ht => ⟨ULift.up t, ⟨t, ht, rfl⟩, rfl⟩⟩)

open Classical in
/-- Enlargement on representatives, the class of `restrict a (downPts y)`.
See more: zhu-intro-affine-grassmannians, p. 53, prose, display (unlabeled) (auxiliary; the printed
notion is the action map).
Catalogue: rt-def-ran-grassmannian. -/
def enlargeRep {S : AffineOver B} (a : RanGrassmannian p 𝒢 S)
    (y : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S))) :
    Quot (IsoRel p 𝒢 S) :=
  if h : a.pts.1 ⊆ (downPts y).1 then Quot.mk _ (restrict a (downPts y) h) else Quot.mk _ a

/-- `enlargeRep` where the points grow.
See more: zhu-intro-affine-grassmannians, p. 53, prose, display (unlabeled) (auxiliary; the printed
notion is the action map).
Catalogue: rt-def-ran-grassmannian. -/
lemma enlargeRep_pos {S : AffineOver B} (a : RanGrassmannian p 𝒢 S)
    (y : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S)))
    (h : a.pts.1 ⊆ (downPts y).1) : enlargeRep a y = Quot.mk _ (restrict a (downPts y) h) :=
  dif_pos h

/-- `enlargeRep` respects isomorphism.
See more: zhu-intro-affine-grassmannians, p. 53, prose, display (unlabeled) (auxiliary; the printed
notion is the action map).
Catalogue: rt-def-ran-grassmannian. -/
lemma enlargeRep_resp {S : AffineOver B} (a b : RanGrassmannian p 𝒢 S)
    (r : IsoRel p 𝒢 S a b) : enlargeRep a = enlargeRep b := by
  obtain ⟨f, hf⟩ := r
  have e := pts_eq_of_iso f hf
  funext y
  by_cases h : a.pts.1 ⊆ (downPts y).1
  · have h' : b.pts.1 ⊆ (downPts y).1 := e ▸ h
    rw [enlargeRep_pos a y h, enlargeRep_pos b y h']
    have hy : downPts y = (ranPoints p).map f.base.op (downPts y) := by
      rw [hf, op_id, Functor.map_id_apply]
    rw [mk_restrict_congr a hy h (hy ▸ h)]
    exact Quot.sound ⟨restrictHom f (downPts y) h' (hy ▸ h), hf⟩
  · have h' : ¬ b.pts.1 ⊆ (downPts y).1 := e ▸ h
    simp only [enlargeRep, dif_neg h, dif_neg h']
    exact Quot.sound ⟨f, hf⟩

end RanGrassmannian

open RanGrassmannian

/-- Zhu's Ran Grassmannian `Gr_{𝒢,Ran}(S) = {(x, E, β)}` (Definition 3.3.2) as restriction data
over `Ran`: `total` is the set of isomorphism classes of `RanGrassmannian p 𝒢 S` (isomorphisms over
the identity of `S`), functorial by base change; `point [(x, E, β)] = x`; and
`enlarge [(x, E, β)] y = [(y, E, β|_{S ×_B X − Γ_y})]`. It lives one universe up, over
`pointsOver p ⋙ uliftFunctor`, so that `point` is `ULift.up '' x`. Isomorphism classes and the
universe lift are ours; Zhu is silent on both. Not claimed: a `Small.{u}` form at universe `u`.
See more: zhu-intro-affine-grassmannians, p. 46, Definition 3.3.2.
Catalogue: rt-def-ran-grassmannian. -/
def grRan : RanRestrictionData (pointsOver p ⋙ uliftFunctor.{u + 1, u}) where
  total := classes p 𝒢
  point {S} := Quot.lift (fun a => upPts a.pts) (by
    rintro a b ⟨f, hf⟩; rw [pts_eq_of_iso f hf])
  point_map {S S'} g q := by
    induction q using Quot.ind with | _ a => ?_
    apply Subtype.ext
    change ULift.up '' ((pointsOver p).map g '' a.pts.1) =
      (fun t => ULift.up ((pointsOver p).map g t.down)) '' (ULift.up '' a.pts.1)
    rw [Set.image_image, Set.image_image]
  enlarge {S} q y h := Quot.lift enlargeRep enlargeRep_resp q y
  point_enlarge {S} q y h := by
    induction q using Quot.ind with | _ a => ?_
    change Quot.lift _ _ (enlargeRep a y) = y
    rw [enlargeRep_pos a y (subset_downPts h)]
    exact upPts_downPts y
  enlarge_self {S} q h := by
    induction q using Quot.ind with | _ a => ?_
    change enlargeRep a (upPts a.pts) = Quot.mk _ a
    rw [enlargeRep_pos a _ (subset_downPts h),
      mk_restrict_congr a (downPts_upPts a.pts) _ le_rfl, restrict_self]
  enlarge_enlarge {S} q y z h h' h'' := by
    induction q using Quot.ind with | _ a => ?_
    change Quot.lift enlargeRep enlargeRep_resp (enlargeRep a y) z = enlargeRep a z
    rw [enlargeRep_pos a y (subset_downPts h), enlargeRep_pos a z (subset_downPts h'')]
    change enlargeRep (restrict a (downPts y) _) z = _
    have h₁ : (upPts (downPts y)).1 ⊆ z.1 := by
      have := h'
      change Quot.lift _ _ (enlargeRep a y) ≤ z at this
      rw [enlargeRep_pos a y (subset_downPts h)] at this
      exact this
    have hyz : (downPts y).1 ⊆ (downPts z).1 := subset_downPts h₁
    rw [enlargeRep_pos _ z hyz, restrict_restrict]
  map_enlarge {S S'} g q y h h' := by
    induction q using Quot.ind with | _ a => ?_
    have hb : a.pts.1 ⊆ (downPts y).1 := subset_downPts h
    have hy : downPts (RanPoints.map ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).map g) y) =
        (ranPoints p).map g.unop.op (downPts y) := Subtype.ext (Set.ext fun t =>
      ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s.down, ⟨s, hs, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩)
    have ha : (baseChange g.unop a).pts.1 ⊆ ((ranPoints p).map g.unop.op (downPts y)).1 :=
      Set.image_mono hb
    change (classes p 𝒢).map g (enlargeRep a y) = enlargeRep (baseChange g.unop a)
      (RanPoints.map ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).map g) y)
    rw [enlargeRep_pos a y hb, enlargeRep_pos (baseChange g.unop a) _ (hy ▸ ha)]
    change Quot.mk _ (baseChange g.unop (restrict a (downPts y) hb)) = _
    rw [mk_restrict_congr (baseChange g.unop a) hy (hy ▸ ha) ha]
    exact (mk_eq_mk_baseChange (restrictHom (baseChangeHom g.unop a) (downPts y) hb ha)).symm

variable {p 𝒢}

/-- Zhu's action map on `Gr_{𝒢,Ran}`: `act (x, [(y, E, β)]) = [(x ∪ y, E, β|_{X_R − Γ_{x ∪ y}})]`,
i.e. `act` of `RanSpace.Action` at `grRan` keeps the torsor and restricts the trivialisation.
See more: zhu-intro-affine-grassmannians, p. 53, prose, display (unlabeled).
Catalogue: rt-con-action-map-ran-space-ran-grassmannian. -/
theorem grRan_act {S : AffineOver B}
    (x : RanPoints ((pointsOver p ⋙ uliftFunctor.{u + 1, u}).obj (op S)))
    (a : RanGrassmannian p 𝒢 S) :
    (grRan p 𝒢).act.app (op S) (x, Quot.mk _ a) =
      Quot.mk _ (restrict a
        (@HMul.hMul (RanPoints ((pointsOver p).obj (op S))) (RanPoints ((pointsOver p).obj (op S)))
          _ _ (downPts x) a.pts) Set.subset_union_right) := by
  have hb : a.pts.1 ⊆ (downPts (x * upPts a.pts)).1 :=
    subset_downPts (y := x * upPts a.pts) Set.subset_union_right
  change enlargeRep a (x * upPts a.pts) = _
  rw [enlargeRep_pos a _ hb]
  refine mk_restrict_congr a (Subtype.ext ?_) hb _
  exact Set.ext fun t => ⟨by
    rintro ⟨s, hs | ⟨r, hr, rfl⟩, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr hr, by
    rintro (⟨s, hs, rfl⟩ | ht)
    · exact ⟨s, Or.inl hs, rfl⟩
    · exact ⟨ULift.up t, Or.inr ⟨t, ht, rfl⟩, rfl⟩⟩

end AlgebraicGeometry

end
