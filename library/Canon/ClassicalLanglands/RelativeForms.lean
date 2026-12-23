import Canon.ClassicalLanglands.ConnectionAlong
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Forms along one factor with values in a module

For `p : Z ⟶ X` and an `O_Z`-module `N`, a form of degree `i` along `X` on an open `V` of `Z` gives,
for each open `U` of `X` and each open `W` of `V` lying over `U`, an alternating `Γ(X, U)`-linear
map from the vector fields on `U` to the sections of `N` on `W`, compatibly with restriction.
For `X` smooth these are the sections of `p^* Ωⁱ_X ⊗ N`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The sections of an `O_Z`-module on an open lying over `U`, as a module over the functions on
`U`. -/
def PullSections (p : Z ⟶ X) (N : Z.left.Modules) {U : X.left.Opens} {V : Z.left.Opens}
    (_h : V ≤ p.left ⁻¹ᵁ U) : Type u :=
  Γ(N, V)

variable {p : Z ⟶ X} {N : Z.left.Modules}

instance {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    AddCommGroup (PullSections p N h) :=
  (inferInstance : AddCommGroup Γ(N, V))

instance {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    Module Γ(X.left, U) (PullSections p N h) :=
  ConnectionAlong.sectionsModule h N

instance {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    Module Γ(Z.left, V) (PullSections p N h) :=
  (inferInstance : Module Γ(Z.left, V) Γ(N, V))

lemma pullSections_smul_def {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) (s : PullSections p N h) : a • s = pullSection p h a • s := rfl

instance {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) :
    SMulCommClass Γ(X.left, U) Γ(Z.left, V) (PullSections p N h) :=
  ⟨fun a c s => (mul_smul (pullSection p h a) c s).symm.trans
    ((congrArg (· • s) (mul_comm _ _)).trans (mul_smul c (pullSection p h a) s))⟩

/-- Restriction of the sections to a smaller open lying over a smaller open of `X`. -/
def PullSections.res {U U' : X.left.Opens} {V V' : Z.left.Opens} {h : V ≤ p.left ⁻¹ᵁ U}
    (h' : V' ≤ p.left ⁻¹ᵁ U') (i : V' ≤ V) : PullSections p N h →+ PullSections p N h' :=
  restrictModuleSection N i

variable (p)

/-- An open of `X` and an open of `V` lying over it. -/
def FormDomain (V : Z.left.Opens) : Type u :=
  {D : X.left.Opens × Z.left.Opens // D.2 ≤ V ∧ D.2 ≤ p.left ⁻¹ᵁ D.1}

variable {p}

namespace FormDomain

variable {V : Z.left.Opens}

/-- The open of `X`. -/
abbrev base (D : FormDomain p V) : X.left.Opens := D.1.1

/-- The open of `Z`. -/
abbrev dom (D : FormDomain p V) : Z.left.Opens := D.1.2

lemma le (D : FormDomain p V) : D.dom ≤ V := D.2.1

lemma le_preimage (D : FormDomain p V) : D.dom ≤ p.left ⁻¹ᵁ D.base := D.2.2

/-- An open `U` of `X` and an open `W` of `V` lying over it, as a domain. -/
abbrev mk (U : X.left.Opens) (W : Z.left.Opens) (hV : W ≤ V) (hU : W ≤ p.left ⁻¹ᵁ U) :
    FormDomain p V :=
  ⟨(U, W), hV, hU⟩

/-- A domain in a smaller open, as one in a larger. -/
abbrev map {V' : Z.left.Opens} (i : V' ≤ V) (D : FormDomain p V') : FormDomain p V :=
  mk D.base D.dom (D.le.trans i) D.le_preimage

/-- The part of a domain inside a further open. -/
abbrev inter (D : FormDomain p V) (W : Z.left.Opens) : FormDomain p W :=
  mk D.base (D.dom ⊓ W) inf_le_right (inf_le_left.trans D.le_preimage)

end FormDomain

variable (p N)

/-- The forms of degree `i` along `X` on `V` with values in `N`. -/
def relativeFormGroup (i : ℕ) (V : Z.left.Opens) : AddSubgroup
    (∀ D : FormDomain p V,
      vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections p N D.le_preimage) where
  carrier := {η | ∀ (D D' : FormDomain p V) (hb : D'.base ≤ D.base) (hd : D'.dom ≤ D.dom)
    (v : Fin i → vectorFields X D.base),
      PullSections.res D'.le_preimage hd (η D v) = η D' fun j => restrictVectorField hb (v j)}
  add_mem' {η θ} hη hθ D D' hb hd v := by
    simp only [Pi.add_apply, AlternatingMap.add_apply, map_add, hη D D' hb hd, hθ D D' hb hd]
  zero_mem' D D' hb hd v := by simp
  neg_mem' {η} hη D D' hb hd v := by
    simp only [Pi.neg_apply, AlternatingMap.neg_apply, map_neg, hη D D' hb hd]

/-- The sections on `V` of the sheaf of forms of degree `i` along `X` with values in `N`. -/
def RelativeForm (i : ℕ) (V : Z.left.Opens) : Type u := relativeFormGroup p N i V

variable {p N} {i : ℕ} {V V' : Z.left.Opens}

instance : AddCommGroup (RelativeForm p N i V) :=
  (inferInstance : AddCommGroup (relativeFormGroup p N i V))

namespace RelativeForm

/-- The value of a form on a domain. -/
abbrev eval (η : RelativeForm p N i V) (D : FormDomain p V) :
    vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections p N D.le_preimage :=
  η.1 D

lemma res_eval (η : RelativeForm p N i V) (D D' : FormDomain p V) (hb : D'.base ≤ D.base)
    (hd : D'.dom ≤ D.dom) (v : Fin i → vectorFields X D.base) :
    PullSections.res D'.le_preimage hd (η.eval D v) =
      η.eval D' fun j => restrictVectorField hb (v j) :=
  η.2 D D' hb hd v

@[ext]
lemma ext {η θ : RelativeForm p N i V} (h : ∀ D v, η.eval D v = θ.eval D v) : η = θ :=
  Subtype.ext (funext fun D => AlternatingMap.ext (h D))

/-- Restriction of forms. -/
def restrict (h : V' ≤ V) : RelativeForm p N i V →+ RelativeForm p N i V' :=
  AddMonoidHom.mk' (fun η => ⟨fun D => η.eval (D.map h), fun D D' hb hd v =>
    η.res_eval (D.map h) (D'.map h) hb hd v⟩) fun _ _ => rfl

@[simp]
lemma eval_restrict (h : V' ≤ V) (η : RelativeForm p N i V) (D : FormDomain p V') :
    (restrict h η).eval D = η.eval (D.map h) := rfl

lemma res_smul {U U' : X.left.Opens} {W W' : Z.left.Opens} {h : W ≤ p.left ⁻¹ᵁ U}
    (h' : W' ≤ p.left ⁻¹ᵁ U') (i : W' ≤ W) (c : Γ(Z.left, W)) (s : PullSections p N h) :
    PullSections.res h' i (c • s) =
      Z.left.presheaf.map (homOfLE i).op c • PullSections.res h' i s :=
  Scheme.Modules.map_smul N (homOfLE i) c s

/-- The product of a function and a form. -/
def smulHom (c : Γ(Z.left, V)) (η : RelativeForm p N i V) : RelativeForm p N i V :=
  ⟨fun D => Z.left.presheaf.map (homOfLE D.le).op c • η.eval D, fun D D' hb hd v => by
    refine (res_smul D'.le_preimage hd _ _).trans ?_
    refine congrArg₂ (· • ·) ?_ (η.res_eval D D' hb hd v)
    exact (ConcreteCategory.congr_hom (Z.left.presheaf.map_comp (homOfLE D.le).op
      (homOfLE hd).op) c).symm⟩

instance : SMul Γ(Z.left, V) (RelativeForm p N i V) := ⟨smulHom⟩

lemma smul_eval (c : Γ(Z.left, V)) (η : RelativeForm p N i V) (D : FormDomain p V)
    (v : Fin i → vectorFields X D.base) :
    (c • η).eval D v = Z.left.presheaf.map (homOfLE D.le).op c • η.eval D v := rfl

instance : Module Γ(Z.left, V) (RelativeForm p N i V) where
  one_smul η := ext fun D v => (smul_eval 1 η D v).trans
    ((congrArg (fun r : Γ(Z.left, D.dom) => r • η.eval D v) (map_one _)).trans (one_smul _ _))
  mul_smul c c' η := ext fun D v => (smul_eval (c * c') η D v).trans
    ((congrArg (fun r : Γ(Z.left, D.dom) => r • η.eval D v) (map_mul _ c c')).trans (mul_smul _ _ _))
  smul_zero c := ext fun D v => (smul_eval c 0 D v).trans (smul_zero _)
  smul_add c η θ := ext fun D v => (smul_eval c (η + θ) D v).trans (smul_add _ _ _)
  add_smul c c' η := ext fun D v => (smul_eval (c + c') η D v).trans
    ((congrArg (fun r : Γ(Z.left, D.dom) => r • η.eval D v) (map_add _ c c')).trans (add_smul _ _ _))
  zero_smul η := ext fun D v => (smul_eval 0 η D v).trans
    ((congrArg (fun r : Γ(Z.left, D.dom) => r • η.eval D v) (map_zero _)).trans (zero_smul _ _))

lemma restrict_smul (h : V' ≤ V) (c : Γ(Z.left, V)) (η : RelativeForm p N i V) :
    restrict h (c • η) = Z.left.presheaf.map (homOfLE h).op c • restrict h η :=
  ext fun D v => (smul_eval c η (D.map h) v).trans
    ((congrArg (fun r : Γ(Z.left, D.dom) => r • η.eval (D.map h) v)
      (ConcreteCategory.congr_hom
        (Z.left.presheaf.map_comp (homOfLE h).op (homOfLE D.le).op) c)).trans
      (smul_eval _ (restrict h η) D v).symm)

end RelativeForm

variable (p N i)

/-- The forms of degree `i` as a presheaf of abelian groups. -/
def relativeFormAb : TopCat.Presheaf AddCommGrpCat.{u} Z.left.toTopCat where
  obj V := AddCommGrpCat.of (RelativeForm p N i V.unop)
  map j := AddCommGrpCat.ofHom (RelativeForm.restrict j.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (V : Z.left.Opensᵒᵖ) :
    Module (Z.left.ringCatSheaf.obj.obj V) ((relativeFormAb p N i).obj V) :=
  (inferInstance : Module Γ(Z.left, V.unop) (RelativeForm p N i V.unop))

variable {p N i}

/-- The value on a domain of the glueing of compatible forms. -/
lemma existsUnique_glue {ι : Type u} {U : ι → Z.left.Opens} (sf : ∀ j, RelativeForm p N i (U j))
    (hsf : ∀ j j', RelativeForm.restrict (inf_le_left : U j ⊓ U j' ≤ U j) (sf j) =
      RelativeForm.restrict (inf_le_right : U j ⊓ U j' ≤ U j') (sf j'))
    (D : FormDomain p (iSup U)) (v : Fin i → vectorFields X D.base) :
    ∃! s : PullSections p N D.le_preimage, ∀ j,
      PullSections.res (D.inter (U j)).le_preimage inf_le_left s = (sf j).eval (D.inter (U j)) v := by
  refine TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf _).obj N)
    (fun j => D.dom ⊓ U j) D.dom (fun j => homOfLE inf_le_left)
    (fun z hz => ?_) (fun j => (sf j).eval (D.inter (U j)) v) fun j j' => ?_
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (D.le hz)
    exact Opens.mem_iSup.2 ⟨j, hz, hj⟩
  · let E : FormDomain p (U j ⊓ U j') :=
      .mk D.base ((D.dom ⊓ U j) ⊓ (D.dom ⊓ U j'))
        (fun _ hz => ⟨hz.1.2, hz.2.2⟩) fun _ hz => D.le_preimage hz.1.1
    have h₁ := (sf j).res_eval (D.inter (U j)) (E.map inf_le_left) le_rfl inf_le_left v
    have h₂ := (sf j').res_eval (D.inter (U j')) (E.map inf_le_right) le_rfl inf_le_right v
    exact h₁.trans ((DFunLike.congr_fun (congrArg (fun η => η.eval E) (hsf j j')) _).trans h₂.symm)

lemma PullSections.res_pullSmul {U : X.left.Opens} {W W' : Z.left.Opens}
    {h : W ≤ p.left ⁻¹ᵁ U} (h' : W' ≤ p.left ⁻¹ᵁ U) (j : W' ≤ W) (a : Γ(X.left, U))
    (s : PullSections p N h) :
    PullSections.res h' j (a • s) = a • PullSections.res h' j s :=
  (RelativeForm.res_smul h' j (pullSection p h a) s).trans
    (congrArg (fun r : Γ(Z.left, W') => r • PullSections.res h' j s)
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map p.left h (homOfLE j).op) a))

lemma PullSections.res_res {U U' U'' : X.left.Opens} {W W' W'' : Z.left.Opens}
    {h : W ≤ p.left ⁻¹ᵁ U} (h' : W' ≤ p.left ⁻¹ᵁ U') (h'' : W'' ≤ p.left ⁻¹ᵁ U'')
    (j : W' ≤ W) (j' : W'' ≤ W') (s : PullSections p N h) :
    PullSections.res h'' j' (PullSections.res h' j s) = PullSections.res h'' (j'.trans j) s :=
  (ConcreteCategory.congr_hom (N.presheaf.map_comp (homOfLE j).op (homOfLE j').op) s).symm

namespace RelativeForm

variable {ι : Type u} {U : ι → Z.left.Opens} (sf : ∀ j, RelativeForm p N i (U j))
  (hsf : ∀ j j', RelativeForm.restrict (inf_le_left : U j ⊓ U j' ≤ U j) (sf j) =
    RelativeForm.restrict (inf_le_right : U j ⊓ U j' ≤ U j') (sf j'))

/-- The value of the glueing of compatible forms. -/
def glueAt (D : FormDomain p (iSup U)) (v : Fin i → vectorFields X D.base) :
    PullSections p N D.le_preimage :=
  (existsUnique_glue sf hsf D v).choose

lemma res_glueAt (D : FormDomain p (iSup U)) (v : Fin i → vectorFields X D.base) (j : ι) :
    PullSections.res (D.inter (U j)).le_preimage inf_le_left (glueAt sf hsf D v) =
      (sf j).eval (D.inter (U j)) v :=
  (existsUnique_glue sf hsf D v).choose_spec.1 j

lemma eq_glueAt {D : FormDomain p (iSup U)} {v : Fin i → vectorFields X D.base}
    {t : PullSections p N D.le_preimage}
    (ht : ∀ j, PullSections.res (D.inter (U j)).le_preimage inf_le_left t =
      (sf j).eval (D.inter (U j)) v) : t = glueAt sf hsf D v :=
  (existsUnique_glue sf hsf D v).choose_spec.2 t ht

/-- The alternating map given by glueing on a domain. -/
def glueMap (D : FormDomain p (iSup U)) :
    vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections p N D.le_preimage where
  toFun := glueAt sf hsf D
  map_update_add' {_} v l x y := (eq_glueAt sf hsf fun j =>
    (map_add _ _ _).trans ((congrArg₂ (· + ·) (res_glueAt sf hsf D _ j)
      (res_glueAt sf hsf D _ j)).trans
        (((sf j).eval (D.inter (U j))).map_update_add v l x y).symm)).symm
  map_update_smul' {_} v l a x := (eq_glueAt sf hsf fun j =>
    (PullSections.res_pullSmul _ _ a _).trans ((congrArg (a • ·) (res_glueAt sf hsf D _ j)).trans
      (((sf j).eval (D.inter (U j))).map_update_smul v l a x).symm)).symm
  map_eq_zero_of_eq' v l l' hv hl := (eq_glueAt sf hsf fun j =>
    (map_zero _).trans (((sf j).eval (D.inter (U j))).map_eq_zero_of_eq v hv hl).symm).symm

lemma res_glueAt_eq (D D' : FormDomain p (iSup U)) (hb : D'.base ≤ D.base) (hd : D'.dom ≤ D.dom)
    (v : Fin i → vectorFields X D.base) :
    PullSections.res D'.le_preimage hd (glueAt sf hsf D v) =
      glueAt sf hsf D' fun j => restrictVectorField hb (v j) :=
  eq_glueAt sf hsf fun j =>
    (((PullSections.res_res _ _ hd inf_le_left _).trans
      (PullSections.res_res (D.inter (U j)).le_preimage (D'.inter (U j)).le_preimage inf_le_left
        (inf_le_inf_right (U j) hd) _).symm).trans
      (congrArg (PullSections.res _ _) (res_glueAt sf hsf D v j))).trans
        ((sf j).res_eval (D.inter (U j)) (D'.inter (U j)) hb (inf_le_inf_right _ hd) v)

/-- The glueing of compatible forms. -/
def glue : RelativeForm p N i (iSup U) := ⟨glueMap sf hsf, res_glueAt_eq sf hsf⟩

lemma restrict_glue (j : ι) : restrict (le_iSup U j) (glue sf hsf) = sf j :=
  ext fun D v => (eq_glueAt sf hsf (D := D.map (le_iSup U j)) fun j' =>
    let E : FormDomain p (U j ⊓ U j') :=
      .mk D.base (D.dom ⊓ U j') (fun _ hz => ⟨D.le hz.1, hz.2⟩) (inf_le_left.trans D.le_preimage)
    ((sf j).res_eval D (E.map inf_le_left) le_rfl inf_le_left v).trans
      (DFunLike.congr_fun (congrArg (fun η => η.eval E) (hsf j j')) v)).symm

lemma eq_glue (t : RelativeForm p N i (iSup U)) (ht : ∀ j, restrict (le_iSup U j) t = sf j) :
    t = glue sf hsf :=
  ext fun D v => eq_glueAt sf hsf fun j =>
    (t.res_eval D ((D.inter (U j)).map (le_iSup U j)) le_rfl inf_le_left v).trans
      (DFunLike.congr_fun (congrArg (fun η => η.eval (D.inter (U j))) (ht j)) _)

end RelativeForm

theorem relativeFormAb_isSheaf : (relativeFormAb p N i).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  exact ⟨RelativeForm.glue sf hsf, RelativeForm.restrict_glue sf hsf,
    RelativeForm.eq_glue sf hsf⟩

variable (p N i)

/-- The sheaf of forms of degree `i` along `X` with values in `N`. -/
def relativeFormSheaf : Z.left.Modules where
  val := PresheafOfModules.ofPresheaf (R := Z.left.ringCatSheaf.obj) (relativeFormAb p N i)
    fun V V' j (c : Γ(Z.left, V.unop)) (η : RelativeForm p N i V.unop) =>
      RelativeForm.restrict_smul j.unop.le c η
  isSheaf := relativeFormAb_isSheaf

variable {p N i}

variable {N' : Z.left.Modules}

/-- A map of modules on the sections over an open lying over `U`. -/
def PullSections.map (φ : N ⟶ N') {U : X.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) :
    PullSections p N h →ₗ[Γ(X.left, U)] PullSections p N' h where
  toFun := (φ.app W).hom
  map_add' := map_add _
  map_smul' a s := (φ.val.app (op W)).hom.map_smul (pullSection p h a) s

lemma PullSections.res_map (φ : N ⟶ N') {U U' : X.left.Opens} {W W' : Z.left.Opens}
    {h : W ≤ p.left ⁻¹ᵁ U} (h' : W' ≤ p.left ⁻¹ᵁ U') (j : W' ≤ W) (s : PullSections p N h) :
    PullSections.res h' j (PullSections.map φ h s) =
      PullSections.map φ h' (PullSections.res h' j s) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE j).op) s).symm

/-- The map of forms induced by a map of the values. -/
def RelativeForm.mapValues (φ : N ⟶ N') :
    RelativeForm p N i V →ₗ[Γ(Z.left, V)] RelativeForm p N' i V where
  toFun η := ⟨fun D => (PullSections.map φ D.le_preimage).compAlternatingMap (η.eval D),
    fun D D' hb hd v => (PullSections.res_map φ D'.le_preimage hd (η.eval D v)).trans
      (congrArg (PullSections.map φ D'.le_preimage) (η.res_eval D D' hb hd v))⟩
  map_add' η θ := RelativeForm.ext fun D v => map_add (PullSections.map φ D.le_preimage) _ _
  map_smul' c η := RelativeForm.ext fun D v =>
    (φ.val.app (op D.dom)).hom.map_smul (Z.left.presheaf.map (homOfLE D.le).op c) (η.eval D v)

variable (p i) in
/-- The map of sheaves of forms induced by a map of the values. -/
def relativeFormMap (φ : N ⟶ N') : relativeFormSheaf p N i ⟶ relativeFormSheaf p N' i :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom
        (RelativeForm.mapValues φ : RelativeForm p N i V.unop →ₗ[_] RelativeForm p N' i V.unop).toAddMonoidHom
      naturality := fun _ _ _ => rfl }
    fun V c η => (RelativeForm.mapValues φ : RelativeForm p N i V.unop →ₗ[_] RelativeForm p N' i V.unop).map_smul c η⟩

variable (p i) in
/-- The functor sending an `O_Z`-module `N` to the sheaf of forms of degree `i` along `X` with
values in `N`: on an open `V`, compatible families of `Γ(X, U)`-linear alternating maps from the
`i`-tuples of vector fields on an open `U` of `X` to the sections of `N` on an open of `V` lying
over `U`.

See more: standard textbooks
Convention: for `X` smooth this is `p^* Ωⁱ_X ⊗ N`. -/
def relativeForms : Z.left.Modules ⥤ Z.left.Modules where
  obj N := relativeFormSheaf p N i
  map φ := relativeFormMap p i φ
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (relativeForms p i).Additive where
  map_add := rfl

end ClassicalLanglands
