import Canon.AlgebraicGeometry.Sites.TorsorSheaf.Cech
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe w' w v u v' u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MonObj

noncomputable section

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type w'} {U : I → C}

/-- The trivialization `t ↦ c|_V · t` of the trivial torsor `G` over `X`, for `c ∈ G(X)`. -/
def leftMulTrivialization {X : C} (c : G.obj (op X)) :
    (RightAction.regular G).Trivialization X where
  iso := NatIso.ofComponents
    (fun V => Equiv.toIso (X := G.obj (op V.unop.left)) (Y := G.obj (op V.unop.left))
      (Equiv.mulLeft (G.map V.unop.hom.op c)))
    (by
      intro V W f
      ext t
      change G.map W.unop.hom.op c * G.map f.unop.left.op (show G.obj (op V.unop.left) from t) =
        G.map f.unop.left.op (G.map V.unop.hom.op c * (show G.obj (op V.unop.left) from t))
      rw [map_mul, ← Over.w f.unop, op_comp, Functor.map_comp_apply])
  iso_act V t g :=
    (_root_.mul_assoc (G.map V.unop.hom.op c : G.obj (op V.unop.left)) t g).symm

/-- Milne's trivial family `g_ij = 1` is a 1-cocycle (Mathlib's `OneCocycle`, whose cocycle
law is Milne's `g_ij g_jk = g_ik`).
Catalogue: nt-def-ech-1-cocycle-nonabelian. -/
theorem exists_oneCocycle_ev_eq_one (G : Cᵒᵖ ⥤ GrpCat.{w}) (U : I → C) :
    ∃ g : OneCocycle G U, ∀ (i j : I) (X : C) (x : X ⟶ U i) (y : X ⟶ U j), g.ev i j x y = 1 :=
  ⟨{ ev := fun _ _ _ _ _ => 1
     ev_precomp := fun _ _ _ _ _ _ _ => map_one _
     ev_trans := fun _ _ _ _ _ _ _ => mul_one _ }, fun _ _ _ _ _ => rfl⟩

/-- For the trivial torsor `G` trivialized over `Uᵢ` by `t ↦ cᵢ t` (so `sᵢ = cᵢ⁻¹`), the cocycle
is `g_ij = cᵢ| (cⱼ|)⁻¹`, the element with `sᵢ g_ij = sⱼ`.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
theorem cocycle_leftMulTrivialization_ev (c : ZeroCochain G U) (i j : I) {X : C}
    (x : X ⟶ U i) (y : X ⟶ U j) :
    ((RightAction.regular G).cocycle fun i => leftMulTrivialization (c i)).ev i j x y =
      G.map x.op (c i) * (G.map y.op (c j))⁻¹ := by
  change G.map x.op (c i) * G.map y.op ((G.map (𝟙 (U j)).op (c j))⁻¹ * 1) = _
  simp

/-- The trivial torsor, trivialized by left multiplications, has the trivial class in
`Ȟ¹(𝒰, G)`.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
theorem cocycle_leftMulTrivialization_class (c : ZeroCochain G U) :
    ((RightAction.regular G).cocycle fun i => leftMulTrivialization (c i)).class = 1 :=
  OneCocycle.IsCohomologous.class_eq ⟨c⁻¹, fun i j X x y => by
    rw [cocycle_leftMulTrivialization_ev]
    simp⟩

namespace RightAction

variable {T : Cᵒᵖ ⥤ Type w} {a : RightAction G T}

/-- A trivialization `τ` over `X` is natural along `x : Y ⟶ X`. -/
theorem Trivialization.hom_map {X Y : C} (τ : a.Trivialization X) (x : Y ⟶ X)
    (t : T.obj (op X)) :
    τ.iso.hom.app (op (Over.mk x)) (T.map x.op t) =
      G.map x.op (τ.iso.hom.app (op (Over.mk (𝟙 X))) t) :=
  NatTrans.naturality_apply τ.iso.hom (Over.homMk x : Over.mk x ⟶ Over.mk (𝟙 X)).op t

/-- Every section is `t = s| τ(t)` for `s = τ⁻¹(1)`. -/
theorem Trivialization.eq_act_unitSection {X Y : C} (τ : a.Trivialization X) (x : Y ⟶ X)
    (t : T.obj (op Y)) :
    t = a.act (T.map x.op τ.unitSection) (τ.iso.hom.app (op (Over.mk x)) t) := by
  have hs : T.map x.op τ.unitSection = τ.iso.inv.app (op (Over.mk x)) (1 : G.obj (op Y)) := by
    have h := NatTrans.naturality_apply τ.iso.inv
      (Over.homMk x : Over.mk x ⟶ Over.mk (𝟙 X)).op (1 : G.obj (op X))
    exact h.symm.trans (congrArg _ (map_one (G.map x.op).hom))
  have h1 : (show G.obj (op Y) from
      τ.iso.hom.app (op (Over.mk x)) (T.map x.op τ.unitSection)) = 1 := by
    rw [hs]; exact Iso.inv_hom_id_app_apply _ _ _
  set u : G.obj (op Y) := τ.iso.hom.app (op (Over.mk x)) t with hu
  have h := τ.iso_act (op (Over.mk x)) (T.map x.op τ.unitSection) u
  rw [h1, _root_.one_mul] at h
  have h' := congrArg (τ.iso.inv.app (op (Over.mk x))) (h.trans hu)
  rw [Iso.hom_inv_id_app_apply] at h'
  exact (h'.trans (Iso.hom_inv_id_app_apply _ _ _)).symm

/-- Two trivializations over `X` differ by left multiplication by
`c = τ'(τ⁻¹(1)) ∈ G(X)`: `τ'(t) = c| τ(t)`. -/
theorem Trivialization.hom_eq_mul {X Y : C} (τ τ' : a.Trivialization X) (x : Y ⟶ X)
    (t : T.obj (op Y)) (u : G.obj (op Y)) (hu : τ.iso.hom.app (op (Over.mk x)) t = u) :
    τ'.iso.hom.app (op (Over.mk x)) t =
      G.map x.op (τ'.iso.hom.app (op (Over.mk (𝟙 X))) τ.unitSection) * u := by
  have e := τ.eq_act_unitSection x t
  rw [hu] at e
  have h := τ'.iso_act (op (Over.mk x)) (T.map x.op τ.unitSection) u
  rw [τ'.hom_map] at h
  exact (congrArg (τ'.iso.hom.app (op (Over.mk x))) e).trans h

/-- Independence of choice: cocycles of any two families of trivializations are cohomologous,
via `cᵢ = τ'ᵢ(τᵢ⁻¹(1))`, `g'_ij = cᵢ| g_ij (cⱼ|)⁻¹`. -/
theorem cocycle_isCohomologous (τ τ' : ∀ i, a.Trivialization (U i)) :
    (a.cocycle τ).IsCohomologous (a.cocycle τ') :=
  ⟨fun i => (τ' i).iso.hom.app (op (Over.mk (𝟙 (U i)))) (τ i).unitSection, fun i j X x y => by
    have e2 : a.act (T.map y.op (τ' j).unitSection)
        (G.map y.op ((τ' j).iso.hom.app (op (Over.mk (𝟙 (U j)))) (τ j).unitSection)) =
          T.map y.op (τ j).unitSection := by
      rw [← (τ' j).hom_map]; exact ((τ' j).eq_act_unitSection y _).symm
    have e1 := (τ' i).iso_act (op (Over.mk x)) (T.map y.op (τ' j).unitSection)
      (G.map y.op ((τ' j).iso.hom.app (op (Over.mk (𝟙 (U j)))) (τ j).unitSection))
    exact ((τ i).hom_eq_mul (τ' i) x _ _ rfl).symm.trans ((congrArg _ e2.symm).trans e1)⟩
/-- Independence of choice (Milne §11, p. 77): the class `c(S)` picked by `Classical.choice` is
the class of the cocycle of ANY family of trivializations over the covering.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
theorem cohomologyClass_eq_class (J : GrothendieckTopology C) (hU : a.IsTrivializingCovering J U)
    (τ : ∀ i, a.Trivialization (U i)) : a.cohomologyClass J hU = (a.cocycle τ).class :=
  (cocycle_isCohomologous _ τ).class_eq

/-- The trivial torsor `G` has the trivial class `c(G) = 1`, for every trivializing covering.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
theorem cohomologyClass_regular (J : GrothendieckTopology C)
    (h : (RightAction.regular G).IsTrivializingCovering J U) :
    (RightAction.regular G).cohomologyClass J h = 1 := by
  rw [cohomologyClass_eq_class J h fun i => leftMulTrivialization ((1 : ZeroCochain G U) i)]
  exact cocycle_leftMulTrivialization_class 1

end RightAction

end CategoryTheory.PresheafOfGroups

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {G Z T : Over S} [GrpObj G] [RightActObj G Z] [RightActObj G T]
  {c : InnerTwist G T}

attribute [local instance] RightActObj.toModObjInv

/-- The action `[z, t] h = [z, h⁻¹ t]` on `Z - T` is a right action of `G^τ`:
`[z, (h h')⁻¹ t] = ([z, t] h) h'`.
Catalogue: nt-con-subtraction-of-torsors. -/
theorem TorsorSubtraction.π_mul_inv_smul (s : TorsorSubtraction G Z T c) {U : Over S}
    (z : U ⟶ Z) (t : U ⟶ T) (h h' : U ⟶ c.obj) :
    letI := c.modObj
    (s.contractedProduct.π.app (op U) (Quot.mk _ (z, (h * h')⁻¹ • t)) :
        U ⟶ s.contractedProduct.obj) =
      lift (lift (s.contractedProduct.π.app (op U) (Quot.mk _ (z, t))) h ≫ RightActObj.act) h' ≫
        RightActObj.act := by
  let _ := c.modObj
  rw [_root_.mul_inv_rev, mul_smul, s.π_act z (h⁻¹ • t) h', s.π_act z t h]

/-- `Z - T` is formed with the inverse torsor `T⁻¹`: `[z g, t] = [z, t g⁻¹]`.
Catalogue: nt-con-subtraction-of-torsors. -/
theorem TorsorSubtraction.π_act_left (s : TorsorSubtraction G Z T c) {U : Over S}
    (z : U ⟶ Z) (t : U ⟶ T) (g : U ⟶ G) :
    s.contractedProduct.π.app (op U) (Quot.mk _ (lift z g ≫ RightActObj.act, t)) =
      s.contractedProduct.π.app (op U) (Quot.mk _ (z, lift t g⁻¹ ≫ RightActObj.act)) :=
  congrArg _ (Quot.sound ⟨g, rfl, by
    change lift t g⁻¹ ≫ RightActObj.act = lift g t ≫ lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act
    rw [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst]⟩).symm

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable (C : Type u) [Category.{v} C] (Γ : Type) [Group Γ]

/-- The constant fibred category with fibre `SingleObj Γ` and identity pullbacks. -/
abbrev constSingleObj : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const Cᵒᵖ).obj (Cat.of (SingleObj Γ))).toPseudofunctor'

/-- The constant presheaf of groups with value `Γ`. -/
abbrev constGrp : Cᵒᵖ ⥤ GrpCat.{0} := (Functor.const Cᵒᵖ).obj (GrpCat.of Γ)

/-- The tautological `Γ ≃* Aut(⋆)` in `SingleObj Γ`. -/
abbrev singleObjAut : Γ ≃* Aut (SingleObj.star Γ) := toUnits.trans (Units.toAut Γ)

/-- For `Γ = D₃` nonabelian, `SingleObj Γ` is bound by the band of the constant group `Γ`, with
the identifications `Γ ≃* Aut(⋆)` over the whole of every `U`: conjugation by an isomorphism
`ψ : ⋆ ≅ ⋆` is the inner automorphism by `ψ`, so a binding must allow (locally) inner
automorphisms, not only the identity.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem nonempty_binding_constSingleObj_dihedral (J : GrothendieckTopology C) :
    Nonempty ((constSingleObj C (DihedralGroup 3)).Binding J (constGrp C (DihedralGroup 3))) :=
  ⟨{ sieve := fun _ => ⊤
     sieve_mem := fun {U} _ => J.top_mem U
     bind := fun _ _ _ _ _ => singleObjAut (DihedralGroup 3)
     map_bind := fun _ _ _ _ _ _ => by
       change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
       rw [Category.id_comp]
       exact (Category.comp_id _).symm
     locallyInner := fun {_ _ _ _ W} _ _ _ _ _ _ _ _ ψ => ⟨⊤, J.top_mem W, fun _ _ _ =>
       ⟨show DihedralGroup 3 from ψ.hom, fun _ _ g => by
        change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
        simp only [Category.id_comp]
        erw [Category.comp_id]
        have hψ : (show DihedralGroup 3 from ψ.inv) = (show DihedralGroup 3 from ψ.hom)⁻¹ :=
          eq_inv_of_mul_eq_one_left ψ.hom_inv_id
        change (show DihedralGroup 3 from ψ.hom) * (show DihedralGroup 3 from g) *
          (show DihedralGroup 3 from ψ.inv) = (show DihedralGroup 3 from ψ.hom) *
          (show DihedralGroup 3 from g) * (show DihedralGroup 3 from ψ.hom)⁻¹
        rw [hψ]⟩⟩ }⟩
/-- The trivial group does not bind `SingleObj D₃` over an object `X` not covered by the empty
sieve: some member `f : V ⟶ X` of the binding sieve of `⋆` carries an isomorphism
`G(V) ≃ Aut(⋆|_V)`, and `Aut(⋆) ≅ D₃` has more than one element.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem not_nonempty_binding_constSingleObj_punit (J : GrothendieckTopology C) (X : C)
    (hX : ⊥ ∉ J X) :
    ¬ Nonempty ((constSingleObj C (DihedralGroup 3)).Binding J (constGrp C PUnit)) := by
  rintro ⟨b⟩
  let x : (constSingleObj C (DihedralGroup 3)).obj (.mk (op X)) :=
    SingleObj.star (DihedralGroup 3)
  obtain ⟨V, f, hf⟩ : ∃ (V : C) (f : V ⟶ X), b.sieve x f := by
    by_contra h
    push Not at h
    refine hX ?_
    convert b.sieve_mem x
    ext V f
    simp [h]
  have h := (b.bind x f hf (𝟙 V)).symm.injective (Subsingleton.elim (α := PUnit.{1})
    ((b.bind x f hf (𝟙 V)).symm (singleObjAut (DihedralGroup 3) (DihedralGroup.r 1)))
    ((b.bind x f hf (𝟙 V)).symm (singleObjAut (DihedralGroup 3) 1)))
  have h1 := (singleObjAut (DihedralGroup 3)).injective h
  exact absurd h1 (by decide)

/-- The identity transformation of a bound fibred category respects its binding (this is
the binding's own compatibility `locallyInner`, the identity's naturality being unitors). -/
theorem respectsBinding_id {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {G : Cᵒᵖ ⥤ GrpCat.{w}} (b : F.Binding J G) :
    RespectsBinding b b (StrongTrans.id F) := by
  intro U U' V V' W x y f hf f' hf' a a' ψ
  obtain ⟨R, hR, H⟩ := b.locallyInner f hf f' hf' a a' ψ
  refine ⟨R, hR, fun V'' d hd => ?_⟩
  obtain ⟨h, hh⟩ := H d hd
  refine ⟨h, fun W' k g => ?_⟩
  rw [← hh k g]
  simp [StrongTrans.id]

/-- The binding of `SingleObj Γ` by the band of the constant group `Γ`, with the tautological
identifications `Γ ≃* Aut(⋆)` over the whole of every `U` (sieve `⊤`). -/
def constSingleObjBinding (J : GrothendieckTopology C) :
    (constSingleObj C Γ).Binding J (constGrp C Γ) where
  sieve _ := ⊤
  sieve_mem {U} _ := J.top_mem U
  bind _ _ _ _ _ := singleObjAut Γ
  map_bind _ _ _ _ _ _ := by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp]
    exact (Category.comp_id _).symm
  locallyInner {_ _ _ _ W} _ _ _ _ _ _ _ _ ψ := ⟨⊤, J.top_mem W, fun _ _ _ =>
    ⟨show Γ from ψ.hom, fun _ _ g => by
      change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      simp only [Category.id_comp]
      erw [Category.comp_id]
      have hψ : (show Γ from ψ.inv) = (show Γ from ψ.hom)⁻¹ :=
        eq_inv_of_mul_eq_one_left ψ.hom_inv_id
      change (show Γ from ψ.hom) * (show Γ from g) * (show Γ from ψ.inv) =
        (show Γ from ψ.hom) * (show Γ from g) * (show Γ from ψ.hom)⁻¹
      rw [hψ]⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The strong transformation of `constSingleObj Γ` induced by an endomorphism `σ` of `Γ`:
`SingleObj.mapHom σ` on every fibre, with identity naturality. -/
def constSingleObjMap (σ : Γ →* Γ) :
    StrongTrans (constSingleObj C Γ) (constSingleObj C Γ) where
  app _ := (SingleObj.mapHom Γ Γ σ).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro _ _ f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id _ := by
    ext x
    simp
    rfl
  naturality_comp f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    ext x
    simp
    rfl

/-- The identity of `SingleObj Γ`, for any group `Γ`, respects its binding by the band of the
constant group `Γ`: the condition allows the inner automorphism by the comparison `ψ`, which is
not the identity when `Γ` is nonabelian.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem respectsBinding_id_constSingleObj (J : GrothendieckTopology C) :
    RespectsBinding (constSingleObjBinding C Γ J) (constSingleObjBinding C Γ J)
      (StrongTrans.id (constSingleObj C Γ)) :=
  respectsBinding_id _

/-- Over an object `X` not covered by the empty sieve, the transformation of
`SingleObj Γ` induced by an endomorphism `σ` of `Γ` that is not an inner automorphism does not
respect the binding by the band of `Γ`: at `x = y = ⋆` over `X` and `ψ = 𝟙`, the condition
would make `σ` conjugation by some `h`. -/
theorem not_respectsBinding_constSingleObjMap (J : GrothendieckTopology C) (X : C)
    (hX : ⊥ ∉ J X) (σ : Γ →* Γ) (hσ : ∀ c : Γ, ∃ g : Γ, σ g ≠ c * g * c⁻¹) :
    ¬ RespectsBinding (constSingleObjBinding C Γ J) (constSingleObjBinding C Γ J)
      (constSingleObjMap C Γ σ) := by
  intro H
  obtain ⟨R, hR, H'⟩ := H (x := SingleObj.star Γ) (y := SingleObj.star Γ) (𝟙 X) trivial
    (𝟙 X) trivial (𝟙 X) (𝟙 X) (Iso.refl _)
  obtain ⟨V, d, hd⟩ : ∃ (V : C) (d : V ⟶ X), R d := by
    by_contra h
    push Not at h
    refine hX ?_
    convert hR
    ext V d
    simp [h]
  obtain ⟨h, hh⟩ := H' d hd
  obtain ⟨g, hg⟩ := hσ h
  have e : (1 : Γ) * 1 * 1 * σ (1 * g * 1) * 1 * 1 * 1 =
      (show Γ from h) * g * (show Γ from h)⁻¹ := hh (𝟙 V) g
  simp only [_root_.mul_one, _root_.one_mul] at e
  exact hg e

/-- Inversion on `Γ = Multiplicative (ZMod 3)`, a non-inner automorphism (`Γ` is abelian and
`g⁻¹ ≠ g` for `g = ofAdd 1`), induces a transformation of `SingleObj Γ` that does NOT respect the
binding by the band of `Γ`, over any object `X` not covered by the empty sieve.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem not_respectsBinding_constSingleObjMap_inv (J : GrothendieckTopology C) (X : C)
    (hX : ⊥ ∉ J X) :
    ¬ RespectsBinding (constSingleObjBinding C (Multiplicative (ZMod 3)) J)
      (constSingleObjBinding C (Multiplicative (ZMod 3)) J)
      (constSingleObjMap C (Multiplicative (ZMod 3)) invMonoidHom) :=
  not_respectsBinding_constSingleObjMap C _ J X hX _ fun _ =>
    ⟨Multiplicative.ofAdd 1, by rw [mul_inv_cancel_comm]; decide⟩

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory AlgebraicGeometry

/-- The constant fibred category `SingleObj D₃` over the fpqc site of `Spec ℤ`, bound by the band
of the constant group `D₃`, identified over the whole of every `U` (sieve `⊤`): `g ↦ g ∈ Aut(⋆)`,
conjugation by `ψ : ⋆ ≅ ⋆` being inner by `ψ` (nonabelian `D₃`, not merely the identity).
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def bindingConstSingleObjDihedralSpecZ :
    (constSingleObj (Over (Spec (CommRingCat.of ℤ))) (DihedralGroup 3)).Binding
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of ℤ)))
      (constGrp (Over (Spec (CommRingCat.of ℤ))) (DihedralGroup 3)) where
  sieve _ := ⊤
  sieve_mem {U} _ := (Scheme.fpqcTopology.over _).top_mem U
  bind _ _ _ _ _ := singleObjAut (DihedralGroup 3)
  map_bind _ _ _ _ _ _ := by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp]
    exact (Category.comp_id _).symm
  locallyInner {_ _ _ _ W} _ _ _ _ _ _ _ _ ψ :=
    ⟨⊤, (Scheme.fpqcTopology.over _).top_mem W, fun _ _ _ =>
      ⟨show DihedralGroup 3 from ψ.hom, fun _ _ g => by
        change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
        simp only [Category.id_comp]
        erw [Category.comp_id]
        have hψ : (show DihedralGroup 3 from ψ.inv) = (show DihedralGroup 3 from ψ.hom)⁻¹ :=
          eq_inv_of_mul_eq_one_left ψ.hom_inv_id
        change (show DihedralGroup 3 from ψ.hom) * (show DihedralGroup 3 from g) *
          (show DihedralGroup 3 from ψ.inv) = (show DihedralGroup 3 from ψ.hom) *
          (show DihedralGroup 3 from g) * (show DihedralGroup 3 from ψ.hom)⁻¹
        rw [hψ]⟩⟩

attribute [local instance] uliftCategory

/-- The one-point category `ULift (Discrete PUnit)`, objects in `Type 1`, morphisms in
`Type`. -/
abbrev pointCat : Cat.{0, 1} := Cat.of (ULift.{1} (Discrete PUnit.{1}))

/-- Any two parallel morphisms of the one-point category are equal. -/
theorem pointCat_hom_eq {a b : pointCat} (f g : a ⟶ b) : f = g := by
  change a.down ⟶ b.down at f g
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The unique morphism between two objects of the one-point category. -/
def pointCatHom (a b : pointCat) : a ⟶ b :=
  (eqToHom (Discrete.ext (Subsingleton.elim _ _)) : a.down ⟶ b.down)

/-- The constant one-point fibred category over `X`. -/
abbrev cechPointStack (X : Scheme.{0}) : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  ((Functor.const (Over X)ᵒᵖ).obj pointCat).toPseudofunctor'

/-- The constant one-point fibred category is an fpqc stack: every descent datum is the unique
one. -/
theorem cechPointStack_isStack (X : Scheme.{0}) :
    (cechPointStack X).IsStack (Scheme.fpqcTopology.over X) :=
  IsStack.of_isStackFor fun U R _ => by
    rw [isStackFor_iff]
    have : ((cechPointStack X).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).Full :=
      ⟨fun {a b} ψ => ⟨𝟙 a, DescentData.hom_ext fun _ => pointCat_hom_eq _ _⟩⟩
    have : ((cechPointStack X).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).Faithful :=
      ⟨fun {_ _} {f g} _ => pointCat_hom_eq f g⟩
    have : ((cechPointStack X).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj :=
      ⟨fun D => ⟨ULift.up ⟨PUnit.unit⟩, ⟨DescentData.isoMk (fun _ => Iso.refl _)
        (fun _ _ _ _ _ _ _ _ => pointCat_hom_eq _ _)⟩⟩⟩
    exact { }

/-- Degenerate case: the one-point stack `X → X` is a gerbe (`B` of the trivial group). -/
theorem cechPointStack_isGerbe (X : Scheme.{0}) : (cechPointStack X).IsGerbe where
  toIsStack := cechPointStack_isStack X
  isGroupoid _ := ⟨fun _ => ⟨⟨pointCatHom _ _, pointCat_hom_eq _ _, pointCat_hom_eq _ _⟩⟩⟩
  locallyIso {U} hU _ _ := ⟨U, 𝟙 U, hU, show Flat (𝟙 U.left) from inferInstance,
    show Surjective (𝟙 U.left) from inferInstance,
    ⟨⟨pointCatHom _ _, pointCatHom _ _, pointCat_hom_eq _ _, pointCat_hom_eq _ _⟩⟩⟩
  locallyNonempty {U} hU := ⟨U, 𝟙 U, hU, show Flat (𝟙 U.left) from inferInstance,
    show Surjective (𝟙 U.left) from inferInstance, ⟨ULift.up ⟨PUnit.unit⟩⟩⟩

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry.Scheme

open CategoryTheory.Pseudofunctor

/-- The trivial sheaf of groups `U ↦ 1` on the fpqc site of `X`. -/
def trivialGrpSheaf (X : Scheme.{0}) : Sheaf (fpqcTopology.over X) GrpCat.{0} :=
  ⟨(Functor.const _).obj (GrpCat.of PUnit.{1}),
    Presheaf.isSheaf_of_isTerminal _ (GrpCat.isZero_of_subsingleton _).isTerminal⟩

attribute [local instance] uliftCategory in
/-- Degenerate case: the trivial gerbe `X → X` over `Spec ℤ` (the one-point stack, `B1`), bound
by the trivial sheaf of groups: `1 ≃* Aut(⋆) = 1`.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def boundGerbe_point : BoundGerbe (Spec (CommRingCat.of ℤ)) (trivialGrpSheaf _) where
  F := cechPointStack _
  isGerbe := cechPointStack_isGerbe _
  binding :=
    { sieve _ := ⊤
      sieve_mem {U} _ := (fpqcTopology.over _).top_mem U
      bind _ _ _ _ _ :=
        { toFun _ := 1
          invFun _ := PUnit.unit
          left_inv _ := rfl
          right_inv _ := Iso.ext (pointCat_hom_eq _ _)
          map_mul' _ _ := (mul_one 1).symm }
      map_bind _ _ _ _ _ _ := pointCat_hom_eq _ _
      locallyInner {_ _ _ _ W} _ _ _ _ _ _ _ _ _ := ⟨⊤, (fpqcTopology.over _).top_mem W,
        fun _ _ _ => ⟨PUnit.unit, fun _ _ _ => pointCat_hom_eq _ _⟩⟩ }

section IsEquivalent

variable {X : Scheme.{u}} {G : Sheaf (fpqcTopology.over X) GrpCat.{w}}

/-- The identity transformation of a `G`-gerbe respects its binding (this is the binding's
own compatibility `locallyInner`, the identity's naturality being unitors). -/
theorem BoundGerbe.respectsBinding_id (𝒳 : BoundGerbe X G) :
    𝒳.RespectsBinding 𝒳 (Pseudofunctor.StrongTrans.id 𝒳.F) := by
  intro U U' V V' W x y f hf f' hf' a a' ψ
  obtain ⟨R, hR, H⟩ := 𝒳.binding.locallyInner f hf f' hf' a a' ψ
  refine ⟨R, hR, fun V'' b hb => ?_⟩
  obtain ⟨h, hh⟩ := H b hb
  refine ⟨h, fun W' k g => ?_⟩
  rw [← hh k g]
  simp [Pseudofunctor.StrongTrans.id]

/-- `BoundGerbe.IsEquivalent` is reflexive: the identity, its own quasi-inverse, respects the
binding.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem BoundGerbe.isEquivalent_refl (𝒳 : BoundGerbe X G) : 𝒳.IsEquivalent 𝒳 :=
  ⟨Pseudofunctor.StrongTrans.id 𝒳.F, Pseudofunctor.StrongTrans.id 𝒳.F,
    fun _ => ⟨⟨Functor.leftUnitor _⟩, ⟨Functor.leftUnitor _⟩⟩,
    𝒳.respectsBinding_id, 𝒳.respectsBinding_id⟩

/-- `BoundGerbe.IsEquivalent` is symmetric.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem BoundGerbe.isEquivalent_symm {𝒳 𝒴 : BoundGerbe X G} (h : 𝒳.IsEquivalent 𝒴) :
    𝒴.IsEquivalent 𝒳 :=
  let ⟨e, e', he, h₁, h₂⟩ := h
  ⟨e', e, fun U => ⟨(he U).2, (he U).1⟩, h₂, h₁⟩

end IsEquivalent

/-- Degenerate reading at the point gerbe `X → X` over `Spec ℤ`: its identity respects its
binding.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem BoundGerbe.respectsBinding_id_boundGerbe_point :
    boundGerbe_point.RespectsBinding boundGerbe_point
      (Pseudofunctor.StrongTrans.id boundGerbe_point.F) :=
  boundGerbe_point.respectsBinding_id

/-- Degenerate reading at the point gerbe `X → X` over `Spec ℤ`: it is equivalent to itself.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
theorem BoundGerbe.isEquivalent_boundGerbe_point :
    boundGerbe_point.IsEquivalent boundGerbe_point :=
  boundGerbe_point.isEquivalent_refl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.TorsorSubtraction

section Model

attribute [local instance] RightActObj.regular

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The action of the trivial torsor on points is multiplication. -/
theorem regular_act {T : Over S} (x g : T ⟶ G) :
    lift x g ≫ RightActObj.act (M := G) (X := G) = x * g :=
  rfl

/-- Left multiplication `(t, u) ↦ h(u) t` by `h ∈ G(U)`, an equivariant endomorphism of the
trivial torsor. -/
def leftMulEnd {U : Over S} (h : U ⟶ G) : EquivariantEnd G G U :=
  ⟨(snd G U ≫ h) * fst G U, fun t u g => by
    simp only [regular_act, MonObj.comp_mul, lift_fst, lift_snd_assoc, _root_.mul_assoc]⟩

/-- `h₁ h₂ ↦ ψ_{h₁} ∘ ψ_{h₂}`. -/
theorem leftMulEnd_mul {U : Over S} (h₁ h₂ : U ⟶ G) :
    leftMulEnd G (h₁ * h₂) = leftMulEnd G h₁ * leftMulEnd G h₂ := Subtype.ext (by
  change (snd G U ≫ (h₁ * h₂)) * fst G U =
    lift ((snd G U ≫ h₂) * fst G U) (snd G U) ≫ ((snd G U ≫ h₁) * fst G U)
  simp only [MonObj.comp_mul, lift_fst, lift_snd_assoc, _root_.mul_assoc])

/-- Every equivariant endomorphism of the trivial torsor is `ψ(t, u) = ψ(1, u) t`. -/
theorem eq_leftMulEnd {U : Over S} (ψ : EquivariantEnd G G U) :
    ψ = leftMulEnd G (lift 1 (𝟙 U) ≫ ψ.1) := Subtype.ext (by
  have h := ψ.2 (V := G ⊗ U) 1 (snd G U) (fst G U)
  rw [regular_act, regular_act, _root_.one_mul, lift_fst_snd, Category.id_comp] at h
  change ψ.1 = (snd G U ≫ lift 1 (𝟙 U) ≫ ψ.1) * fst G U
  rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
  exact h)

/-- `G(U) ≃ Aut_G(G_U)`, `h ↦ (left multiplication by h)`. -/
def leftMulEquiv (U : Over S) : (U ⟶ G) ≃* (EquivariantEnd G G U)ˣ := by
  let φ : (U ⟶ G) →* EquivariantEnd G G U :=
    { toFun := leftMulEnd G
      map_one' := Subtype.ext (by
        change (snd G U ≫ 1) * fst G U = fst G U
        rw [MonObj.comp_one, _root_.one_mul])
      map_mul' := leftMulEnd_mul G }
  have hφ (h : U ⟶ G) : lift 1 (𝟙 U) ≫ (φ h).1 = h := by
    change lift 1 (𝟙 U) ≫ ((snd G U ≫ h) * fst G U) = h
    rw [MonObj.comp_mul, lift_snd_assoc, lift_fst, Category.id_comp, _root_.mul_one]
  refine MulEquiv.ofBijective ((Units.map φ).comp (toUnits (G := U ⟶ G)).toMonoidHom)
    ⟨fun a b e => ?_, fun ψ => ⟨lift 1 (𝟙 U) ≫ ψ.1.1, Units.ext ?_⟩⟩
  · rw [← hφ a, ← hφ b]
    exact congrArg (fun u : (EquivariantEnd G G U)ˣ => lift 1 (𝟙 U) ≫ u.1.1) e
  · exact (eq_leftMulEnd G ψ.1).symm

/-- The functor of points of `G` is `innerTwist G G`, as presheaves of groups. -/
def innerTwistRegularIso : yonedaGrpObj G ≅ innerTwist G G :=
  NatIso.ofComponents (fun U => (leftMulEquiv G U.unop).toGrpIso) fun {U V} f =>
    GrpCat.hom_ext <| MonoidHom.ext fun (h : U.unop ⟶ G) => Units.ext <| Subtype.ext (by
      change (snd G V.unop ≫ (f.unop ≫ h)) * fst G V.unop =
        G ◁ f.unop ≫ ((snd G U.unop ≫ h) * fst G U.unop)
      rw [MonObj.comp_mul, whiskerLeft_snd_assoc, whiskerLeft_fst])

/-- The inner twist `G^τ = G` of `G` by the trivial torsor `T = G`. -/
abbrev innerTwistRegular : InnerTwist G G :=
  ⟨G, innerTwistRegularIso G⟩

/-- The tautological left action of `G^τ = G` on `T = G` is left multiplication. -/
theorem innerTwistRegular_smul {U : Over S} (h t : U ⟶ G) :
    lift h t ≫ (InnerTwist.modObj (innerTwistRegular G)).smul = h * t := by
  change lift h t ≫ (β_ G G).hom ≫ ((snd G G ≫ 𝟙 G) * fst G G) = h * t
  rw [Category.comp_id, MonObj.comp_mul, braiding_hom_snd, braiding_hom_fst, MonObj.comp_mul,
    lift_fst, lift_snd]

section Subtraction

attribute [local instance] RightActObj.toModObjInv

/-- The left action `g · t = t g⁻¹` of the inverse `G⁻¹` of the trivial torsor. -/
theorem smul_regular_eq {U : Over S} (g t : U ⟶ G) : lift g t ≫ γ[G, G] = t * g⁻¹ := by
  change lift g t ≫ lift (snd G G) (fst G G)⁻¹ ≫ RightActObj.act (M := G) (X := G) = _
  rw [comp_lift_assoc, lift_snd, GrpObj.comp_inv, lift_fst, regular_act]

variable (Z : Over S) [RightActObj G Z]

/-- The quotient map `[z, t] ↦ z t⁻¹` of `Z ×^G G⁻¹` to `Z`. -/
def subtractionπ : contractedProductPresheaf G Z G ⟶ yoneda.obj Z where
  app U := TypeCat.ofHom <| Quot.lift
    (fun p => lift p.1 p.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)) fun p q ⟨g, h₁, h₂⟩ => by
      change lift p.1 p.2⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
        lift q.1 q.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)
      rw [h₁, ← RightActObj.act_mul, h₂, Hom.smul_def, smul_regular_eq, mul_inv_rev, inv_inv]
  naturality U V f := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨x⟩ := y
    change lift (f.unop ≫ x.1) (f.unop ≫ x.2)⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
      f.unop ≫ lift x.1 x.2⁻¹ ≫ RightActObj.act (M := G) (X := Z)
    rw [comp_lift_assoc, GrpObj.comp_inv]

/-- The quotient map `[z, t] ↦ z t⁻¹` is bijective on every `U`. -/
theorem subtractionπ_bijective (U : (Over S)ᵒᵖ) :
    Function.Bijective ((subtractionπ G Z).app U) := by
  have hmk (a : U.unop ⟶ Z) (b : U.unop ⟶ G) :
      (Quot.mk _ (a, b) : (contractedProductPresheaf G Z G).obj U) =
        Quot.mk _ (lift a b⁻¹ ≫ RightActObj.act (M := G) (X := Z), 1) :=
    Quot.sound ⟨b⁻¹, rfl, by rw [Hom.smul_def, smul_regular_eq, _root_.one_mul, inv_inv]⟩
  refine ⟨?_, fun x => ⟨Quot.mk _ (x, 1), by
    change lift x 1⁻¹ ≫ RightActObj.act (M := G) (X := Z) = x
    rw [inv_one, RightActObj.act_one]⟩⟩
  rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ h
  change lift a b⁻¹ ≫ RightActObj.act (M := G) (X := Z) =
    lift c d⁻¹ ≫ RightActObj.act (M := G) (X := Z) at h
  rw [hmk a b, hmk c d, h]

/-- The contracted product `Z ×^G G⁻¹ = Z`, `[z, t] ↦ z t⁻¹`. -/
def contractedProductInvRegular : ContractedProduct G Z G :=
  ⟨Z, subtractionπ G Z,
    Presheaf.isLocallyInjective_of_injective _ _ fun U => (subtractionπ_bijective G Z U).1,
    Presheaf.isLocallySurjective_of_surjective _ _ fun U => (subtractionπ_bijective G Z U).2⟩

/-- The subtraction `Z - G = Z ×^G G⁻¹ ≅ Z` of the trivial torsor `G` from a right `G`-scheme
`Z`: `G^τ = G` acts on `Z` through its given action, `[z, t] h = z t⁻¹ h = [z, h⁻¹ t]`. -/
def subtractionRegular : TorsorSubtraction G Z G (innerTwistRegular G) where
  contractedProduct := contractedProductInvRegular G Z
  rightActObj := inferInstanceAs (RightActObj G Z)
  π_act z t h := by
    change lift z (lift h⁻¹ t ≫ (InnerTwist.modObj (innerTwistRegular G)).smul)⁻¹ ≫
        RightActObj.act (M := G) (X := Z) =
      lift (lift z t⁻¹ ≫ RightActObj.act (M := G) (X := Z)) h ≫
        RightActObj.act (M := G) (X := Z)
    rw [innerTwistRegular_smul, mul_inv_rev, inv_inv, ← RightActObj.act_mul]

end Subtraction

/-- `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev gmOver : Over specZ := (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver specZ

/-- The subtraction `𝔾ₘ - 𝔾ₘ = 𝔾ₘ ×^{𝔾ₘ} 𝔾ₘ⁻¹ ≅ 𝔾ₘ` of the trivial `𝔾ₘ`-torsor from itself over
`Spec ℤ`, `[z, t] ↦ z t⁻¹`, a right torsor under the inner twist `𝔾ₘ^τ = 𝔾ₘ` (`T - T` is trivial).
Original citation: Poonen, Rational Points on Varieties, §6.5.6.4.
See more: Gille, Introduction to reductive group schemes over rings, §15.2 (Twisting); Česnavičius,
Problems about torsors over regular rings, arXiv:2201.06424.
Catalogue: nt-con-subtraction-of-torsors. -/
def gm : TorsorSubtraction gmOver gmOver gmOver (innerTwistRegular gmOver) :=
  subtractionRegular gmOver gmOver

end Model

end AlgebraicGeometry.Scheme.TorsorSubtraction

