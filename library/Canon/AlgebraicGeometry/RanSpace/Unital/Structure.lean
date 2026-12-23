import Canon.AlgebraicGeometry.RanSpace.Basic
import Canon.AlgebraicGeometry.RanSpace.Crystal
import Canon.AlgebraicGeometry.RanSpace.HorizontalSection
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.Order.Category.Preord

universe v w u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Prestack

/-- `T ↦` the poset of finite subsets of `T` (`∅` included) under inclusion, by images.
See more: GLC II (Kac–Moody localization and the FLE), §C.5.1, p. 316.
See more: GLC IV (ambidexterity), §A.1.2, p. 44.
Catalogue: rt-def-unital-ran-space. -/
def finiteSubsetsPreord : Type u ⥤ Preord.{u} where
  obj T := Preord.of {s : Set T // s.Finite}
  map f := Preord.ofHom ⟨fun s => ⟨f '' s.1, s.2.image f⟩, fun _ _ h => Set.image_mono h⟩
  map_id _ := Preord.ext fun s => Subtype.ext (Set.image_id s.1)
  map_comp f g := Preord.ext fun s => Subtype.ext (Set.image_comp g f s.1)

/-- `T ↦` the poset of non-empty finite subsets of `T` under inclusion, by images.
See more: GLC II (Kac–Moody localization and the FLE), §C.5.1, p. 316.
See more: GLC IV (ambidexterity), §A.1.2, p. 44.
Catalogue: rt-def-unital-ran-space. -/
def nonemptyFiniteSubsetsPreord : Type u ⥤ Preord.{u} where
  obj T := Preord.of {s : Set T // s.Finite ∧ s.Nonempty}
  map f := Preord.ofHom
    ⟨fun s => ⟨f '' s.1, s.2.1.image f, s.2.2.image f⟩, fun _ _ h => Set.image_mono h⟩
  map_id _ := Preord.ext fun s => Subtype.ext (Set.image_id s.1)
  map_comp f g := Preord.ext fun s => Subtype.ext (Set.image_comp g f s.1)

variable {X B : Scheme.{u}}

/-- The *unital Ran space* `Ran^untl`: `Ran^untl(S)` is the poset of non-empty finite subsets `x`
of `Maps_B(S, X_dR)`, with `Maps(x₁, x₂) = {∗}` if `x₁ ⊆ x₂` and `∅` otherwise.
See more: GLC II (Kac–Moody localization and the FLE), §C.5.1, p. 316.
See more: GLC IV (ambidexterity), §A.1.2, p. 44.
Catalogue: rt-def-unital-ran-space. -/
def unitalRan (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u} :=
  redPointsOver p ⋙ nonemptyFiniteSubsetsPreord ⋙ preordToCat

/-- The *based unital Ran space* `Ran^untl,*`: as `Ran^untl`, with `x = ∅` allowed (initial).
See more: GLC II (Kac–Moody localization and the FLE), §C.5.1, p. 316.
See more: GLC IV (ambidexterity), §A.1.2, p. 44.
Catalogue: rt-def-unital-ran-space. -/
def unitalRanStar (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u} :=
  redPointsOver p ⋙ finiteSubsetsPreord ⋙ preordToCat

/-- The tautological `t : Ran → Ran^untl` on elements, `(S, x) ↦ (S, x)`.
See more: GLC IV (ambidexterity), §B.1.1, p. 50.
Catalogue: rt-def-unital-structure-relative-scheme-ran. -/
def ranToUnitalRan (p : X ⟶ B) : (ran p).Elements ⥤ Grothendieck (unitalRan p) where
  obj x := ⟨x.1,
    (⟨x.2.1, x.2.2⟩ : {s : Set ((redPointsOver p).obj x.1) // s.Finite ∧ s.Nonempty})⟩
  map g := ⟨g.1, eqToHom (Subtype.ext (by have h := congrArg Subtype.val g.2; exact h))⟩
  map_id _ := Grothendieck.ext _ _ rfl rfl
  map_comp _ _ := Grothendieck.ext _ _ rfl rfl

/-- The tautological `Ran → Ran^untl,*` on elements, `(S, x) ↦ (S, x)`.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
def ranToUnitalRanStar (p : X ⟶ B) : (ran p).Elements ⥤ Grothendieck (unitalRanStar p) where
  obj x := ⟨x.1, (⟨x.2.1, x.2.2.1⟩ : {s : Set ((redPointsOver p).obj x.1) // s.Finite})⟩
  map g := ⟨g.1, eqToHom (Subtype.ext (by have h := congrArg Subtype.val g.2; exact h))⟩
  map_id _ := Grothendieck.ext _ _ rfl rfl
  map_comp _ _ := Grothendieck.ext _ _ rfl rfl

/-- The fibres `(S, x) ↦ Z_x(S) = {z ∈ Z(S) | f(z) = x}` of a prestack `f : Z ⟶ Ran`.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
def ranFibres {p : X ⟶ B} {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) :
    (ran p).Elements ⥤ Type u where
  obj x := {z : Z.obj x.1 // f.app x.1 z = x.2}
  map g := TypeCat.ofHom fun z => ⟨Z.map g.1 z.1, by rw [NatTrans.naturality_apply, z.2, g.2]⟩
  map_id x := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (ConcreteCategory.congr_hom (Z.map_id x.1) z.1)
  map_comp g h := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (ConcreteCategory.congr_hom (Z.map_comp g.1 h.1) z.1)

/-- An extension of `f : Z ⟶ Ran` along `t : Ran → R`: a functor `∫R ⥤ Type` (a value-wise
co-Cartesian fibration in groupoids over `R`) with `t ⋙ ext` isomorphic to the fibres of `f`.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
structure UnitalRanExtension {p : X ⟶ B} {R : (AffineOver B)ᵒᵖ ⥤ Cat.{u, u}}
    (t : (ran p).Elements ⥤ Grothendieck R) {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) where
  /-- The extension `Z_R → R`, a functor on the Grothendieck construction `∫R`. -/
  ext : Grothendieck R ⥤ Type u
  /-- `Z_Ran ≃ Z_R ×_R Ran`: the restriction of `ext` along `t` is the fibres of `f`. -/
  iso : t ⋙ ext ≅ ranFibres f

/-- A *unital structure* on a prestack `f : Z_Ran ⟶ Ran`: an extension to `Z_{Ran^untl,*}` over
`Ran^untl,*`, value-wise a co-Cartesian fibration in groupoids (with `Z_∅` and `ins.unit`).
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
abbrev RanUnitalStructure {p : X ⟶ B} {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) :=
  UnitalRanExtension (ranToUnitalRanStar p) f

/-- A *unital structure* on a space `W_Ran ⟶ Ran`: a space `W_{Ran^untl}` over `Ran^untl`,
value-wise a co-Cartesian fibration in groupoids, with `W_Ran ≃ W_{Ran^untl} ×_{Ran^untl} Ran`.
Here it is encoded as an extension of `f` along `ranToUnitalRan p`.
See more: GLC IV (ambidexterity), §B.1.1, p. 50.
Catalogue: rt-def-unital-structure-relative-scheme-ran. -/
abbrev RanRelUnitalStructure {p : X ⟶ B} {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) :=
  UnitalRanExtension (ranToUnitalRan p) f

/-- The map of fibres `Z_x → Z'_x` induced by a map `g : Z ⟶ Z'` over `Ran`.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
def ranFibresMap {p : X ⟶ B} {Z Z' : (AffineOver B)ᵒᵖ ⥤ Type u} {f : Z ⟶ ran p}
    {f' : Z' ⟶ ran p} (g : Z ⟶ Z') (w : g ≫ f' = f) : ranFibres f ⟶ ranFibres f' where
  app x := TypeCat.ofHom fun z => ⟨g.app x.1 z.1,
    (ConcreteCategory.congr_hom (NatTrans.congr_app w x.1) z.1).trans z.2⟩
  naturality _ _ h := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (NatTrans.naturality_apply g h.1 z.1)

/-- An object of `PreStk^untl_/Ran`: a prestack `f : Z_Ran ⟶ Ran` with a unital structure.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
structure UnitalPrestackOverRan (p : X ⟶ B) where
  /-- The prestack `Z_Ran`. -/
  Z : (AffineOver B)ᵒᵖ ⥤ Type u
  /-- The structure map `Z_Ran → Ran`. -/
  f : Z ⟶ ran p
  /-- The unital structure `Z_{Ran^untl,*} → Ran^untl,*`. -/
  U : RanUnitalStructure f

namespace UnitalPrestackOverRan

variable {p : X ⟶ B}

/-- A morphism in `PreStk^untl_/Ran`: a map `Z_Ran → Z'_Ran` over `Ran` (`map`, `w`) with a map
`Z_{Ran^untl,*} → Z'_{Ran^untl,*}` over `Ran^untl,*` (`extMap`) restricting to it along `t`
(`comm`).
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
@[ext]
structure Hom (P Q : UnitalPrestackOverRan p) where
  /-- The map `Z_Ran → Z'_Ran`. -/
  map : P.Z ⟶ Q.Z
  w : map ≫ Q.f = P.f
  /-- The map of the extensions over `Ran^untl,*`. -/
  extMap : P.U.ext ⟶ Q.U.ext
  comm : Functor.whiskerLeft _ extMap ≫ Q.U.iso.hom =
    P.U.iso.hom ≫ ranFibresMap map w

/-- The category `PreStk^untl_/Ran` of prestacks over `Ran` with a unital structure.
See more: GLC II (Kac–Moody localization and the FLE), §C.6.1, C.6.2, p. 319.
Catalogue: rt-def-unital-structure-prestack-ran. -/
instance : Category (UnitalPrestackOverRan p) where
  Hom := Hom
  id P := ⟨𝟙 P.Z, Category.id_comp _, 𝟙 P.U.ext, by
    first
    | exact True.intro
    | ext x z
      exact congrArg (fun z' => (P.U.iso.hom.app x) z') rfl⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, by rw [Category.assoc, ψ.w, φ.w], φ.extMap ≫ ψ.extMap, by
    first
    | exact True.intro
    | rw [Functor.whiskerLeft_comp, Category.assoc, ψ.comm, ← Category.assoc, φ.comm,
        Category.assoc]
      rfl⟩
  id_comp φ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id φ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end UnitalPrestackOverRan

/-- The limit recipe of (5.10) over `∫Ran`, the strict sections (pseudo-limit) of a
diagram `D` of categories on the category of elements of `Ran`.
See more: GLC IV (ambidexterity), §5.4.7, eq. (5.10), p. 39.
Catalogue: rt-def-ran-parametrized-category-qcoh-co-ran. -/
abbrev ranStrictSections {p : X ⟶ B} (D : (ran p).Elements ⥤ Cat.{v, w}) : Type _ :=
  (LaxSection.isStrict D).FullSubcategory

end AlgebraicGeometry.Prestack

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- The prestack `Sect_∇(X, Y)` of horizontal sections: `R ↦ Maps_{X,∇}(Spec R × X, Y)`, the
horizontal maps `O(Y) → A ⊗[k] R` under `A`, with base change `1 ⊗ g`.
See more: GLC II (Kac–Moody localization and the FLE), Appendix F, introduction, unnumbered, p. 397.
Catalogue: rt-def-prestack-horizontal-sections-sect. -/
def DAlgCat.horizontalSect (Y : DAlgCat c) : CommAlgCat.{u} k ⥤ Type u where
  obj R := ↥(Y.sections (DAlgCat.curve c R))
  map g := TypeCat.ofHom (DAlgCat.Hom.mapSections (DAlgCat.curveMap g.hom) Y)
  map_id R := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| RingHom.ext fun b => by
    change Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k R) (φ.1 b) = φ.1 b
    exact DFunLike.congr_fun Algebra.TensorProduct.map_id (φ.1 b)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| RingHom.ext fun b => by
    change Algebra.TensorProduct.map (AlgHom.id k A) (g.hom.comp f.hom) (φ.1 b) =
      Algebra.TensorProduct.map (AlgHom.id k A) g.hom
        (Algebra.TensorProduct.map (AlgHom.id k A) f.hom (φ.1 b))
    exact DFunLike.congr_fun (Algebra.TensorProduct.map_id_comp g.hom f.hom) (φ.1 b)

/-- `x ∈ Ran(k)` base-changed to `x_R ∈ Ran(R)`, `a ↦ (k → R) ∘ a`.
See more: GLC II (Kac–Moody localization and the FLE), §F.2, introduction, unnumbered, p. 400.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
def ranBaseChange (x : RanPoints (A →ₐ[k] k)) (R : Type u) [CommRing R] [Algebra k R] :
    RanPoints (A →ₐ[k] R) :=
  ranMap (Algebra.ofId k R) x

namespace RanDiskData

variable (D : RanDiskData c) (Z : DAlgCat c) (R : Type u) [CommRing R] [Algebra k R]

/-- Base change `X_R − x → X_{R'} − y` along `g : R →ₐ[k] R'` with `g(x) = y`:
`complementMap` followed by the identification `X_{R'} − g(x) = X_{R'} − y`.
See more: GLC II (Kac–Moody localization and the FLE), §F.2, introduction, unnumbered, p. 400.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
def complementBaseChange {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) (y : RanPoints (A →ₐ[k] R'))
    (h : ranMap g x = y) : D.complement R x ⟶ D.complement R' y :=
  D.complementMap g x ≫ eqToHom (congrArg (D.complement R') h)

/-- `Sect_∇(X − x, Y)(R)`: horizontal sections of `Y` over `X_R − x`, poles allowed at `x`.
See more: GLC II (Kac–Moody localization and the FLE), §F.2, introduction, unnumbered, p. 400.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
def sectionsPunctured (x : RanPoints (A →ₐ[k] R)) : Type u := Z.sections (D.complement R x)

/-- The prestack `Sect_∇(X − x, Y)` for `x ∈ Ran(k)`: `R ↦ Sect_∇(X_R − x_R, Y)`, with base
change along `g : R → R'` the restriction along `X_{R'} − x_{R'} → X_R − x_R` (`complementMap`).
See more: GLC II (Kac–Moody localization and the FLE), §F.2, introduction, unnumbered, p. 400.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
def sectionsPuncturedFunctor (x : RanPoints (A →ₐ[k] k)) : CommAlgCat.{u} k ⥤ Type u where
  obj R := Z.sections (D.complement R (ranBaseChange x R))
  map g := TypeCat.ofHom (DAlgCat.Hom.mapSections (D.complementBaseChange g.hom _ _ (by
    refine Subtype.ext ((Set.image_image _ _ x.1).trans (congrArg (· '' x.1) (funext fun a => ?_)))
    exact AlgHom.ext fun b => g.hom.commutes (a b))) Z)
  map_id R := ConcreteCategory.hom_ext _ _ fun φ => by
    have curveRestrict_complementBaseChange (y y' : RanPoints (A →ₐ[k] R))
        (h : ranMap (𝟙 R : R ⟶ R).hom y = y') :
        D.curveRestrict R y ≫ D.complementBaseChange (𝟙 R : R ⟶ R).hom y y' h =
          DAlgCat.curveMap (𝟙 R : R ⟶ R).hom ≫ D.curveRestrict R y' := by
      subst h
      rw [complementBaseChange, eqToHom_refl, Category.comp_id, D.curveRestrict_complementMap]
    have complementBaseChange_id (y : RanPoints (A →ₐ[k] R))
        (h : ranMap (𝟙 R : R ⟶ R).hom y = y) :
        D.complementBaseChange (𝟙 R : R ⟶ R).hom y y h = 𝟙 _ := by
      have curveMap_id : DAlgCat.curveMap (c := c) (𝟙 R : R ⟶ R).hom = 𝟙 _ :=
        DAlgCat.Hom.ext (congrArg AlgHom.toRingHom Algebra.TensorProduct.map_id)
      obtain ⟨_, _, hu⟩ := D.complement_universal R y _ _ (D.map_curveRestrict R y)
      refine (hu _ ?_).trans (hu _ (Category.comp_id _)).symm
      dsimp only
      rw [curveRestrict_complementBaseChange, curveMap_id, Category.id_comp]
    change DAlgCat.Hom.mapSections (D.complementBaseChange _ _ _ _) Z φ = φ
    rw [complementBaseChange_id]
    exact Subtype.ext (RingHom.id_comp _)
  map_comp {R₁ R₂ R₃} f g := ConcreteCategory.hom_ext _ _ fun φ => by
    have curveRestrict_complementBaseChange {S S' : Type u} [CommRing S] [Algebra k S]
        [CommRing S'] [Algebra k S'] (e : S →ₐ[k] S') (y : RanPoints (A →ₐ[k] S))
        (y' : RanPoints (A →ₐ[k] S')) (h : ranMap e y = y') :
        D.curveRestrict S y ≫ D.complementBaseChange e y y' h =
          DAlgCat.curveMap e ≫ D.curveRestrict S' y' := by
      subst h
      rw [complementBaseChange, eqToHom_refl, Category.comp_id, D.curveRestrict_complementMap]
    have complement_hom_ext {y : RanPoints (A →ₐ[k] R₁)} {T : DAlgCat c}
        {h₁ h₂ : D.complement R₁ y ⟶ T}
        (e : D.curveRestrict R₁ y ≫ h₁ = D.curveRestrict R₁ y ≫ h₂) : h₁ = h₂ := by
      have h0 : Ideal.map h₁.toRingHom
          (Ideal.map (D.curveRestrict R₁ y).toRingHom (ranIdeal y)) = ⊤ := by
        rw [D.map_curveRestrict, Ideal.map_top]
      have hf : Ideal.map (D.curveRestrict R₁ y ≫ h₁).toRingHom (ranIdeal y) = ⊤ :=
        (Ideal.map_map _ _).symm.trans h0
      obtain ⟨_, _, hu⟩ := D.complement_universal R₁ y T _ hf
      exact (hu h₁ rfl).trans (hu h₂ e.symm).symm
    have complementBaseChange_comp (y : RanPoints (A →ₐ[k] R₁)) (y' : RanPoints (A →ₐ[k] R₂))
        (y'' : RanPoints (A →ₐ[k] R₃)) (hf : ranMap f.hom y = y') (hg : ranMap g.hom y' = y'')
        (hgf : ranMap (g.hom.comp f.hom) y = y'') :
        D.complementBaseChange (g.hom.comp f.hom) y y'' hgf =
          D.complementBaseChange f.hom y y' hf ≫ D.complementBaseChange g.hom y' y'' hg := by
      have curveMap_comp : DAlgCat.curveMap (c := c) (g.hom.comp f.hom) =
          DAlgCat.curveMap f.hom ≫ DAlgCat.curveMap g.hom :=
        DAlgCat.Hom.ext (congrArg AlgHom.toRingHom
          (Algebra.TensorProduct.map_id_comp g.hom f.hom))
      exact complement_hom_ext (by
        rw [curveRestrict_complementBaseChange, ← Category.assoc,
          curveRestrict_complementBaseChange, Category.assoc, curveRestrict_complementBaseChange,
          ← Category.assoc, curveMap_comp])
    have ranMap_ranBaseChange {S S' : CommAlgCat.{u} k} (e : S ⟶ S') :
        ranMap e.hom (ranBaseChange x S) = ranBaseChange x S' := by
      refine Subtype.ext ((Set.image_image _ _ x.1).trans
        (congrArg (· '' x.1) (funext fun a => ?_)))
      exact AlgHom.ext fun b => e.hom.commutes (a b)
    change DAlgCat.Hom.mapSections (D.complementBaseChange (g.hom.comp f.hom) _ _ _) Z φ = _
    rw [complementBaseChange_comp _ (ranBaseChange x R₂) _ (ranMap_ranBaseChange f)
      (ranMap_ranBaseChange g)]
    rfl

end RanDiskData

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry TensorProduct

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {R : Type u} [CommRing R]
  [Algebra k R]

/-- The finite set `x_red` of points of `X` with values in `R_red = R / nil(R)` that
underlies a finite set `x` of points with values in `R`. -/
def ranReduction (x : RanPoints (A →ₐ[k] R)) : RanPoints (A →ₐ[k] R ⧸ nilradical R) :=
  ranMap (Ideal.Quotient.mkₐ k (nilradical R)) x

/-- The arrows `x → y` of `Ran^untl(R)`, for `x` and `y` given by points with values in `R`:
there is one if `x_red ⊆ y_red`, and none otherwise.
See more: GLC II (Kac–Moody localization and the FLE), §C.5.1, p. 316. -/
def RanUntlLE (x y : RanPoints (A →ₐ[k] R)) : Prop :=
  (ranReduction x).1 ⊆ (ranReduction y).1

/-- Base change of arrows of `Ran^untl` along `g : R → R'`. -/
theorem RanUntlLE.ranMap {R' : Type u} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R')
    {x y : RanPoints (A →ₐ[k] R)} (h : RanUntlLE x y) : RanUntlLE (ranMap g x) (ranMap g y) := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨b, hb, hab⟩ := h ⟨a, ha, rfl⟩
  refine ⟨_, ⟨b, hb, rfl⟩, AlgHom.ext fun f => Ideal.Quotient.eq.2 ?_⟩
  have hf := (mem_nilradical.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun hab f))).map g
  rw [map_sub] at hf
  exact mem_nilradical.2 hf

/-- `X_R − x` is the complement of the points of `x_red`: a map `Spec B → X_R` lands in it
just when it misses the graph in `X_R` of every point `a : A → R_red` of `x_red`, whose ideal is
the kernel of `A ⊗ R → R_red`. -/
theorem map_ranIdeal_eq_top_iff (x : RanPoints (A →ₐ[k] R)) {B : Type u} [CommRing B]
    (φ : A ⊗[k] R →+* B) :
    Ideal.map φ (ranIdeal x) = ⊤ ↔ ∀ a ∈ (ranReduction x).1, Ideal.map φ (RingHom.ker
      (Algebra.TensorProduct.productMap a (Ideal.Quotient.mkₐ k (nilradical R)))) = ⊤ := by
  have hmk (a : A →ₐ[k] R) (s : A ⊗[k] R) :
      Algebra.TensorProduct.productMap ((Ideal.Quotient.mkₐ k (nilradical R)).comp a)
        (Ideal.Quotient.mkₐ k (nilradical R)) s =
      Ideal.Quotient.mk (nilradical R)
        (Algebra.TensorProduct.productMap a (AlgHom.id k R) s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => rw [map_add, map_add, map_add, hs, hs']
    | tmul f r => simp
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    refine eq_top_iff.2 (h.ge.trans (Ideal.map_mono ?_))
    refine (Ideal.prod_le_inf.trans (Finset.inf_le (x.2.1.mem_toFinset.2 ha))).trans fun s hs => ?_
    have hs : Algebra.TensorProduct.productMap a (AlgHom.id k R) s = 0 := hs
    exact (hmk a s).trans (by rw [hs, map_zero])
  · intro h
    have h' : ∀ a ∈ x.2.1.toFinset, Ideal.map φ (graphIdeal a) = ⊤ := fun a ha => by
      rw [← Ideal.radical_eq_top, eq_top_iff, ← h _ ⟨a, x.2.1.mem_toFinset.1 ha, rfl⟩]
      refine (Ideal.map_mono fun s hs => ?_).trans (Ideal.map_radical_le φ)
      have hs : Ideal.Quotient.mk (nilradical R)
        (Algebra.TensorProduct.productMap a (AlgHom.id k R) s) = 0 := (hmk a s).symm.trans hs
      obtain ⟨n, hn⟩ := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hs)
      exact ⟨n, (map_pow _ _ _).trans hn⟩
    have hp : Ideal.map φ (ranIdeal x) = ∏ a ∈ x.2.1.toFinset, Ideal.map φ (graphIdeal a) :=
      map_prod (Ideal.mapHom φ) _ _
    rw [hp, Finset.prod_congr rfl h', Finset.prod_const, ← Ideal.one_eq_top, one_pow]

/-- If `x → y` in `Ran^untl(R)`, then `X_R − y` lies in `X_R − x`. -/
theorem RanUntlLE.map_ranIdeal_eq_top {x y : RanPoints (A →ₐ[k] R)} (h : RanUntlLE x y)
    {B : Type u} [CommRing B] {φ : A ⊗[k] R →+* B} (hy : Ideal.map φ (ranIdeal y) = ⊤) :
    Ideal.map φ (ranIdeal x) = ⊤ :=
  (map_ranIdeal_eq_top_iff x φ).2 fun a ha => (map_ranIdeal_eq_top_iff y φ).1 hy a (h ha)

end ComplementaryLemmas

namespace AlgebraicGeometry

open ComplementaryLemmas

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

namespace RanDiskData

variable (D : RanDiskData c) (Z : DAlgCat c) (R : Type u) [CommRing R] [Algebra k R]

/-- An object `(x, z)` of `Sect_∇(X^gen, Z)_{Ran^untl}(R)`: a finite set `x` of points of `X` and a
horizontal section `z` of `Z` on `X_R − x`. In the source the points have values in
`R_red = R / nil(R)`. Here `x` is given by points with values in `R` itself, and the arrows below
look at `x_red` alone: two objects whose sets have the same reduction, with the same section, are
isomorphic. The curve of the source is smooth, so every finite set of points with values in `R_red`
is the reduction of some `x`, and the category is equivalent to that of the source.
See more: GLC IV (ambidexterity), §A.1.3–A.1.5, p. 44; GLC II, §C.5.1, p. 316, for `Ran^untl`.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
structure SectionsGenUntl where
  /-- The finite set `x`. -/
  pt : RanPoints (A →ₐ[k] R)
  /-- The horizontal section `z` on `X_R − x`. -/
  sect : Z.sections (D.complement R pt)

/-- `Sect_∇(X^gen, Z)_{Ran^untl}(R)`: `(x, z) ⟶ (x', z')` iff `x_red ⊆ x'_red` and
`z|_{X_R − x'} = z'`, restriction along a map `O(X_R − x) → O(X_R − x')` under `O(X_R)`.
See more: GLC IV (ambidexterity), §A.1.3–A.1.5, p. 44.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
instance : Preorder (D.SectionsGenUntl Z R) where
  le p q := RanUntlLE p.pt q.pt ∧ ∃ r : D.complement R p.pt ⟶ D.complement R q.pt,
    D.curveRestrict R p.pt ≫ r = D.curveRestrict R q.pt ∧
      DAlgCat.Hom.mapSections r Z p.sect = q.sect
  le_refl p := ⟨subset_rfl, 𝟙 _, Category.comp_id _, Subtype.ext (RingHom.id_comp _)⟩
  le_trans p q s := by
    rintro ⟨h₁, r₁, e₁, h₁'⟩ ⟨h₂, r₂, e₂, h₂'⟩
    exact ⟨h₁.trans h₂, r₁ ≫ r₂, by rw [← Category.assoc, e₁, e₂],
      (congrArg (DAlgCat.Hom.mapSections r₂ Z) h₁').trans h₂'⟩

/-- Base change `(x, z) ↦ (g x, z|_{X_{R'} − g x})` along `g : R →ₐ[k] R'`.
See more: GLC IV (ambidexterity), §A.1.3–A.1.5, p. 44.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
def sectionsGenUntlMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (q : D.SectionsGenUntl Z R) : D.SectionsGenUntl Z R' :=
  ⟨ranMap g q.pt, DAlgCat.Hom.mapSections (D.complementMap g q.pt) Z q.sect⟩

/-- `Sect_∇(X^gen, Z)_{Ran^untl}` as a categorical prestack (of preorders) in the test ring:
`R ↦ Sect_∇(X^gen, Z)_{Ran^untl}(R)`, with base change `(x, z) ↦ (g x, z|_{X_{R'} − g x})` along
`complementMap`.
See more: GLC IV (ambidexterity), §A.1.3–A.1.5, p. 44.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
def sectionsGenUntlFunctor : CommAlgCat.{u} k ⥤ Preord.{u} where
  obj R := Preord.of (D.SectionsGenUntl Z R)
  map {R R'} g := Preord.ofHom ⟨D.sectionsGenUntlMap Z g.hom, fun q q' ⟨h, r, e, hz⟩ => by
    have h' := h.ranMap g.hom
    obtain ⟨r', hr', -⟩ := D.complement_universal R' _ _ _
      (h'.map_ranIdeal_eq_top (D.map_curveRestrict R' _))
    have e' : D.curveRestrict R q.pt ≫ D.complementMap g.hom q.pt ≫ r' =
        D.curveRestrict R q.pt ≫ r ≫ D.complementMap g.hom q'.pt := by
      rw [← Category.assoc, D.curveRestrict_complementMap, Category.assoc, hr',
        ← Category.assoc, e, D.curveRestrict_complementMap]
    have key : D.complementMap g.hom q.pt ≫ r' = r ≫ D.complementMap g.hom q'.pt := by
      have h0 : Ideal.map (D.complementMap g.hom q.pt ≫ r').toRingHom
          (Ideal.map (D.curveRestrict R q.pt).toRingHom (ranIdeal q.pt)) = ⊤ := by
        rw [D.map_curveRestrict, Ideal.map_top]
      have hf' : Ideal.map (D.curveRestrict R q.pt ≫ D.complementMap g.hom q.pt ≫ r').toRingHom
          (ranIdeal q.pt) = ⊤ :=
        (Ideal.map_map _ _).symm.trans h0
      obtain ⟨_, _, hu⟩ := D.complement_universal R q.pt _ _ hf'
      exact (hu _ rfl).trans (hu _ e'.symm).symm
    refine ⟨h', r', hr', ?_⟩
    change DAlgCat.Hom.mapSections (D.complementMap g.hom q.pt ≫ r') Z q.sect =
      DAlgCat.Hom.mapSections (D.complementMap g.hom q'.pt) Z q'.sect
    rw [key]
    exact congrArg (DAlgCat.Hom.mapSections (D.complementMap g.hom q'.pt) Z) hz⟩
  map_id R := Preord.ext fun q => by
    have ext' {q q' : D.SectionsGenUntl Z R} (h : q.pt = q'.pt)
        (hs : DAlgCat.Hom.mapSections (eqToHom (congrArg (D.complement R) h)) Z q.sect = q'.sect) :
        q = q' := by
      cases q with | mk x z => ?_
      cases q' with | mk x' z' => ?_
      dsimp only at h hs
      subst h
      have hid : DAlgCat.Hom.mapSections (𝟙 (D.complement R x)) Z z = z :=
        Subtype.ext (RingHom.id_comp _)
      rw [eqToHom_refl, hid] at hs
      rw [hs]
    have curveRestrict_complementBaseChange (y y' : RanPoints (A →ₐ[k] R))
        (h : ranMap (𝟙 R : R ⟶ R).hom y = y') :
        D.curveRestrict R y ≫ D.complementBaseChange (𝟙 R : R ⟶ R).hom y y' h =
          DAlgCat.curveMap (𝟙 R : R ⟶ R).hom ≫ D.curveRestrict R y' := by
      subst h
      rw [complementBaseChange, eqToHom_refl, Category.comp_id, D.curveRestrict_complementMap]
    have complementBaseChange_id (y : RanPoints (A →ₐ[k] R))
        (h : ranMap (𝟙 R : R ⟶ R).hom y = y) :
        D.complementBaseChange (𝟙 R : R ⟶ R).hom y y h = 𝟙 _ := by
      have curveMap_id : DAlgCat.curveMap (c := c) (𝟙 R : R ⟶ R).hom = 𝟙 _ :=
        DAlgCat.Hom.ext (congrArg AlgHom.toRingHom Algebra.TensorProduct.map_id)
      obtain ⟨_, _, hu⟩ := D.complement_universal R y _ _ (D.map_curveRestrict R y)
      refine (hu _ ?_).trans (hu _ (Category.comp_id _)).symm
      dsimp only
      rw [curveRestrict_complementBaseChange, curveMap_id, Category.id_comp]
    have ranMap_id : ranMap (𝟙 R : R ⟶ R).hom q.pt = q.pt := Subtype.ext (Set.image_id' q.pt.1)
    refine ext' ranMap_id ?_
    change DAlgCat.Hom.mapSections
      (D.complementBaseChange (𝟙 R : R ⟶ R).hom q.pt q.pt ranMap_id) Z q.sect = q.sect
    rw [complementBaseChange_id]
    exact Subtype.ext (RingHom.id_comp _)
  map_comp {R₁ R₂ R₃} f g := Preord.ext fun q => by
    have ext' {q q' : D.SectionsGenUntl Z R₃} (h : q.pt = q'.pt)
        (hs : DAlgCat.Hom.mapSections (eqToHom (congrArg (D.complement R₃) h)) Z q.sect =
          q'.sect) :
        q = q' := by
      cases q with | mk x z => ?_
      cases q' with | mk x' z' => ?_
      dsimp only at h hs
      subst h
      have hid : DAlgCat.Hom.mapSections (𝟙 (D.complement R₃ x)) Z z = z :=
        Subtype.ext (RingHom.id_comp _)
      rw [eqToHom_refl, hid] at hs
      rw [hs]
    have curveRestrict_complementBaseChange {S S' : Type u} [CommRing S] [Algebra k S]
        [CommRing S'] [Algebra k S'] (e : S →ₐ[k] S') (y : RanPoints (A →ₐ[k] S))
        (y' : RanPoints (A →ₐ[k] S')) (h : ranMap e y = y') :
        D.curveRestrict S y ≫ D.complementBaseChange e y y' h =
          DAlgCat.curveMap e ≫ D.curveRestrict S' y' := by
      subst h
      rw [complementBaseChange, eqToHom_refl, Category.comp_id, D.curveRestrict_complementMap]
    have complement_hom_ext {y : RanPoints (A →ₐ[k] R₁)} {T : DAlgCat c}
        {h₁ h₂ : D.complement R₁ y ⟶ T}
        (e : D.curveRestrict R₁ y ≫ h₁ = D.curveRestrict R₁ y ≫ h₂) : h₁ = h₂ := by
      have h0 : Ideal.map h₁.toRingHom
          (Ideal.map (D.curveRestrict R₁ y).toRingHom (ranIdeal y)) = ⊤ := by
        rw [D.map_curveRestrict, Ideal.map_top]
      have hf : Ideal.map (D.curveRestrict R₁ y ≫ h₁).toRingHom (ranIdeal y) = ⊤ :=
        (Ideal.map_map _ _).symm.trans h0
      obtain ⟨_, _, hu⟩ := D.complement_universal R₁ y T _ hf
      exact (hu h₁ rfl).trans (hu h₂ e.symm).symm
    have complementBaseChange_comp (y : RanPoints (A →ₐ[k] R₁)) (y' : RanPoints (A →ₐ[k] R₂))
        (y'' : RanPoints (A →ₐ[k] R₃)) (hf : ranMap f.hom y = y') (hg : ranMap g.hom y' = y'')
        (hgf : ranMap (g.hom.comp f.hom) y = y'') :
        D.complementBaseChange (g.hom.comp f.hom) y y'' hgf =
          D.complementBaseChange f.hom y y' hf ≫ D.complementBaseChange g.hom y' y'' hg := by
      have curveMap_comp : DAlgCat.curveMap (c := c) (g.hom.comp f.hom) =
          DAlgCat.curveMap f.hom ≫ DAlgCat.curveMap g.hom :=
        DAlgCat.Hom.ext (congrArg AlgHom.toRingHom
          (Algebra.TensorProduct.map_id_comp g.hom f.hom))
      exact complement_hom_ext (by
        rw [curveRestrict_complementBaseChange, ← Category.assoc,
          curveRestrict_complementBaseChange, Category.assoc, curveRestrict_complementBaseChange,
          ← Category.assoc, curveMap_comp])
    have ranMap_comp : ranMap (g.hom.comp f.hom) q.pt = ranMap g.hom (ranMap f.hom q.pt) :=
      Subtype.ext (Set.image_image (fun a => g.hom.comp a) (fun a => f.hom.comp a) q.pt.1).symm
    refine ext' ranMap_comp ?_
    change DAlgCat.Hom.mapSections (D.complementBaseChange (g.hom.comp f.hom) q.pt _
      ranMap_comp) Z q.sect = DAlgCat.Hom.mapSections
        (D.complementBaseChange g.hom (ranMap f.hom q.pt) _ rfl) Z
        (DAlgCat.Hom.mapSections (D.complementBaseChange f.hom q.pt _ rfl) Z q.sect)
    rw [complementBaseChange_comp _ (ranMap f.hom q.pt) _ rfl rfl]
    rfl

end RanDiskData

end AlgebraicGeometry
