import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Category.Cat.Terminal
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Algebra.Group.Defs

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

/-- The 2-track of a homotopy rel endpoints `H : p ⇒ q`: the class of the path `t ↦ H(t, ·)` in
the space of paths from `x` to `y`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def Path.Homotopy.toTrack {X : Type u} [TopologicalSpace X] {x y : X} {p q : Path x y}
    (H : p.Homotopy q) : (⟨p⟩ : FundamentalGroupoid (Path x y)) ⟶ ⟨q⟩ :=
  ⟦{ toFun := fun t => ⟨H.toContinuousMap.curry t, H.source t, H.target t⟩
     continuous_toFun := continuous_induced_rng.2 H.toContinuousMap.curry.continuous
     source' := Path.ext (funext fun s => H.apply_zero s)
     target' := Path.ext (funext fun s => H.apply_one s) }⟧

/-- The objects of the fundamental 2-groupoid `Π₂(X)`: the points of `X`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
structure FundamentalTwoGroupoid (X : Type u) where
  /-- The underlying point. -/
  as : X

namespace FundamentalTwoGroupoid

variable {X : Type u} [TopologicalSpace X]

/-- 1-cells of `Π₂(X)` are paths, identities constant paths, `γ ≫ δ = γ.trans δ` (`γ` first).
Definition 3.5 prints neither identities nor composition: they follow Remark 3.8, the constant
path `id_g` and `γ₂ ∘ γ₁` for `γ₁ : g → h`, `γ₂ : h → k`, so `γ₁ ≫ γ₂ = γ₁.trans γ₂` is the printed
`γ₂ ∘ γ₁`; the source refers to [HKK01] for details. Here `X` is any topological space; `GroupAction` and
`HomotopyFixedPoint` take `X = G`, a topological group.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
instance : CategoryStruct (FundamentalTwoGroupoid X) where
  Hom x y := FundamentalGroupoid (Path x.as y.as)
  id x := ⟨Path.refl x.as⟩
  comp γ δ := ⟨γ.as.trans δ.as⟩

/-- 2-cells `γ ⟶ δ` are 2-tracks: homotopy classes of homotopies rel endpoints, i.e. morphisms
of the fundamental groupoid of the space of paths.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
instance homGroupoid (x y : FundamentalTwoGroupoid X) : Groupoid (x ⟶ y) :=
  inferInstanceAs (Groupoid (FundamentalGroupoid (Path x.as y.as)))

/-- Left whiskering `γ ◁ m`: the image of the 2-track `m` under `δ ↦ γ.trans δ`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def whiskerLeftTrack {x y z : FundamentalTwoGroupoid X} (γ : x ⟶ y) {δ δ' : y ⟶ z}
    (m : δ ⟶ δ') : γ ≫ δ ⟶ γ ≫ δ' :=
  (FundamentalGroupoid.map ⟨fun δ => γ.as.trans δ, Path.continuous_trans.comp
    (continuous_const.prodMk continuous_id : Continuous fun δ : Path y.as z.as => (γ.as, δ))⟩).map m

/-- Right whiskering `m ▷ δ`: the image of the 2-track `m` under `γ ↦ γ.trans δ`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def whiskerRightTrack {x y z : FundamentalTwoGroupoid X} {γ γ' : x ⟶ y} (m : γ ⟶ γ')
    (δ : y ⟶ z) : γ ≫ δ ⟶ γ' ≫ δ :=
  (FundamentalGroupoid.map ⟨fun γ => γ.trans δ.as, Path.continuous_trans.comp
    (continuous_id.prodMk continuous_const : Continuous fun γ : Path x.as y.as => (γ, δ.as))⟩).map m

/-- The associator: the 2-track of Mathlib's reparametrisation `Path.Homotopy.transAssoc`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def associatorTrack {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) (δ : x ⟶ y) (ε : y ⟶ z) :
    (γ ≫ δ) ≫ ε ≅ γ ≫ δ ≫ ε :=
  asIso (Path.Homotopy.transAssoc γ.as δ.as ε.as).toTrack

/-- The left unitor: the 2-track of the reparametrisation `Path.Homotopy.reflTrans`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def leftUnitorTrack {x y : FundamentalTwoGroupoid X} (γ : x ⟶ y) : 𝟙 x ≫ γ ≅ γ :=
  asIso (Path.Homotopy.reflTrans γ.as).toTrack

/-- The right unitor: the 2-track of the reparametrisation `Path.Homotopy.transRefl`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def rightUnitorTrack {x y : FundamentalTwoGroupoid X} (γ : x ⟶ y) : γ ≫ 𝟙 y ≅ γ :=
  asIso (Path.Homotopy.transRefl γ.as).toTrack

variable (X) in
/-- See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
class Coherent : Prop where
  id_whiskerLeft {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerLeftTrack (𝟙 x) m = (leftUnitorTrack γ).hom ≫ m ≫ (leftUnitorTrack δ).inv
  comp_whiskerLeft {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) (δ : x ⟶ y) {ε ε' : y ⟶ z}
    (m : ε ⟶ ε') : whiskerLeftTrack (γ ≫ δ) m = (associatorTrack γ δ ε).hom ≫
      whiskerLeftTrack γ (whiskerLeftTrack δ m) ≫ (associatorTrack γ δ ε').inv
  whiskerRight_id {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerRightTrack m (𝟙 y) = (rightUnitorTrack γ).hom ≫ m ≫ (rightUnitorTrack δ).inv
  whiskerRight_comp {w x y z : FundamentalTwoGroupoid X} {γ γ' : w ⟶ x} (m : γ ⟶ γ') (δ : x ⟶ y)
    (ε : y ⟶ z) : whiskerRightTrack m (δ ≫ ε) = (associatorTrack γ δ ε).inv ≫
      whiskerRightTrack (whiskerRightTrack m δ) ε ≫ (associatorTrack γ' δ ε).hom
  whisker_assoc {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) {δ δ' : x ⟶ y} (m : δ ⟶ δ')
    (ε : y ⟶ z) : whiskerRightTrack (whiskerLeftTrack γ m) ε = (associatorTrack γ δ ε).hom ≫
      whiskerLeftTrack γ (whiskerRightTrack m ε) ≫ (associatorTrack γ δ' ε).inv
  whisker_exchange {x y z : FundamentalTwoGroupoid X} {γ γ' : x ⟶ y} {δ δ' : y ⟶ z} (m : γ ⟶ γ')
    (n : δ ⟶ δ') : whiskerLeftTrack γ n ≫ whiskerRightTrack m δ' =
      whiskerRightTrack m δ ≫ whiskerLeftTrack γ' n
  pentagon {v w x y z : FundamentalTwoGroupoid X} (γ : v ⟶ w) (δ : w ⟶ x) (ε : x ⟶ y)
    (ζ : y ⟶ z) : whiskerRightTrack (associatorTrack γ δ ε).hom ζ ≫
      (associatorTrack γ (δ ≫ ε) ζ).hom ≫ whiskerLeftTrack γ (associatorTrack δ ε ζ).hom =
      (associatorTrack (γ ≫ δ) ε ζ).hom ≫ (associatorTrack γ δ (ε ≫ ζ)).hom
  triangle {x y z : FundamentalTwoGroupoid X} (γ : x ⟶ y) (δ : y ⟶ z) :
    (associatorTrack γ (𝟙 y) δ).hom ≫ whiskerLeftTrack γ (leftUnitorTrack δ).hom =
      whiskerRightTrack (rightUnitorTrack γ).hom δ

/-- The fundamental 2-groupoid `Π₂(X)` as a bicategory, given the laws `Coherent X`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
instance bicategory [Coherent X] : Bicategory (FundamentalTwoGroupoid X) where
  homCategory x y := (homGroupoid x y).toCategory
  whiskerLeft := whiskerLeftTrack
  whiskerRight := whiskerRightTrack
  associator := associatorTrack
  leftUnitor := leftUnitorTrack
  rightUnitor := rightUnitorTrack
  whiskerLeft_id := by intros; exact CategoryTheory.Functor.map_id _ _
  whiskerLeft_comp := by intros; exact CategoryTheory.Functor.map_comp _ _ _
  id_whiskerRight := by intros; exact CategoryTheory.Functor.map_id _ _
  comp_whiskerRight := by intros; exact CategoryTheory.Functor.map_comp _ _ _
  id_whiskerLeft := Coherent.id_whiskerLeft
  comp_whiskerLeft := Coherent.comp_whiskerLeft
  whiskerRight_id := Coherent.whiskerRight_id
  whiskerRight_comp := Coherent.whiskerRight_comp
  whisker_assoc := Coherent.whisker_assoc
  whisker_exchange := Coherent.whisker_exchange
  pentagon := Coherent.pentagon
  triangle := Coherent.triangle

/-- The 2-tracks `γ ⇒ γ'` between paths `γ γ' : Path g g'`: the 2-cells of `Π₂(X)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
abbrev Track {g g' : X} (γ γ' : Path g g') : Type u :=
  @Quiver.Hom ((⟨g⟩ : FundamentalTwoGroupoid X) ⟶ ⟨g'⟩) (homGroupoid ⟨g⟩ ⟨g'⟩).toQuiver ⟨γ⟩ ⟨γ'⟩

/-- The 1-cell `⟨g⟩ ⟶ ⟨g'⟩` of `Π₂(X)` given by a path `γ : g → g'`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
abbrev ofPath {g g' : X} (γ : Path g g') : (⟨g⟩ : FundamentalTwoGroupoid X) ⟶ ⟨g'⟩ := ⟨γ⟩

variable {M : Type u} [TopologicalSpace M] [Mul M] [ContinuousMul M]

/-- The 2-track `m · γ'` (pointwise product of a 2-track `m : γ ⇒ γ₂` with a path `γ'`): the
image of `m` under `γ ↦ γ.mul γ'`, part of the tensor product of `Π₂(G)`. This is `m ⊗ id_{γ'}`,
one half of Definition 3.5's pointwise product of 2-tracks; the general product
`m · n : γ·δ ⇒ γ₂·δ₂` is `mulTrackRight m δ ≫ mulTrackLeft γ₂ n`, which equals
`mulTrackLeft γ n ≫ mulTrackRight m δ₂` and, for `m = [H]`, `n = [K]`, the class of
`(s, t) ↦ H(s, t)·K(s, t)` (not proved here).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def mulTrackRight {g g' h h' : M} {γ γ₂ : Path g g'} (m : Track γ γ₂) (γ' : Path h h') :
    Track (γ.mul γ') (γ₂.mul γ') :=
  (FundamentalGroupoid.map ⟨fun p : Path g g' => p.mul γ', Path.continuous_uncurry_iff.1
    (((Path.continuous_uncurry_iff.2 continuous_id).comp continuous_id).mul
      (γ'.continuous.comp continuous_snd))⟩).map m

/-- The 2-track `γ · m` (pointwise product of a path `γ` with a 2-track `m : γ' ⇒ γ'₂`): the
image of `m` under `γ' ↦ γ.mul γ'`, part of the tensor product of `Π₂(G)`. This is `id_γ ⊗ m`,
the other half of Definition 3.5's pointwise product of 2-tracks (see `mulTrackRight` for the
general product and its interchange law).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def mulTrackLeft {g g' h h' : M} (γ : Path g g') {γ' γ'₂ : Path h h'} (m : Track γ' γ'₂) :
    Track (γ.mul γ') (γ.mul γ'₂) :=
  (FundamentalGroupoid.map ⟨fun p : Path h h' => γ.mul p, Path.continuous_uncurry_iff.1
    ((γ.continuous.comp continuous_snd).mul
      ((Path.continuous_uncurry_iff.2 continuous_id).comp continuous_id))⟩).map m

/-- The identity 2-track `(γ₁ ∘ γ₂)·(δ₁ ∘ δ₂) ⇒ (γ₁·δ₁) ∘ (γ₂·δ₂)`: `Path.mul` commutes pointwise
with `Path.trans`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def mulTransTrack {g g' g'' h h' h'' : M} (γ₁ : Path g g') (γ₂ : Path g' g'') (δ₁ : Path h h')
    (δ₂ : Path h' h'') :
    Track ((γ₁.trans γ₂).mul (δ₁.trans δ₂)) ((γ₁.mul δ₁).trans (γ₂.mul δ₂)) :=
  eqToHom (congrArg FundamentalGroupoid.mk (Path.ext (funext fun t => by
    simp only [Path.mul_apply, Path.trans_apply]; split_ifs <;> rfl)))

/-- The identity 2-track `1_g · 1_h ⇒ 1_{gh}` between constant paths.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def mulReflTrack (g h : M) : Track ((Path.refl g).mul (Path.refl h)) (Path.refl (g * h)) :=
  eqToHom (congrArg FundamentalGroupoid.mk (Path.ext (funext fun _ => by
    simp only [Path.mul_apply, Path.refl_apply])))

end FundamentalTwoGroupoid

namespace CategoryTheory.Bicategory

variable (C : Type u) [Bicategory.{w, v} C]

/-- `Aut(C)`: auto-equivalences of `C`, pseudo-natural equivalences between them and invertible
modifications; the full sub-bicategory of `K(C ⥤ᵖ C)` on the equivalences of bicategories.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
abbrev AutEquiv :=
  InducedBicategory (UnderlyingTwoGroupoid (C ⥤ᵖ C))
    fun F : {F : C ⥤ᵖ C // F.IsEquivalence} => (⟨⟨F.1⟩⟩ : UnderlyingTwoGroupoid (C ⥤ᵖ C))

variable {C}

namespace AutEquiv

/-- The auto-equivalence underlying an object of `Aut(C)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
abbrev toPseudofunctor (F : AutEquiv C) : C ⥤ᵖ C :=
  Subtype.val (p := fun F : C ⥤ᵖ C => F.IsEquivalence) F

/-- The pseudo-natural equivalence underlying a 1-cell of `Aut(C)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
abbrev trans {F F' : AutEquiv C} (σ : F ⟶ F') : F.toPseudofunctor ⟶ F'.toPseudofunctor :=
  σ.hom.of.1

/-- The component at `c` of the invertible modification underlying a 2-cell of `Aut(C)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
abbrev app {F F' : AutEquiv C} {σ σ' : F ⟶ F'} (Γ : σ ⟶ σ') (c : C) :
    (trans σ).app c ⟶ (trans σ').app c :=
  Γ.hom.iso.hom.as.app c

end AutEquiv

/-- Naturality of transport: for 1-cells `φ_k : X_k ⟶ Y_k` and `p : a = b`, the 2-isomorphism
`φ_a ≫ eqToHom ≅ eqToHom ≫ φ_b` (used to state the laws of `ω`, `γ`, `δ` in components).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
def eqToHomConjIso {K : Type*} {X Y : K → C} (φ : ∀ k, X k ⟶ Y k) {a b : K} (p : a = b) :
    φ a ≫ eqToHom (congrArg Y p) ≅ eqToHom (congrArg X p) ≫ φ b := by
  subst p; exact ρ_ (φ a) ≪≫ (λ_ (φ a)).symm

/-- Transport of a family `θ_k : c ⟶ Y_k` along `p : a = b`: `θ_a ≫ eqToHom ≅ θ_b`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.12.
Catalogue: qt-def-explicit-data-of-a-homotopy-fixed-point-object-of-c-g. -/
def eqToHomTransportIso {K : Type*} {c : C} {Y : K → C} (θ : ∀ k, c ⟶ Y k) {a b : K}
    (p : a = b) : θ a ≫ eqToHom (congrArg Y p) ≅ θ b := by
  subst p; exact ρ_ (θ a)

/-- A pseudofunctor applied to a transport: `F(eqToHom p) ≅ eqToHom (F p)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
def mapEqToHomIso {D : Type*} [Bicategory D] (F : C ⥤ᵖ D) {X Y : C} (p : X = Y) :
    F.map (eqToHom p) ≅ eqToHom (congrArg F.obj p) := by
  subst p; exact F.mapId X

variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FundamentalTwoGroupoid.Coherent G]

/-- `F_g = ρ(g) : C ⥤ᵖ C` for a weak 2-functor `ρ : Π₂(G) → Aut(C)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
abbrev actObj (ρ : FundamentalTwoGroupoid G ⥤ᵖ AutEquiv C) (g : G) : C ⥤ᵖ C :=
  (ρ.obj ⟨g⟩).toPseudofunctor

/-- `ρ(γ) : F_g ⟶ F_h` for a path `γ : g → h`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
abbrev actPath (ρ : FundamentalTwoGroupoid G ⥤ᵖ AutEquiv C) {g h : G} (γ : Path g h) :
    actObj ρ g ⟶ actObj ρ h :=
  AutEquiv.trans (ρ.map ⟨γ⟩)

/-- Transport of `ρ(γ)` along an equality of paths with moving endpoints: for `γ : a → b`,
`γ' : a' → b'`, `a = a'`, `b = b'` and `γ t = γ' t`, `ρ(γ)_c ≫ eqToHom ≅ eqToHom ≫ ρ(γ')_c` (used
for the laws of `ω`, `γ`, `δ` along paths).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
def actPathCongrIso (ρ : FundamentalTwoGroupoid G ⥤ᵖ AutEquiv C) {a a' b b' : G} (ha : a = a')
    (hb : b = b') (γ : Path a b) (γ' : Path a' b') (h : ∀ t, γ t = γ' t) (c : C) :
    (actPath ρ γ).app c ≫ eqToHom (congrArg (fun x => (actObj ρ x).obj c) hb) ≅
      eqToHom (congrArg (fun x => (actObj ρ x).obj c) ha) ≫ (actPath ρ γ').app c := by
  subst ha hb
  obtain rfl : γ = γ' := Path.ext (funext h)
  exact ρ_ _ ≪≫ (λ_ _).symm

variable (G C) in
/-- A `G`-action on `C` (Definition 3.6, unpacked as in Remark 3.8): a weak 2-functor
`ρ : Π₂(G) → Aut(C)` (giving `F_g`, `ρ(γ)`, `ρ(m)`, `φ` and their three laws), pseudo-natural
equivalences `χ_{g,h} : F_g ∘ F_h ⟶ F_{gh}` and `ι : id_C ⟶ F_e`, the invertible modification
`ρ(γ) ⊗ ρ(γ') ≅ ρ(γ·γ')` making `χ` pseudo-natural (natural in 2-tracks), and `ω`, `γ`, `δ`
(3.7–3.9) by components, natural in `c` and along paths in `G`; `χ` is compatible with `ρ.mapComp`
and `ρ.mapId`; HTA1 (`associativity_assoc`) and HTA2 (`associativity_unit`) hold in components.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.6.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.8.
Catalogue: qt-def-explicit-data-of-a-g-action-on-a-bicategory. -/
structure GroupAction where
  /-- The weak 2-functor `ρ : Π₂(G) → Aut(C)`. -/
  toPseudofunctor : FundamentalTwoGroupoid G ⥤ᵖ AutEquiv C
  /-- `χ_{g,h} : F_g ∘ F_h ⟶ F_{gh}`. -/
  tensorator (g h : G) :
    (actObj toPseudofunctor h).comp (actObj toPseudofunctor g) ⟶ actObj toPseudofunctor (g * h)
  tensorator_mem (g h : G) : (equivalenceClass (C ⥤ᵖ C)).mem (tensorator g h)
  /-- `ι : id_C ⟶ F_e`. -/
  unitor : Pseudofunctor.id C ⟶ actObj toPseudofunctor 1
  unitor_mem : (equivalenceClass (C ⥤ᵖ C)).mem unitor
  /-- Pseudo-naturality of `χ` along paths `γ : g → g'`, `γ' : h → h'`. -/
  tensoratorPath {g g' h h' : G} (γ : Path g g') (γ' : Path h h') :
    Pseudofunctor.StrongTrans.hcomp (actPath toPseudofunctor γ') (actPath toPseudofunctor γ) ≫
      tensorator g' h' ≅ tensorator g h ≫ actPath toPseudofunctor (γ.mul γ')
  /-- `ω_{g,h,k}` at `c`, filling the pentagon (3.7) for `χ`. -/
  associativity (g h k : G) (c : C) :
    (tensorator g h).app ((actObj toPseudofunctor k).obj c) ≫ (tensorator (g * h) k).app c ≫
      eqToHom (by rw [mul_assoc]) ≅
    (actObj toPseudofunctor g).map ((tensorator h k).app c) ≫ (tensorator g (h * k)).app c
  /-- The left unit modification (3.8) at `c`. -/
  leftUnitality (g : G) (c : C) :
    unitor.app ((actObj toPseudofunctor g).obj c) ≫ (tensorator 1 g).app c ≫
      eqToHom (by rw [one_mul]) ≅ 𝟙 ((actObj toPseudofunctor g).obj c)
  /-- The right unit modification (3.9) at `c`. -/
  rightUnitality (g : G) (c : C) :
    (actObj toPseudofunctor g).map (unitor.app c) ≫ (tensorator g 1).app c ≫
      eqToHom (by rw [mul_one]) ≅ 𝟙 ((actObj toPseudofunctor g).obj c)
  /-- Naturality of `tensoratorPath` in a 2-track `m : γ ⇒ γ₂` of the first factor. -/
  tensoratorPath_track_left {g g' h h' : G} {γ γ₂ : Path g g'} (γ' : Path h h')
      (m : FundamentalTwoGroupoid.Track γ γ₂) (c : C) :
    ((actObj toPseudofunctor g).map ((actPath toPseudofunctor γ').app c) ◁
        AutEquiv.app (toPseudofunctor.map₂ m) ((actObj toPseudofunctor h').obj c)) ▷
          (tensorator g' h').app c ≫ (tensoratorPath γ₂ γ').hom.as.app c =
      (tensoratorPath γ γ').hom.as.app c ≫ (tensorator g h).app c ◁
        AutEquiv.app (toPseudofunctor.map₂ (FundamentalTwoGroupoid.mulTrackRight m γ')) c
  /-- Naturality of `tensoratorPath` in a 2-track `m : γ' ⇒ γ'₂` of the second factor. -/
  tensoratorPath_track_right {g g' h h' : G} (γ : Path g g') {γ' γ'₂ : Path h h'}
      (m : FundamentalTwoGroupoid.Track γ' γ'₂) (c : C) :
    ((actObj toPseudofunctor g).map₂ (AutEquiv.app (toPseudofunctor.map₂ m) c) ▷
        (actPath toPseudofunctor γ).app ((actObj toPseudofunctor h').obj c)) ▷
          (tensorator g' h').app c ≫ (tensoratorPath γ γ'₂).hom.as.app c =
      (tensoratorPath γ γ').hom.as.app c ≫ (tensorator g h).app c ◁
        AutEquiv.app (toPseudofunctor.map₂ (FundamentalTwoGroupoid.mulTrackLeft γ m)) c
  /-- Naturality of `ω` in `c` (the modification law of (3.7)). -/
  associativity_naturality (g h k : G) {c c' : C} (f : c ⟶ c') :
    (actObj toPseudofunctor g).map ((actObj toPseudofunctor h).map
        ((actObj toPseudofunctor k).map f)) ◁ (associativity g h k c').hom ≫
      (α_ _ _ _).inv ≫
      ((actObj toPseudofunctor g).mapComp _ ((tensorator h k).app c')).inv ▷
        (tensorator g (h * k)).app c' ≫
      (actObj toPseudofunctor g).map₂ ((tensorator h k).naturality f).hom ▷
        (tensorator g (h * k)).app c' ≫
      ((actObj toPseudofunctor g).mapComp ((tensorator h k).app c) _).hom ▷
        (tensorator g (h * k)).app c' ≫ (α_ _ _ _).hom ≫
      (actObj toPseudofunctor g).map ((tensorator h k).app c) ◁
        ((tensorator g (h * k)).naturality f).hom ≫ (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫
      ((tensorator g h).naturality ((actObj toPseudofunctor k).map f)).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ (tensorator g h).app ((actObj toPseudofunctor k).obj c) ◁
        ((α_ _ _ _).inv ≫ ((tensorator (g * h) k).naturality f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          (tensorator (g * h) k).app c ◁
            (eqToHomConjIso (fun x => (actObj toPseudofunctor x).map f) (mul_assoc g h k)).hom ≫
          (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (associativity g h k c).hom ▷ (actObj toPseudofunctor (g * (h * k))).map f
  /-- Naturality of `γ` in `c` (the modification law of (3.8)). -/
  leftUnitality_naturality (g : G) {c c' : C} (f : c ⟶ c') :
    (actObj toPseudofunctor g).map f ◁ (leftUnitality g c').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv =
    (α_ _ _ _).inv ≫ (unitor.naturality ((actObj toPseudofunctor g).map f)).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ unitor.app ((actObj toPseudofunctor g).obj c) ◁
        ((α_ _ _ _).inv ≫ ((tensorator 1 g).naturality f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          (tensorator 1 g).app c ◁
            (eqToHomConjIso (fun x => (actObj toPseudofunctor x).map f) (one_mul g)).hom ≫
          (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (leftUnitality g c).hom ▷ (actObj toPseudofunctor g).map f
  /-- Naturality of `δ` in `c` (the modification law of (3.9)). -/
  rightUnitality_naturality (g : G) {c c' : C} (f : c ⟶ c') :
    (actObj toPseudofunctor g).map f ◁ (rightUnitality g c').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv =
    (α_ _ _ _).inv ≫ ((actObj toPseudofunctor g).mapComp f (unitor.app c')).inv ▷ _ ≫
      (actObj toPseudofunctor g).map₂ (unitor.naturality f).hom ▷ _ ≫
      ((actObj toPseudofunctor g).mapComp (unitor.app c) _).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ (actObj toPseudofunctor g).map (unitor.app c) ◁
        ((α_ _ _ _).inv ≫ ((tensorator g 1).naturality f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          (tensorator g 1).app c ◁
            (eqToHomConjIso (fun x => (actObj toPseudofunctor x).map f) (mul_one g)).hom ≫
          (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (rightUnitality g c).hom ▷ (actObj toPseudofunctor g).map f
  /-- Pseudo-naturality of `χ` along composite paths: `tensoratorPath` is compatible with
  `ρ.mapComp`. -/
  tensoratorPath_trans {g g' g'' h h' h'' : G} (γ₁ : Path g g') (γ₂ : Path g' g'')
      (δ₁ : Path h h') (δ₂ : Path h' h'') (c : C) :
    (tensoratorPath (γ₁.trans γ₂) (δ₁.trans δ₂)).hom.as.app c ≫
      (tensorator g h).app c ◁ (AutEquiv.app (toPseudofunctor.map₂
          (FundamentalTwoGroupoid.mulTransTrack γ₁ γ₂ δ₁ δ₂)) c ≫
        AutEquiv.app (toPseudofunctor.mapComp (FundamentalTwoGroupoid.ofPath (γ₁.mul δ₁))
          (FundamentalTwoGroupoid.ofPath (γ₂.mul δ₂))).hom c) =
    ((actObj toPseudofunctor g).map₂ (AutEquiv.app (toPseudofunctor.mapComp
        (FundamentalTwoGroupoid.ofPath δ₁) (FundamentalTwoGroupoid.ofPath δ₂)).hom c) ≫
        ((actObj toPseudofunctor g).mapComp _ _).hom) ▷ _ ▷ _ ≫
      (_ ◁ AutEquiv.app (toPseudofunctor.mapComp (FundamentalTwoGroupoid.ofPath γ₁)
        (FundamentalTwoGroupoid.ofPath γ₂)).hom _) ▷ _ ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ _ ◁ _ ◁ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ ((actPath toPseudofunctor γ₁).naturality ((actPath toPseudofunctor δ₂).app c)).hom ▷ _ ≫
      _ ◁ (α_ _ _ _).hom ≫ _ ◁ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ _ ◁ (tensoratorPath γ₂ δ₂).hom.as.app c ≫
      _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _ ≫
      (tensoratorPath γ₁ δ₁).hom.as.app c ▷ _ ≫ (α_ _ _ _).hom
  /-- Pseudo-naturality of `χ` along constant paths: `tensoratorPath` is compatible with
  `ρ.mapId`. -/
  tensoratorPath_refl (g h : G) (c : C) :
    (tensoratorPath (Path.refl g) (Path.refl h)).hom.as.app c ≫
      (tensorator g h).app c ◁ (AutEquiv.app (toPseudofunctor.map₂
          (FundamentalTwoGroupoid.mulReflTrack g h)) c ≫
        AutEquiv.app (toPseudofunctor.mapId ⟨g * h⟩).hom c) =
    ((actObj toPseudofunctor g).map₂ (AutEquiv.app (toPseudofunctor.mapId ⟨h⟩).hom c) ≫
        ((actObj toPseudofunctor g).mapId _).hom) ▷ _ ▷ _ ≫
      ((λ_ _).hom ≫ AutEquiv.app (toPseudofunctor.mapId ⟨g⟩).hom _) ▷ _ ≫
      (λ_ _).hom ≫ (ρ_ _).inv
  /-- The modification law of `ω` (3.7) along paths `γ, δ, ε` in `G`, against
  `tensoratorPath`. -/
  associativity_path {g g' h h' k k' : G} (γ : Path g g') (δ : Path h h') (ε : Path k k')
      (c : C) :
    ((actObj toPseudofunctor g).map
        ((actObj toPseudofunctor h).map ((actPath toPseudofunctor ε).app c)) ≫
      (actObj toPseudofunctor g).map
        ((actPath toPseudofunctor δ).app ((actObj toPseudofunctor k').obj c)) ≫
      (actPath toPseudofunctor γ).app _) ◁ (associativity g' h' k' c).hom ≫
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫ _ ◁ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ _ ◁ ((actPath toPseudofunctor γ).naturality ((tensorator h' k').app c)).inv ▷ _ ≫
      _ ◁ _ ◁ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (_ ◁ ((actObj toPseudofunctor g).mapComp _ _).inv ≫
        ((actObj toPseudofunctor g).mapComp _ _).inv) ▷ _ ≫
      (actObj toPseudofunctor g).map₂ ((α_ _ _ _).inv ≫ (tensoratorPath δ ε).hom.as.app c) ▷ _ ≫
      ((actObj toPseudofunctor g).mapComp _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ (tensoratorPath γ (δ.mul ε)).hom.as.app c =
    (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (tensoratorPath γ δ).hom.as.app ((actObj toPseudofunctor k').obj c) ▷ _ ≫
      _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      ((tensorator g h).naturality ((actPath toPseudofunctor ε).app c)).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (tensoratorPath (γ.mul δ) ε).hom.as.app c ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (actPathCongrIso toPseudofunctor (mul_assoc g h k) (mul_assoc g' h' k')
        ((γ.mul δ).mul ε) (γ.mul (δ.mul ε))
        (fun _ => by simp only [Path.mul_apply, mul_assoc]) c).hom ≫
      _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (associativity g h k c).hom ▷ _ ≫ (α_ _ _ _).hom
  /-- The modification law of `γ` (3.8) along a path `δ` in `G`, against `tensoratorPath`. -/
  leftUnitality_path {g g' : G} (δ : Path g g') (c : C) :
    (actPath toPseudofunctor δ).app c ◁ (leftUnitality g' c).hom ≫ (ρ_ _).hom =
    (α_ _ _ _).inv ≫ (unitor.naturality ((actPath toPseudofunctor δ).app c)).hom ▷ _ ≫
      (α_ _ _ _).hom ≫
      _ ◁ ((ρ_ _).inv ≫ _ ◁ AutEquiv.app (toPseudofunctor.mapId ⟨1⟩).inv _) ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ (tensoratorPath (Path.refl 1) δ).hom.as.app c ▷ _ ≫
      _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (actPathCongrIso toPseudofunctor (one_mul g) (one_mul g')
        ((Path.refl 1).mul δ) δ
        (fun _ => by simp only [Path.mul_apply, Path.refl_apply, one_mul]) c).hom ≫
      _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (leftUnitality g c).hom ▷ _ ≫ (λ_ _).hom
  /-- The modification law of `δ` (3.9) along a path `σ` in `G`, against `tensoratorPath`. -/
  rightUnitality_path {g g' : G} (σ : Path g g') (c : C) :
    (actPath toPseudofunctor σ).app c ◁ (rightUnitality g' c).hom ≫ (ρ_ _).hom =
    (α_ _ _ _).inv ≫ ((actPath toPseudofunctor σ).naturality (unitor.app c)).inv ▷ _ ≫
      (α_ _ _ _).hom ≫
      _ ◁ ((λ_ _).inv ≫ (((actObj toPseudofunctor g).mapId _).inv ≫
        (actObj toPseudofunctor g).map₂ (AutEquiv.app (toPseudofunctor.mapId ⟨1⟩).inv c)) ▷ _) ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ (tensoratorPath σ (Path.refl 1)).hom.as.app c ▷ _ ≫
      _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (actPathCongrIso toPseudofunctor (mul_one g) (mul_one g')
        (σ.mul (Path.refl 1)) σ
        (fun _ => by simp only [Path.mul_apply, Path.refl_apply, mul_one]) c).hom ≫
      _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (rightUnitality g c).hom ▷ _ ≫ (λ_ _).hom
  /-- HTA1 at `c`: the two pastings of `ω`'s from `((gh)k)l` to `g(h(kl))` agree. -/
  associativity_assoc (g h k l : G) (c : C) :
    (tensorator g h).app _ ◁ (tensorator (g * h) k).app _ ◁ (tensorator (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj toPseudofunctor x).obj c) (mul_assoc (g * h) k l))
          (congrArg (fun x => (actObj toPseudofunctor x).obj c) (mul_assoc g h (k * l)))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (associativity (g * h) k l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      ((tensorator g h).naturality ((tensorator k l).app c)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (associativity g h (k * l) c).hom =
    (tensorator g h).app _ ◁ (tensorator (g * h) k).app _ ◁ (tensorator (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj toPseudofunctor (x * l)).obj c) (mul_assoc g h k))
          (congrArg (fun x => (actObj toPseudofunctor x).obj c)
            (by simp only [mul_assoc]))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (tensorator x l).app c) (mul_assoc g h k)).hom ▷ _ ≫
      _ ◁ _ ◁ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (associativity g h k ((actObj toPseudofunctor l).obj c)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ _ ◁ (eqToHomTransIso
          (congrArg (fun x => (actObj toPseudofunctor x).obj c) (mul_assoc g (h * k) l))
          (congrArg (fun x => (actObj toPseudofunctor (g * x)).obj c) (mul_assoc h k l))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (associativity g (h * k) l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (tensorator g x).app c) (mul_assoc h k l)).hom ≫
      _ ◁ _ ◁ (mapEqToHomIso (actObj toPseudofunctor g)
        (congrArg (fun x => (actObj toPseudofunctor x).obj c) (mul_assoc h k l))).inv ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((actObj toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (α_ _ _ _).inv ≫ ((actObj toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (actObj toPseudofunctor g).map₂ (associativity h k l c).hom ▷ _ ≫
      ((actObj toPseudofunctor g).mapComp _ _).hom ▷ _ ≫ (α_ _ _ _).hom
  /-- HTA2 at `c`: `ω_{g,e,h}` pasted with `γ_h` and `δ_g` is trivial. -/
  associativity_unit (g h : G) (c : C) :
    (actObj toPseudofunctor g).map (unitor.app ((actObj toPseudofunctor h).obj c)) ◁
        (tensorator g 1).app ((actObj toPseudofunctor h).obj c) ◁
          (eqToHomConjIso (fun x => (tensorator x h).app c) (mul_one g)).hom ≫
      _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (rightUnitality g ((actObj toPseudofunctor h).obj c)).hom ▷ _ ≫ (λ_ _).hom =
    (actObj toPseudofunctor g).map (unitor.app ((actObj toPseudofunctor h).obj c)) ◁
        (tensorator g 1).app ((actObj toPseudofunctor h).obj c) ◁ (tensorator (g * 1) h).app c ◁
          (eqToHomTransIso
            (congrArg (fun x => (actObj toPseudofunctor x).obj c) (mul_assoc g 1 h))
            (congrArg (fun x => (actObj toPseudofunctor (g * x)).obj c) (one_mul h))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (associativity g 1 h c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (tensorator g x).app c) (one_mul h)).hom ≫
      _ ◁ _ ◁ (mapEqToHomIso (actObj toPseudofunctor g)
        (congrArg (fun x => (actObj toPseudofunctor x).obj c) (one_mul h))).inv ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((actObj toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (α_ _ _ _).inv ≫ ((actObj toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (actObj toPseudofunctor g).map₂ (leftUnitality h c).hom ▷ _ ≫
      ((actObj toPseudofunctor g).mapId _).hom ▷ _ ≫ (λ_ _).hom

namespace GroupAction

variable (ρ : GroupAction C G)

/-- A homotopy fixed point `(c, Θ, Π, M)` (Remark 3.12): `Θ : Δ_c ⟶ ev_c ∘ ρ` a pseudo-natural
equivalence (components `Θ_g : c ⟶ F_g c`, `Θ_γ`, its three laws), `Π_{g,h}` (3.16), `M` (3.17),
with the modification law of `Π`, the coherence (3.18) and the unit conditions with `γ`, `δ`:
`θMul_one_left` renders (3.19) (`Π_{e,x}`, `M`, `ι_{F_x(c)}`, `γ`) and `θMul_one_right` renders
(3.20) (`F_x(Θ_e)`, `F_x(M)`, `F_x(ι_c)`, `δ⁻¹`, `Π_{x,e}`). The printed `δ⁻¹` is
`(ρ.rightUnitality x c).hom`: Lean's `rightUnitality` is the inverse of the printed `δ`. The
directions of the 2-cells in (3.19), (3.20) are given only in figures of the source; the
correspondence here is by labels and types.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.12.
Catalogue: qt-def-explicit-data-of-a-homotopy-fixed-point-object-of-c-g. -/
structure HomotopyFixedPoint where
  /-- The object `c`. -/
  obj : C
  /-- `Θ_g : c ⟶ F_g(c)`. -/
  θ (g : G) : obj ⟶ (actObj ρ.toPseudofunctor g).obj obj
  θ_mem (g : G) : (equivalenceClass C).mem (θ g)
  /-- `Θ_γ` for a path `γ : g → h`. -/
  θPath {g h : G} (γ : Path g h) : 𝟙 obj ≫ θ h ≅ θ g ≫ (actPath ρ.toPseudofunctor γ).app obj
  θPath_track {g h : G} {γ γ' : Path g h} (m : FundamentalTwoGroupoid.Track γ γ') :
    (θPath γ').hom = (θPath γ).hom ≫ θ g ◁ AutEquiv.app (ρ.toPseudofunctor.map₂ m) obj
  θPath_refl (g : G) : (θPath (Path.refl g)).hom ≫
      θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).hom obj = (λ_ (θ g)).hom ≫ (ρ_ (θ g)).inv
  θPath_trans {g h k : G} (γ : Path g h) (δ : Path h k) : (θPath (γ.trans δ)).hom ≫
      θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapComp (⟨γ⟩ : (⟨g⟩ : FundamentalTwoGroupoid G) ⟶ ⟨h⟩)
        (⟨δ⟩ : (⟨h⟩ : FundamentalTwoGroupoid G) ⟶ ⟨k⟩)).hom obj =
    (λ_ (𝟙 obj)).inv ▷ θ k ⊗≫ 𝟙 obj ◁ (θPath δ).hom ⊗≫
      (θPath γ).hom ▷ (actPath ρ.toPseudofunctor δ).app obj ⊗≫
      𝟙 (θ g ≫ (actPath ρ.toPseudofunctor γ).app obj ≫ (actPath ρ.toPseudofunctor δ).app obj)
  /-- `Π_{g,h}` (3.16). -/
  θMul (g h : G) :
    θ g ≫ (actObj ρ.toPseudofunctor g).map (θ h) ≫ (ρ.tensorator g h).app obj ≅ θ (g * h)
  /-- `M` (3.17). -/
  θOne : θ 1 ≅ ρ.unitor.app obj
  /-- `Π` is a modification: naturality of `Π_{g,h}` along paths `γ : g → g'`, `δ : h → h'`. -/
  θMul_path {g g' h h' : G} (γ : Path g g') (δ : Path h h') :
    (α_ _ _ _).inv ≫ (θPath γ).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      θ g ◁ ((α_ _ _ _).inv ≫ ((actPath ρ.toPseudofunctor γ).naturality (θ h')).inv ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).map₂ ((λ_ (θ h')).inv ≫ (θPath δ).hom) ▷ _) ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).mapComp (θ h) _).hom ▷ _ ▷ _ ≫
        (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (θ h) ◁ (ρ.tensoratorPath γ δ).hom.as.app obj ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (θMul g h).hom ▷ (actPath ρ.toPseudofunctor (γ.mul δ)).app obj =
    𝟙 obj ◁ (θMul g' h').hom ≫ (θPath (γ.mul δ)).hom
  /-- The coherence condition (3.18) of `Π` with `χ` and `ω`. -/
  θMul_assoc (g h k : G) :
    θ g ◁ (actObj ρ.toPseudofunctor g).map (θ h) ◁ ((α_ _ _ _).inv ≫
        ((ρ.tensorator g h).naturality (θ k)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
      θ g ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (θMul g h).hom ▷ _ ≫
      θ (g * h) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (θMul (g * h) k).hom ▷ _ ≫
      (eqToHomTransportIso θ (mul_assoc g h k)).hom =
    θ g ◁ (actObj ρ.toPseudofunctor g).map (θ h) ◁
        ((actObj ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map (θ k)) ◁
          (ρ.associativity g h k obj).hom ≫ (α_ _ _ _).inv ≫
          ((actObj ρ.toPseudofunctor g).mapComp _ _).inv ▷ _) ≫
      θ g ◁ (α_ _ _ _).inv ≫ θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (θMul h k).hom ▷ _ ≫ (θMul g (h * k)).hom
  /-- The left unit condition, relating `Π_{e,g}`, `M` and `γ`. -/
  θMul_one_left (g : G) :
    (θMul 1 g).hom ▷ eqToHom (by rw [one_mul]) ≫ (eqToHomTransportIso θ (one_mul g)).hom =
    (α_ _ _ _).hom ≫ θOne.hom ▷ _ ≫ ρ.unitor.app obj ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (ρ.unitor.naturality (θ g)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
      θ g ◁ (ρ.leftUnitality g obj).hom ≫ (ρ_ _).hom
  /-- The right unit condition, relating `Π_{g,e}`, `M` and `δ`. -/
  θMul_one_right (g : G) :
    (θMul g 1).hom ▷ eqToHom (by rw [mul_one]) ≫ (eqToHomTransportIso θ (mul_one g)).hom =
    (α_ _ _ _).hom ≫ θ g ◁ ((actObj ρ.toPseudofunctor g).map₂ θOne.hom ▷ _) ▷ _ ≫
      θ g ◁ (α_ _ _ _).hom ≫ θ g ◁ (ρ.rightUnitality g obj).hom ≫ (ρ_ _).hom

namespace HomotopyFixedPoint

variable {ρ}

/-- A 1-morphism `(f, m)` of homotopy fixed points (a trimodification): `f : c ⟶ c'` and
`m_g : Θ'_g ∘ f ≅ F_g(f) ∘ Θ_g`, subject to the modification condition (3.25) (`m_path`), the
unit condition (3.24) (`m_one`) and the condition (3.23) with `Π`, `Π'` and `χ` (`m_mul`).
The text of (3.22) does not make explicit which way the invertible `m_g` points; the other way,
`n = m.symm` with `n_g : Θ_g ≫ F_g(f) ≅ f ≫ Θ'_g`, gives the same 1-morphisms, and (3.23), (3.24)
then read in the printed arrangement.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.13.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.14.
Catalogue: qt-def-1-morphism-of-homotopy-fixed-points. -/
structure Hom (x y : HomotopyFixedPoint ρ) where
  /-- The 1-cell `f : c ⟶ c'`. -/
  f : x.obj ⟶ y.obj
  /-- `m_g` (3.22). -/
  m (g : G) : f ≫ y.θ g ≅ x.θ g ≫ (actObj ρ.toPseudofunctor g).map f
  /-- The modification condition (3.25). -/
  m_path {g h : G} (γ : Path g h) :
    𝟙 (f ≫ y.θ h) ⊗≫ f ◁ (y.θPath γ).hom ⊗≫ (m g).hom ▷ (actPath ρ.toPseudofunctor γ).app y.obj ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map f ≫ (actPath ρ.toPseudofunctor γ).app y.obj) =
    (m h).hom ⊗≫ (x.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map f ⊗≫
      x.θ g ◁ ((actPath ρ.toPseudofunctor γ).naturality f).inv ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map f ≫ (actPath ρ.toPseudofunctor γ).app y.obj)
  /-- The unit condition (3.24). -/
  m_one : f ◁ y.θOne.hom ≫ (ρ.unitor.naturality f).hom =
    (m 1).hom ≫ x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map f
  /-- The condition (3.23): compatibility of `m_{gh}` with `m_g`, `m_h`, `Π`, `Π'` and `χ`. -/
  m_mul (g h : G) : f ◁ (y.θMul g h).hom ≫ (m (g * h)).hom =
    (α_ _ _ _).inv ≫ (m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp f (y.θ h)).inv ▷ _ ≫
        (actObj ρ.toPseudofunctor g).map₂ (m h).hom ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality f).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map f

/-- A 2-morphism of homotopy fixed points (a perturbation): `α : f ⟶ ξ` with
`n_g ∘ (id * α) = (F_g(α) * id) ∘ m_g` for every `g` (3.26).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.15.
Catalogue: qt-def-2-morphism-of-homotopy-fixed-points. -/
@[ext]
structure Hom₂ {x y : HomotopyFixedPoint ρ} (φ ψ : Hom x y) where
  /-- The 2-cell `α : f ⟶ ξ`. -/
  α : φ.f ⟶ ψ.f
  comm (g : G) : α ▷ y.θ g ≫ (ψ.m g).hom =
    (φ.m g).hom ≫ x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ α

/-- The 1-morphisms of `C^G = Nat(Δ, ρ)`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
instance : Quiver (HomotopyFixedPoint ρ) := ⟨Hom⟩

/-- The hom-categories of `C^G`: 2-morphisms of homotopy fixed points, composed in `C`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
instance homCategory (x y : HomotopyFixedPoint ρ) : Category (x ⟶ y) where
  Hom φ ψ := Hom₂ φ ψ
  id φ := ⟨𝟙 φ.f, by
    intros; simp only [id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂_id, whiskerLeft_id,
      Category.comp_id]⟩
  comp a b := ⟨a.α ≫ b.α, by
    intros; rw [comp_whiskerRight, Category.assoc, b.comm, reassoc_of% a.comm,
      PrelaxFunctor.map₂_comp, whiskerLeft_comp]⟩
  id_comp _ := Hom₂.ext (Category.id_comp _)
  comp_id _ := Hom₂.ext (Category.comp_id _)
  assoc _ _ _ := Hom₂.ext (Category.assoc _ _ _)

/-- The identity 1-morphism `(𝟙 c, m)` of a homotopy fixed point `x = (c, Θ, Π, M)` of `C^G`,
with `m_g : 𝟙 ≫ Θ_g ≅ Θ_g ≫ F_g(𝟙)` the unitors followed by `F_g.mapId⁻¹`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
def Hom.id (x : HomotopyFixedPoint ρ) : x ⟶ x where
  f := 𝟙 x.obj
  m g := λ_ (x.θ g) ≪≫ (ρ_ (x.θ g)).symm ≪≫
    whiskerLeftIso (x.θ g) ((actObj ρ.toPseudofunctor g).mapId x.obj).symm
  m_path {g h} γ := by
    have key : x.θ h ◁ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv ≫
        ((λ_ (x.θ h)).inv ≫ (x.θPath γ).hom) ▷ (actObj ρ.toPseudofunctor h).map (𝟙 x.obj) ≫
        (x.θ g ≫ (actPath ρ.toPseudofunctor γ).app x.obj) ◁
          ((actObj ρ.toPseudofunctor h).mapId x.obj).hom =
        ((λ_ (x.θ h)).inv ≫ (x.θPath γ).hom) ▷ 𝟙 _ := by
      rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.naturality_id_inv]
    calc _ = 𝟙 (𝟙 x.obj ≫ x.θ h) ⊗≫ ((λ_ (x.θ h)).inv ≫ (x.θPath γ).hom) ▷ 𝟙 _ ⊗≫
          x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapId x.obj).inv ▷
            (actPath ρ.toPseudofunctor γ).app x.obj := by bicategory
      _ = 𝟙 (𝟙 x.obj ≫ x.θ h) ⊗≫ (x.θ h ◁ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv ≫
          ((λ_ (x.θ h)).inv ≫ (x.θPath γ).hom) ▷ (actObj ρ.toPseudofunctor h).map (𝟙 x.obj) ≫
          (x.θ g ≫ (actPath ρ.toPseudofunctor γ).app x.obj) ◁
            ((actObj ρ.toPseudofunctor h).mapId x.obj).hom) ⊗≫
          x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapId x.obj).inv ▷
            (actPath ρ.toPseudofunctor γ).app x.obj := by rw [key]
      _ = _ := by bicategory
  m_one := by
    simp only [Pseudofunctor.StrongTrans.naturality_id_hom, Pseudofunctor.id_mapId, Iso.refl_hom,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    erw [whisker_exchange]
    bicategory
  m_mul g h := by
    have hr : ∀ {a b : C} (F : C ⥤ᵖ C) (f : a ⟶ b), F.map₂ (ρ_ f).inv =
        (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv := by
      intro a b F f
      rw [← cancel_epi (F.map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Pseudofunctor.map₂_right_unitor]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
    have hm2 : (actObj ρ.toPseudofunctor g).map₂ ((λ_ (x.θ h)).hom ≫ (ρ_ (x.θ h)).inv ≫
      x.θ h ◁ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv) =
        ((actObj ρ.toPseudofunctor g).mapComp (𝟙 x.obj) (x.θ h)).hom ≫
          ((actObj ρ.toPseudofunctor g).mapId x.obj).hom ▷
            (actObj ρ.toPseudofunctor g).map (x.θ h) ≫
          (λ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).hom ≫
          (ρ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).inv ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁
            (((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).inv ≫
            (actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv) ≫
          ((actObj ρ.toPseudofunctor g).mapComp (x.θ h)
            ((actObj ρ.toPseudofunctor h).map (𝟙 x.obj))).inv := by
      simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_left_unitor, hr,
        Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
    have hN : ((ρ.tensorator g h).naturality (𝟙 x.obj)).hom =
        ((actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).hom ≫
          ((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).hom) ▷
            (ρ.tensorator g h).app x.obj ≫
          (λ_ ((ρ.tensorator g h).app x.obj)).hom ≫ (ρ_ ((ρ.tensorator g h).app x.obj)).inv ≫
          (ρ.tensorator g h).app x.obj ◁ ((actObj ρ.toPseudofunctor (g * h)).mapId x.obj).inv := by
      erw [Pseudofunctor.StrongTrans.naturality_id_hom, Pseudofunctor.comp_mapId]; exact rfl
    have hQ : (((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).inv ≫
      (actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv) ≫
      ((actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).hom ≫
      ((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).hom) = 𝟙 _ := by
      simp only [Category.assoc, PrelaxFunctor.map₂_inv_hom_assoc, Iso.inv_hom_id]
    have hX :=
      whisker_exchange (x.θMul g h).hom ((actObj ρ.toPseudofunctor (g * h)).mapId x.obj).inv
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    erw [hm2, hN]
    symm
    refine Eq.trans (b := (α_ _ _ _).inv ≫
      ((λ_ (x.θ g)).hom ≫ (ρ_ (x.θ g)).inv ≫
        x.θ g ◁
          ((actObj ρ.toPseudofunctor g).mapId x.obj).inv) ▷
            ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫
        (ρ.tensorator g h).app x.obj) ≫
      (α_ _ _ _).hom ≫ x.θ g ◁ ((α_ _ _ _).inv ≫
        ((((actObj ρ.toPseudofunctor g).mapComp (𝟙 x.obj) (x.θ h)).inv ≫
          ((actObj ρ.toPseudofunctor g).mapComp (𝟙 x.obj) (x.θ h)).hom) ≫
          ((actObj ρ.toPseudofunctor g).mapId x.obj).hom ▷
            (actObj ρ.toPseudofunctor g).map (x.θ h) ≫
          (λ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).hom ≫
          (ρ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).inv ≫
            (actObj ρ.toPseudofunctor g).map (x.θ h) ◁
              (((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).inv ≫
            (actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv) ≫
            (((actObj ρ.toPseudofunctor g).mapComp (x.θ h)
              ((actObj ρ.toPseudofunctor h).map (𝟙 x.obj))).inv ≫
            ((actObj ρ.toPseudofunctor g).mapComp (x.θ h)
              ((actObj ρ.toPseudofunctor h).map (𝟙 x.obj))).hom)) ▷
              (ρ.tensorator g h).app x.obj ≫
        (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁
          (((actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).hom ≫
          ((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).hom) ▷
            (ρ.tensorator g h).app x.obj ≫
          (λ_ ((ρ.tensorator g h).app x.obj)).hom ≫ (ρ_ ((ρ.tensorator g h).app x.obj)).inv ≫
          (ρ.tensorator g h).app x.obj ◁ ((actObj ρ.toPseudofunctor (g * h)).mapId x.obj).inv) ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (𝟙 x.obj)) ?_ ?_
    · bicategory
    refine Eq.trans (b := (α_ _ _ _).inv ≫
      ((λ_ (x.θ g)).hom ≫ (ρ_ (x.θ g)).inv) ▷ ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫
        (ρ.tensorator g h).app x.obj) ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((((actObj ρ.toPseudofunctor g).mapId x.obj).inv ≫
        ((actObj ρ.toPseudofunctor g).mapId x.obj).hom) ▷
          ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫
        (ρ.tensorator g h).app x.obj)) ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫ ((λ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).hom ≫
        (ρ_ ((actObj ρ.toPseudofunctor g).map (x.θ h))).inv) ▷ (ρ.tensorator g h).app x.obj ≫
        (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁
            (((((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).inv ≫
          (actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).inv) ≫
          ((actObj ρ.toPseudofunctor g).map₂ ((actObj ρ.toPseudofunctor h).mapId x.obj).hom ≫
          ((actObj ρ.toPseudofunctor g).mapId ((actObj ρ.toPseudofunctor h).obj x.obj)).hom)) ▷
            (ρ.tensorator g h).app x.obj) ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((λ_ ((ρ.tensorator g h).app x.obj)).hom ≫
          (ρ_ ((ρ.tensorator g h).app x.obj)).inv ≫
          (ρ.tensorator g h).app x.obj ◁ ((actObj ρ.toPseudofunctor (g * h)).mapId x.obj).inv) ≫
          (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (𝟙 x.obj)) ?_ ?_
    · erw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    refine Eq.trans (b := (λ_ _).hom ≫ (ρ_ _).inv ≫
      ((x.θ g ≫ (actObj ρ.toPseudofunctor g).map (x.θ h) ≫
        (ρ.tensorator g h).app x.obj) ◁ ((actObj ρ.toPseudofunctor (g * h)).mapId x.obj).inv ≫
        (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (𝟙 x.obj))) ?_ ?_
    · erw [Iso.inv_hom_id, hQ]; bicategory
    erw [hX]; bicategory

/-- The 2-cells `m_g` of the composite `(f ≫ f', m'')` of 1-morphisms `(f, m) : x ⟶ y` and
`(f', m') : y ⟶ z` of homotopy fixed points: `m'_g` whiskered by `f`, then `m_g` whiskered by
`F_g(f')`, then `F_g.mapComp⁻¹`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
def Hom.compM {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z) (g : G) :
    (φ.f ≫ ψ.f) ≫ z.θ g ≅ x.θ g ≫ (actObj ρ.toPseudofunctor g).map (φ.f ≫ ψ.f) :=
  α_ _ _ _ ≪≫ whiskerLeftIso φ.f (ψ.m g) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (φ.m g) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (x.θ g) ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).symm

/-- The unit condition (3.24) for `Hom.compM`. Internal glue for `Hom.comp`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.compM_one {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z) :
    (φ.f ≫ ψ.f) ◁ z.θOne.hom ≫ (ρ.unitor.naturality (φ.f ≫ ψ.f)).hom =
    (Hom.compM φ ψ 1).hom ≫ x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map (φ.f ≫ ψ.f) := by
  have h3 := ρ.unitor.naturality_comp φ.f ψ.f
  have ex := whisker_exchange x.θOne.hom ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).inv
  erw [← cancel_mono (ρ.unitor.app x.obj ◁ ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).hom)]
  erw [Category.assoc, h3, Pseudofunctor.id_mapComp]
  simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans (b := (α_ _ _ _).hom ≫
    φ.f ◁ (ψ.f ◁ z.θOne.hom ≫ (ρ.unitor.naturality ψ.f).hom) ≫
      (α_ _ _ _).inv ≫ (ρ.unitor.naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor 1).map ψ.f ≫
      (α_ _ _ _).hom) ?_ ?_
  · bicategory
  refine Eq.trans (b := (α_ _ _ _).hom ≫
    φ.f ◁ ((ψ.m 1).hom ≫ y.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map ψ.f) ≫
      (α_ _ _ _).inv ≫ (ρ.unitor.naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor 1).map ψ.f ≫
      (α_ _ _ _).hom) ?_ ?_
  · erw [ψ.m_one]; exact rfl
  refine Eq.trans (b := (α_ _ _ _).hom ≫ φ.f ◁ (ψ.m 1).hom ≫ (α_ _ _ _).inv ≫
      (φ.f ◁ y.θOne.hom ≫ (ρ.unitor.naturality φ.f).hom) ▷
        (actObj ρ.toPseudofunctor 1).map ψ.f ≫ (α_ _ _ _).hom) ?_ ?_
  · bicategory
  refine Eq.trans (b := (α_ _ _ _).hom ≫ φ.f ◁ (ψ.m 1).hom ≫ (α_ _ _ _).inv ≫
      ((φ.m 1).hom ≫ x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map φ.f) ▷
        (actObj ρ.toPseudofunctor 1).map ψ.f ≫ (α_ _ _ _).hom) ?_ ?_
  · erw [φ.m_one]; exact rfl
  refine Eq.trans (b := (α_ _ _ _).hom ≫ φ.f ◁ (ψ.m 1).hom ≫ (α_ _ _ _).inv ≫
      (φ.m 1).hom ▷ (actObj ρ.toPseudofunctor 1).map ψ.f ≫ (α_ _ _ _).hom ≫
      x.θOne.hom ▷
        ((actObj ρ.toPseudofunctor 1).map φ.f ≫ (actObj ρ.toPseudofunctor 1).map ψ.f) ≫
      ρ.unitor.app x.obj ◁ ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).inv ≫
      ρ.unitor.app x.obj ◁ ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).hom) ?_ ?_
  · erw [whiskerLeft_inv_hom, Category.comp_id]; bicategory
  refine Eq.trans (b := (α_ _ _ _).hom ≫ φ.f ◁ (ψ.m 1).hom ≫ (α_ _ _ _).inv ≫
      (φ.m 1).hom ▷ (actObj ρ.toPseudofunctor 1).map ψ.f ≫ (α_ _ _ _).hom ≫
      (x.θ 1 ◁ ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).inv ≫
        x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map (φ.f ≫ ψ.f)) ≫
      ρ.unitor.app x.obj ◁ ((actObj ρ.toPseudofunctor 1).mapComp φ.f ψ.f).hom) ?_ ?_
  · erw [ex]; bicategory
  bicategory

/-- The modification condition (3.25) for `Hom.compM`. Used for `Hom.comp`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.compM_path {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z)
    {g h : G} (γ : Path g h) :
    𝟙 ((φ.f ≫ ψ.f) ≫ z.θ h) ⊗≫ (φ.f ≫ ψ.f) ◁ (z.θPath γ).hom ⊗≫
      (Hom.compM φ ψ g).hom ▷ (actPath ρ.toPseudofunctor γ).app z.obj ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map (φ.f ≫ ψ.f) ≫
        (actPath ρ.toPseudofunctor γ).app z.obj) =
    (Hom.compM φ ψ h).hom ⊗≫ (x.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map (φ.f ≫ ψ.f) ⊗≫
      x.θ g ◁ ((actPath ρ.toPseudofunctor γ).naturality (φ.f ≫ ψ.f)).inv ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map (φ.f ≫ ψ.f) ≫
        (actPath ρ.toPseudofunctor γ).app z.obj) := by
  calc _ = 𝟙 _ ⊗≫ φ.f ◁ (𝟙 (ψ.f ≫ z.θ h) ⊗≫ ψ.f ◁ (z.θPath γ).hom ⊗≫
          (ψ.m g).hom ▷ (actPath ρ.toPseudofunctor γ).app z.obj ⊗≫
          𝟙 (y.θ g ≫ (actObj ρ.toPseudofunctor g).map ψ.f ≫
            (actPath ρ.toPseudofunctor γ).app z.obj)) ⊗≫
        (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by
        simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ ((ψ.m h).hom ⊗≫
          (y.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map ψ.f ⊗≫
          y.θ g ◁ ((actPath ρ.toPseudofunctor γ).naturality ψ.f).inv ⊗≫
          𝟙 (y.θ g ≫ (actObj ρ.toPseudofunctor g).map ψ.f ≫
            (actPath ρ.toPseudofunctor γ).app z.obj)) ⊗≫
        (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by rw [ψ.m_path]
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m h).hom ⊗≫
        φ.f ◁ ((y.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map ψ.f) ⊗≫
        ((φ.f ≫ y.θ g) ◁ ((actPath ρ.toPseudofunctor γ).naturality ψ.f).inv ≫
          (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫
            (actPath ρ.toPseudofunctor γ).app z.obj)) ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m h).hom ⊗≫
        (𝟙 (φ.f ≫ y.θ h) ⊗≫ φ.f ◁ (y.θPath γ).hom ⊗≫
          (φ.m g).hom ▷ (actPath ρ.toPseudofunctor γ).app y.obj ⊗≫
          𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f ≫
            (actPath ρ.toPseudofunctor γ).app y.obj)) ▷ (actObj ρ.toPseudofunctor h).map ψ.f ⊗≫
        (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁
          ((actPath ρ.toPseudofunctor γ).naturality ψ.f).inv ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m h).hom ⊗≫
        ((φ.m h).hom ⊗≫ (x.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map φ.f ⊗≫
          x.θ g ◁ ((actPath ρ.toPseudofunctor γ).naturality φ.f).inv ⊗≫
          𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f ≫
            (actPath ρ.toPseudofunctor γ).app y.obj)) ▷ (actObj ρ.toPseudofunctor h).map ψ.f ⊗≫
        (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁
          ((actPath ρ.toPseudofunctor γ).naturality ψ.f).inv ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by rw [φ.m_path]
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m h).hom ⊗≫ (φ.m h).hom ▷ (actObj ρ.toPseudofunctor h).map ψ.f ⊗≫
        ((𝟙 x.obj ≫ x.θ h) ◁ ((actObj ρ.toPseudofunctor h).mapComp φ.f ψ.f).inv ≫
          (x.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map (φ.f ≫ ψ.f) ≫
          (x.θ g ≫ (actPath ρ.toPseudofunctor γ).app x.obj) ◁
            ((actObj ρ.toPseudofunctor h).mapComp φ.f ψ.f).hom) ⊗≫
        x.θ g ◁ (((actPath ρ.toPseudofunctor γ).naturality φ.f).inv ▷
          (actObj ρ.toPseudofunctor h).map ψ.f) ⊗≫
        x.θ g ◁ (actObj ρ.toPseudofunctor g).map φ.f ◁
          ((actPath ρ.toPseudofunctor γ).naturality ψ.f).inv ⊗≫
        x.θ g ◁ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷
          (actPath ρ.toPseudofunctor γ).app z.obj) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]; bicategory
    _ = _ := by
        simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.naturality_comp_inv]
        bicategory

set_option backward.isDefEq.respectTransparency false in
/-- The condition (3.23) for `Hom.compM`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.compM_mul {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z) (g h : G) :
    (φ.f ≫ ψ.f) ◁ (z.θMul g h).hom ≫ (Hom.compM φ ψ (g * h)).hom =
    (α_ _ _ _).inv ≫ (Hom.compM φ ψ g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp (φ.f ≫ ψ.f) (z.θ h)).inv ▷ _ ≫
        (actObj ρ.toPseudofunctor g).map₂ (Hom.compM φ ψ h).hom ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality (φ.f ≫ ψ.f)).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (φ.f ≫ ψ.f) := by
  have hA : ∀ {a b c d : C} (F : C ⥤ᵖ C) (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d),
      F.map₂ (α_ f g k).inv = (F.mapComp f (g ≫ k)).hom ≫ F.map f ◁ (F.mapComp g k).hom ≫
        (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ F.map k ≫ (F.mapComp (f ≫ g) k).inv := by
    intro a b c d F f g k
    rw [← cancel_epi (F.map₂ (α_ f g k).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_associator]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
  have star :
      ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷ (actObj ρ.toPseudofunctor g).map (z.θ h)
          ≫ ((actObj ρ.toPseudofunctor g).mapComp (φ.f ≫ ψ.f) (z.θ h)).inv ≫
        (actObj ρ.toPseudofunctor g).map₂ (Hom.compM φ ψ h).hom ≫ ((actObj ρ.toPseudofunctor
            g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map (φ.f ≫ ψ.f))).hom =
      (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp
          ψ.f (z.θ h)).inv ≫
        (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ≫
            (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h)
            ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ≫
        (α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ (actObj
            ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫
        (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
            ρ.toPseudofunctor h).map ψ.f) ≫
        ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map φ.f)).hom ▷
            (actObj ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (α_ _ _ _).hom
            ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (((actObj ρ.toPseudofunctor h).comp (actObj
            ρ.toPseudofunctor g)).mapComp φ.f ψ.f).inv := by
    simp only [Hom.compM, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator, Pseudofunctor.map₂_whisker_left, hA,
      Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, inv_hom_whiskerRight_assoc, Pseudofunctor.comp_mapComp, Iso.trans_inv,
      Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, whiskerLeft_comp]
  have core : 𝟙 ((actObj ρ.toPseudofunctor g).map φ.f ≫ (actObj ρ.toPseudofunctor g).map ψ.f ≫
      (actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫
      (actObj ρ.toPseudofunctor g).map φ.f ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp
          ψ.f (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (ψ.m
          h).hom ▷ (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h)
          ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _
          _).hom ≫ (actObj ρ.toPseudofunctor g).map (y.θ h) ◁ ((ρ.tensorator g h).naturality
          ψ.f).hom ≫ (α_ _ _ _).inv) ⊗≫ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f
          (y.θ h)).inv ▷ (ρ.tensorator g h).app y.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m
          h).hom ▷ (ρ.tensorator g h).app y.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h)
          ((actObj ρ.toPseudofunctor h).map φ.f)).hom ▷ (ρ.tensorator g h).app y.obj ≫ (α_ _ _
          _).hom ≫ (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality
          φ.f).hom ≫ (α_ _ _ _).inv) ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫
      ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ (ρ.tensorator g h).app x.obj) ◁ ((actObj
          ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv =
    𝟙 _ ⊗≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷ ((actObj ρ.toPseudofunctor g).map
        (z.θ h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor
        g).mapComp (φ.f ≫ ψ.f) (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ≫ (actObj
        ρ.toPseudofunctor g).map₂ (Hom.compM φ ψ h).hom ▷ (ρ.tensorator g h).app z.obj ≫ ((actObj
        ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map (φ.f ≫ ψ.f))).hom ▷
        (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map (x.θ h) ◁
        ((ρ.tensorator g h).naturality (φ.f ≫ ψ.f)).hom ≫ (α_ _ _ _).inv) := by
    have cE : ∀ {a b c d : C} (X : a ⟶ b) {p q : b ⟶ c} (e : p ≅ q) (Y : c ⟶ d),
        (X ◁ e.inv) ▷ Y ≫ (α_ X p Y).hom ≫ X ◁ (e.hom ▷ Y) = (α_ X q Y).hom := by
      intros
      simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_whiskerRight, Category.comp_id]
    refine Eq.symm ?_
    calc _ = 𝟙 _ ⊗≫ (((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷ (actObj ρ.toPseudofunctor
        g).map (z.θ h) ≫ ((actObj ρ.toPseudofunctor g).mapComp (φ.f ≫ ψ.f) (z.θ h)).inv ≫ (actObj
        ρ.toPseudofunctor g).map₂ (Hom.compM φ ψ h).hom ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ
        h) ((actObj ρ.toPseudofunctor h).map (φ.f ≫ ψ.f))).hom) ▷ (ρ.tensorator g h).app z.obj ≫ (α_
        _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality (φ.f ≫ ψ.f)).hom
              ≫ (α_ _ _ _).inv := by bicategory
      _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor
          g).mapComp ψ.f (z.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj
          ρ.toPseudofunctor g).map₂ (ψ.m h).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj
          ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ≫ (α_ _ _
          _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ (actObj
          ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (actObj
          ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
          ρ.toPseudofunctor h).map φ.f)).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map (x.θ h)
          ◁ (((actObj ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).mapComp φ.f ψ.f).inv)
          ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality (φ.f ≫ ψ.f)).hom
              ≫ (α_ _ _ _).inv := by rw [star]; rfl
      _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor
          g).mapComp ψ.f (z.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj
          ρ.toPseudofunctor g).map₂ (ψ.m h).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj
          ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ≫ (α_ _ _
          _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ (actObj
          ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (actObj
          ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
          ρ.toPseudofunctor h).map φ.f)).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ (α_ _ _ _).hom) ▷ (ρ.tensorator g h).app z.obj ≫
          (((actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (((actObj ρ.toPseudofunctor h).comp (actObj
              ρ.toPseudofunctor g)).mapComp φ.f ψ.f).inv) ▷ (ρ.tensorator g h).app z.obj ≫
            (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((((actObj ρ.toPseudofunctor
                h).comp (actObj ρ.toPseudofunctor g)).mapComp φ.f ψ.f).hom ▷ (ρ.tensorator g h).app
                z.obj)) ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((actObj ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).map
              φ.f ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).inv ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor
              (g * h)).map ψ.f ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (ρ.tensorator g h).app x.obj ◁ ((actObj
              ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv ≫ (α_ _ _ _).inv := by
          rw [Pseudofunctor.StrongTrans.naturality_comp_hom]; bicategory
      _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor
          g).mapComp ψ.f (z.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj
          ρ.toPseudofunctor g).map₂ (ψ.m h).hom ≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj
          ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ≫ (α_ _ _
          _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ (actObj
          ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (actObj
          ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
          ρ.toPseudofunctor h).map φ.f)).hom ▷ (actObj ρ.toPseudofunctor g).map ((actObj
          ρ.toPseudofunctor h).map ψ.f) ≫ (α_ _ _ _).hom) ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _
          _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((actObj ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).map
              φ.f ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).inv ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor
              (g * h)).map ψ.f ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (ρ.tensorator g h).app x.obj ◁ ((actObj
              ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv ≫ (α_ _ _ _).inv := by rw [cE]; rfl
      _ = 𝟙 _ ⊗≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp ψ.f
          (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ⊗≫
        (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
            (ρ.tensorator g h).app z.obj ⊗≫
        (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h)
            ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ⊗≫
        ((((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map₂
            (φ.m h).hom ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor
            h).map φ.f)).hom ≫ 𝟙 ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ ((actObj
            ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).map φ.f)) ▷ ((actObj
            ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (ρ.tensorator g h).app
            z.obj) ≫ ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ ((actObj ρ.toPseudofunctor h).comp
            (actObj ρ.toPseudofunctor g)).map φ.f) ◁ ((ρ.tensorator g h).naturality ψ.f).hom) ≫ (α_
            _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).inv ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor
              (g * h)).map ψ.f ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (ρ.tensorator g h).app x.obj ◁ ((actObj
              ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv ≫ (α_ _ _ _).inv := by bicategory
      _ = 𝟙 _ ⊗≫ (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp ψ.f
          (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ⊗≫
        (actObj ρ.toPseudofunctor g).map φ.f ◁ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
            (ρ.tensorator g h).app z.obj ⊗≫
        (actObj ρ.toPseudofunctor g).map φ.f ◁ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h)
            ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ⊗≫
        (𝟙 (((actObj ρ.toPseudofunctor g).map φ.f ≫ (actObj ρ.toPseudofunctor g).map (y.θ h)) ≫
            (actObj ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫ (ρ.tensorator
            g h).app z.obj) ≫ ((actObj ρ.toPseudofunctor g).map φ.f ≫ (actObj ρ.toPseudofunctor
            g).map (y.θ h)) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫ (((actObj ρ.toPseudofunctor
            g).mapComp φ.f (y.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ≫ ((actObj
            ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map φ.f)).hom ≫ 𝟙
            ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ ((actObj ρ.toPseudofunctor h).comp (actObj
            ρ.toPseudofunctor g)).map φ.f)) ▷ ((ρ.tensorator g h).app y.obj ≫ (actObj
            ρ.toPseudofunctor (g * h)).map ψ.f)) ≫ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).inv ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ▷ (actObj ρ.toPseudofunctor
              (g * h)).map ψ.f ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (α_ _ _ _).hom ≫
          (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ (ρ.tensorator g h).app x.obj ◁ ((actObj
              ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv ≫ (α_ _ _ _).inv := by
          rw [show (((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ≫ (actObj
              ρ.toPseudofunctor g).map₂ (φ.m h).hom ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h)
              ((actObj ρ.toPseudofunctor h).map φ.f)).hom ≫ 𝟙 ((actObj ρ.toPseudofunctor g).map (x.θ
              h) ≫ ((actObj ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).map φ.f)) ▷
              ((actObj ρ.toPseudofunctor g).map ((actObj ρ.toPseudofunctor h).map ψ.f) ≫
              (ρ.tensorator g h).app z.obj) ≫ ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ ((actObj
              ρ.toPseudofunctor h).comp (actObj ρ.toPseudofunctor g)).map φ.f) ◁ ((ρ.tensorator g
              h).naturality ψ.f).hom = 𝟙 (((actObj ρ.toPseudofunctor g).map φ.f ≫ (actObj
              ρ.toPseudofunctor g).map (y.θ h)) ≫ (actObj ρ.toPseudofunctor g).map ((actObj
              ρ.toPseudofunctor h).map ψ.f) ≫ (ρ.tensorator g h).app z.obj) ≫ ((actObj
              ρ.toPseudofunctor g).map φ.f ≫ (actObj ρ.toPseudofunctor g).map (y.θ h)) ◁
              ((ρ.tensorator g h).naturality ψ.f).hom ≫ (((actObj ρ.toPseudofunctor g).mapComp φ.f
              (y.θ h)).inv ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ≫ ((actObj
              ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map φ.f)).hom ≫ 𝟙
              ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ ((actObj ρ.toPseudofunctor h).comp (actObj
              ρ.toPseudofunctor g)).map φ.f)) ▷ ((ρ.tensorator g h).app y.obj ≫ (actObj
              ρ.toPseudofunctor (g * h)).map ψ.f) from
            (whisker_exchange _ _).symm.trans (Category.id_comp _).symm]
      _ = _ := by bicategory
  calc _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.f ◁ (z.θMul g h).hom ≫ (ψ.m (g * h)).hom) ⊗≫
        (φ.m (g * h)).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫ x.θ (g * h) ◁ ((actObj
            ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv := by
        simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ ((α_ _ _ _).inv ≫ (ψ.m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          y.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp ψ.f (z.θ h)).inv ▷
              (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
              (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj
              ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫
              (actObj ρ.toPseudofunctor g).map (y.θ h) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫
              (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (y.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g *
              h)).map ψ.f) ⊗≫
        (φ.m (g * h)).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫ x.θ (g * h) ◁ ((actObj
            ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv := by
        rw [ψ.m_mul g h]
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        (φ.f ≫ y.θ g) ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp ψ.f (z.θ h)).inv ▷
            (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
            (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj
            ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫
            (actObj ρ.toPseudofunctor g).map (y.θ h) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫ (α_
            _ _ _).inv) ⊗≫
        (φ.f ◁ (y.θMul g h).hom ≫ (φ.m (g * h)).hom) ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫
        x.θ (g * h) ◁ ((actObj ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv := by bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        (φ.f ≫ y.θ g) ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp ψ.f (z.θ h)).inv ▷
            (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
            (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj
            ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫
            (actObj ρ.toPseudofunctor g).map (y.θ h) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫ (α_
            _ _ _).inv) ⊗≫
        ((α_ _ _ _).inv ≫ (φ.m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          x.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷
              (ρ.tensorator g h).app y.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷
              (ρ.tensorator g h).app y.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
              ρ.toPseudofunctor h).map φ.f)).hom ▷ (ρ.tensorator g h).app y.obj ≫ (α_ _ _ _).hom ≫
              (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫
              (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g *
              h)).map φ.f) ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫
        x.θ (g * h) ◁ ((actObj ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv := by
        rw [φ.m_mul g h]
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        ((φ.f ≫ y.θ g) ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp ψ.f (z.θ h)).inv ▷
            (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷
            (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj
            ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫
            (actObj ρ.toPseudofunctor g).map (y.θ h) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫ (α_
            _ _ _).inv) ≫
          (φ.m g).hom ▷ (((actObj ρ.toPseudofunctor g).map (y.θ h) ≫ (ρ.tensorator g h).app y.obj) ≫
              (actObj ρ.toPseudofunctor (g * h)).map ψ.f)) ⊗≫
        x.θ g ◁ (((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷
            (ρ.tensorator g h).app y.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷
            (ρ.tensorator g h).app y.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
            ρ.toPseudofunctor h).map φ.f)).hom ▷ (ρ.tensorator g h).app y.obj ≫ (α_ _ _ _).hom ≫
            (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫ (α_
            _ _ _).inv) ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f) ⊗≫
        ((x.θMul g h).hom ▷ ((actObj ρ.toPseudofunctor (g * h)).map φ.f ≫ (actObj ρ.toPseudofunctor
            (g * h)).map ψ.f) ≫
          x.θ (g * h) ◁ ((actObj ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv) := by bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        ((φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫ (actObj ρ.toPseudofunctor g).map (z.θ
            h) ≫ (ρ.tensorator g h).app z.obj) ≫
          (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁ ((α_ _ _ _).inv ≫ ((actObj
              ρ.toPseudofunctor g).mapComp ψ.f (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ≫ (actObj
              ρ.toPseudofunctor g).map₂ (ψ.m h).hom ▷ (ρ.tensorator g h).app z.obj ≫ ((actObj
              ρ.toPseudofunctor g).mapComp (y.θ h) ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ▷
              (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map (y.θ
              h) ◁ ((ρ.tensorator g h).naturality ψ.f).hom ≫ (α_ _ _ _).inv)) ⊗≫
        x.θ g ◁ (((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷
            (ρ.tensorator g h).app y.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷
            (ρ.tensorator g h).app y.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj
            ρ.toPseudofunctor h).map φ.f)).hom ▷ (ρ.tensorator g h).app y.obj ≫ (α_ _ _ _).hom ≫
            (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫ (α_
            _ _ _).inv) ▷ (actObj ρ.toPseudofunctor (g * h)).map ψ.f) ⊗≫
        ((x.θ g ≫ (actObj ρ.toPseudofunctor g).map (x.θ h) ≫ (ρ.tensorator g h).app x.obj) ◁
            ((actObj ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv ≫
          (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (φ.f ≫ ψ.f)) := by
        rw [whisker_exchange (φ.m g).hom, whisker_exchange (x.θMul g h).hom]
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫ (actObj ρ.toPseudofunctor g).map (z.θ
            h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫
        x.θ g ◁ (𝟙 ((actObj ρ.toPseudofunctor g).map φ.f ≫ (actObj ρ.toPseudofunctor g).map ψ.f ≫
            (actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫
          (actObj ρ.toPseudofunctor g).map φ.f ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor
              g).mapComp ψ.f (z.θ h)).inv ▷ (ρ.tensorator g h).app z.obj ≫ (actObj ρ.toPseudofunctor
              g).map₂ (ψ.m h).hom ▷ (ρ.tensorator g h).app z.obj ≫ ((actObj ρ.toPseudofunctor
              g).mapComp (y.θ h) ((actObj ρ.toPseudofunctor h).map ψ.f)).hom ▷ (ρ.tensorator g
              h).app z.obj ≫ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor g).map (y.θ h) ◁
              ((ρ.tensorator g h).naturality ψ.f).hom ≫ (α_ _ _ _).inv) ⊗≫ ((α_ _ _ _).inv ≫
              ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ (ρ.tensorator g h).app y.obj
              ≫ (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ (ρ.tensorator g h).app y.obj ≫
              ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map
              φ.f)).hom ▷ (ρ.tensorator g h).app y.obj ≫ (α_ _ _ _).hom ≫ (actObj ρ.toPseudofunctor
              g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫ (α_ _ _ _).inv) ▷ (actObj
              ρ.toPseudofunctor (g * h)).map ψ.f ⊗≫
          ((actObj ρ.toPseudofunctor g).map (x.θ h) ≫ (ρ.tensorator g h).app x.obj) ◁ ((actObj
              ρ.toPseudofunctor (g * h)).mapComp φ.f ψ.f).inv) ⊗≫
        (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (φ.f ≫ ψ.f) := by bicategory
    _ = 𝟙 _ ⊗≫ φ.f ◁ (ψ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g
        h).app z.obj) ⊗≫
        (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫ (actObj ρ.toPseudofunctor g).map (z.θ
            h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫
        x.θ g ◁ (𝟙 _ ⊗≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ.f).inv ▷ ((actObj
            ρ.toPseudofunctor g).map (z.θ h) ≫ (ρ.tensorator g h).app z.obj) ⊗≫ ((α_ _ _ _).inv ≫
            ((actObj ρ.toPseudofunctor g).mapComp (φ.f ≫ ψ.f) (z.θ h)).inv ▷ (ρ.tensorator g h).app
            z.obj ≫ (actObj ρ.toPseudofunctor g).map₂ (Hom.compM φ ψ h).hom ▷ (ρ.tensorator g h).app
            z.obj ≫ ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) ((actObj ρ.toPseudofunctor h).map
            (φ.f ≫ ψ.f))).hom ▷ (ρ.tensorator g h).app z.obj ≫ (α_ _ _ _).hom ≫ (actObj
            ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality (φ.f ≫ ψ.f)).hom ≫ (α_
            _ _ _).inv)) ⊗≫
        (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map (φ.f ≫ ψ.f) := by rw [core]
    _ = _ := by
        simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- Composition of 1-morphisms of `C^G`: `(f, m) ≫ (f', m') = (f ≫ f', m'')`, with `m''_g` given
by `Hom.compM`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
def Hom.comp {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z) : Hom x z where
  f := φ.f ≫ ψ.f
  m := Hom.compM φ ψ
  m_path γ := by
    refine Eq.trans ?_ ((Aux.compM_path φ ψ γ).trans ?_) <;> bicategory
  m_one := Aux.compM_one φ ψ
  m_mul g h := Aux.compM_mul φ ψ g h

/-- The condition (3.26) for the left whiskering `f ◁ β` of a 2-morphism of homotopy fixed
points. Internal glue for the bicategory `C^G`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.whiskerLeft_comm {x y z : HomotopyFixedPoint ρ} (φ : Hom x y) {ψ ψ' : Hom y z}
    (β : Hom₂ ψ ψ') (g : G) :
    (φ.f ◁ β.α) ▷ z.θ g ≫ (Hom.compM φ ψ' g).hom =
      (Hom.compM φ ψ g).hom ≫ x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (φ.f ◁ β.α) := by
  calc (φ.f ◁ β.α) ▷ z.θ g ≫ (Hom.compM φ ψ' g).hom
        = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫ φ.f ◁ (β.α ▷ z.θ g ≫ (ψ'.m g).hom) ⊗≫
        (φ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map ψ'.f ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ'.f).inv := by
          simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫ φ.f ◁ (ψ.m g).hom ⊗≫
        ((φ.f ≫ y.θ g) ◁ (actObj ρ.toPseudofunctor g).map₂ β.α ≫
        (φ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map ψ'.f) ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ'.f).inv := by
          rw [β.comm]; bicategory
    _ = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫ φ.f ◁ (ψ.m g).hom ⊗≫
        ((φ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map ψ.f ≫
        (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁ (actObj ρ.toPseudofunctor g).map₂ β.α) ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ.f ψ'.f).inv := by
          rw [whisker_exchange]
    _ = _ := by
          simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, Pseudofunctor.map₂_whisker_left, whiskerLeft_comp,
            Category.assoc, whiskerLeft_inv_hom_assoc]
          bicategory

/-- The condition (3.26) for the right whiskering `β ▷ f'` of a 2-morphism of homotopy fixed
points. Auxiliary for the bicategory `C^G`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.whiskerRight_comm {x y z : HomotopyFixedPoint ρ} {φ φ' : Hom x y}
    (β : Hom₂ φ φ') (ψ : Hom y z) (g : G) :
    (β.α ▷ ψ.f) ▷ z.θ g ≫ (Hom.compM φ' ψ g).hom =
      (Hom.compM φ ψ g).hom ≫ x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (β.α ▷ ψ.f) := by
  calc (β.α ▷ ψ.f) ▷ z.θ g ≫ (Hom.compM φ' ψ g).hom
        = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫ (β.α ▷ (ψ.f ≫ z.θ g) ≫ φ'.f ◁ (ψ.m g).hom) ⊗≫
        (φ'.m g).hom ▷ (actObj ρ.toPseudofunctor g).map ψ.f ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ'.f ψ.f).inv := by
          simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫
        (φ.f ◁ (ψ.m g).hom ≫ β.α ▷ (y.θ g ≫ (actObj ρ.toPseudofunctor g).map ψ.f)) ⊗≫
        (φ'.m g).hom ▷ (actObj ρ.toPseudofunctor g).map ψ.f ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ'.f ψ.f).inv := by
          rw [whisker_exchange]
    _ = 𝟙 ((φ.f ≫ ψ.f) ≫ z.θ g) ⊗≫ φ.f ◁ (ψ.m g).hom ⊗≫
        (β.α ▷ y.θ g ≫ (φ'.m g).hom) ▷ (actObj ρ.toPseudofunctor g).map ψ.f ⊗≫
        x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ'.f ψ.f).inv := by
          bicategory
    _ = _ := by
          rw [β.comm]
          simp only [Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, Pseudofunctor.map₂_whisker_right, whiskerLeft_comp,
            Category.assoc, whiskerLeft_inv_hom_assoc]
          bicategory

/-- The condition (3.26) for the associator of `C` on a triple of 1-morphisms of homotopy fixed
points. Internal glue for the bicategory `C^G`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.associator_comm {x y z w : HomotopyFixedPoint ρ} (φ : Hom x y) (ψ : Hom y z)
    (χ : Hom z w) (g : G) :
    (α_ φ.f ψ.f χ.f).hom ▷ w.θ g ≫ (Hom.compM φ (Hom.comp ψ χ) g).hom =
      (Hom.compM (Hom.comp φ ψ) χ g).hom ≫
        x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (α_ φ.f ψ.f χ.f).hom := by
  calc _
        = 𝟙 (((φ.f ≫ ψ.f) ≫ χ.f) ≫ w.θ g) ⊗≫ φ.f ◁ ψ.f ◁ (χ.m g).hom ⊗≫
          φ.f ◁ (ψ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map χ.f ⊗≫
          ((φ.f ≫ y.θ g) ◁ ((actObj ρ.toPseudofunctor g).mapComp ψ.f χ.f).inv ≫
            (φ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map (ψ.f ≫ χ.f)) ⊗≫
          x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ.f (ψ.f ≫ χ.f)).inv := by
          simp only [Hom.comp, Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (((φ.f ≫ ψ.f) ≫ χ.f) ≫ w.θ g) ⊗≫ φ.f ◁ ψ.f ◁ (χ.m g).hom ⊗≫
          φ.f ◁ (ψ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map χ.f ⊗≫
          ((φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫
              (actObj ρ.toPseudofunctor g).map χ.f) ≫
            (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁
              ((actObj ρ.toPseudofunctor g).mapComp ψ.f χ.f).inv) ⊗≫
          x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapComp φ.f (ψ.f ≫ χ.f)).inv := by
          rw [whisker_exchange]
    _ = 𝟙 (((φ.f ≫ ψ.f) ≫ χ.f) ≫ w.θ g) ⊗≫ φ.f ◁ ψ.f ◁ (χ.m g).hom ⊗≫
          φ.f ◁ (ψ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map χ.f ⊗≫
          (φ.m g).hom ▷ ((actObj ρ.toPseudofunctor g).map ψ.f ≫
              (actObj ρ.toPseudofunctor g).map χ.f) ⊗≫
          x.θ g ◁ ((actObj ρ.toPseudofunctor g).map φ.f ◁
              ((actObj ρ.toPseudofunctor g).mapComp ψ.f χ.f).inv ≫
            ((actObj ρ.toPseudofunctor g).mapComp φ.f (ψ.f ≫ χ.f)).inv) := by
          bicategory
    _ = _ := by
          rw [Pseudofunctor.mapComp_assoc_right_inv]
          simp only [Hom.comp, Hom.compM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          bicategory

/-- The condition (3.26) for the left unitor of `C` on a 1-morphism of homotopy fixed points.
Internal glue for the bicategory `C^G`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
private theorem Aux.leftUnitor_comm {x y : HomotopyFixedPoint ρ} (φ : Hom x y) (g : G) :
    (λ_ φ.f).hom ▷ y.θ g ≫ (φ.m g).hom =
      (Hom.compM (Hom.id x) φ g).hom ≫
        x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (λ_ φ.f).hom := by
  simp only [Hom.compM, Hom.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Pseudofunctor.map₂_left_unitor]
  simp only [whiskerLeft_comp, comp_whiskerRight, whisker_assoc, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_whiskerRight_assoc]
  bicategory

/-- The condition (3.26) for the right unitor of `C` on a 1-morphism of homotopy fixed points.
Internal glue for the bicategory `C^G`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
theorem Aux.rightUnitor_comm {x y : HomotopyFixedPoint ρ} (φ : Hom x y) (g : G) :
    (ρ_ φ.f).hom ▷ y.θ g ≫ (φ.m g).hom =
      (Hom.compM φ (Hom.id y) g).hom ≫
        x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ (ρ_ φ.f).hom := by
  symm
  calc _ = 𝟙 ((φ.f ≫ 𝟙 y.obj) ≫ y.θ g) ⊗≫
          ((φ.f ≫ y.θ g) ◁ ((actObj ρ.toPseudofunctor g).mapId y.obj).inv ≫
            (φ.m g).hom ▷ (actObj ρ.toPseudofunctor g).map (𝟙 y.obj)) ⊗≫
          x.θ g ◁ (actObj ρ.toPseudofunctor g).map φ.f ◁
            ((actObj ρ.toPseudofunctor g).mapId y.obj).hom ⊗≫
          𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) := by
          simp only [Hom.compM, Hom.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, Pseudofunctor.map₂_right_unitor, whiskerLeft_comp,
            Category.assoc, whiskerLeft_inv_hom_assoc]
          bicategory
    _ = 𝟙 ((φ.f ≫ 𝟙 y.obj) ≫ y.θ g) ⊗≫
          ((φ.m g).hom ▷ 𝟙 _ ≫ (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁
            ((actObj ρ.toPseudofunctor g).mapId y.obj).inv) ⊗≫
          x.θ g ◁ (actObj ρ.toPseudofunctor g).map φ.f ◁
            ((actObj ρ.toPseudofunctor g).mapId y.obj).hom ⊗≫
          𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) := by
          rw [whisker_exchange]
    _ = 𝟙 ((φ.f ≫ 𝟙 y.obj) ≫ y.θ g) ⊗≫ (φ.m g).hom ⊗≫
          (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) ◁
            (((actObj ρ.toPseudofunctor g).mapId y.obj).inv ≫
              ((actObj ρ.toPseudofunctor g).mapId y.obj).hom) ⊗≫
          𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map φ.f) := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id, whiskerLeft_id]
          bicategory

/-- An invertible 2-morphism of homotopy fixed points from an invertible 2-cell `e` of `C`
satisfying (3.26); the inverse satisfies (3.26) automatically.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
def Hom₂.isoMk {x y : HomotopyFixedPoint ρ} {φ ψ : x ⟶ y} (e : φ.f ≅ ψ.f)
    (comm : ∀ g, e.hom ▷ y.θ g ≫ (ψ.m g).hom =
      (φ.m g).hom ≫ x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ e.hom) : φ ≅ ψ where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun g => by
    rw [← cancel_epi (e.hom ▷ y.θ g)]
    simp only [hom_inv_whiskerRight_assoc, reassoc_of% comm, ← whiskerLeft_comp,
      ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, whiskerLeft_id,
      Category.comp_id]⟩
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- The bicategory `C^G` of homotopy fixed points: identities `Hom.id`, composition `Hom.comp`,
whiskering, associator and unitors those of `C` on the underlying 1- and 2-cells.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.9.
Catalogue: qt-def-bicategory-of-homotopy-fixed-points-of-a-group-action-on-a-b. -/
instance bicategory : Bicategory (HomotopyFixedPoint ρ) where
  toQuiver := inferInstance
  id := Hom.id
  comp := Hom.comp
  homCategory := homCategory
  whiskerLeft φ _ _ β := ⟨φ.f ◁ β.α, Aux.whiskerLeft_comm φ β⟩
  whiskerRight β ψ := ⟨β.α ▷ ψ.f, Aux.whiskerRight_comm β ψ⟩
  associator φ ψ χ := Hom₂.isoMk (α_ φ.f ψ.f χ.f) (Aux.associator_comm φ ψ χ)
  leftUnitor φ := Hom₂.isoMk (λ_ φ.f) (Aux.leftUnitor_comm φ)
  rightUnitor φ := Hom₂.isoMk (ρ_ φ.f) (Aux.rightUnitor_comm φ)
  whiskerLeft_id := by intros; apply Hom₂.ext; apply Bicategory.whiskerLeft_id
  whiskerLeft_comp := by intros; apply Hom₂.ext; apply Bicategory.whiskerLeft_comp
  id_whiskerLeft := by intros; apply Hom₂.ext; apply Bicategory.id_whiskerLeft
  comp_whiskerLeft := by intros; apply Hom₂.ext; apply Bicategory.comp_whiskerLeft
  id_whiskerRight := by intros; apply Hom₂.ext; apply Bicategory.id_whiskerRight
  comp_whiskerRight := by intros; apply Hom₂.ext; apply Bicategory.comp_whiskerRight
  whiskerRight_id := by intros; apply Hom₂.ext; apply Bicategory.whiskerRight_id
  whiskerRight_comp := by intros; apply Hom₂.ext; apply Bicategory.whiskerRight_comp
  whisker_assoc := by intros; apply Hom₂.ext; apply Bicategory.whisker_assoc
  whisker_exchange := by intros; apply Hom₂.ext; apply Bicategory.whisker_exchange
  pentagon := by intros; apply Hom₂.ext; apply Bicategory.pentagon
  triangle := by intros; apply Hom₂.ext; apply Bicategory.triangle

end HomotopyFixedPoint

end GroupAction

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {G : Type u₁} [Group G]

/-- The constant pseudofunctor `Δ : BG → Cat` at the terminal category.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.3.
Catalogue: qt-def-equivariantization-homotopy-fixed-point-category. -/
def constTerminal : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u} :=
  ((Functor.const (SingleObj G)).obj (Cat.of (ShrinkHoms PUnit.{u + 1}))).toPseudofunctor'

/-- The category `C^G` of homotopy fixed points of an action `ρ : BG → Cat` of a discrete group:
the pseudo-limit of `ρ`, i.e. pseudo-natural transformations `Δ ⟶ ρ` and modifications.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.3.
See more: Teleman, Five lectures on topological field theory, §4.10, unnumbered.
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered.
Catalogue: qt-def-equivariantization-homotopy-fixed-point-category. -/
def Equivariantization (ρ : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u}) : Type _ :=
  constTerminal ⟶ ρ

/-- Morphisms of `C^G` are modifications.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.3.
Catalogue: qt-def-equivariantization-homotopy-fixed-point-category. -/
instance (ρ : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u}) : Category (Equivariantization ρ) := by
  unfold Equivariantization; infer_instance

end CategoryTheory.Pseudofunctor

end
