import Canon.CategoryTheory.Bicategory.Pointed
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.PointedPseudofunctor

/-- The basepoint of the pointed bicategory `X`. -/
local notation "p[" X "]" => (_root_.CategoryTheory.Bicategory.Pointed.pt : X)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Pointed A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Pointed B] {F G H : PointedPseudofunctor A B}

/-- The identity transformation of a pointed homomorphism is pointed, its component at p_A being
the identity 1-morphism. -/
theorem id_app_pt (F : PointedPseudofunctor A B) :
    (PointedTrans.id F).app p[A] = 𝟙 (F.obj p[A]) := rfl

/-- Off the basepoint the pointed composite is the ordinary composite: (θ∘σ)′_a = θ_a∘σ_a. -/
theorem pointedComp_app_of_ne (σ : PointedTrans F G) (θ : PointedTrans G H) {a : A}
    (h : a ≠ p[A]) : (σ.pointedComp θ).app a = σ.app a ≫ θ.app a := dif_neg h

/-- Off the basepoint the components of the pointed composite are the composites. -/
theorem pointedCompApp_of_ne (σ : PointedTrans F G) (θ : PointedTrans G H) {a : A}
    (h : a ≠ p[A]) : σ.pointedCompApp θ a = σ.app a ≫ θ.app a := dif_neg h

/-- Off the basepoint the correcting isomorphism θ_a∘σ_a ≅ (θ∘σ)′_a is an identity. -/
theorem pointedCompIso_hom_of_ne (σ : PointedTrans F G) (θ : PointedTrans G H) {a : A}
    (h : a ≠ p[A]) :
    (σ.pointedCompIso θ a).hom = eqToHom (pointedCompApp_of_ne σ θ h).symm := by
  simp only [PointedTrans.pointedCompIso, h, ↓reduceDIte, eqToIso.hom]

/-- Off the basepoint the inverse of the correcting isomorphism is an identity. -/
theorem pointedCompIso_inv_of_ne (σ : PointedTrans F G) (θ : PointedTrans G H) {a : A}
    (h : a ≠ p[A]) : (σ.pointedCompIso θ a).inv = eqToHom (pointedCompApp_of_ne σ θ h) := by
  simp only [PointedTrans.pointedCompIso, h, ↓reduceDIte, eqToIso.inv]

/-- Off the basepoint the structure 2-cells of (θ∘σ)′ are those of θ∘σ. -/
theorem pointedComp_naturality_of_ne (σ : PointedTrans F G) (θ : PointedTrans G H) {a b : A}
    (f : a ⟶ b) (ha : a ≠ p[A]) (hb : b ≠ p[A]) :
    ((σ.pointedComp θ).naturality f).hom =
      eqToHom (by rw [pointedComp_app_of_ne σ θ hb]; rfl) ≫
        ((σ.toStrongTrans.vcomp θ.toStrongTrans).naturality f).hom ≫
          eqToHom (by rw [pointedComp_app_of_ne σ θ ha]; rfl) := by
  show F.map f ◁ (σ.pointedCompIso θ b).inv ≫
      ((σ.toStrongTrans.vcomp θ.toStrongTrans).naturality f).hom ≫
        (σ.pointedCompIso θ a).hom ▷ H.map f = _
  rw [pointedCompIso_inv_of_ne σ θ hb, pointedCompIso_hom_of_ne σ θ ha, whiskerLeft_eqToHom,
    eqToHom_whiskerRight]
  rfl

/-- At the basepoint, for transformations of the constant homomorphism (where F(p_A) = p_B holds by
`rfl`), the correcting isomorphism I_{p_B}∘I_{p_B} ≅ I_{p_B} is the left unitor. -/
theorem pointedCompIso_hom_pt_const (σ θ : PointedTrans (const A B) (const A B)) :
    (σ.pointedCompIso θ p[A]).hom =
      eqToHom (by rw [σ.app_pt, θ.app_pt]; rfl) ≫ (λ_ (𝟙 p[B])).hom ≫
        eqToHom (by rw [PointedTrans.pointedCompApp, dif_pos rfl]; rfl) := by
  simp only [PointedTrans.pointedCompIso, ↓reduceDIte, Iso.trans_hom, eqToIso.hom, Iso.symm_hom]
  rw [eqToHomTransIso_refl_refl]
  rfl

/-- The pointed horizontal composite is the horizontal composite conjugated by the correcting
isomorphisms of the two pointed composites. -/
theorem pointedHComp_app {σ σ' : PointedTrans F G} {θ θ' : PointedTrans G H}
    (Γ : PointedModification σ σ') (Δ : PointedModification θ θ') (a : A) :
    (Γ.pointedHComp Δ).app a = (σ.pointedCompIso θ a).inv ≫
      (Γ.app a ▷ θ.app a ≫ σ'.app a ◁ Δ.app a) ≫ (σ'.pointedCompIso θ' a).hom := rfl

/-- Off the basepoint the pointed horizontal composite is the horizontal composite
Γ_a ▷ θ_a ≫ σ'_a ◁ Δ_a. -/
theorem pointedHComp_app_of_ne {σ σ' : PointedTrans F G} {θ θ' : PointedTrans G H}
    (Γ : PointedModification σ σ') (Δ : PointedModification θ θ') {a : A} (h : a ≠ p[A]) :
    (Γ.pointedHComp Δ).app a = eqToHom (pointedComp_app_of_ne σ θ h) ≫
      (Γ.app a ▷ θ.app a ≫ σ'.app a ◁ Δ.app a) ≫ eqToHom (pointedComp_app_of_ne σ' θ' h).symm := by
  rw [pointedHComp_app, pointedCompIso_inv_of_ne σ θ h, pointedCompIso_hom_of_ne σ' θ' h]
  rfl

/-- Pointed modifications with the same components are equal. -/
theorem pointedModification_ext {σ θ : PointedTrans F G} {Γ Δ : PointedModification σ θ}
    (h : ∀ a, Γ.app a = Δ.app a) : Γ = Δ := by
  obtain ⟨Γ, _⟩ := Γ
  obtain ⟨Δ, _⟩ := Δ
  obtain rfl : Γ = Δ := Pseudofunctor.StrongTrans.Modification.ext (funext h)
  rfl

/-- The pointed horizontal composite of identity pointed modifications is the identity. -/
theorem pointedHComp_id_app (σ : PointedTrans F G) (θ : PointedTrans G H) (a : A) :
    ((PointedModification.id σ).pointedHComp (PointedModification.id θ)).app a =
      𝟙 ((σ.pointedComp θ).app a) := by
  rw [pointedHComp_app]
  simp only [PointedModification.id, Pseudofunctor.StrongTrans.Modification.id_app,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- Interchange: (Γ' ∘ Γ) ⋆ (Δ' ∘ Δ) = (Γ' ⋆ Δ') ∘ (Γ ⋆ Δ) for pointed horizontal composition
and vertical composition of pointed modifications. -/
theorem pointedHComp_vcomp {σ σ' σ'' : PointedTrans F G} {θ θ' θ'' : PointedTrans G H}
    (Γ : PointedModification σ σ') (Γ' : PointedModification σ' σ'')
    (Δ : PointedModification θ θ') (Δ' : PointedModification θ' θ'') :
    (Γ.vcomp Γ').pointedHComp (Δ.vcomp Δ') = (Γ.pointedHComp Δ).vcomp (Γ'.pointedHComp Δ') := by
  refine pointedModification_ext fun a => ?_
  show (σ.pointedCompIso θ a).inv ≫ ((Γ.app a ≫ Γ'.app a) ▷ θ.app a ≫
      σ''.app a ◁ (Δ.app a ≫ Δ'.app a)) ≫ (σ''.pointedCompIso θ'' a).hom =
    ((σ.pointedCompIso θ a).inv ≫ (Γ.app a ▷ θ.app a ≫ σ'.app a ◁ Δ.app a) ≫
      (σ'.pointedCompIso θ' a).hom) ≫ (σ'.pointedCompIso θ' a).inv ≫
        (Γ'.app a ▷ θ'.app a ≫ σ''.app a ◁ Δ'.app a) ≫ (σ''.pointedCompIso θ'' a).hom
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc]

/-- In `Bicat∗(A,B)` the composite of 1-morphisms is, off the basepoint, the composite of the
components: composition is the pointed composition. -/
theorem pointedBicat_comp_app_of_ne (S : PointedBicat A B) : letI := S.str;
    ∀ {F G H : PointedPseudofunctor A B} (σ : F ⟶ G) (θ : G ⟶ H) {a : A}, a ≠ p[A] →
      (S.homEquiv F H (σ ≫ θ)).app a = (S.homEquiv F G σ).app a ≫ (S.homEquiv G H θ).app a := by
  intro F G H σ θ a h
  rw [S.homEquiv_comp σ θ]
  exact dif_neg h

/-- In `Bicat∗(A,B)` the identity 1-morphism of F has identity components. -/
theorem pointedBicat_id_app (S : PointedBicat A B) (F : PointedPseudofunctor A B) (a : A) :
    letI := S.str
    (S.homEquiv F F (𝟙 F)).app a = 𝟙 (F.obj a) := by
  rw [S.homEquiv_id]
  rfl

/-- The basepoint of `Bicat∗(A,B)` sends every object to p_B and every 1-morphism to I_{p_B}. -/
theorem pointedBicat_pt_map (S : PointedBicat A B) {a b : A} (f : a ⟶ b) :
    (@Bicategory.Pointed.pt _ S.str S.pointed).map f = 𝟙 p[B] := rfl

end CategoryTheory.PointedPseudofunctor

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Reversing an edge along the identity adjoint equivalence only inserts unitors:
α₁ = ρ_j ≫ α ≫ f ◁ ρ_g. -/
theorem reverseEdge_id {a c d : B} {f : a ⟶ c} {g : c ⟶ d} {j : a ⟶ d}
    (α : j ⟶ f ≫ g ≫ 𝟙 d) :
    (Equivalence.id d).reverseEdge α = (ρ_ j).hom ≫ α ≫ f ◁ (ρ_ g).hom := by
  simp only [Equivalence.reverseEdge, Equivalence.id, Iso.symm_inv]
  bicategory

/-- Reversing an edge is natural in α: (γ ≫ α)₁ = (h• ∘ γ) ≫ α₁. -/
theorem reverseEdge_comp {a b c d : B} (e : d ≌ b) {f : a ⟶ c} {g : c ⟶ d} {j j' : a ⟶ b}
    (γ : j' ⟶ j) (α : j ⟶ f ≫ g ≫ e.hom) :
    e.reverseEdge (γ ≫ α) = γ ▷ e.inv ≫ e.reverseEdge α := by
  simp [Equivalence.reverseEdge]

/-- Reversing an edge is Mathlib's transposition `homEquiv₂.symm` for the adjunction h• ⊣ h,
so it is a bijection (j ⟶ f ≫ g ≫ h) ≃ (j ≫ h• ⟶ f ≫ g). -/
theorem reverseEdge_eq_homEquiv₂_symm {a b c d : B} (e : d ≌ b) {f : a ⟶ c} {g : c ⟶ d}
    {j : a ⟶ b} (α : j ⟶ f ≫ g ≫ e.hom) :
    e.reverseEdge α = e.invAdjunction.homEquiv₂.symm (α ≫ (α_ f g e.hom).inv) := by
  simp only [Equivalence.reverseEdge, Adjunction.homEquiv₂_symm_apply,
    Equivalence.invAdjunction]
  bicategory

/-- Eckmann–Hilton: any two 2-endomorphisms of I_X commute under vertical composition. -/
theorem center_mul_comm (X : B) (η θ : 𝟙 X ⟶ 𝟙 X) : η ≫ θ = θ ≫ η :=
  @mul_comm (center X) _ θ η

/-- The unit of Z(X) is the identity 2-morphism of I_X. -/
theorem center_one (X : B) : (1 : center X) = 𝟙 (𝟙 X) := rfl

/-- Degenerate case: in a locally discrete bicategory the center of every object is trivial. -/
theorem center_locallyDiscrete_subsingleton (C : Type u₁) [Category.{v₁} C]
    (X : LocallyDiscrete C) : Subsingleton (center X) :=
  inferInstanceAs (Subsingleton (𝟙 X ⟶ 𝟙 X))

open MonoidalCategory in
/-- Test, commutative case: in the one-object bicategory of `ModuleCat R` (the monoid R in
Mathlib's Morita bicategory `Bimod.monBicategory`, whose identity 1-morphism is the bimodule R),
the center is R, by φ ↦ φ(1). -/
theorem center_moduleCat (R : Type u) [CommRing R] :
    Nonempty (center (MonoidalSingleObj.star (ModuleCat.{u} R)) ≃* R) :=
  ⟨{ toFun φ := (show 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ _ from φ).hom (1 : R)
     invFun r := show center _ from ModuleCat.ofHom (r • LinearMap.id : R →ₗ[R] R)
     left_inv φ := by
       refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
       change (φ.hom (1 : R)) • (1 : R) = φ.hom (1 : R)
       rw [smul_eq_mul, mul_one]
     right_inv r := by
       change r • (1 : R) = r
       rw [smul_eq_mul, mul_one]
     map_mul' φ ψ := by
       change φ.hom (ψ.hom (1 : R)) = φ.hom (1 : R) * ψ.hom (1 : R)
       have h := map_smul φ.hom (ψ.hom (1 : R)) (1 : R)
       rw [smul_eq_mul, smul_eq_mul, mul_one] at h
       rw [h, mul_comm] }⟩

/-- Mathlib's `Bicategory.Equivalence` is the source's adjoint equivalence (Definition A.26):
1-morphisms `f : a ⟶ b`, `g : b ⟶ a` underlie an adjoint equivalence exactly when there is an
adjunction `(f, g, η, ε)` whose unit η and counit ε are both invertible 2-morphisms.
Catalogue: qt-def-adjoint-equivalence. -/
theorem equivalence_agreement {a b : B} (f : a ⟶ b) (g : b ⟶ a) :
    (∃ e : Equivalence a b, e.hom = f ∧ e.inv = g) ↔
      ∃ adj : f ⊣ g, IsIso adj.unit ∧ IsIso adj.counit := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    let adj : e.hom ⊣ e.inv :=
      { unit := e.unit.hom
        counit := e.counit.hom
        left_triangle := e.left_triangle_hom
        right_triangle := e.right_triangle_hom }
    refine ⟨adj, ?_, ?_⟩
    · exact e.unit.isIso_hom
    · exact e.counit.isIso_hom
  · rintro ⟨adj, hη, hε⟩
    let e : Equivalence a b :=
      { hom := f
        inv := g
        unit := asIso adj.unit
        counit := asIso adj.counit
        left_triangle := by
          apply Iso.ext
          rw [leftZigzagIso_hom]
          exact adj.left_triangle }
    exact ⟨e, rfl, rfl⟩

/-- Mathlib's `Equivalence.inv` is the source's f• (§C.1, p. 271): for an adjoint equivalence
`e` with `e.hom = f`, `e.inv` is the adjoint partner of `f` — an adjunction `f ⊣ e.inv` whose unit
and counit are those of `e`, both invertible — and the partners `e.inv`, `e'.inv` of the same `f`
chosen by two adjoint equivalences are isomorphic.
Catalogue: qt-not-notation-f-for-the-adjoint-partner-in-an-adjoint-equivalence. -/
theorem equivalence_inv_agreement {a b : B} (e e' : Equivalence a b) (h : e.hom = e'.hom) :
    (∃ adj : e.hom ⊣ e.inv, adj.unit = e.unit.hom ∧ adj.counit = e.counit.hom ∧
      IsIso adj.unit ∧ IsIso adj.counit) ∧ Nonempty (e.inv ≅ e'.inv) := by
  refine ⟨⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩,
    rfl, rfl, e.unit.isIso_hom, e.counit.isIso_hom⟩, ⟨?_⟩⟩
  exact (ρ_ e.inv).symm ≪≫ whiskerLeftIso e.inv (e'.unit ≪≫ eqToIso (by rw [h])) ≪≫
    (α_ e.inv e.hom e'.inv).symm ≪≫ whiskerRightIso e.counit e'.inv ≪≫ λ_ e'.inv

end CategoryTheory.Bicategory

namespace CategoryTheory.PointedPrep

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory
open _root_.CategoryTheory.PointedPseudofunctor
open scoped Pseudofunctor.StrongTrans

/-- The two objects. -/
inductive TwoObj : Type where
  /-- The first object, the basepoint. -/
  | zero : TwoObj
  /-- The second object. -/
  | one : TwoObj

/-- The 1-cells of every hom-category: `ℤ/4` under addition. -/
def Cell1 : Type := ZMod 4

instance : AddCommGroup Cell1 := inferInstanceAs (AddCommGroup (ZMod 4))
instance : DecidableEq Cell1 := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype Cell1 := inferInstanceAs (Fintype (ZMod 4))

/-- The 2-cells `f ⟶ g`: elements of `ZMod 5`, zero unless `f = g`. -/
@[ext]
structure Cell2 (f g : Cell1) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- The character `χ : ℤ/4 → (ZMod 5)ˣ`, `χ(g) = 2 ^ g`. -/
def chi (g : Cell1) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

/-- The scalars `u = (1, 2)` on the objects. -/
def u : TwoObj → ZMod 5
  | .zero => 1
  | .one => 2

/-- The inverses `u⁻¹ = (1, 3)`. -/
def uInv : TwoObj → ZMod 5
  | .zero => 1
  | .one => 3

theorem chi_mul_chi_neg : ∀ g : Cell1, chi g * chi (-g) = 1 := by decide

theorem chi_neg_mul_chi : ∀ g : Cell1, chi (-g) * chi g = 1 := by decide

theorem chi_zero_mul_one : chi 0 * 1 = 1 * (1 * 1) := by decide

theorem chi_add_mul_one :
    ∀ f g : Cell1, chi (f + g) * 1 = 1 * (1 * (chi g * (1 * (chi f * 1)))) := by decide

theorem twist_mul_inv (p q : TwoObj) :
    ∀ f : Cell1, chi f * u q * uInv p * (chi (-f) * uInv q * u p) = 1 := by
  cases p <;> cases q <;> decide

theorem twist_inv_mul (p q : TwoObj) :
    ∀ f : Cell1, chi (-f) * uInv q * u p * (chi f * u q * uInv p) = 1 := by
  cases p <;> cases q <;> decide

theorem twist_zero (p : TwoObj) : chi 0 * u p * uInv p * 1 = 1 * (1 * 1) := by
  cases p <;> decide

theorem twist_add (p q r : TwoObj) : ∀ f g : Cell1, chi (f + g) * u r * uInv p * 1 =
    1 * (1 * (chi g * u r * uInv q * (1 * (chi f * u q * uInv p * 1)))) := by
  cases p <;> cases q <;> cases r <;> decide

theorem twist_nat (p q : TwoObj) : ∀ f : Cell1, u q * chi f = chi f * u q * uInv p * u p := by
  cases p <;> cases q <;> decide

theorem eq_one_mul_mul_one' (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

theorem one_eq_five : (1 : ZMod 5) = 1 * (1 * (1 * (1 * 1))) := by decide

theorem one_eq_three : (1 : ZMod 5) = 1 * (1 * 1) := by decide

theorem add_zero_eq_zero_add (f : Cell1) : f + 0 = 0 + f := (add_zero f).trans (zero_add f).symm

/-- A 2-cell between equal 1-cells commutes with every scalar family; between distinct 1-cells
it is zero, so both sides vanish. -/
theorem val_mul_comm {f g : Cell1} (η : Cell2 f g) (c : Cell1 → ZMod 5) :
    η.val * c g = c f * η.val := by
  by_cases h : f = g
  · subst h; exact mul_comm _ _
  · rw [η.eq_zero h, zero_mul, mul_zero]

/-- With unique 2-cells in `B`, modifications with the same endpoints are equal. -/
theorem thin_modification_ext {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂}
    [Bicategory.{w₂, v₂} B] [∀ (a b : B) (f g : a ⟶ b), Subsingleton (f ⟶ g)]
    {F G : Pseudofunctor A B} {τ τ' : Pseudofunctor.StrongTrans F G}
    (Γ Δ : Pseudofunctor.StrongTrans.Modification τ τ') : Γ = Δ :=
  Pseudofunctor.StrongTrans.Modification.ext (funext fun _ => Subsingleton.elim _ _)

/-- The 2-cells under multiplication. -/
instance : Category Cell1 where
  Hom := Cell2
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.val * y.val, fun hfh => by
    by_cases hfg : f = g
    · subst hfg; rw [y.eq_zero hfh, mul_zero]
    · rw [x.eq_zero hfg, zero_mul]⟩
  id_comp x := Cell2.ext (one_mul x.val)
  comp_id x := Cell2.ext (mul_one x.val)
  assoc x y z := Cell2.ext (mul_assoc x.val y.val z.val)

/-- The structural 2-cell `1` between equal 1-cells. -/
def oneIso {f g : Cell1} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (mul_one 1)
  inv_hom_id := Cell2.ext (mul_one 1)

/-- An invertible scalar `u` (inverse `v`) as a 2-isomorphism between equal 1-cells. -/
def scalarIso {f g : Cell1} (h : f = g) (u v : ZMod 5) (huv : u * v = 1) (hvu : v * u = 1) :
    f ≅ g where
  hom := ⟨u, fun h' => absurd h h'⟩
  inv := ⟨v, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext huv
  inv_hom_id := Cell2.ext hvu

/-- Left whiskering: the identity on scalars. -/
def whiskerL (f : Cell1) {g h : Cell1} (η : g ⟶ h) : (f + g ⟶ f + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (f + ·) e))

/-- Right whiskering: the identity on scalars. -/
def whiskerR {f g : Cell1} (η : f ⟶ g) (h : Cell1) : (f + h ⟶ g + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (· + h) e))

/-- The two-object `Vec_{ℤ/4}`: every hom-category is `Cell1` with 2-cells `Cell2`, all
constraints `1`. -/
instance : Bicategory TwoObj where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Inhabitant of `Bicategory.Pointed`: the two-object `Vec_{ℤ/4}` (1-cells `ℤ/4`, 2-cells scalars
in `ZMod 5`) pointed at `zero` (Schommer-Pries, Dualizability, Remark 2.9; thesis p. 249).
Catalogue: qt-def-pointed-bicategory. -/
instance pointedTwoObj_prepWitness : _root_.CategoryTheory.Bicategory.Pointed TwoObj :=
  ⟨TwoObj.zero⟩

/-- The pointed bicategory is not locally discrete: a 2-cell on `𝟙 zero` other than the identity
(the scalar `2`). -/
theorem exists_two_cell_ne_id : ∃ η : 𝟙 TwoObj.zero ⟶ 𝟙 TwoObj.zero, η ≠ 𝟙 (𝟙 TwoObj.zero) :=
  ⟨⟨2, fun h => absurd rfl h⟩, fun h => absurd (congrArg Cell2.val h) (by decide)⟩

/-- The same bicategory, to be pointed at `one`. -/
def TwoObjOne : Type := TwoObj

instance : Bicategory TwoObjOne := inferInstanceAs (Bicategory TwoObj)

/-- The two-object `Vec_{ℤ/4}` pointed at `one`. -/
instance pointedTwoObjOne : _root_.CategoryTheory.Bicategory.Pointed TwoObjOne :=
  ⟨(TwoObj.one : TwoObj)⟩

/-- The swap on objects. -/
def swapObj : TwoObj → TwoObjOne
  | .zero => (TwoObj.one : TwoObj)
  | .one => (TwoObj.zero : TwoObj)

/-- Inhabitant of `PointedPseudofunctor`: the object swap `zero ↔ one`, the identity on 1-cells
and 2-cells — a pointed homomorphism `F(p_A) = p_B` between two different pointed bicategories
(thesis p. 250).
Catalogue: qt-def-pointed-bicategory. -/
def swap_prepWitness : PointedPseudofunctor TwoObj TwoObjOne where
  obj := swapObj
  map f := f
  map₂ x := x
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  map₂_whisker_right η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  map₂_associator _ _ _ := Cell2.ext one_eq_five
  map₂_left_unitor _ := Cell2.ext one_eq_three
  map₂_right_unitor _ := Cell2.ext one_eq_three
  map_pt := rfl

/-- The swap moves the basepoint `zero` to `one`. -/
theorem swap_prepWitness_obj_zero : swap_prepWitness.obj TwoObj.zero = (TwoObj.one : TwoObj) :=
  rfl

/-- Pointed transformations `swap → swap` with identity components and invertible scalar
structure 2-cells `c p q f` (inverses `d p q f`); the hypotheses are the transformation axioms
on the scalars. -/
def scalarTrans (c d : TwoObj → TwoObj → Cell1 → ZMod 5)
    (hcd : ∀ p q f, c p q f * d p q f = 1) (hdc : ∀ p q f, d p q f * c p q f = 1)
    (hid : ∀ p, c p p 0 * 1 = 1 * (1 * 1))
    (hcomp : ∀ p q r f g, c p r (f + g) * 1 = 1 * (1 * (c q r g * (1 * (c p q f * 1))))) :
    PointedTrans swap_prepWitness swap_prepWitness where
  app p := 𝟙 (swap_prepWitness.obj p)
  naturality := fun {p q} f =>
    scalarIso (add_zero_eq_zero_add f) (c p q f) (d p q f) (hcd p q f) (hdc p q f)
  naturality_naturality := fun {p q _ _} η => Cell2.ext (val_mul_comm η (c p q))
  naturality_id p := Cell2.ext (hid p)
  naturality_comp := fun {p q r} f g => Cell2.ext (hcomp p q r f g)
  app_pt := (eqToHom_refl _ _).symm

/-- Inhabitant of `PointedTrans`: the pointed transformation `swap → swap` with identity
components and structure 2-cells the character `χ(f) = 2^f` (thesis p. 251: `σ_{p_A} = I_{p_B}`);
not the identity transformation (`chiTrans_prepWitness_ne_id`).
Catalogue: qt-def-pointed-bicategory. -/
def chiTrans_prepWitness : PointedTrans swap_prepWitness swap_prepWitness :=
  scalarTrans (fun _ _ f => chi f) (fun _ _ f => chi (-f))
    (fun _ _ f => chi_mul_chi_neg f) (fun _ _ f => chi_neg_mul_chi f)
    (fun _ => chi_zero_mul_one) (fun _ _ _ => chi_add_mul_one)

/-- The pointed transformation `swap → swap` with structure 2-cells `χ(f) · u(q) · u(p)⁻¹`
on `f : p ⟶ q` (the coboundary twist of `chiTrans_prepWitness`). -/
def twistTrans : PointedTrans swap_prepWitness swap_prepWitness :=
  scalarTrans (fun p q f => chi f * u q * uInv p) (fun p q f => chi (-f) * uInv q * u p)
    twist_mul_inv twist_inv_mul twist_zero twist_add

/-- The 1-cell `1 : zero ⟶ one`. -/
def oneTwo : TwoObj.zero ⟶ TwoObj.one := (1 : ZMod 4)

/-- `chiTrans_prepWitness` is not the identity transformation (whose structure 2-cells are `1`):
its structure 2-cell on `1 : zero ⟶ one` is the scalar `2`. -/
theorem chiTrans_prepWitness_ne_id : chiTrans_prepWitness ≠ PointedTrans.id swap_prepWitness :=
  fun h => absurd (congrArg (fun σ : PointedTrans swap_prepWitness swap_prepWitness =>
    Cell2.val (σ.naturality oneTwo).hom) h) (by decide)

/-- Inhabitant of `PointedModification`: the pointed modification `twistTrans → chiTrans` with
components `u(zero) = 1` (the identity 2-cell of `I_{p_B}`, thesis p. 252) and `u(one) = 2`.
Catalogue: qt-def-pointed-bicategory. -/
def twistMod_prepWitness : PointedModification twistTrans chiTrans_prepWitness where
  app p := ⟨u p, fun h => absurd rfl h⟩
  naturality := fun {p q} f => Cell2.ext (twist_nat p q f)
  app_pt := Cell2.ext rfl

/-- `twistMod_prepWitness` is not an identity modification: its component at `one` is the
scalar `2`, not an identity 2-cell. -/
theorem twistMod_prepWitness_app_one_ne_id : twistMod_prepWitness.app TwoObj.one ≠ 𝟙 _ :=
  fun h => absurd (congrArg Cell2.val h) (by decide)

section Thin

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [_root_.CategoryTheory.Bicategory.Pointed A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [_root_.CategoryTheory.Bicategory.Pointed B]
  [∀ (a b : B) (f g : a ⟶ b), Subsingleton (f ⟶ g)]

/-- With unique 2-cells in `B`, pointed modifications with the same endpoints are equal. -/
theorem thin_ext {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (Γ Δ : PointedModification σ θ) : Γ = Δ :=
  pointedModification_ext fun _ => Subsingleton.elim _ _

/-- With unique 2-cells in `B`, every modification between pointed transformations is pointed. -/
def mkMod {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (Γ : Pseudofunctor.StrongTrans.Modification σ.toStrongTrans θ.toStrongTrans) :
    PointedModification σ θ where
  toModification := Γ
  app_pt := Subsingleton.elim _ _

/-- The hom-category of `Bicat∗(A, B)`: pointed modifications under vertical composition. -/
instance thinHomCategory (F G : PointedPseudofunctor A B) : Category (PointedTrans F G) where
  Hom σ θ := PointedModification σ θ
  id σ := PointedModification.id σ
  comp Γ Δ := Γ.vcomp Δ
  id_comp _ := thin_ext _ _
  comp_id _ := thin_ext _ _
  assoc _ _ _ := thin_ext _ _

/-- An isomorphism of `Bicat(A, B)` between pointed transformations, as an isomorphism of the
hom-category of `Bicat∗(A, B)`. -/
def thinIso {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (e : Iso (C := F.toPseudofunctor ⟶ G.toPseudofunctor) σ.toStrongTrans θ.toStrongTrans) :
    σ ≅ θ where
  hom := mkMod e.hom.as
  inv := mkMod e.inv.as
  hom_inv_id := thin_ext _ _
  inv_hom_id := thin_ext _ _

variable (A B) in
/-- The bicategory `Bicat∗(A, B)` of the source (thesis p. 253) when the 2-cells of `B` are
unique: pointed homomorphisms, pointed transformations under pointed composition, pointed
modifications under vertical and pointed horizontal composition, with the transported associator
and unitors; every 2-cell equation holds because the 2-cells are unique. -/
@[instance_reducible]
noncomputable def thinBicategory : Bicategory (PointedPseudofunctor A B) where
  Hom F G := PointedTrans F G
  id F := PointedTrans.id F
  comp σ θ := σ.pointedComp θ
  homCategory F G := thinHomCategory F G
  whiskerLeft σ _ _ Δ := (PointedModification.id σ).pointedHComp Δ
  whiskerRight Γ θ := Γ.pointedHComp (PointedModification.id θ)
  associator σ θ κ := thinIso (σ.pointedAssociator θ κ)
  leftUnitor σ := thinIso σ.pointedLeftUnitor
  rightUnitor σ := thinIso σ.pointedRightUnitor
  whiskerLeft_id _ _ := thin_ext _ _
  whiskerLeft_comp _ _ _ _ _ _ := thin_ext _ _
  id_whiskerLeft _ := thin_ext _ _
  comp_whiskerLeft _ _ _ _ _ := thin_ext _ _
  id_whiskerRight _ _ := thin_ext _ _
  comp_whiskerRight _ _ _ := thin_ext _ _
  whiskerRight_id _ := thin_ext _ _
  whiskerRight_comp _ _ _ := thin_ext _ _
  whisker_assoc _ _ _ _ _ := thin_ext _ _
  whisker_exchange _ _ := thin_ext _ _
  pentagon _ _ _ _ := thin_ext _ _
  triangle _ _ := thin_ext _ _

variable (A B) in
/-- `Bicat∗(A, B)` as a `PointedBicat` when the 2-cells of `B` are unique: the identifications
of 1-cells with pointed transformations and of 2-cells with pointed modifications are the
identity; composition, identities, horizontal composition, associator and unitors are the
module's by definition. -/
noncomputable def thinPointedBicat : PointedBicat A B where
  str := thinBicategory A B
  homEquiv _ _ := Equiv.refl _
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl
  hom₂Equiv _ _ := Equiv.refl _
  hom₂Equiv_comp _ _ := rfl
  hom₂Equiv_hcomp _ _ := heq_of_eq (thin_ext _ _)
  hom₂Equiv_associator _ _ _ := heq_of_eq (thin_modification_ext _ _)
  hom₂Equiv_leftUnitor _ := heq_of_eq (thin_modification_ext _ _)
  hom₂Equiv_rightUnitor _ := heq_of_eq (thin_modification_ext _ _)

end Thin

/-- The two points of the 0-sphere. -/
inductive Sphere0 : Type where
  /-- The basepoint. -/
  | pt : Sphere0
  /-- The other point. -/
  | a : Sphere0

/-- The pointed 0-sphere: the locally discrete bicategory on the discrete two-object category
(two objects, identity cells only), pointed at `pt`. -/
abbrev Sph0 : Type := LocallyDiscrete (Discrete Sphere0)

/-- The pointed 0-sphere. -/
instance pointedSph0 : _root_.CategoryTheory.Bicategory.Pointed Sph0 := ⟨⟨⟨Sphere0.pt⟩⟩⟩

/-- The two-object thin category with every hom-set `ℤ/4` under addition. -/
inductive ThinTwo : Type where
  /-- The first object, the basepoint. -/
  | x : ThinTwo
  /-- The second object. -/
  | y : ThinTwo

instance : Category ThinTwo where
  Hom _ _ := ZMod 4
  id _ := 0
  comp f g := f + g
  id_comp f := zero_add f
  comp_id f := add_zero f
  assoc f g h := add_assoc f g h

/-- The locally discrete bicategory on `ThinTwo` (two objects, 1-cells `ℤ/4`, unique 2-cells). -/
abbrev ThinB : Type := LocallyDiscrete ThinTwo

/-- `ThinB` pointed at `x`. -/
instance pointedThinB : _root_.CategoryTheory.Bicategory.Pointed ThinB := ⟨⟨ThinTwo.x⟩⟩

/-- The 1-cell `1 : x ⟶ x` of `ThinB`. -/
def xLoop : (⟨ThinTwo.x⟩ : ThinB) ⟶ ⟨ThinTwo.x⟩ := ⟨(1 : ZMod 4)⟩

/-- Components `pt ↦ 𝟙`, `a ↦ xLoop`. -/
def loopApp : Sph0 → ((⟨ThinTwo.x⟩ : ThinB) ⟶ ⟨ThinTwo.x⟩)
  | ⟨⟨.pt⟩⟩ => 𝟙 _
  | ⟨⟨.a⟩⟩ => xLoop

/-- Inhabitant of `PointedTrans`: a non-identity pointed transformation of the constant pointed
homomorphism `Sph0 → ThinB` at `x`: `σ_pt = I_x`, `σ_a = 1 : x ⟶ x`.
Catalogue: qt-def-pointed-bicategory. -/
def loopTrans_prepWitness : PointedTrans (const Sph0 ThinB) (const Sph0 ThinB) where
  app a := loopApp a
  naturality := fun {a b} f => eqToIso (by
    obtain ⟨⟨s⟩⟩ := a
    obtain ⟨⟨t⟩⟩ := b
    obtain rfl : s = t := Discrete.eq_of_hom f.as
    exact Discrete.ext ((Category.id_comp _).trans (Category.comp_id _).symm))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _
  app_pt := (eqToHom_refl _ _).symm

/-- `loopTrans_prepWitness` is not the identity transformation (its component at `a` is
`1 ≠ 0`). -/
theorem loopTrans_prepWitness_ne_id :
    loopTrans_prepWitness ≠ PointedTrans.id (const Sph0 ThinB) := fun h =>
  absurd (congrArg (fun σ : PointedTrans (const Sph0 ThinB) (const Sph0 ThinB) =>
    Discrete.as (σ.app ⟨⟨Sphere0.a⟩⟩)) h) (by show ¬ ((1 : ZMod 4) = 0); decide)

/-- Inhabitant of `PointedBicat`: `Bicat∗(S⁰, ThinB)`, the pointed bicategory of pointed
homomorphisms from the pointed 0-sphere to `ThinB` (thesis p. 253); its 1-cells `F → F` at the
constant `F` are the 1-cells `x ⟶ x` of `ThinB`, so it has non-identity 1-cells
(`sphereThinBicat_prepWitness_exists_ne_id`).
Catalogue: qt-con-the-pointed-bicategory-bicat-a-b. -/
noncomputable def sphereThinBicat_prepWitness : PointedBicat Sph0 ThinB :=
  thinPointedBicat Sph0 ThinB

/-- `Bicat∗(S⁰, ThinB)` has a non-identity 1-morphism, the one corresponding to
`loopTrans_prepWitness` under the identification of 1-cells with pointed transformations. -/
theorem sphereThinBicat_prepWitness_exists_ne_id :
    letI := sphereThinBicat_prepWitness.str
    ∃ σ : const Sph0 ThinB ⟶ const Sph0 ThinB, σ ≠ 𝟙 (const Sph0 ThinB) := by
  refine ⟨(sphereThinBicat_prepWitness.homEquiv _ _).symm loopTrans_prepWitness,
    fun h => loopTrans_prepWitness_ne_id ?_⟩
  rw [← sphereThinBicat_prepWitness.homEquiv_id, ← h, Equiv.apply_symm_apply]

end CategoryTheory.PointedPrep
