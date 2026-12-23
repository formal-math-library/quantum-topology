import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.Convolution
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.FibreSum
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.FourierConvolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Algebra.Field.ZMod

namespace Given_06f20883

namespace GivenExample

open CategoryTheory MonoidalCategory CartesianMonoidalCategory in
def target : Prop :=
  ∃ (_ : CartesianMonoidalCategory FintypeCat.{0}) (F : ShriekSheafFormalism.{0} FintypeCat.{0})
    (φ : ∀ X : FintypeCat.{0}, F.D X ≃ (X → ℚ)),
    (∀ (X Y : FintypeCat.{0}) (f : X ⟶ Y) (K : F.D Y) (x : X),
        φ X ((F.pull f).obj K) x = φ Y K (f x)) ∧
      (∀ (X Y : FintypeCat.{0}) (f : X ⟶ Y) (K : F.D X) (y : Y),
        φ Y ((F.pushShriek f).obj K) y = ∑ᶠ x ∈ {x : X | f x = y}, φ X K x) ∧
      (∀ (X : FintypeCat.{0}) (K L : F.D X) (x : X), φ X (K ⊗ L) x = φ X K x * φ X L x) ∧
      ∃ (G : FintypeCat.{0}) (e : G ≃ ZMod 2) (_ : AddMonObj G),
        (∀ t : (G ⊗ G : FintypeCat.{0}),
            e ((AddMonObj.add : G ⊗ G ⟶ G) t) = e (fst G G t) + e (snd G G t)) ∧
          ∃ L : F.NontrivialCharacterSheaf G, φ G L.obj (e.symm 1) = -1

end GivenExample

namespace GivenExample

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace Sol

/-- The chosen terminal object of `FintypeCat`. -/
def termCone : LimitCone (Functor.empty.{0} FintypeCat.{0}) where
  cone := asEmptyCone (FintypeCat.of PUnit.{1})
  isLimit :=
    { lift := fun _ => FintypeCat.homMk (fun _ => PUnit.unit)
      fac := fun _ j => j.as.elim
      uniq := fun _ _ _ => FintypeCat.hom_ext _ _ (fun _ => rfl) }

/-- The chosen binary products of `FintypeCat`. -/
def prodCone (X Y : FintypeCat.{0}) : LimitCone (pair X Y) where
  cone := BinaryFan.mk (P := FintypeCat.of (X × Y))
    (FintypeCat.homMk Prod.fst) (FintypeCat.homMk Prod.snd)
  isLimit := BinaryFan.isLimitMk
    (fun s => FintypeCat.homMk (fun t => (s.fst t, s.snd t)))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ m h₁ h₂ => FintypeCat.hom_ext _ _ (fun t =>
      Prod.ext (show (m ≫ FintypeCat.homMk Prod.fst) t = _ from ConcreteCategory.congr_hom h₁ t)
        (show (m ≫ FintypeCat.homMk Prod.snd) t = _ from ConcreteCategory.congr_hom h₂ t)))

/-- The cartesian monoidal structure on `FintypeCat` given by the products of types. -/
@[instance_reducible]
def cmc : CartesianMonoidalCategory FintypeCat.{0} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts termCone prodCone

attribute [local instance] cmc

/-- The trivial `ℤ`-shift on a discrete category: every shift functor is the identity. -/
@[instance_reducible]
noncomputable def trivShift (M : Type) : HasShift (Discrete M) ℤ :=
  hasShiftMk (Discrete M) ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => (Functor.leftUnitor _).symm
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }

/-- Composition with `f`, as a homomorphism of monoids for the pointwise product. -/
def pullHom {X Y : FintypeCat.{0}} (f : X ⟶ Y) : (Y → ℚ) →* (X → ℚ) where
  toFun K := fun x => K (f x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Summation over the fibres of `f`. -/
noncomputable def pushFun {X Y : FintypeCat.{0}} (f : X ⟶ Y) (K : X → ℚ) : Y → ℚ :=
  fun y => ∑ᶠ x ∈ {x : X | f x = y}, K x

theorem pushFun_id (X : FintypeCat.{0}) (K : X → ℚ) : pushFun (𝟙 X) K = K := by
  funext y
  simp [pushFun]

/-- The sheaf formalism of rational functions on finite sets. -/
noncomputable def formalism : ShriekSheafFormalism.{0} FintypeCat.{0} where
  D X := Discrete (X → ℚ)
  category _ := inferInstance
  monoidal X := Discrete.monoidal (X → ℚ)
  hasShift X := trivShift (X → ℚ)
  pull f := Discrete.monoidalFunctor (pullHom f)
  pushShriek f := Discrete.functor (fun K => Discrete.mk (pushFun f K))
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (pullHom f)
  pullId _ := Discrete.natIso (fun _ => Iso.refl _)
  pullComp _ _ := Discrete.natIso (fun _ => Iso.refl _)
  pushShriekId X := Discrete.natIso (fun K => eqToIso (congrArg Discrete.mk (pushFun_id X K.as)))

/-- The group with two elements, as a finite set. -/
def G : FintypeCat.{0} := FintypeCat.of (ZMod 2)

/-- The addition of `ZMod 2` makes `G` an additive monoid object. -/
@[instance_reducible]
def addMonG : AddMonObj G where
  zero := FintypeCat.homMk (fun _ => (0 : ZMod 2))
  add := FintypeCat.homMk (fun p : ZMod 2 × ZMod 2 => p.1 + p.2)
  zero_add := FintypeCat.hom_ext _ _ (fun t => @zero_add (ZMod 2) _ t.2)
  add_zero := FintypeCat.hom_ext _ _ (fun t => @add_zero (ZMod 2) _ t.1)
  add_assoc := FintypeCat.hom_ext _ _ (fun t => @add_assoc (ZMod 2) _ t.1.1 t.1.2 t.2)

attribute [local instance] addMonG

/-- The sign character of `ZMod 2`. -/
def sgn : ZMod 2 → ℚ := fun a => if a = 0 then 1 else -1

theorem sgn_zero : sgn 0 = 1 := if_pos rfl

theorem sgn_one : sgn 1 = -1 := if_neg (by decide)

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a b : ZMod 2,
      (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [add_zero, sgn_zero]; norm_num
  · rw [zero_add, sgn_zero, sgn_one]; norm_num
  · rw [add_zero, sgn_zero, sgn_one]; norm_num
  · rw [h2, sgn_zero, sgn_one]; norm_num

theorem sgn_ne_one : sgn ≠ 1 := fun h => by
  have h1 : sgn 1 = 1 := congrFun h 1
  rw [sgn_one] at h1
  norm_num at h1

/-- The sign character as a nontrivial character sheaf on `G`. -/
noncomputable def charSheaf : formalism.NontrivialCharacterSheaf G where
  obj := Discrete.mk sgn
  addIso := eqToIso (congrArg Discrete.mk (funext fun t : ZMod 2 × ZMod 2 => sgn_add t.1 t.2))
  zeroIso := eqToIso (congrArg Discrete.mk (funext fun _ => sgn_zero))
  nontrivial :=
    ⟨fun i => sgn_ne_one (congrArg Discrete.as (Discrete.ext (Discrete.eq_of_hom i.hom)))⟩

end Sol

theorem solution : GivenExample.target :=
  ⟨Sol.cmc, Sol.formalism, fun _ => discreteEquiv,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    Sol.G, Equiv.refl _, Sol.addMonG,
    fun _ => rfl,
    Sol.charSheaf, Sol.sgn_one⟩

end GivenExample

end Given_06f20883

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory.ShriekSheafFormalism

open ComplementaryLemmas.ShriekSheaf

/-- An additive monoid `M` as an additive monoid object of `Type`. -/
instance addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`; the compactifiable maps are
those with finite fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))
  compactifiable := finiteFibres
  compactifiable_comp := finiteFibres_comp
  compactifiable_baseChange := finiteFibres_baseChange
  compactifiable_section hs _ := finiteFibres_section hs
  pushShriekComp hf hg := ⟨Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_comp hf hg p.as.2)))⟩
  pushShriekShift _ _ := ⟨Discrete.natIso fun _ => Iso.refl _⟩
  baseChange sq _ := ⟨Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => fibreSum_baseChange sq p.as.2 y)))⟩
  projectionRight hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_mul hf p.1.as.2 p.2.as.2)))) fun _ => Subsingleton.elim _ _⟩
  projectionLeft hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_mul_left hf p.2.as.2 p.1.as.2)))) fun _ => Subsingleton.elim _ _⟩

/-- The skyscraper `δ_a` in degree `0`. -/
def delta {X : Type} [DecidableEq X] (a : X) : model.D X :=
  (⟨(1, fun x => if x = a then 1 else 0)⟩ : Discrete _)

/-- Maps from the product of two finite sets are compactifiable in the model. -/
lemma compactifiable_of_finite {X Y Z : Type} [Finite X] [Finite Y] (f : (X ⊗ Y : Type) ⟶ Z) :
    model.compactifiable f :=
  have : Finite (X ⊗ Y : Type) := inferInstanceAs (Finite (X × Y))
  fun _ => Set.toFinite _

/-- The addition of `ℕ` is compactifiable in the model: a natural number is a sum of two others in
finitely many ways. -/
theorem compactifiable_add_nat : model.compactifiable (AddMonObj.add : (ℕ ⊗ ℕ : Type) ⟶ ℕ) :=
  fun n => (Finset.antidiagonal n).finite_toSet.subset fun _ hp => Finset.mem_antidiagonal.2 hp

/-- The addition of `ℤ` is not compactifiable in the model, so there is no convolution on `ℤ`. -/
theorem not_compactifiable_add_int :
    ¬ model.compactifiable (AddMonObj.add : (ℤ ⊗ ℤ : Type) ⟶ ℤ) := fun h =>
  Set.infinite_of_injective_forall_mem (f := fun n : ℤ => ((n, -n) : ℤ × ℤ))
    (fun _ _ h => (Prod.ext_iff.1 h).1) (fun n => add_neg_cancel n) (h 0)

/-- Convolution of skyscrapers is the skyscraper at the sum, `δ_a * δ_b = δ_{a+b}`, in every
additive monoid with a compactifiable addition, commutative or not.
Catalogue: rt-def-convolution-product-3. -/
theorem convolution_delta_delta {M : Type} [AddMonoid M] [DecidableEq M]
    (hM : model.compactifiable (AddMonObj.add : (M ⊗ M : Type) ⟶ M)) (a b : M) :
    (model.convolution M hM).obj (delta a, delta b) = delta (a + b) := by
  classical
  refine Discrete.ext (Prod.ext (mul_one (1 : Multiplicative ℤ)) (funext fun z => ?_))
  show ∑ᶠ p ∈ {p : M × M | p.1 + p.2 = z},
      (if p.1 = a then (1 : ℚ) else 0) * (if p.2 = b then 1 else 0) = if z = a + b then 1 else 0
  rw [finsum_mem_def, finsum_eq_single _ (a, b)]
  · by_cases h : a + b = z
    · subst h
      simp only [mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq, Set.indicator_of_mem,
        ↓reduceIte]
    · have h' : z ≠ a + b := fun h' => h h'.symm
      simp only [mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq, h, not_false_eq_true,
        Set.indicator_of_notMem, h', ↓reduceIte]
  · rintro ⟨x, y⟩ hxy
    by_cases hx : x = a
    · subst hx
      have hy : y ≠ b := fun hy => hxy (by rw [hy])
      simp only [mul_ite, mul_one, mul_zero, Set.indicator_apply, Set.mem_ofPred_eq, hy,
        ↓reduceIte, ite_self]
    · simp only [mul_ite, mul_one, mul_zero, Set.indicator_apply, Set.mem_ofPred_eq, hx,
        ↓reduceIte, ite_self]

/-- On the rank-zero bundle `E = 0` the convolution is the tensor product, `K₁ * K₂ = K₁ ⊗ K₂`.
Catalogue: rt-def-convolution-product-3. -/
theorem convolution_rankZero (d e : Multiplicative ℤ) (φ χ : Fin 1 → ℚ) :
    (model.convolution (Fin 1) (compactifiable_of_finite _)).obj
        ((⟨(d, φ)⟩ : Discrete _), (⟨(e, χ)⟩ : Discrete _)) =
      (⟨(d, φ)⟩ : model.D (Fin 1)) ⊗ (⟨(e, χ)⟩ : model.D (Fin 1)) := by
  refine Discrete.ext (Prod.ext rfl (funext fun z => ?_))
  change ∑ᶠ p ∈ {p : Fin 1 × Fin 1 | p.1 + p.2 = z}, φ p.1 * χ p.2 = φ z * χ z
  rw [finsum_mem_def, finsum_eq_single _ (z, z) fun p hp => absurd (Subsingleton.elim _ _) hp,
    Set.indicator_of_mem (show (z, z) ∈ {p : Fin 1 × Fin 1 | p.1 + p.2 = z} from
      Subsingleton.elim _ _)]

/-- In every formalism, `ℚ_ℓ * ℚ_ℓ ≅ s_!ℚ_ℓ` (as `pr₁^*ℚ_ℓ ⊗ pr₂^*ℚ_ℓ ≅ ℚ_ℓ`).
Catalogue: rt-def-convolution-product-3. -/
theorem convolution_unit_unit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) (E : C) [AddMonObj E]
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) :
    Nonempty ((F.convolution E hE).obj (𝟙_ _, 𝟙_ _) ≅
      (F.pushShriek (AddMonObj.add : E ⊗ E ⟶ E)).obj (𝟙_ _)) :=
  ⟨(F.pushShriek _).mapIso (((Functor.Monoidal.εIso (F.pull (fst E E))).symm ⊗ᵢ
    (Functor.Monoidal.εIso (F.pull (snd E E))).symm) ≪≫ λ_ _)⟩

/-- In every formalism the skyscraper `0_! ℚ_ℓ` is a right unit of the convolution product.
Catalogue: rt-def-convolution-product-3. -/
theorem convolution_skyscraper {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {E : C} [AddMonObj E]
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) (K : F.D E) :
    Nonempty ((F.convolution E hE).obj
      (K, (F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _)) ≅ K) :=
  nonempty_convolution_zero F hE K

/-- In every formalism the skyscraper `0_! ℚ_ℓ` is a left unit of the convolution product.
Catalogue: rt-def-convolution-product-3. -/
theorem skyscraper_convolution {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {E : C} [AddMonObj E]
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) (K : F.D E) :
    Nonempty ((F.convolution E hE).obj
      ((F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ E)).obj (𝟙_ _), K) ≅ K) :=
  nonempty_zero_convolution F hE K

/-- A convolution product that sends all pairs to isomorphic objects exists only where all objects
are isomorphic.
Catalogue: rt-def-convolution-product-3. -/
theorem nonempty_iso_of_forall_convolution_iso {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C) {E : C} [AddMonObj E]
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E))
    (h : ∀ X Y : F.D E × F.D E,
      Nonempty ((F.convolution E hE).obj X ≅ (F.convolution E hE).obj Y)) (K L : F.D E) :
    Nonempty (K ≅ L) := by
  obtain ⟨i⟩ := convolution_skyscraper F hE K
  obtain ⟨j⟩ := convolution_skyscraper F hE L
  exact (h _ _).map fun e => i.symm ≪≫ e ≪≫ j

/-- In every formalism the Fourier–Deligne transform turns the convolution product into the tensor
product (Laumon, 1.2.2.7), for a pairing that is additive in its first variable.
Catalogue: rt-def-convolution-product-3, rt-def-fourier-deligne-transform. -/
theorem fourierDeligne_convolution {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {E E' G : C} [AddMonObj E] [AddMonObj G]
    [BraidedCategory (F.D ((E ⊗ E) ⊗ E'))] (pairing : E ⊗ E' ⟶ G)
    (hp : (AddMonObj.add : E ⊗ E ⟶ E) ▷ E' ≫ pairing =
      lift (fst E E ▷ E' ≫ pairing) (snd E E ▷ E' ≫ pairing) ≫ AddMonObj.add)
    (L : F.NontrivialCharacterSheaf G) (r : ℕ)
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) (hE' : F.compactifiable (snd E E'))
    (K₁ K₂ : F.D E) :
    Nonempty ((F.fourierDeligne pairing L r hE').obj ((F.convolution E hE).obj (K₁, K₂)) ≅
      ((F.fourierDeligne pairing L 0 hE').obj K₁ ⊗
        (F.fourierDeligne pairing L 0 hE').obj K₂)⟦(r : ℤ)⟧) :=
  nonempty_fourierDeligne_convolution F pairing hp L r hE hE' K₁ K₂

/-- The additive character `ψ(x) = (−1)^x` of `𝔽₂`. -/
def psi : Fin 2 → ℚ := fun x => if x = 0 then 1 else -1

/-- The Artin–Schreier sheaf `L_ψ` on `𝔾_a = 𝔽₂` in the model. -/
def psiSheaf : model.NontrivialCharacterSheaf (Fin 2) where
  obj := (⟨(1, psi)⟩ : Discrete _)
  addIso := eqToIso (Discrete.ext (Prod.ext (mul_one 1).symm (funext fun p =>
    show psi (p.1 + p.2) = psi p.1 * psi p.2 from
      (by
        intro a b
        fin_cases a <;> fin_cases b
        all_goals norm_num [psi]
        all_goals rfl : ∀ a b : Fin 2, psi (a + b) = psi a * psi b) p.1 p.2)))
  zeroIso := eqToIso (Discrete.ext (Prod.ext rfl (funext fun _ => rfl)))
  nontrivial := ⟨fun e => by
    have h := congrFun (congrArg _root_.Prod.snd (Discrete.eq_of_hom e.hom)) 1
    change psi 1 = 1 at h
    norm_num [psi] at h⟩

/-- The pairing `⟨x, y⟩ = xy` of `𝔽₂` with itself. -/
def mulPairing : Fin 2 ⊗ Fin 2 ⟶ Fin 2 := ↾fun p => p.1 * p.2

/-- The Fourier–Deligne transform on `𝔽₂` in the model, with `r = 1`. -/
abbrev fourierTwo : model.D (Fin 2) ⥤ model.D (Fin 2) :=
  model.fourierDeligne mulPairing psiSheaf 1 (compactifiable_of_finite _)

/-- On `𝔽₂` (`r = 1`), the transform of the skyscraper at `0` is the constant sheaf shifted by
the rank, `F_ψ(δ₀) = ℚ_ℓ[1]`.
Catalogue: rt-def-fourier-deligne-transform. -/
theorem fourierDeligne_delta_zero :
    fourierTwo.obj (delta (0 : Fin 2)) =
      (⟨(Multiplicative.ofAdd (-1), 1)⟩ : model.D (Fin 2)) := by
  classical
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · show Multiplicative.ofAdd (-((1 : ℕ) : ℤ)) * (1 * 1) = Multiplicative.ofAdd (-1)
    simp only [Nat.cast_one, Int.reduceNeg, ofAdd_neg, mul_one]
  · show ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.2 = y},
        (if p.1 = 0 then (1 : ℚ) else 0) * psi (p.1 * p.2) = 1
    rw [finsum_mem_def, finsum_eq_single _ (0, y)]
    · simp only [Fin.isValue, psi, mul_ite, mul_one, mul_neg, Set.mem_ofPred_eq,
        Set.indicator_of_mem, zero_mul, ↓reduceIte]
    · rintro ⟨x, z⟩ hxz
      by_cases hx : x = 0
      · subst hx
        have hz : z ≠ y := fun hz => hxz (by rw [hz])
        simp only [Fin.isValue, ite_mul, one_mul, zero_mul, Set.mem_ofPred_eq, hz,
          not_false_eq_true, Set.indicator_of_notMem]
      · simp only [Fin.isValue, ite_mul, one_mul, zero_mul, Set.indicator_apply,
          Set.mem_ofPred_eq, hx, ↓reduceIte, ite_self]

/-- On `𝔽₂` (`r = 1`), the transform of the constant sheaf is concentrated at `0`:
`F_ψ(ℚ_ℓ) = 2·δ₀[1]` (`Σ_x ψ(xy)` is `2` at `y = 0` and `0` at `y = 1`).
Catalogue: rt-def-fourier-deligne-transform. -/
theorem fourierDeligne_unit :
    fourierTwo.obj (𝟙_ (model.D (Fin 2))) =
      (⟨(Multiplicative.ofAdd (-1), fun y => if y = 0 then 2 else 0)⟩ : model.D (Fin 2)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · show Multiplicative.ofAdd (-((1 : ℕ) : ℤ)) * (1 * 1) = Multiplicative.ofAdd (-1)
    simp only [Nat.cast_one, Int.reduceNeg, ofAdd_neg, mul_one]
  · show ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.2 = y}, (1 : ℚ) * psi (p.1 * p.2) =
        if y = 0 then 2 else 0
    rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases y
    all_goals norm_num [psi]

/-- The constant sheaf is not a nontrivial character sheaf.
Catalogue: rt-def-fourier-deligne-transform. -/
theorem not_exists_nontrivialCharacterSheaf_unit :
    ¬ ∃ L : model.NontrivialCharacterSheaf (Fin 2), L.obj = 𝟙_ _ :=
  fun ⟨L, h⟩ => L.nontrivial.false (eqToIso h)

/-- The constant sheaf with value `2` is not a character sheaf: its fibre at `0` is not `ℚ_ℓ`.
Catalogue: rt-def-fourier-deligne-transform. -/
theorem not_exists_nontrivialCharacterSheaf_const_two :
    ¬ ∃ L : model.NontrivialCharacterSheaf (Fin 2),
      L.obj = (⟨(1, fun _ => 2)⟩ : Discrete (Model (Fin 2))) := by
  rintro ⟨L, h⟩
  have e := Discrete.eq_of_hom L.zeroIso.hom
  rw [h] at e
  have h2 := congrFun (congrArg _root_.Prod.snd e) PUnit.unit
  change (2 : ℚ) = 1 at h2
  norm_num at h2

end CategoryTheory.ShriekSheafFormalism

