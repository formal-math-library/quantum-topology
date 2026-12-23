/-
The operations on framed circles in a bicategory with fully dual data.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Slides
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.StateTwists
import Canon.Lemmas.CobordismLow.FramedFrobenius
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.IntPowers
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.ScalarExchange
import Canon.Lemmas.CobordismLow.SlidPowers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorComposites

/-!
# The framed Frobenius structure of fully dual data

The powers of the twists of a strand and of their partners on the dual form powers which slide
off the evaluation. Their circles, with the operations of the two adjunctions, satisfy
all the laws of a rotating commutative Frobenius structure which hold in genus zero; the law of
full rotation and the exchange of the loops of a handle are left as hypotheses here.

## Main definitions

* `CobordismLow.gridPowers`: pairs of powers.
* `CobordismLow.FullyDualData.circlePowers`: the powers sliding off the evaluation, pairs of
  `strandPowers` and `partnerPowers`.
* `CobordismLow.FullyDualData.frobeniusOfTurns`: the structure.

## Main results

* `CobordismLow.gridPowers_exchange`: actions on the two sides of the evaluation commute.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (W : IntPowers a) (V : IntPowers b)

/-- A power on each of two factors. -/
abbrev gridPow (i : ℤ × ℤ) : tensorObj a b ⟶ tensorObj a b :=
  tensorHom (W.pow i.1) (V.pow i.2)

/-- An isomorphism with a power, on the object alone. -/
abbrev gridLetter {f : a ⟶ a} {i : ℤ} (χ : f ≅ W.pow i) :
    tensorHom f (𝟙 b) ≅ gridPow W V (i, 0) :=
  tensorIso χ V.zero.symm

/-- Pairs of powers add. -/
def gridAdd {i j k : ℤ × ℤ} (h : i + j = k) : gridPow W V i ≫ gridPow W V j ≅ gridPow W V k :=
  tensorComp _ _ _ _ ≪≫ tensorIso (W.add (congrArg Prod.fst h)) (V.add (congrArg Prod.snd h))

/-- The comparison of pairs of powers, unfolded. -/
theorem gridAdd_hom {i j k : ℤ × ℤ} (h : i + j = k) : (gridAdd W V h).hom =
    (tensorComp (W.pow i.1) (V.pow i.2) (W.pow j.1) (V.pow j.2)).hom ≫
      tensorHom₂ (W.add (congrArg Prod.fst h)).hom (V.add (congrArg Prod.snd h)).hom :=
  rfl

/-- The inverse comparison of pairs of powers, unfolded. -/
theorem gridAdd_inv {i j k : ℤ × ℤ} (h : i + j = k) : (gridAdd W V h).inv =
    tensorHom₂ (W.add (congrArg Prod.fst h)).inv (V.add (congrArg Prod.snd h)).inv ≫
      (tensorComp (W.pow i.1) (V.pow i.2) (W.pow j.1) (V.pow j.2)).inv :=
  rfl

/-- A tensor product of 2-morphisms passes the tensorator on the left. -/
theorem tensorHom₂_whiskerRight_tensorComp {a₁ a₂ a₃ b₁ b₂ b₃ : M} {f f' : a₁ ⟶ a₂}
    {g g' : b₁ ⟶ b₂} (η : f ⟶ f') (θ : g ⟶ g') (k : a₂ ⟶ a₃) (l : b₂ ⟶ b₃) :
    tensorHom₂ η θ ▷ tensorHom k l ≫ (tensorComp f' g' k l).hom =
      (tensorComp f g k l).hom ≫ tensorHom₂ (η ▷ k) (θ ▷ l) := by
  simpa only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id,
    Category.id_comp] using HomFunctor.tensorComp_natural η θ (𝟙 k) (𝟙 l)

/-- A tensor product of 2-morphisms passes the tensorator on the right. -/
theorem whiskerLeft_tensorHom₂_tensorComp {a₁ a₂ a₃ b₁ b₂ b₃ : M} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂)
    {k k' : a₂ ⟶ a₃} {l l' : b₂ ⟶ b₃} (η : k ⟶ k') (θ : l ⟶ l') :
    tensorHom f g ◁ tensorHom₂ η θ ≫ (tensorComp f g k' l').hom =
      (tensorComp f g k l).hom ≫ tensorHom₂ (f ◁ η) (g ◁ θ) := by
  simpa only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] using HomFunctor.tensorComp_natural (𝟙 f) (𝟙 g) η θ

/-- Pairs of powers add associatively. -/
theorem gridAdd_assoc {i j k ij jk s : ℤ × ℤ} (h₁ : i + j = ij) (h₂ : ij + k = s) (h₃ : j + k = jk)
    (h₄ : i + jk = s) :
    (gridAdd W V h₁).hom ▷ gridPow W V k ≫ (gridAdd W V h₂).hom =
      (α_ _ _ _).hom ≫ gridPow W V i ◁ (gridAdd W V h₃).hom ≫ (gridAdd W V h₄).hom := by
  simp only [gridAdd_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% tensorHom₂_whiskerRight_tensorComp (W.add _).hom (V.add _).hom,
    reassoc_of% whiskerLeft_tensorHom₂_tensorComp _ _ (W.add _).hom (V.add _).hom,
    reassoc_of% tensorComp_assoc]
  simp only [← HomFunctor.tensorHom₂_comp]
  rw [W.add_assoc (congrArg Prod.fst h₁) (congrArg Prod.fst h₂) (congrArg Prod.fst h₃)
      (congrArg Prod.fst h₄),
    V.add_assoc (congrArg Prod.snd h₁) (congrArg Prod.snd h₂) (congrArg Prod.snd h₃)
      (congrArg Prod.snd h₄), Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- The pair of powers zero is the identity. -/
def gridZero : gridPow W V 0 ≅ 𝟙 (tensorObj a b) :=
  tensorIso W.zero V.zero ≪≫ tensorId a b

/-- The comparison of the pair of powers zero, unfolded. -/
theorem gridZero_hom :
    (gridZero W V).hom = tensorHom₂ W.zero.hom V.zero.hom ≫ (tensorId a b).hom :=
  rfl

/-- The pair of powers zero is neutral in front. -/
theorem gridAdd_zero_left (i : ℤ × ℤ) :
    (gridAdd W V (zero_add i)).hom = (gridZero W V).hom ▷ gridPow W V i ≫ (λ_ _).hom := by
  rw [gridAdd_hom, gridZero_hom, comp_whiskerRight, Category.assoc]
  rw [W.zero_add, V.zero_add, HomFunctor.tensorHom₂_comp,
    ← reassoc_of% tensorHom₂_whiskerRight_tensorComp]
  congr 1
  have e : tensorHom₂ (λ_ (W.pow i.1)).hom (λ_ (V.pow i.2)).hom = _ :=
    SymmetricMonoidalBicategoryData.tensor.map₂_left_unitor (W.pow i.1 ×ₘ V.pow i.2)
  rw [e]
  simp

/-- The pair of powers zero is neutral behind. -/
theorem gridAdd_zero_right (i : ℤ × ℤ) :
    (gridAdd W V (add_zero i)).hom = gridPow W V i ◁ (gridZero W V).hom ≫ (ρ_ _).hom := by
  rw [gridAdd_hom, gridZero_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [W.add_zero, V.add_zero, HomFunctor.tensorHom₂_comp,
    ← reassoc_of% whiskerLeft_tensorHom₂_tensorComp]
  congr 1
  have e : tensorHom₂ (ρ_ (W.pow i.1)).hom (ρ_ (V.pow i.2)).hom = _ :=
    SymmetricMonoidalBicategoryData.tensor.map₂_right_unitor (W.pow i.1 ×ₘ V.pow i.2)
  rw [e]
  simp

/-- The diagonal pairs of powers. -/
def diagPowers : IntPowers (tensorObj a b) where
  pow k := gridPow W V (k, k)
  add h := gridAdd W V (by simp [h])
  add_assoc _ _ _ _ := gridAdd_assoc W V _ _ _ _
  zero := gridZero W V
  zero_add k := gridAdd_zero_left W V (k, k)
  add_zero k := gridAdd_zero_right W V (k, k)

/-- Pairs of powers with multiplicative slides of the diagonal off a 1-morphism. -/
def gridPowers {ev : tensorObj a b ⟶ (unit : M)} (φ : ∀ k, gridPow W V (k, k) ≫ ev ≅ ev)
    (hφ : ∀ {k l m : ℤ} (h : k + l = m), ((diagPowers W V).add h).hom ▷ ev ≫ (φ m).hom =
      (α_ _ _ _).hom ≫ gridPow W V (k, k) ◁ (φ l).hom ≫ (φ k).hom) : SlidPowers ev where
  pow := gridPow W V
  add := gridAdd W V
  add_assoc := gridAdd_assoc W V
  zero := gridZero W V
  zero_add := gridAdd_zero_left W V
  add_zero := gridAdd_zero_right W V
  slide := φ
  slide_add h := hφ (congrArg Prod.fst h)

/-- Actions on the two sides of the evaluation of a dual pair, landing in powers of the two
factors, commute. -/
theorem gridPowers_exchange (d : DualData a) (V : IntPowers d.dual)
    {φ : ∀ k, gridPow W V (k, k) ≫ d.ev ≅ d.ev}
    (hφ : ∀ {k l m : ℤ} (h : k + l = m), ((diagPowers W V).add h).hom ▷ d.ev ≫ (φ m).hom =
      (α_ _ _ _).hom ≫ gridPow W V (k, k) ◁ (φ l).hom ≫ (φ k).hom)
    {p n : ℤ} {u v : (unit : M) ⟶ unit}
    (f : d.ev ≫ u ⟶ (gridPowers W V φ hφ).pow (p, 0) ≫ d.ev)
    (g : d.ev ≫ v ⟶ (gridPowers W V φ hφ).pow (0, n) ≫ d.ev) :
    𝟙 (d.ev ≫ u ≫ v) ⊗≫ f ▷ v ⊗≫ (gridPowers W V φ hφ).pow (p, 0) ◁ g ⊗≫
        ((gridPowers W V φ hφ).swap (p, 0) (0, n)).hom ▷ d.ev ⊗≫
          𝟙 ((gridPowers W V φ hφ).pow (0, n) ≫ (gridPowers W V φ hφ).pow (p, 0) ≫ d.ev) =
      d.ev ◁ (endUnitBraiding u v).hom ⊗≫ g ▷ u ⊗≫ (gridPowers W V φ hφ).pow (0, n) ◁ f ⊗≫
        𝟙 ((gridPowers W V φ hφ).pow (0, n) ≫ (gridPowers W V φ hφ).pow (p, 0) ≫ d.ev) := by
  refine evaluation_exchange d (x := W.pow p) (y := V.pow n) (tensorIso (Iso.refl _) V.zero)
    (tensorIso W.zero (Iso.refl _)) _ ?_ f g
  have h : ((p, 0) : ℤ × ℤ) + (0, n) = (p, n) := by simp
  have h' : ((0, n) : ℤ × ℤ) + (p, 0) = (p, n) := by simp
  refine (cancel_mono ((gridPowers W V φ hφ).add h').hom).1
    ((SlidPowers.swap_add _ h h').trans ?_)
  change (gridAdd W V h).hom = (gridPow W V (p, 0) ◁ tensorHom₂ W.zero.hom (𝟙 (V.pow n)) ≫
    tensorHom₂ (𝟙 (W.pow p)) V.zero.hom ▷ tensorHom (𝟙 a) (V.pow n) ≫
    ((tensorComp (W.pow p) (𝟙 d.dual) (𝟙 a) (V.pow n)).hom ≫
      tensorHom₂ ((ρ_ (W.pow p)).hom ≫ (λ_ (W.pow p)).inv)
        ((λ_ (V.pow n)).hom ≫ (ρ_ (V.pow n)).inv) ≫
      (tensorComp (𝟙 a) (V.pow n) (W.pow p) (𝟙 d.dual)).inv) ≫
    tensorHom (𝟙 a) (V.pow n) ◁ tensorHom₂ (𝟙 (W.pow p)) V.zero.inv ≫
    tensorHom₂ W.zero.inv (𝟙 (V.pow n)) ▷ gridPow W V (p, 0)) ≫ (gridAdd W V h').hom
  simp only [gridAdd_hom, Category.assoc]
  rw [W.add_zero, W.zero_add, V.zero_add, V.add_zero,
    reassoc_of% tensorHom₂_whiskerRight_tensorComp W.zero.inv (𝟙 _),
    ← HomFunctor.tensorHom₂_comp,
    reassoc_of% whiskerLeft_tensorHom₂_tensorComp (𝟙 a) (V.pow n) (𝟙 _) V.zero.inv,
    ← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id_assoc, ← HomFunctor.tensorHom₂_comp,
    reassoc_of% tensorHom₂_whiskerRight_tensorComp (𝟙 (W.pow p)) V.zero.hom,
    reassoc_of% whiskerLeft_tensorHom₂_tensorComp (W.pow p) (V.pow 0) W.zero.hom (𝟙 _),
    ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

namespace FullyDualData

variable (D : FullyDualData M)

/-- The partners on the dual of the powers of the twists slide with them off the evaluation,
multiplicatively. -/
theorem exists_partnerPowers : ∃ (V : IntPowers D.minus)
    (φ : ∀ k, gridPow D.strandPowers V (k, k) ≫ D.ev ≅ D.ev),
      ∀ {k l m : ℤ} (h : k + l = m),
        ((diagPowers D.strandPowers V).add h).hom ▷ D.ev ≫ (φ m).hom =
          (α_ _ _ _).hom ≫ gridPow D.strandPowers V (k, k) ◁ (φ l).hom ≫ (φ k).hom := by
  obtain ⟨u⟩ := D.nonempty_serre_comp_serreInv
  obtain ⟨c⟩ := D.nonempty_serreInv_comp_serre
  obtain ⟨i⟩ := D.nonempty_strandRight_iso_serre
  obtain ⟨g, g', ⟨gu⟩, ⟨gc⟩, ⟨κ⟩, -⟩ :=
    exists_slide D.dualData (f := D.serre) (f' := D.serreInv) ⟨u⟩ ⟨c⟩
  obtain ⟨V, ⟨v⟩, -⟩ := IntPowers.exists_of_weakInverse ⟨gu.symm, gc⟩
  exact ⟨V, (diagPowers D.strandPowers V).exists_slide
    (whiskerRightIso (tensorIso (D.strandChartRight.symm ≪≫ i) v) D.ev ≪≫ κ)⟩

/-- The powers on the dual sliding with the powers of the twists. -/
def partnerPowers : IntPowers D.minus :=
  D.exists_partnerPowers.choose

/-- The diagonal powers slide off the evaluation. -/
def partnerSlide (k : ℤ) : gridPow D.strandPowers D.partnerPowers (k, k) ≫ D.ev ≅ D.ev :=
  D.exists_partnerPowers.choose_spec.choose k

/-- The slides of the diagonal powers are multiplicative. -/
theorem partnerSlide_add {k l m : ℤ} (h : k + l = m) :
    ((diagPowers D.strandPowers D.partnerPowers).add h).hom ▷ D.ev ≫ (D.partnerSlide m).hom =
      (α_ _ _ _).hom ≫ gridPow D.strandPowers D.partnerPowers (k, k) ◁ (D.partnerSlide l).hom ≫
        (D.partnerSlide k).hom :=
  D.exists_partnerPowers.choose_spec.choose_spec h

/-- The powers sliding off the evaluation: pairs of powers of the twists and of their partners. -/
def circlePowers : SlidPowers D.ev :=
  gridPowers D.strandPowers D.partnerPowers D.partnerSlide D.partnerSlide_add

/-- The powers of the twists are the powers of the Serre automorphism. -/
theorem nonempty_strandPowers_pow_iso (q : ℤ) :
    Nonempty (D.strandPowers.pow q ≅ D.serrePow q) := by
  obtain ⟨u⟩ := D.nonempty_serre_comp_serreInv
  obtain ⟨c⟩ := D.nonempty_serreInv_comp_serre
  obtain ⟨i⟩ := D.nonempty_strandRight_iso_serre
  exact nonempty_iso_powOf (P := D.strandPowers.pow) ⟨D.strandPowers.zero⟩
    (fun _ => ⟨D.strandPowers.add rfl⟩) ⟨u⟩ ⟨c⟩ ⟨D.strandChartRight.symm ≪≫ i⟩ q

/-- The powers on the object alone are the powers of the Serre automorphism. -/
theorem nonempty_circlePowers_pow_iso (q : ℤ) :
    Nonempty (D.circlePowers.pow (q, 0) ≅ tensorHom (D.serrePow q) (𝟙 D.minus)) := by
  obtain ⟨i⟩ := D.nonempty_strandPowers_pow_iso q
  exact ⟨tensorIso i D.partnerPowers.zero⟩

/-- The diagonal powers restrict on the object to the powers of the Serre automorphism. -/
theorem exists_circlePowers_diag_iso (q : ℤ) :
    ∃ g, Nonempty (D.circlePowers.pow (q, q) ≅ tensorHom (D.serrePow q) g) := by
  obtain ⟨i⟩ := D.nonempty_strandPowers_pow_iso q
  exact ⟨D.partnerPowers.pow q, ⟨tensorIso i (Iso.refl _)⟩⟩

/-- The left adjoint is the coevaluation followed by the power minus one. -/
def evLeftPower : D.evLeft ≅ D.coev ≫ D.circlePowers.pow (-1, 0) :=
  D.stateTwistLeft ≪≫
    whiskerLeftIso D.coev (tensorIso D.strandChartLeft D.partnerPowers.zero.symm)

/-- The right adjoint is the coevaluation followed by the power one. -/
def evRightPower : D.evRight ≅ D.coev ≫ D.circlePowers.pow (1, 0) :=
  D.stateTwistRight ≪≫
    whiskerLeftIso D.coev (tensorIso D.strandChartRight D.partnerPowers.zero.symm)

/-- The left adjoint followed by the power two is the right adjoint, through the powers on the
coevaluation. -/
def circlePowersRight : D.evLeft ≫ D.circlePowers.pow (2, 0) ≅ D.evRight :=
  whiskerRightIso D.evLeftPower _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso D.coev
      (D.circlePowers.add (show ((-1, 0) : ℤ × ℤ) + (2, 0) = (1, 0) by simp)) ≪≫
    D.evRightPower.symm

/-- Actions on the two sides of the evaluation, landing in the powers of the two factors,
commute. -/
theorem circlePowers_exchange {p n : ℤ} {u v : (unit : M) ⟶ unit}
    (f : D.ev ≫ u ⟶ D.circlePowers.pow (p, 0) ≫ D.ev)
    (g : D.ev ≫ v ⟶ D.circlePowers.pow (0, n) ≫ D.ev) :
    𝟙 (D.ev ≫ u ≫ v) ⊗≫ f ▷ v ⊗≫ D.circlePowers.pow (p, 0) ◁ g ⊗≫
        (D.circlePowers.swap (p, 0) (0, n)).hom ▷ D.ev ⊗≫
          𝟙 (D.circlePowers.pow (0, n) ≫ D.circlePowers.pow (p, 0) ≫ D.ev) =
      D.ev ◁ (endUnitBraiding u v).hom ⊗≫ g ▷ u ⊗≫ D.circlePowers.pow (0, n) ◁ f ⊗≫
        𝟙 (D.circlePowers.pow (0, n) ≫ D.circlePowers.pow (p, 0) ≫ D.ev) :=
  gridPowers_exchange D.strandPowers D.dualData D.partnerPowers D.partnerSlide_add f g

/-- The rotation of a circle. -/
def circleRot (q : ℤ) : Aut (D.circlePowers.circle D.adjLeft q) where
  hom := D.circlePowers.rotate D.adjLeft 1 q
  inv := D.circlePowers.rotate D.adjLeft (-1) q
  hom_inv_id := by rw [SlidPowers.rotate_rotate, neg_add_cancel, SlidPowers.rotate_zero]
  inv_hom_id := by rw [SlidPowers.rotate_rotate, add_neg_cancel, SlidPowers.rotate_zero]

/-- A power of the rotation is the rotation by as many steps. -/
theorem circleRot_zpow (q k : ℤ) :
    (D.circleRot q ^ k).hom = D.circlePowers.rotate D.adjLeft k q := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, SlidPowers.rotate_zero]; rfl
  | succ n ih =>
    rw [zpow_add_one]
    change (D.circleRot q).hom ≫ (D.circleRot q ^ (n : ℤ)).hom = _
    rw [ih]
    exact D.circlePowers.rotate_rotate D.adjLeft 1 n q
  | pred n ih =>
    rw [zpow_sub_one]
    change (D.circleRot q).inv ≫ (D.circleRot q ^ (-(n : ℤ))).hom = _
    rw [ih]
    exact D.circlePowers.rotate_rotate D.adjLeft (-1) _ q

/-- The circles of fully dual data with their operations, given the law of full rotation and the
exchange of the loops of a handle. -/
def frobeniusOfTurns
    (full : ∀ q : ℤ, D.circlePowers.rotate D.adjLeft (q - 1) q = 𝟙 _)
    (turn : ∀ a b : ℤ,
      D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
          (show a + 1 + (1 - a) = 2 by ring) ≫
          D.circlePowers.rotate D.adjLeft (b + 1) (a + 1) ▷
            D.circlePowers.circle D.adjLeft (1 - a) ≫
          D.circlePowers.mul D.adjLeft (show a + 1 + (1 - a) = 2 by ring) =
        D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight
            (show b + 1 + (1 - b) = 2 by ring) ≫
          D.circlePowers.rotate D.adjLeft (-a + 1) (b + 1) ▷
            D.circlePowers.circle D.adjLeft (1 - b) ≫
          D.circlePowers.mul D.adjLeft (show b + 1 + (1 - b) = 2 by ring)) :
    FramedFrobenius ((unit : M) ⟶ unit) where
  X := D.circlePowers.circle D.adjLeft
  rot := D.circleRot
  rot_zpow_eq_one q := Iso.ext ((D.circleRot_zpow q (q - 1)).trans (full q))
  mul h := D.circlePowers.mul D.adjLeft h
  rot_mul h := D.circlePowers.rotate_mul D.adjLeft h 1
  mul_assoc h₁ h₂ h₃ h₄ := D.circlePowers.mul_assoc D.adjLeft h₁ h₂ h₃ h₄
  mul_comm {p q s} h h' := by
    rw [circleRot_zpow]
    exact D.circlePowers.mul_comm D.adjLeft endUnitBraiding D.circlePowers_exchange h h'
  one := D.circlePowers.one D.adjLeft
  counit := D.circlePowers.counit D.adjLeft D.adjRight D.circlePowersRight
  pair h := D.circlePowers.pair D.adjLeft D.adjRight D.circlePowersRight h
  cap_mul q := D.circlePowers.one_mul D.adjLeft q
  snake h h' := D.circlePowers.snake D.adjLeft D.adjRight D.circlePowersRight h h'
  frobenius h h' hl hr :=
    D.circlePowers.frobenius D.adjLeft D.adjRight D.circlePowersRight h h' hl hr
  turn a b := by rw [circleRot_zpow, circleRot_zpow]; exact turn a b

end FullyDualData

end CobordismLow
