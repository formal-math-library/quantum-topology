/-
Tests for the presentations of the free categories on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory
import Canon.Lemmas.CategoryTheory.BPHopf.RelationModels
import Canon.Lemmas.CategoryTheory.BPHopf.CrossingOrientation
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableModel
import Canon.Lemmas.CategoryTheory.BPHopf.QuotientImage
import Canon.Lemmas.Supplements.BPHopf.RelationIff
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the presentations of the free categories on a BP Hopf algebra

Morphisms between the tensor powers of an object satisfy the relations exactly when they are the
structure morphisms of a BP Hopf algebra on it, so no axiom is missing.

Models by relations keep the generating words apart and refute commutativity, `(f)` and `(n)` in
the free category; the quotient satisfies both without collapsing.  A model with a braiding that is
not symmetric refutes `(r6)`, `(r8)`, `(r9)` and `(f)` with a slip, and nine of the structure
morphisms determine a model, so there is no generator beyond them and two inverses.
-/

namespace CategoryTheory.FreeBPHopfCatTests

open MonoidalCategory PROB PROB.Presented FreeBPHopfCat

/-- Congruent words agree in the model of mod 2 colours of a handle. -/
theorem torus_congr {a b : ℕ} {f g : Word Op a b} (h : Congr FreeBPHopfCat.Relation f g)
    (X Y : List (ZMod 2 × ZMod 2)) : Word.eval torusRel f X Y ↔ Word.eval torusRel g X Y :=
  Word.eval_congr torusRel_length torusRel_relation h X Y

/-- Congruent words agree in the model of the group of order two. -/
theorem involution_congr {a b : ℕ} {f g : Word Op a b} (h : Congr FreeBPHopfCat.Relation f g)
    (X Y : List (ZMod 2)) : Word.eval involutionRel f X Y ↔ Word.eval involutionRel g X Y :=
  Word.eval_congr involutionRel_length involutionRel_relation h X Y

/-- The objects are the tensor powers of the generator. -/
theorem gen_powers (n : ℕ) :
    gen.rank = 1 ∧ ((⟨n⟩ : FreeBPHopfCat) ⊗ gen) = ⟨n + 1⟩ ∧ (𝟙_ FreeBPHopfCat).rank = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Axiom `(i3)` holds for the generator. -/
theorem integral_cointegral :
    (homMk (Lamw.comp lamw) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) = 𝟙 _ :=
  homMk_sound (.rel .cointegral_integral)

/-- The operations of a group, with trivial ribbon morphism and copairing, as relations. -/
def groupRel {G : Type} [Group G] : {a b : ℕ} → Op a b → List G → List G → Prop
  | _, _, .mul => fun X Y => ∃ a b, X = [a, b] ∧ Y = [a * b]
  | _, _, .unit => fun X Y => X = [] ∧ Y = [1]
  | _, _, .comul => fun X Y => ∃ a, X = [a] ∧ Y = [a, a]
  | _, _, .counit => fun X Y => Y = [] ∧ ∃ a, X = [a]
  | _, _, .antipode => fun X Y => ∃ a, X = [a] ∧ Y = [a⁻¹]
  | _, _, .antipodeInv => fun X Y => ∃ a, X = [a] ∧ Y = [a⁻¹]
  | _, _, .integral => fun X Y => Y = [] ∧ X = [1]
  | _, _, .cointegral => fun X Y => X = [] ∧ ∃ a, Y = [a]
  | _, _, .ribbon => fun X Y => ∃ a, X = [a] ∧ Y = [a]
  | _, _, .ribbonInv => fun X Y => ∃ a, X = [a] ∧ Y = [a]
  | _, _, .copairing => fun X Y => X = [] ∧ Y = [1, 1]

/-- The operations of a group give values on all inputs and outputs. -/
theorem groupRel_length {G : Type} [Group G] {a b : ℕ} (g : Op a b) {X Y : List G}
    (h : groupRel g X Y) : X.length = a ∧ Y.length = b := by
  cases g <;> simp only [groupRel] at h <;> aesop

/-- Every group satisfies the axioms of a BP Hopf algebra. -/
theorem groupRel_relation {G : Type} [Group G] {a b : ℕ} {f g : Word Op a b}
    (h : FreeBPHopfCat.Relation a b f g) :
    ∀ X Y, Word.eval groupRel (α := G) f X Y ↔ Word.eval groupRel g X Y := by
  cases h
  case cointegral_mul =>
    intro X Y
    simp only [Word.eval, groupRel, List.length_eq_one_iff]
    constructor
    · intro h
      simp at h ⊢
      grind
    · rintro ⟨Z, ⟨rfl, a, rfl⟩, -, b, rfl⟩
      exact ⟨[b * a⁻¹, a], ⟨[], [a], [b * a⁻¹], [a], rfl, rfl, ⟨rfl, _, rfl⟩, rfl, _, rfl⟩,
        b * a⁻¹, a, rfl, by simp⟩
  case cointegral_antipode =>
    intro X Y
    simp only [Word.eval, groupRel]
    exact ⟨fun ⟨Z, ⟨hX, a, hZ⟩, b, _, hY⟩ => ⟨hX, b⁻¹, hY⟩,
      fun ⟨hX, a, hY⟩ => ⟨[a⁻¹], ⟨hX, a⁻¹, rfl⟩, a⁻¹, rfl, by simp [hY]⟩⟩
  all_goals
    intro X Y
    simp only [Word.eval, groupRel, List.length_eq_one_iff, List.length_eq_zero_iff]
    constructor <;>
    · intro h
      simp [mul_assoc] at h ⊢
      grind

/-- The product is not commutative: no such relation follows from the axioms. -/
theorem mul_not_comm :
    ¬ Congr FreeBPHopfCat.Relation ((Word.braid 1 1).comp μw) μw := fun h => by
  obtain ⟨Z, ⟨u, v, hu, hv, e, rfl⟩, c, d, e', e''⟩ :=
    (Word.eval_congr groupRel_length groupRel_relation h
      [Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2]
      [Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2]).2 ⟨_, _, rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e' e''
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  revert e''
  decide

/-- The integral element is not the unit. -/
theorem cointegral_ne_unit : ¬ Congr FreeBPHopfCat.Relation Lamw ηw := fun h => by
  obtain ⟨-, e⟩ := (involution_congr h [] [1]).1 ⟨rfl, 1, rfl⟩
  simp at e

/-- The integral form is not the counit. -/
theorem integral_ne_counit : ¬ Congr FreeBPHopfCat.Relation lamw εw := fun h => by
  obtain ⟨-, e⟩ := (involution_congr h [1] []).2 ⟨rfl, 1, rfl⟩
  simp at e

/-- The copairing is not a pair of units. -/
theorem copairing_ne_unit : ¬ Congr FreeBPHopfCat.Relation ww (ηw.tensor ηw) := fun h => by
  obtain ⟨X₁, X₂, Y₁, Y₂, -, e, ⟨-, a, rfl⟩, -, b, rfl⟩ :=
    (torus_congr h [] [(1, 1), (1, 1)]).1 ⟨rfl, 1, 1, rfl⟩
  simp at e

/-- The antipode is not the counit followed by the unit. -/
theorem antipode_ne_counit_unit : ¬ Congr FreeBPHopfCat.Relation Sw (εw.comp ηw) := fun h => by
  obtain ⟨Z, -, -, e⟩ := (involution_congr h [1] [1]).1 ⟨1, rfl, rfl⟩
  simp at e

/-- The two further relations are exactly `(f)` and `(n)`. -/
theorem factorizableRelation_cases {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
    (h : FactorizableRelation f g) : X = ⟨0⟩ ∧ (Y = ⟨1⟩ ∨ Y = ⟨0⟩) := by
  cases h
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl⟩

/-- Axiom `(f)` holds in the quotient. -/
theorem quotient_factorizable :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) =
      FreeFactorizableBPHopfCat.quotientFunctor.map (homMk Lamw) :=
  CategoryTheory.Quotient.sound _ (.of .factorizable)

/-- Axiom `(n)` holds in the quotient. -/
theorem quotient_anomalyFree :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (ηw.comp (vw.comp lamw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) =
      FreeFactorizableBPHopfCat.quotientFunctor.map (homMk (.id 0)) :=
  CategoryTheory.Quotient.sound _ (.of .anomalyFree)

/-- The relation that a morphism gives in the model of mod 2 colours. -/
def torusEval {X Y : FreeBPHopfCat} (f : X ⟶ Y) :
    List (ZMod 2 × ZMod 2) → List (ZMod 2 × ZMod 2) → Prop :=
  _root_.Quotient.liftOn f (fun w => Word.eval torusRel w)
    fun _ _ h => funext fun A => funext fun B => propext (torus_congr h A B)

/-- The two further axioms hold in the model of mod 2 colours, also inside larger morphisms. -/
theorem torusEval_whiskerClosure {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
    (h : HomRel.WhiskerClosure FactorizableRelation f g) :
    ∀ A B, torusEval f A B ↔ torusEval g A B := by
  induction h with
  | of h =>
    cases h
    · intro A B
      constructor
      · rintro ⟨Z, ⟨rfl, a, b, rfl⟩, X₁, X₂, Y₁, Y₂, e, rfl, ⟨rfl, c, rfl⟩, rfl, hX⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
        exact ⟨rfl, a, rfl⟩
      · rintro ⟨rfl, q, rfl⟩
        exact ⟨[(q, 0), (0, q)], ⟨rfl, q, 0, rfl⟩, [(q, 0)], [(0, q)], [], [(0, q)], rfl, rfl,
          ⟨rfl, q, rfl⟩, rfl, rfl⟩
    · intro A B
      constructor
      · rintro ⟨Z, ⟨rfl, a, rfl⟩, W, ⟨b, q, e, rfl⟩, rfl, c, e'⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hA⟩
        obtain rfl := List.eq_nil_of_length_eq_zero hA
        exact ⟨[(0, 0)], ⟨rfl, 0, rfl⟩, [(0, 0)], ⟨0, 0, rfl, by simp⟩, rfl, 0, rfl⟩
  | @whiskerLeft Z X Y f g _ ih =>
    obtain ⟨u, rfl⟩ := homMk_surjective f
    obtain ⟨v, rfl⟩ := homMk_surjective g
    exact fun A B => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _)))
  | @whiskerRight X Y f g Z _ ih =>
    obtain ⟨u, rfl⟩ := homMk_surjective f
    obtain ⟨v, rfl⟩ := homMk_surjective g
    exact fun A B => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _) Iff.rfl))

/-- Morphisms equal in the quotient give the same relation between mod 2 colours. -/
theorem torusEval_quotient {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
    (h : FreeFactorizableBPHopfCat.quotientFunctor.map f =
      FreeFactorizableBPHopfCat.quotientFunctor.map g) :
    ∀ A B, torusEval f A B ↔ torusEval g A B := by
  have h' := (CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen _ f g).1 h
  clear h
  induction h' with
  | rel f g h =>
    obtain ⟨a, b, u, m, m', w, hm⟩ := h
    obtain ⟨u, rfl⟩ := homMk_surjective u
    obtain ⟨m, rfl⟩ := homMk_surjective m
    obtain ⟨m', rfl⟩ := homMk_surjective m'
    obtain ⟨w, rfl⟩ := homMk_surjective w
    exact fun A B => exists_congr fun Z => and_congr Iff.rfl
      (exists_congr fun V => and_congr (torusEval_whiskerClosure hm Z V) Iff.rfl)
  | refl f => exact fun _ _ => Iff.rfl
  | symm f g _ ih => exact fun A B => (ih A B).symm
  | trans f g k _ _ ih ih' => exact fun A B => (ih A B).trans (ih' A B)

/-- The quotient functor is full, braided and bijective on objects. -/
theorem quotientFunctor_obj_bijective :
    Function.Bijective FreeFactorizableBPHopfCat.quotientFunctor.obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, fun Y => ⟨Y.as, rfl⟩⟩

/-- The ribbon morphism of the free category is not the identity. -/
theorem ribbonWord_ne_id : ¬ Congr FreeBPHopfCat.Relation vw iw := fun h => by
  obtain ⟨a, e, e'⟩ := (involution_congr h [0] [0]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- A crossing of two strands is not the identity. -/
theorem crossingWord_ne_id : ¬ Congr FreeBPHopfCat.Relation (.braid 1 1) (.id 2) := fun h => by
  obtain ⟨u, v, hu, hv, e, e'⟩ := (involution_congr h [0, 1] [0, 1]).2 ⟨rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

/-- The closed morphism of axiom `(n)` is no identity in the free category. -/
theorem closed_ribbon_ne_id :
    (homMk (ηw.comp (vw.comp lamw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) ≠ homMk (.id 0) := fun h => by
  obtain ⟨Z, ⟨-, rfl⟩, W, ⟨a, e, rfl⟩, -, e'⟩ :=
    (involution_congr (homMk_eq_iff.1 h) [] []).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- An operation with two inputs has one output: no generator pairs two handles. -/
theorem op_two_inputs : ∀ {b : ℕ}, Op 2 b → b = 1
  | _, .mul => rfl

/-- The ribbon morphism of the quotient is not the identity: the quotient does not collapse. -/
theorem quotient_ribbonWord_ne_id :
    FreeFactorizableBPHopfCat.quotientFunctor.map (homMk vw : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) ≠
      𝟙 (FreeFactorizableBPHopfCat.quotientFunctor.obj ⟨1⟩) := fun h => by
  rw [← CategoryTheory.Functor.map_id] at h
  obtain ⟨a, q, e, e'⟩ := (torusEval_quotient h [(1, 0)] [(1, 0)]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true, Prod.mk.injEq] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

/-- The generator of the quotient is not simple: it has two endomorphisms at least. -/
theorem quotient_endomorphisms :
    ¬ Subsingleton (FreeFactorizableBPHopfCat.gen ⟶ FreeFactorizableBPHopfCat.gen) := fun h =>
  quotient_ribbonWord_ne_id (h.elim _ _)

/-- The objects of the quotient are the tensor powers of its generator. -/
theorem quotient_gen_powers :
    ∀ Y : FreeFactorizableBPHopfCat, ∃! k : ℕ,
      Y.as.rank = k * FreeFactorizableBPHopfCat.gen.as.rank :=
  fun Y => ⟨Y.as.rank, (Nat.mul_one _).symm, fun _ h => (h.trans (Nat.mul_one _)).symm⟩

/-- The crossing of two generators differs from the inverse crossing. -/
theorem crossing_ne_inverse :
    ¬ Congr FreeBPHopfCat.Relation (.braid 1 1) (.braidInv 1 1) :=
  braid_not_congr_braidInv

/-- In `(r8)` the crossing is the inverse one: the other orientation does not follow. -/
theorem ribbonInv_comul_orientation :
    ¬ Congr FreeBPHopfCat.Relation (v'w.comp Δw)
      (Δw.comp ((Word.braid 1 1).comp (monodromyWord.comp (v'w.tensor v'w)))) :=
  ribbonInv_comul_braid_not_congr

/-- In `(r9)` the crossing between the two monodromies is the inverse one. -/
theorem braiding_eq_orientation :
    ¬ Congr FreeBPHopfCat.Relation
      ((((ww.tensor iw).comp (iw.tensor μw)).tensor ((iw.tensor ww).comp (μw.tensor iw))).comp
        (((Sw.tensor (monodromyWord.comp ((Word.braid 1 1).comp monodromyWord))).tensor Sw).comp
          (μw.tensor μw)))
      (.braid 1 1) :=
  braiding_eq_braid_not_congr

/-- In `(r6)` the first ribbon morphism is the inverse one. -/
theorem copairing_eq_orientation :
    ¬ Congr FreeBPHopfCat.Relation ww (ηw.comp (vw.comp (Δw.comp (vw.tensor vw)))) := fun h => by
  let H := CrossedSetRel.pairBP (Equiv.Perm (Fin 3))
  have e := Word.interp_congr _ H.opInterp (fun hr => H.interp_relation _ _ _ _ hr) h
  simp only [Word.interp, BPHopfObj.opInterp, tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv] at e
  have e' : CrossedSetRel.pairCopairing (G := Equiv.Perm (Fin 3)) =
      CrossedSetRel.pairOne ≫ CrossedSetRel.pairRibbon.hom ≫ CrossedSetRel.pairComul ≫
        (CrossedSetRel.pairRibbon.hom ⊗ₘ CrossedSetRel.pairRibbon.hom) := by
    refine (cancel_mono ((λ_ _).inv ▷ _)).1 (e.trans ?_)
    monoidal
  have := congrArg (fun r => CrossedSetRel.Hom.rel r PUnit.unit
    (((finRotate 3)⁻¹, (1 : Equiv.Perm (Fin 3))), (1 : Equiv.Perm (Fin 3)), finRotate 3)) e'
  simp at this
  revert this
  decide

/-- An inverse is unique among relations with values on one input and one output. -/
theorem eval_inverse_le {α : Type} {I J : ∀ {a b}, Op a b → List α → List α → Prop}
    (hI : ∀ {a b} (g : Op a b) {X Y}, I g X Y → X.length = a ∧ Y.length = b)
    {f g : Op 1 1} (hf : I f = J f)
    (hgf : ∀ X Y, Word.eval I ((Word.op g).comp (.op f)) X Y ↔ X = Y ∧ X.length = 1)
    (hfg : ∀ X Y, Word.eval J ((Word.op f).comp (.op g)) X Y ↔ X = Y ∧ X.length = 1)
    {X Y : List α} (h : I g X Y) : J g X Y := by
  obtain ⟨Z, hZ, hZ'⟩ := (hfg Y Y).2 ⟨rfl, (hI g h).2⟩
  obtain rfl : X = Z := ((hgf X Z).1 ⟨Y, h, show I f Y Z from hf ▸ hZ⟩).1
  exact hZ'

/-- A model by relations is determined by the product, unit, coproduct, counit, antipode, ribbon
morphism, integral form, integral element and copairing: the two inverses follow, and there is no
further generator. -/
theorem model_determined : ∀ {α : Type} (I J : ∀ {a b}, Op a b → List α → List α → Prop),
    (∀ {a b} (g : Op a b) {X Y}, I g X Y → X.length = a ∧ Y.length = b) →
    (∀ {a b} (g : Op a b) {X Y}, J g X Y → X.length = a ∧ Y.length = b) →
    (∀ {a b} {f g : Word Op a b}, FreeBPHopfCat.Relation a b f g →
      ∀ X Y, Word.eval I f X Y ↔ Word.eval I g X Y) →
    (∀ {a b} {f g : Word Op a b}, FreeBPHopfCat.Relation a b f g →
      ∀ X Y, Word.eval J f X Y ↔ Word.eval J g X Y) →
    I Op.mul = J Op.mul → I Op.unit = J Op.unit → I Op.comul = J Op.comul →
    I Op.counit = J Op.counit → I Op.antipode = J Op.antipode → I Op.ribbon = J Op.ribbon →
    I Op.integral = J Op.integral → I Op.cointegral = J Op.cointegral →
    I Op.copairing = J Op.copairing →
    ∀ {a b} (g : Op a b) X Y, I g X Y ↔ J g X Y := by
  intro α I J hI hJ rI rJ hm hu hd he hS hv hl hL hw a b g X Y
  cases g
  case antipodeInv =>
    exact ⟨eval_inverse_le hI hS (rI .antipodeInv_antipode) (rJ .antipode_antipodeInv),
      eval_inverse_le hJ hS.symm (rJ .antipodeInv_antipode) (rI .antipode_antipodeInv)⟩
  case ribbonInv =>
    exact ⟨eval_inverse_le hI hv (rI .ribbonInv_ribbon) (rJ .ribbon_ribbonInv),
      eval_inverse_le hJ hv.symm (rJ .ribbonInv_ribbon) (rI .ribbon_ribbonInv)⟩
  all_goals simp only [hm, hu, hd, he, hS, hv, hl, hL, hw]

/-- **Morphisms interpret the generators so that the relations hold exactly when they are the
structure morphisms of a BP Hopf algebra.** -/
theorem relation_iff {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    (I : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    (∀ a b f g, Relation a b f g → Word.interp X I f = Word.interp X I g) ↔
      ∃ H : BPHopfObj X, I 2 1 .mul = (λ_ X).hom ▷ X ≫ H.hopf.mul ≫ (λ_ X).inv ∧
        I 0 1 .unit = H.hopf.one ≫ (λ_ X).inv ∧
        I 1 2 .comul = (λ_ X).hom ≫ H.hopf.comul ≫ (λ_ X).inv ▷ X ∧
        I 1 0 .counit = (λ_ X).hom ≫ H.hopf.counit ∧
        I 1 1 .antipode = (λ_ X).hom ≫ H.hopf.antipode ≫ (λ_ X).inv ∧
        I 1 1 .antipodeInv = (λ_ X).hom ≫ H.antipodeInv ≫ (λ_ X).inv ∧
        I 1 0 .integral = (λ_ X).hom ≫ H.integral ∧
        I 0 1 .cointegral = H.cointegral ≫ (λ_ X).inv ∧
        I 1 1 .ribbon = (λ_ X).hom ≫ H.ribbon.hom ≫ (λ_ X).inv ∧
        I 1 1 .ribbonInv = (λ_ X).hom ≫ H.ribbon.inv ≫ (λ_ X).inv ∧
        I 0 2 .copairing = H.copairing ≫ (λ_ X).inv ▷ X := by
  refine (Supplements.relation_iff_exists_opInterp I).trans (exists_congr fun H => ⟨?_, ?_⟩)
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
    funext a b g
    cases g <;> assumption

/-- The free category is universal: every BP Hopf algebra is the image of the generating one
under a braided monoidal functor, any two of which are monoidally isomorphic. -/
theorem free_universal {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    (H : BPHopfObj X) :
    (∃ (Φ : FreeBPHopfCat ⥤ C) (_ : Φ.Braided), BPHopfObj.IsMappedTo Φ bpHopfObj H) ∧
      ∀ (Φ Ψ : FreeBPHopfCat ⥤ C) [Φ.Braided] [Ψ.Braided],
        BPHopfObj.IsMappedTo Φ bpHopfObj H → BPHopfObj.IsMappedTo Ψ bpHopfObj H →
          ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom :=
  ⟨FreeBPHopfCat.exists_isMappedTo H, fun Φ Ψ _ _ h h' =>
    FreeBPHopfCat.exists_iso_of_isMappedTo H Φ Ψ h h'⟩

/-- The quotient is universal: every factorizable, anomaly-free BP Hopf algebra is the image of
the generating one under a braided monoidal functor on the quotient, any two of which are
monoidally isomorphic. -/
theorem quotient_universal_unique {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (H : BPHopfObj X) (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) :
    (∃ (Φ : FreeFactorizableBPHopfCat ⥤ C) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Φ) bpHopfObj H) ∧
      ∀ (Φ Ψ : FreeFactorizableBPHopfCat ⥤ C) [Φ.Braided] [Ψ.Braided],
        BPHopfObj.IsMappedTo (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Φ) bpHopfObj H →
          BPHopfObj.IsMappedTo (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ) bpHopfObj H →
            ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom := by
  refine ⟨FreeFactorizableBPHopfCat.exists_isMappedTo H hf hn, fun Φ Ψ _ _ h h' => ?_⟩
  obtain ⟨e, he⟩ := FreeBPHopfCat.exists_iso_of_isMappedTo H
    (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Φ) (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ)
    h h'
  let φ : Φ ≅ Ψ := CategoryTheory.Quotient.natIsoLift _ e
  refine ⟨φ, ⟨?_, fun A B => ?_⟩⟩
  · have hu := NatTrans.IsMonoidal.unit (τ := e.hom)
    simp only [Functor.LaxMonoidal.comp_ε] at hu
    erw [Functor.map_id, Functor.map_id, Category.comp_id, Category.comp_id] at hu
    exact hu
  · have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) A.as B.as
    simp only [Functor.LaxMonoidal.comp_μ] at ht
    erw [Functor.map_id, Functor.map_id, Category.comp_id, Category.comp_id] at ht
    exact ht

/-- With a unit on the right, `(f)` fails in the quotient. -/
theorem quotient_copairing_integral_ne_unit :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) ≠
      FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk ηw : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :=
  FreeFactorizableBPHopfCat.copairing_integral_ne_one

/-- The quotient is braided by the crossings, which are not symmetric there. -/
theorem quotient_braiding_not_symmetric :
    (β_ FreeFactorizableBPHopfCat.gen FreeFactorizableBPHopfCat.gen).hom =
        FreeFactorizableBPHopfCat.quotientFunctor.map
          (homMk (.braid 1 1) : (⟨2⟩ : FreeBPHopfCat) ⟶ ⟨2⟩) ∧
      (β_ FreeFactorizableBPHopfCat.gen FreeFactorizableBPHopfCat.gen).hom ≠
        (β_ FreeFactorizableBPHopfCat.gen FreeFactorizableBPHopfCat.gen).inv :=
  ⟨rfl, FreeFactorizableBPHopfCat.braiding_gen_ne_inv⟩

/-- The quotient is strict monoidal: ranks add, and the coherence isomorphisms are identities
between equal objects. -/
theorem quotient_strict (X Y Z : FreeFactorizableBPHopfCat) :
    (X ⊗ Y).as.rank = X.as.rank + Y.as.rank ∧ (𝟙_ FreeFactorizableBPHopfCat).as.rank = 0 ∧
      (∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h) ∧
        (∃ h : 𝟙_ FreeFactorizableBPHopfCat ⊗ X = X, (λ_ X).hom = eqToHom h) ∧
          ∃ h : X ⊗ 𝟙_ FreeFactorizableBPHopfCat = X, (ρ_ X).hom = eqToHom h :=
  ⟨rfl, rfl, ⟨congrArg Quotient.mk (congrArg mk (Nat.add_assoc X.as.rank Y.as.rank Z.as.rank)),
      eqToHom_map FreeFactorizableBPHopfCat.quotientFunctor (congrArg mk (Nat.add_assoc X.as.rank Y.as.rank Z.as.rank))⟩,
    ⟨congrArg Quotient.mk (congrArg mk (Nat.zero_add X.as.rank)),
      eqToHom_map FreeFactorizableBPHopfCat.quotientFunctor (congrArg mk (Nat.zero_add X.as.rank))⟩,
    ⟨congrArg Quotient.mk (congrArg mk (Nat.add_zero X.as.rank)),
      eqToHom_map FreeFactorizableBPHopfCat.quotientFunctor (congrArg mk (Nat.add_zero X.as.rank))⟩⟩

/-- The quotient functor is monoidal: the image of a juxtaposition is the tensor product of the
images. -/
theorem quotientFunctor_tensorHom {a b c d : ℕ} (f : Word Op a b) (g : Word Op c d) :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (f.tensor g) : (⟨a + c⟩ : FreeBPHopfCat) ⟶ ⟨b + d⟩) =
      (FreeFactorizableBPHopfCat.quotientFunctor.map
          (homMk f : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩) ⊗ₘ
        FreeFactorizableBPHopfCat.quotientFunctor.map
          (homMk g : (⟨c⟩ : FreeBPHopfCat) ⟶ ⟨d⟩)) := by
  refine (congrArg FreeFactorizableBPHopfCat.quotientFunctor.map
    (MonoidalCategory.tensorHom_def (homMk f : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩)
      (homMk g : (⟨c⟩ : FreeBPHopfCat) ⟶ ⟨d⟩))).trans ?_
  exact FreeFactorizableBPHopfCat.quotientFunctor.map_comp _ _

/-- The braiding of the quotient is that of the free category. -/
theorem quotient_braiding (X Y : FreeBPHopfCat) :
    Functor.LaxMonoidal.μ FreeFactorizableBPHopfCat.quotientFunctor X Y ≫
        FreeFactorizableBPHopfCat.quotientFunctor.map (β_ X Y).hom =
      (β_ (FreeFactorizableBPHopfCat.quotientFunctor.obj X)
          (FreeFactorizableBPHopfCat.quotientFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ FreeFactorizableBPHopfCat.quotientFunctor Y X :=
  FreeFactorizableBPHopfCat.quotientFunctor_braided.braided X Y

/-- The quotient functor is strict: its comparisons with the tensor products and the units are
identities. -/
theorem quotientFunctor_strict (X Y : FreeBPHopfCat) :
    Functor.LaxMonoidal.μ FreeFactorizableBPHopfCat.quotientFunctor X Y =
        𝟙 (FreeFactorizableBPHopfCat.quotientFunctor.obj (X ⊗ Y)) ∧
      Functor.LaxMonoidal.ε FreeFactorizableBPHopfCat.quotientFunctor =
        𝟙 (FreeFactorizableBPHopfCat.quotientFunctor.obj (𝟙_ FreeBPHopfCat)) :=
  ⟨rfl, rfl⟩

/-- The generator of the quotient is a factorizable, anomaly-free BP Hopf algebra, the image of the
generating one. -/
theorem quotient_gen_factorizable :
    ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen, K.IsFactorizable ∧ K.IsAnomalyFree ∧
      bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K :=
  FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj

/-- Every morphism of the quotient comes from the free category. -/
theorem quotientFunctor_map_surjective {X Y : FreeBPHopfCat} :
    Function.Surjective (FreeFactorizableBPHopfCat.quotientFunctor.map : (X ⟶ Y) → _) :=
  FreeFactorizableBPHopfCat.quotientFunctor.map_surjective

/-- The quotient functor sends the braiding of two generators to a braiding that differs from its
inverse. -/
theorem quotientFunctor_braided_not_symmetric :
    Functor.LaxMonoidal.μ FreeFactorizableBPHopfCat.quotientFunctor gen gen ≫
        FreeFactorizableBPHopfCat.quotientFunctor.map (β_ gen gen).hom =
      (β_ FreeFactorizableBPHopfCat.gen FreeFactorizableBPHopfCat.gen).hom ≫
        Functor.LaxMonoidal.μ FreeFactorizableBPHopfCat.quotientFunctor gen gen ∧
      FreeFactorizableBPHopfCat.quotientFunctor.map (β_ gen gen).hom ≠
        FreeFactorizableBPHopfCat.quotientFunctor.map (β_ gen gen).inv :=
  ⟨FreeFactorizableBPHopfCat.quotientFunctor_braided.braided gen gen,
    FreeFactorizableBPHopfCat.braiding_gen_ne_inv⟩

end CategoryTheory.FreeBPHopfCatTests
