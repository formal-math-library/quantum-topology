/-
Tests for front boundary equivalence.
-/
import Canon.Kirby.CobordismCategory
import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryParity
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.Kirby.HandleColouring
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.Kirby.LinkingColouring
import Canon.Lemmas.Kirby.SignatureBoundary
import Canon.Lemmas.StatementNotions.SignedCobordism.Crossing
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for front boundary equivalence

Trades and blow-ups are front boundary equivalences, and trades erase all dots of a diagram.
Linking colourings separate a dotted unknot from a strand, a curl from a strand and the two
crossings, and the ribbon morphism of the handle is not equivalent to the identity.  One trade and
one blow-up generate front boundary equivalence, charges show that the deleted unknots have one curl
and that the circle of a trade links each strand once, a lone dotted unknot is not deleted, and the
braiding of two solid tori passes the left pair over and is not equivalent to its inverse.
-/

namespace Kirby.CobordismCategoryTests

open CategoryTheory MonoidalCategory KirbyDiagram HandlebodyCat

/-- The charge `1` modulo two, written multiplicatively. -/
abbrev odd : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- A dotted unknot may be traded for an undotted circle around the same strands. -/
theorem trade_three : FrontBoundaryEquiv (ring 3) (meridianCircle 3) :=
  .trade 3

/-- Inside a larger diagram, a dotted unknot with nothing through it may be traded. -/
theorem trade_zero_beside :
    FrontBoundaryEquiv ((ring 0).tensor (KirbyDiagram.id 2))
      ((meridianCircle 0).tensor (KirbyDiagram.id 2)) :=
  .tensor_congr (.trade 0) (.deformation (.refl _))

/-- No component of the diagram is dotted. -/
def IsUndotted : {a b : ℕ} → KirbyDiagram a b → Prop
  | _, _, .comp f g => IsUndotted f ∧ IsUndotted g
  | _, _, .tensor f g => IsUndotted f ∧ IsUndotted g
  | _, _, .ring _ => False
  | _, _, _ => True

/-- Trades erase all dots: every diagram is front boundary equivalent to one of undotted
components alone. -/
theorem exists_isUndotted {a b : ℕ} (D : KirbyDiagram a b) :
    ∃ D' : KirbyDiagram a b, IsUndotted D' ∧ FrontBoundaryEquiv D D' := by
  have hs : ∀ {m n : ℕ} (h : m = n), IsUndotted (strands h) := by
    rintro m _ rfl
    exact trivial
  induction D with
  | comp f g hf hg =>
    obtain ⟨f', h1, h2⟩ := hf
    obtain ⟨g', h3, h4⟩ := hg
    exact ⟨f'.comp g', ⟨h1, h3⟩, .comp_congr h2 h4⟩
  | tensor f g hf hg =>
    obtain ⟨f', h1, h2⟩ := hf
    obtain ⟨g', h3, h4⟩ := hg
    exact ⟨f'.tensor g', ⟨h1, h3⟩, .tensor_congr h2 h4⟩
  | ring n => exact ⟨meridianCircle n, by simp [meridianCircle, IsUndotted, hs], .trade n⟩
  | id a => exact ⟨KirbyDiagram.id a, trivial, .deformation (.refl _)⟩
  | crossing a b => exact ⟨crossing a b, trivial, .deformation (.refl _)⟩
  | crossingInv a b => exact ⟨crossingInv a b, trivial, .deformation (.refl _)⟩
  | cup => exact ⟨cup, trivial, .deformation (.refl _)⟩
  | cap => exact ⟨cap, trivial, .deformation (.refl _)⟩

/-- Unknots of both framings `1` and `-1` are deleted. -/
theorem blowUp_both :
    FrontBoundaryEquiv (framedUnknot true) (KirbyDiagram.id 0) ∧
      FrontBoundaryEquiv (framedUnknot false) (KirbyDiagram.id 0) :=
  ⟨.blowUp true, .blowUp false⟩

/-- The two framed unknots together are deleted as well. -/
theorem blowUp_pair :
    FrontBoundaryEquiv ((framedUnknot true).comp (framedUnknot false)) (KirbyDiagram.id 0) :=
  .trans (.comp_congr (.blowUp true) (.blowUp false)) (.deformation (.id_comp _))

/-- One trade around one strand and one blow-up of framing `1` generate front boundary
equivalence: trades around more strands and the other blow-up follow from them and from
2-deformations. -/
theorem frontBoundaryEquiv_least
    (R : ∀ {a b : ℕ}, KirbyDiagram a b → KirbyDiagram a b → Prop)
    (deformation : ∀ {a b : ℕ} {f g : KirbyDiagram a b}, TwoDeformation f g → R f g)
    (symm : ∀ {a b : ℕ} {f g : KirbyDiagram a b}, R f g → R g f)
    (trans : ∀ {a b : ℕ} {f g h : KirbyDiagram a b}, R f g → R g h → R f h)
    (comp : ∀ {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c},
      R f f' → R g g' → R (f.comp g) (f'.comp g'))
    (tensor : ∀ {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d},
      R f f' → R g g' → R (f.tensor g) (f'.tensor g'))
    (trade : R (KirbyDiagram.ring 1) (meridianCircle 1))
    (blowUp : R (framedUnknot true) (KirbyDiagram.id 0))
    {a b : ℕ} {f g : KirbyDiagram a b} (h : FrontBoundaryEquiv f g) : R f g := by
  have fill : ∀ {a b A B : ℕ} (T : Context a b A B) {f g : KirbyDiagram a b},
      R f g → R (T.fill f) (T.fill g) := fun T => by
    induction T with
    | hole => exact fun h => h
    | compBelow _ _ ih => exact fun h => comp (deformation (.refl _)) (ih h)
    | compAbove _ _ ih => exact fun h => comp (ih h) (deformation (.refl _))
    | tensorLeft _ _ ih => exact fun h => tensor (deformation (.refl _)) (ih h)
    | tensorRight _ _ ih => exact fun h => tensor (ih h) (deformation (.refl _))
  have trades : ∀ n, R (KirbyDiagram.ring n) (meridianCircle n) := fun n => by
    obtain ⟨P, hr, hm⟩ := Context.exists_fill_one n
    exact trans (deformation hr.symm) (trans (fill P trade) (deformation hm))
  induction h with
  | deformation h => exact deformation h
  | symm _ ih => exact symm ih
  | trans _ _ ih ih' => exact trans ih ih'
  | comp_congr _ _ ih ih' => exact comp ih ih'
  | tensor_congr _ _ ih ih' => exact tensor ih ih'
  | trade n => exact trades n
  | blowUp p =>
    cases p
    · obtain ⟨n, P, h₁, h₂⟩ := exists_trade_framedUnknots
      refine trans ?_ (trans (fill P (symm (trades n))) (deformation h₂))
      refine trans ?_ (deformation h₁)
      refine trans (deformation (g := (KirbyDiagram.id 0).tensor (framedUnknot false)) ?_)
        (tensor (symm blowUp) (deformation (.refl _)))
      have h := KirbyDiagram.TwoDeformation.zero_tensor (framedUnknot false)
      exact ((TwoDeformation.id_comp _).symm.trans (h.symm.trans (TwoDeformation.comp_id _)))
    · exact blowUp

/-- The circle of a trade links each strand once: it is neither absent nor a split unknot. -/
theorem not_meridianCircle_id : ¬ FrontBoundaryEquiv (meridianCircle 1) (KirbyDiagram.id 1) :=
  fun h => by
    obtain ⟨-, h1, -⟩ := (colours_meridianCircle 1 _ _).1
      ((h.colours_iff [(odd, 1)] [(odd, 1)]).2 ⟨rfl, rfl⟩)
    simp at h1

/-- A dotted unknot around a strand is not erased. -/
theorem not_ring_id : ¬ FrontBoundaryEquiv (ring 1) (KirbyDiagram.id 1) := fun h => by
  obtain ⟨-, h1, -⟩ := (h.colours_iff [(odd, 1)] [(odd, 1)]).2 ⟨rfl, rfl⟩
  simp at h1

/-- A curl of an open strand is not erased. -/
theorem not_kink_id : ¬ FrontBoundaryEquiv (bundleKink true 1) (KirbyDiagram.id 1) := fun h => by
  obtain ⟨-, h1⟩ := (colours_bundleKink _ _ _ _).1
    ((h.colours_iff [(odd, 1)] [(odd, 1)]).2 ⟨rfl, rfl⟩)
  exact absurd (shift_eq_self.1 (List.cons.inj h1).1.symm) (by simp)

/-- Two curls of an open strand are not erased: framing counts beyond its parity. -/
theorem not_double_kink_id :
    ¬ FrontBoundaryEquiv ((bundleKink true 1).comp (bundleKink true 1)) (KirbyDiagram.id 1) :=
  fun h => by
  obtain ⟨Z, h₁, h₂⟩ := (h.colours_iff [(Multiplicative.ofAdd (1 : ZMod 3), 1)]
    [(Multiplicative.ofAdd (1 : ZMod 3), 1)]).2 ⟨rfl, rfl⟩
  obtain ⟨-, rfl⟩ := (colours_bundleKink _ _ _ _).1 h₁
  obtain ⟨-, h₂⟩ := (colours_bundleKink _ _ _ _).1 h₂
  simp [shift, signed] at h₂
  revert h₂; decide

/-- Over and under crossings differ. -/
theorem not_crossing_inv : ¬ FrontBoundaryEquiv (crossing 1 1) (crossingInv 1 1) := fun h => by
  obtain ⟨u, v, hu, hv, e, e'⟩ := (h.colours_iff [(odd, 1), (1, 1)] [(1, odd), (odd, 1)]).1
    ⟨[(odd, 1)], [(1, 1)], rfl, rfl, rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

/-- The separate unknots that are deleted have framings of both signs, and the circle of a trade
around no strands has framing zero: the three differ even up to 2-deformations. -/
theorem framings_distinct :
    (∀ p q : Bool, p ≠ q → ¬ TwoDeformation (framedUnknot p) (framedUnknot q)) ∧
      ∀ p : Bool, ¬ TwoDeformation (framedUnknot p) (meridianCircle 0) := by
  let m : ℤ →+ ℤ →+ ℤ := AddMonoidHom.mul
  have self : ∀ p : Bool, charges m (framedUnknot p) [] [] (if p then 4 else -4) := fun p =>
    (charges_framedUnknot m p _ _ _).2 ⟨rfl, rfl, 2, by cases p <;> rfl⟩
  refine ⟨fun p q hpq h => ?_, fun p h => ?_⟩
  · obtain ⟨-, -, c, hc⟩ :=
      (charges_framedUnknot m q _ _ _).1 ((h.charges_iff m _ _ _).1 (self p))
    have := mul_self_nonneg c
    cases p <;> cases q <;> simp [m] at hpq hc <;> omega
  · obtain ⟨-, -, c, hc⟩ :=
      (charges_meridianCircle m 0 _ _ _).1 ((h.charges_iff m _ _ _).1 (self p))
    cases p <;> simp [m] at hc

/-- With integer charges the deleted unknot of sign `+` has a charge of square `1` and none of
square `-1`, and that of sign `-` the reverse: each has one curl. -/
theorem framedUnknot_charges :
    (charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (framedUnknot true) [] [] 1 ∧
        ¬ charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (framedUnknot true) [] [] (-1)) ∧
      charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (framedUnknot false) [] [] (-1) ∧
        ¬ charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (framedUnknot false) [] [] 1 := by
  simp only [charges_framedUnknot, List.length_nil, true_and, if_true,
    Bool.false_eq_true, if_false, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft]
  refine ⟨⟨⟨1, rfl⟩, ?_⟩, ⟨1, rfl⟩, ?_⟩ <;> rintro ⟨c, hc⟩ <;> nlinarith [mul_self_nonneg c]

/-- The circle of a trade links each of two strands once: charges `1` and `0` on them give the
value `2` and not `1`, and charges `1` and `-1` give `0` and not `2`. -/
theorem meridianCircle_charges :
    (charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (meridianCircle 2) [1, 0] [1, 0] 2 ∧
        ¬ charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (meridianCircle 2) [1, 0] [1, 0] 1) ∧
      charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (meridianCircle 2) [1, -1] [1, -1] 0 ∧
        ¬ charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) (meridianCircle 2) [1, -1] [1, -1] 2 := by
  simp only [charges_meridianCircle, List.length_cons, List.length_nil, true_and,
    List.sum_cons, List.sum_nil, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft]
  refine ⟨⟨⟨1, by norm_num⟩, ?_⟩, ⟨0, by norm_num⟩, ?_⟩ <;> rintro ⟨c, hc⟩ <;> omega

/-- A dotted unknot with nothing through it is not deleted. -/
theorem not_ring_zero_empty : ¬ FrontBoundaryEquiv (ring 0) (KirbyDiagram.id 0) :=
  not_frontBoundaryEquiv_ring_zero

/-- An unknot of framing zero is not deleted. -/
theorem not_meridianCircle_zero_empty :
    ¬ FrontBoundaryEquiv (meridianCircle 0) (KirbyDiagram.id 0) :=
  fun h => not_ring_zero_empty (.trans (.trade 0) h)

/-- Morphisms of 2-handlebodies are front boundary equivalent when their Kirby tangles are. -/
theorem boundaryRel_iff {X Y : HandlebodyCat} {f g : X ⟶ Y}
    {F G : KirbyDiagram (2 * X.genus) (2 * Y.genus)} (hF : KirbyTangleCat.homMk F = tangle f)
    (hG : KirbyTangleCat.homMk G = tangle g) : boundaryRel f g ↔ FrontBoundaryEquiv F G := by
  rw [boundaryRel, ← hF, ← hG]
  exact KirbyTangleCat.frontBoundaryRel_homMk F G

/-- A separate unknot with framing one, as a 2-handlebody, is front boundary equivalent to the
ball. -/
theorem boundaryRel_framedUnknot :
    boundaryRel (ofDiagram (g := 0) (h := 0) (framedUnknot true)) (𝟙 _) :=
  .trans (.comp_congr (.deformation (.refl _)) (.comp_congr (.blowUp true)
      (.deformation (.refl _))))
    (.deformation (.trans (.id_comp _) (.id_comp _)))

/-- A handle trade, as 2-handlebodies. -/
theorem boundaryRel_trade : boundaryRel (ofDiagram (g := 1) (h := 1) (ring 2))
    (ofDiagram (g := 1) (h := 1) (meridianCircle 2)) :=
  .comp_congr (.deformation (.refl _)) (.comp_congr (.trade 2) (.deformation (.refl _)))

/-- Two 2-handlebodies, one with a 1-handle only and one with a 2-handle only, are front boundary
equivalent and different. -/
theorem boundaryRel_circle_times_sphere :
    boundaryRel (ofDiagram (g := 0) (h := 0) (ring 0))
        (ofDiagram (g := 0) (h := 0) (meridianCircle 0)) ∧
      ofDiagram (g := 0) (h := 0) (ring 0) ≠ ofDiagram (g := 0) (h := 0) (meridianCircle 0) := by
  refine ⟨.comp_congr (.deformation (.refl _)) (.comp_congr (.trade 0) (.deformation (.refl _))),
    fun h => ?_⟩
  have e : TwoDeformation ((KirbyDiagram.id 0).comp ((ring 0).comp (KirbyDiagram.id 0)))
      ((KirbyDiagram.id 0).comp ((meridianCircle 0).comp (KirbyDiagram.id 0))) :=
    Quotient.exact (congrArg tangle h)
  have e' := congrFun (congrFun (fluxValue_eq_of_twoDeformation (lk := true) e) default) default
  revert e'
  decide +kernel

/-- Front boundary equivalence does not collapse everything: the ribbon morphism of the handle is
not equivalent to the identity of the solid torus. -/
theorem not_boundaryRel_ribbon : ¬ boundaryRel ribbonHandle (𝟙 HandlebodyCat.one) := by
  intro h
  have h' : FrontBoundaryEquiv
      ((idDiagram 1).comp (((bundleKink true 1).tensor (KirbyDiagram.id 1)).comp (idDiagram 1)))
      (idDiagram 1) := h
  obtain ⟨A, hA⟩ := exists_spans [(odd, (1 : Multiplicative (ZMod 2)))]
  obtain ⟨W₁, h₁, W₂, hk, h₂⟩ :=
    (h'.colours_iff A A).2 ((colours_idDiagram 1 _ _).2 ⟨_, rfl, hA, hA⟩)
  obtain ⟨p, -, hp, hpW⟩ := (colours_idDiagram 1 _ _).1 h₁
  obtain ⟨q, -, hqW, hq⟩ := (colours_idDiagram 1 _ _).1 h₂
  obtain rfl := spans_injective hp hA
  obtain rfl := spans_injective hq hA
  obtain ⟨y, rfl⟩ := spans_single.1 hpW
  obtain ⟨z, rfl⟩ := spans_single.1 hqW
  obtain ⟨P, Q, P', Q', e, e', hk, rfl, hQ⟩ := hk
  obtain ⟨hP, rfl⟩ := (colours_bundleKink _ _ _ _).1 hk
  obtain ⟨P₁, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨Q₁, rfl⟩ := List.length_eq_one_iff.1 hQ
  simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq,
    and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨e', e''⟩ := e'
  obtain rfl := (Prod.ext_iff.1 (bar_injective e'')).2
  simp [shift] at e'

/-- The braiding of two solid tori is not front boundary equivalent to its inverse. -/
theorem not_boundaryRel_braiding : ¬ boundaryRel (β_ HandlebodyCat.one HandlebodyCat.one).hom
    (β_ HandlebodyCat.one HandlebodyCat.one).inv :=
  not_boundaryRel_braiding_inv

/-- The left pair passes over the right one: the braiding of two solid tori is not equivalent to the
diagram in which the right pair passes over. -/
theorem not_boundaryRel_braiding_under : ¬ boundaryRel (β_ HandlebodyCat.one HandlebodyCat.one).hom
    (ofDiagram (g := 2) (h := 2) (crossingInv 2 2)) := by
  have e : braidClassInv 1 1 = KirbyTangleCat.homMk (crossingInv 2 2) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have h : ofDiagram (g := 2) (h := 2) (crossingInv 2 2) =
      (β_ HandlebodyCat.one HandlebodyCat.one).inv := by
    refine HandlebodyCat.hom_ext ?_
    change idClass (1 + 1) ≫ KirbyTangleCat.homMk (crossingInv 2 2) ≫ idClass (1 + 1) =
      idClass (1 + 1) ≫ braidClassInv 1 1
    rw [← e, ← idClass_comp_braidClassInv 1 1, ← Category.assoc, idClass_comp_idClass]
  exact h ▸ not_boundaryRel_braiding

end Kirby.CobordismCategoryTests
