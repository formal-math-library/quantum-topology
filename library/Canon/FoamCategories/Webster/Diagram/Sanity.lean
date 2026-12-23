import Canon.FoamCategories.Webster.Diagram
import Canon.Lemmas.FoamCategories.Webster.DiagramMoves
import Canon.Lemmas.FoamCategories.Webster.TangleColours
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing
import Canon.Lemmas.KhovanovStudies.WebsterIsotopy.Colours
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.RibbonDiagram.TangleCat.Sanity
import Canon.TensorCat.TangleCalculus

/-!
# Tests for diagrams of coloured framed tangles

* The places left by two neighbours are all others, in their order, and the row of a diagram in
  ribbon graphs lists its ends from right to left.
* Stacked diagrams give the composite, the first diagram being the lower one, and the two
  crossings of the same strands are inverse.
* In the pointed ribbon category of `2 ^ (x * y)` on `ℤ/4`, with `2 ^ (x * x + 2 * x)` for the
  twist, a strand of degree `1` gives: `2` and `3` for a positive and a negative crossing, `4`
  for the circles of both directions, `1` for the zigzags, and `3` and `2` for the positive and
  negative curls, whatever the direction of the strand. So curls are not straight strands.
* A positive curl is a full twist, S-shaped strands are straight, three strands braid and a
  strand slides over a cap.
* Isotopy is the same for every bijective choice of the objects of the colours, and a change of
  colours carries the tangle that a diagram draws to a tangle that it draws.
* Isotopy is that of labelled tangles: every one-to-one choice of objects gives the same
  relation and some choice is one-to-one; loops of two colours are then not isotopic, and a
  choice with one object for both colours would identify them.
* Every tangle is drawn by a diagram when the colours stand for all objects once each.
* Tangles are closed under stacking and under parallel strands, and over the representations
  of the group algebra of `ℤ/3` the two crossings of regular strands are different tangles.
-/

namespace FoamCat.WebsterDiagramSanity

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB Webster

/-! ### Rows -/

/-- The remaining places are all places but `j` and `j + 1`, in increasing order. -/
theorem range_gapSkip {l : ℕ} (j : Fin (l + 1)) :
    StrictMono (gapSkip j) ∧ Set.range (gapSkip j) = {j.castSucc, j.succ}ᶜ := by
  refine ⟨fun a b h => Fin.lt_def.2 ?_, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rw [gapSkip_val, gapSkip_val]
    have := Fin.lt_def.1 h
    split_ifs <;> omega
  · rintro ⟨a, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      gapSkip_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, not_or] at hx
    have hj := j.isLt
    have hx' := x.isLt
    by_cases h : (x : ℕ) < j
    · exact ⟨⟨x, by omega⟩, Fin.ext (by rw [gapSkip_val]; simp [h])⟩
    · refine ⟨⟨x - 2, by omega⟩, Fin.ext ?_⟩
      rw [gapSkip_val]
      simp only
      rw [if_neg (by omega)]
      omega

variable {V : Type u} {P : Type w} (obj : P → V)

/-- The row in ribbon graphs lists the ends from right to left. -/
theorem rowObj_triple (a b c : P × Bool) :
    rowObj obj ![a, b, c] = (FreeMonoidalCategory.of (obj c.1, c.2)).tensor
      ((FreeMonoidalCategory.of (obj b.1, b.2)).tensor (FreeMonoidalCategory.of (obj a.1, a.2))) :=
  rfl

/-- A row without ends is the empty row. -/
theorem rowObj_empty (r : Fin 0 → P × Bool) :
    rowObj obj r = (FreeMonoidalCategory.unit : GraphCat V) :=
  rfl

/-! ### Stacking and inverse crossings -/

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A stack of diagrams gives the composite of their classes. -/
theorem tangleClass_append {n m q : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {t : Fin q → P × Bool} (T : Diagram r s) (T' : Diagram s t) :
    (T.append T').tangleClass obj = T.tangleClass obj ≫ T'.tangleClass obj :=
  Diagram.tangleClass_append obj T T'

/-- The rebracketing of a concatenation as an isomorphism. -/
def splitIso (L M : List (V × Bool)) : graphRow (L ++ M) ≅ graphRow L ⊗ graphRow M :=
  GraphCat.rebracketIso
    ⟨splitRow L M, joinRow L M, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Placing a graph is whiskering between the rebracketings. -/
theorem place_eq (L R : List (V × Bool)) {M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M') :
    place L R f = (splitIso L (M ++ R)).hom ≫
      graphRow L ◁ ((splitIso M R).hom ≫ f ▷ graphRow R ≫ (splitIso M' R).inv) ≫
        (splitIso L (M' ++ R)).inv :=
  rfl

/-- Slices in the same place compose. -/
theorem slice_comp_slice {K K' K'' L R M M' M'' : List (V × Bool)}
    (f : graphRow M ⟶ graphRow M') (g : graphRow M' ⟶ graphRow M'')
    (h : K = L ++ (M ++ R)) (h' : K' = L ++ (M' ++ R)) (h'' : K'' = L ++ (M'' ++ R)) :
    slice f h h' ≫ slice g h' h'' = slice (f ≫ g) h h'' := by
  subst h h' h''
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id, place_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- An empty slice is the identity. -/
theorem slice_id {K L R M : List (V × Bool)} (h : K = L ++ (M ++ R)) :
    slice (𝟙 (graphRow M)) h h = 𝟙 (graphRow K) := by
  subst h
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id, place_eq,
    MonoidalCategory.id_whiskerRight, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]

/-- A positive crossing followed by the negative one of the same strands cancels. -/
theorem tangleClass_positive_negative {n m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool}
    (i : Fin (n - 1)) (T : Diagram r s) :
    (Diagram.positive r i (Diagram.negative r i T)).tangleClass obj = T.tangleClass obj := by
  simp only [Diagram.tangleClass]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (slice_comp_slice _ _ _ _ _).trans
    ((congrArg (fun g => slice g _ _) ?_).trans (slice_id _))
  exact GraphCat.Hom.sound (IsotopicB.crossing_crossingInv _ _)

/-- A negative crossing followed by the positive one of the same strands cancels. -/
theorem tangleClass_negative_positive {n m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool}
    (i : Fin (n - 1)) (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s) :
    (Diagram.negative r i (Diagram.positive r i T)).tangleClass obj = T.tangleClass obj := by
  simp only [Diagram.tangleClass]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (slice_comp_slice _ _ _ _ _).trans
    ((congrArg (fun g => slice g _ _) ?_).trans (slice_id _))
  exact GraphCat.Hom.sound (IsotopicB.crossingInv_crossing _ _)

/-! ### Colours, tangles and what diagrams draw -/

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A stack is coloured by a set exactly when both diagrams are. -/
theorem isColouredBy_append {n m q : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {t : Fin q → P × Bool} (S : Set P) (T : Diagram r s) (T' : Diagram s t) :
    (T.append T').IsColouredBy S ↔ T.IsColouredBy S ∧ T'.IsColouredBy S := by
  induction T with
  | nil r =>
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    cases T' with
    | nil => exact h
    | positive => exact h.1
    | negative r i T'' =>
      intro a
      exact h.1 _
    | cup r j hj T'' =>
      intro a
      exact h.1 _
    | cap => exact h.1
  | positive r i T ih => exact (and_congr_right' (ih T')).trans and_assoc.symm
  | negative r i T ih => exact (and_congr_right' (ih T')).trans and_assoc.symm
  | cup r j h T ih => exact (and_congr_right' (ih T')).trans and_assoc.symm
  | cap r j h T ih => exact (and_congr_right' (ih T')).trans and_assoc.symm

/-- A positive crossing followed by the negative one is isotopic to no crossing. -/
theorem isotopic_positive_negative {n m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool}
    (i : Fin (n - 1)) (T : Diagram r s) :
    (Diagram.positive r i (Diagram.negative r i T)).Isotopic obj T :=
  tangleClass_positive_negative obj r i T

/-- A graph beside parallel strands is a tangle when it is one. -/
theorem tangles_slice {K K' L R M M' : List (V × Bool)} {f : graphRow M ⟶ graphRow M'}
    (hf : GraphCat.tangles V f) (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) :
    GraphCat.tangles V (slice f hK hK') := by
  subst hK hK'
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id, place]
  exact GraphCat.tangles_comp (GraphCat.tangles_rebracket _) (GraphCat.tangles_comp
    (GraphCat.tangles_tensorHom (GraphCat.tangles_id _) (GraphCat.tangles_comp
      (GraphCat.tangles_rebracket _) (GraphCat.tangles_comp
        (GraphCat.tangles_tensorHom hf (GraphCat.tangles_id _))
        (GraphCat.tangles_rebracket _))))
    (GraphCat.tangles_rebracket _))

/-- A diagram draws exactly one tangle. -/
theorem existsUnique_draws {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T : Diagram r s) : ∃! f : Tangle obj r s, T.Draws obj f := by
  refine ⟨⟨T.tangleClass obj, ?_⟩, rfl, fun f h => Subtype.ext h.symm⟩
  induction T with
  | nil r => exact GraphCat.tangles_id _
  | positive r i T ih =>
    refine GraphCat.tangles_comp (tangles_slice ?_ _ _) ih
    refine ⟨_, ?_, rfl⟩
    trivial
  | negative r i T ih =>
    refine GraphCat.tangles_comp (tangles_slice ?_ _ _) ih
    refine ⟨_, ?_, rfl⟩
    trivial
  | cup r j h T ih =>
    refine GraphCat.tangles_comp (tangles_slice ?_ _ _) ih
    cases (r j.castSucc).2 <;> exact ⟨_, by simp [RibbonDiagramB.IsTangle], rfl⟩
  | cap r j h T ih =>
    refine GraphCat.tangles_comp (tangles_slice ?_ _ _) ih
    cases (r j.castSucc).2 <;> exact ⟨_, by simp [RibbonDiagramB.IsTangle], rfl⟩

/-- Non-example. No tangle joins the empty row with a single end, as a tangle keeps the signed
number of ends; a ribbon graph with a coupon does. -/
theorem isEmpty_tangle (c : P) :
    IsEmpty (Tangle obj (Fin.elim0 : Fin 0 → P × Bool) ![(c, true)]) :=
  ⟨fun ⟨_, T, hT, _⟩ => zero_ne_one (α := ℤ)
    (RibbonDiagramB.TangleCatSanity.weight_eq_of_isTangle (fun _ => 1) T hT)⟩

/-! ### Moves -/

/-- A positive curl is a full twist of the strand, in both directions. -/
theorem curl_eq_twist (c : P) :
    (Diagram.leftCurlUp c).tangleClass obj =
        (GraphCat.homMk (RibbonDiagramB.twist (.of (obj c, true))) :
          graphRow [(obj c, true)] ⟶ graphRow [(obj c, true)]) ∧
      (Diagram.leftCurlDown c).tangleClass obj =
        (GraphCat.homMk (RibbonDiagramB.twist (.of (obj c, false))) :
          graphRow [(obj c, false)] ⟶ graphRow [(obj c, false)]) :=
  ⟨Diagram.tangleClass_leftCurlUp obj c, Diagram.tangleClass_leftCurlDown obj c⟩

/-- S-shaped strands are straight, in both directions. -/
theorem sMove (c : P) (b : Bool) :
    (Diagram.sRight c b).tangleClass obj = 𝟙 (graphRow [(obj c, b)]) ∧
      (Diagram.sLeft c b).tangleClass obj = 𝟙 (graphRow [(obj c, b)]) :=
  ⟨Diagram.tangleClass_sRight obj c b, Diagram.tangleClass_sLeft obj c b⟩

/-- The third Reidemeister move is an isotopy. -/
theorem reidemeisterThree (e : P × Bool) :
    let r : Fin 3 → P × Bool := fun _ => e
    (Diagram.positive r 0 (Diagram.positive r 1 (Diagram.positive r 0 (Diagram.nil r)))).Isotopic
      obj (Diagram.positive r 1 (Diagram.positive r 0 (Diagram.positive r 1 (Diagram.nil r)))) :=
  Diagram.isotopic_braid obj e

/-- A strand that crosses both legs of a cap draws the same as a strand beside the cap. -/
theorem pitchfork (x : P × Bool) (c : P) :
    ((Diagram.forkCrossed x c).tangleClass obj :
        graphRow [(obj c, false), (obj c, true), signed obj x] ⟶ graphRow [signed obj x]) =
      (Diagram.forkFree x c).tangleClass obj :=
  Diagram.tangleClass_forkCrossed obj x c

/-- Isotopy is the same for every bijective choice of the objects of the colours, in any
categories. -/
theorem isotopic_obj_irrelevant {W : Type*} [Category W] [MonoidalCategory W]
    [RightRigidCategory W] {obj' : P → W} (h : Function.Bijective obj)
    (h' : Function.Bijective obj') {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T T' : Diagram r s) : T.Isotopic obj T' ↔ T.Isotopic obj' T' :=
  Diagram.isotopic_iff_of_bijective h h' T T'

/-- Isotopy is the same for all one-to-one choices of the objects of the colours, in any two
categories. -/
theorem isotopic_iff_injective {W : Type*} [Category W] [MonoidalCategory W]
    [RightRigidCategory W] {obj' : P → W} (h : Function.Injective obj)
    (h' : Function.Injective obj') {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T T' : Diagram r s) : T.Isotopic obj T' ↔ T.Isotopic obj' T' :=
  KhovanovStudies.WebsterIsotopy.isotopic_iff_of_injective h h' T T'

/-- Isotopy for a one-to-one choice is the finest: it gives isotopy for every choice. -/
theorem isotopic_of_injective {W : Type*} [Category W] [MonoidalCategory W]
    [RightRigidCategory W] (obj' : P → W) (h : Function.Injective obj) {n m : ℕ}
    {r : Fin n → P × Bool} {s : Fin m → P × Bool} {T T' : Diagram r s}
    (hT : T.Isotopic obj T') : T.Isotopic obj' T' :=
  KhovanovStudies.WebsterIsotopy.isotopic_of_injective h obj' hT

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Every type of colours has a one-to-one choice of objects. -/
theorem exists_injective_obj (P : Type w) :
    ∃ obj : P → DiscreteGroupCat (FreeGroup P), Function.Injective obj :=
  KhovanovStudies.WebsterIsotopy.exists_injective_colouring P

/-- Isotopy keeps the labels: loops of two colours are not isotopic. -/
theorem not_isotopic_loop (h : Function.Injective obj) {c d : P} (hcd : c ≠ d)
    (r : Fin 0 → P × Bool) :
    ¬ (KhovanovStudies.WebsterIsotopy.loop_row_eq c r ▸ KhovanovStudies.WebsterIsotopy.loop c :
        Diagram r r).Isotopic obj
      (KhovanovStudies.WebsterIsotopy.loop_row_eq d r ▸ KhovanovStudies.WebsterIsotopy.loop d) :=
  KhovanovStudies.WebsterIsotopy.not_isotopic_loop_of_ne h hcd r

/-- Non-example outside the domain: a choice with one object for two colours forgets them. -/
theorem isotopic_loop_of_forgetting {c d : P} (hcd : obj c = obj d) :
    (KhovanovStudies.WebsterIsotopy.loop c).tangleClass obj =
      ((KhovanovStudies.WebsterIsotopy.loop d).tangleClass obj :) :=
  KhovanovStudies.WebsterIsotopy.isotopic_loop_of_obj_eq hcd

/-- Diagrams draw all tangles: when every object is the object of exactly one colour, every
coloured framed tangle is drawn by a diagram. -/
theorem exists_draws {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (hobj : Function.Bijective obj) (f : Tangle obj r s) : ∃ T : Diagram r s, T.Draws obj f :=
  Diagram.exists_draws hobj f

/-- A change of colours carries a tangle to one that is drawn by the same diagrams. -/
theorem draws_recoloured {W : Type*} [Category W] [MonoidalCategory W]
    [RightRigidCategory W] (g : V → W) {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (f : Tangle obj r s) :
    ∃ f' : Tangle (g ∘ obj) r s, ∀ T : Diagram r s, T.Draws obj f → T.Draws (g ∘ obj) f' :=
  Diagram.exists_recoloured_tangle g f

/-- Tangles are closed under stacking, and with strands beside them they are tangles. -/
theorem tangles_closed {n m q : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {t : Fin q → P × Bool} (f : Tangle obj r s) (f' : Tangle obj s t) (L R : List (V × Bool)) :
    (∃ k : Tangle obj r t, k.1 = f.1 ≫ f'.1) ∧
      GraphCat.tangles V (slice (L := L) (R := R) (M := rowList obj r) (M' := rowList obj s)
        f.1 rfl rfl) :=
  ⟨⟨⟨f.1 ≫ f'.1, GraphCat.tangles_comp f.2 f'.2⟩, rfl⟩, tangles_slice f.2 rfl rfl⟩

/-! ### Representations of a ribbon Hopf algebra -/

/-- A graph of two ends with no strand beside it. -/
theorem place_pair (a b c d : V × Bool) (f : graphRow [a, b] ⟶ graphRow [c, d]) :
    place [] [] f = f := by
  have hs : splitRow [a, b] [] = (ρ_ (listRow [a, b])).inv := Subsingleton.elim _ _
  have hj : joinRow [c, d] [] = (ρ_ (listRow [c, d])).hom := Subsingleton.elim _ _
  rw [place, hs, hj]
  show (λ_ (graphRow [a, b])).inv ≫ 𝟙_ (GraphCat V) ◁ ((ρ_ (graphRow [a, b])).inv ≫
    f ▷ 𝟙_ (GraphCat V) ≫ (ρ_ (graphRow [c, d])).hom) ≫ (λ_ (graphRow [c, d])).hom = f
  simp

/-- Example. Over the finite-dimensional representations of the group algebra of `ℤ/3` with
its ribbon structure, the two crossings of strands coloured by the regular representation are
different tangles. -/
theorem not_isotopic_crossings_regular {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    let r : Fin 2 → Unit × Bool := fun _ => ((), true)
    ¬ (Diagram.positive r 0 (Diagram.nil r)).Isotopic
      (fun _ => Hopf.FDRep.regular k (MonoidAlgebra k (Multiplicative (ZMod 3))))
      (Diagram.negative r 0 (Diagram.nil r)) := by
  intro r h
  let x : Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))) × Bool :=
    (Hopf.FDRep.regular k _, true)
  have hl := slice_self (L := []) (R := []) (M := [x, x]) (M' := [x, x])
    (GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of x))) rfl rfl
  have hr := slice_self (L := []) (R := []) (M := [x, x]) (M' := [x, x])
    (GraphCat.homMk (RibbonDiagramB.crossingInv (.of x) (.of x))) rfl rfl
  rw [place_pair] at hl hr
  exact (RibbonDiagramB.TangleCatSanity.tangleMk_crossing_comp_crossing_ne_id_cyclicThree hζ).2
    (InducedWideCategory.Hom.ext (hl.symm.trans (((Category.comp_id _).symm.trans
      (h.trans (Category.comp_id _))).trans hr)))

/-! ### Values -/

section Values

open ModifiedTrace.Example TensorCat TensorCat.Pointed

/-- The ribbon category of the example. -/
def ribbon : RibbonStructure (Pointed b45) :=
  ⟨signTwist, isRibbon_signTwist⟩

/-- The value of a diagram in the example, with colours that are degrees. -/
def value {n m : ℕ} {r : Fin n → ZMod 4 × Bool} {s : Fin m → ZMod 4 × Bool} (T : Diagram r s) :
    ZMod 5 :=
  scalar (ribbon.tangleCalculus.map (T.tangleClass ob))

/-- The rows of two parallel strands and of a strand beside an arc. -/
def parallel (b : Bool) : Fin 2 → ZMod 4 × Bool := ![(1, b), (1, b)]

/-- A positive crossing gives the braiding `2`, a negative one its inverse `3`. -/
theorem value_crossing :
    value (Diagram.positive (parallel true) 0 (Diagram.nil _)) = 2 ∧
      value (Diagram.negative (parallel true) 0 (Diagram.nil _)) = 3 := by
  constructor <;> decide

/-- The circle with the end directed by `b` on the left. -/
def circle (b : Bool) :
    Diagram ((![((1 : ZMod 4), b), (1, !b)]) ∘ gapSkip 0)
      ((![((1 : ZMod 4), b), (1, !b)]) ∘ gapSkip 0) :=
  Diagram.cup _ 0 rfl (Diagram.cap _ 0 rfl (Diagram.nil _))

/-- Both circles give the dimension `4`. -/
theorem value_circle : value (circle true) = 4 ∧ value (circle false) = 4 := by
  constructor <;> decide

/-- The row in the middle of a zigzag. -/
def zigzagRow (b : Bool) : Fin 3 → ZMod 4 × Bool := ![(1, b), (1, !b), (1, b)]

/-- The zigzag that opens on the right and closes on the left. -/
def zigzag (b : Bool) : Diagram (zigzagRow b ∘ gapSkip 1) (zigzagRow b ∘ gapSkip 0) :=
  Diagram.cup _ 1 (by cases b <;> rfl) (Diagram.cap _ 0 rfl (Diagram.nil _))

/-- The zigzag that opens on the left and closes on the right. -/
def zagzig (b : Bool) : Diagram (zigzagRow b ∘ gapSkip 0) (zigzagRow b ∘ gapSkip 1) :=
  Diagram.cup _ 0 rfl (Diagram.cap _ 1 (by cases b <;> rfl) (Diagram.nil _))

/-- All zigzags give `1`. -/
theorem value_zigzag : value (zigzag true) = 1 ∧ value (zigzag false) = 1 ∧
    value (zagzig true) = 1 ∧ value (zagzig false) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The row in the middle of a curl on the right of a strand. -/
def curlRow (b : Bool) : Fin 3 → ZMod 4 × Bool := ![(1, b), (1, b), (1, !b)]

/-- A positive curl on the right of a strand. -/
def positiveCurl (b : Bool) :
    Diagram (curlRow b ∘ gapSkip 1) ((curlRow b ∘ ⇑(crossingPerm (0 : Fin 2))⁻¹) ∘ gapSkip 1) :=
  Diagram.cup _ 1 rfl (Diagram.positive _ 0 (Diagram.cap _ 1 (by cases b <;> rfl) (Diagram.nil _)))

/-- A negative curl on the right of a strand. -/
def negativeCurl (b : Bool) :
    Diagram ((curlRow b ∘ ⇑(crossingPerm (0 : Fin 2))⁻¹) ∘ gapSkip 1) (curlRow b ∘ gapSkip 1) :=
  Diagram.cup _ 1 (by cases b <;> rfl) (Diagram.negative _ 0 (Diagram.cap _ 1 rfl (Diagram.nil _)))

/-- A positive curl gives the twist `3`, a negative one its inverse `2`, in both directions. -/
theorem value_curl : value (positiveCurl true) = 3 ∧ value (positiveCurl false) = 3 ∧
    value (negativeCurl true) = 2 ∧ value (negativeCurl false) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- A curl is not a straight strand, and the two crossings differ. -/
theorem tangleClass_curl_ne :
    value (positiveCurl true) ≠ value (zigzag true) ∧
      value (Diagram.positive (parallel true) 0 (Diagram.nil _)) ≠
        value (Diagram.negative (parallel true) 0 (Diagram.nil _)) := by
  constructor <;> decide

/-- A straight strand of colour one is coloured by the sets that contain one. -/
theorem isColouredBy_strand_iff (S : Set (ZMod 4)) :
    (Diagram.nil ![((1 : ZMod 4), true)]).IsColouredBy S ↔ 1 ∈ S :=
  Fin.forall_fin_one

/-- Two straight strands of colours one and three are coloured by the sets that contain both. -/
theorem isColouredBy_strands_iff (S : Set (ZMod 4)) :
    (Diagram.nil ![((1 : ZMod 4), true), (3, true)]).IsColouredBy S ↔ 1 ∈ S ∧ 3 ∈ S :=
  Fin.forall_fin_two

/-- Non-example. A circle is coloured by the colours of its strand only, although its rows of
ends are empty. -/
theorem isColouredBy_circle_iff (S : Set (ZMod 4)) :
    (circle true).IsColouredBy S ↔ (1 : ZMod 4) ∈ S := by
  refine ⟨fun h => h.2.1 0, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact Fin.forall_fin_two.2 ⟨h, h⟩
  · exact Fin.forall_fin_two.2 ⟨h, h⟩
  · exact fun a => Fin.elim0 a

/-- Non-example. A circle is not isotopic to the empty diagram. -/
theorem not_isotopic_circle_nil : ¬ (circle true).Isotopic ob (Diagram.nil _) := fun h => by
  have : value (circle true) = value (Diagram.nil _) :=
    congrArg (fun f => scalar (ribbon.tangleCalculus.map f)) h
  revert this
  decide

/-- Non-example. A circle and the empty diagram draw no common tangle. -/
theorem not_draws_circle_nil (f : Tangle ob _ _) :
    ¬ ((circle true).Draws ob f ∧ (Diagram.nil _).Draws ob f) := fun h =>
  not_isotopic_circle_nil (h.1.trans h.2.symm)

/-- Stacking keeps the crossings: a positive crossing below no slice has the value `2`. -/
theorem value_append_crossing :
    value ((Diagram.positive (parallel true) 0 (Diagram.nil _)).append (Diagram.nil _)) = 2 := by
  decide

/-- Stacking adds no slices: a circle below no slice has the value `4` of the circle. -/
theorem value_append_nil : value ((circle true).append (Diagram.nil _)) = 4 := by decide

/-- Strands of two colours cross: their two ends are exchanged by a diagram. -/
theorem nonempty_diagram_two_colours :
    Nonempty (Diagram ![((1 : ZMod 4), true), (2, true)] ![((2 : ZMod 4), true), (1, true)]) := by
  have h : (![((1 : ZMod 4), true), (2, true)] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) =
      ![((2 : ZMod 4), true), (1, true)] := by decide
  exact ⟨h ▸ Diagram.positive _ (0 : Fin (2 - 1)) (Diagram.nil _)⟩

/-- Two parallel strands of one colour. -/
abbrev twoStrands : Fin 2 → ZMod 4 × Bool := fun _ => (1, true)

/-- Non-example. The two crossings of open strands are not isotopic. -/
theorem not_isotopic_crossings : ¬ (Diagram.positive twoStrands 0
    (Diagram.nil twoStrands)).Isotopic ob
      (Diagram.negative twoStrands 0 (Diagram.nil twoStrands)) :=
  fun h => by
    have : value (Diagram.positive twoStrands 0 (Diagram.nil twoStrands)) =
        value (Diagram.negative twoStrands 0 (Diagram.nil twoStrands)) :=
      congrArg (fun f => scalar (ribbon.tangleCalculus.map f)) h
    revert this
    decide

/-- Non-example. The two crossings of open strands draw no common tangle. -/
theorem not_draws_crossings (f : Tangle ob twoStrands twoStrands) :
    ¬ ((Diagram.positive twoStrands 0 (Diagram.nil twoStrands)).Draws ob f ∧
      (Diagram.negative twoStrands 0 (Diagram.nil twoStrands)).Draws ob f) := fun h =>
  not_isotopic_crossings (h.1.trans h.2.symm)

/-- The positive crossing of two parallel strands. -/
def positiveCrossing : Diagram twoStrands twoStrands :=
  Diagram.positive twoStrands 0 (Diagram.nil twoStrands)

/-- The negative crossing of two parallel strands. -/
def negativeCrossing : Diagram twoStrands twoStrands :=
  Diagram.negative twoStrands 0 (Diagram.nil twoStrands)

/-- **The first diagram of a stack is the lower one**: read from the bottom, a stack of a positive
and a negative crossing starts with the positive one. -/
theorem append_crossings :
    positiveCrossing.append negativeCrossing = Diagram.positive twoStrands 0 negativeCrossing :=
  rfl

/-- A circle of the colour `c` between empty rows. -/
def circleColour (c : ZMod 4) : Diagram (Fin.elim0 : Fin 0 → ZMod 4 × Bool) Fin.elim0 :=
  (funext fun a => a.elim0 :
    (![(c, true), (c, false)]) ∘ gapSkip 0 = (Fin.elim0 : Fin 0 → ZMod 4 × Bool)) ▸
  Diagram.cup ![(c, true), (c, false)] 0 rfl (Diagram.cap _ 0 rfl (Diagram.nil _))

/-- Non-example. Circles of two colours are not isotopic. -/
theorem not_isotopic_circle_colours :
    ¬ (circleColour 1).Isotopic ob (circleColour 0) :=
  KhovanovStudies.WebsterIsotopy.not_isotopic_loop_of_ne
    (fun a b h => by simpa [ob] using h) (by decide) _

/-- Example. The two crossings of one pair of strands cancel up to isotopy. -/
theorem isotopic_crossings : (Diagram.positive (parallel true) 0
    (Diagram.negative (parallel true) 0 (Diagram.nil _))).Isotopic ob (Diagram.nil _) :=
  isotopic_positive_negative ob _ _ _

end Values

end FoamCat.WebsterDiagramSanity
