/-
Tests for scalar lifts and weights.
-/
import Canon.Export.LinkHom.ScalarLift
import Canon.Lemmas.ClarkMorrisonWalker.EmptyObject
import Canon.Lemmas.Export.LinkHom.CircleWeights
import Canon.Lemmas.Export.LinkHom.EmptyComparison
import Canon.Lemmas.Export.LinkHom.ScalarLiftLaws

/-!
# Tests for scalar lifts and weights

Under two comparisons every chain map of the brackets has exactly one `c`-fold lift, lifts compose,
the lift of the identity is the identity, and over the Gaussian integers the scalar is determined.
The circles counted for a colour and for the opposite colour are together all circles of the
oriented resolution iff the colour is one on each circle; on the unknot with one crossing there is
one of each.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Export.ScalarLiftSanity

open BarNatan CategoryTheory ClarkMorrisonWalker Sum

section Laws

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}
  {so : LinearOrder (Fin X.numCrossings → Bool)} {so' : LinearOrder (Fin Y.numCrossings → Bool)}
  {so'' : LinearOrder (Fin Z.numCrossings → Bool)}

/-- Two states have one height in the disoriented complexes iff they have one degree in the
brackets. -/
theorem stateHeight_eq_iff {a : X.State} {b : Y.State} :
    Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a ↔
      (cubeHeight a : ℤ) - X.numNegative = cubeHeight b - Y.numNegative := by
  rw [stateHeight_toCode, stateHeight_toCode, eq_comm]

/-- **Composition.** Lifts of entries compose, and their scalars multiply. -/
theorem isEntryLift_comp {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {κ'' : FormalComparison R ω Z} {c d : R} {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {φ' : recordComplex R ω Y ⟶ recordComplex R ω Z}
    {f : ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)}
    {g : ∀ (a : Y.State) (b : Z.State), Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (Z.smoothing b)}
    (hφ : IsEntryLift κ κ' c φ f) (hφ' : IsEntryLift κ' κ'' d φ' g) :
    IsEntryLift κ κ'' (c * d) (φ ≫ φ') (compEntry f g) :=
  hφ.comp hφ'

/-- **Link.** A lift up to a unit is a unit times a lift. -/
theorem isLiftUpToUnit_iff_isEntryLift {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')} :
    IsLiftUpToUnit κ κ' φ f ↔ ∃ u : Rˣ, IsEntryLift κ κ' (u : R) φ f :=
  Iff.rfl

/-- **Identity.** Under every comparison the lift of the identity of the bracket is the
identity. -/
theorem isScalarLift_one_id (κ : FormalComparison R ω X) :
    IsScalarLift (so := so) (so' := so) κ κ (1 : R) (𝟙 _) (𝟙 _) :=
  isScalarLift_id (fun _ => (one_smul R _).symm) (one_mul 1)

/-- **Composition.** Lifts of chain maps compose, and their scalars multiply. -/
theorem isScalarLift_comp {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {κ'' : FormalComparison R ω Z} {c d : R} {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {φ' : recordComplex R ω Y ⟶ recordComplex R ω Z}
    {ψ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')}
    {ψ' : (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so') ⟶
      (toKob 0).obj (khovanovBracket Z Fin.instLinearOrder so'')}
    (h : IsScalarLift κ κ' c φ ψ) (h' : IsScalarLift κ' κ'' d φ' ψ') :
    IsScalarLift κ κ'' (c * d) (φ ≫ φ') (ψ ≫ ψ') :=
  h.comp h'

/-- **Link.** For entries that keep the degree, to be a lift up to a unit of them is to be a unit
times the lift of their chain map. -/
theorem isLiftUpToUnit_iff {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (hf : IsChainMap X Y f)
    (hsupp : ∀ a a', (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative →
      f a a' = 0) :
    IsLiftUpToUnit κ κ' φ f ↔
      ∃ u : Rˣ, IsScalarLift κ κ' (u : R) φ (bracketMap X Y so so' f hf) := by
  refine ⟨fun ⟨u, hu⟩ => ⟨u, f, hf, rfl, hu⟩, fun ⟨u, g, hg, e, hφ⟩ => ⟨u, fun a b => ?_⟩⟩
  by_cases h : Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
  · rw [hφ, entry_eq_of_bracketMap_eq e (stateHeight_eq_iff.1 h)]
  · rw [chainEntry_eq_zero _ h, hsupp a b fun e => h (stateHeight_eq_iff.2 e)]
    exact ((congrArg ((u : R) • ·) (conjEntry κ κ' a b).map_zero).trans (smul_zero _)).symm

end Laws

/-- **The scalar is determined.** On the unknot with one crossing, over the Gaussian integers and
under one comparison, the identity is `c` times the lift of the identity for `c = 1` alone. -/
theorem isScalarLift_curl_id_iff {so : LinearOrder ClosedCurl.curl.State} {c : GaussianInt}
    (κ : FormalComparison GaussianInt gaussianI ClosedCurl.curl) :
    IsScalarLift (so := so) (so' := so) κ κ c (𝟙 _) (𝟙 _) ↔ c = 1 :=
  (ClosedCurl.isScalarLift_id_iff (v := 1) fun _ => (one_smul _ _).symm).trans (by rw [mul_one])

/-- The zero map is zero times the lift of every family of formal entries. -/
theorem isEntryLift_zero : ∀ {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y)
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')),
    IsEntryLift κ κ' (0 : R) 0 f := by
  intro R _ ω X Y κ κ' f a a'
  refine Eq.trans ?_ (zero_smul R _).symm
  unfold chainEntry
  split_ifs <;> rfl

/-- **Existence and uniqueness.** Under two comparisons every chain map between the brackets has,
for every scalar `c`, exactly one `c`-fold lift. -/
theorem existsUnique_isScalarLift : ∀ {R : Type} [CommRing R] {ω : Rˣ}
    {X Y : OrientedTangleDiagram []} (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y)
    (so : LinearOrder (Fin X.numCrossings → Bool)) (so' : LinearOrder (Fin Y.numCrossings → Bool))
    (c : R) (ψ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')),
    ∃! φ : recordComplex R ω X ⟶ recordComplex R ω Y, IsScalarLift κ κ' c φ ψ := by
  intro R _ ω X Y κ κ' so so' c ψ
  obtain ⟨f, hf, hψ, -, hsupp⟩ := exists_eq_bracketMap ψ
  obtain ⟨φ, hφ⟩ := exists_hom_conj κ κ' c f hf hsupp
  refine ⟨φ, ⟨f, hf, hψ, hφ⟩, fun φ' ⟨g, hg, hψ', hφ'⟩ => hom_ext_chainEntry fun a b => ?_⟩
  by_cases h : Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
  · rw [hφ', hφ, entry_eq_of_bracketMap_eq (hψ.symm.trans hψ') (stateHeight_eq_iff.1 h)]
    rfl
  · rw [chainEntry_eq_zero _ h, chainEntry_eq_zero _ h]

/-- On the empty diagram the identity is one times the lift of every chain map with identities on
the diagonal, with the sign `1` and not `-1`. -/
theorem isScalarLift_of_diag_id : ∀ (R : Type) [CommRing R] (ω : Rˣ)
    (so : LinearOrder (Fin EmptyComparison.diagram.numCrossings → Bool))
    (f : ∀ (a a' : EmptyComparison.diagram.State),
      Cob3l.of (EmptyComparison.diagram.smoothing a) ⟶
        Cob3l.of (EmptyComparison.diagram.smoothing a'))
    (hf : IsChainMap EmptyComparison.diagram EmptyComparison.diagram f),
    (∀ a, f a a = 𝟙 _) →
    IsScalarLift (EmptyComparison.comparison R ω) (EmptyComparison.comparison R ω) (1 : R) (𝟙 _)
      (bracketMap EmptyComparison.diagram EmptyComparison.diagram so so f hf) := by
  intro R _ ω so f hf hd
  obtain rfl : f = cubeDelta fun v => Cob3l.of (EmptyComparison.diagram.smoothing v) := by
    funext a a'
    obtain rfl : a = a' := funext fun c => c.elim0
    exact (hd a).trans
      (cubeDelta_self (fun v => Cob3l.of (EmptyComparison.diagram.smoothing v)) a).symm
  rw [bracketMap_cubeDelta]
  exact isScalarLift_one_id _

/-- Over the integers modulo two the identity of the empty diagram is not zero times a lift. -/
theorem not_isScalarLift_id_zero
    (so : LinearOrder (Fin EmptyComparison.diagram.numCrossings → Bool))
    (ψ : (toKob 0).obj (khovanovBracket EmptyComparison.diagram Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket EmptyComparison.diagram Fin.instLinearOrder so)) :
    ¬ IsScalarLift (EmptyComparison.comparison (ZMod 2) 1)
      (EmptyComparison.comparison (ZMod 2) 1) (0 : ZMod 2) (𝟙 _) ψ := by
  rintro ⟨f, -, -, hentry⟩
  have hT := EmptyComparison.bare_target Fin.elim0
  have := hT.circle
  have := hT.source
  have := hT.sink
  refine DisCob.id_ne_zero_of_isEmpty (R := ZMod 2) 1
    (EmptyComparison.diagram.toCode.1.disorientedSmoothing EmptyComparison.diagram.toCode.2
      Fin.elim0) ?_
  have h := hentry Fin.elim0 Fin.elim0
  rw [zero_smul] at h
  exact (((dif_pos rfl).trans (Mat_.id_apply_self _ _)).symm.trans h)

/-- A circle coloured `true` has weight one. -/
theorem colourWeight_circle : ∀ b : Bool,
    colourWeight (OrientedTangleDiagram.circles 1 fun _ => b) (fun _ => true) = 1 := by
  intro b
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨Sum.inl (0 : Fin 1), ?_⟩, ?_⟩
  · simp only [loopColour, decide_eq_true_eq]
    exact fun _ _ => trivial
  · rintro ⟨l, -⟩
    refine Subtype.ext ?_
    rcases l with l | p | ⟨l, -⟩
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
    · exact p.1.elim0
    · induction l using Quot.ind with
      | _ x =>
        rcases x with (q | y) | y
        exacts [q.elim0, y.1.elim0, y.1.elim0]

/-- A circle coloured `false` has weight zero. -/
theorem colourWeight_circle_false : ∀ b : Bool,
    colourWeight (OrientedTangleDiagram.circles 1 fun _ => b) (fun _ => false) = 0 := by
  intro b
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨l, hl⟩ => ?_⟩)
  simp only [loopColour, decide_eq_true_eq] at hl
  rcases l with l | p | ⟨l, -⟩
  · exact Bool.false_ne_true (hl (Sum.inr l) rfl)
  · exact p.1.elim0
  · induction l using Quot.ind with
    | _ x =>
      rcases x with (q | y) | y
      exacts [q.elim0, y.1.elim0, y.1.elim0]

/-- **Complementary colours.** The circles counted for a colour and for the opposite colour are
together as many as the circles of the oriented resolution iff the colour is one on each circle. -/
theorem colourWeight_add_colourWeight_not {X : OrientedTangleDiagram []}
    (k : CodePoint X.toCode → Bool) :
    colourWeight X k + colourWeight X (fun p => !k p) =
        Nat.card (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop ↔
      ∀ p q, loopThrough X (X.toCode.1.orientedState X.toCode.2) p =
        loopThrough X (X.toCode.1.orientedState X.toCode.2) q → k p = k q :=
  colourWeight_add_not_eq_iff k

/-- **The unknot with one crossing.** Each of the two circles of its oriented resolution is counted
iff both of its points have the colour `true`: a colour that is not one on a circle does not count
it. -/
theorem colourWeight_curl : ∀ (b : Bool) (k : CodePoint (ClosedCurl.diagram b).toCode → Bool),
    let k' := fun i : ZMod 4 => k (inl ((0 : Fin 1), i))
    colourWeight (ClosedCurl.diagram b) k = (k' 0 && k' 3).toNat + (k' 1 && k' 2).toNat :=
  ClosedCurl.colourWeight_diagram

/-- The colour that differs at the crossing has weight one. -/
theorem colourWeight_curl_colour (b : Bool) :
    colourWeight (ClosedCurl.diagram b) (ClosedCurl.colour b) = 1 :=
  ClosedCurl.colourWeight_colour b

end Export.ScalarLiftSanity

end
