/-
The contraction map of two resolved tangle diagrams that are stacked.
-/
import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Khovanov.ArcAlgebra.Stack

/-!
# Contracting the middle line

For resolutions `b` of a code `D₂` and `a` of a code `D₁` that can be stacked, Khovanov's map
`ψ : F(b) ⊗ F(a) → F(b a)` is zero on the summands whose middle matchings differ and is otherwise
the map of the minimal cobordism that contracts the middle matching and its mirror image.

## Main definitions

* `KhovanovArc.composeMap`: the map `ψ`.
-/

open TangleB TemperleyLiebB

namespace KhovanovArc

variable {k m n : ℕ} (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m))

/-- The points of two codes together. -/
abbrev PairPoint : Type :=
  Point D₁ ⊕ Point D₂

instance : DecidableEq (PairPoint D₂ D₁) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Point D₁)))
    (inferInstanceAs (DecidableEq (Point D₂)))

/-- Two points of the two codes are next to each other on the surface that contracts the middle:
linked in one of the codes by its closing pairing, or middle end points at the same place. -/
def PairLinked (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) :
    PairPoint D₂ D₁ → PairPoint D₂ D₁ → Prop
  | Sum.inl p, Sum.inl q => Linked D₁ f₁ p q
  | Sum.inr p, Sum.inr q => Linked D₂ f₂ p q
  | Sum.inl p, Sum.inr q => ∃ j : Fin (2 * m),
      p = Sum.inl (Sum.inr (Sum.inr j)) ∧ q = Sum.inl (Sum.inr (Sum.inl j))
  | Sum.inr _, Sum.inl _ => False

instance (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) :
    DecidableRel (PairLinked D₂ D₁ f₂ f₁) := fun p q =>
  match p, q with
  | Sum.inl p, Sum.inl q => inferInstanceAs (Decidable (Linked D₁ f₁ p q))
  | Sum.inr p, Sum.inr q => inferInstanceAs (Decidable (Linked D₂ f₂ p q))
  | Sum.inl p, Sum.inr q => inferInstanceAs (Decidable (∃ j : Fin (2 * m),
      p = Sum.inl (Sum.inr (Sum.inr j)) ∧ q = Sum.inl (Sum.inr (Sum.inl j))))
  | Sum.inr _, Sum.inl _ => isFalse id

/-- The components of the surface that contracts the middle line. -/
def pairSetoid (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) : Setoid (PairPoint D₂ D₁) :=
  Relation.EqvGen.setoid (PairLinked D₂ D₁ f₂ f₁)

instance (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) :
    DecidableRel (pairSetoid D₂ D₁ f₂ f₁).r :=
  decidableRelEqvGen (PairLinked D₂ D₁ f₂ f₁)

/-- A dart of the two codes as a point of the two codes. -/
def dartPoint : D₁.Dart ⊕ D₂.Dart → PairPoint D₂ D₁ :=
  Sum.map Sum.inl Sum.inl

/-- A point of the two codes on each closed component without crossings of the stack: those of the
upper code come first, then those of the lower code, then one for each middle pair at which a
circle closes, in their order. -/
def loopPoint (l : Fin (D₂.stack D₁).loops) : PairPoint D₂ D₁ :=
  if h₂ : l.1 < D₂.loops then Sum.inr (Sum.inr ⟨l, h₂⟩)
  else if h₁ : l.1 < D₂.loops + D₁.loops then Sum.inl (Sum.inr ⟨l.1 - D₂.loops, by omega⟩)
  else dartPoint D₂ D₁ (Sum.inl (Sum.inr (Sum.inr (PD.closingJoin D₂ D₁ l h₁))))

/-- A point of the stack as a point of the two codes. -/
def stackPoint : Point (D₂.stack D₁) → PairPoint D₂ D₁ :=
  Sum.elim (fun x => dartPoint D₂ D₁ (PD.stackIncl D₂ D₁ x)) (loopPoint D₂ D₁)

variable {D₂ D₁}

/-- Joining pairs of darts that lie in one class keeps each dart in the class of its partner. -/
theorem eqvGen_foldl_joinStep {W : Type*} [DecidableEq W] {R : W → W → Prop} :
    ∀ (L : List (W × W)), (∀ y ∈ L, Relation.EqvGen R y.1 y.2) → ∀ s : (W → W) × ℕ,
      (∀ w, Relation.EqvGen R w (s.1 w)) → ∀ w, Relation.EqvGen R w ((L.foldl joinStep s).1 w) := by
  intro L
  induction L with
  | nil => exact fun _ _ h => h
  | cons y L ih =>
    intro hL s hs
    refine ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) _ fun w => ?_
    have hy := hL y List.mem_cons_self
    simp only [joinStep, splice]
    split_ifs with h1 h2 h3
    all_goals first
      | exact Relation.EqvGen.refl _
      | exact Relation.EqvGen.trans _ _ _ (h2 ▸ hs w) (Relation.EqvGen.trans _ _ _ hy (hs y.2))
      | exact Relation.EqvGen.trans _ _ _ (h3 ▸ hs w)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hy) (hs y.1))
      | exact hs w

/-- An arc of the stack stays in one component of the surface. -/
theorem stackPoint_edge (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart)
    (x : (D₂.stack D₁).Dart) : pairSetoid D₂ D₁ f₂ f₁ (stackPoint D₂ D₁ (Sum.inl x))
      (stackPoint D₂ D₁ (Sum.inl ((D₂.stack D₁).edge x))) := by
  show Relation.EqvGen (PairLinked D₂ D₁ f₂ f₁) (dartPoint D₂ D₁ (PD.stackIncl D₂ D₁ x))
    (dartPoint D₂ D₁ (PD.stackIncl D₂ D₁ (PD.stackEdge D₂ D₁ x)))
  refine (congrArg (fun u => Relation.EqvGen (PairLinked D₂ D₁ f₂ f₁) _ (dartPoint D₂ D₁ u))
    (PD.stackIncl_stackEdge D₂ D₁ x)).mpr ?_
  let R : D₁.Dart ⊕ D₂.Dart → D₁.Dart ⊕ D₂.Dart → Prop := fun u v =>
    PairLinked D₂ D₁ f₂ f₁ (dartPoint D₂ D₁ u) (dartPoint D₂ D₁ v)
  have key : ∀ {u v}, Relation.EqvGen R u v →
      Relation.EqvGen (PairLinked D₂ D₁ f₂ f₁) (dartPoint D₂ D₁ u) (dartPoint D₂ D₁ v) :=
    fun {u v} h => by
      induction h with
      | rel a b h => exact Relation.EqvGen.rel _ _ h
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  refine key (eqvGen_foldl_joinStep _ (fun y hy => ?_) _ (fun w => ?_) _)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩
  · rcases w with w | w <;> exact Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The resolution of the stack at a crossing of the upper code. -/
theorem stackIncl_smooth_castAdd (s₂ : D₂.State) (s₁ : D₁.State) (l : Fin D₂.numCrossings)
    (i : ZMod 4) :
    PD.stackIncl D₂ D₁
        (Sum.inl ((D₂.stack D₁).smooth (Fin.append s₂ s₁) (Fin.castAdd D₁.numCrossings l, i))) =
      Sum.inr (Sum.inl (D₂.smooth s₂ (l, i))) := by
  have h : ((D₂.stack D₁).isOver (Fin.castAdd D₁.numCrossings l, i) =
      Fin.append s₂ s₁ (Fin.castAdd D₁.numCrossings l)) = (D₂.isOver (l, i) = s₂ l) := by
    simp [PD.isOver, PD.stack, PD.stackOddOver]
  unfold PD.smooth
  by_cases hl : D₂.isOver (l, i) = s₂ l
  · exact (congrArg (PD.stackIncl D₂ D₁ ∘ Sum.inl) (if_pos (h.mpr hl))).trans
      ((PD.stackIncl_castAdd D₂ D₁ l _).trans
        (congrArg (Sum.inr ∘ Sum.inl) (if_pos hl).symm))
  · exact (congrArg (PD.stackIncl D₂ D₁ ∘ Sum.inl) (if_neg (mt h.mp hl))).trans
      ((PD.stackIncl_castAdd D₂ D₁ l _).trans
        (congrArg (Sum.inr ∘ Sum.inl) (if_neg hl).symm))

/-- The resolution of the stack at a crossing of the lower code. -/
theorem stackIncl_smooth_natAdd (s₂ : D₂.State) (s₁ : D₁.State) (r : Fin D₁.numCrossings)
    (i : ZMod 4) :
    PD.stackIncl D₂ D₁
        (Sum.inl ((D₂.stack D₁).smooth (Fin.append s₂ s₁) (Fin.natAdd D₂.numCrossings r, i))) =
      Sum.inl (Sum.inl (D₁.smooth s₁ (r, i))) := by
  have h : ((D₂.stack D₁).isOver (Fin.natAdd D₂.numCrossings r, i) =
      Fin.append s₂ s₁ (Fin.natAdd D₂.numCrossings r)) = (D₁.isOver (r, i) = s₁ r) := by
    simp [PD.isOver, PD.stack, PD.stackOddOver]
  unfold PD.smooth
  by_cases hr : D₁.isOver (r, i) = s₁ r
  · exact (congrArg (PD.stackIncl D₂ D₁ ∘ Sum.inl) (if_pos (h.mpr hr))).trans
      ((PD.stackIncl_natAdd D₂ D₁ r _).trans
        (congrArg (Sum.inl ∘ Sum.inl) (if_pos hr).symm))
  · exact (congrArg (PD.stackIncl D₂ D₁ ∘ Sum.inl) (if_neg (mt h.mp hr))).trans
      ((PD.stackIncl_natAdd D₂ D₁ r _).trans
        (congrArg (Sum.inl ∘ Sum.inl) (if_neg hr).symm))

variable {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} {c : Matching n}
  {d : Matching m} {e : Matching k}

/-- The closing pairing of the stack is that of one of the two codes. -/
theorem stackPoint_closing (hs : s = Fin.append s₂ s₁) (x : (D₂.stack D₁).Dart) :
    pairSetoid D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d) (stackPoint D₂ D₁ (Sum.inl x))
      (stackPoint D₂ D₁ (Sum.inl (closing (D₂.stack D₁) s c e x))) := by
  subst hs
  refine Relation.EqvGen.rel _ _ ?_
  rcases x with ⟨l, i⟩ | i | j
  · induction l using Fin.addCases with
    | left l =>
      exact cast (congrArg₂ (PairLinked D₂ D₁ _ _)
        (congrArg (dartPoint D₂ D₁) (PD.stackIncl_castAdd D₂ D₁ l i).symm)
        (congrArg (dartPoint D₂ D₁) (stackIncl_smooth_castAdd s₂ s₁ l i).symm))
        (show PairLinked D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d)
          (Sum.inr (Sum.inl (Sum.inl (l, i)))) (Sum.inr (Sum.inl (Sum.inl (D₂.smooth s₂ (l, i)))))
          from Or.inr rfl)
    | right r =>
      exact cast (congrArg₂ (PairLinked D₂ D₁ _ _)
        (congrArg (dartPoint D₂ D₁) (PD.stackIncl_natAdd D₂ D₁ r i).symm)
        (congrArg (dartPoint D₂ D₁) (stackIncl_smooth_natAdd s₂ s₁ r i).symm))
        (show PairLinked D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d)
          (Sum.inl (Sum.inl (Sum.inl (r, i)))) (Sum.inl (Sum.inl (Sum.inl (D₁.smooth s₁ (r, i)))))
          from Or.inr rfl)
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- The component of a circle of the stack. -/
def pieceOfStack (hs : s = Fin.append s₂ s₁) :
    Circle (D₂.stack D₁) s c e →
      Quotient (pairSetoid D₂ D₁ (closing D₂ s₂ d e) (closing D₁ s₁ c d)) :=
  Quotient.map (stackPoint D₂ D₁) fun x y h => by
    induction h with
    | rel p q hpq =>
      rcases p with p | p <;> rcases q with q | q
      · rcases hpq with rfl | rfl
        · exact stackPoint_edge _ _ p
        · exact stackPoint_closing hs p
      all_goals exact hpq.elim
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The component of a circle of the upper closure. -/
def pieceOfUpper (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) :
    Quotient (circleSetoid D₂ f₂) → Quotient (pairSetoid D₂ D₁ f₂ f₁) :=
  Quotient.map Sum.inr fun x y h => by
    induction h with
    | rel p q hpq => exact Relation.EqvGen.rel _ _ hpq
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The component of a circle of the lower closure. -/
def pieceOfLower (f₂ : D₂.Dart → D₂.Dart) (f₁ : D₁.Dart → D₁.Dart) :
    Quotient (circleSetoid D₁ f₁) → Quotient (pairSetoid D₂ D₁ f₂ f₁) :=
  Quotient.map Sum.inl fun x y h => by
    induction h with
    | rel p q hpq => exact Relation.EqvGen.rel _ _ hpq
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The matrix of the contraction of the middle: one saddle for each arc of the middle matching,
that is for two middle end points. -/
def composeSurfaceCoeff (hs : s = Fin.append s₂ s₁) (ℓ₂ : Circle D₂ s₂ d e → Bool)
    (ℓ₁ : Circle D₁ s₁ c d → Bool) (ℓ : Circle (D₂.stack D₁) s c e → Bool) : ℤ :=
  let f₂ := closing D₂ s₂ d e
  let f₁ := closing D₁ s₁ c d
  let ι : Circle D₂ s₂ d e ⊕ Circle D₁ s₁ c d → Quotient (pairSetoid D₂ D₁ f₂ f₁) :=
    Sum.elim (pieceOfUpper f₂ f₁) (pieceOfLower f₂ f₁)
  let ο : Circle (D₂.stack D₁) s c e → Quotient (pairSetoid D₂ D₁ f₂ f₁) := pieceOfStack hs
  let saddles (p : Quotient (pairSetoid D₂ D₁ f₂ f₁)) : ℕ :=
    (Finset.univ.filter fun j : Fin (2 * m) =>
      Quotient.mk (pairSetoid D₂ D₁ f₂ f₁) (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) = p).card / 2
  surfaceCoeff ι ο (genusOfSaddles ι ο saddles) (Sum.elim ℓ₂ ℓ₁) ℓ

/-- The matrix of `ψ` on generators: zero unless the middle matchings agree and the outer ones are
kept. -/
def composeCoeff (hs : s = Fin.append s₂ s₁) (v₂ : Generator D₂ s₂) (v₁ : Generator D₁ s₁)
    (w : Generator (D₂.stack D₁) s) : ℤ :=
  match v₂, v₁, w with
  | ⟨(d', e), ℓ₂⟩, ⟨(c, d), ℓ₁⟩, ⟨(c', e'), ℓ⟩ =>
    if h : d' = d ∧ c' = c ∧ e' = e then
      composeSurfaceCoeff hs (h.1 ▸ ℓ₂) ℓ₁ (h.2.1 ▸ h.2.2 ▸ ℓ)
    else 0

/-- Khovanov's contraction `ψ : F(b) × F(a) → F(b a)` for resolutions `b = D₂(s₂)` and
`a = D₁(s₁)`, bilinear: on the summands `F(W(e) b d')` and `F(W(d) a c)` it is zero unless
`d' = d`, and is then the map of the minimal cobordism that contracts `d W(d)` to vertical
segments.

See more: khovanov-functor-valued-tangles p.24
Convention: `b a` is the resolution `s` of the stack over `s₂`, `s₁`; its loops are matched to circles by `loopPoint`, those made in the middle in the order they close, joining from the left. The shifts `{n+m}`, `{n}` are the `+ n` in `Generator.degree`: `ψ` adds degrees. -/
def composeMap (hs : s = Fin.append s₂ s₁) :
    (Generator D₂ s₂ → ℤ) →ₗ[ℤ] (Generator D₁ s₁ → ℤ) →ₗ[ℤ]
      (Generator (D₂.stack D₁) s → ℤ) :=
  bilinearOfCoeff (composeCoeff hs)

end KhovanovArc
