/-
The Kauffman bracket of a tangle diagram at a sixth root of unity: an invariant of the
Reidemeister moves that tells over from under.
-/
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarRelabel
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube
import Canon.Lemmas.BarNatan.TangleRecord

/-!
# The Kauffman bracket of a tangle diagram at a sixth root of unity

The Kauffman bracket of a tangle diagram is the sum over its states of `A` to the number of
`0`-smoothings minus the number of `1`-smoothings, times `-A² - A⁻²` to the number of closed
curves of the smoothing, times the pairing of the ends by the arcs of the smoothing.  At a
primitive sixth root of unity `A` the closed curves count `1` and the curl of the first
Reidemeister move costs the factor `-A³ = 1`, so the bracket is unchanged by all three moves.
Here `A = 3` in `ZMod 7`.  The value tells over from under: the crossing and the crossing with
the other strand on top have different brackets, and so do the two sides of the third move as
soon as one crossing is changed on one side.

## Main definitions

* `BarNatan.TangleDiagram.kauffmanSum`: the bracket at `A = 3` in `ZMod 7`, as the function that
  gives the coefficient of every pairing of the ends.

## Main results

* `BarNatan.TangleDiagram.CodeIso.kauffmanSum_eq`: records of one diagram have the same
  bracket.
* `BarNatan.PlanarArcCode.IsPlacement.kauffmanSum_congr`: the bracket of a composite diagram depends
  only on the brackets of the pieces.
* `BarNatan.TangleDiagram.kauffmanSum_kink`, `BarNatan.TangleDiagram.kauffmanSum_bigon`,
  `BarNatan.TangleDiagram.kauffmanSum_triangle`: the pictures of the three moves.
-/

namespace BarNatan

/-- Two sums of weights over the indices with a given value agree for every value as soon as
they agree for the values that occur. -/
theorem sum_ite_eq_of_forall {ι ι' M R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq M]
    [AddCommMonoid R] (P : ι → M) (P' : ι' → M) (w : ι → R) (w' : ι' → R)
    (h : ∀ s₀, ∑ s, (if P s = P s₀ then w s else 0) =
      ∑ s', if P' s' = P s₀ then w' s' else 0)
    (h' : ∀ s₀, ∑ s, (if P s = P' s₀ then w s else 0) =
      ∑ s', if P' s' = P' s₀ then w' s' else 0)
    (m : M) : ∑ s, (if P s = m then w s else 0) = ∑ s', if P' s' = m then w' s' else 0 := by
  by_cases h1 : ∃ s₀, P s₀ = m
  · obtain ⟨s₀, rfl⟩ := h1
    exact h s₀
  · by_cases h2 : ∃ s₀, P' s₀ = m
    · obtain ⟨s₀, rfl⟩ := h2
      exact h' s₀
    · rw [Finset.sum_eq_zero fun s _ => if_neg fun e => h1 ⟨s, e⟩,
        Finset.sum_eq_zero fun s _ => if_neg fun e => h2 ⟨s, e⟩]

namespace TangleDiagram

variable {k : ℕ}

/-- The weight of a state of a tangle diagram in the Kauffman bracket at `A = 3` in `ZMod 7`: a
factor `A = 3` for every crossing with its `0`-smoothing and a factor `A⁻¹ = 5` for every
crossing with its `1`-smoothing. -/
def stateWeight (T : TangleDiagram k) (s : T.State) : ZMod 7 := ∏ c, if s c then 5 else 3

/-- The Kauffman bracket of a tangle diagram at the primitive sixth root of unity `A = 3` of
`ZMod 7`, where a closed curve counts `-A² - A⁻² = 1`: the coefficient of the pairing `m` of the
ends is the sum of the weights of the states whose smoothing joins the ends as `m` does. -/
def kauffmanSum (T : TangleDiagram k) (m : Fin k → Fin k) : ZMod 7 :=
  ∑ s : T.State, if (T.smoothing s).pair = m then T.stateWeight s else 0

/-- Two records with the same crossings, arcs and over strands have the same bracket. -/
theorem CodeIso.kauffmanSum_eq {T T' : TangleDiagram k} (h : T.CodeIso T') :
    T.kauffmanSum = T'.kauffmanSum := by
  obtain ⟨-, e, r, hp, ho⟩ := h
  funext m
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun s => ?_
  have h1 : (T'.smoothing (Equiv.arrowCongr e (Equiv.refl Bool) s)).pair = (T.smoothing s).pair :=
    funext fun q => smoothing_pair_relabel hp
      (fun i => crossingRot (T.oddOver i) (s i) (r i) (T'.oddOver (e i)) _ (ho i)
        (by simp [Equiv.arrowCongr])) q
  have h2 : T'.stateWeight (Equiv.arrowCongr e (Equiv.refl Bool) s) = T.stateWeight s :=
    (Fintype.prod_equiv e _ _ fun c => by simp [Equiv.arrowCongr]).symm
  rw [h1, h2]

end TangleDiagram

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- The arcs of the smoothing obtained by placing smoothings into the holes of an arc diagram
depend only on the arcs of the smoothings placed. -/
theorem smoothing_pair_congr (D : ArcDiagram (Fin d) ks k) {P P' : ∀ i, Smoothing (ks i)}
    (h : ∀ i, (P i).pair = (P' i).pair) : (D.smoothing P).pair = (D.smoothing P').pair := by
  have h1 : D.smoothingPair P = D.smoothingPair P' := by
    funext q
    have h3 : (fun i => ((P i).toArcDiagram).pair) = fun i => ((P' i).toArcDiagram).pair :=
      funext fun i => by
        change Sum.map (P i).pair id = Sum.map (P' i).pair id
        rw [h i]
    have h2 : substArc D (fun i => (P i).toArcDiagram) =
        substArc D fun i => (P' i).toArcDiagram :=
      congrArg (fun f => Sum.map D.pair (Sigma.map id f)) h3
    change Sum.elim id _
        (substProj _ (through (substArc D fun i => (P i).toArcDiagram) substSeam _)) =
      Sum.elim id _
        (substProj _ (through (substArc D fun i => (P' i).toArcDiagram) substSeam _))
    rw [h2]
  funext q
  simp only [ArcDiagram.smoothing, h1]

/-- The state of a composite tangle diagram made of states of the pieces. -/
def actState (T : ∀ i, TangleDiagram (ks i)) :
    (∀ i, (T i).State) ≃ (Fin (∑ i, (T i).numCrossings) → Bool) :=
  (Equiv.piCurry fun (i : Fin d) (_ : Fin (T i).numCrossings) => Bool).symm.trans
    (Equiv.arrowCongr finSigmaFinEquiv (Equiv.refl Bool))

/-- The value of the state of a composite tangle diagram at a crossing is the value of the state
of the piece that the crossing comes from. -/
theorem actState_apply (T : ∀ i, TangleDiagram (ks i)) (s : ∀ i, (T i).State)
    (c : Fin (∑ i, (T i).numCrossings)) :
    actState T s c = s (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 :=
  rfl

/-- The smoothing of a composite tangle diagram in a state has the arcs of the smoothing that
the arc diagram composes from the smoothings of the pieces. -/
theorem smoothing_wireAct_pair (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) (s : ∀ i, (T i).State) :
    ((D.wireAct hD T).smoothing (actState T s)).pair =
      (D.smoothing fun i => (T i).smoothing (s i)).pair := by
  funext q
  have h1 := smoothing_pair_reindex finSigmaFinEquiv (D.subst fun i => (T i).arcs)
    (fun p : Σ i, Fin (T i).numCrossings => crossingSmoothing ((T p.1).oddOver p.2) (s p.1 p.2)) q
  have h2 := nestedSmoothing_pair D (fun i => (T i).arcs)
    (fun p : Σ i, Fin (T i).numCrossings => crossingSmoothing ((T p.1).oddOver p.2) (s p.1 p.2))
    (fun i P q => (T i).planar.smoothing_pair P q) hD.smoothing_pair
    (hD.subst fun i => (T i).planar).smoothing_pair q
  exact h1.trans h2

/-- The weight of a state of a composite tangle diagram is the product of the weights of the
states of the pieces. -/
theorem stateWeight_wireAct (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) (s : ∀ i, (T i).State) :
    (D.wireAct hD T).stateWeight (actState T s) = ∏ i, (T i).stateWeight (s i) := by
  change ∏ c : Fin (∑ i, (T i).numCrossings), (if actState T s c then (5 : ZMod 7) else 3) = _
  rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [actState_apply, Equiv.symm_apply_apply]

/-- The bracket of a composite tangle diagram, as a sum over the states of the pieces. -/
theorem kauffmanSum_wireAct (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) (m : Fin k → Fin k) :
    (D.wireAct hD T).kauffmanSum m = ∑ s : ∀ i, (T i).State,
      if (D.smoothing fun i => (T i).smoothing (s i)).pair = m then ∏ i, (T i).stateWeight (s i)
      else 0 :=
  (Fintype.sum_equiv (actState T) _ _ fun s => by
    rw [smoothing_wireAct_pair, stateWeight_wireAct]).symm

open Classical in
/-- The arcs that an arc diagram composes from pairings of the marked points of its holes, when
these are the arcs of smoothings; the identity otherwise. -/
noncomputable def composePair (D : ArcDiagram (Fin d) ks k) (μ : ∀ i, Fin (ks i) → Fin (ks i)) :
    Fin k → Fin k :=
  if h : ∃ P : ∀ i, Smoothing (ks i), ∀ i, (P i).pair = μ i then (D.smoothing h.choose).pair
  else id

/-- The arcs composed from the arcs of smoothings are the arcs of the composed smoothing. -/
theorem composePair_pair (D : ArcDiagram (Fin d) ks k) (P : ∀ i, Smoothing (ks i)) :
    D.composePair (fun i => (P i).pair) = (D.smoothing P).pair := by
  have h : ∃ P' : ∀ i, Smoothing (ks i), ∀ i, (P' i).pair = (P i).pair := ⟨P, fun _ => rfl⟩
  rw [composePair, dif_pos h]
  exact D.smoothing_pair_congr h.choose_spec

/-- The bracket of a composite tangle diagram in terms of the brackets of the pieces: the arc
diagram composes the pairings of the ends of the pieces, and the coefficients multiply. -/
theorem kauffmanSum_wireAct_eq (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) (m : Fin k → Fin k) :
    (D.wireAct hD T).kauffmanSum m = ∑ μ : ∀ i, Fin (ks i) → Fin (ks i),
      if D.composePair μ = m then ∏ i, (T i).kauffmanSum (μ i) else 0 := by
  have key : ∀ μ : ∀ i, Fin (ks i) → Fin (ks i), ∏ i, (T i).kauffmanSum (μ i) =
      ∑ s : ∀ i, (T i).State, if (fun i => ((T i).smoothing (s i)).pair) = μ then
        ∏ i, (T i).stateWeight (s i) else 0 := by
    intro μ
    unfold TangleDiagram.kauffmanSum
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_ite_zero]
    by_cases h : (fun i => ((T i).smoothing (s i)).pair) = μ
    · rw [if_pos h, if_pos fun i _ => congrFun h i]
    · rw [if_neg h, if_neg fun h' => h (funext fun i => h' i (Finset.mem_univ i))]
  rw [kauffmanSum_wireAct]
  calc (∑ s : ∀ i, (T i).State,
        if (D.smoothing fun i => (T i).smoothing (s i)).pair = m then
          ∏ i, (T i).stateWeight (s i) else 0)
      = ∑ s : ∀ i, (T i).State, ∑ μ : ∀ i, Fin (ks i) → Fin (ks i),
          if (fun i => ((T i).smoothing (s i)).pair) = μ then
            (if D.composePair μ = m then ∏ i, (T i).stateWeight (s i) else 0) else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), composePair_pair]
    _ = ∑ μ : ∀ i, Fin (ks i) → Fin (ks i), ∑ s : ∀ i, (T i).State,
          if (fun i => ((T i).smoothing (s i)).pair) = μ then
            (if D.composePair μ = m then ∏ i, (T i).stateWeight (s i) else 0) else 0 :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [key]
        by_cases h : D.composePair μ = m
        · simp only [if_pos h]
        · simp only [if_neg h, ite_self, Finset.sum_const_zero]

/-- The bracket of a composite tangle diagram depends only on the brackets of the pieces. -/
theorem kauffmanSum_wireAct_congr (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (T T' : ∀ i, TangleDiagram (ks i)) (h : ∀ i, (T i).kauffmanSum = (T' i).kauffmanSum) :
    (D.wireAct hD T).kauffmanSum = (D.wireAct hD T').kauffmanSum := by
  funext m
  rw [kauffmanSum_wireAct_eq, kauffmanSum_wireAct_eq]
  exact Finset.sum_congr rfl fun μ _ => by simp only [h]

end ArcDiagram

/-- The bracket of a result of placing tangle diagrams into the holes of a planar arc diagram
depends only on the brackets of the diagrams placed. -/
theorem PlanarArcCode.IsPlacement.kauffmanSum_congr {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    {D : PlanarArcCode (Fin d) ks k} {T T' : ∀ i, TangleDiagram (ks i)} {U U' : TangleDiagram k}
    (h : D.IsPlacement T U) (h' : D.IsPlacement T' U')
    (hs : ∀ i, (T i).kauffmanSum = (T' i).kauffmanSum) :
    U.kauffmanSum = U'.kauffmanSum :=
  h.codeIso.kauffmanSum_eq.trans
    ((D.toArcDiagram.kauffmanSum_wireAct_congr D.isRegions.1 T T' hs).trans
      h'.codeIso.kauffmanSum_eq.symm)

namespace TangleDiagram

variable {k : ℕ}

/-- Two tangle diagrams have the same bracket as soon as the coefficients agree for the pairings
of the ends that their smoothings realise. -/
theorem kauffmanSum_eq_of_forall {T T' : TangleDiagram k}
    (h : ∀ s₀ : T.State,
      ∑ s : T.State,
          (if (T.smoothing s).pair = (T.smoothing s₀).pair then T.stateWeight s else 0) =
        ∑ s' : T'.State,
          if (T'.smoothing s').pair = (T.smoothing s₀).pair then T'.stateWeight s' else 0)
    (h' : ∀ s₀ : T'.State,
      ∑ s : T.State,
          (if (T.smoothing s).pair = (T'.smoothing s₀).pair then T.stateWeight s else 0) =
        ∑ s' : T'.State,
          if (T'.smoothing s').pair = (T'.smoothing s₀).pair then T'.stateWeight s' else 0) :
    T.kauffmanSum = T'.kauffmanSum :=
  funext (sum_ite_eq_of_forall _ _ _ _ h h')

/-- **The first move.**  The strand with a curl has the bracket of the strand, whichever
passage of the curl is on top: the two smoothings of the curl weigh `A + A⁻¹ = 1`. -/
theorem kauffmanSum_kink (b : Bool) : (kink b).kauffmanSum = strand.kauffmanSum := by
  refine kauffmanSum_eq_of_forall ?_ ?_
  · revert b
    decide +kernel
  · revert b
    decide +kernel

/-- **The second move.**  Two strands of which one passes over the other and back have the
bracket of two strands that do not meet: the three smoothings that join the ends the other way
weigh `A² + A⁻² + 1 = 0`. -/
theorem kauffmanSum_bigon : bigon.kauffmanSum = parallel.kauffmanSum := by
  refine kauffmanSum_eq_of_forall ?_ ?_
  · decide +kernel
  · decide +kernel

/-- The arcs of the smoothings of the triangle before the third move are those of the
models. -/
theorem triangle_smoothing_pair (h : Equiv.Perm (Fin 3)) (s : (triangle h).State) :
    ((triangle h).smoothing s).pair = (triModelL ((triangle h).overState s)).pair :=
  funext fun q => (congrArg (fun O : Smoothing 6 => O.pair q)
    ((triangle h).smoothing_eq_overState s)).trans
      ((triModelL_isTriModel ((triangle h).overState s)).1 q)

/-- The arcs of the smoothings of the triangle after the third move are those of the models. -/
theorem triangle'_smoothing_pair (h : Equiv.Perm (Fin 3)) (s : (triangle' h).State) :
    ((triangle' h).smoothing s).pair = (triModelR ((triangle' h).overState s)).pair :=
  funext fun q => (congrArg (fun O : Smoothing 6 => O.pair q)
    ((triangle' h).smoothing_eq_overState s)).trans
      ((triModelR_isTriModel ((triangle' h).overState s)).1 q)

/-- The coefficients of the bracket of the triangle before the third move, from the models of
its smoothings. -/
theorem kauffmanSum_triangle_apply (h : Equiv.Perm (Fin 3)) (m : Fin 6 → Fin 6) :
    (triangle h).kauffmanSum m = ∑ s : Fin 3 → Bool,
      if (triModelL fun c =>
          s c == ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] c).pair = m then
        ∏ c, (if s c then (5 : ZMod 7) else 3) else 0 :=
  Finset.sum_congr rfl fun s _ =>
    congrArg (fun f : Fin 6 → Fin 6 => if f = m then (triangle h).stateWeight s else 0)
      (triangle_smoothing_pair h s)

/-- The coefficients of the bracket of the triangle after the third move, from the models of
its smoothings. -/
theorem kauffmanSum_triangle'_apply (h : Equiv.Perm (Fin 3)) (m : Fin 6 → Fin 6) :
    (triangle' h).kauffmanSum m = ∑ s : Fin 3 → Bool,
      if (triModelR fun c =>
          s c == ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] c).pair = m then
        ∏ c, (if s c then (5 : ZMod 7) else 3) else 0 :=
  Finset.sum_congr rfl fun s _ =>
    congrArg (fun f : Fin 6 → Fin 6 => if f = m then (triangle' h).stateWeight s else 0)
      (triangle'_smoothing_pair h s)

/-- The brackets of the two triangles agree when the three over strands come from three
heights: the two patterns of over strands that no heights give are excluded. -/
theorem triModel_sum_eq : ∀ b₀ b₁ b₂ : Bool, ¬ (b₀ = true ∧ b₁ = false ∧ b₂ = true) →
    ¬ (b₀ = false ∧ b₁ = true ∧ b₂ = false) →
    (∀ s₀ : Fin 3 → Bool,
      (∑ s : Fin 3 → Bool,
        if (triModelL fun c => s c == ![b₀, b₁, b₂] c).pair =
            (triModelL fun c => s₀ c == ![b₀, b₁, b₂] c).pair then
          ∏ c, (if s c then (5 : ZMod 7) else 3) else 0) =
        ∑ s : Fin 3 → Bool,
          if (triModelR fun c => s c == ![b₀, b₁, b₂] c).pair =
              (triModelL fun c => s₀ c == ![b₀, b₁, b₂] c).pair then
            ∏ c, (if s c then (5 : ZMod 7) else 3) else 0) ∧
    ∀ s₀ : Fin 3 → Bool,
      (∑ s : Fin 3 → Bool,
        if (triModelL fun c => s c == ![b₀, b₁, b₂] c).pair =
            (triModelR fun c => s₀ c == ![b₀, b₁, b₂] c).pair then
          ∏ c, (if s c then (5 : ZMod 7) else 3) else 0) =
        ∑ s : Fin 3 → Bool,
          if (triModelR fun c => s c == ![b₀, b₁, b₂] c).pair =
              (triModelR fun c => s₀ c == ![b₀, b₁, b₂] c).pair then
            ∏ c, (if s c then (5 : ZMod 7) else 3) else 0 := by
  decide +kernel

/-- **The third move.**  The two triangles have the same bracket, for strands at three heights
in any order. -/
theorem kauffmanSum_triangle (h : Equiv.Perm (Fin 3)) :
    (triangle h).kauffmanSum = (triangle' h).kauffmanSum := by
  have h1 : ¬ (decide (h 0 < h 1) = true ∧ decide (h 0 < h 2) = false ∧
      decide (h 1 < h 2) = true) := by
    rintro ⟨a, b, c⟩
    exact of_decide_eq_false b (lt_trans (of_decide_eq_true a) (of_decide_eq_true c))
  have h2 : ¬ (decide (h 0 < h 1) = false ∧ decide (h 0 < h 2) = true ∧
      decide (h 1 < h 2) = false) := by
    rintro ⟨a, b, c⟩
    exact of_decide_eq_false a
      (lt_of_lt_of_le (of_decide_eq_true b) (not_lt.1 (of_decide_eq_false c)))
  funext m
  rw [kauffmanSum_triangle_apply, kauffmanSum_triangle'_apply]
  exact sum_ite_eq_of_forall _ _ _ _ (triModel_sum_eq _ _ _ h1 h2).1
    (triModel_sum_eq _ _ _ h1 h2).2 m

/-- The coefficient of the pairing of the ends `0`, `1` and `2`, `3` in the bracket of two
strands that cross once: `A` if the strand between the ends `1` and `3` passes over and `A⁻¹`
otherwise. -/
theorem kauffmanSum_crossing (o : Bool) :
    (crossing o).kauffmanSum ![1, 0, 3, 2] = if o then 3 else 5 := by
  revert o
  decide +kernel

/-- Two strands across a disk with four ends, the first joining the ends `0` and `3`, the second
the ends `1` and `2`, that cross twice, the first strand passing over the second at one crossing
and under it at the other: the picture `bigon` with one crossing changed. -/
def clasp : TangleDiagram 4 := ofOutside bigon.outside ![false, false]

/-- The coefficient of the pairing of the ends `0`, `3` and `1`, `2` in the bracket of the two
strands that cross twice with a different strand on top each time is `A² = 2`, and in the
bracket of two strands that do not meet it is `1`. -/
theorem kauffmanSum_clasp :
    clasp.kauffmanSum ![3, 2, 1, 0] = 2 ∧ parallel.kauffmanSum ![3, 2, 1, 0] = 1 := by
  decide +kernel

/-- The bracket of the triangle before the third move tells the six orders of the heights of
its three strands apart. -/
theorem kauffmanSum_triangle_injective :
    Function.Injective fun h : Equiv.Perm (Fin 3) => (triangle h).kauffmanSum := by
  intro h h' e
  have key : ∀ h h' : Equiv.Perm (Fin 3),
      (∀ m : Fin 3 → Bool, (triangle h).kauffmanSum (triModelL m).pair =
        (triangle h').kauffmanSum (triModelL m).pair) → h = h' := by
    simp only [kauffmanSum_triangle_apply]
    decide +kernel
  exact key h h' fun m => congrFun e _

end TangleDiagram

end BarNatan
