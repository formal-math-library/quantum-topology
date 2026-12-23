/-
Colourings of the strands of oriented tangle diagrams and sums over the crossings that depend on
the colours, among them the linking number, an invariant of oriented tangles.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Linking numbers of oriented tangles

A colouring of the strands of an oriented tangle diagram with two colours splits the diagram
into two parts.  The sum of the signs of the crossings at which strands of different colours
meet is twice the linking number of the two parts.  This file shows that the set of all pairs
made of the colours at the ends and of this sum, over all colourings of the strands, is the same
for two records of one diagram and does not change under Reidemeister moves, so that it is an
invariant of the oriented tangle.  It tells apart oriented tangles whose strands join the same
ends and which have the same number of closed components, such as the Hopf link, the Hopf link
with one component reversed and two unlinked circles.

The same is shown for other sums over the crossings, in which a crossing contributes a number
`w x y ε` that depends on the colours `x`, `y` of its two strands and on its sign `ε`: the second
and the third move need only that `w` is symmetric in the colours and odd in the sign.

## Main definitions

* `BarNatan.OrientedTangleDiagram.IsStrandColouring`: a colour at every marked point that
  changes neither along an arc nor through a crossing.
* `BarNatan.OrientedTangleDiagram.crossingSum`: the sum over the crossings of a number that
  depends on the colours of the two strands and on the sign.
* `BarNatan.OrientedTangleDiagram.mixedSign`: the sum of the signs of the crossings between
  strands of different colours.
* `BarNatan.OrientedTangleDiagram.colouringSet`: the colours at the ends with the sums, over all
  colourings of the strands; `BarNatan.OrientedTangle.linkingSet` for the signs of the crossings
  between strands of different colours.

## Main results

* `BarNatan.OrientedTangleDiagram.colouringSet_eq_of_isActOriented`: the colourings of the
  diagrams placed into the holes of an oriented planar arc diagram determine those of the result.
* `BarNatan.OrientedTangleDiagram.Iso.colouringSet_eq`,
  `BarNatan.OrientedTangleDiagram.RMove.colouringSet_eq`: records of one diagram, and diagrams
  that differ by a Reidemeister move, have the same colourings.
* `BarNatan.OrientedTangle.linkingSet_mk`: the colourings of an oriented tangle are those of any
  of its diagrams.
* `BarNatan.OrientedTangle.exists_isStrandColouring_of_mk_eq`: diagrams that draw the same
  oriented tangle have matching colourings of their strands.
-/

namespace BarNatan

section Curves

variable {Z : Type*} {a b : Z → Z}

/-- A colouring of the points that changes neither along an arc nor across the seam takes the
same value at the two free ends of a curve. -/
theorem through_const [Fintype Z] [DecidableEq Z] {α : Type*} {f : Z → α}
    (hfa : ∀ y, f (a y) = f y) (hfb : ∀ y, f (b y) = f y) (z : Z) :
    f (through a b z) = f z := by
  have hstep : ∀ y, f (throughStep a b y) = f y := by
    intro y
    unfold throughStep
    split_ifs with h
    · rfl
    · rw [hfa, hfb]
  have hiter : ∀ (n : ℕ) (y : Z), f ((throughStep a b)^[n] y) = f y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', hstep, ih]
  rw [through, hiter, hfa]

end Curves

namespace ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- A colouring of the marked points of a composite wiring diagram that does not change along
its arcs extends to the marked points of the pieces, seam included, so that it changes neither
along the arcs of the pieces nor across the seam. -/
theorem exists_substColouring (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (f : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → Bool)
    (hf : ∀ x, f ((D.subst E).pair x) = f x) :
    ∃ g : SubstEnd ι ks k κ ls → Bool, (∀ z, g (substArc D E z) = g z) ∧
      (∀ z, g (substSeam z) = g z) ∧ ∀ x, g (substIncl x) = f x := by
  classical
  have ha := substArc_involutive D E
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
  have hinj : ∀ x y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k,
      substIncl (ks := ks) x = substIncl y → x = y := fun x y h => by
    have h1 := congrArg (substProj x) h
    rwa [substProj_substIncl, substProj_substIncl] at h1
  refine ⟨fun z => decide (∃ x, f x = true ∧ (curveSetoid ha hb).r (substIncl x) z),
    fun z => ?_, fun z => ?_, fun x => ?_⟩
  · refine decide_eq_decide.2 (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [curveSetoid_iff_eqvGen, curveSetoid_iff_eqvGen]
    exact ⟨fun h => h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))),
      fun h => h.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩
  · refine decide_eq_decide.2 (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [curveSetoid_iff_eqvGen, curveSetoid_iff_eqvGen]
    exact ⟨fun h => h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))),
      fun h => h.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
  · cases hx : f x
    · refine decide_eq_false fun ⟨y, hy, hr⟩ => ?_
      rcases eq_or_eq_through_of_curveSetoid ha hb (substSeam_substIncl y) (substSeam_substIncl x)
        hr with h | h
      · rw [hinj _ _ h, hy] at hx
        exact Bool.noConfusion hx
      · rw [← substIncl_subst_pair] at h
        rw [hinj _ _ h, hf, hy] at hx
        exact Bool.noConfusion hx
    · exact decide_eq_true ⟨x, hx, (curveSetoid ha hb).iseqv.refl _⟩

/-- Conversely, a colouring of the marked points of the pieces that changes neither along their
arcs nor across the seam restricts to a colouring of the composite that does not change along
its arcs. -/
theorem substColouring_pair (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    {g : SubstEnd ι ks k κ ls → Bool} (hga : ∀ z, g (substArc D E z) = g z)
    (hgb : ∀ z, g (substSeam z) = g z) (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    g (substIncl ((D.subst E).pair x)) = g (substIncl x) := by
  rw [substIncl_subst_pair]
  exact through_const hga hgb _

/-- The next marked point on the way along a strand of a diagram with crossings, from a marked
point at which an arc starts: the opposite dart of the crossing at which this arc arrives, or
the end of the diagram at which it arrives. -/
def strandStep {n k : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k)
    (x : ArcEnd (Fin n) (fun _ => 4) k) : ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map id (fun y => ⟨y.1, y.2 + 2⟩) (A.pair x)

/-- The marked point `x` lies on the strand from the end `q` of a diagram with crossings, before
the strand has passed `m` crossings. -/
def OnStrandFrom {n k : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) (m : ℕ) (q : Fin k)
    (x : ArcEnd (Fin n) (fun _ => 4) k) : Prop :=
  ∃ j : Fin m, A.strandStep^[j] (Sum.inl q) = x ∨ A.pair (A.strandStep^[j] (Sum.inl q)) = x

/-- It is decidable whether the marked point `x` lies on the strand from the end `q` before the
strand has passed `m` crossings. -/
instance {n k : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) (m : ℕ) (q : Fin k)
    (x : ArcEnd (Fin n) (fun _ => 4) k) : Decidable (A.OnStrandFrom m q x) :=
  inferInstanceAs (Decidable (∃ j : Fin m,
    A.strandStep^[j] (Sum.inl q) = x ∨ A.pair (A.strandStep^[j] (Sum.inl q)) = x))

end ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- A colouring of the strands of an oriented tangle diagram with two colours: a colour at every
marked point that changes neither along an arc nor through a crossing. -/
def IsStrandColouring (U : OrientedTangleDiagram s)
    (κ : ArcEnd (Fin U.numCrossings) (fun _ => 4) s.length → Bool) : Prop :=
  (∀ x, κ (U.arcs.pair x) = κ x) ∧
    ∀ (c : Fin U.numCrossings) (p : Fin 4), κ (Sum.inr ⟨c, p + 2⟩) = κ (Sum.inr ⟨c, p⟩)

/-- The sum over the crossings of the numbers `w x y ε`, where `x` and `y` are the colours of the
two strands that meet at the crossing and `ε` is its sign. -/
def crossingSum (w : Bool → Bool → ℤ → ℤ) (U : OrientedTangleDiagram s)
    (κ : ArcEnd (Fin U.numCrossings) (fun _ => 4) s.length → Bool) : ℤ :=
  ∑ c, w (κ (Sum.inr ⟨c, 0⟩)) (κ (Sum.inr ⟨c, 1⟩)) (U.sign c)

/-- The sum of the signs of the crossings at which two strands of different colours meet. -/
def mixedSign (U : OrientedTangleDiagram s)
    (κ : ArcEnd (Fin U.numCrossings) (fun _ => 4) s.length → Bool) : ℤ :=
  ∑ c, if κ (Sum.inr ⟨c, 0⟩) = κ (Sum.inr ⟨c, 1⟩) then 0 else U.sign c

/-- The colourings of the ends of an oriented tangle diagram that come from colourings of its
strands, each with the sum over the crossings of the numbers `w x y ε`. -/
def colouringSet (w : Bool → Bool → ℤ → ℤ) (U : OrientedTangleDiagram s) :
    Set ((Fin s.length → Bool) × ℤ) :=
  {v | ∃ κ, U.IsStrandColouring κ ∧ (fun q => κ (Sum.inl q)) = v.1 ∧ U.crossingSum w κ = v.2}

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- A colouring of the strands of a composite diagram restricts to colourings of the strands of
the pieces and of the arcs of the arc diagram that agree along the boundaries of the holes, and
the crossings, with their signs and the colours of their strands, are those of the pieces. -/
theorem IsActOriented.exists_colouring {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (w : Bool → Bool → ℤ → ℤ)
    {κ : ArcEnd (Fin U.numCrossings) (fun _ => 4) s.length → Bool} (hκ : U.IsStrandColouring κ) :
    ∃ (κD : ArcEnd (Fin d) (fun i => (ss i).length) s.length → Bool)
      (κs : ∀ j, ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length → Bool),
      (∀ y, κD (D.toPlanarArcCode.toArcDiagram.pair y) = κD y) ∧
      (∀ j, (T j).IsStrandColouring (κs j)) ∧
      (∀ j p, κD (Sum.inr ⟨j, p⟩) = κs j (Sum.inl p)) ∧
      (∀ q, κD (Sum.inl q) = κ (Sum.inl q)) ∧
      U.crossingSum w κ = ∑ j, (T j).crossingSum w (κs j) := by
  obtain ⟨F, ⟨hF, -⟩, rfl⟩ := hU
  obtain ⟨hκ1, hκ2⟩ := hκ
  have hp : ∀ x, F.toPlanarArcCode.toArcDiagram.pair x =
      ArcDiagram.reindexEnd finSigmaFinEquiv
        ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
          (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)) := fun x => by
    rw [hF]
    rfl
  obtain ⟨g, hga, hgb, hgi⟩ := ArcDiagram.exists_substColouring
    D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs)
    (fun y => κ (ArcDiagram.reindexEnd finSigmaFinEquiv y)) (fun y => by
      have h1 := hκ1 (ArcDiagram.reindexEnd finSigmaFinEquiv y)
      have h2 := hp (ArcDiagram.reindexEnd finSigmaFinEquiv y)
      rw [ArcDiagram.reindexEndSymm_reindexEnd] at h2
      exact (congrArg κ h2).symm.trans h1)
  have hstar : ∀ x, g (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)) =
      κ x := fun x => by
    rw [hgi]
    exact congrArg κ (ArcDiagram.reindexEnd_reindexEndSymm
      (ks := fun _ : (Σ i, Fin (T i).numCrossings) => 4) finSigmaFinEquiv x)
  have key : ∀ (w : Σ i, Fin (T i).numCrossings) (p : Fin 4),
      g (Sum.inr ⟨w.1, Sum.inr ⟨w.2, p + 2⟩⟩) = g (Sum.inr ⟨w.1, Sum.inr ⟨w.2, p⟩⟩) := by
    intro w p
    obtain ⟨c, rfl⟩ := finSigmaFinEquiv.symm.surjective w
    exact (hstar (Sum.inr ⟨c, p + 2⟩)).trans ((hκ2 c p).trans (hstar (Sum.inr ⟨c, p⟩)).symm)
  refine ⟨fun y => g (Sum.inl y), fun j y => g (Sum.inr ⟨j, y⟩), fun y => hga (Sum.inl y),
    fun j => ⟨fun y => hga (Sum.inr ⟨j, y⟩), fun c p => key ⟨j, c⟩ p⟩,
    fun j p => (hgb (Sum.inl (Sum.inr ⟨j, p⟩))).symm, fun q => hstar (Sum.inl q), ?_⟩
  unfold OrientedTangleDiagram.crossingSum
  rw [← Fintype.sum_sigma' (fun j (c : Fin (T j).numCrossings) =>
    w (g (Sum.inr ⟨j, Sum.inr ⟨c, 0⟩⟩)) (g (Sum.inr ⟨j, Sum.inr ⟨c, 1⟩⟩)) ((T j).sign c))]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c =>
    congrArg₂ (w · · _) (hstar (Sum.inr ⟨c, 0⟩)).symm (hstar (Sum.inr ⟨c, 1⟩)).symm

/-- The same for the signed number of crossings between strands of different colours. -/
theorem IsActOriented.exists_isStrandColouring {D : OrientedPlanarArcCode (Fin d) ss s}
    {T : ∀ i, OrientedTangleDiagram (ss i)} {U : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) {κ : ArcEnd (Fin U.numCrossings) (fun _ => 4) s.length → Bool}
    (hκ : U.IsStrandColouring κ) :
    ∃ (κD : ArcEnd (Fin d) (fun i => (ss i).length) s.length → Bool)
      (κs : ∀ j, ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length → Bool),
      (∀ y, κD (D.toPlanarArcCode.toArcDiagram.pair y) = κD y) ∧
      (∀ j, (T j).IsStrandColouring (κs j)) ∧
      (∀ j p, κD (Sum.inr ⟨j, p⟩) = κs j (Sum.inl p)) ∧
      (∀ q, κD (Sum.inl q) = κ (Sum.inl q)) ∧
      U.mixedSign κ = ∑ j, (T j).mixedSign (κs j) :=
  hU.exists_colouring (fun x y ε => if x = y then 0 else ε) hκ

/-- Colourings of the strands of the pieces and of the arcs of the arc diagram that agree along
the boundaries of the holes make up a colouring of the strands of the composite diagram, and
the crossings, with their signs and the colours of their strands, are those of the pieces. -/
theorem IsActOriented.exists_colouring_of_pieces
    {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}
    {U : OrientedTangleDiagram s} (hU : D.IsActOriented T U) (w : Bool → Bool → ℤ → ℤ)
    {κD : ArcEnd (Fin d) (fun i => (ss i).length) s.length → Bool}
    {κs : ∀ j, ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length → Bool}
    (hD : ∀ y, κD (D.toPlanarArcCode.toArcDiagram.pair y) = κD y)
    (hs : ∀ j, (T j).IsStrandColouring (κs j))
    (hseam : ∀ j p, κD (Sum.inr ⟨j, p⟩) = κs j (Sum.inl p)) :
    ∃ κ, U.IsStrandColouring κ ∧ (∀ q, κ (Sum.inl q) = κD (Sum.inl q)) ∧
      U.crossingSum w κ = ∑ j, (T j).crossingSum w (κs j) := by
  obtain ⟨F, ⟨hF, -⟩, rfl⟩ := hU
  have hp : ∀ x, F.toPlanarArcCode.toArcDiagram.pair x =
      ArcDiagram.reindexEnd finSigmaFinEquiv
        ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
          (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)) := fun x => by
    rw [hF]
    rfl
  let g : ArcDiagram.SubstEnd (Fin d) (fun i => (ss i).length) s.length
      (fun i => Fin (T i).numCrossings) (fun _ _ => 4) → Bool :=
    Sum.elim κD (fun w => κs w.1 w.2)
  have hga : ∀ z, g (ArcDiagram.substArc D.toPlanarArcCode.toArcDiagram
      (fun i => (T i).arcs) z) = g z := by
    rintro (y | ⟨j, y⟩)
    · exact hD y
    · exact (hs j).1 y
  have hgb : ∀ z, g (ArcDiagram.substSeam z) = g z := by
    rintro ((q | ⟨j, p⟩) | ⟨j, (p | y)⟩)
    · rfl
    · exact (hseam j p).symm
    · exact hseam j p
    · rfl
  refine ⟨fun x => g (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)),
    ⟨fun x => ?_, fun c p => (hs (finSigmaFinEquiv.symm c).1).2 (finSigmaFinEquiv.symm c).2 p⟩,
    fun q => rfl, ?_⟩
  · have h1 := ArcDiagram.substColouring_pair D.toPlanarArcCode.toArcDiagram
      (fun i => (T i).arcs) hga hgb (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)
    have h2 := congrArg (fun y => g (ArcDiagram.substIncl
      (ArcDiagram.reindexEndSymm finSigmaFinEquiv y))) (hp x)
    simp only [ArcDiagram.reindexEndSymm_reindexEnd] at h2
    exact h2.trans h1
  · unfold OrientedTangleDiagram.crossingSum
    rw [← Fintype.sum_sigma' (fun j (c : Fin (T j).numCrossings) =>
      w (κs j (Sum.inr ⟨c, 0⟩)) (κs j (Sum.inr ⟨c, 1⟩)) ((T j).sign c))]
    exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

/-- The same for the signed number of crossings between strands of different colours. -/
theorem IsActOriented.exists_isStrandColouring_of_pieces
    {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}
    {U : OrientedTangleDiagram s} (hU : D.IsActOriented T U)
    {κD : ArcEnd (Fin d) (fun i => (ss i).length) s.length → Bool}
    {κs : ∀ j, ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length → Bool}
    (hD : ∀ y, κD (D.toPlanarArcCode.toArcDiagram.pair y) = κD y)
    (hs : ∀ j, (T j).IsStrandColouring (κs j))
    (hseam : ∀ j p, κD (Sum.inr ⟨j, p⟩) = κs j (Sum.inl p)) :
    ∃ κ, U.IsStrandColouring κ ∧ (∀ q, κ (Sum.inl q) = κD (Sum.inl q)) ∧
      U.mixedSign κ = ∑ j, (T j).mixedSign (κs j) :=
  hU.exists_colouring_of_pieces (fun x y ε => if x = y then 0 else ε) hD hs hseam

end OrientedPlanarArcCode

namespace OrientedTangleDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} {w : Bool → Bool → ℤ → ℤ}

/-- Placing diagrams into the holes of an oriented planar arc diagram is monotone for the
colourings of the strands: if every colouring of a piece `T i` is matched by a colouring of
`T' i` with the same colours at the ends and the same sum over the crossings, then the same holds
for the results. -/
theorem colouringSet_subset_of_isActOriented {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (h : ∀ i, (T i).colouringSet w ⊆ (T' i).colouringSet w) :
    U.colouringSet w ⊆ U'.colouringSet w := by
  rintro ⟨β, ℓ⟩ ⟨κ, hκ, rfl, rfl⟩
  obtain ⟨κD, κs, hD, hs, hseam, hout, hsum⟩ := hU.exists_colouring w hκ
  have h1 : ∀ j, ∃ κ', (T' j).IsStrandColouring κ' ∧
      (fun q => κ' (Sum.inl q)) = (fun q => κs j (Sum.inl q)) ∧
      (T' j).crossingSum w κ' = (T j).crossingSum w (κs j) := fun j =>
    h j (show ((fun q => κs j (Sum.inl q)), (T j).crossingSum w (κs j)) ∈ (T j).colouringSet w from
      ⟨κs j, hs j, rfl, rfl⟩)
  choose κs' hs' hends hsign using h1
  obtain ⟨κ', hκ', hout', hsum'⟩ := hU'.exists_colouring_of_pieces w hD hs'
    (fun j p => (hseam j p).trans (congrFun (hends j) p).symm)
  exact ⟨κ', hκ', funext fun q => (hout' q).trans (hout q),
    hsum'.trans ((Finset.sum_congr rfl fun j _ => hsign j).trans hsum.symm)⟩

/-- The colourings of the diagrams placed into the holes of an oriented planar arc diagram
determine the colourings of the result. -/
theorem colouringSet_eq_of_isActOriented {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (h : ∀ i, (T i).colouringSet w = (T' i).colouringSet w) :
    U.colouringSet w = U'.colouringSet w :=
  Set.Subset.antisymm (colouringSet_subset_of_isActOriented hU hU' fun i => (h i).subset)
    (colouringSet_subset_of_isActOriented hU' hU fun i => (h i).symm.subset)

/-- Records of one diagram have the same signs at the crossings that correspond. -/
theorem Iso.sign_eq {T T' : OrientedTangleDiagram s} {e : Fin T.numCrossings ≃ Fin T'.numCrossings}
    {r : Fin T.numCrossings → Fin 4}
    (hodd : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hstart : ∀ x, T'.start (TangleDiagram.relabel e r x) = T.start x) (c : Fin T.numCrossings) :
    T'.sign (e c) = T.sign c := by
  have key : ∀ (ρ : Fin 4) (st : Fin 4 → Bool) (o : Bool), (∀ p, st (p + 2) = !st p) →
      ((st (0 + -ρ) == st (1 + -ρ)) != (o != decide (ρ = 1 ∨ ρ = 3))) =
        ((st 0 == st 1) != o) := by
    decide
  have h1 : ∀ q : Fin 4, T'.start (Sum.inr ⟨e c, q⟩) = T.start (Sum.inr ⟨c, q + -r c⟩) := by
    intro q
    have h2 := hstart (Sum.inr ⟨c, q + -r c⟩)
    have h3 : TangleDiagram.relabel (k := s.length) e r (Sum.inr ⟨c, q + -r c⟩) =
        Sum.inr ⟨e c, q⟩ := by
      simp [TangleDiagram.relabel]
    rwa [h3] at h2
  unfold sign
  rw [h1 0, h1 1, hodd c,
    key (r c) (fun p => T.start (Sum.inr ⟨c, p⟩)) (T.oddOver c) (fun p => T.start_opp c p)]

/-- A colouring of the strands has the same colour at opposite darts, so the colours of the two
strands at a crossing are read off, up to their order, from any two adjacent darts. -/
theorem IsStrandColouring.eq_or_eq {T : OrientedTangleDiagram s}
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hκ : T.IsStrandColouring κ)
    (c : Fin T.numCrossings) (ρ : Fin 4) :
    (κ (Sum.inr ⟨c, 0 + -ρ⟩) = κ (Sum.inr ⟨c, 0⟩) ∧
      κ (Sum.inr ⟨c, 1 + -ρ⟩) = κ (Sum.inr ⟨c, 1⟩)) ∨
    κ (Sum.inr ⟨c, 0 + -ρ⟩) = κ (Sum.inr ⟨c, 1⟩) ∧
      κ (Sum.inr ⟨c, 1 + -ρ⟩) = κ (Sum.inr ⟨c, 0⟩) := by
  have key : ∀ (ρ : Fin 4) (f : Fin 4 → Bool), (∀ p, f (p + 2) = f p) →
      (f (0 + -ρ) = f 0 ∧ f (1 + -ρ) = f 1) ∨ f (0 + -ρ) = f 1 ∧ f (1 + -ρ) = f 0 := by
    decide
  exact key ρ (fun p => κ (Sum.inr ⟨c, p⟩)) (fun p => hκ.2 c p)

/-- Records of one diagram have the same colourings of their strands, with the same colours at
the ends and the same sum over the crossings. -/
theorem Iso.colouringSet_subset (hw : ∀ x y ε, w x y ε = w y x ε) {T T' : OrientedTangleDiagram s}
    (h : T.Iso T') : T.colouringSet w ⊆ T'.colouringSet w := by
  obtain ⟨e, r, eL, eR, hpair, hodd, hstart, -⟩ := h
  rintro ⟨β, ℓ⟩ ⟨κ, hκ, rfl, rfl⟩
  refine ⟨fun x => κ (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) x),
    ⟨fun x => ?_, fun c p => ?_⟩, rfl, ?_⟩
  · have h1 := hpair (TangleDiagram.relabel e.symm (fun c => -r (e.symm c)) x)
    rw [TangleDiagram.relabel_relabel_symm] at h1
    beta_reduce
    rw [h1, TangleDiagram.relabel_symm_relabel]
    exact hκ.1 _
  · have h1 : ∀ q : Fin 4, TangleDiagram.relabel (k := s.length) e.symm (fun c => -r (e.symm c))
        (Sum.inr ⟨c, q⟩) = Sum.inr ⟨e.symm c, q + -r (e.symm c)⟩ := fun q => rfl
    beta_reduce
    rw [h1, h1, add_right_comm]
    exact hκ.2 _ _
  · refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
    have h1 : ∀ q : Fin 4, TangleDiagram.relabel (k := s.length) e.symm (fun c => -r (e.symm c))
        (Sum.inr ⟨e c, q⟩) = Sum.inr ⟨c, q + -r c⟩ := fun q => by
      simp [TangleDiagram.relabel]
    beta_reduce
    rw [h1, h1, Iso.sign_eq hodd hstart c]
    rcases hκ.eq_or_eq c (r c) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, hw]

/-- Records of one diagram have the same colourings of their strands. -/
theorem Iso.colouringSet_eq (hw : ∀ x y ε, w x y ε = w y x ε) {T T' : OrientedTangleDiagram s}
    (h : T.Iso T') : T.colouringSet w = T'.colouringSet w :=
  Set.Subset.antisymm (h.colouringSet_subset hw) (h.symm.colouringSet_subset hw)

/-- A colouring of the strands does not change along a strand. -/
theorem IsStrandColouring.strandStep {T : OrientedTangleDiagram s}
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hκ : T.IsStrandColouring κ)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    κ (T.arcs.strandStep x) = κ x := by
  unfold ArcDiagram.strandStep
  rcases h : T.arcs.pair x with q | ⟨c, p⟩
  · exact (congrArg κ h).symm.trans (hκ.1 x)
  · exact (hκ.2 c p).trans ((congrArg κ h).symm.trans (hκ.1 x))

/-- A colouring of the strands has the colour of the end `q` at every marked point on the
strand from `q`. -/
theorem IsStrandColouring.eq_of_onStrandFrom {T : OrientedTangleDiagram s}
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hκ : T.IsStrandColouring κ)
    {m : ℕ} {q : Fin s.length} {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length}
    (hx : T.arcs.OnStrandFrom m q x) : κ x = κ (Sum.inl q) := by
  have hiter : ∀ (j : ℕ) (y : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length),
      κ (T.arcs.strandStep^[j] y) = κ y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih => intro y; rw [Function.iterate_succ_apply, ih, hκ.strandStep]
  obtain ⟨j, rfl | rfl⟩ := hx
  · exact hiter j _
  · exact (hκ.1 _).trans (hiter j _)

/-- Two oriented tangle diagrams whose strands join the same ends and cross with the same signs
have the same colourings: if `lab` names, for every marked point of `P`, an end of its strand,
`lab'` is constant along the strands of `P'` and compatible with the strands of `P` at the ends,
and the sums over the crossings agree for all colourings of the ends, then every colouring of `P`
is matched by one of `P'`. -/
theorem colouringSet_subset_of_labels {P P' : OrientedTangleDiagram s}
    (lab : ArcEnd (Fin P.numCrossings) (fun _ => 4) s.length → Fin s.length)
    (lab' : ArcEnd (Fin P'.numCrossings) (fun _ => 4) s.length → Fin s.length) (m : ℕ)
    (ha : ∀ x, P.arcs.OnStrandFrom m (lab x) x)
    (hb : ∀ x, lab' (P'.arcs.pair x) = lab' x)
    (hb' : ∀ (c : Fin P'.numCrossings) (p : Fin 4),
      lab' (Sum.inr ⟨c, p + 2⟩) = lab' (Sum.inr ⟨c, p⟩))
    (hc : ∀ q, P.arcs.OnStrandFrom m q (Sum.inl (lab' (Sum.inl q))))
    (hd : ∀ β : Fin s.length → Bool,
      P'.crossingSum w (fun x => β (lab' x)) = P.crossingSum w (fun x => β (lab x))) :
    P.colouringSet w ⊆ P'.colouringSet w := by
  rintro ⟨β, ℓ⟩ ⟨κ, hκ, rfl, rfl⟩
  have h1 : κ = fun x => κ (Sum.inl (lab x)) :=
    funext fun x => hκ.eq_of_onStrandFrom (ha x)
  refine ⟨fun x => κ (Sum.inl (lab' x)), ⟨fun x => congrArg (fun q => κ (Sum.inl q)) (hb x),
    fun c p => congrArg (fun q => κ (Sum.inl q)) (hb' c p)⟩,
    funext fun q => hκ.eq_of_onStrandFrom (hc q), ?_⟩
  rw [hd fun q => κ (Sum.inl q)]
  exact congrArg (P.crossingSum w) h1.symm

/-- The end of its strand on which a marked point of a diagram with crossings lies, read from a
list: the marked points being numbered in one list, first the ends and then the four darts of
each crossing in turn, the point number `x` lies on the strand from the end `t[x]`. -/
def tableLabel {n k : ℕ} (t : List (Fin k)) (q : Fin k) (x : ArcEnd (Fin n) (fun _ => 4) k) :
    Fin k :=
  t.getD (TangleDiagram.pointEquiv k n x) q

/-- The first move does not change the colourings of the strands, if the crossings of a strand with
itself do not count: a curl is such a crossing. -/
theorem colouringSet_kink (hw : ∀ x ε, w x x ε = 0) (b a : Bool) :
    (kink b a).colouringSet w = (strand a).colouringSet w := by
  have r1 : ∀ b x, (TangleDiagram.kink b).arcs.OnStrandFrom 3 (0 : Fin 2) x := by
    decide +kernel
  have r2 : ∀ x, TangleDiagram.strand.arcs.OnStrandFrom 1 (0 : Fin 2) x := by
    decide +kernel
  have r3 : ∀ b (q : Fin 2),
      (TangleDiagram.kink b).arcs.OnStrandFrom 3 q (Sum.inl (0 : Fin 2)) := by
    decide +kernel
  have r4 : ∀ q : Fin 2, TangleDiagram.strand.arcs.OnStrandFrom 1 q (Sum.inl (0 : Fin 2)) := by
    decide +kernel
  refine Set.Subset.antisymm
    (colouringSet_subset_of_labels (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2)) 3 (r1 b)
      (fun _ => rfl) (fun _ _ => rfl) (r3 b) fun β => ?_)
    (colouringSet_subset_of_labels (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2)) 1 r2
      (fun _ => rfl) (fun _ _ => rfl) r4 fun β => ?_)
  · exact (Finset.sum_eq_zero fun _ _ => hw _ _).trans (Finset.sum_eq_zero fun _ _ => hw _ _).symm
  · exact (Finset.sum_eq_zero fun _ _ => hw _ _).trans (Finset.sum_eq_zero fun _ _ => hw _ _).symm

/-- The ends from which the strands through the marked points of two parallel strands start:
the strand between the ends `0` and `3` from the end `0`, the other from the end `1`. -/
def parallelLabel {n : ℕ} : ArcEnd (Fin n) (fun _ => 4) 4 → Fin 4 :=
  tableLabel [0, 1, 1, 0] 0

/-- The ends from which the strands through the marked points of the picture of the second move
start: the strand between the ends `0` and `3` from the end `0`, the other from the end `1`. -/
def bigonLabel {n : ℕ} : ArcEnd (Fin n) (fun _ => 4) 4 → Fin 4 :=
  tableLabel [0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0] 0

/-- The second move does not change the colourings of the strands: the two crossings between
the two strands have opposite signs. -/
theorem colouringSet_bigon (hw : ∀ x y ε, w x y ε = w y x ε)
    (hodd : ∀ x y ε, w x y (-ε) = -w x y ε) (a c : Bool) :
    (bigon a c).colouringSet w = (parallel a c).colouringSet w := by
  have r1 : ∀ x : ArcEnd (Fin TangleDiagram.bigon.numCrossings) (fun _ => 4) 4,
      TangleDiagram.bigon.arcs.OnStrandFrom 3 (bigonLabel x) x := by
    decide +kernel
  have r2 : ∀ x : ArcEnd (Fin TangleDiagram.parallel.numCrossings) (fun _ => 4) 4,
      TangleDiagram.parallel.arcs.OnStrandFrom 1 (parallelLabel x) x := by
    decide +kernel
  have r3 : ∀ q : Fin 4, TangleDiagram.bigon.arcs.OnStrandFrom 3 q
      (Sum.inl (parallelLabel (n := TangleDiagram.parallel.numCrossings) (Sum.inl q))) := by
    decide +kernel
  have r4 : ∀ q : Fin 4, TangleDiagram.parallel.arcs.OnStrandFrom 1 q
      (Sum.inl (bigonLabel (n := TangleDiagram.bigon.numCrossings) (Sum.inl q))) := by
    decide +kernel
  have r5 : ∀ x : ArcEnd (Fin TangleDiagram.bigon.numCrossings) (fun _ => 4) 4,
      bigonLabel (TangleDiagram.bigon.arcs.pair x) = bigonLabel x := by
    decide +kernel
  have r6 : ∀ (c : Fin TangleDiagram.bigon.numCrossings) (p : Fin 4),
      bigonLabel (Sum.inr ⟨c, p + 2⟩) = bigonLabel (Sum.inr ⟨c, p⟩) := by
    decide +kernel
  have r7 : ∀ x : ArcEnd (Fin TangleDiagram.parallel.numCrossings) (fun _ => 4) 4,
      parallelLabel (TangleDiagram.parallel.arcs.pair x) = parallelLabel x := by
    decide +kernel
  have hsign : ∀ a c : Bool, (bigon a c).sign (1 : Fin 2) = -(bigon a c).sign (0 : Fin 2) := by
    decide
  have hd : ∀ β : Fin 4 → Bool, (bigon a c).crossingSum w (fun x => β (bigonLabel x)) = 0 := by
    intro β
    have h1 : (bigon a c).crossingSum w (fun x => β (bigonLabel x)) =
        w (β 0) (β 1) ((bigon a c).sign (0 : Fin 2)) +
          w (β 1) (β 0) ((bigon a c).sign (1 : Fin 2)) :=
      Fin.sum_univ_two _
    rw [h1, hsign, hodd, hw (β 1), add_neg_cancel]
  refine Set.Subset.antisymm
    (colouringSet_subset_of_labels bigonLabel parallelLabel 3 r1 r7 (fun c => c.elim0) r3
      fun β => ?_)
    (colouringSet_subset_of_labels parallelLabel bigonLabel 1 r2 r5 r6 r4 fun β => ?_)
  · rw [hd β]
    exact Finset.sum_eq_zero fun c _ => c.elim0
  · rw [hd β]
    exact (Finset.sum_eq_zero fun c _ => c.elim0).symm

/-- The ends from which the strands through the marked points of the two pictures of the third
move start: the strand between the ends `i` and `i + 3` from the end `i`. -/
def triangleLabel {n : ℕ} : ArcEnd (Fin n) (fun _ => 4) 6 → Fin 6 :=
  tableLabel [0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2] 0

/-- The third move does not change the colourings of the strands: the three strands cross each
other once in both pictures, with the same signs. -/
theorem colouringSet_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle h a b c).colouringSet w = (triangle' h a b c).colouringSet w := by
  have r1 : ∀ x : ArcEnd (Fin (TangleDiagram.triangle 1).numCrossings) (fun _ => 4) 6,
      (TangleDiagram.triangle 1).arcs.OnStrandFrom 3 (triangleLabel x) x := by
    decide +kernel
  have r2 : ∀ x : ArcEnd (Fin (TangleDiagram.triangle' 1).numCrossings) (fun _ => 4) 6,
      (TangleDiagram.triangle' 1).arcs.OnStrandFrom 3 (triangleLabel x) x := by
    decide +kernel
  have r3 : ∀ q : Fin 6, (TangleDiagram.triangle 1).arcs.OnStrandFrom 3 q
      (Sum.inl (triangleLabel (n := (TangleDiagram.triangle' 1).numCrossings) (Sum.inl q))) := by
    decide +kernel
  have r4 : ∀ q : Fin 6, (TangleDiagram.triangle' 1).arcs.OnStrandFrom 3 q
      (Sum.inl (triangleLabel (n := (TangleDiagram.triangle 1).numCrossings) (Sum.inl q))) := by
    decide +kernel
  have r5 : ∀ x : ArcEnd (Fin (TangleDiagram.triangle 1).numCrossings) (fun _ => 4) 6,
      triangleLabel ((TangleDiagram.triangle 1).arcs.pair x) = triangleLabel x := by
    decide +kernel
  have r6 : ∀ x : ArcEnd (Fin (TangleDiagram.triangle' 1).numCrossings) (fun _ => 4) 6,
      triangleLabel ((TangleDiagram.triangle' 1).arcs.pair x) = triangleLabel x := by
    decide +kernel
  have r7 : ∀ (c : Fin 3) (p : Fin 4),
      triangleLabel (Sum.inr ⟨c, p + 2⟩) = triangleLabel (Sum.inr ⟨c, p⟩) := by
    decide +kernel
  have s1 : ∀ x : Fin 3, (triangle h a b c).sign x =
      if (triangleStart a b c (Sum.inr ⟨x, 0⟩) == triangleStart a b c (Sum.inr ⟨x, 1⟩)) !=
        ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] x then 1 else -1 :=
    fun _ => rfl
  have s2 : ∀ x : Fin 3, (triangle' h a b c).sign x =
      if (triangleStart a b c (Sum.inr ⟨x, 0⟩) == triangleStart a b c (Sum.inr ⟨x, 1⟩)) !=
        ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] x then 1 else -1 :=
    fun _ => rfl
  have hd : ∀ β : Fin 6 → Bool,
      (triangle' h a b c).crossingSum w (fun x => β (triangleLabel x)) =
        (triangle h a b c).crossingSum w (fun x => β (triangleLabel x)) := fun β =>
    Finset.sum_congr rfl fun x _ => congrArg (w _ _) ((s2 x).trans (s1 x).symm)
  exact Set.Subset.antisymm
    (colouringSet_subset_of_labels triangleLabel triangleLabel 3 r1 r6 r7 r3 hd)
    (colouringSet_subset_of_labels triangleLabel triangleLabel 3 r2 r5 r7 r4 fun β => (hd β).symm)

/-- A Reidemeister move does not change the colourings of the strands of an oriented tangle
diagram, the colours at the ends and the sum over the crossings, if the crossings of a strand with
itself do not count. -/
theorem RMove.colouringSet_eq (hw : ∀ x y ε, w x y ε = w y x ε)
    (hodd : ∀ x y ε, w x y (-ε) = -w x y ε) (hself : ∀ x ε, w x x ε = 0)
    {T T' : OrientedTangleDiagram s} (h : RMove T T') : T.colouringSet w = T'.colouringSet w := by
  induction h with
  | r1 b a => exact colouringSet_kink hself b a
  | r2 a c => exact colouringSet_bigon hw hodd a c
  | r3 h a b c => exact colouringSet_triangle h a b c
  | symm _ ih => exact ih.symm
  | relabel _ hiso ih => exact ih.trans (hiso.colouringSet_eq hw)
  | act D T T' i J ν hJ J' ν' hJ' _ hj ih =>
    refine colouringSet_eq_of_isActOriented (OrientedPlanarArcCode.isActOriented_composite hJ ν)
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν') fun j => ?_
    by_cases hji : j = i
    · exact hji ▸ ih
    · rw [hj j hji]

end OrientedTangleDiagram

namespace OrientedTangle

variable {s : List Bool}

/-- The colourings of the ends of an oriented tangle that come from colourings of its strands
with two colours, each with the signed number of crossings between strands of different colours:
twice the linking number of the two parts of the tangle. -/
def linkingSet (x : OrientedTangle s) : Set ((Fin s.length → Bool) × ℤ) :=
  Quot.lift (OrientedTangleDiagram.colouringSet fun x y ε => if x = y then 0 else ε)
    (fun _ _ h =>
      have hw : ∀ (x y : Bool) (ε : ℤ), (if x = y then 0 else ε) = if y = x then 0 else ε :=
        fun _ _ _ => if_congr eq_comm rfl rfl
      h.elim (OrientedTangleDiagram.Iso.colouringSet_eq hw)
        (OrientedTangleDiagram.RMove.colouringSet_eq hw
          (fun x y ε => by split_ifs <;> simp) fun _ _ => if_pos rfl)) x

/-- The colourings of an oriented tangle are those of any of its diagrams. -/
theorem linkingSet_mk (T : OrientedTangleDiagram s) :
    (mk T).linkingSet = T.colouringSet fun x y ε => if x = y then 0 else ε :=
  rfl

/-- The linking numbers are invariants of oriented tangles: if two diagrams draw the same
oriented tangle, every colouring of the strands of the first is matched by a colouring of the
strands of the second with the same colours at the ends and the same signed number of crossings
between strands of different colours. -/
theorem exists_isStrandColouring_of_mk_eq {T T' : OrientedTangleDiagram s} (h : mk T = mk T')
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool}
    (hκ : T.IsStrandColouring κ) :
    ∃ κ', T'.IsStrandColouring κ' ∧ (∀ q, κ' (Sum.inl q) = κ (Sum.inl q)) ∧
      T'.mixedSign κ' = T.mixedSign κ := by
  have h1 := (linkingSet_mk T).symm.trans ((congrArg linkingSet h).trans (linkingSet_mk T'))
  obtain ⟨κ', hκ', h2, h3⟩ := h1.subset
    (show ((fun q => κ (Sum.inl q)), T.mixedSign κ) ∈ _ from ⟨κ, hκ, rfl, rfl⟩)
  exact ⟨κ', hκ', congrFun h2, h3⟩

end OrientedTangle

end BarNatan
