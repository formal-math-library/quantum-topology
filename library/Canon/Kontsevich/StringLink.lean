/-
The Kontsevich integral of a framed string link.
-/
import Canon.Kontsevich.Framed
import Canon.Tangle.Morse
import Canon.Tangle.StringLink
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# The Kontsevich integral of a string link

The Kontsevich integral makes sense for tangles: the chords join points of the strands, and the
chord diagrams are diagrams on the strands. For a tangle `T` in Morse position whose skeleton
consists of `m` intervals, with the `z`-axis of its box as the height, and for a framing of `T`,
given by the framing numbers of the strands, this file defines the framed integral of `T`,
normalised at the maxima of the height, as a sequence of elements of the space of Jacobi diagrams
on the strands of `T`. It serves for string links, in which each strand runs from one face to the
other.

## Main definitions

* `Kontsevich.stringLinkIntegral`: the final framed integral `I^fr(T)` of a framed string link;
* `Kontsevich.stringLinkIntegral.framedTerm`: the preliminary framed integral `Z^fr(T)`, before
  the correction at the maxima, degree by degree;
* `Kontsevich.stringLinkIntegral.unframedTerm`: the preliminary integral `Z(T)` of the tangle
  without its framing, degree by degree;
* `Kontsevich.stringLinkIntegral.humpPower`: the series `Z^fr(H) ^ (-n)` of the hump;
* `Kontsevich.stringLinkIntegral.term`: the term of degree `d` of the final integral.

Their ingredients are:

* `Kontsevich.stringLinkIntegral.IsChord`: a horizontal chord of the tangle at a given height;
* `Kontsevich.stringLinkIntegral.chordForm`: the coefficient of `dt` in `(dz - dz') / (z - z')`;
* `Kontsevich.stringLinkIntegral.coefficient`: the coefficient of a chord diagram on the strands;
* `Kontsevich.stringLinkIntegral.deframed`: the deframing of a chord diagram on the strands;
* `Kontsevich.stringLinkIntegral.frame`: the multiplication of one strand by `exp (w Θ / 2)`;
* `Kontsevich.stringLinkIntegral.numMaxima`: the number of maxima of the height on a strand;
* `Kontsevich.stringLinkIntegral.normalize`: the division of one strand by a power of the
  integral of the hump;
* `Kontsevich.stringLinkIntegral.joinAt`: the action of a series of chord diagrams on a circle
  on one strand.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi MeasureTheory Set

variable {m : ℕ}

/-- The complex coordinate `z = x + i y` of the point of parameter `s` on the `i`-th strand of a
tangle in the box with coordinates `(x, y, z)`. -/
def planar (T : TangleB m 0) (i : Fin m) (s : ℝ) : ℂ :=
  ⟨(T.arc i s).1, (T.arc i s).2.1⟩

/-- A horizontal chord of the tangle `T` at the height `τ`: an unordered pair of distinct points
of the strands at that height. A point is given by the number `i` of its strand and its
parameter `s` in `[0, 1]`, and the pair is listed with its smaller point first, for the order in
which `(i, s)` comes before `(i', s')` when `i < i'`, or `i = i'` and `s < s'`. -/
def IsChord (T : TangleB m 0) (τ : ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) : Prop :=
  q.1.2 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧
    T.arcHeight q.1.1 q.1.2 = τ ∧ T.arcHeight q.2.1 q.2.2 = τ ∧ toLex q.1 < toLex q.2

/-- The sign of a point of a tangle in the Kontsevich integral: `-1` where the height decreases
along the orientation of the strand, and `1` elsewhere. -/
def sign (T : TangleB m 0) (p : Fin m × ℝ) : ℂ :=
  if deriv (T.arcHeight p.1) p.2 < 0 then -1 else 1

/-- The derivative `dz / dt` of the complex coordinate with respect to the height along the
strand through the point `p`. -/
def slope (T : TangleB m 0) (p : Fin m × ℝ) : ℂ :=
  deriv (planar T p.1) p.2 / deriv (T.arcHeight p.1) p.2

/-- The coefficient of `dt` in the form `(dz - dz') / (z - z')` for the chord `q` joining the
points `(z, t)` and `(z', t)` of the tangle, both moving with the height `t`. -/
def chordForm (T : TangleB m 0) (q : (Fin m × ℝ) × (Fin m × ℝ)) : ℂ :=
  (slope T q.1 - slope T q.2) / (planar T q.1.1 q.1.2 - planar T q.2.1 q.2.2)

/-- The height `τ` is a regular level of the tangle `T`: it lies strictly between the bottom and
the top of the box, and no point of `T` at the height `τ` is a critical point of the height. -/
def IsRegularLevel (T : TangleB m 0) (τ : ℝ) : Prop :=
  0 < τ ∧ τ < T.height ∧
    ∀ (i : Fin m), ∀ s ∈ Icc (0 : ℝ) 1, T.arcHeight i s = τ → deriv (T.arcHeight i) s ≠ 0

/-- The foot `(j, b)` of a pairing `P`: the first point of the `j`-th chord for `b = false`, the
second one for `b = true`. -/
def foot {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)) (f : Fin d × Bool) : Fin m × ℝ :=
  bif f.2 then (P f.1).2 else (P f.1).1

/-- The family of words `W` records the chord diagram of the pairing `P` on the strands: for each
strand `i`, the word `W i` lists the feet of the chords of `P` that lie on the `i`-th strand, in
the order in which they are met along the strand, from its start. -/
def IsFeetOf {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ))
    (W : Fin m → List (Fin d × Bool)) : Prop :=
  ∀ i, (W i).Pairwise (fun f g => (foot P f).2 < (foot P g).2) ∧
    ∀ f, f ∈ W i ↔ (foot P f).1 = i

/-- The coefficient, in the part of degree `d` of the Kontsevich integral of the tangle `T`, of
the chord diagram on the strands whose feet are listed by `W`: the factor `(2πi)^(-d)` times the
integral, over the regular levels `t₁ > t₂ > … > t_d`, of the sum over all pairings `P` with that
diagram of `(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`. A pairing chooses a horizontal chord of `T`
at each of the heights; its `j`-th chord, at the height `t_j`, has the feet `(j, false)` and
`(j, true)`, and `↓` counts the feet of the chords at which the strand runs downwards.

A sum over infinitely many pairings, or the integral of a function that is not integrable, is
read as zero. -/
def coefficient (T : TangleB m 0) (d : ℕ) (W : Fin m → List (Fin d × Bool)) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
      ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))

/-- The family of words `W` lists every foot of `d` chords exactly once: it is the list of the
feet of a chord diagram with `d` numbered chords on `m` strands. -/
def IsFeetCode {d : ℕ} (W : Fin m → List (Fin d × Bool)) : Prop :=
  (∀ i, (W i).Nodup) ∧ (∀ i i', i ≠ i' → (W i).Disjoint (W i')) ∧ ∀ f, ∃ i, f ∈ W i

/-- The chord diagram on `m` strands with `d` chords whose feet are listed along the strands by
`W`, as a Jacobi diagram without trivalent vertices: the legs are the feet `(j, b)`, the two feet
of a chord are joined by an edge, and the legs on the `i`-th strand are those of `W i`, in this
order. -/
def feetDiagram {d : ℕ} (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) :
    TangleDiagram (Fin m) where
  V := Fin 0
  L := Fin d × Bool
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl _) Bool.involutive_not.toPerm)
      pair_pair := by rintro (⟨v, _⟩ | ⟨j, b⟩) <;> simp
      pair_ne := by
        rintro (⟨v, _⟩ | ⟨j, b⟩)
        · exact v.elim0
        · cases b <;> simp }
  legs := W
  legs_nodup := hW.1
  legs_disjoint := hW.2.1
  legs_cover := hW.2.2
  linked_leg := fun v => v.elim0

/-- The class, in the space of Jacobi diagrams on `m` strands, of the chord diagram whose feet
are listed by `W`; zero if `W` does not list every foot once. -/
def ofFeet {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  open Classical in
  if hW : IsFeetCode W then TangleSpace.of ℂ _ (feetDiagram W hW) else 0

/-- The chords of the diagram listed by `W` that have both feet on one strand. -/
def selfChords {d : ℕ} (W : Fin m → List (Fin d × Bool)) : Finset (Fin d) :=
  Finset.univ.filter fun j => ∃ i, (j, false) ∈ W i ∧ (j, true) ∈ W i

/-- The family of words `W` in which every chord of `S` is made isolated: on each strand, the
feet of the chords of `S` are taken away, and for each chord of `S` whose first foot lay on the
strand its two feet are put at the start of the strand, next to each other. For a chord with
both feet on one strand this replaces the chord by an isolated chord on that strand. -/
def isolated {d : ℕ} (W : Fin m → List (Fin d × Bool)) (S : Finset (Fin d)) :
    Fin m → List (Fin d × Bool) :=
  fun i => ((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).flatMap (fun f => [f, (f.1, true)]) ++
    (W i).filter fun f => f.1 ∉ S

/-- The deframing of the chord diagram on `m` strands whose feet are listed by `W`, in the space
of Jacobi diagrams on the strands: the sum, over all sets `S` of chords with both feet on one
strand, of `(-1) ^ |S|` times the class of the diagram in which the chords of `S` are made
isolated. It vanishes on a diagram with an isolated chord, so that it gives the section of the
projection onto the diagrams without framing that is used to define the framed integral. -/
def deframed {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ S ∈ (selfChords W).powerset, (-1 : ℂ) ^ S.card • ofFeet (isolated W S)

/-- The preliminary Kontsevich integral `Z(T)` of a Morse tangle `T` of intervals, as the sequence
of its terms in each degree. The term of degree `d` is

`(2πi)^(-d) ∫_{0 < t_d < … < t₁ < h} ∑_P (-1)^↓ p(D_P) ∏_j (dz_j - dz_j') / (z_j - z_j')`,

where `z = x + i y` and the height `t`, between the bottom `0` and the top `h`, are read off the
coordinates of the box. The sum is over the pairings `P`, the choices of a horizontal chord
`(z_j, z_j')` of `T` at each non-critical height `t_j`; `D_P` is the chord diagram of `P` on the
strands, and `↓` counts the feet at which the strand runs downwards. The deframing `p` makes the
series of unframed diagrams one of framed diagrams: it sends a diagram with an isolated chord to
zero. Nothing is corrected at the maxima of the height.

See more: cdm-vassiliev-book p.236
See more: cdm-vassiliev-book p.230
See more: cdm-vassiliev-book p.262
Convention: `Z(T)` is taken among framed diagrams, as on p.262, by the deframing; each chord diagram has its own integral; setting: Morse tangles of intervals, the formula being kept for others as default; an infinite sum of pairings or a divergent integral is read as 0. -/
def unframedTerm (T : TangleB m 0) (d : ℕ) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ᶠ W : Fin m → List (Fin d × Bool), coefficient T d W • deframed W

/-- The factor by which the framing of a strand enters the Kontsevich integral: the term of
degree `e` of the series `exp (w Θ / 2)`, as a closed Jacobi diagram. Here `Θ` is the chord
diagram with one chord on a circle, and `w` is the framing number of the strand. -/
def framingFactor (w : ℤ) (e : ℕ) : ClosedSpace ℂ :=
  ofChordSpace ℂ (framedIntegral.expTheta ((w : ℂ) / 2) e : ChordDiagram.Space ℂ 1)

/-- The sequence `y` of Jacobi diagrams on `m` strands multiplied, on the `i`-th strand, by the
series `exp (w Θ / 2)`: the series acts on the `i`-th strand by connected sum, term by term, so
that `Θ` becomes an isolated chord on this strand. -/
def frame (i : Fin m) (w : ℤ) (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  fun d => ∑ p ∈ Finset.antidiagonal d,
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (framingFactor w p.1) (y p.2)

/-- The preliminary framed Kontsevich integral `Z^fr(T)` of a Morse tangle `T` of intervals whose
`i`-th strand has the framing number `w i`, as the sequence of its terms in each degree:

`Z^fr(T) = Z(T) · ∏_i exp (w i • Θ_i / 2)`,

where `Z(T)` is the preliminary integral `Kontsevich.stringLinkIntegral.unframedTerm` of the
tangle without its framing and `Θ_i` is the isolated chord on the `i`-th strand. Like `Z(T)`, it
is not corrected at the maxima of the height: that is done by the final integral
`Kontsevich.stringLinkIntegral`.

See more: cdm-vassiliev-book p.263
See more: cdm-vassiliev-book p.262
See more: cdm-vassiliev-book p.236
Convention: `Z^fr(T) := Z(T)·∏ exp(w i Θ_i/2)` (p.262), framing given by self-linking numbers `w i`, `Z(T)` lifted by deframing; setting: Morse tangles of intervals, formula kept for others as default; infinite sum of pairings or divergent integral read as 0. -/
def framedTerm (T : TangleB m 0) (w : Fin m → ℤ) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  (List.finRange m).foldr (fun i y => frame i (w i) y) (unframedTerm T)

/-- The number of maxima of the height in the interior of the `i`-th strand of a tangle: the
number of parameters strictly between the two ends of the strand at which the height has a local
maximum; zero if there are infinitely many. -/
def numMaxima (T : TangleB m 0) (i : Fin m) : ℕ :=
  Set.ncard {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s}

/-- The term of degree `e` of the series `Z^fr(H) ^ (-n)`, as a closed Jacobi diagram: the factor
by which a tangle is corrected on a strand with `n` maxima of the height. Here `H` is the hump and
`Z^fr(H) = Z(H) · exp (0 Θ / 2)` is the preliminary framed integral for the zero framing: the
integral `Z(H)` over the chords of the hump itself, with no correction at its critical points,
lifted to framed diagrams by the deframing. It is a series that begins with `1`, and the power
`-n` is taken in the algebra of these series, where `(1 + a)⁻¹ = 1 - a + a² - …`. The inverse is
`Ring.inverse`, which is the inverse here, and `n = 0` gives the unit.

See more: cdm-vassiliev-book p.263
See more: cdm-vassiliev-book p.262
Convention: the hump has framing zero, so its preliminary framed integral is its preliminary integral lifted by the deframing; its degree-0 term is 1, so it is a unit and the default 0 of `Ring.inverse` off units is never taken; the series acts as a closed Jacobi diagram, term by term. -/
def humpPower (n e : ℕ) : ClosedSpace ℂ :=
  ofChordSpace ℂ
    ((Ring.inverse (framedIntegral.toFramed (integral hump)) ^ n) e : ChordDiagram.Space ℂ 1)

/-- The sequence `y` of Jacobi diagrams on `m` strands divided, on the `i`-th strand, by
`Z^fr(H) ^ n`: the series `Z^fr(H) ^ (-n)` acts on the `i`-th strand by connected sum, term by
term. -/
def normalize (i : Fin m) (n : ℕ) (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  fun d => ∑ p ∈ Finset.antidiagonal d,
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (humpPower n p.1) (y p.2)

/-- The action of a series `x` of chord diagrams on a circle on a sequence `y` of Jacobi diagrams
on `m` strands, along the `i`-th strand: each term of `x` is joined to the strand by connected
sum, and the result in degree `d` collects the pairs of terms whose degrees add up to `d`. For
`x = Z^fr(H) ^ (-n)` this is `normalize i n`, by definition. -/
def joinAt (i : Fin m) (x : ChordDiagram.Space.Completed ℂ 1)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  fun d => ∑ p ∈ Finset.antidiagonal d,
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (ofChordSpace ℂ (x p.1 : ChordDiagram.Space ℂ 1)) (y p.2)

/-- The term of degree `d` of the Kontsevich integral of the tangle `T` whose `i`-th strand has
the framing number `w i`: the framed integral before normalisation, divided on each strand by
`Z^fr(H) ^ n`, where `n` is the number of maxima of the height on the strand. -/
def term (T : TangleB m 0) (w : Fin m → ℤ) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  (List.finRange m).foldr (fun i y => normalize i (numMaxima T i) y) (framedTerm T w)

/-- The chord diagram with `d` chords on `m` strands has degree `d`. -/
theorem degree_feetDiagram {d : ℕ} (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) :
    (feetDiagram W hW).degree = d := by
  change (Fintype.card (Fin 0) + Fintype.card (Fin d × Bool)) / 2 = d
  simp

theorem ofFeet_mem_degreePart {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    ofFeet W ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  unfold ofFeet
  split_ifs with hW
  · have h := TangleSpace.of_mem_degreePart ℂ (fun _ : Fin m => SiteKind.interval)
      (feetDiagram W hW)
    rwa [degree_feetDiagram] at h
  · exact Submodule.zero_mem _

theorem deframed_mem_degreePart {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    deframed W ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ofFeet_mem_degreePart _)

theorem unframedTerm_mem_degreePart (T : TangleB m 0) (d : ℕ) :
    unframedTerm T d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro W
  exact Submodule.smul_mem _ _ (deframed_mem_degreePart W)

theorem framingFactor_mem_degreePart (w : ℤ) (e : ℕ) :
    framingFactor w e ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) e :=
  ofChordSpace_mem_degreePart ℂ e _ (SetLike.coe_mem _)

theorem frame_mem_degreePart (i : Fin m) (w : ℤ)
    {y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hy : ∀ d, y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) (d : ℕ) :
    frame i w y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  refine Submodule.sum_mem _ fun p hp => ?_
  have h := TangleSpace.connSum_mem_degreePart ℂ (fun _ : Fin m => SiteKind.interval) i
    (Or.inl rfl) (framingFactor_mem_degreePart w p.1) (hy p.2)
  rwa [Finset.mem_antidiagonal.mp hp] at h

theorem framedTerm_mem_degreePart (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    framedTerm T w d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  unfold framedTerm
  induction List.finRange m generalizing d with
  | nil => exact unframedTerm_mem_degreePart T d
  | cons i l ih => exact frame_mem_degreePart i _ ih d

theorem humpPower_mem_degreePart (n e : ℕ) :
    humpPower n e ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) e :=
  ofChordSpace_mem_degreePart ℂ e _ (SetLike.coe_mem _)

theorem joinAt_mem_degreePart (i : Fin m) (x : ChordDiagram.Space.Completed ℂ 1)
    {y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hy : ∀ d, y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) (d : ℕ) :
    joinAt i x y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  refine Submodule.sum_mem _ fun p hp => ?_
  have h := TangleSpace.connSum_mem_degreePart ℂ (fun _ : Fin m => SiteKind.interval) i
    (Or.inl rfl) (ofChordSpace_mem_degreePart ℂ p.1 _ (SetLike.coe_mem (x p.1))) (hy p.2)
  rwa [Finset.mem_antidiagonal.mp hp] at h

theorem normalize_mem_degreePart (i : Fin m) (n : ℕ)
    {y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hy : ∀ d, y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) (d : ℕ) :
    normalize i n y d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d :=
  joinAt_mem_degreePart i _ hy d

/-- The term of degree `d` of the Kontsevich integral of a tangle is homogeneous of degree
`d`. -/
theorem term_mem_degreePart (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    term T w d ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d := by
  unfold term
  induction List.finRange m generalizing d with
  | nil => exact framedTerm_mem_degreePart T w d
  | cons i l ih => exact normalize_mem_degreePart i _ ih d

end stringLinkIntegral

open Jacobi in
/-- The final framed Kontsevich integral `I^fr(T)` of a framed string link `T` with `m` strands, in
Morse position: a series of Jacobi diagrams on the strands,

`I^fr(T) = Z^fr(H) ^ (-n_1) # … # Z^fr(H) ^ (-n_m) # Z^fr(T)`.

Here `Z^fr(T)` is the preliminary integral `Kontsevich.stringLinkIntegral.framedTerm`, `n_i` is
the number of maxima of the height on the `i`-th strand, on which `Z^fr(H) ^ (-n_i)` acts by
connected sum, and `Z^fr(H)` is the preliminary integral of the hump `H` with the framing zero:
the integral `Z(H)`, not corrected at the maxima of `H`, lifted by the deframing.

For a framing by horizontal vectors, `Z^fr(T)` is the limit, as `ε` tends to zero, of the integrals
over the chords that join `T` to its push-off by `ε` along the framing, with the factor `1 / (4πi)`
for each chord. This is proved in `Canon.Lemmas.Kontsevich.PushOff.Limit`.

The domain is that of the source, tangles in Morse position (`TangleB.IsMorse`), whose strands
have finitely many maxima. For other tangles the source defines nothing, and the same formula is
kept as a default, in which infinitely many maxima count as none.

The framing is given by numbers: `w i` is the linking number of the `i`-th strand with its
push-off along the framing, the two being closed up outside the box.

See more: cdm-vassiliev-book p.263
See more: cdm-vassiliev-book p.262
See more: cdm-vassiliev-book p.236
Convention: framing = numbers `w i` (self-linking); setting: Morse string links; others (returning strands, non-Morse) outside, p.263's formula as default, divergent read 0, infinitely many maxima as none; `Z^fr(T) := Z(T)·∏exp(w i Θ_i/2)` (p.262); `Z^fr(H)` preliminary = lifted `integral hump`, uncorrected. -/
def stringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval)) :=
  ⟨PowerSeries.mk ((List.finRange m).foldr
      (fun i y => stringLinkIntegral.joinAt i
        (Ring.inverse (framedIntegral.toFramed (integral hump)) ^ stringLinkIntegral.numMaxima T i)
        y)
      (stringLinkIntegral.framedTerm T w)), fun d => by
    rw [PowerSeries.coeff_mk]
    induction List.finRange m generalizing d with
    | nil => exact stringLinkIntegral.framedTerm_mem_degreePart T w d
    | cons i l ih => exact stringLinkIntegral.joinAt_mem_degreePart i _ ih d⟩

end Kontsevich

end
