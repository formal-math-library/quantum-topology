/-
The final framed Kontsevich integral of a framed tangle.
-/
import Canon.Kontsevich.StringLink

/-!
# The final framed Kontsevich integral of a framed tangle

The Kontsevich integral of a framed knot has a version for framed tangles, whose components may
be arcs or closed curves. The chords join points of the tangle at one height, the chord diagrams
are diagrams on the components of the tangle, and the integral is corrected on every component:
by `exp (w Θ / 2)` for the framing number `w` of the component, and by a power of the integral of
the hump for the maxima of the height on the component. A tangle is taken in its box, with the
`z`-axis of the box as the height and `x + i y` as the complex coordinate; its arcs are numbered
before its closed components.

## Main definitions

* `Kontsevich.finalFramedTangleIntegral`: the final framed Kontsevich integral `I^fr(T)` of a
  tangle with framing numbers. Its ingredients carry its name:
  * `Kontsevich.finalFramedTangleIntegral.kind`: the kind, interval or circle, of a component;
  * `Kontsevich.finalFramedTangleIntegral.point`, `.parameters`: the points of a component and
    their parameters;
  * `Kontsevich.finalFramedTangleIntegral.IsChord`: a horizontal chord of the tangle;
  * `Kontsevich.finalFramedTangleIntegral.coefficient`: the coefficient of a chord diagram on the
    components;
  * `Kontsevich.finalFramedTangleIntegral.deframed`: the deframing of a chord diagram;
  * `Kontsevich.finalFramedTangleIntegral.unframedTerm`: the term of degree `d` of the integral
    of the tangle without its framing;
  * `Kontsevich.finalFramedTangleIntegral.act`: the action of a series of diagrams on a circle on
    one component, by connected sum;
  * `Kontsevich.finalFramedTangleIntegral.framedTerm`: the term of degree `d` of the framed
    integral `Z^fr(T)`;
  * `Kontsevich.finalFramedTangleIntegral.numMaxima`: the number of maxima of the height on a
    component;
  * `Kontsevich.finalFramedTangleIntegral.term`: the term of degree `d` of `I^fr(T)`.

The series `exp (w Θ / 2)` and the powers of the integral of the hump are those of the integral
of a string link, `Kontsevich.stringLinkIntegral.framingFactor` and
`Kontsevich.stringLinkIntegral.humpPower`, as are the lists of the feet of a chord diagram.
-/

noncomputable section

namespace Kontsevich

namespace finalFramedTangleIntegral

open Jacobi MeasureTheory Set
open stringLinkIntegral (IsFeetOf IsFeetCode feetDiagram selfChords isolated framingFactor
  humpPower degree_feetDiagram framingFactor_mem_degreePart humpPower_mem_degreePart)

variable {a c : ℕ}

/-- The kinds of the components of a tangle with `a` arcs and `c` closed components, the arcs
being numbered before the closed components: an interval for every arc and a circle for every
closed component. -/
def kind (a c : ℕ) : Fin (a + c) → SiteKind :=
  Fin.append (fun _ => SiteKind.interval) (fun _ => SiteKind.circle)

/-- Every component of a tangle is an interval or a circle. -/
theorem kind_eq (a c : ℕ) (i : Fin (a + c)) :
    kind a c i = SiteKind.interval ∨ kind a c i = SiteKind.circle := by
  induction i using Fin.addCases <;> simp [kind]

/-- The point of parameter `s` on the `i`-th component of a tangle, the arcs being numbered
before the closed components. -/
def point (T : TangleB a c) : Fin (a + c) → ℝ → ℝ × ℝ × ℝ :=
  Fin.append T.arc T.circle

/-- The parameters of the points of the `i`-th component of a tangle: the interval `[0, 1]` for
an arc and one period `[0, 1)` for a closed component, so that every point of the tangle has one
parameter. -/
def parameters (a c : ℕ) : Fin (a + c) → Set ℝ :=
  Fin.append (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1)

/-- The parameters of the points of the `i`-th component of a tangle that are not ends of the
tangle: the open interval `(0, 1)` for an arc and one period `[0, 1)` for a closed component. -/
def innerParameters (a c : ℕ) : Fin (a + c) → Set ℝ :=
  Fin.append (fun _ => Ioo (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1)

/-- The height of the point of parameter `s` on the `i`-th component of a tangle: its third
coordinate in the box. -/
def height (T : TangleB a c) (i : Fin (a + c)) (s : ℝ) : ℝ :=
  (point T i s).2.2

/-- The complex coordinate `z = x + i y` of the point of parameter `s` on the `i`-th component of
a tangle in the box with coordinates `(x, y, z)`. -/
def planar (T : TangleB a c) (i : Fin (a + c)) (s : ℝ) : ℂ :=
  ⟨(point T i s).1, (point T i s).2.1⟩

/-- A horizontal chord of the tangle `T` at the height `τ`: an unordered pair of distinct points
of the tangle at that height. A point is given by the number `i` of its component and its
parameter `s`, and the pair is listed with its smaller point first, for the order in which
`(i, s)` comes before `(i', s')` when `i < i'`, or `i = i'` and `s < s'`. -/
def IsChord (T : TangleB a c) (τ : ℝ) (q : (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)) : Prop :=
  q.1.2 ∈ parameters a c q.1.1 ∧ q.2.2 ∈ parameters a c q.2.1 ∧
    height T q.1.1 q.1.2 = τ ∧ height T q.2.1 q.2.2 = τ ∧ toLex q.1 < toLex q.2

/-- The sign of a point of a tangle in the Kontsevich integral: `-1` where the height decreases
along the orientation of the component, and `1` elsewhere. -/
def sign (T : TangleB a c) (p : Fin (a + c) × ℝ) : ℂ :=
  if deriv (height T p.1) p.2 < 0 then -1 else 1

/-- The derivative `dz / dt` of the complex coordinate with respect to the height along the
component through the point `p`. -/
def slope (T : TangleB a c) (p : Fin (a + c) × ℝ) : ℂ :=
  deriv (planar T p.1) p.2 / deriv (height T p.1) p.2

/-- The coefficient of `dt` in the form `(dz - dz') / (z - z')` for the chord `q` joining the
points `(z, t)` and `(z', t)` of the tangle, both moving with the height `t`. -/
def chordForm (T : TangleB a c) (q : (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)) : ℂ :=
  (slope T q.1 - slope T q.2) / (planar T q.1.1 q.1.2 - planar T q.2.1 q.2.2)

/-- The height `τ` is a regular level of the tangle `T`: it lies strictly between the bottom and
the top of the box, and no point of `T` at the height `τ` is a critical point of the height. -/
def IsRegularLevel (T : TangleB a c) (τ : ℝ) : Prop :=
  0 < τ ∧ τ < T.height ∧
    ∀ (i : Fin (a + c)), ∀ s ∈ parameters a c i, height T i s = τ → deriv (height T i) s ≠ 0

/-- The coefficient, in the part of degree `d` of the Kontsevich integral of the tangle `T`, of
the chord diagram on the components whose feet are listed by `W`: the factor `(2πi)^(-d)` times
the integral, over the regular levels `t₁ > t₂ > … > t_d`, of the sum over all pairings `P` with
that diagram of `(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`. A pairing chooses a horizontal chord of
`T` at each of the heights; its `j`-th chord, at the height `t_j`, has the feet `(j, false)` and
`(j, true)`, and `↓` counts the feet of the chords at which the component runs downwards. The
word `W i` lists the feet on the `i`-th component in the order of their parameters, a closed
component being cut at its point of parameter `0`.

A sum over infinitely many pairings, or the integral of a function that is not integrable, is
read as zero. -/
def coefficient (T : TangleB a c) (d : ℕ) (W : Fin (a + c) → List (Fin d × Bool)) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
      ∑ᶠ P ∈ {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))

/-- The class, in the space of Jacobi diagrams on `n` components of the kinds `κ`, of the chord
diagram whose feet are listed by `W`; zero if `W` does not list every foot once. -/
def ofFeet {n : ℕ} (κ : Fin n → SiteKind) {d : ℕ} (W : Fin n → List (Fin d × Bool)) :
    TangleSpace ℂ κ :=
  open Classical in
  if hW : IsFeetCode W then TangleSpace.of ℂ κ (feetDiagram W hW) else 0

/-- The deframing of the chord diagram on `n` components whose feet are listed by `W`, in the
space of Jacobi diagrams on the components: the sum, over all sets `S` of chords with both feet
on one component, of `(-1) ^ |S|` times the class of the diagram in which the chords of `S` are
made isolated. It vanishes on a diagram with an isolated chord, so that it gives the section of
the projection onto the diagrams without framing that is used to define the framed integral. -/
def deframed {n : ℕ} (κ : Fin n → SiteKind) {d : ℕ} (W : Fin n → List (Fin d × Bool)) :
    TangleSpace ℂ κ :=
  ∑ S ∈ (selfChords W).powerset, (-1 : ℂ) ^ S.card • ofFeet κ (isolated W S)

/-- The part of degree `d` of the Kontsevich integral `Z(T)` of the tangle `T` without a
framing, regarded as a combination of Jacobi diagrams on the components: the sum, over the chord
diagrams with `d` chords on the components, of the coefficient of the diagram times its
deframing. -/
def unframedTerm (T : TangleB a c) (d : ℕ) : TangleSpace ℂ (kind a c) :=
  ∑ᶠ W : Fin (a + c) → List (Fin d × Bool), coefficient T d W • deframed (kind a c) W

/-- The action of a series `x` of closed Jacobi diagrams on a series `y` of Jacobi diagrams on
`n` components, along the `i`-th component, an interval or a circle: the terms of `x` are joined
to the `i`-th component of the terms of `y` by connected sum, and the term of degree `d` of the
result collects the terms of `x` and `y` whose degrees add up to `d`. -/
def act {n : ℕ} (κ : Fin n → SiteKind) (i : Fin n)
    (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle) (x : ℕ → ClosedSpace ℂ)
    (y : ℕ → TangleSpace ℂ κ) : ℕ → TangleSpace ℂ κ :=
  fun d => ∑ p ∈ Finset.antidiagonal d, TangleSpace.connSum ℂ κ i hi (x p.1) (y p.2)

/-- The part of degree `d` of the framed Kontsevich integral `Z^fr(T)` of the tangle `T` whose
`i`-th component has the framing number `w i`, before the normalisation at the maxima of the
height: the integral of `T` without its framing, acted on along the `i`-th component by the
series `exp (w i • Θ / 2)`, for every component. Here `Θ` is the chord diagram with one chord on
a circle, which becomes an isolated chord on the component. -/
def framedTerm (T : TangleB a c) (w : Fin (a + c) → ℤ) : ℕ → TangleSpace ℂ (kind a c) :=
  (List.finRange (a + c)).foldr
    (fun i y => act (kind a c) i (kind_eq a c i) (framingFactor (w i)) y) (unframedTerm T)

/-- The number `m_i` of maxima of the height on the `i`-th component of a tangle: the number of
points of the component, other than the two ends of an arc, at which the height along the
component has a local maximum; zero if there are infinitely many. -/
def numMaxima (T : TangleB a c) (i : Fin (a + c)) : ℕ :=
  Set.ncard {s : ℝ | s ∈ innerParameters a c i ∧ IsLocalMax (height T i) s}

/-- The term of degree `d` of the final framed Kontsevich integral of the tangle `T` whose `i`-th
component has the framing number `w i`: the framed integral `Z^fr(T)`, acted on along the `i`-th
component by the series `Z^fr(H) ^ (-m_i)`, for every component. Here `H` is the hump with the
zero framing and `m_i` is the number of maxima of the height on the `i`-th component. -/
def term (T : TangleB a c) (w : Fin (a + c) → ℤ) : ℕ → TangleSpace ℂ (kind a c) :=
  (List.finRange (a + c)).foldr
    (fun i y => act (kind a c) i (kind_eq a c i) (humpPower (numMaxima T i)) y) (framedTerm T w)

theorem ofFeet_mem_degreePart {n : ℕ} (κ : Fin n → SiteKind) {d : ℕ}
    (W : Fin n → List (Fin d × Bool)) : ofFeet κ W ∈ TangleSpace.degreePart ℂ κ d := by
  unfold ofFeet
  split_ifs with hW
  · have h := TangleSpace.of_mem_degreePart ℂ κ (feetDiagram W hW)
    rwa [degree_feetDiagram] at h
  · exact Submodule.zero_mem _

theorem deframed_mem_degreePart {n : ℕ} (κ : Fin n → SiteKind) {d : ℕ}
    (W : Fin n → List (Fin d × Bool)) : deframed κ W ∈ TangleSpace.degreePart ℂ κ d :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ofFeet_mem_degreePart κ _)

theorem unframedTerm_mem_degreePart (T : TangleB a c) (d : ℕ) :
    unframedTerm T d ∈ TangleSpace.degreePart ℂ (kind a c) d := by
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy) ?_
  intro W
  exact Submodule.smul_mem _ _ (deframed_mem_degreePart _ W)

theorem act_mem_degreePart {n : ℕ} (κ : Fin n → SiteKind) (i : Fin n)
    (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {x : ℕ → ClosedSpace ℂ}
    (hx : ∀ e, x e ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) e)
    {y : ℕ → TangleSpace ℂ κ} (hy : ∀ d, y d ∈ TangleSpace.degreePart ℂ κ d) (d : ℕ) :
    act κ i hi x y d ∈ TangleSpace.degreePart ℂ κ d := by
  refine Submodule.sum_mem _ fun p hp => ?_
  have h := TangleSpace.connSum_mem_degreePart ℂ κ i hi (hx p.1) (hy p.2)
  rwa [Finset.mem_antidiagonal.mp hp] at h

theorem framedTerm_mem_degreePart (T : TangleB a c) (w : Fin (a + c) → ℤ) (d : ℕ) :
    framedTerm T w d ∈ TangleSpace.degreePart ℂ (kind a c) d := by
  unfold framedTerm
  induction List.finRange (a + c) generalizing d with
  | nil => exact unframedTerm_mem_degreePart T d
  | cons i l ih => exact act_mem_degreePart _ i _ (framingFactor_mem_degreePart _) ih d

/-- The term of degree `d` of the final framed Kontsevich integral of a tangle is homogeneous of
degree `d`. -/
theorem term_mem_degreePart (T : TangleB a c) (w : Fin (a + c) → ℤ) (d : ℕ) :
    term T w d ∈ TangleSpace.degreePart ℂ (kind a c) d := by
  unfold term
  induction List.finRange (a + c) generalizing d with
  | nil => exact framedTerm_mem_degreePart T w d
  | cons i l ih => exact act_mem_degreePart _ i _ (humpPower_mem_degreePart _) ih d

end finalFramedTangleIntegral

open Jacobi in
/-- The final framed Kontsevich integral `I^fr(T)` of a framed tangle `T` with `a` arcs and `c`
closed components, a series in the completed space of Jacobi diagrams on the components of `T`
over the complex numbers. The framed tangle is given by its underlying tangle `T` in its box and
by its framing numbers `w i`, the arcs being numbered before the closed components: `w i` is the
writhe of the `i`-th component in a diagram of `T` whose blackboard framing is the given framing.

With `z = x + i y` and the height `t` read off the box coordinates `(x, y, t)`, the term of
degree `d` of the integral `Z(T)` of the tangle without its framing is

`(2πi)^(-d) ∫_{0 < t_d < … < t₁ < h} ∑_P (-1)^↓ p(D_P) ∏_j (dz_j - dz_j') / (z_j - z_j')`,

the sum being over the pairings `P`, the choices of a horizontal chord `(z_j, z_j')` of `T` at
each non-critical height `t_j`; `D_P` is the chord diagram of `P` on the components, `↓` counts
the feet at which the component runs downwards, and the deframing `p` makes `Z(T)` a series of
framed diagrams. The framed integral is `Z^fr(T) = Z(T) · ∏_i exp (w i • Θ_i / 2)`, where `Θ_i`
is the isolated chord on the `i`-th component, and

`I^fr(T) = Z^fr(H) ^ (-m_1) # … # Z^fr(H) ^ (-m_k) # Z^fr(T)`,

`H` being the hump with the zero framing, `m_i` the number of maxima of the height on the `i`-th
component and `k = a + c`; the series `Z^fr(H) ^ (-m_i)` of diagrams on a circle acts on the
`i`-th component by connected sum. The integral of a chord diagram with an isolated chord may
diverge: it is read as zero, and the deframing sends such a diagram to zero.

See more: cdm-vassiliev-book p.263
See more: cdm-vassiliev-book p.263
Convention: a framed tangle is a tangle in its box with framing numbers `w i`, arcs first; `Z^fr(T)` = `Z(T) · ∏ exp(w i Θ_i / 2)`; diagrams are Jacobi diagrams modulo STU; divergent integrals and infinite sums of pairings count as zero, infinitely many maxima as none; off Morse position the formula is kept. -/
def finalFramedTangleIntegral {a c : ℕ} (T : TangleB a c) (w : Fin (a + c) → ℤ) :
    GradedCompletion.space (TangleSpace.degreePart ℂ (finalFramedTangleIntegral.kind a c)) :=
  ⟨finalFramedTangleIntegral.term T w, finalFramedTangleIntegral.term_mem_degreePart T w⟩

end Kontsevich

end
