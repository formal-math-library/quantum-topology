/-
Flat pictures which run between the cables at the two levels of a strip.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorValues
import Canon.Bridge.Proofs.GilmerMasbaum.SectorSubstitution
import Canon.Bordism.Cylinder
import Canon.WRT.BandedPoints
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# Flat pictures between two cables

In the plane of the window round one hole the strip of the levels from `-24` to `24` stands for
the cylinder over the interval of a point.  A flat picture is a relative framed link of the strip
which ends below at the strands of a cable of `m` strands, run through forwards, and above at
those of a cable of `n` strands, run through backwards, which stays over the interval, is straight
near both edges, and whose middle lines make a given set.  Such pictures are made along tracks,
closed curves of the plane in pieces which succeed one another, and are carried into the cylinder
over the surface by a change of the levels.

## Main definitions

* `GilmerMasbaum.pictureRegion`, `GilmerMasbaum.pictureEnd`: the strip and its framed points.
* `GilmerMasbaum.IsPictureTrack`: the curves along which the flat pictures are made.
* `GilmerMasbaum.IsFlatPicture`: the flat pictures.
* `GilmerMasbaum.IsPictureLevels`, `GilmerMasbaum.pictureChart`: the strip in the cylinder.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace GilmerMasbaum

/-- The strip of the levels from `-24` to `24`. -/
def pictureRegion : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-24 : ℝ) 24}

/-- The place over the interval of the parameter `t` of the strand `r` of a cable of `n`. -/
def strandPlace (n : ℕ) (r : Fin n) (t : ℝ) : ℝ := 3 + 3 / 2 * Skein.cableStrand n r t

/-- The straight bands over the strands of a cable of `n` at the levels `V`. -/
def strandBands (n : ℕ) (V : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ V ∧ ∃ r, ∃ t ∈ Icc (-1 : ℝ) 1, p.1 = strandPlace n r t}

/-- The middle lines of the strands of a cable of `n` at the levels `V`. -/
def strandLines (n : ℕ) (V : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ V ∧ ∃ r, p.1 = strandPlace n r 0}

/-- The framed points of a picture: the strands below, forwards, and above, backwards. -/
def pictureEnd (m n : ℕ) : Fin (m + n) → ℝ → ℝ × ℝ :=
  Fin.append (fun r t => (strandPlace m r t, -24)) fun r t => (strandPlace n r (-t), 24)

/-- The pieces `γ`, each followed by its successor, make closed curves of the plane, whose part in
the strip is the set `S`: it stays over the interval, consists near the edges of the lines of
cables of `m` and of `n` strands, and the curves cross the edges straight at constant speeds, one
piece at most once. -/
structure IsPictureTrack (m n : ℕ) (S : Set (ℝ × ℝ)) {ι : Type} (succ : Equiv.Perm ι)
    (γ : ι → ℝ → ℝ × ℝ) : Prop where
  /-- The pieces are smooth a little beyond their ends. -/
  smooth : ∀ q, ContDiffOn ℝ ∞ (γ q) (Ioo (-(1 / 3)) (4 / 3))
  /-- A piece runs on into its successor. -/
  next : ∀ q τ, |τ| < 1 / 3 → γ q (1 + τ) = γ (succ q) τ
  /-- The pieces are immersed. -/
  immersed : ∀ q, ∀ τ ∈ Ico (0 : ℝ) 1, deriv (γ q) τ ≠ 0
  /-- The curves are simple and disjoint. -/
  injective : ∀ q q', ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
    γ q σ = γ q' τ → q = q' ∧ σ = τ
  /-- The part in the strip is the set. -/
  inter_eq : (⋃ q, γ q '' Icc 0 1) ∩ pictureRegion = S
  /-- The set lies over the interval. -/
  over_interval : ∀ z ∈ S, |z.1 - 3| < 3 / 2
  /-- Near the lower edge the set consists of the lines of the strands. -/
  below : S ∩ {p | p.2 ≤ -21} = strandLines m (Icc (-24) (-21))
  /-- Near the upper edge the set consists of the lines of the strands. -/
  above : S ∩ {p | 21 ≤ p.2} = strandLines n (Icc 21 24)
  /-- A piece crosses the edges straight at a constant speed. -/
  crossing : ∀ q, ∀ τ ∈ Icc (0 : ℝ) 1, |(γ q τ).2| = 24 → τ ∈ Ioo (0 : ℝ) 1 ∧
    ∃ k : ℝ, k ≠ 0 ∧ ∀ᶠ τ' in 𝓝 τ, γ q τ' = γ q τ + (0, k * (τ' - τ))
  /-- A piece crosses the edges once at most. -/
  once : ∀ q, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
    |(γ q σ).2| = 24 → |(γ q τ).2| = 24 → σ = τ

/-- The bands `b`, `a` are a flat picture between the cables of `m` and of `n` strands whose
middle lines make the set `S`. -/
structure IsFlatPicture (m n : ℕ) (S : Set (ℝ × ℝ)) {N M : ℕ} (b : Fin N → ℝ × ℝ → ℝ × ℝ)
    (a : Fin M → ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The bands are a relative framed link of the strip with the strands as framed points. -/
  param : Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (pictureEnd m n) b a
  /-- The middle lines make the set. -/
  core_eq : {z | ∃ i s, b i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} = S
  /-- The bands lie over the interval. -/
  over_interval : ∀ z ∈ Skein.bandSet b ∪ Skein.arcSet a, |z.1 - 3| < 3 / 2
  /-- Near the lower edge the bands are those of the strands. -/
  below : (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | p.2 ≤ -23} = strandBands m (Icc (-24) (-23))
  /-- Near the upper edge the bands are those of the strands. -/
  above : (Skein.bandSet b ∪ Skein.arcSet a) ∩ {p | 23 ≤ p.2} = strandBands n (Icc 23 24)
  /-- Each end is run through at unit speed straight across the edge. -/
  ends : ∀ j e, ∃ σ δ : ℝ, |σ| = 1 ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    Skein.endGerm (a j) e (s, t) = Skein.endGerm (a j) e (0, t) + (0, σ * s)

/-- The levels of the strip run down from `1` to `0` and are those of the collars of the cylinder,
run through at the speed `κ`, near the edges. -/
structure IsPictureLevels (θ : ℝ → ℝ) (κ : ℝ) : Prop where
  /-- The change of levels is smooth. -/
  smooth : ContDiff ℝ ∞ θ
  /-- It goes down. -/
  deriv_neg : ∀ v ∈ Icc (-24 : ℝ) 24, deriv θ v < 0
  /-- The speed is positive. -/
  pos : 0 < κ
  /-- Near the edges it is the profile of the collars. -/
  edges : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) δ,
    θ (-24 + s) = 1 - BordismB.collarProfile (κ * s) ∧
      θ (24 - s) = BordismB.collarProfile (κ * s)

open BordismB in
/-- The strip round the banded point `i` in the cylinder over the surface. -/
def pictureChart {S : ExtendedSurface} (P : WRT.BandedPoints S) (θ : ℝ → ℝ) (i : Fin P.count)
    (p : ℝ × ℝ) : (cylinder S.surface).carrier :=
  (cylinderDiffeomorph S.surface).symm
    (projIcc 0 1 zero_le_one (θ p.2), P.interval i ((p.1 - 3) / (3 / 2)))

end GilmerMasbaum

end
