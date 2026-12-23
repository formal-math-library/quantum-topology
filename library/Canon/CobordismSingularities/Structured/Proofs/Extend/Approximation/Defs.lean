import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily

/-!
# Smooth approximations of the inverse of a wall

The radial coordinates of the deeper codimensions are squashed near zero, so that a function of
the squashed point of the stratum is constant along their bands.  An approximation of the inverse
of a wall is such a function on the free coordinates and these points, smooth and a product in the
bands, whose segment from the old inverse stays where the retraction onto the link is defined and
is immersive along the links.

## Main definitions

* `CobordismSingularities.Extend.squashPoint k i W y`: a point with the coordinates squashed.
* `CobordismSingularities.Extend.LinkRetraction X i x`: a banded retraction onto a link.
* `CobordismSingularities.Extend.IsWallApproxOn`: an approximation by maps of finitely many
  coordinates, the others kept.
* `CobordismSingularities.Extend.IsWallApprox X i R W p G`: the approximations.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- A radial coordinate squashed: zero up to half of `W`, its absolute value from `W` on. -/
def squashCoord (W a : ℝ) : ℝ := |a| * Real.smoothTransition (4 * (a / W) ^ 2 - 1)

/-- A point with the radial coordinates of the codimensions greater than `i + 1` squashed. -/
def squashPoint (k i : ℕ) (W : ℝ) (y : TotalInf n l) : TotalInf n l :=
  (fun c => if c < k - (i + 1) then squashCoord W (y.1 c) else y.1 c, y.2)

/-- The part of a sequence in the coordinates of a link of codimension `i + 1`. -/
def freePart (k i : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := linkEmb k i (linkProj k i x)

/-- A banded retraction of an open set of the free coordinates of `ℝ^N` onto the doubles of the
strata of the link at `x`, with product bands of width `c`, where the deeper points of one label
replace each other, compatible in those of width `c / 2`. -/
structure LinkRetraction (X : StructuredShape n k) (i : Fin k) (x : (X.bundle i.succ).Base) where
  /-- The link has this many coordinates. -/
  M : ℕ
  /-- The free coordinates that are used. -/
  N : ℕ
  /-- The width. -/
  c : ℝ
  /-- The domains. -/
  O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × (Fin 0 → ℝ))
  /-- The retractions. -/
  R : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × (Fin 0 → ℝ) → Fin N → ℝ
  pos : 0 < c
  room : IsLinkRoom X i x M N
  replace_mem : ∀ (m : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m.castSucc →
    ∀ e ∈ linkDouble X i x N j, |(linkBandCoords N i.isLt).radial m e| < c → ∀ b,
      (linkBandCoords N i.isLt).proj m e ∈ linkLabelDouble X i x N m.succ b →
        ∀ y ∈ linkLabelDouble X i x N m.succ b,
          (linkBandCoords N i.isLt).replace m e y ∈ linkDouble X i x N j
  isProduct : (linkBandCoords N i.isLt).IsProduct (Q := Fin 0 → ℝ) (fun _ _ => 1) c
    (fun j => {q | q.1 ∈ linkDouble X i x N j}) fun j => {q | q.1 ∈ linkDouble X i x N j}
  isBandedRetraction : (linkBandCoords N i.isLt).IsBandedRetraction (Q := Fin 0 → ℝ)
    (fun _ _ => 1) c (c / 2) (fun j => {q | q.1 ∈ linkDouble X i x N j}) O R

variable (X : SingularityShape n k) (i : Fin k)
  (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)

/-- The first `N` coordinates of a sequence. -/
def restrictSeq (N : ℕ) (a : ℕ → ℝ) : Fin N → ℝ := fun c => a c

/-- The first `N` coordinates of a point with its times and parameter. -/
def restrictPoint (N : ℕ) (b : TotalInf n l) : Ambient N n l :=
  (restrictSeq N b.1, b.2.1, b.2.2.1)

/-- The function that the map `F` of the first `N` coordinates gives: it keeps the others. -/
def extendMap (N : ℕ) (F : (Fin N → ℝ) × Ambient N n l → Fin N → ℝ) (a : ℕ → ℝ)
    (b : TotalInf n l) : ℕ → ℝ := fun c =>
  if h : c < N then F (restrictSeq N a, restrictPoint N b) ⟨c, h⟩ else a c

/-- The functions `G` of the free coordinates and the squashed points of the stratum of
codimension `i + 1` approximate the inverse of the wall `β`, and on the open sets `O` are given by
the maps `F` of the first `N` coordinates: these are smooth and products in the bands of width
`W / 2`; and on the whole segment from the old link vector at a source to the value the retraction
is defined, keeps the radial coordinates positive outside the narrower bands and does not kill the
vectors of the link. -/
structure IsWallApproxOn (W : ℝ) (p : X.toStructured.Tuple m K l) (β : Fin m)
    (G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ) (N : ℕ)
    (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l))
    (F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ) : Prop where
  le : k ≤ N
  isOpen : ∀ j, IsOpen (O j)
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (F j) (O j)
  eq : ∀ j (a : ℕ → ℝ) (b : TotalInf n l), (restrictSeq N a, restrictPoint N b) ∈ O j →
    G j a b = extendMap N (F j) a b
  band : ∀ (m' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m'.castSucc → ∀ q ∈ O j,
    |(linkBandCoords N i.isLt).radial m' q.1| < W / 2 →
      ((linkBandCoords N i.isLt).proj m' q.1, q.2) ∈ O m'.succ ∧
        F j q = (linkBandCoords N i.isLt).replace m' q.1
          (F m'.succ ((linkBandCoords N i.isLt).proj m' q.1, q.2))
  support : ∀ (m' : Fin (i : ℕ)), ∀ q ∈ O m'.succ, (linkBandCoords N i.isLt).proj m' q.1 = q.1 →
    (linkBandCoords N i.isLt).proj m' (F m'.succ q) = F m'.succ q
  source : ∀ j, ∀ q ∈ wallSource p i j β, ∃ (y y' : Fin N → ℝ) (x : Total N n l) (v : Fin N → ℝ),
    extendZero N y = freePart k i (wallFun p i j β q).1 ∧
    extendZero N v = freePart k i (wallFun p i j β q).2 ∧
    extendZero N y' = linkEmb k i q.2.1 ∧
    squashPoint k i W q.1.1 = x.toInf ∧ (y, x.toAmbient) ∈ O j ∧
    ∀ x₀, (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ zS.2.proj = x₀) → ∀ τ ∈ Icc (0 : ℝ) 1,
      let e : (Fin (R x₀).N → ℝ) × (Fin 0 → ℝ) := (fun c => extendZero N
        ((1 - τ) • y' + τ • F j (y, x.toAmbient)) c, 0)
      e ∈ (R x₀).O j ∧
      (∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
        W / 4 ≤ (linkBandCoords N i.isLt).radial m' y →
          0 < (linkBandCoords (R x₀).N i.isLt).radial m' ((R x₀).R j e)) ∧
      (q.1.2 = 0 → q.2.2 ≠ 0 →
        fderiv ℝ (fun e' => (R x₀).R j (e', 0)) e.1
          (fun c => (1 - τ) * linkEmb k i q.2.2 c +
            τ * extendZero N (fderiv ℝ (F j) (y, x.toAmbient) (v, 0)) c) ≠ 0)

/-- The functions `G` approximate the inverses of the walls of codimension `i + 1`. -/
def IsWallApprox (W : ℝ) (p : X.toStructured.Tuple m K l)
    (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ) : Prop :=
  ∀ β, ∃ N O F, IsWallApproxOn X i R W p β (fun j => G j β) N O F

end CobordismSingularities.Extend
