import Canon.Bordism.Higher.Framed

/-!
# Products with links along the collar

Near a stratum of codimension `c + 1` a manifold with singularities is the product of a framed
bordism with free boundary, of dimension `m + 1`, with a link: a point is the sum of a point of
the bordism and a point of the link placed in disjoint coordinates of `ℝ^∞`, the times are those
of the bordism, and a vector of the bordism enters the frame of the link through the time
directions from `c` on, the last coordinate of the bordism, the radial one, in direction `c` and
the others after it.

## Main definitions

* `CobordismSingularities.Collar.push`: sequences placed in selected coordinates.
* `CobordismSingularities.Collar.slots`: the times that the frame of the bordism fills.
* `CobordismSingularities.Collar.linkProduct`: the product of graphs.
* `CobordismSingularities.Collar.orthantBundle M h`, `IsSymmetric M h`, `IsFramedPart σ h G`: the
  vertical vectors over the orthant of the first `h` coordinates, symmetry in them, and graphs of
  framings of this part of a double.
* `CobordismSingularities.Collar.LinkPiece`: a closed double with a framed orthant to be a factor,
  and the graph `LinkPiece.graph` of the link that it gives.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

/-- The sequence `v` placed in the coordinates selected by `ι`, zero elsewhere. -/
def push (ι : ℕ → ℕ) (v : ℕ → ℝ) : ℕ → ℝ := Function.extend ι v 0

/-- The vector of times that carries a vector `u` of the frame of the bordism: the last
coordinate in direction `c`, the coordinate `q < m` in direction `c + 1 + q`. -/
def slots {d m : ℕ} (c : ℕ) (u : EuclideanSpace ℝ (Fin (m + 1))) : Fin d → ℝ := fun i =>
  if (i : ℕ) = c then u (Fin.last m)
  else if h : c < (i : ℕ) ∧ (i : ℕ) - (c + 1) < m then u (Fin.castSucc ⟨(i : ℕ) - (c + 1), h.2⟩)
  else 0

variable {d m l : ℕ} {Z X F : Type} {E : X → Type}

/-- The product of the graph of a framed bordism and the graph of a link: points and vectors are
added in the coordinates selected by `ι` and `L`, times and parameters are those of the bordism,
and the value is that of the link on its vector with the times given by the frame of the
bordism. -/
def linkProduct (ι L : ℕ → ℕ) (c : ℕ)
    (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l))
    (GE : Set (GraphInf F E d 0)) : Set (GraphInf F E d l) :=
  {z | ∃ zW ∈ GW, ∃ zE ∈ GE,
    z.1.1 = (push ι zW.1.1.1 + push L zE.1.1.1, zW.1.1.2) ∧
    z.1.2 = (push ι zW.1.2.1 + push L zE.1.2.1, zW.1.2.2) ∧
    zE.1.2.2 = slots c zW.2.snd ∧ z.2 = zE.2}

/-- The vertical vectors of a family at its points where the first `h` coordinates of `ℝ^r` are
not negative. -/
def orthantBundle {r : ℕ} (M : Set (Total r d l)) (h : ℕ) :
    Set (Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) :=
  {q | q ∈ verticalBundle M ∧ ∀ p : Fin r, (p : ℕ) < h → 0 ≤ q.1.1 p}

/-- The family is symmetric in each of the first `h` coordinates of `ℝ^r`. -/
def IsSymmetric {r : ℕ} (M : Set (Total r d l)) (h : ℕ) : Prop :=
  ∀ x ∈ M, ∀ p : Fin r, (p : ℕ) < h → (Function.update x.1 p (-(x.1 p)), x.2) ∈ M

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- `G` is the graph of a framing of the part of the family `σ` over the orthant of the first `h`
coordinates: a continuous map on its vertical vectors there, at every point a linear isomorphism
onto one fibre of `E`. -/
def IsFramedPart {r N : ℕ} {K : Fin d → ℕ} (σ : PBordSimplex r N d K l) (h : ℕ)
    (G : Set (GraphInf F E d l)) : Prop :=
  ∃ Φ : orthantBundle σ.M h → TotalSpace F E, Continuous Φ ∧
    (∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < h → 0 ≤ x.1 p) →
      ∃ (a : X) (f : verticalSpace σ.M x ≃ₗ[ℝ] E a),
        ∀ q : orthantBundle σ.M h, ∀ hq : q.1.1 = x, Φ q = ⟨a, f ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
    G = Set.range fun q : orthantBundle σ.M h =>
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), Φ q)

/-- A closed double that can be a factor of a product with framed bordisms of dimension `m + 1`: a
compact manifold `P` of dimension `e` in `ℝ^r`, read as a bordism without directions, symmetric in
the first `h` coordinates, with labels in `X` over the orthant and a continuous linear
identification of each tangent space there, plus `ℝ^(m+1)`, with the fibre of `E` at the label. -/
structure LinkPiece (F : Type) {X : Type} (E : X → Type) [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (r h e m : ℕ) where
  /-- The manifold. -/
  toPBord : PBordSimplex r e 0 ![] 0
  isCompact : IsCompact toPBord.M
  isSymmetric : IsSymmetric toPBord.M h
  /-- The labels and the frame. -/
  total : orthantBundle toPBord.M h → EuclideanSpace ℝ (Fin (m + 1)) → TotalSpace F E
  continuous_total : Continuous fun q : orthantBundle toPBord.M h ×
      EuclideanSpace ℝ (Fin (m + 1)) =>
    total q.1 q.2
  exists_equiv : ∀ x ∈ toPBord.M, (∀ p : Fin r, (p : ℕ) < h → 0 ≤ x.1 p) →
    ∃ (a : X) (f : (verticalSpace toPBord.M x × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗ[ℝ] E a),
      ∀ q : orthantBundle toPBord.M h, ∀ hq : q.1.1 = x, ∀ u,
        total q u = ⟨a, f (⟨q.1.2, hq ▸ q.2.1.2⟩, u)⟩

/-- The graph of the link given by a closed double with a framed orthant: the cylinder of this
part in the time directions from `c` on, at every time, the times of a vector being given by a
vector of `ℝ^(m+1)`. -/
def LinkPiece.graph {r h e : ℕ} (P : LinkPiece F E r h e m) (c : ℕ) : Set (GraphInf F E d 0) :=
  {z | ∃ (q : orthantBundle P.toPBord.M h) (u : EuclideanSpace ℝ (Fin (m + 1))),
    z.1.1.1 = extendZero r q.1.1.1 ∧ z.1.2.1 = extendZero r q.1.2.1 ∧ z.1.2.2 = slots c u ∧
      z.2 = P.total q u}

end CobordismSingularities.Collar
