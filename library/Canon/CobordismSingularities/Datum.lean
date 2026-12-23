import Canon.Bordism.Higher.ColouredBoundary
import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.CobordismSingularities.Shape

/-!
# Framed singularity data

A framed singularity datum of length `k` in dimension `n` consists of sets of labels in the
codimensions `0, …, k` and, for every label of a positive codimension `i`, a compact manifold of
dimension `i - 1` without boundary with singularities of the datum of length `i - 1`, the link,
framed in rank `n` after the radial direction and `n - i` further directions are added.

In the model a link of codimension `i + 1` is a cell of multi-index `(1^i, 0, …, 0)` of the
bordisms of the shorter datum with trivial boundary in the looped directions: it sits at the
height `1/2` of the first `i` directions and is a cylinder in the others, the first of which
is the radial one.

## Main definitions

* `CobordismSingularities.SingularityShape.IsLink i x`: the link at `x` is one.
* `CobordismSingularities.SingularityDatum n k`: framed singularity data of length `k`.
* `CobordismSingularities.SingularityDatum.bord X`: the bordisms of `X`-manifolds.
* `CobordismSingularities.SingularityDatum.inclusion X`: those with empty top stratum.
* `CobordismSingularities.SingularityDatum.baseInclusion X x`: the framed bordisms.
* `CobordismSingularities.SingularityDatum.linkObject X x`: the link as a closed morphism.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

/-- A **framed singularity datum** of length `k ≤ n` in dimension `n`, the variation of singularity
data in which points replace the spaces of Definition 4.3.2: sets of labels in the
codimensions `0, …, k`, and for every label of a codimension `i + 1` a link, a compact manifold
of dimension `i` without boundary with singularities of the datum of length `i`, with a framing of
its tangent bundle plus the radial direction plus `n - i - 1` directions (`IsLink`).  A datum of
length `0` has labels alone, and one of length `k + 1` restricts to one of length `k` (`below`)
by leaving out its last labels and their links.  The data with any spaces `X_i` and bundles `ζ_i`
are `StructuredSingularityDatum`.  `SingularityDatum.toStructured` makes a datum here into one
there with discrete spaces and trivial bundles.  In length at most one these are all such data;
in greater length they are those whose walls inside the links are products in complementary
coordinates.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the framed setting, Example 4.3.22's variation: each space X_j discrete, a set of labels, each ζ_j trivial of rank n − j (`toStructured` into the general data); links in ℝ^∞ at looped times 1/2, cylinders in the others; direction i radial (away from the vertex) in codimension i+1, then frame. -/
structure SingularityDatum (n k : ℕ) where
  /-- The length is at most the dimension. -/
  length_le : k ≤ n
  /-- The set of labels of each codimension. -/
  Label : Fin (k + 1) → Type
  /-- The strata of the link at each label of positive codimension. -/
  link (i : Fin k) (x : Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    Set (StratumGraph n j (Label (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)
  /-- Every link is a closed manifold of the shorter datum, framed as its codimension asks. -/
  isLink : ∀ i x, SingularityShape.IsLink ⟨Label, link⟩ i x

namespace SingularityDatum

variable {n k : ℕ}

/-- The labels and links of a datum. -/
abbrev toShape (X : SingularityDatum n k) : SingularityShape n k := ⟨X.Label, X.link⟩

/-- The links of the shape of a datum are links. -/
theorem toShape_isLink (X : SingularityDatum n k) (i : Fin k) (x : X.toShape.Label i.succ) :
    X.toShape.IsLink i x :=
  X.isLink i x

/-- The bordisms of compact `X`-manifolds, for a framed singularity datum `X`, as a `Γ`-object
of `n`-uple simplicial spaces, whose maps of pointed sets act by disjoint unions.  A simplex of
level `K` at `⟨m⟩` is a smooth family of `m` disjoint `X`-manifolds embedded in `ℝ^∞ × ℝ^n` with
the open cone neighbourhoods removed, cut along the intervals transversally to all strata: for
every stratum a
framed manifold with corners, which near each of its corners is exactly the product of the deeper
stratum with the link and a radial half-line, at constant times.  Every stratum is kept, so an
empty link still gives new bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.99
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: the model of Calaque–Scheimbauer, not completed; in length k the radial coordinate of codimension i is the coordinate k − i of ℝ^∞, ≥ 0 and 0 at the removed vertex; stratum, link and radial direction use complementary coordinates; collar germ given by the embedding. -/
def bord (X : SingularityDatum n k) :
    SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  X.toShape.bord

/-- The datum of length `k` that a datum of length `k + 1` extends.

See more: lurie-classification-tft-cobordism-hypothesis p.98 -/
def below (X : SingularityDatum n (k + 1)) : SingularityDatum n k where
  length_le := (Nat.le_succ k).trans X.length_le
  Label j := X.Label (j.castLE (Nat.le_succ (k + 1)))
  link i x := X.link (i.castLE (Nat.le_succ k)) x
  isLink i x := X.isLink (i.castLE (Nat.le_succ k)) x

/-- A bordism of the shorter datum as one of `X`: every stratum is moved off the new hyperplane,
to radial coordinate `1`, and the new stratum is empty. -/
def toLonger (X : SingularityDatum n (k + 1)) {m l : ℕ} {K : Fin n → ℕ}
    (p : X.below.toShape.Tuple m K l) : X.toShape.Tuple m K l :=
  ⟨(p.1.1, X.toShape.shiftGraphs p.1.2), X.toShape.isTuple_shiftGraphs X.length_le X.toShape_isLink p⟩

/-- The inclusion of shorter data commutes with the spatial structure maps. -/
theorem toLonger_spatial (X : SingularityDatum n (k + 1)) {m l l' : ℕ} {K : Fin n → ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) (p : X.below.toShape.Tuple m K l) :
    X.toLonger (SingularityShape.Tuple.spatial f p) =
      SingularityShape.Tuple.spatial f (X.toLonger p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  show X.toShape.shiftGraphs (fun j β => GraphInf.map f ⁻¹' p.1.2 j β) j β =
    GraphInf.map f ⁻¹' X.toShape.shiftGraphs p.1.2 j β
  induction j using Fin.lastCases with
  | last => simp [SingularityShape.shiftGraphs]
  | cast j =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    exact (GraphInf.preimage_map_shift 1 f _).symm

/-- The inclusion of shorter data commutes with the simplicial structure maps. -/
theorem toLonger_reindex (X : SingularityDatum n (k + 1)) {m l : ℕ} {K K' : Fin n → ℕ}
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.below.toShape.Tuple m K l) :
    X.toLonger (SingularityShape.Tuple.reindex g p) =
      SingularityShape.Tuple.reindex g (X.toLonger p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  show X.toShape.shiftGraphs
      (fun j β => p.1.2 j β ∩ {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}) j β =
    X.toShape.shiftGraphs p.1.2 j β ∩
      {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}
  induction j using Fin.lastCases with
  | last => simp [SingularityShape.shiftGraphs]
  | cast j =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    exact Set.image_inter_preimage (GraphInf.shift 1) _
      {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}

/-- The inclusion of shorter data commutes with the action of pointed maps. -/
theorem toLonger_gamma (X : SingularityDatum n (k + 1)) {m m' l : ℕ} {K : Fin n → ℕ}
    (f : Fin (m + 1) → Fin (m' + 1)) (p : X.below.toShape.Tuple m K l) :
    X.toLonger (SingularityShape.Tuple.gamma f p) =
      SingularityShape.Tuple.gamma f (X.toLonger p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun b => ?_))
  show X.toShape.shiftGraphs
      (fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.1.2 j β) j b =
    ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), X.toShape.shiftGraphs p.1.2 j β
  induction j using Fin.lastCases with
  | last => simp [SingularityShape.shiftGraphs]
  | cast j =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    exact Set.image_iUnion₂ _ _

/-- The inclusion of the bordisms of the shorter datum as those in which the stratum of the
greatest codimension is empty: every stratum is moved off the new hyperplane by the shift that
puts `1` in front, as framed bordisms are included among those with free boundary.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the manifolds with empty M_(k+1), at radial coordinate 1, as `HigherBord.PBordStrBdryGamma.inclusion` moves bordisms off the wall. -/
def inclusion (X : SingularityDatum n (k + 1)) : X.below.bord ⟶ X.bord where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom X.toLonger
          naturality := fun L L' f => by
            ext p : 3
            exact X.toLonger_spatial _ p }
      naturality := fun K K' g => by
        ext L p : 4
        exact X.toLonger_reindex (fun d => (g.unop d).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact X.toLonger_gamma _ p

/-- A triple of a framed bordism with the label `x`. -/
def labelGraph (X : SingularityDatum n 0) (x : X.Label 0) {l : ℕ}
    (z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) : X.toShape.Graph 0 l :=
  (z.1, ⟨WithTopology.toTopology ⊥ x, z.2.snd⟩)

/-- A tuple of framed bordisms as a tuple of bordisms of a datum of length `0`, every point
having the label `x`. -/
def ofFramedTuple (X : SingularityDatum n 0) (x : X.Label 0) {m l : ℕ} {K : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m K l) :
    X.toShape.Tuple m K l :=
  ⟨(p.1.1, Fin.cases (fun β => X.labelGraph x '' p.1.2 β) fun j => j.elim0),
    X.toShape.isTuple_label x p⟩

/-- The framed bordisms as the bordisms of a datum of length `0` with the label `x`. -/
def ofFramed (X : SingularityDatum n 0) (x : X.Label 0) : PBordFrGamma n n ⟶ X.bord where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (X.ofFramedTuple x)
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
            obtain rfl : j = 0 := Fin.fin_one_eq_zero j
            show X.labelGraph x '' (GraphInf.map f.unop.toOrderHom ⁻¹' p.1.2 β) =
              GraphInf.map f.unop.toOrderHom ⁻¹' (X.labelGraph x '' p.1.2 β)
            ext z
            constructor
            · rintro ⟨w, hw, rfl⟩
              exact ⟨_, hw, rfl⟩
            · rintro ⟨w, hw, hwz⟩
              refine ⟨((z.1.1, z.1.2), w.2), ?_, ?_⟩
              · show GraphInf.map f.unop.toOrderHom ((z.1.1, z.1.2), w.2) ∈ p.1.2 β
                have e : GraphInf.map f.unop.toOrderHom ((z.1.1, z.1.2), w.2) = w :=
                  Prod.ext (congrArg Prod.fst hwz).symm rfl
                exact e.symm ▸ hw
              · refine Prod.ext rfl ?_
                exact (congrArg Prod.snd hwz :) }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact Set.image_inter_preimage (X.labelGraph x) _
          {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g.unop d).toOrderHom} }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun b => ?_))
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact Set.image_iUnion₂ _ _

/-- The inclusion at a label `x` of the framed bordisms in those of a datum, as those without
singular points whose regular stratum has everywhere the label `x`.  There is one for each label,
and bordisms without singular points whose points have several labels are in the image of none.

See more: lurie-classification-tft-cobordism-hypothesis p.99
Convention: the label x is a parameter, no choice: the map at the point x of X_0 of framed manifolds to X-manifolds, as j− and j+ of Example 4.3.23 are those at the two sides; every positive codimension is empty and the radial coordinates are 1, by the inclusions of the shorter data. -/
noncomputable def baseInclusion : ∀ {k : ℕ} (X : SingularityDatum n k), X.Label 0 → (PBordFrGamma n n ⟶ X.bord)
  | 0, X, x => X.ofFramed x
  | _ + 1, X, x => X.below.baseInclusion x ≫ X.inclusion

/-- The link at a label moved in the body coordinates as its cone moves it, with the intervals
of a link, is a bordism of the shorter datum. -/
theorem isTuple_linkObject (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1))) :
    X.below.toShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1) (linkIntervals n k)
      (fun j _ => linkGraph k k '' X.link (Fin.last k) x j) :=
  (SingularityShape.IsLink.isTuple X.toShape X.length_le X.toShape_isLink (Fin.last k) x).move

/-- The link `E_x` at a label of the greatest codimension, read through the standard frame, as a
closed `k`-morphism of the bordisms of the shorter datum: the cell of multi-index `(1^k, 0, …, 0)`
given by the link, its body coordinates moved as the cone on it has them.  An equivariant family on
the frames `x × O(n - k)` over a label is fixed by its member at the standard frame, which is
this one; the family itself is `StructuredSingularityDatum.linkObject`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: framed: the frame at x is the given trivialisation, so a label gives the object, others by equivariance; no looped category is formed: objects are cells with empty looped faces, as in loopObjects, here by the link's law; direction k radial from 3/4 to 1; cone ends at this cell's shift. -/
noncomputable def linkObject (X : SingularityDatum n (k + 1))
    (x : X.Label (Fin.last (k + 1))) :
    ((X.below.bord.obj (1 : ℕ)).obj (op (morphismIndex n k))) _⦋0⦌ :=
  ⟨(linkIntervals n k, fun j _ => linkGraph k k '' X.toShape.link (Fin.last k) x j),
    X.isTuple_linkObject x⟩

end SingularityDatum

end CobordismSingularities
