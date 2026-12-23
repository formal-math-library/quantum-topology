import Canon.Bordism.Higher.Framed
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.MoveBody

/-!
# Links and data with one kind of singularity

A link of codimension `i + 1` for framed bordisms of dimension `n` is a closed manifold `Y` of
dimension `i` with a trivialisation of `TY ⊕ ℝ ⊕ ℝ^(n-i-1)`: in the model, a framed bordism at
the height `1/2` of the first `i` directions which is a cylinder in the others.  It gives the
singularity datum of length `i + 1` with one label for the framed manifold, one for the stratum
of codimension `i + 1`, and none in between.

## Main definitions

* `CobordismSingularities.Link n i`: links of codimension `i + 1`.
* `CobordismSingularities.Link.datum Y`: the datum with the one kind of singularity `Y`.
* `CobordismSingularities.Link.object Y`: `Y` as a closed `i`-morphism of framed bordisms.
* `CobordismSingularities.Link.frInclusion Y`: the framed bordisms as those without singularity.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n k : ℕ}

/-- A link of codimension `i + 1` in dimension `n`, `i < n`: a closed manifold `Y` of dimension `i`
with an `n`-framing, a trivialisation of `TY ⊕ ℝ ⊕ ℝ^(n-i-1)`.  It is given by a framed bordism
`cell` of multi-index `(1^i, 0, …, 0)` with the intervals `linkIntervals n i` whose points lie at
the height `1/2` of the first `i` directions, their tangent vectors being `0` there, and which is
invariant under translations in the other directions: `Y` is its fibre over a time, the summand
`ℝ` is the direction `i` and `ℝ^(n-i-1)` are the directions after it.

This is the fibre of a framed singularity datum with one kind of singularity, not the datum: that
is `Link.datum Y`, and a link is determined by it.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: i = k − 1; the framed setting (X_0 a point, Remark 4.3.15): of Definition 4.3.2 (b) the fibre E_x alone (the quadruple is Link.datum), as Example 4.3.10's closed (k−1)-manifold Y, TY ⊕ ℝ ⊕ ℝ^(n−k) trivialised; in ℝ^∞ times a box, direction i radial, away from the vertex, later ones the stratum's. -/
structure Link (n : ℕ) (i : Fin n) where
  /-- The cylinder on the manifold, as a framed bordism. -/
  cell : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌
  /-- The intervals are those of links. -/
  intervals_eq : cell.1.1 = linkIntervals n i.val
  /-- The manifold is closed: it stays at the height `1/2` of the first `i` directions. -/
  closed : ∀ z ∈ cell.1.2 (0 : Fin 1), ∀ d : Fin n, d.val < i.val →
    z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0
  /-- The bordism is a cylinder in the other directions, with its framing. -/
  cylinder : ∀ z ∈ cell.1.2 (0 : Fin 1), ∀ t : Fin n → ℝ,
    (∀ d : Fin n, d.val < i.val → t d = z.1.1.2.1 d) →
    ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n i.val) →
    ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
      GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈ cell.1.2 (0 : Fin 1)

/-- The sequence with `c` in the first `k` places, followed by `v`. -/
def prefixInf (k : ℕ) (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun p => if p < k then c else v (p - k)

/-- With no places in front, nothing changes. -/
theorem prefixInf_zero (c : ℝ) (v : ℕ → ℝ) : prefixInf 0 c v = v := rfl

/-- One more place in front is a shift. -/
theorem shiftInf_prefixInf (k : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    shiftInf c (prefixInf k c v) = prefixInf (k + 1) c v := by
  funext p
  cases p with
  | zero => rfl
  | succ p => simp [shiftInf, prefixInf]

/-- The move of a link's coordinates keeps the first `k` and moves the body. -/
theorem linkEmb_prefixInf (k : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    linkEmb k k (prefixInf k c v) = prefixInf k c (bodyEmb k v) := by
  funext p
  by_cases hp : p < k
  · conv_lhs => rw [← linkCoord_self_of_lt hp, linkEmb_apply_linkCoord le_rfl]
    simp [prefixInf, hp]
  · simp only [prefixInf, if_neg hp]
    by_cases hq : ∃ q, linkBody k q = p - k
    · obtain ⟨q, hq⟩ := hq
      rw [← hq, bodyEmb, (linkBody_injective k).extend_apply,
        show p = linkCoord k k (k + q) by
          rw [linkCoord_of_le (Nat.le_add_right k q), Nat.add_sub_cancel_left, hq]; omega,
        linkEmb_apply_linkCoord le_rfl]
      simp [prefixInf]
    · rw [bodyEmb, Function.extend_apply' _ _ _ hq, linkEmb_eq_zero]
      · rfl
      · intro q h
        by_cases hqk : q < k
        · exact hp (by rwa [← h, linkCoord_self_of_lt hqk])
        · exact hq ⟨q - k, by rw [← h, linkCoord_of_le (Nat.le_of_not_lt hqk)]; omega⟩

/-- The triple of a framed bordism in the regular stratum of a datum with no singular points: `1`
in the radial coordinates and the label `x`. -/
def SingularityDatum.baseGraph (X : SingularityDatum n k) (x : X.Label 0)
    (z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) : X.toShape.Graph 0 0 :=
  (((prefixInf k 1 z.1.1.1, z.1.1.2), (prefixInf k 0 z.1.2.1, z.1.2.2)),
    ⟨WithTopology.toTopology ⊥ x, z.2.snd⟩)

/-- The strata of a framed bordism as a bordism of a datum. -/
theorem SingularityDatum.baseInclusion_graphs :
    ∀ {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0) (K : (Fin n → SimplexCategory)ᵒᵖ)
      (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌),
      (((X.baseInclusion x).app (1 : ℕ)).app K).app (op ⦋0⦌) p |>.1.1 = p.1.1 ∧
        ((((X.baseInclusion x).app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 0 =
          (fun β => X.baseGraph x '' p.1.2 β) ∧
        ∀ (j : Fin k) (β : Fin 1),
          ((((X.baseInclusion x).app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 j.succ β = ∅
  | 0, X, x, K, p => ⟨rfl, funext fun β => Set.image_congr fun z _ =>
      Prod.ext (Prod.ext (Prod.ext (prefixInf_zero 1 z.1.1.1).symm rfl)
        (Prod.ext (prefixInf_zero 0 z.1.2.1).symm rfl)) rfl, fun j => j.elim0⟩
  | k + 1, X, x, K, p => by
    obtain ⟨h1, h2, h3⟩ := baseInclusion_graphs X.below x K p
    have hcast : ∀ (j : Fin (k + 1)) (β : Fin 1),
        ((((X.baseInclusion x).app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 j.castSucc β =
          GraphInf.shift 1 ''
            ((((X.below.baseInclusion x).app (1 : ℕ)).app K).app (op ⦋0⦌) p).1.2 j β :=
      fun j β => congrFun (Fin.lastCases_castSucc (motive := fun j : Fin (k + 2) =>
        Fin 1 → Set (X.toShape.Graph j 0)) j) β
    refine ⟨h1, funext fun β => ?_, fun j β => ?_⟩
    · refine (hcast 0 β).trans ?_
      rw [h2]
      refine (Set.image_image _ _ _).trans (Set.image_congr fun z _ => ?_)
      exact Prod.ext (Prod.ext (Prod.ext (shiftInf_prefixInf k 1 _) rfl)
        (Prod.ext (shiftInf_prefixInf k 0 _) rfl)) rfl
    · induction j using Fin.lastCases with
      | last => exact congrFun (Fin.lastCases_last (motive := fun j : Fin (k + 2) =>
          Fin 1 → Set (X.toShape.Graph j 0))) β
      | cast j =>
        refine (hcast j.succ β).trans ?_
        rw [h3]
        exact Set.image_empty _

namespace Link

variable {i : Fin n}

/-- The labels in codimension `j` of the data with one kind of singularity in codimension `i + 1`:
one in the codimensions `0` and `i + 1`, none in the others. -/
def Label (i j : ℕ) : Type := PLift (j = 0 ∨ j = i + 1)

/-- The label of a codimension that has one. -/
def Label.ofEq {i j : ℕ} (h : j = 0 ∨ j = i + 1) : Label i j := ⟨h⟩

/-- The label of the framed manifold. -/
def regularLabel (i : ℕ) : Label i 0 := Label.ofEq (Or.inl rfl)

/-- In the codimensions between `0` and `i + 1` there is no label. -/
theorem label_elim {i j : ℕ} (h : j < i) (x : Label i (j + 1)) : False :=
  x.down.elim (Nat.succ_ne_zero j) fun e => h.ne (Nat.succ_injective e)

/-- The datum of length `i` of which the links of codimension `i + 1` are manifolds: one label in
codimension `0` and none above. -/
def baseDatum (i : Fin n) : SingularityDatum n i.val where
  length_le := i.isLt.le
  Label j := Label i.val j
  link d x := (label_elim d.isLt x).elim
  isLink d x := (label_elim d.isLt x).elim

/-- The link as a bordism of the datum without singularities. -/
noncomputable def regularCell (Y : Link n i) :
    (((baseDatum i).bord.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌ :=
  ((((baseDatum i).baseInclusion (regularLabel i.val)).app (1 : ℕ)).app _).app (op ⦋0⦌) Y.cell

/-- A codimension with a label above `0` is `i + 1`. -/
theorem eq_of_label {i : Fin n} {d : Fin (i.val + 1)} (x : Label i.val d.succ) :
    d.val + 1 = i.val + 1 := by
  rcases x.down with h | h
  · exact absurd h (Nat.succ_ne_zero _)
  · exact h

/-- The strata of the link at the label of codimension `i + 1`. -/
noncomputable def linkStrata (Y : Link n i) (d : Fin (i.val + 1)) (x : Label i.val d.succ) (j : Fin (d.val + 1)) :
    Set (StratumGraph n j (Label i.val j) 0) :=
  Y.regularCell.1.2 (j.cast (eq_of_label x)) (0 : Fin 1)

/-- The strata of a link are those of a link of the datum. -/
theorem isLink_linkStrata (Y : Link n i) (d : Fin (i.val + 1)) (x : Label i.val d.succ) :
    SingularityShape.IsLink (⟨fun j => Label i.val j, Y.linkStrata⟩ :
      SingularityShape n (i.val + 1)) d x := by
  obtain rfl : d = Fin.last i.val := Fin.ext (Nat.succ_injective (eq_of_label x))
  obtain ⟨h1, h2, h3⟩ := (baseDatum i).baseInclusion_graphs (regularLabel i.val) _ Y.cell
  refine ⟨?_, fun j z hz => ?_⟩
  · have hI : Y.regularCell.1.1 = linkIntervals n i.val := h1.trans Y.intervals_eq
    have hG : (fun j (_ : Fin 1) => Y.linkStrata (Fin.last i.val) x j) = Y.regularCell.1.2 := by
      funext j β
      rw [Fin.fin_one_eq_zero β]
      rfl
    have hempty : (baseDatum i).link = fun (d : Fin i.val) x j =>
        Y.linkStrata (d.castLE (Nat.le_succ _)) x j :=
      funext fun d => funext fun x => (label_elim d.isLt x).elim
    have hY : SingularityShape.IsTuple (⟨fun j => Label i.val j, fun d x j =>
        Y.linkStrata (d.castLE (Nat.le_succ _)) x j⟩ : SingularityShape n i.val)
        Y.regularCell.1.1 Y.regularCell.1.2 :=
      Eq.mp (congrArg (fun L => SingularityShape.IsTuple
        (⟨fun j => Label i.val j, L⟩ : SingularityShape n i.val)
          Y.regularCell.1.1 Y.regularCell.1.2) hempty) Y.regularCell.2
    rw [hI, ← hG] at hY
    exact hY.strata_cones
  · have hz' : z ∈ Y.regularCell.1.2 j (0 : Fin 1) := hz
    induction j using Fin.cases with
    | succ j => exact absurd hz' (by rw [show Y.regularCell.1.2 j.succ 0 = ∅ from h3 j 0]; exact Set.notMem_empty _)
    | zero =>
      rw [show Y.regularCell.1.2 0 0 = _ from congrFun h2 0] at hz'
      obtain ⟨w, hw, rfl⟩ := hz'
      refine ⟨fun d hd => Y.closed w hw d hd, fun t ht hbox => ?_⟩
      show _ ∈ Y.regularCell.1.2 0 0
      rw [show Y.regularCell.1.2 0 0 = _ from congrFun h2 0]
      exact ⟨_, Y.cylinder w hw t ht hbox, rfl⟩

/-- The singularity datum of one kind of singularity, with link `Y`, of codimension `i + 1`: one
label for the framed manifold, one, with link `Y`, in codimension `i + 1`, and none in between.
Its regular stratum is framed: as a structured datum (`SingularityDatum.toStructured`) its space
of codimension `0` is a point with the bundle `ℝ^n`, where unoriented manifolds would have
`BO(n)`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the framed setting, the variation ending Example 4.3.22: BO(n) replaced by a point, so X_0-structures are n-framings (Remark 4.3.15); X_k a point, ζ_k = ℝ^(n−k), E_k = Y → ∗, X_j empty between; the length is k = i + 1. -/
noncomputable def datum (Y : Link n i) : SingularityDatum n (i.val + 1) where
  length_le := i.isLt
  Label j := Label i.val j
  link := Y.linkStrata
  isLink := Y.isLink_linkStrata

/-- The label of the singular stratum. -/
def singularLabel (Y : Link n i) : Y.datum.Label (Fin.last (i.val + 1)) :=
  Label.ofEq (Or.inr rfl)

/-- The manifold `Y` as a closed `i`-morphism of the framed bordisms: its cylinder, with the body
coordinates moved as the cone on it has them.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: no looped category is formed: its objects are, as in loopObjects, the cells whose faces in the i looped directions are empty, here as Y is closed; a move of the coordinates of ℝ^∞ along an injection does not change Y; it makes the end of the cone on Y exactly this morphism. -/
noncomputable def object (Y : Link n i) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌ :=
  ⟨(Y.cell.1.1, fun β => moveBody i.val '' Y.cell.1.2 β), tuple_moveBody i.val Y.cell⟩

/-- The framed bordisms as the bordisms of `Y`-manifolds with empty singular stratum: the image
is those with no singular point and radial coordinates `1`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the framed setting (X_0 a point): Bord_n^fr in place of Bord_n, the manifolds with empty singular stratum; their radial coordinates are 1, as for the inclusions of shorter data. -/
noncomputable def frInclusion (Y : Link n i) : PBordFrGamma n n ⟶ Y.datum.bord :=
  Y.datum.baseInclusion (regularLabel i.val)

/-- The inclusion of the framed bordisms passes through the datum without the singularity. -/
theorem frInclusion_eq (Y : Link n i) :
    Y.frInclusion = Y.datum.below.baseInclusion (regularLabel i.val) ≫ Y.datum.inclusion :=
  rfl

/-- The link object of the datum is the manifold as a closed morphism of framed bordisms. -/
theorem linkObject_eq (Y : Link n i) :
    Y.datum.linkObject Y.singularLabel =
      (((Y.datum.below.baseInclusion (regularLabel i.val)).app (1 : ℕ)).app _).app (op ⦋0⦌)
        Y.object := by
  obtain ⟨h1, h2, h3⟩ := Y.datum.below.baseInclusion_graphs (regularLabel i.val) _ Y.object
  obtain ⟨-, g2, g3⟩ := (baseDatum i).baseInclusion_graphs (regularLabel i.val) _ Y.cell
  refine Subtype.ext (Prod.ext (Y.intervals_eq.symm.trans h1.symm) (funext fun j => funext fun β => ?_))
  obtain rfl : β = 0 := Fin.fin_one_eq_zero β
  show linkGraph i.val i.val '' Y.regularCell.1.2 j 0 = _
  induction j using Fin.cases with
  | succ j =>
    rw [show Y.regularCell.1.2 j.succ 0 = ∅ from g3 j 0, Set.image_empty]
    exact (h3 j 0).symm
  | zero =>
    rw [show Y.regularCell.1.2 0 0 = _ from congrFun g2 0]
    refine Eq.trans ?_ (congrFun h2 0).symm
    refine (Set.image_image _ _ _).trans (Eq.trans ?_ (Set.image_image _ _ _).symm)
    refine Set.image_congr fun z _ => ?_
    exact Prod.ext (Prod.ext (Prod.ext (linkEmb_prefixInf _ _ _) rfl)
      (Prod.ext (linkEmb_prefixInf _ _ _) rfl)) rfl

end Link

end CobordismSingularities
