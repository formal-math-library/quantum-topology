import Canon.CobordismSingularities.Structured.OfFramed
import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.ProductPlacing

/-!
# The smoothing of the link at a label

At a label of the greatest codimension of a framed datum the link, its body coordinates moved as
the cone on it has them, is a smoothing of the fibre of the structured datum at the standard
frame: read through that frame the moved fibre is the link object with the product walls.

## Main definitions

* `CobordismSingularities.SingularityDatum.linkSmoothing X x`: the moved link, as graphs.

## Main results

* `CobordismSingularities.SingularityDatum.isSmoothing_linkSmoothing`: they are a smoothing.
* `CobordismSingularities.SingularityDatum.smoothedCylinder_linkSmoothing`,
  `CobordismSingularities.SingularityDatum.smoothedWalls_linkSmoothing`: the moved fibre is the
  link object with the product walls.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

/-- Over a point the intervals of links are those of links. -/
theorem linkIntervalsOver_zero (n k : ℕ) :
    StructuredSingularityDatum.linkIntervalsOver n k 0 = linkIntervals n k :=
  funext fun d => by
    rw [StructuredSingularityDatum.linkIntervalsOver,
      show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _]
    exact IntSimplex.spatial_id _

/-- The point of a product wall inside a link, moved as the cone moves the link, is the point of
the product wall at the moved point. -/
theorem linkEmb_productPoint {k i : ℕ} (h : i < k) (s e : PointVector) :
    (linkEmb k k (productPoint k i s e).1, linkEmb k k (productPoint k i s e).2) =
      productPoint k i (linkEmb k k s.1, linkEmb k k s.2) e := by
  simp only [productPoint, linkEmb_add le_rfl, linkEmb_linkEmb_self h]

/-- A point of a product wall inside a link lies in the link. -/
theorem SingularityShape.IsLink.exists_mem_productPoint {n k : ℕ} {X : SingularityShape n k}
    (hX : ∀ i x, X.IsLink i x) {i : Fin k} {x : X.Label i.succ} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {zS : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hS : zS ∈ X.link i x i'.succ)
    {zE : X.Graph ((j.castLE (Nat.succ_le_succ i'.isLt.le)).castLE
      (Nat.succ_le_succ i.isLt.le)) 0}
    (hE : zE ∈ X.link (i'.castLE i.isLt.le) zS.2.proj.ofTopology j) :
    ∃ z ∈ X.link i x (j.castLE (Nat.succ_le_succ i'.isLt.le)),
      (z.1.1.1, z.1.2.1) =
        productPoint i i' (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1) := by
  obtain ⟨ε, -, hpos, hε⟩ := (hX i x).1.2.2 i' j 0
  have hbox := ((hX i x).1.1 i'.succ).subset_box 0 hS
  have hr := (hX i x).1.2.1 i'.succ 0 zS hS (radialCoord i i')
    (radialCoord_notMem_stratumCoords i'.isLt (Nat.lt_succ_self (i' : ℕ)))
  obtain ⟨v, hv⟩ := (hX (i'.castLE i.isLt.le) zS.2.proj.ofTopology).exists_mem_vector hE
    (linkDirection n (i' : ℕ) 0 zS.2.snd) fun d hd => linkDirection_of_lt _ _ _ hd
  refine ⟨(((linkEmb i i' zE.1.1.1 + zS.1.1.1, zS.1.1.2),
    (linkEmb i i' zE.1.2.1 + zS.1.2.1, zS.1.2.2)), ⟨zE.2.proj, v⟩), (hε _ ?_).2 ?_, rfl⟩
  · show linkEmb i i' zE.1.1.1 (radialCoord i i') + zS.1.1.1 (radialCoord i i') < _
    rw [linkEmb_eq_zero (linkCoord_ne_radialCoord i'.isLt), hr.1, add_zero]
    exact hpos _ hbox
  · refine ⟨zS, hS, _, hv, 0, 0, le_rfl, ?_, ?_, rfl, rfl⟩ <;>
      simp

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The standard frame at a label of the greatest codimension. -/
noncomputable abbrev labelFrame : X.toStructured.TopFrame :=
  OrthonormalFrameB.mk (WithTopology.toTopology ⊥ x)
    (EuclideanSpace.basisFun (Fin (n - (k + 1))) ℝ)

/-- The vectors of the strata of the link at `x`, with their body coordinates moved as the cone on
the link has them. -/
noncomputable def linkSmoothing : SmoothingGraph k 0 := fun j =>
  {w | (WithTopology.toTopology ⊥ x, w.1.2) ∈
      X.toStructured.toStructuredShape.linkVectors (Fin.last k) j ∧
    w.2 = (linkEmb k k w.1.2.1, linkEmb k k w.1.2.2)}

/-- The vectors of the strata of the fibre at `x` are those of the link at `x`. -/
theorem mem_linkVectors_toStructured {j : Fin (k + 1)} {e : PointVector} :
    (WithTopology.toTopology ⊥ x, e) ∈
        X.toStructured.toStructuredShape.linkVectors (Fin.last k) j ↔
      ∃ z ∈ X.link (Fin.last k) x j, (z.1.1.1, z.1.2.1) = e := by
  constructor
  · rintro ⟨w, ⟨z, hz, he, -, -⟩, hw⟩
    obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
    dsimp only at hw₁ hw₂
    rw [hw₁] at hz
    exact ⟨z, hz, he.trans hw₂⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨zE, hzE, h1, h2⟩ := SingularityShape.exists_mem_toStructured_link X.isLink hz
    exact ⟨zE, hzE, Prod.ext h2 h1⟩

/-- The moved fibre at the standard frame is the moved link. -/
theorem smoothedCylinder_linkSmoothing (j : Fin (k + 1)) :
    X.toStructured.smoothedCylinder (fun _ => X.labelFrame x) (X.linkSmoothing x) j =
      linkGraph k k '' X.link (Fin.last k) x j := by
  have hL := X.isLink (Fin.last k) x
  ext z
  constructor
  · rintro ⟨hbox, hl, e, ⟨-, hp⟩, b, v, hzv, zF, hF, hq, hv, h4⟩
    have hbox' : z.1.1.2 ∈ boxFamily (linkIntervals n k) :=
      linkIntervalsOver_zero n k ▸ hbox
    refine ⟨_, hL.mem_of_time hF hbox' hl, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) h4
    · exact (congrArg (linkEmb k k) (congrArg Prod.fst hq :)).trans (congrArg Prod.fst hp :).symm
    · exact (congrArg (linkEmb k k) (congrArg Prod.snd hq :)).trans (congrArg Prod.snd hp :).symm
    · exact hv.trans hzv.symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, v, hbv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 j y hy).1 d hd).2
    have hb : y.1.1.2 ∈ boxFamily (linkIntervals n k) := (hL.1.1 j).subset_box 0 hy
    exact ⟨(linkIntervalsOver_zero n k).symm ▸ hb, fun d hd => ((hL.2 j y hy).1 d hd).1,
      (y.1.1.1, y.1.2.1), ⟨(X.mem_linkVectors_toStructured x).2 ⟨y, hy, rfl⟩, rfl⟩, b, v, hbv,
      y, hy, rfl, hbv, rfl⟩

/-- The walls inside the moved fibre are the product walls of the moved link. -/
theorem smoothedWalls_linkSmoothing (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.toStructured.smoothedWalls (fun _ => X.labelFrame x) (X.linkSmoothing x) i j =
      X.below.toShape.productWalls
        (fun j' (_ : Fin 1) => linkGraph k k '' X.link (Fin.last k) x j') i j 0 := by
  have hL := X.isLink (Fin.last k) x
  ext w
  constructor
  · rintro ⟨hbox, hl, eS, e, ⟨-, hp⟩, ⟨zS, hS, hq, zE, hE, hq', he⟩, ⟨-, he'⟩⟩
    have hbox' : w.1.1.1.2 ∈ boxFamily (linkIntervals n k) :=
      linkIntervalsOver_zero n k ▸ hbox
    obtain ⟨v, hv⟩ := hL.exists_mem_vector (hL.mem_of_time hS hbox' fun d hd => (hl d hd).1)
      w.1.1.2.2 fun d hd => (hl d hd).2
    obtain ⟨zE', hE', hb, hproj⟩ := SingularityShape.exists_mem_toStructured_link
      (fun a y => X.below.isLink a y) (i := i) hE
    refine SingularityShape.mem_productWalls.2 ⟨⟨_, ⟨_, hv, rfl⟩, zE', hE', hproj, ?_⟩, ?_⟩
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ((hb.trans hq').symm)
      · exact (congrArg Prod.fst hp :).trans
          (congrArg (linkEmb k k) (congrArg Prod.fst hq :)).symm
      · exact (congrArg Prod.snd hp :).trans
          (congrArg (linkEmb k k) (congrArg Prod.snd hq :)).symm
    · refine he'.trans ?_
      dsimp only at he
      subst he
      refine (linkEmb_productPoint i.isLt eS w.1.2).trans ?_
      exact congrArg (fun s => productPoint k i s w.1.2) hp.symm
  · intro hw
    obtain ⟨⟨_, ⟨y, hy, rfl⟩, zE, ⟨zF, hF, hq, -, -⟩, hproj, hw1⟩, hw2⟩ :=
      SingularityShape.mem_productWalls.1 hw
    have hproj' : zE.1.2.2.proj = y.2.proj := hproj
    rw [hproj'] at hF
    obtain ⟨z, hz, hzp⟩ := SingularityShape.IsLink.exists_mem_productPoint X.isLink hy hF
    have h1 : w.1.1 = (linkGraph k k y).1 := congrArg Prod.fst hw1
    have h2 : w.1.2 = zE.1.1 := congrArg Prod.snd hw1
    have hl := (hL.2 i.succ y hy).1
    rw [h1] at hw2
    refine ⟨?_, fun d hd => ?_, (y.1.1.1, y.1.2.1),
      productPoint k i (y.1.1.1, y.1.2.1) w.1.2, ?_, ?_, ?_, ?_⟩
    · have hb : y.1.1.2 ∈ boxFamily (linkIntervals n k) := (hL.1.1 i.succ).subset_box 0 hy
      rw [h1, linkIntervalsOver_zero]
      exact hb
    · rw [h1]
      exact hl d hd
    · rw [h1]
      exact ⟨(X.mem_linkVectors_toStructured x).2 ⟨y, hy, rfl⟩, rfl⟩
    · exact ⟨y, hy, rfl, zF, hF, hq.trans h2.symm, rfl⟩
    · refine (X.mem_linkVectors_toStructured x).2 ⟨z, hz, hzp.trans ?_⟩
      rw [h2, ← hq]
      rfl
    · exact hw2.trans (linkEmb_productPoint i.isLt (y.1.1.1, y.1.2.1) w.1.2).symm

/-- The moved link is a smoothing of the fibre at the standard frame. -/
theorem isSmoothing_linkSmoothing :
    X.toStructured.IsSmoothing (ContinuousMap.const _ (X.labelFrame x)) (X.linkSmoothing x) := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := ((X.isLink (Fin.last k) x).1.1 j).exists_bound
    obtain ⟨r', A, -, hA⟩ := exists_linkEmb_restrict (k := k) (i := k) le_rfl r 0
    refine ⟨fun p => (linkEmb k k p.2.1, linkEmb k k p.2.2), ?_, ?_, ?_, fun p _ q =>
      ⟨linkEmb_eq_zero (fun a h => bodySlot_ne_linkCoord k q a h.symm) _,
        linkEmb_eq_zero (fun a h => bodySlot_ne_linkCoord k q a h.symm) _⟩,
      fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, r', fun _ e => A e + 0,
        isSmoothFamily_add A continuousOn_const, fun p hp _ => ?_⟩⟩
    · ext w
      exact ⟨fun h => ⟨w.1, h.1, Prod.ext rfl h.2.symm⟩, fun ⟨p, hp, e⟩ => e ▸ ⟨hp, rfl⟩⟩
    · exact (((continuous_linkEmb le_rfl).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_linkEmb le_rfl).comp (continuous_snd.comp continuous_snd))).continuousOn
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.fst h :) (Prod.ext
        (linkEmb_injective le_rfl (congrArg (fun t => t.2.1) h :))
        (linkEmb_injective le_rfl (congrArg (fun t => t.2.2) h :)))
    · obtain ⟨z, hz, he⟩ := (X.mem_linkVectors_toStructured x).1 hp
      have h1 : extendZero r (fun q : Fin r => z.1.1.1 q) = p.2.1 :=
        (extendZero_restrict fun q hq => (hr 0 z hz q hq).1).trans (congrArg Prod.fst he :)
      have h2 : extendZero r (fun q : Fin r => z.1.2.1 q) = p.2.2 :=
        (extendZero_restrict fun q hq => (hr 0 z hz q hq).2).trans (congrArg Prod.snd he :)
      refine ⟨fun q : Fin r => z.1.1.1 q, fun q : Fin r => z.1.2.1 q, (Prod.ext h1 h2).symm, ?_⟩
      simp only [add_zero]
      rw [A.fderiv, hA, hA, h1, h2]
  · have hc : (fun j (_ : Fin 1) => X.toStructured.smoothedCylinder
          (fun _ => X.labelFrame x) (X.linkSmoothing x) j) =
        fun j _ => linkGraph k k '' X.link (Fin.last k) x j :=
      funext fun j => funext fun _ => X.smoothedCylinder_linkSmoothing x j
    have hw : (fun i j (_ : Fin 1) => X.toStructured.smoothedWalls
          (fun _ => X.labelFrame x) (X.linkSmoothing x) i j) =
        X.below.toShape.productWalls
          (fun j' (_ : Fin 1) => linkGraph k k '' X.link (Fin.last k) x j') :=
      funext fun i => funext fun j => funext fun β => by
        rw [Fin.fin_one_eq_zero β]
        exact X.smoothedWalls_linkSmoothing x i j
    show X.toStructured.below.toStructuredShape.IsTuple _
      (fun j (_ : Fin 1) => X.toStructured.smoothedCylinder
        (fun _ => X.labelFrame x) (X.linkSmoothing x) j)
      (fun i j (_ : Fin 1) => X.toStructured.smoothedWalls
        (fun _ => X.labelFrame x) (X.linkSmoothing x) i j)
    rw [hc, hw, linkIntervalsOver_zero]
    exact (X.below.toStructuredTuple
      (m := 1) (l := 0) ⟨(linkIntervals n k, fun j _ => linkGraph k k '' X.link (Fin.last k) x j),
        X.isTuple_linkObject x⟩).2

end SingularityDatum

end CobordismSingularities
