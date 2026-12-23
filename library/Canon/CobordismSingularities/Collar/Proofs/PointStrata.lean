import Canon.CobordismSingularities.Collar.Proofs.BulkCoord
import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Collar.Proofs.PointPush
import Canon.CobordismSingularities.Collar.Proofs.ProductStrata

/-!
# Bordisms with free boundary as bordisms of the point datum

A framed bordism with free boundary of dimension `m + 1` in `n` directions, `m = n - (c + 1)`,
with an exact collar and a boundary on the even positions, gives a bordism of the datum of the
point of codimension `c + 1`: the product with the point is the stratum of codimension `c` and
the boundary is the stratum of codimension `c + 1`.

## Main definitions

* `CobordismSingularities.Collar.pointGraphs n c GW`: the strata.

## Main results

* `CobordismSingularities.Collar.linkProduct_pointEnd`: the product with the point.
* `CobordismSingularities.Collar.isTuple_pointGraphs`: the bordism of the datum.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

open CobordismProgram.Fold (FrGraph frameCoord)
open Test (IsCollared IsWallSupported)

variable {n c l l' μ : ℕ} {K : Fin n → ℕ}

variable (n c) in
/-- The label of the stratum `j ≥ c`. -/
def pointLabel (j : ℕ) (h : c ≤ j) : WithDiscreteTopology (PLift (c ≤ j)) :=
  WithTopology.toTopology ⊥ ⟨h⟩

/-- There is one label. -/
theorem eq_pointLabel {j : ℕ} (h : c ≤ j) (a : WithDiscreteTopology (PLift (c ≤ j))) :
    a = pointLabel c j h :=
  congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := PLift (c ≤ j)) _ _)

/-- **The product with the point** is the bordism with the coordinates moved, the one label, and
the frame read in the dimension of the stratum. -/
theorem linkProduct_pointEnd (hc : c + 1 ≤ n) (ι L : ℕ → ℕ)
    (GW : Set (FrGraph (n - (c + 1)) n l)) :
    linkProduct ι L c GW (pointEnd n c c) =
      posTriple (push ι) '' (relabel (pointLabel c c le_rfl) (reframe (n - c)) '' GW) := by
  rw [Set.image_image]
  ext z
  constructor
  · rintro ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩
    obtain ⟨hx, -, -, hvx, u, hu, hval⟩ := mem_pointEnd_iff.1 hE
    obtain rfl : u = zW.2.snd := slots_injective (by omega) (hu.symm.trans h3)
    refine ⟨zW, hW, Prod.ext (Prod.ext ?_ ?_) (h4.trans ?_).symm⟩
    · rw [h1, hx, push_zero_seq, add_zero]
      rfl
    · rw [h2, hvx, push_zero_seq, add_zero]
      rfl
    · exact TotalSpace.ext (eq_pointLabel le_rfl _) (heq_of_eq hval)
  · rintro ⟨zW, hW, rfl⟩
    obtain ⟨zE, hE, hx, hvx, hu, hval⟩ := exists_mem_pointEnd (n := n) (c := c) zW.2.snd
    refine ⟨zW, hW, zE, hE, ?_, ?_, hu, TotalSpace.ext (eq_pointLabel le_rfl _).symm
      (heq_of_eq hval.symm)⟩
    · rw [hx, push_zero_seq, add_zero]
      rfl
    · rw [hvx, push_zero_seq, add_zero]
      rfl

variable (n c) in
/-- The strata of the bordism of the point datum of a bordism with free boundary: the boundary,
the product with the point, and nothing below. -/
def pointGraphs (GW : Set (FrGraph (n - (c + 1)) n l)) :
    ∀ j : Fin (c + 2), Set ((pointShape n c).Graph j l) :=
  Fin.lastCases (wallPart (bulkCoord c) (pointLabel c (c + 1) (Nat.le_succ c)) GW)
    (Fin.lastCases (linkProduct (bulkCoord c) (linkCoord (c + 1) c) c GW (pointEnd n c c))
      fun _ => ∅)

/-- The stratum of codimension `c + 1` is the boundary. -/
theorem pointGraphs_last (GW : Set (FrGraph (n - (c + 1)) n l)) :
    pointGraphs n c GW (Fin.last (c + 1)) =
      wallPart (bulkCoord c) (pointLabel c (c + 1) (Nat.le_succ c)) GW :=
  Fin.lastCases_last

/-- The stratum of codimension `c` is the product with the point. -/
theorem pointGraphs_bulk (GW : Set (FrGraph (n - (c + 1)) n l)) :
    pointGraphs n c GW (Fin.last c).castSucc =
      linkProduct (bulkCoord c) (linkCoord (c + 1) c) c GW (pointEnd n c c) := by
  simp only [pointGraphs, Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

/-- There is nothing below codimension `c`. -/
theorem pointGraphs_eq_empty (GW : Set (FrGraph (n - (c + 1)) n l)) {j : Fin (c + 2)}
    (hj : (j : ℕ) < c) : pointGraphs n c GW j = ∅ := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin c, i.castSucc.castSucc = j := ⟨⟨j, hj⟩, rfl⟩
  simp [pointGraphs]

/-- The strata commute with changes of the parameter. -/
theorem pointGraphs_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (GW : Set (FrGraph (n - (c + 1)) n l)) (j : Fin (c + 2)) :
    pointGraphs n c (GraphInf.map f ⁻¹' GW) j = GraphInf.map f ⁻¹' pointGraphs n c GW j := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointGraphs_last, pointGraphs_last]
    exact wallPart_preimage _ _ f GW
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      rw [pointGraphs_bulk, pointGraphs_bulk]
      exact linkProduct_preimage f GW _
    | cast j =>
      rw [pointGraphs_eq_empty _ j.isLt, pointGraphs_eq_empty _ j.isLt, Set.preimage_empty]

/-- The strata commute with cutting down in the times and the parameter. -/
theorem pointGraphs_inter (B : Set ((Fin n → ℝ) × ExtSimplex l))
    (GW : Set (FrGraph (n - (c + 1)) n l)) (j : Fin (c + 2)) :
    pointGraphs n c (GW ∩ {z | z.1.1.2 ∈ B}) j = pointGraphs n c GW j ∩ {z | z.1.1.2 ∈ B} := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointGraphs_last, pointGraphs_last]
    exact wallPart_inter _ _ GW B
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      rw [pointGraphs_bulk, pointGraphs_bulk]
      exact linkProduct_inter _ _ _ _ _ B
    | cast j =>
      rw [pointGraphs_eq_empty _ j.isLt, pointGraphs_eq_empty _ j.isLt, Set.empty_inter]

/-- The strata commute with unions. -/
theorem pointGraphs_iUnion {κ : Sort*} (GW : κ → Set (FrGraph (n - (c + 1)) n l))
    (j : Fin (c + 2)) :
    pointGraphs n c (⋃ β, GW β) j = ⋃ β, pointGraphs n c (GW β) j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [pointGraphs_last]
    exact wallPart_iUnion _ _ GW
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      simp only [pointGraphs_bulk]
      exact linkProduct_iUnion _ _ _ _ GW
    | cast j =>
      simp only [pointGraphs_eq_empty _
        (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt), Set.iUnion_empty]

/-- A framed part is a stratum, the labels being from a discrete space. -/
theorem isStratum_of_doubles {L : Type} {h r j : ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    (D : Fin μ → PBordSimplex r (n - j) n K l)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (D β).M))
    {G : Fin μ → Set (StratumGraph n j L l)}
    (hD : ∀ β, (D β).I = I ∧ IsSymmetric (D β).M h ∧ IsFramedPart (D β) h (G β)) :
    IsStratum h I G :=
  ⟨r, D, hdisj, hD⟩

/-- The products with the point are a stratum with one corner. -/
theorem isStratum_pointProduct (hc : c + 1 ≤ n) (p : StableFrBdryTuple (n - (c + 1)) n μ K l)
    (hcol : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) :
    IsStratum 1 p.1.1.1 fun β =>
      linkProduct (bulkCoord c) (linkCoord (c + 1) c) c (p.1.1.2 β) (pointEnd n c c) := by
  have hN : n - (c + 1) + 1 = n - c := by omega
  obtain ⟨r, D, hdisj, hD⟩ := exists_doubles p hcol
  obtain ⟨r', τ, hdisj', hτ⟩ := exists_pushed_doubles (h := 1) (bulkCoord_injective c)
    (fun q hq => by rw [Nat.lt_one_iff.1 hq]; rfl) D hdisj (fun β => (hD β).2.1)
    fun β => (hD β).2.2.relabel (pointLabel c c le_rfl) (reframeEquiv hN)
  choose τ' hτ'I hτ'M using fun β => exists_eq_dim hN (τ β)
  refine isStratum_of_doubles τ' (fun β β' hne => ?_) fun β =>
    ⟨(hτ'I β).trans ((hτ β).1.trans (hD β).1), by rw [hτ'M β]; exact (hτ β).2.1, ?_⟩
  · show Disjoint (τ' β).M (τ' β').M
    rw [hτ'M, hτ'M]
    exact hdisj' hne
  · rw [linkProduct_pointEnd hc]
    exact (hτ β).2.2.congr (hτ'M β)

/-- **A collared bordism with supported boundary is a bordism of the point datum.** -/
theorem isTuple_pointGraphs (hc : c + 1 ≤ n) (p : StableFrBdryTuple (n - (c + 1)) n μ K l)
    (hcol : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) (hsup : ∀ β, IsWallSupported (p.1.1.2 β)) :
    (pointShape n c).IsTuple p.1.1.1 fun j β => pointGraphs n c (p.1.1.2 β) j := by
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩, isLink_pointShape hc,
    hc⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [pointGraphs_last, Fin.val_last, Nat.sub_self]
      exact isStratum_wallPart (⟨Nat.le_succ c⟩ : PLift (c ≤ c + 1)) (c + 1)
        (bulkCoord_injective c) p
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        simp only [pointGraphs_bulk, Fin.val_castSucc, Fin.val_last]
        rw [Nat.add_sub_cancel_left]
        exact isStratum_pointProduct hc p hcol
      | cast j =>
        simp only [pointGraphs_eq_empty _
          (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt)]
        exact isStratum_empty _
  · change z ∈ pointGraphs n c (p.1.1.2 β) j at hz
    induction j using Fin.lastCases with
    | last =>
      rw [pointGraphs_last] at hz
      rw [Fin.val_last] at hq
      by_cases hr : q ∈ Set.range (bulkCoord c)
      · obtain ⟨i, rfl⟩ := hr
        obtain ⟨zW, hW, h0, hv, h1, h2, -⟩ := hz
        rw [h1, h2]
        show push (bulkCoord c) zW.1.1.1 _ = 0 ∧ push (bulkCoord c) zW.1.2.1 _ = 0
        rw [push_apply (bulkCoord_injective c), push_apply (bulkCoord_injective c)]
        rw [bulkCoord_mem_stratumCoords_iff] at hq
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact ⟨h0, hv⟩
        · obtain ⟨a, b⟩ := hsup β zW hW h0 i (by omega)
          exact ⟨a, b hv⟩
      · exact eq_zero_of_mem_wallPart (bulkCoord_injective c) hz (Or.inr hr)
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        rw [pointGraphs_bulk, linkProduct_pointEnd hc] at hz
        obtain ⟨w, -, rfl⟩ := hz
        have hq' : q ∉ Set.range (bulkCoord c) := by
          rw [range_bulkCoord]
          exact hq
        exact ⟨push_apply_of_notMem hq' _, push_apply_of_notMem hq' _⟩
      | cast j =>
        rw [pointGraphs_eq_empty _
          (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt)] at hz
        exact hz.elim
  · have hempty : (j : ℕ) < c → ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ,
        ContinuousOn ε (boxFamily p.1.1.1) ∧ (∀ q ∈ boxFamily p.1.1.1, 0 < ε q) ∧
        ∀ z : (pointShape n c).Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
          z.1.1.1 (radialCoord (c + 1) i) < ε z.1.1.2 →
            (z ∈ pointGraphs n c (p.1.1.2 β) (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
              z ∈ (pointShape n c).coneGraph i j (pointGraphs n c (p.1.1.2 β) i.succ)) :=
      fun hj => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ => by
        rw [pointGraphs_eq_empty _
          (show ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (c + 2)) : ℕ) < c from hj)]
        refine iff_of_false (Set.notMem_empty z) ?_
        rintro ⟨zS, -, zE, hE, -⟩
        exact absurd hE.1 (not_le.2 hj)⟩
    rcases Nat.lt_or_ge (j : ℕ) c with hj | hj
    · exact hempty hj
    · obtain rfl : i = Fin.last c := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt)
        (hj.trans (Nat.le_of_lt_succ j.isLt)))
      obtain rfl : j = Fin.last c := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
      obtain ⟨ε, hε, hpos, hG⟩ := hcol β
      refine ⟨ε, hε, hpos, fun z hz => ?_⟩
      dsimp only
      rw [show pointGraphs n c (p.1.1.2 β) ((Fin.last c).castLE
          (Nat.succ_le_succ (Fin.last c).isLt.le)) = _ from pointGraphs_bulk (p.1.1.2 β),
        show pointGraphs n c (p.1.1.2 β) (Fin.last c).succ = _ from pointGraphs_last (p.1.1.2 β)]
      exact mem_linkProduct_iff_coneGraph_top (pointShape n c)
        ⟨Nat.le_succ c⟩ (bulkCoord_injective c) rfl
        (fun ⟨q, hq⟩ => linkCoord_ne_radialCoord (Nat.lt_succ_self c) q
          (hq.trans (Nat.sub_self _).symm))
        (fun w hw => by
        obtain ⟨q, hI, -, hq⟩ := p.1.2
        obtain ⟨⟨r, hσ⟩, -⟩ := q.2
        obtain ⟨σ, hσI, hσG⟩ := hσ β
        rw [hq β, ← hσG] at hw
        obtain ⟨v, hv⟩ := hw.1
        show w.1.1.2 ∈ boxFamily p.1.1.1
        rw [← hI, ← hσI, ← hv]
        exact σ.subset_box _ v.2.1) hpos hG (Fin.last c) hz

end CobordismSingularities.Collar
